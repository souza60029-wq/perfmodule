// PerfUpscale - reduz a resolucao de renderizacao de jogos Metal (so apps da lista).
// Modo "screen" (padrao): o app passa a enxergar UIScreen.scale/nativeScale/nativeBounds
//                        menores. Render e toque usam a mesma escala (evita imagem
//                        cortada e toque deslocado em jogos que leem a escala da tela).
// Modo "view":   reduz so o contentScaleFactor da view Metal (MTKView e engines que
//                        dimensionam tudo por esse valor).
// Modo "layer":  reduz o drawableSize do CAMetalLayer (mais simples, mas pode
//                        dar tela preta se o jogo criar buffers por conta propria).
// Nunca age em apps com.apple.* e se desliga sozinho se o app nao abrir estavel.

#import <UIKit/UIKit.h>
#import <QuartzCore/QuartzCore.h>
#import <QuartzCore/CAMetalLayer.h>
#import <Metal/Metal.h>
#import <objc/runtime.h>
#import <stdatomic.h>
#import "PMGuard.h"

static BOOL gOn = NO;
static BOOL gLayerMode = NO;
static BOOL gViewMode = NO;
static BOOL gScreenMode = YES;
static CGFloat gScale = 0.75;
static __thread BOOL tInternal = NO;
static char kOrig, kExplicit, kAuto;
static _Atomic int gFrames = 0;
static int gDrawLogs = 0;
static dispatch_source_t gTimer = NULL;

static inline BOOL PMIsMetalView(UIView *v) {
    return [v.layer isKindOfClass:[CAMetalLayer class]];
}

static inline CGFloat PMScaleFactor(CGFloat s) {
    if (s <= 1.0) return s;
    CGFloat n = s * gScale;
    return n < 1.0 ? 1.0 : n;
}

static inline CGSize PMScaledSize(CGSize s) {
    CGFloat w = floor(s.width * gScale), h = floor(s.height * gScale);
    if (w < 64) w = 64;
    if (h < 64) h = 64;
    return CGSizeMake(w, h);
}

%hook UIView

- (void)setContentScaleFactor:(CGFloat)s {
    if (gOn && gViewMode && !tInternal && s > 1.0 && PMIsMetalView(self)) {
        objc_setAssociatedObject(self, &kOrig, @(s), OBJC_ASSOCIATION_RETAIN_NONATOMIC);
        CGFloat n = s * gScale;
        if (n < 1.0) n = 1.0;
        PMLog(@"view %@: contentScaleFactor %.2f -> %.2f", NSStringFromClass([self class]), s, n);
        s = n;
    }
    %orig(s);
}

- (void)didMoveToWindow {
    %orig;
    if (gOn && gViewMode && self.window && PMIsMetalView(self) && !objc_getAssociatedObject(self, &kOrig)) {
        CGFloat cur = self.contentScaleFactor;
        if (cur > 1.0) [self setContentScaleFactor:cur];
    }
}

%end

%hook UIScreen

- (CGFloat)scale {
    CGFloat s = %orig;
    if (gOn && gScreenMode && !tInternal) {
        static atomic_int n = 0;
        if (atomic_fetch_add(&n, 1) < 3) PMLog(@"UIScreen.scale %.2f -> %.2f", s, PMScaleFactor(s));
        return PMScaleFactor(s);
    }
    return s;
}

- (CGFloat)nativeScale {
    CGFloat s = %orig;
    if (gOn && gScreenMode && !tInternal) {
        static atomic_int n = 0;
        if (atomic_fetch_add(&n, 1) < 3) PMLog(@"UIScreen.nativeScale %.2f -> %.2f", s, PMScaleFactor(s));
        return PMScaleFactor(s);
    }
    return s;
}

- (CGRect)nativeBounds {
    CGRect r = %orig;
    if (gOn && gScreenMode && !tInternal) {
        CGFloat f = gScale;
        CGRect n = CGRectMake(r.origin.x, r.origin.y, floor(r.size.width * f), floor(r.size.height * f));
        static atomic_int c = 0;
        if (atomic_fetch_add(&c, 1) < 3)
            PMLog(@"UIScreen.nativeBounds %.0fx%.0f -> %.0fx%.0f", r.size.width, r.size.height, n.size.width, n.size.height);
        return n;
    }
    return r;
}

%end

%hook CAMetalLayer

- (void)setDrawableSize:(CGSize)size {
    if (gOn && gLayerMode && !tInternal) {
        objc_setAssociatedObject(self, &kExplicit, @YES, OBJC_ASSOCIATION_RETAIN_NONATOMIC);
        CGSize n = PMScaledSize(size);
        PMLog(@"layer: drawableSize %.0fx%.0f -> %.0fx%.0f", size.width, size.height, n.width, n.height);
        size = n;
    }
    %orig(size);
}

- (id<CAMetalDrawable>)nextDrawable {
    if (gOn && gLayerMode && !objc_getAssociatedObject(self, &kExplicit)) {
        CGFloat sc = self.contentsScale;
        CGSize b = self.bounds.size;
        CGSize full = CGSizeMake(b.width * sc, b.height * sc);
        NSValue *last = objc_getAssociatedObject(self, &kAuto);
        if (full.width > 0 && full.height > 0 && (!last || !CGSizeEqualToSize(last.CGSizeValue, full))) {
            objc_setAssociatedObject(self, &kAuto, [NSValue valueWithCGSize:full], OBJC_ASSOCIATION_RETAIN_NONATOMIC);
            tInternal = YES;
            [self setDrawableSize:PMScaledSize(full)];
            tInternal = NO;
        }
    }
    id<CAMetalDrawable> d = %orig;
    if (gOn) {
        atomic_fetch_add(&gFrames, 1);
        if (d && gDrawLogs < 4) {
            gDrawLogs++;
            PMLog(@"drawable real: %lux%lu (layer %.0fx%.0f, contentsScale %.2f)", (unsigned long)d.texture.width,
                  (unsigned long)d.texture.height, self.bounds.size.width, self.bounds.size.height, self.contentsScale);
        }
    }
    return d;
}

%end

%ctor {
    @autoreleasepool {
        NSString *bid = [[NSBundle mainBundle] bundleIdentifier];
        if (!bid.length || [bid hasPrefix:@"com.apple."]) return;

        NSDictionary *cfg = PMReadKV([PMDir() stringByAppendingPathComponent:@"config.txt"]);
        NSString *ativo = cfg[@"ativo"];
        if (ativo.length && ([ativo hasPrefix:@"n"] || [ativo hasPrefix:@"N"] || [ativo isEqualToString:@"0"])) {
            PMLog(@"PerfUpscale: ativo=nao na config, nada a fazer (%@)", bid);
            return;
        }
        if (!PMGuardBegin()) return;

        double esc = cfg[@"escala"] ? [cfg[@"escala"] doubleValue] : 0.75;
        if (esc < 0.5 || esc > 1.0) esc = 0.75;
        gScale = (CGFloat)esc;
        NSString *modo = cfg[@"modo"];
        gLayerMode = [modo isEqualToString:@"layer"];
        gViewMode = [modo isEqualToString:@"view"];
        gScreenMode = !gLayerMode && !gViewMode;
        gOn = YES;
        %init;

        PMLog(@"PerfUpscale v0.1.0 ativo em %@ | modo=%@ | escala=%.2f", bid, gLayerMode ? @"layer" : (gViewMode ? @"view" : @"screen"), gScale);

        gTimer = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, dispatch_get_global_queue(QOS_CLASS_UTILITY, 0));
        dispatch_source_set_timer(gTimer, dispatch_time(DISPATCH_TIME_NOW, 5 * NSEC_PER_SEC), 5 * NSEC_PER_SEC, NSEC_PER_SEC);
        dispatch_source_set_event_handler(gTimer, ^{
            int n = atomic_exchange(&gFrames, 0);
            if (n > 0) PMLog(@"fps ~ %.1f", n / 5.0);
        });
        dispatch_resume(gTimer);
    }
}
