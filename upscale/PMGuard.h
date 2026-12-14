// PMGuard.h - base de seguranca do PerfModule (roda dentro do app alvo).
// Tudo fica no container do proprio app (Library/Caches/PerfModule), que e
// sempre gravavel; o pmhelper (root) leva a config para la e traz os logs.
#import <Foundation/Foundation.h>
#import <UIKit/UIKit.h>
#include <sys/stat.h>
#include <unistd.h>
#include <time.h>

static NSString *PMDir(void) {
    static NSString *dir = nil;
    static dispatch_once_t once;
    dispatch_once(&once, ^{
        dir = [NSHomeDirectory() stringByAppendingPathComponent:@"Library/Caches/PerfModule"];
        [[NSFileManager defaultManager] createDirectoryAtPath:dir withIntermediateDirectories:YES attributes:nil error:nil];
    });
    return dir;
}

static void PMLog(NSString *fmt, ...) NS_FORMAT_FUNCTION(1, 2);
static void PMLog(NSString *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    NSString *msg = [[NSString alloc] initWithFormat:fmt arguments:ap];
    va_end(ap);
    static NSObject *lock;
    static dispatch_once_t once;
    dispatch_once(&once, ^{ lock = [NSObject new]; });
    @synchronized(lock) {
        const char *p = [[PMDir() stringByAppendingPathComponent:@"perfmod.log"] fileSystemRepresentation];
        struct stat st;
        if (stat(p, &st) == 0 && st.st_size > 256 * 1024) unlink(p);
        FILE *f = fopen(p, "a");
        if (f) {
            time_t t = time(NULL);
            struct tm tmv;
            localtime_r(&t, &tmv);
            char ts[32];
            strftime(ts, sizeof ts, "%d/%m %H:%M:%S", &tmv);
            fprintf(f, "%s %s\n", ts, msg.UTF8String);
            fclose(f);
        }
    }
}

// arquivo texto "chave=valor", uma por linha; '#' comeca comentario
static NSDictionary<NSString *, NSString *> *PMReadKV(NSString *path) {
    NSString *txt = [NSString stringWithContentsOfFile:path encoding:NSUTF8StringEncoding error:nil];
    if (!txt) return @{};
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    for (NSString *raw in [txt componentsSeparatedByString:@"\n"]) {
        NSString *line = [raw stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceAndNewlineCharacterSet]];
        if (!line.length || [line hasPrefix:@"#"]) continue;
        NSRange r = [line rangeOfString:@"="];
        if (r.location == NSNotFound) continue;
        NSString *k = [[line substringToIndex:r.location] stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceCharacterSet]];
        NSString *v = [[line substringFromIndex:r.location + 1] stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceCharacterSet]];
        if (k.length) d[k] = v;
    }
    return d;
}

static void PMWriteKV(NSString *path, NSDictionary<NSString *, NSString *> *d) {
    NSMutableString *s = [NSMutableString string];
    for (NSString *k in d) [s appendFormat:@"%@=%@\n", k, d[k]];
    [s writeToFile:path atomically:YES encoding:NSUTF8StringEncoding error:nil];
}

// ---------- guarda de falhas ----------
// Se o app nao ficou estavel (nao foi para segundo plano e nao passou 45 s)
// em 3 aberturas seguidas, o recurso se desliga sozinho para esse app.
#define PM_FALHAS_MAX 3

static NSString *PMGuardPath(void) { return [PMDir() stringByAppendingPathComponent:@"guard.txt"]; }

static void PMGuardEstavel(void) {
    static BOOL feito = NO;
    @synchronized([NSProcessInfo processInfo]) {
        if (feito) return;
        feito = YES;
    }
    NSMutableDictionary *g = [PMReadKV(PMGuardPath()) mutableCopy];
    g[@"launching"] = @"0";
    g[@"fails"] = @"0";
    PMWriteKV(PMGuardPath(), g);
    PMLog(@"guarda: abertura estavel");
}

// devolve YES se o recurso pode ser ativado nesta abertura
static BOOL PMGuardBegin(void) {
    NSMutableDictionary *g = [PMReadKV(PMGuardPath()) mutableCopy];
    if ([g[@"disabled"] intValue] == 1) {
        PMLog(@"guarda: recurso DESLIGADO neste app (%@). Crie REATIVAR.txt na pasta de logs para religar.", g[@"reason"] ?: @"sem motivo");
        return NO;
    }
    int fails = [g[@"fails"] intValue];
    if ([g[@"launching"] intValue] == 1) {
        fails++;
        PMLog(@"guarda: a abertura anterior nao ficou estavel (falhas seguidas: %d de %d)", fails, PM_FALHAS_MAX);
        if (fails >= PM_FALHAS_MAX) {
            g[@"disabled"] = @"1";
            g[@"reason"] = [NSString stringWithFormat:@"%d aberturas seguidas sem estabilidade", fails];
            g[@"launching"] = @"0";
            g[@"fails"] = [NSString stringWithFormat:@"%d", fails];
            PMWriteKV(PMGuardPath(), g);
            return NO;
        }
    }
    g[@"launching"] = @"1";
    g[@"fails"] = [NSString stringWithFormat:@"%d", fails];
    g[@"disabled"] = @"0";
    g[@"ts"] = [NSString stringWithFormat:@"%ld", (long)time(NULL)];
    PMWriteKV(PMGuardPath(), g);

    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, 45 * NSEC_PER_SEC),
                   dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{ PMGuardEstavel(); });
    [[NSNotificationCenter defaultCenter] addObserverForName:UIApplicationDidEnterBackgroundNotification
                                                      object:nil
                                                       queue:nil
                                                  usingBlock:^(NSNotification *n) { PMGuardEstavel(); }];
    return YES;
}
