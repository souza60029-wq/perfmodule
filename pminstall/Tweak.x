// PerfInstall - faz o installd enxergar outra versao do iOS (para aceitar apps que
// exigem iOS mais novo) e registra QUAIS APIs de versao ele consulta.
// So carrega dentro do processo "installd" e so quando ligado no config.txt (installd=sim).
// Log: /var/tmp/pm-installd.log (o pmhelper copia para a pasta PerfModule-Logs).

#import <Foundation/Foundation.h>
#import <CoreFoundation/CoreFoundation.h>
#import <dlfcn.h>
#import <substrate.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <time.h>
#include <unistd.h>
#include <sys/stat.h>

#define LOGPATH "/var/tmp/pm-installd.log"
#define CONFPATH "/var/jb/var/mobile/Library/PerfModule/install.conf"

static NSString *gVer = @"18.0";
static NSOperatingSystemVersion gV = { 18, 0, 0 };

static void IL(const char *fmt, ...) {
    struct stat st;
    if (stat(LOGPATH, &st) == 0 && st.st_size > 256 * 1024) unlink(LOGPATH);
    FILE *f = fopen(LOGPATH, "a");
    if (!f) return;
    time_t t = time(NULL);
    struct tm tmv;
    localtime_r(&t, &tmv);
    char ts[32];
    strftime(ts, sizeof ts, "%d/%m %H:%M:%S", &tmv);
    fprintf(f, "%s ", ts);
    va_list ap;
    va_start(ap, fmt);
    vfprintf(f, fmt, ap);
    va_end(ap);
    fputc('\n', f);
    fclose(f);
}

// ---------- CoreFoundation / MobileGestalt ----------
static CFTypeRef (*orig_MGCopyAnswer)(CFStringRef);
static CFTypeRef (*orig_MGCopyAnswerWithError)(CFStringRef, CFDictionaryRef, int *);
static CFDictionaryRef (*orig_SVD)(void);
static atomic_int gMGLogs = 0;

static int is_version_key(CFStringRef key, const char *via) {
    if (!key) return 0;
    char b[96];
    if (!CFStringGetCString(key, b, sizeof b, kCFStringEncodingUTF8)) return 0;
    int hit = (strcmp(b, "ProductVersion") == 0) || (strcmp(b, "qNNddlUK+B/YlooNoymwgg") == 0);
    if (hit || atomic_load(&gMGLogs) < 40) {
        if (atomic_fetch_add(&gMGLogs, 1) < 60) IL("%s chave=%s%s", via, b, hit ? " [VERSAO -> falsa]" : "");
    }
    return hit;
}

static CFTypeRef new_MGCopyAnswer(CFStringRef key) {
    CFTypeRef r = orig_MGCopyAnswer(key);
    if (is_version_key(key, "MGCopyAnswer")) {
        if (r) CFRelease(r);
        return CFStringCreateWithCString(NULL, gVer.UTF8String, kCFStringEncodingUTF8);
    }
    return r;
}

static CFTypeRef new_MGCopyAnswerWithError(CFStringRef key, CFDictionaryRef opts, int *err) {
    CFTypeRef r = orig_MGCopyAnswerWithError(key, opts, err);
    if (is_version_key(key, "MGCopyAnswerWithError")) {
        if (r) CFRelease(r);
        if (err) *err = 0;
        return CFStringCreateWithCString(NULL, gVer.UTF8String, kCFStringEncodingUTF8);
    }
    return r;
}

static CFDictionaryRef new_SVD(void) {
    CFDictionaryRef d = orig_SVD();
    static atomic_int n = 0;
    if (atomic_fetch_add(&n, 1) < 8) IL("_CFCopySystemVersionDictionary chamada -> ProductVersion falsa");
    if (!d) return d;
    CFMutableDictionaryRef m = CFDictionaryCreateMutableCopy(NULL, 0, d);
    CFRelease(d);
    if (!m) return NULL;
    CFStringRef v = CFStringCreateWithCString(NULL, gVer.UTF8String, kCFStringEncodingUTF8);
    CFDictionarySetValue(m, CFSTR("ProductVersion"), v);
    CFRelease(v);
    return m;
}

// ---------- NSProcessInfo ----------
static atomic_int gPI = 0;

%hook NSProcessInfo

- (NSOperatingSystemVersion)operatingSystemVersion {
    NSOperatingSystemVersion o = %orig;
    if (atomic_fetch_add(&gPI, 1) < 8)
        IL("NSProcessInfo.operatingSystemVersion real=%ld.%ld.%ld -> falsa=%ld.%ld.%ld", (long)o.majorVersion,
           (long)o.minorVersion, (long)o.patchVersion, (long)gV.majorVersion, (long)gV.minorVersion, (long)gV.patchVersion);
    return gV;
}

- (BOOL)isOperatingSystemAtLeastVersion:(NSOperatingSystemVersion)v {
    BOOL r;
    if (gV.majorVersion != v.majorVersion) r = gV.majorVersion > v.majorVersion;
    else if (gV.minorVersion != v.minorVersion) r = gV.minorVersion > v.minorVersion;
    else r = gV.patchVersion >= v.patchVersion;
    if (atomic_fetch_add(&gPI, 1) < 8) IL("NSProcessInfo.isOperatingSystemAtLeastVersion %ld.%ld.%ld -> %d", (long)v.majorVersion, (long)v.minorVersion, (long)v.patchVersion, (int)r);
    return r;
}

- (NSString *)operatingSystemVersionString {
    return [NSString stringWithFormat:@"Version %@ (Build 22A100)", gVer];
}

%end

static void hook_sym(const char *name, void *replacement, void **orig, int *ok) {
    void *s = dlsym(RTLD_DEFAULT, name);
    if (!s) { IL("simbolo nao encontrado: %s", name); return; }
    MSHookFunction(s, replacement, orig);
    *ok = 1;
}

%ctor {
    @autoreleasepool {
        const char *pn = getprogname();
        if (!pn || strcmp(pn, "installd") != 0) return;

        FILE *f = fopen(CONFPATH, "r");
        if (f) {
            char line[128];
            while (fgets(line, sizeof line, f)) {
                if (strncmp(line, "ios_falso=", 10) == 0) {
                    char v[32];
                    snprintf(v, sizeof v, "%s", line + 10);
                    v[strcspn(v, "\r\n \t")] = 0;
                    int a = 0, b = 0, c = 0;
                    int n = sscanf(v, "%d.%d.%d", &a, &b, &c);
                    if (n >= 1 && a >= 15 && a <= 40) {
                        gV.majorVersion = a;
                        gV.minorVersion = n >= 2 ? b : 0;
                        gV.patchVersion = n >= 3 ? c : 0;
                        gVer = [NSString stringWithUTF8String:v];
                    }
                }
            }
            fclose(f);
        }
        %init;

        dlopen("/usr/lib/libMobileGestalt.dylib", RTLD_LAZY);
        int ok1 = 0, ok2 = 0, ok3 = 0;
        hook_sym("MGCopyAnswer", (void *)new_MGCopyAnswer, (void **)&orig_MGCopyAnswer, &ok1);
        hook_sym("MGCopyAnswerWithError", (void *)new_MGCopyAnswerWithError, (void **)&orig_MGCopyAnswerWithError, &ok2);
        hook_sym("_CFCopySystemVersionDictionary", (void *)new_SVD, (void **)&orig_SVD, &ok3);
        IL("PerfInstall v0.2.0 ativo no installd | versao falsa=%s | ganchos: MG=%d MGErr=%d SVD=%d", gVer.UTF8String, ok1, ok2, ok3);
    }
}
