// pmhelper - servico root do PerfModule.
// - le config.txt (pasta PerfModule-Logs) e mantem a lista de apps do upscaler
// - leva a config para o container de cada app da lista
// - traz de volta os logs e o estado da guarda de falhas
// - chave geral: DESATIVAR.txt / REATIVAR.txt na pasta de logs
// - lista os apps instalados (apps_instalados.txt) para descobrir bundle ids

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <ctype.h>
#include <unistd.h>
#include <errno.h>
#include <time.h>
#include <signal.h>
#include <dirent.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/select.h>
#include <notify.h>
#include <sys/types.h>
#include <CoreFoundation/CoreFoundation.h>

#define VERSAO "0.3.2"
#define MAXAPPS 16
#define FILTRO "/var/jb/Library/MobileSubstrate/DynamicLibraries/PerfUpscale.plist"
#define ESTADO_DIR "/var/jb/var/mobile/Library/PerfModule"
#define ESTADO_ARQ "/var/jb/var/mobile/Library/PerfModule/estado"
#define PLACEHOLDER "com.rhuan.perfmodule.nenhum"
#define FILTRO_INSTALL "/var/jb/Library/MobileSubstrate/DynamicLibraries/PerfInstall.plist"
#define INSTALL_CONF "/var/jb/var/mobile/Library/PerfModule/install.conf"
#define INSTALL_LOG "/var/tmp/pm-installd.log"
#define PLACEHOLDER_EXE "pm-nenhum-processo"
#define PREFS_A "/var/mobile/Library/Preferences/com.rhuan.perfmodule.plist"
#define PREFS_B "/var/jb/var/mobile/Library/Preferences/com.rhuan.perfmodule.plist"
#define NOTIF_PREFS "com.rhuan.perfmodule/changed"
#define CICLO_S 60
#define RESCAN_S 300
#define APPS_A_CADA_S 600

static volatile sig_atomic_t g_stop = 0;
static char g_out[512] = "";
static char g_apps[MAXAPPS][160];
static int g_napps = 0;
static char g_cont[MAXAPPS][512];
static int g_off = 0;
static int g_installd = 0;
static int g_scan_abriu = 0, g_scan_dirs = 0, g_scan_ok = 0;
static char g_near[MAXAPPS][200];
static time_t g_prefs_mtime = 0;
static char g_ios[32] = "18.0";
static time_t g_cfg_mtime = 0, g_last_scan = 0, g_last_apps = 0;

static void on_sig(int s) { (void)s; g_stop = 1; }

// ---------- utilidades ----------
static void mkdir_p(const char *path) {
    char tmp[512];
    snprintf(tmp, sizeof tmp, "%s", path);
    for (char *p = tmp + 1; *p; p++) {
        if (*p == '/') {
            *p = 0;
            mkdir(tmp, 0755);
            *p = '/';
        }
    }
    mkdir(tmp, 0755);
}

static void own(const char *p) { chown(p, 501, 501); }

static FILE *open_out(const char *fname, const char *mode) {
    char p[640];
    snprintf(p, sizeof p, "%s/%s", g_out, fname);
    FILE *f = fopen(p, mode);
    if (f) own(p);
    return f;
}

static int copy_file(const char *src, const char *dst, off_t maxsz) {
    struct stat st;
    if (stat(src, &st) != 0 || st.st_size > maxsz) return -1;
    FILE *a = fopen(src, "rb");
    if (!a) return -1;
    FILE *b = fopen(dst, "wb");
    if (!b) { fclose(a); return -1; }
    char buf[8192];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, a)) > 0) fwrite(buf, 1, n, b);
    fclose(a);
    fclose(b);
    own(dst);
    return 0;
}

static int copy_if_newer(const char *src, const char *dst) {
    struct stat a, b;
    if (stat(src, &a) != 0) return -1;
    if (stat(dst, &b) == 0 && b.st_mtime >= a.st_mtime && b.st_size == a.st_size) return 0;
    return copy_file(src, dst, 2 * 1024 * 1024);
}

static void fmt_time(time_t t, char *buf, size_t n) {
    struct tm tmv;
    localtime_r(&t, &tmv);
    strftime(buf, n, "%d/%m %H:%M:%S", &tmv);
}

static void escolher_saida(void) {
    const char *base = "/var/mobile/Containers/Shared/AppGroup";
    const char *needle = "group.com.apple.FileProvider.LocalStorage";
    DIR *d = opendir(base);
    if (d) {
        struct dirent *e;
        while ((e = readdir(d))) {
            if (e->d_name[0] == '.') continue;
            char meta[700];
            snprintf(meta, sizeof meta, "%s/%s/.com.apple.mobile_container_manager.metadata.plist", base, e->d_name);
            FILE *f = fopen(meta, "rb");
            if (!f) continue;
            char buf[8192];
            size_t n = fread(buf, 1, sizeof buf, f);
            fclose(f);
            if (memmem(buf, n, needle, strlen(needle))) {
                snprintf(g_out, sizeof g_out, "%s/%s/File Provider Storage/Downloads/PerfModule-Logs", base, e->d_name);
                break;
            }
        }
        closedir(d);
    }
    if (g_out[0]) {
        mkdir_p(g_out);
        struct stat st;
        if (stat(g_out, &st) != 0 || !S_ISDIR(st.st_mode)) g_out[0] = 0;
    }
    if (!g_out[0]) {
        snprintf(g_out, sizeof g_out, "/var/mobile/Documents/PerfModule-Logs");
        mkdir_p(g_out);
    }
    own(g_out);
}

// ---------- plist (Info.plist e metadata de containers) ----------
static CFDictionaryRef read_plist(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    rewind(f);
    if (n <= 0 || n > 4 * 1024 * 1024) { fclose(f); return NULL; }
    UInt8 *buf = malloc((size_t)n);
    if (!buf) { fclose(f); return NULL; }
    size_t got = fread(buf, 1, (size_t)n, f);
    fclose(f);
    CFDataRef data = CFDataCreate(NULL, buf, (CFIndex)got);
    free(buf);
    if (!data) return NULL;
    CFPropertyListRef p = CFPropertyListCreateWithData(NULL, data, kCFPropertyListImmutable, NULL, NULL);
    CFRelease(data);
    if (p && CFGetTypeID(p) != CFDictionaryGetTypeID()) { CFRelease(p); return NULL; }
    return (CFDictionaryRef)p;
}

static int dict_str(CFDictionaryRef d, const char *key, char *out, size_t n) {
    CFStringRef k = CFStringCreateWithCString(NULL, key, kCFStringEncodingUTF8);
    CFTypeRef v = CFDictionaryGetValue(d, k);
    CFRelease(k);
    if (!v || CFGetTypeID(v) != CFStringGetTypeID()) return 0;
    return CFStringGetCString((CFStringRef)v, out, (CFIndex)n, kCFStringEncodingUTF8) ? 1 : 0;
}

// ---------- lista de apps instalados ----------
static void listar_apps(void) {
    FILE *out = open_out("apps_instalados.txt", "w");
    if (!out) return;
    fputs("bundle id | nome | executavel\n", out);
    const char *base = "/var/containers/Bundle/Application";
    DIR *d = opendir(base);
    if (d) {
        struct dirent *e;
        while ((e = readdir(d))) {
            if (e->d_name[0] == '.') continue;
            char sub[600];
            snprintf(sub, sizeof sub, "%s/%s", base, e->d_name);
            DIR *d2 = opendir(sub);
            if (!d2) continue;
            struct dirent *e2;
            while ((e2 = readdir(d2))) {
                size_t l = strlen(e2->d_name);
                if (l < 5 || strcmp(e2->d_name + l - 4, ".app") != 0) continue;
                char ip[900];
                snprintf(ip, sizeof ip, "%s/%s/Info.plist", sub, e2->d_name);
                CFDictionaryRef p = read_plist(ip);
                if (!p) continue;
                char bid[200] = "", nome[200] = "", exe[200] = "";
                dict_str(p, "CFBundleIdentifier", bid, sizeof bid);
                if (!dict_str(p, "CFBundleDisplayName", nome, sizeof nome)) dict_str(p, "CFBundleName", nome, sizeof nome);
                dict_str(p, "CFBundleExecutable", exe, sizeof exe);
                if (bid[0]) fprintf(out, "%s | %s | %s\n", bid, nome, exe);
                CFRelease(p);
            }
            closedir(d2);
        }
        closedir(d);
    }
    fclose(out);
}

// ---------- config ----------
static int id_valido(const char *s) {
    size_t n = strlen(s);
    if (n < 3 || n > 150) return 0;
    if (strncmp(s, "com.apple.", 10) == 0) return 0;
    for (size_t i = 0; i < n; i++)
        if (!(isalnum((unsigned char)s[i]) || s[i] == '.' || s[i] == '-' || s[i] == '_')) return 0;
    return 1;
}

static void escrever_config_padrao(const char *path) {
    FILE *f = fopen(path, "w");
    if (!f) return;
    fputs("# PerfModule - configuracao do upscaler\n"
          "# Edite, salve e abra o jogo de novo (o servico leva a config para o app em ate 1 minuto).\n"
          "#\n"
          "# ativo: sim ou nao\n"
          "ativo=sim\n"
          "# modo: screen (padrao, mais compativel), view ou layer\n"
          "modo=screen\n"
          "# escala da resolucao: 0.5 a 1.0 (0.75 = 75% da resolucao)\n"
          "escala=0.75\n"
          "# apps: bundle ids separados por virgula (veja apps_instalados.txt). Maximo 16.\n"
          "apps=\n"
          "# installd: sim ou nao (EXPERIMENTAL). Faz o instalador aceitar apps que exigem iOS mais novo.\n"
          "# Depois de mudar, faca Reboot Userspace pelo Dopamine.\n"
          "installd=nao\n"
          "# ios_falso: versao que o instalador vai enxergar (use a que o app exige)\n"
          "ios_falso=18.0\n", f);
    fclose(f);
    own(path);
}

// config criada por versao anterior: acrescenta as chaves novas sem mexer no resto
static void garantir_chaves_novas(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) return;
    char buf[8192];
    size_t n = fread(buf, 1, sizeof buf - 1, f);
    fclose(f);
    buf[n] = 0;
    if (strstr(buf, "installd=")) return;
    f = fopen(path, "a");
    if (!f) return;
    fputs("\n# installd: sim ou nao (EXPERIMENTAL). Faz o instalador aceitar apps que exigem iOS mais novo.\n"
          "# Depois de mudar, faca Reboot Userspace pelo Dopamine.\n"
          "installd=nao\n"
          "# ios_falso: versao que o instalador vai enxergar (use a que o app exige)\n"
          "ios_falso=18.0\n", f);
    fclose(f);
}

// devolve 1 se a config mudou (ou foi lida pela primeira vez)
static int ler_config(int forcar) {
    char path[640];
    snprintf(path, sizeof path, "%s/config.txt", g_out);
    if (access(path, F_OK) != 0) escrever_config_padrao(path);
    garantir_chaves_novas(path);
    struct stat st;
    if (stat(path, &st) != 0) return 0;
    if (!forcar && st.st_mtime == g_cfg_mtime) return 0;
    g_cfg_mtime = st.st_mtime;

    FILE *f = fopen(path, "r");
    if (!f) return 0;
    g_napps = 0;
    g_installd = 0;
    snprintf(g_ios, sizeof g_ios, "18.0");
    char line[2048];
    while (fgets(line, sizeof line, f)) {
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '#' || *p == '\n' || *p == 0) continue;
        char *eq = strchr(p, '=');
        if (!eq) continue;
        *eq = 0;
        char *key = p, *val = eq + 1;
        char *k2 = key + strlen(key);
        while (k2 > key && isspace((unsigned char)k2[-1])) *--k2 = 0;
        while (*val == ' ' || *val == '\t') val++;
        char *v2 = val + strlen(val);
        while (v2 > val && isspace((unsigned char)v2[-1])) *--v2 = 0;
        if (strcmp(key, "apps") == 0) {
            char *save = NULL;
            for (char *tok = strtok_r(val, ",; ", &save); tok && g_napps < MAXAPPS; tok = strtok_r(NULL, ",; ", &save)) {
                if (id_valido(tok)) snprintf(g_apps[g_napps++], sizeof g_apps[0], "%s", tok);
            }
        } else if (strcmp(key, "installd") == 0) {
            g_installd = (val[0] == 's' || val[0] == 'S' || val[0] == '1');
        } else if (strcmp(key, "ios_falso") == 0) {
            int ok = (strlen(val) >= 2 && strlen(val) <= 12);
            for (const char *c = val; *c && ok; c++)
                if (!(isdigit((unsigned char)*c) || *c == '.')) ok = 0;
            if (ok) snprintf(g_ios, sizeof g_ios, "%s", val);
        }
    }
    fclose(f);
    return 1;
}

// ---------- painel em Ajustes (preferencias) ----------
// O painel grava com.rhuan.perfmodule.plist; aqui isso vira o config.txt que os apps leem.
typedef struct { char ids[MAXAPPS][160]; int n; } AppAcc;

static void cb_app(const void *k, const void *v, void *ctx) {
    AppAcc *a = (AppAcc *)ctx;
    if (!k || CFGetTypeID(k) != CFStringGetTypeID()) return;
    char key[260];
    if (!CFStringGetCString((CFStringRef)k, key, sizeof key, kCFStringEncodingUTF8)) return;
    if (strncmp(key, "app.", 4) != 0) return;
    int on = v && CFGetTypeID(v) == CFBooleanGetTypeID() && CFBooleanGetValue((CFBooleanRef)v);
    if (!on) return;
    const char *id = key + 4;
    if (!id_valido(id) || a->n >= MAXAPPS) return;
    for (int i = 0; i < a->n; i++)
        if (strcmp(a->ids[i], id) == 0) return;
    snprintf(a->ids[a->n++], sizeof a->ids[0], "%s", id);
}

static int dict_bool(CFDictionaryRef d, const char *key, int def) {
    CFStringRef k = CFStringCreateWithCString(NULL, key, kCFStringEncodingUTF8);
    CFTypeRef v = CFDictionaryGetValue(d, k);
    CFRelease(k);
    if (!v) return def;
    if (CFGetTypeID(v) == CFBooleanGetTypeID()) return CFBooleanGetValue((CFBooleanRef)v) ? 1 : 0;
    if (CFGetTypeID(v) == CFNumberGetTypeID()) {
        int x = def;
        CFNumberGetValue((CFNumberRef)v, kCFNumberIntType, &x);
        return x != 0;
    }
    return def;
}

static double dict_num(CFDictionaryRef d, const char *key, double def) {
    CFStringRef k = CFStringCreateWithCString(NULL, key, kCFStringEncodingUTF8);
    CFTypeRef v = CFDictionaryGetValue(d, k);
    CFRelease(k);
    if (v && CFGetTypeID(v) == CFNumberGetTypeID()) {
        double x = def;
        CFNumberGetValue((CFNumberRef)v, kCFNumberDoubleType, &x);
        return x;
    }
    return def;
}

static const char *prefs_path(time_t *mt) {
    struct stat a, b;
    int ha = stat(PREFS_A, &a) == 0, hb = stat(PREFS_B, &b) == 0;
    if (!ha && !hb) return NULL;
    if (ha && (!hb || a.st_mtime >= b.st_mtime)) { *mt = a.st_mtime; return PREFS_A; }
    *mt = b.st_mtime;
    return PREFS_B;
}

// devolve 1 se leu preferencias novas e reescreveu o config.txt
static int gerar_config_de_prefs(int forcar) {
    time_t mt = 0;
    const char *p = prefs_path(&mt);
    if (!p) return 0;
    if (!forcar && mt == g_prefs_mtime) return 0;
    CFDictionaryRef d = read_plist(p);
    if (!d) return 0;
    g_prefs_mtime = mt;

    int ativo = dict_bool(d, "ativo", 1);
    int inst = dict_bool(d, "installd", 0);
    double esc = dict_num(d, "escala", 0.75);
    if (esc < 0.5 || esc > 1.0) esc = 0.75;
    char modo[16] = "screen", ios[32] = "18.0", manual[1024] = "";
    char tmp[32] = "";
    if (dict_str(d, "modo", tmp, sizeof tmp)) {
        if (strcmp(tmp, "layer") == 0) snprintf(modo, sizeof modo, "layer");
        else if (strcmp(tmp, "view") == 0) snprintf(modo, sizeof modo, "view");
    }
    if (dict_str(d, "ios_falso", tmp, sizeof tmp)) {
        int ok = (strlen(tmp) >= 2 && strlen(tmp) <= 12);
        for (const char *c = tmp; *c && ok; c++)
            if (!(isdigit((unsigned char)*c) || *c == '.')) ok = 0;
        if (ok) snprintf(ios, sizeof ios, "%s", tmp);
    }
    dict_str(d, "app_manual", manual, sizeof manual);

    AppAcc acc;
    memset(&acc, 0, sizeof acc);
    CFDictionaryApplyFunction(d, cb_app, &acc);
    char *save = NULL;
    for (char *tok = strtok_r(manual, ",; \t\n", &save); tok && acc.n < MAXAPPS; tok = strtok_r(NULL, ",; \t\n", &save)) {
        if (!id_valido(tok)) continue;
        int dup = 0;
        for (int i = 0; i < acc.n; i++)
            if (strcmp(acc.ids[i], tok) == 0) dup = 1;
        if (!dup) snprintf(acc.ids[acc.n++], sizeof acc.ids[0], "%s", tok);
    }
    CFRelease(d);

    FILE *f = open_out("config.txt", "w");
    if (!f) return 0;
    fputs("# Gerado pelo painel PerfModule (Ajustes). Mude la, nao aqui: este arquivo e reescrito.\n", f);
    fprintf(f, "ativo=%s\n", ativo ? "sim" : "nao");
    fprintf(f, "modo=%s\n", modo);
    fprintf(f, "escala=%.2f\n", esc);
    fputs("apps=", f);
    for (int i = 0; i < acc.n; i++) fprintf(f, "%s%s", i ? "," : "", acc.ids[i]);
    fputc('\n', f);
    fprintf(f, "installd=%s\n", inst ? "sim" : "nao");
    fprintf(f, "ios_falso=%s\n", ios);
    fclose(f);
    return 1;
}

// ---------- filtro de injecao ----------
static void escrever_filtro(void) {
    char xml[4096];
    int n = snprintf(xml, sizeof xml,
                     "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
                     "<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n"
                     "<plist version=\"1.0\">\n<dict>\n\t<key>Filter</key>\n\t<dict>\n\t\t<key>Bundles</key>\n\t\t<array>\n");
    if (g_off || g_napps == 0) {
        n += snprintf(xml + n, sizeof xml - n, "\t\t\t<string>%s</string>\n", PLACEHOLDER);
    } else {
        for (int i = 0; i < g_napps; i++) n += snprintf(xml + n, sizeof xml - n, "\t\t\t<string>%s</string>\n", g_apps[i]);
    }
    n += snprintf(xml + n, sizeof xml - n, "\t\t</array>\n\t</dict>\n</dict>\n</plist>\n");

    char old[4096];
    FILE *f = fopen(FILTRO, "r");
    if (f) {
        size_t got = fread(old, 1, sizeof old - 1, f);
        old[got] = 0;
        fclose(f);
        if (strcmp(old, xml) == 0) return;
    }
    f = fopen(FILTRO, "w");
    if (!f) return;
    fwrite(xml, 1, (size_t)n, f);
    fclose(f);
    chmod(FILTRO, 0644);
}

// ---------- installd ----------
static void escrever_se_diferente(const char *path, const char *conteudo, mode_t modo) {
    char old[4096];
    FILE *f = fopen(path, "r");
    if (f) {
        size_t got = fread(old, 1, sizeof old - 1, f);
        old[got] = 0;
        fclose(f);
        if (strcmp(old, conteudo) == 0) return;
    }
    f = fopen(path, "w");
    if (!f) return;
    fputs(conteudo, f);
    fclose(f);
    chmod(path, modo);
}

static void escrever_install(void) {
    int ligado = g_installd && !g_off;
    char xml[2048];
    snprintf(xml, sizeof xml,
             "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
             "<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n"
             "<plist version=\"1.0\">\n<dict>\n\t<key>Filter</key>\n\t<dict>\n\t\t<key>Executables</key>\n\t\t<array>\n"
             "\t\t\t<string>%s</string>\n\t\t</array>\n\t</dict>\n</dict>\n</plist>\n",
             ligado ? "installd" : PLACEHOLDER_EXE);
    escrever_se_diferente(FILTRO_INSTALL, xml, 0644);
    mkdir_p(ESTADO_DIR);
    char conf[128];
    snprintf(conf, sizeof conf, "ios_falso=%s\n", g_ios);
    escrever_se_diferente(INSTALL_CONF, conf, 0644);
}

static void coletar_log_install(void) {
    char dst[640];
    snprintf(dst, sizeof dst, "%s/installd.log", g_out);
    copy_if_newer(INSTALL_LOG, dst);
}

// logs do instalador do iOS (erros de instalacao) e crashes dos servicos de instalacao
static int g_inst_copias = 0;
static void coletar_logs_instalacao(void) {
    char dd[640];
    snprintf(dd, sizeof dd, "%s/instalacao", g_out);
    int criada = 0;
    const char *dirs[] = { "/var/installd/Library/Logs/MobileInstallation", "/var/mobile/Library/Logs/MobileInstallation", NULL };
    for (int k = 0; dirs[k]; k++) {
        DIR *d = opendir(dirs[k]);
        if (!d) continue;
        struct dirent *e;
        while ((e = readdir(d))) {
            if (strncmp(e->d_name, "mobile_installation.log", 23) != 0) continue;
            if (!criada) { mkdir(dd, 0755); own(dd); criada = 1; }
            char src[800], dst2[900];
            snprintf(src, sizeof src, "%s/%s", dirs[k], e->d_name);
            snprintf(dst2, sizeof dst2, "%s/%d-%s", dd, k, e->d_name);
            copy_if_newer(src, dst2);
        }
        closedir(d);
    }
    const char *cr = "/var/mobile/Library/Logs/CrashReporter";
    DIR *d = opendir(cr);
    if (!d) return;
    struct dirent *e;
    while ((e = readdir(d)) && g_inst_copias < 30) {
        const char *n = e->d_name;
        if (strncmp(n, "installd", 8) && strncmp(n, "appstored", 9) && strncmp(n, "itunesstored", 12) && strncmp(n, "containermanagerd", 17))
            continue;
        if (!strstr(n, ".ips")) continue;
        if (!criada) { mkdir(dd, 0755); own(dd); criada = 1; }
        char src[800], dst2[900];
        snprintf(src, sizeof src, "%s/%s", cr, n);
        snprintf(dst2, sizeof dst2, "%s/%s", dd, n);
        if (access(dst2, F_OK) == 0) continue;
        if (copy_file(src, dst2, 2 * 1024 * 1024) == 0) g_inst_copias++;
    }
    closedir(d);
}

// ---------- containers dos apps ----------
static void achar_containers(void) {
    for (int i = 0; i < MAXAPPS; i++) { g_cont[i][0] = 0; g_near[i][0] = 0; }
    g_scan_abriu = 0; g_scan_dirs = 0; g_scan_ok = 0;
    const char *base = "/var/mobile/Containers/Data/Application";
    DIR *d = opendir(base);
    g_last_scan = time(NULL);
    if (!d) return;
    g_scan_abriu = 1;
    struct dirent *e;
    while ((e = readdir(d))) {
        if (e->d_name[0] == '.') continue;
        g_scan_dirs++;
        char meta[700];
        snprintf(meta, sizeof meta, "%s/%s/.com.apple.mobile_container_manager.metadata.plist", base, e->d_name);
        CFDictionaryRef p = read_plist(meta);
        if (!p) continue;
        g_scan_ok++;
        char id[200] = "";
        dict_str(p, "MCMMetadataIdentifier", id, sizeof id);
        CFRelease(p);
        for (int i = 0; i < g_napps; i++) {
            if (strcmp(id, g_apps[i]) == 0) {
                snprintf(g_cont[i], sizeof g_cont[i], "%s/%s", base, e->d_name);
                continue;
            }
            // pista para diagnostico: ids de container parecidos com o do app
            const char *last = strrchr(g_apps[i], '.');
            if (last && strlen(last + 1) >= 4 && id[0] && !g_near[i][0] && strcasestr(id, last + 1))
                snprintf(g_near[i], sizeof g_near[i], "%s", id);
        }
    }
    closedir(d);
}

static int dir_existe(const char *p) {
    struct stat st;
    return stat(p, &st) == 0 && S_ISDIR(st.st_mode);
}

static void propagar_config(void) {
    char src[640];
    snprintf(src, sizeof src, "%s/config.txt", g_out);
    for (int i = 0; i < g_napps; i++) {
        if (!g_cont[i][0]) continue;
        char caches[700], dir[760], dst[800];
        snprintf(caches, sizeof caches, "%s/Library/Caches", g_cont[i]);
        if (!dir_existe(caches)) continue;   // app ainda nunca abriu
        snprintf(dir, sizeof dir, "%s/PerfModule", caches);
        mkdir(dir, 0755);
        own(dir);
        snprintf(dst, sizeof dst, "%s/config.txt", dir);
        copy_file(src, dst, 64 * 1024);
    }
}

static void coletar_logs(void) {
    char up[640];
    snprintf(up, sizeof up, "%s/upscale", g_out);
    int criada = 0;
    for (int i = 0; i < g_napps; i++) {
        if (!g_cont[i][0]) continue;
        if (!criada) { mkdir(up, 0755); own(up); criada = 1; }
        char s1[800], d1[900], s2[800], d2[900];
        snprintf(s1, sizeof s1, "%s/Library/Caches/PerfModule/perfmod.log", g_cont[i]);
        snprintf(d1, sizeof d1, "%s/%s.log", up, g_apps[i]);
        snprintf(s2, sizeof s2, "%s/Library/Caches/PerfModule/guard.txt", g_cont[i]);
        snprintf(d2, sizeof d2, "%s/%s.guard.txt", up, g_apps[i]);
        copy_if_newer(s1, d1);
        copy_if_newer(s2, d2);
    }
}

static void limpar_guardas(void) {
    for (int i = 0; i < g_napps; i++) {
        if (!g_cont[i][0]) continue;
        char p[800];
        snprintf(p, sizeof p, "%s/Library/Caches/PerfModule/guard.txt", g_cont[i]);
        unlink(p);
    }
}

// ---------- chave geral e estado ----------
static int existe_ctl(const char *nome) {
    char p[640];
    snprintf(p, sizeof p, "%s/%s", g_out, nome);
    return access(p, F_OK) == 0;
}
static void apagar_ctl(const char *nome) {
    char p[640];
    snprintf(p, sizeof p, "%s/%s", g_out, nome);
    unlink(p);
}

static void ler_estado(void) {
    FILE *f = fopen(ESTADO_ARQ, "r");
    g_off = 0;
    if (f) {
        char b[16] = "";
        if (fgets(b, sizeof b, f) && strncmp(b, "off", 3) == 0) g_off = 1;
        fclose(f);
    }
}
static void salvar_estado(void) {
    mkdir_p(ESTADO_DIR);
    FILE *f = fopen(ESTADO_ARQ, "w");
    if (f) { fputs(g_off ? "off\n" : "on\n", f); fclose(f); }
}

static void escrever_estado_txt(void) {
    FILE *f = open_out("ESTADO.txt", "w");
    if (!f) return;
    char t[32];
    fmt_time(time(NULL), t, sizeof t);
    fprintf(f, "PerfModule helper v%s | atualizado: %s\n", VERSAO, t);
    fprintf(f, "chave geral: %s\n", g_off ? "DESATIVADO (crie REATIVAR.txt para ligar)" : "ligado");
    fprintf(f, "installd: %s (ios_falso=%s)\n", (g_installd && !g_off) ? "LIGADO" : "desligado", g_ios);
    fprintf(f, "apps na lista: %d\n\n", g_napps);
    for (int i = 0; i < g_napps; i++) {
        fprintf(f, "- %s\n", g_apps[i]);
        if (!g_cont[i][0]) {
            fprintf(f, "    container: nao encontrado | pasta de containers aberta: %s | pastas: %d | metadados lidos: %d%s%s\n",
                    g_scan_abriu ? "sim" : "NAO", g_scan_dirs, g_scan_ok, g_near[i][0] ? " | id parecido: " : "", g_near[i]);
            continue;
        }
        char gp[900];
        snprintf(gp, sizeof gp, "%s/Library/Caches/PerfModule/guard.txt", g_cont[i]);
        FILE *g = fopen(gp, "r");
        if (!g) { fputs("    guarda: sem registro (ainda nao abriu com o upscaler)\n", f); continue; }
        char line[256];
        while (fgets(line, sizeof line, g)) fprintf(f, "    %s", line);
        fclose(g);
    }
    fclose(f);
}

static void escrever_leiame(void) {
    FILE *f = open_out("LEIA-ME-UPSCALE.txt", "w");
    if (!f) return;
    fputs("PerfModule - upscaler\n\n"
          "config.txt          -> gerado pelo painel em Ajustes > PerfModule (sem painel, voce pode editar a mao)\n"
          "apps_instalados.txt -> bundle ids dos apps instalados (para preencher 'apps=')\n"
          "ESTADO.txt          -> chave geral e estado da guarda de falhas por app\n"
          "upscale/            -> logs de cada app (resolucao real do desenho, FPS medio a cada 5 s)\n"
          "installd.log        -> o que o instalador consultou sobre a versao do iOS (so com installd=sim)\n\n"
          "CHAVE GERAL (a prova de falhas):\n"
          "  DESATIVAR.txt -> crie este arquivo aqui (duplique este LEIA-ME e renomeie) para desligar\n"
          "                   o upscaler em TODOS os apps. Vale na proxima abertura de cada app.\n"
          "  REATIVAR.txt  -> liga de novo e limpa a guarda de falhas dos apps.\n"
          "Se um jogo falhar 3 aberturas seguidas, o upscaler se desliga sozinho so para ele.\n", f);
    fclose(f);
}

int main(void) {
    signal(SIGTERM, on_sig);
    signal(SIGINT, on_sig);
    escolher_saida();
    ler_estado();
    escrever_leiame();
    listar_apps();
    g_last_apps = time(NULL);

    int nfd = -1, ntok = 0;
    if (notify_register_file_descriptor(NOTIF_PREFS, &nfd, 0, &ntok) != 0) nfd = -1;

    int primeira = 1;
    while (!g_stop) {
        int forcar = primeira;
        if (existe_ctl("DESATIVAR.txt")) {
            g_off = 1;
            salvar_estado();
            apagar_ctl("DESATIVAR.txt");
            forcar = 1;
        }
        if (existe_ctl("REATIVAR.txt")) {
            g_off = 0;
            salvar_estado();
            apagar_ctl("REATIVAR.txt");
            achar_containers();
            limpar_guardas();
            forcar = 1;
        }
        int do_painel = gerar_config_de_prefs(forcar);
        int mudou = ler_config(forcar || do_painel);
        time_t agora = time(NULL);
        if (mudou || forcar) {
            escrever_filtro();
            escrever_install();
            achar_containers();
            propagar_config();
        } else if (difftime(agora, g_last_scan) >= RESCAN_S) {
            achar_containers();
            propagar_config();
        }
        coletar_logs();
        coletar_log_install();
        coletar_logs_instalacao();
        escrever_estado_txt();
        if (difftime(agora, g_last_apps) >= APPS_A_CADA_S) {
            listar_apps();
            g_last_apps = agora;
        }
        primeira = 0;
        if (!g_stop) {
            if (nfd >= 0) {
                fd_set rf;
                FD_ZERO(&rf);
                FD_SET(nfd, &rf);
                struct timeval tv = { CICLO_S, 0 };
                int r = select(nfd + 1, &rf, NULL, NULL, &tv);
                if (r > 0) {
                    int t;
                    if (read(nfd, &t, sizeof t) > 0) sleep(2);   // da tempo do cfprefsd gravar o arquivo
                }
            } else {
                sleep(CICLO_S);
            }
        }
    }
    return 0;
}
