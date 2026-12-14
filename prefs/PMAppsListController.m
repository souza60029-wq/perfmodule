#import "PMAppsListController.h"
#import <Preferences/PSSpecifier.h>
#import <objc/message.h>

#define PM_DOMAIN @"com.rhuan.perfmodule"
#define PM_NOTIFY @"com.rhuan.perfmodule/changed"

// Lista os apps instalados pelo usuario (nome + bundle id) via LaunchServices.
static NSArray<NSDictionary *> *PMInstalledApps(void) {
    NSMutableArray *out = [NSMutableArray array];
    Class cls = NSClassFromString(@"LSApplicationWorkspace");
    if (!cls) return out;
    id ws = ((id (*)(id, SEL))objc_msgSend)(cls, NSSelectorFromString(@"defaultWorkspace"));
    if (!ws) return out;
    NSArray *proxies = ((id (*)(id, SEL))objc_msgSend)(ws, NSSelectorFromString(@"allInstalledApplications"));
    for (id p in proxies) {
        NSString *bid = ((id (*)(id, SEL))objc_msgSend)(p, NSSelectorFromString(@"applicationIdentifier"));
        NSString *name = ((id (*)(id, SEL))objc_msgSend)(p, NSSelectorFromString(@"localizedName"));
        NSString *type = ((id (*)(id, SEL))objc_msgSend)(p, NSSelectorFromString(@"applicationType"));
        if (![bid isKindOfClass:[NSString class]] || !bid.length) continue;
        if ([bid hasPrefix:@"com.apple."]) continue;
        if ([type isKindOfClass:[NSString class]] && ![type isEqualToString:@"User"]) continue;
        if (![name isKindOfClass:[NSString class]] || !name.length) name = bid;
        [out addObject:@{ @"id": bid, @"name": name }];
    }
    [out sortUsingComparator:^NSComparisonResult(NSDictionary *a, NSDictionary *b) {
        return [a[@"name"] caseInsensitiveCompare:b[@"name"]];
    }];
    return out;
}

@implementation PMAppsListController

- (NSArray *)specifiers {
    if (!_specifiers) {
        NSMutableArray *specs = [NSMutableArray array];

        PSSpecifier *g = [PSSpecifier groupSpecifierWithName:@"Apps que recebem o upscaler"];
        [g setProperty:@"Só os apps ligados são afetados (máximo 16). Vale na próxima abertura do app. Jogos Metal costumam ser os que ganham FPS." forKey:@"footerText"];
        [specs addObject:g];

        NSArray *apps = PMInstalledApps();
        for (NSDictionary *a in apps) {
            PSSpecifier *s = [PSSpecifier preferenceSpecifierNamed:a[@"name"]
                                                            target:self
                                                               set:@selector(setPreferenceValue:specifier:)
                                                               get:@selector(readPreferenceValue:)
                                                            detail:nil
                                                              cell:PSSwitchCell
                                                              edit:nil];
            [s setProperty:PM_DOMAIN forKey:@"defaults"];
            [s setProperty:[@"app." stringByAppendingString:a[@"id"]] forKey:@"key"];
            [s setProperty:@NO forKey:@"default"];
            [s setProperty:PM_NOTIFY forKey:@"PostNotification"];
            [specs addObject:s];
        }

        PSSpecifier *g2 = [PSSpecifier groupSpecifierWithName:apps.count ? @"Outros apps" : @"Lista indisponível"];
        [g2 setProperty:(apps.count
                             ? @"Se um app não aparece acima, digite o bundle id dele (separe vários por vírgula)."
                             : @"Não consegui listar os apps instalados. Digite os bundle ids (separe vários por vírgula). A lista completa fica em apps_instalados.txt na pasta PerfModule-Logs.")
                 forKey:@"footerText"];
        [specs addObject:g2];

        PSSpecifier *m = [PSSpecifier preferenceSpecifierNamed:@"Bundle ids"
                                                        target:self
                                                           set:@selector(setPreferenceValue:specifier:)
                                                           get:@selector(readPreferenceValue:)
                                                        detail:nil
                                                          cell:PSEditTextCell
                                                          edit:nil];
        [m setProperty:PM_DOMAIN forKey:@"defaults"];
        [m setProperty:@"app_manual" forKey:@"key"];
        [m setProperty:@"com.empresa.app" forKey:@"placeholder"];
        [m setProperty:PM_NOTIFY forKey:@"PostNotification"];
        [specs addObject:m];

        _specifiers = specs;
    }
    return _specifiers;
}

@end
