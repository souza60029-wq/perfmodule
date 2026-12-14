#import "PMRootListController.h"
#import <Preferences/PSSpecifier.h>

@implementation PMRootListController

- (NSArray *)specifiers {
    if (!_specifiers) {
        _specifiers = [self loadSpecifiersFromPlistName:@"Root" target:self];
    }
    return _specifiers;
}

@end
