/*
 * Minimal portable shim for Apple mDNSResponder's `mdns_strict.h`, supplying
 * only the two helper macros referenced by `dnssd_ipc.c`.
 */

#ifndef MDNS_STRICT_H
#define MDNS_STRICT_H

#ifndef mdns_require_quiet
#define mdns_require_quiet(ASSERTION, LABEL) \
    do {                                     \
        if (!(ASSERTION)) {                  \
            goto LABEL;                      \
        }                                    \
    } while (0)
#endif

#ifndef mdns_assign
#define mdns_assign(PTR, VALUE) \
    do {                        \
        if ((PTR) != NULL) {    \
            *(PTR) = (VALUE);   \
        }                       \
    } while (0)
#endif

#endif /* MDNS_STRICT_H */
