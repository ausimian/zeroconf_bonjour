/*
 * Minimal portable shim for Apple mDNSResponder's `general.h`, supplying only
 * the two macros referenced by `dnssd_ipc.h` and `dnssd_ipc.c` so the
 * test-only C wire verification harness compiles identically on macOS and
 * Linux with `-std=c11` and no platform SDK dependencies.
 */

#ifndef MDNS_GENERAL_H
#define MDNS_GENERAL_H

#ifndef MDNS_STATIC_ARRAY_PARAM
#define MDNS_STATIC_ARRAY_PARAM static
#endif

#ifndef MDNS_UUID_SIZE
#define MDNS_UUID_SIZE 16
#endif

#endif /* MDNS_GENERAL_H */
