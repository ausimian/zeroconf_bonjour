/*
 * Test-only C wire-format verification harness for Zeroconf.Bonjour.
 *
 * Compiles strictly in `Mix.env() == :test` on both macOS and Linux against
 * Apple's open-source `dnssd_ipc.h` / `dnssd_ipc.c` / `dns_sd.h`.
 */

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "dnssd_ipc.h"

/* Compile-time ABI assertions against Apple's dnssd_ipc.h */
_Static_assert(sizeof(client_context_t) == 8, "client_context_t must be 8 bytes");
_Static_assert(sizeof(ipc_msg_hdr) == 28, "ipc_msg_hdr must be 28 bytes");
_Static_assert(offsetof(ipc_msg_hdr, version) == 0, "version offset must be 0");
_Static_assert(offsetof(ipc_msg_hdr, datalen) == 4, "datalen offset must be 4");
_Static_assert(offsetof(ipc_msg_hdr, ipc_flags) == 8, "ipc_flags offset must be 8");
_Static_assert(offsetof(ipc_msg_hdr, op) == 12, "op offset must be 12");
_Static_assert(offsetof(ipc_msg_hdr, client_context) == 16, "client_context offset must be 16");
_Static_assert(offsetof(ipc_msg_hdr, reg_index) == 24, "reg_index offset must be 24");

static int check_eq_u64(const char *name, uint64_t actual, uint64_t expected) {
    if (actual != expected) {
        fprintf(stderr, "ABI mismatch for %s: actual=%llu expected=%llu\n",
                name, (unsigned long long)actual, (unsigned long long)expected);
        return 1;
    }
    return 0;
}

static int check_eq_i64(const char *name, int64_t actual, int64_t expected) {
    if (actual != expected) {
        fprintf(stderr, "ABI mismatch for %s: actual=%lld expected=%lld\n",
                name, (long long)actual, (long long)expected);
        return 1;
    }
    return 0;
}

static int cmd_abi(void) {
    int fails = 0;

    /* Header layout and version */
    fails += check_eq_u64("sizeof(ipc_msg_hdr)", sizeof(ipc_msg_hdr), 28);
    fails += check_eq_u64("sizeof(client_context_t)", sizeof(client_context_t), 8);
    fails += check_eq_u64("offsetof(version)", offsetof(ipc_msg_hdr, version), 0);
    fails += check_eq_u64("offsetof(datalen)", offsetof(ipc_msg_hdr, datalen), 4);
    fails += check_eq_u64("offsetof(ipc_flags)", offsetof(ipc_msg_hdr, ipc_flags), 8);
    fails += check_eq_u64("offsetof(op)", offsetof(ipc_msg_hdr, op), 12);
    fails += check_eq_u64("offsetof(client_context)", offsetof(ipc_msg_hdr, client_context), 16);
    fails += check_eq_u64("offsetof(reg_index)", offsetof(ipc_msg_hdr, reg_index), 24);
    fails += check_eq_u64("VERSION", VERSION, 1);
    fails += check_eq_u64("TXT_RECORD_INDEX", TXT_RECORD_INDEX, 0xFFFFFFFFU);

    /* IPC flags */
    fails += check_eq_u64("IPC_FLAGS_NOREPLY", IPC_FLAGS_NOREPLY, 0x1U);
    fails += check_eq_u64("IPC_FLAGS_TRAILING_TLVS", IPC_FLAGS_TRAILING_TLVS, 0x2U);
    fails += check_eq_u64("IPC_FLAGS_NOERRSD", IPC_FLAGS_NOERRSD, 0x4U);

    /* request_op_t */
    fails += check_eq_u64("request_op_none", request_op_none, 0);
    fails += check_eq_u64("connection_request", connection_request, 1);
    fails += check_eq_u64("reg_record_request", reg_record_request, 2);
    fails += check_eq_u64("remove_record_request", remove_record_request, 3);
    fails += check_eq_u64("enumeration_request", enumeration_request, 4);
    fails += check_eq_u64("reg_service_request", reg_service_request, 5);
    fails += check_eq_u64("browse_request", browse_request, 6);
    fails += check_eq_u64("resolve_request", resolve_request, 7);
    fails += check_eq_u64("query_request", query_request, 8);
    fails += check_eq_u64("reconfirm_record_request", reconfirm_record_request, 9);
    fails += check_eq_u64("add_record_request", add_record_request, 10);
    fails += check_eq_u64("update_record_request", update_record_request, 11);
    fails += check_eq_u64("addrinfo_request", addrinfo_request, 15);
    fails += check_eq_u64("cancel_request", cancel_request, 63);

    /* reply_op_t */
    fails += check_eq_u64("enumeration_reply_op", enumeration_reply_op, 64);
    fails += check_eq_u64("reg_service_reply_op", reg_service_reply_op, 65);
    fails += check_eq_u64("browse_reply_op", browse_reply_op, 66);
    fails += check_eq_u64("resolve_reply_op", resolve_reply_op, 67);
    fails += check_eq_u64("query_reply_op", query_reply_op, 68);
    fails += check_eq_u64("reg_record_reply_op", reg_record_reply_op, 69);
    fails += check_eq_u64("getproperty_reply_op", getproperty_reply_op, 70);
    fails += check_eq_u64("port_mapping_reply_op", port_mapping_reply_op, 71);
    fails += check_eq_u64("addrinfo_reply_op", addrinfo_reply_op, 72);
    fails += check_eq_u64("async_error_op", async_error_op, 73);

    /* kDNSServiceFlags */
    fails += check_eq_u64("kDNSServiceFlagsMoreComing", kDNSServiceFlagsMoreComing, 0x1U);
    fails += check_eq_u64("kDNSServiceFlagsAdd", kDNSServiceFlagsAdd, 0x2U);
    fails += check_eq_u64("kDNSServiceFlagsDefault", kDNSServiceFlagsDefault, 0x4U);
    fails += check_eq_u64("kDNSServiceFlagsNoAutoRename", kDNSServiceFlagsNoAutoRename, 0x8U);
    fails += check_eq_u64("kDNSServiceFlagsShared", kDNSServiceFlagsShared, 0x10U);
    fails += check_eq_u64("kDNSServiceFlagsUnique", kDNSServiceFlagsUnique, 0x20U);
    fails += check_eq_u64("kDNSServiceFlagsBrowseDomains", kDNSServiceFlagsBrowseDomains, 0x40U);
    fails += check_eq_u64("kDNSServiceFlagsRegistrationDomains", kDNSServiceFlagsRegistrationDomains, 0x80U);
    fails += check_eq_u64("kDNSServiceFlagsLongLivedQuery", kDNSServiceFlagsLongLivedQuery, 0x100U);
    fails += check_eq_u64("kDNSServiceFlagsAllowRemoteQuery", kDNSServiceFlagsAllowRemoteQuery, 0x200U);
    fails += check_eq_u64("kDNSServiceFlagsForceMulticast", kDNSServiceFlagsForceMulticast, 0x400U);
    fails += check_eq_u64("kDNSServiceFlagsKnownUnique", kDNSServiceFlagsKnownUnique, 0x800U);
    fails += check_eq_u64("kDNSServiceFlagsReturnIntermediates", kDNSServiceFlagsReturnIntermediates, 0x1000U);
    fails += check_eq_u64("kDNSServiceFlagsShareConnection", kDNSServiceFlagsShareConnection, 0x4000U);
    fails += check_eq_u64("kDNSServiceFlagsSuppressUnusable", kDNSServiceFlagsSuppressUnusable, 0x8000U);
    fails += check_eq_u64("kDNSServiceFlagsTimeout", kDNSServiceFlagsTimeout, 0x10000U);
    fails += check_eq_u64("kDNSServiceFlagsIncludeP2P", kDNSServiceFlagsIncludeP2P, 0x20000U);
    fails += check_eq_u64("kDNSServiceFlagsIncludeAWDL", kDNSServiceFlagsIncludeAWDL, 0x100000U);
    fails += check_eq_u64("kDNSServiceFlagsUnicastResponse", kDNSServiceFlagsUnicastResponse, 0x400000U);

    /* Protocols, RR class & types */
    fails += check_eq_u64("kDNSServiceProtocol_IPv4", kDNSServiceProtocol_IPv4, 0x01U);
    fails += check_eq_u64("kDNSServiceProtocol_IPv6", kDNSServiceProtocol_IPv6, 0x02U);
    fails += check_eq_u64("kDNSServiceClass_IN", kDNSServiceClass_IN, 1U);
    fails += check_eq_u64("kDNSServiceType_A", kDNSServiceType_A, 1U);
    fails += check_eq_u64("kDNSServiceType_CNAME", kDNSServiceType_CNAME, 5U);
    fails += check_eq_u64("kDNSServiceType_PTR", kDNSServiceType_PTR, 12U);
    fails += check_eq_u64("kDNSServiceType_TXT", kDNSServiceType_TXT, 16U);
    fails += check_eq_u64("kDNSServiceType_AAAA", kDNSServiceType_AAAA, 28U);
    fails += check_eq_u64("kDNSServiceType_SRV", kDNSServiceType_SRV, 33U);
    fails += check_eq_u64("kDNSServiceType_ANY", kDNSServiceType_ANY, 255U);

    /* Error codes */
    fails += check_eq_i64("kDNSServiceErr_NoError", kDNSServiceErr_NoError, 0);
    fails += check_eq_i64("kDNSServiceErr_Unknown", kDNSServiceErr_Unknown, -65537);
    fails += check_eq_i64("kDNSServiceErr_NoSuchName", kDNSServiceErr_NoSuchName, -65538);
    fails += check_eq_i64("kDNSServiceErr_NoMemory", kDNSServiceErr_NoMemory, -65539);
    fails += check_eq_i64("kDNSServiceErr_BadParam", kDNSServiceErr_BadParam, -65540);
    fails += check_eq_i64("kDNSServiceErr_BadReference", kDNSServiceErr_BadReference, -65541);
    fails += check_eq_i64("kDNSServiceErr_BadState", kDNSServiceErr_BadState, -65542);
    fails += check_eq_i64("kDNSServiceErr_BadFlags", kDNSServiceErr_BadFlags, -65543);
    fails += check_eq_i64("kDNSServiceErr_Unsupported", kDNSServiceErr_Unsupported, -65544);
    fails += check_eq_i64("kDNSServiceErr_AlreadyRegistered", kDNSServiceErr_AlreadyRegistered, -65547);
    fails += check_eq_i64("kDNSServiceErr_NameConflict", kDNSServiceErr_NameConflict, -65548);
    fails += check_eq_i64("kDNSServiceErr_Invalid", kDNSServiceErr_Invalid, -65549);
    fails += check_eq_i64("kDNSServiceErr_Incompatible", kDNSServiceErr_Incompatible, -65551);
    fails += check_eq_i64("kDNSServiceErr_BadInterfaceIndex", kDNSServiceErr_BadInterfaceIndex, -65552);
    fails += check_eq_i64("kDNSServiceErr_Refused", kDNSServiceErr_Refused, -65553);
    fails += check_eq_i64("kDNSServiceErr_NoSuchRecord", kDNSServiceErr_NoSuchRecord, -65554);
    fails += check_eq_i64("kDNSServiceErr_ServiceNotRunning", kDNSServiceErr_ServiceNotRunning, -65563);
    fails += check_eq_i64("kDNSServiceErr_Timeout", kDNSServiceErr_Timeout, -65568);
    fails += check_eq_i64("kDNSServiceErr_DefunctConnection", kDNSServiceErr_DefunctConnection, -65569);
    fails += check_eq_i64("kDNSServiceErr_PolicyDenied", kDNSServiceErr_PolicyDenied, -65570);

    if (fails != 0) {
        return 1;
    }
    printf("ABI_OK\n");
    return 0;
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static uint8_t *decode_hex(const char *hex, size_t *out_len) {
    size_t hex_len = strlen(hex);
    if (hex_len % 2 != 0) {
        return NULL;
    }
    size_t len = hex_len / 2;
    uint8_t *buf = (uint8_t *)malloc(len > 0 ? len : 1);
    if (!buf) {
        return NULL;
    }
    for (size_t i = 0; i < len; i++) {
        int hi = hex_val(hex[2 * i]);
        int lo = hex_val(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) {
            free(buf);
            return NULL;
        }
        buf[i] = (uint8_t)((hi << 4) | lo);
    }
    *out_len = len;
    return buf;
}

static void print_hex_field(const char *key, const uint8_t *data, size_t len) {
    printf("%s=", key);
    for (size_t i = 0; i < len; i++) {
        printf("%02x", data[i]);
    }
    printf("\n");
}

static void print_str_hex_field(const char *key, const char *str) {
    print_hex_field(key, (const uint8_t *)str, strlen(str));
}

static int cmd_decode(const char *hex, int expect_ctrl_path) {
    size_t total_len = 0;
    uint8_t *buf = decode_hex(hex, &total_len);
    if (!buf) {
        fprintf(stderr, "invalid hex input\n");
        return 2;
    }
    if (total_len < sizeof(ipc_msg_hdr)) {
        fprintf(stderr, "packet shorter than 28-byte ipc_msg_hdr (%zu bytes)\n", total_len);
        free(buf);
        return 3;
    }

    ipc_msg_hdr hdr;
    memcpy(&hdr, buf, sizeof(ipc_msg_hdr));
    ConvertHeaderBytes(&hdr);

    if (sizeof(ipc_msg_hdr) + (size_t)hdr.datalen != total_len) {
        fprintf(stderr, "datalen mismatch: hdr.datalen=%u total_len=%zu\n", hdr.datalen, total_len);
        free(buf);
        return 4;
    }

    uint8_t ctx_bytes[8];
    memcpy(ctx_bytes, &hdr.client_context, 8);

    printf("version=%u\n", hdr.version);
    printf("datalen=%u\n", hdr.datalen);
    printf("ipc_flags=%u\n", hdr.ipc_flags);
    printf("op=%u\n", hdr.op);
    print_hex_field("client_context", ctx_bytes, 8);
    printf("reg_index=%u\n", hdr.reg_index);

    const uint8_t *ptr = buf + sizeof(ipc_msg_hdr);
    const uint8_t *end = buf + total_len;

    if (expect_ctrl_path && !(hdr.ipc_flags & IPC_FLAGS_NOERRSD)) {
        char ctrl_path[256];
        if (get_string(&ptr, end, ctrl_path, sizeof(ctrl_path)) < 0) {
            fprintf(stderr, "failed to read ctrl_path\n");
            free(buf);
            return 5;
        }
        print_str_hex_field("ctrl_path", ctrl_path);
    }

    switch (hdr.op) {
        case connection_request:
        case cancel_request:
            break;

        case reg_service_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            char name[256], regtype[1024], domain[1024], host[1024];
            if (get_string(&ptr, end, name, sizeof(name)) < 0 ||
                get_string(&ptr, end, regtype, sizeof(regtype)) < 0 ||
                get_string(&ptr, end, domain, sizeof(domain)) < 0 ||
                get_string(&ptr, end, host, sizeof(host)) < 0) {
                fprintf(stderr, "failed to read reg_service strings\n");
                free(buf);
                return 6;
            }
            uint16_t port = get_uint16(&ptr, end);
            uint16_t txt_len = get_uint16(&ptr, end);
            const uint8_t *txt = get_rdata(&ptr, end, txt_len);
            if (!ptr || (!txt && txt_len > 0)) {
                fprintf(stderr, "failed to read reg_service tail\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            print_str_hex_field("name", name);
            print_str_hex_field("regtype", regtype);
            print_str_hex_field("domain", domain);
            print_str_hex_field("host", host);
            printf("port=%u\n", port);
            printf("txt_len=%u\n", txt_len);
            print_hex_field("txt_record", txt, txt_len);
            break;
        }

        case browse_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            char regtype[1024], domain[1024];
            if (get_string(&ptr, end, regtype, sizeof(regtype)) < 0 ||
                get_string(&ptr, end, domain, sizeof(domain)) < 0 || !ptr) {
                fprintf(stderr, "failed to read browse_request\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            print_str_hex_field("regtype", regtype);
            print_str_hex_field("domain", domain);
            break;
        }

        case resolve_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            char name[256], regtype[1024], domain[1024];
            if (get_string(&ptr, end, name, sizeof(name)) < 0 ||
                get_string(&ptr, end, regtype, sizeof(regtype)) < 0 ||
                get_string(&ptr, end, domain, sizeof(domain)) < 0 || !ptr) {
                fprintf(stderr, "failed to read resolve_request\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            print_str_hex_field("name", name);
            print_str_hex_field("regtype", regtype);
            print_str_hex_field("domain", domain);
            break;
        }

        case addrinfo_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            uint32_t protocol = get_uint32(&ptr, end);
            char hostname[1024];
            if (get_string(&ptr, end, hostname, sizeof(hostname)) < 0 || !ptr) {
                fprintf(stderr, "failed to read addrinfo_request\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            printf("protocol=%u\n", protocol);
            print_str_hex_field("hostname", hostname);
            break;
        }

        case query_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            char name[1024];
            if (get_string(&ptr, end, name, sizeof(name)) < 0) {
                fprintf(stderr, "failed to read query_request name\n");
                free(buf);
                return 6;
            }
            uint16_t rrtype = get_uint16(&ptr, end);
            uint16_t rrclass = get_uint16(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read query_request rrtype/rrclass\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            print_str_hex_field("name", name);
            printf("rr_type=%u\n", rrtype);
            printf("rr_class=%u\n", rrclass);
            break;
        }

        case enumeration_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read enumeration_request\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            break;
        }

        case reg_record_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            char fullname[1024];
            if (get_string(&ptr, end, fullname, sizeof(fullname)) < 0) {
                fprintf(stderr, "failed to read reg_record fullname\n");
                free(buf);
                return 6;
            }
            uint16_t rrtype = get_uint16(&ptr, end);
            uint16_t rrclass = get_uint16(&ptr, end);
            uint16_t rdlen = get_uint16(&ptr, end);
            const uint8_t *rdata = get_rdata(&ptr, end, rdlen);
            uint32_t ttl = get_uint32(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read reg_record tail\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            print_str_hex_field("fullname", fullname);
            printf("rr_type=%u\n", rrtype);
            printf("rr_class=%u\n", rrclass);
            printf("rdlen=%u\n", rdlen);
            print_hex_field("rdata", rdata, rdlen);
            printf("ttl=%u\n", ttl);
            break;
        }

        case add_record_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint16_t rrtype = get_uint16(&ptr, end);
            uint16_t rdlen = get_uint16(&ptr, end);
            const uint8_t *rdata = get_rdata(&ptr, end, rdlen);
            uint32_t ttl = get_uint32(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read add_record\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("rr_type=%u\n", rrtype);
            printf("rdlen=%u\n", rdlen);
            print_hex_field("rdata", rdata, rdlen);
            printf("ttl=%u\n", ttl);
            break;
        }

        case update_record_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint16_t rdlen = get_uint16(&ptr, end);
            const uint8_t *rdata = get_rdata(&ptr, end, rdlen);
            uint32_t ttl = get_uint32(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read update_record\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("rdlen=%u\n", rdlen);
            print_hex_field("rdata", rdata, rdlen);
            printf("ttl=%u\n", ttl);
            break;
        }

        case remove_record_request: {
            uint32_t flags = get_flags(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read remove_record\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            break;
        }

        case reconfirm_record_request: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            char fullname[1024];
            if (get_string(&ptr, end, fullname, sizeof(fullname)) < 0) {
                fprintf(stderr, "failed to read reconfirm_record fullname\n");
                free(buf);
                return 6;
            }
            uint16_t rrtype = get_uint16(&ptr, end);
            uint16_t rrclass = get_uint16(&ptr, end);
            uint16_t rdlen = get_uint16(&ptr, end);
            const uint8_t *rdata = get_rdata(&ptr, end, rdlen);
            if (!ptr) {
                fprintf(stderr, "failed to read reconfirm_record tail\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            print_str_hex_field("fullname", fullname);
            printf("rr_type=%u\n", rrtype);
            printf("rr_class=%u\n", rrclass);
            printf("rdlen=%u\n", rdlen);
            print_hex_field("rdata", rdata, rdlen);
            break;
        }

        case enumeration_reply_op: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            int32_t err = (int32_t)get_error_code(&ptr, end);
            char domain[1024];
            if (get_string(&ptr, end, domain, sizeof(domain)) < 0 || !ptr) {
                fprintf(stderr, "failed to read enumeration_reply\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            printf("error=%d\n", err);
            print_str_hex_field("domain", domain);
            break;
        }

        case reg_service_reply_op:
        case browse_reply_op: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            int32_t err = (int32_t)get_error_code(&ptr, end);
            char name[256], regtype[1024], domain[1024];
            if (get_string(&ptr, end, name, sizeof(name)) < 0 ||
                get_string(&ptr, end, regtype, sizeof(regtype)) < 0 ||
                get_string(&ptr, end, domain, sizeof(domain)) < 0 || !ptr) {
                fprintf(stderr, "failed to read service/browse reply\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            printf("error=%d\n", err);
            print_str_hex_field("name", name);
            print_str_hex_field("regtype", regtype);
            print_str_hex_field("domain", domain);
            break;
        }

        case resolve_reply_op: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            int32_t err = (int32_t)get_error_code(&ptr, end);
            char fullname[1024], target[1024];
            if (get_string(&ptr, end, fullname, sizeof(fullname)) < 0 ||
                get_string(&ptr, end, target, sizeof(target)) < 0) {
                fprintf(stderr, "failed to read resolve_reply strings\n");
                free(buf);
                return 6;
            }
            uint16_t port = get_uint16(&ptr, end);
            uint16_t txt_len = get_uint16(&ptr, end);
            const uint8_t *txt = get_rdata(&ptr, end, txt_len);
            if (!ptr) {
                fprintf(stderr, "failed to read resolve_reply tail\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            printf("error=%d\n", err);
            print_str_hex_field("fullname", fullname);
            print_str_hex_field("target", target);
            printf("port=%u\n", port);
            printf("txt_len=%u\n", txt_len);
            print_hex_field("txt_record", txt, txt_len);
            break;
        }

        case query_reply_op:
        case addrinfo_reply_op: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            int32_t err = (int32_t)get_error_code(&ptr, end);
            char name[1024];
            if (get_string(&ptr, end, name, sizeof(name)) < 0) {
                fprintf(stderr, "failed to read query/addrinfo reply name\n");
                free(buf);
                return 6;
            }
            uint16_t rrtype = get_uint16(&ptr, end);
            uint16_t rrclass = get_uint16(&ptr, end);
            uint16_t rdlen = get_uint16(&ptr, end);
            const uint8_t *rdata = get_rdata(&ptr, end, rdlen);
            uint32_t ttl = get_uint32(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read query/addrinfo reply tail\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            printf("error=%d\n", err);
            print_str_hex_field("name", name);
            printf("rr_type=%u\n", rrtype);
            printf("rr_class=%u\n", rrclass);
            printf("rdlen=%u\n", rdlen);
            print_hex_field("rdata", rdata, rdlen);
            printf("ttl=%u\n", ttl);
            break;
        }

        case reg_record_reply_op: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            int32_t err = (int32_t)get_error_code(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read reg_record_reply\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            printf("error=%d\n", err);
            break;
        }

        case async_error_op: {
            uint32_t flags = get_flags(&ptr, end);
            uint32_t ifi = get_uint32(&ptr, end);
            int32_t err = (int32_t)get_error_code(&ptr, end);
            char name[256], target[256];
            if (get_string(&ptr, end, name, sizeof(name)) < 0 ||
                get_string(&ptr, end, target, sizeof(target)) < 0) {
                fprintf(stderr, "failed to read async_error_op stub strings\n");
                free(buf);
                return 6;
            }
            uint16_t port = get_uint16(&ptr, end);
            uint16_t txt_len = get_uint16(&ptr, end);
            if (!ptr) {
                fprintf(stderr, "failed to read async_error_op stub tail\n");
                free(buf);
                return 6;
            }
            printf("flags=%u\n", flags);
            printf("interface_index=%u\n", ifi);
            printf("error=%d\n", err);
            printf("stub_port=%u\n", port);
            printf("stub_txt_len=%u\n", txt_len);
            break;
        }

        default:
            fprintf(stderr, "unsupported op %u\n", hdr.op);
            free(buf);
            return 7;
    }

    printf("remaining_bytes=%zu\n", (size_t)(end - ptr));
    free(buf);
    return 0;
}

static void emit_packet_hex(uint32_t op, uint32_t ipc_flags, const uint8_t ctx[8],
                            uint32_t reg_index, const uint8_t *payload, uint32_t datalen) {
    ipc_msg_hdr hdr;
    memset(&hdr, 0, sizeof(hdr));
    hdr.version = VERSION;
    hdr.datalen = datalen;
    hdr.ipc_flags = ipc_flags;
    hdr.op = op;
    memcpy(&hdr.client_context, ctx, 8);
    hdr.reg_index = reg_index;
    ConvertHeaderBytes(&hdr);

    const uint8_t *hdr_bytes = (const uint8_t *)&hdr;
    for (size_t i = 0; i < sizeof(hdr); i++) {
        printf("%02x", hdr_bytes[i]);
    }
    for (uint32_t i = 0; i < datalen; i++) {
        printf("%02x", payload[i]);
    }
    printf("\n");
}

static int cmd_emit_sample(const char *sample) {
    uint8_t buf[512];
    uint8_t *ptr = buf;
    const uint8_t *limit = buf + sizeof(buf);
    const uint8_t ctx[8] = {0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08};

    if (strcmp(sample, "resolve_reply_escaped") == 0) {
        const uint8_t txt[] = {0x05, 'v', '=', '1', '.', '0', 0x03, 't', 'l', 's'};
        put_flags(kDNSServiceFlagsMoreComing, &ptr);
        put_uint32(4, &ptr);
        put_error_code((uint32_t)kDNSServiceErr_NoError, &ptr);
        put_string("My\\.App\\032Name._http._tcp.local.", &ptr);
        put_string("macbook.local.", &ptr);
        put_uint16(4000, &ptr);
        put_uint16((uint16_t)sizeof(txt), &ptr);
        put_rdata(sizeof(txt), txt, &ptr);
        emit_packet_hex(resolve_reply_op, 0, ctx, 0, buf, (uint32_t)(ptr - buf));
        return 0;
    }

    if (strcmp(sample, "query_reply_trailing_tlvs") == 0) {
        const uint8_t rdata[] = {192, 168, 1, 50};
        int tlv_err = 0;
        put_flags(kDNSServiceFlagsAdd, &ptr);
        put_uint32(7, &ptr);
        put_error_code((uint32_t)kDNSServiceErr_NoError, &ptr);
        put_string("myalias.local.", &ptr);
        put_uint16(kDNSServiceType_A, &ptr);
        put_uint16(kDNSServiceClass_IN, &ptr);
        put_uint16((uint16_t)sizeof(rdata), &ptr);
        put_rdata(sizeof(rdata), rdata, &ptr);
        put_uint32(120, &ptr);
        /* Append genuine Apple IPC TLVs inside datalen */
        put_tlv_uint32(IPC_TLV_TYPE_SERVICE_ATTR_TIMESTAMP, 1700000000U, &ptr, limit);
        put_tlv_string(IPC_TLV_TYPE_SERVICE_ATTR_TRACKER_STR, "tracker.example.", &ptr, limit, &tlv_err);
        if (tlv_err != 0) {
            fprintf(stderr, "put_tlv_string failed\n");
            return 8;
        }
        emit_packet_hex(query_reply_op, IPC_FLAGS_TRAILING_TLVS, ctx, 0, buf, (uint32_t)(ptr - buf));
        return 0;
    }

    if (strcmp(sample, "addrinfo_reply_a") == 0) {
        const uint8_t ipv4[] = {10, 0, 1, 42};
        put_flags(kDNSServiceFlagsAdd, &ptr);
        put_uint32(5, &ptr);
        put_error_code((uint32_t)kDNSServiceErr_NoError, &ptr);
        put_string("host.local.", &ptr);
        put_uint16(kDNSServiceType_A, &ptr);
        put_uint16(kDNSServiceClass_IN, &ptr);
        put_uint16(4, &ptr);
        put_rdata(4, ipv4, &ptr);
        put_uint32(120, &ptr);
        emit_packet_hex(addrinfo_reply_op, 0, ctx, 0, buf, (uint32_t)(ptr - buf));
        return 0;
    }

    if (strcmp(sample, "addrinfo_reply_cname") == 0) {
        const uint8_t cname_rdata[] = {0x04, 'h', 'o', 's', 't', 0x05, 'l', 'o', 'c', 'a', 'l', 0x00};
        put_flags(kDNSServiceFlagsAdd, &ptr);
        put_uint32(5, &ptr);
        put_error_code((uint32_t)kDNSServiceErr_NoError, &ptr);
        put_string("alias.local.", &ptr);
        put_uint16(kDNSServiceType_CNAME, &ptr);
        put_uint16(kDNSServiceClass_IN, &ptr);
        put_uint16((uint16_t)sizeof(cname_rdata), &ptr);
        put_rdata(sizeof(cname_rdata), cname_rdata, &ptr);
        put_uint32(120, &ptr);
        emit_packet_hex(addrinfo_reply_op, 0, ctx, 0, buf, (uint32_t)(ptr - buf));
        return 0;
    }

    if (strcmp(sample, "async_error_conflict") == 0) {
        /* Exact uds_daemon.c returnAsyncErrorCode() 18-byte layout */
        put_flags(0, &ptr);
        put_uint32(0, &ptr);
        put_error_code((uint32_t)kDNSServiceErr_NameConflict, &ptr);
        put_string("", &ptr);
        put_string("", &ptr);
        put_uint16(0, &ptr);
        put_uint16(0, &ptr);
        emit_packet_hex(async_error_op, 0, ctx, 0, buf, (uint32_t)(ptr - buf));
        return 0;
    }

    fprintf(stderr, "unknown sample: %s\n", sample);
    return 9;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <abi|decode <hex> [--ctrl-path]|emit-sample <name>>\n", argv[0]);
        return 1;
    }

    if (strcmp(argv[1], "abi") == 0) {
        return cmd_abi();
    }
    if (strcmp(argv[1], "decode") == 0 && argc >= 3) {
        int expect_ctrl = (argc >= 4 && strcmp(argv[3], "--ctrl-path") == 0);
        return cmd_decode(argv[2], expect_ctrl);
    }
    if (strcmp(argv[1], "emit-sample") == 0 && argc >= 3) {
        return cmd_emit_sample(argv[2]);
    }

    fprintf(stderr, "invalid arguments\n");
    return 1;
}
