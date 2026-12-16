//! Emits ISO C11 helper function definitions (`<prefix>_abi_hash`,
//! `<prefix>_str_of`, `<prefix>_str_cmp`, `<prefix>_free`, per-function arena
//! free helpers, and strict RFC 3629 UTF-8 validation) matching `<prefix>.h`
//! (`design/05-06 §§9.1(3), 9.1(5), 9.3(3)`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use crate::c_abi::CTypeArena;

use super::emit_wrapper::{is_str_elem_slice, resolve_step_leaf_type};
use super::plan::{BoundaryCheckKind, ExportManifest};

/// Emits C11 definitions for every canonical helper declared in `<prefix>.h`.
pub(super) fn emit_c_helper_bodies(
    out: &mut String,
    arena: &CTypeArena,
    manifest: &ExportManifest,
) {
    let pfx = &manifest.prefix;
    let upper = pfx.to_ascii_uppercase();

    let _ = writeln!(out, "const char *{pfx}_abi_hash(void) {{");
    let _ = writeln!(out, "    return {upper}_ABI_HASH;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "struct {pfx}_str {pfx}_str_of(const char *cstr) {{");
    let _ = writeln!(out, "    struct {pfx}_str s;");
    let _ = writeln!(out, "    s.len = cstr ? strlen(cstr) : 0U;");
    let _ = writeln!(out, "    s.ptr = cstr;");
    let _ = writeln!(out, "    return s;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "int {pfx}_str_cmp(struct {pfx}_str a, struct {pfx}_str b) {{"
    );
    let _ = writeln!(out, "    size_t n = a.len < b.len ? a.len : b.len;");
    let _ = writeln!(out, "    if (n > 0U && a.ptr != NULL && b.ptr != NULL) {{");
    let _ = writeln!(out, "        int c = memcmp(a.ptr, b.ptr, n);");
    let _ = writeln!(out, "        if (c != 0) {{ return c; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return (a.len > b.len) - (a.len < b.len);");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "void {pfx}_free(void *root) {{");
    let _ = writeln!(out, "    free(root);");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let needs_utf8 = manifest.functions.iter().any(|f| {
        f.boundary_checks.iter().any(|c| match c.kind {
            BoundaryCheckKind::Utf8AndTrailingNul => true,
            BoundaryCheckKind::NonNullAndAscendingKeys => {
                is_str_elem_slice(arena, resolve_step_leaf_type(arena, f, c), pfx, "items")
            }
            BoundaryCheckKind::NonNullPairAndAscendingKeys => {
                is_str_elem_slice(arena, resolve_step_leaf_type(arena, f, c), pfx, "keys")
            }
            _ => false,
        })
    });
    if needs_utf8 {
        emit_utf8_validator(out, pfx);
    }

    for f in &manifest.functions {
        if f.needs_arena_return {
            let r = &f.result_struct_name;
            let _ = writeln!(out, "void {r}_free(struct {r} *res) {{");
            let _ = writeln!(out, "    if (res != NULL && res->arena_root != NULL) {{");
            let _ = writeln!(out, "        {pfx}_free(res->arena_root);");
            let _ = writeln!(out, "        res->arena_root = NULL;");
            let _ = writeln!(out, "        res->arena_bytes = 0U;");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "}}");
            let _ = writeln!(out);
        }
    }
}

fn emit_utf8_validator(out: &mut String, pfx: &str) {
    let _ = writeln!(
        out,
        "static int {pfx}__valid_utf8(const uint8_t *p, size_t n) {{"
    );
    let _ = writeln!(out, "    size_t i = 0U;");
    let _ = writeln!(out, "    while (i < n) {{");
    let _ = writeln!(out, "        uint8_t b0 = p[i];");
    let _ = writeln!(out, "        if (b0 < 0x80U) {{");
    let _ = writeln!(out, "            i += 1U;");
    let _ = writeln!(out, "        }} else if (b0 >= 0xC2U && b0 <= 0xDFU) {{");
    let _ = writeln!(
        out,
        "            if (i + 1U >= n || (p[i + 1U] & 0xC0U) != 0x80U) {{ return 0; }}"
    );
    let _ = writeln!(out, "            i += 2U;");
    let _ = writeln!(out, "        }} else if (b0 >= 0xE0U && b0 <= 0xEFU) {{");
    let _ = writeln!(out, "            if (i + 2U >= n) {{ return 0; }}");
    let _ = writeln!(out, "            uint8_t b1 = p[i + 1U];");
    let _ = writeln!(out, "            uint8_t b2 = p[i + 2U];");
    let _ = writeln!(
        out,
        "            if ((b1 & 0xC0U) != 0x80U || (b2 & 0xC0U) != 0x80U) {{ return 0; }}"
    );
    let _ = writeln!(
        out,
        "            if ((b0 == 0xE0U && b1 < 0xA0U) || (b0 == 0xEDU && b1 >= 0xA0U)) {{ return 0; }}"
    );
    let _ = writeln!(out, "            i += 3U;");
    let _ = writeln!(out, "        }} else if (b0 >= 0xF0U && b0 <= 0xF4U) {{");
    let _ = writeln!(out, "            if (i + 3U >= n) {{ return 0; }}");
    let _ = writeln!(out, "            uint8_t b1 = p[i + 1U];");
    let _ = writeln!(out, "            uint8_t b2 = p[i + 2U];");
    let _ = writeln!(out, "            uint8_t b3 = p[i + 3U];");
    let _ = writeln!(
        out,
        "            if ((b1 & 0xC0U) != 0x80U || (b2 & 0xC0U) != 0x80U || (b3 & 0xC0U) != 0x80U) {{ return 0; }}"
    );
    let _ = writeln!(
        out,
        "            if ((b0 == 0xF0U && b1 < 0x90U) || (b0 == 0xF4U && b1 >= 0x90U)) {{ return 0; }}"
    );
    let _ = writeln!(out, "            i += 4U;");
    let _ = writeln!(out, "        }} else {{");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 1;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
}
