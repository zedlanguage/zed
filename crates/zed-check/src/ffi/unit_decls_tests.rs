//! Unit tests for `@foreign` library path validation in [`super`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use super::is_valid_foreign_library_spec;
use crate::ffi::{FfiTargetAbi, FfiViolation, check_unit_ffi};

#[test]
fn foreign_library_spec_rejects_relative_slashes_traversal_and_backslashes() {
    for bad in [
        "",
        ".",
        "..",
        "./evil.so",
        "../evil.so",
        "sub/evil.so",
        "/tmp/../evil.so",
        "/tmp/./evil.so",
        "/tmp//evil.so",
        "/tmp/",
        "/",
        "evil\\bad.so",
        "bad:colon",
    ] {
        assert!(!is_valid_foreign_library_spec(bad), "accepted {bad:?}");
    }
    for good in ["c", "m", "sqlite3", "libm.so.6", "/usr/lib/libm.so.6"] {
        assert!(is_valid_foreign_library_spec(good), "rejected {good}");
    }

    let bad_src = r#"
@foreign("./evil.so", "pwn")
pwn_rel: (i64) -> i64;

@foreign("../evil.so", "pwn2")
pwn_trav: (i64) -> i64;

@foreign("/usr/lib/libm.so.6", "labs")
ok_abs: (i64) -> i64;

@foreign("/usr/lib/libm.so.6", "bounded")
ok_ref: (i64) -> i64[0..10] | #ffiRangeError;

@foreign("c", "bad_sig")
bad_not_arrow: i64;

@foreign("", "missing_lib")
bad_empty_lib: (i64) -> i64;

@cryptosafe
@foreign("c", "no_crypto")
bad_crypto: (i64) -> i64;

@foreign(pure: true)
effect_only: (i64) -> i64;

struct PlainPair { a: i64, b: i64 };
struct OuterPair { inner: PlainPair, tag: i32 };

@export("c")
export_ok(p: OuterPair) -> OuterPair = p;

@export("c")
export_no_ret(x: i64) = x;

@export("c")
export_untyped(x) -> i64 = x;

@export("c")
export_mixed(x: i64) -> i64 | #bad = x;

@export("other")
export_non_c(x: i64) -> i64 = x;
"#;
    let mut syms = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), bad_src, &mut syms, SyntaxMode::DotAssign);
    let report = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &syms,
        FfiTargetAbi::SysVAmd64,
    );
    let bad_path_count = report
        .violations
        .iter()
        .filter(|v| {
            matches!(
                v,
                FfiViolation::InvalidAttr { detail, .. }
                    if detail.contains("bare library name or normalized absolute path")
            )
        })
        .count();
    assert_eq!(bad_path_count, 2);
    assert!(report.violations.len() >= 8);
    assert_eq!(report.verified_imports.len(), 1);
    assert_eq!(report.verified_exports.len(), 1);
}
