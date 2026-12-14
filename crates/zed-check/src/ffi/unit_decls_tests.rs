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
ok_ref: (i64) -> i64[0..10];
"#;
    let mut syms = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), bad_src, &mut syms, SyntaxMode::DotAssign);
    let report = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &syms,
        FfiTargetAbi::SysVAmd64,
    );
    assert_eq!(report.violations.len(), 2);
    assert!(report.violations.iter().all(|v| matches!(
        v,
        FfiViolation::InvalidAttr { detail, .. }
            if detail.contains("bare library name or normalized absolute path")
    )));
    assert_eq!(report.verified_imports.len(), 2);
}
