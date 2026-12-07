//! Regression tests for `zed-check::ffi` `#lost` enforcement on integer `Fd`
//! handles and `isolate: true` scalar `@foreign` declarations.

#![forbid(unsafe_code)]

use zed_check::ffi::{E_FFI_MISSING_LOST_ATOM, FfiTargetAbi, FfiViolation, check_unit_ffi};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

fn audit(src: &str) -> Vec<FfiViolation> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected syntax diagnostics: {:?}",
        parsed.errors
    );
    check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        FfiTargetAbi::SysVAmd64,
    )
    .violations
}

#[test]
fn foreign_fd_handle_requires_lost_atom() {
    let bad = r#"
@foreign("libc", "waitRead")
waitRead: (fd: Fd) -> i32;
"#;
    let vs = audit(bad);
    assert!(
        vs.iter().any(|v| v.code() == E_FFI_MISSING_LOST_ATOM),
        "expected MissingLostAtom for waitRead(fd: Fd), got {vs:?}"
    );

    let ok = r#"
@foreign("libc", "waitRead")
waitRead: (fd: Fd) -> i32 | #lost;
"#;
    assert!(audit(ok).is_empty(), "expected clean audit with #lost");
}

#[test]
fn foreign_isolate_true_scalar_requires_lost_atom() {
    let bad = r#"
@foreign("libm", "cos", isolate: true)
cos: (x: f64) -> f64;
"#;
    let vs = audit(bad);
    assert!(
        vs.iter().any(|v| v.code() == E_FFI_MISSING_LOST_ATOM),
        "expected MissingLostAtom for isolated cos, got {vs:?}"
    );

    let ok = r#"
@foreign("libm", "cos", isolate: true)
cos: (x: f64) -> f64 | #lost;
"#;
    assert!(audit(ok).is_empty(), "expected clean audit with #lost");
}
