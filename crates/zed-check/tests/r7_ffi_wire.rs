//! Coverage tests for wired `zed-check` FFI checking, linear handle flow
//! auditing, plain export structs, and ZIR/kernel `@foreign`/`@export("c")`
//! elaboration (`R7-03a`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::{
    elaborate_unit_checked, lower_unit_to_kernel, prune_uniform_excused_resolve_errors,
};
use zed_check::{CheckConfig, check_unit_with_config};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn check_src_mode(
    src: &str,
    mode: SyntaxMode,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let parsed = match mode {
        SyntaxMode::Legacy => parse_module(FileId(0), src, &mut interner),
        SyntaxMode::DotAssign => parse_module_with_mode(FileId(0), src, &mut interner, mode),
    };
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let mut resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    );
    prune_uniform_excused_resolve_errors(&parsed.arena, &typed, &interner, &mut resolved);
    (parsed, resolved, typed, interner)
}

#[test]
fn ffi_wire_all_prims_erased_plain_structs_and_elaboration() -> TestRes {
    let src = r#"
@foreign
@erased(ghost)
struct ErasedHdr {
    tag: u32,
    ghost: i64,
}

@foreign
struct OpaqueH {}

struct InnerC {
    x: f32,
    y: i16,
}

struct OuterC {
    inner: InnerC,
    n: usize,
}

struct NonCPlain {
    big: int,
}

@foreign("m", "all_scalars", commutes: #all)
c_all: (
    a: bool,
    b: i8,
    c: u8,
    d: i16,
    e: u16,
    f: i32,
    g: u32,
    h: i64,
    i: u64,
    j: isize,
    k: usize,
    l: f32,
    m: f64,
    fd: Fd
) -> () | #lost;

@foreign("m", "ret_bool")
c_bool: () -> bool;

@foreign("m", "ret_f32")
c_f32: (x: f32) -> f32;

@foreign("m", "ret_unit")
c_unit: () -> ();

@foreign("m", "ptr_ops")
c_ptrs: (p1: Ptr(u8), p2: Ptr(u8) | #none, h1: Ptr(OpaqueH) | #none) -> (Ptr(OpaqueH) | #none) | #lost;

@foreign("m", "raw_ptr_ret")
c_raw_ptr: () -> Ptr(u8) | #lost;

@foreign("m", "nullable_raw_ptr")
c_opt_ptr: () -> (Ptr(u8) | #none) | #lost;

@foreign("m", "auto_open")
c_auto_open: () -> (Ptr(OpaqueH) with release(c_auto_close)) | #lost;

@foreign("m", "auto_close")
c_auto_close: (h: Ptr(OpaqueH) with consumes()) -> () | #lost;

@foreign("m", "auto_raw_rel")
c_auto_raw: () -> (Ptr(OpaqueH) with release(raw_c_free)) | #lost;

@export("c", name: "outer_score")
export_outer(o: OuterC) -> i64 = 42;

@export("c")
export_erased(h: ErasedHdr) -> u32 = h.tag;

@export("rust")
non_c_export(x: i64) -> i64 = x;

main() -> i64 = {
    local _u = c_all(true, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1.5, 2.5, 3) else #lost -> ();
    local _b = c_bool();
    local _f = c_f32(1.0);
    local _v = c_unit();
    local _p = c_raw_ptr() else #lost -> 0;
    local _op = c_opt_ptr() else #lost -> #none;
    local _h = c_ptrs(_p, #none, #none) else #lost -> #none;
    local ah = c_auto_open() else #lost -> 0;
    local _rc = c_auto_close(ah) else #lost -> ();
    local ar = c_auto_raw() else #lost -> 0;
    local _rc2 = c_auto_close(ar) else #lost -> ();
    non_c_export(42)
};
"#;
    let (parsed, resolved, typed, interner) = check_src_mode(src, SyntaxMode::Legacy);
    assert!(
        !typed.has_errors(),
        "unexpected check errors: {:?}",
        typed.diags.as_slice()
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    assert!(!elab.module.foreign_imports.is_empty());
    assert_eq!(elab.module.c_exports.len(), 2);
    let kernel = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    assert!(kernel.entry.is_some());
    Ok(())
}

#[test]
fn ffi_wire_handles_flow_branches_dotassign_and_negative_controls() {
    let bad_src = r#"
@foreign
struct Sock {}

@foreign("c", "open_s")
open_s: () -> (Ptr(Sock) with mustConsume(by: [close_s], else: "close sock")) | #lost;

@foreign("c", "close_s")
close_s: (s: Ptr(Sock) with consumes(unless: #busy)) -> i32 | #busy | #lost;

@foreign("c", "open_auto_bad")
open_auto_bad: () -> (Ptr(Sock) with release(close_s)) | #lost;

@foreign("c", "bad_not_arrow")
bad_sig: i32;

@foreign("c", "bad_attr_types", isolate: "nope", commutes: 123)
bad_attrs: () -> i32;

struct NotC {
    x: int,
}

@export("c", name: 999)
bad_exp(n: NotC) -> i64 = 1;

top_val = {
    local s = open_s() else #lost -> 0;
    local x = if true {
        close_s(s) else #lost -> -1
    } else {
        0
    };
    x
};

main() -> i64 = {
    local s2 = open_s() else #lost -> 0;
    if false {
        close_s(s2) else _ -> -1;
    };
    open_s() else _ -> 0;
    local arr = [1, 2];
    local _n = arr.len();
    local tup = (1, 2);
    local neg = -1;
    local add = 1 + 2;
    local m = match true { true -> 1, false -> 2 };
    neg + add + m
};
"#;
    let (_, _, typed, _) = check_src_mode(bad_src, SyntaxMode::Legacy);
    assert!(typed.has_errors());
    let codes: Vec<&str> = typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.iter().any(|c| c.starts_with("E_FFI_")),
        "expected E_FFI_* diagnostics, got {codes:?}"
    );
    assert!(
        codes
            .iter()
            .any(|c| *c == "E_UNCONSUMED" || c.starts_with("E_FFI_")),
        "expected handle flow diagnostic, got {codes:?}"
    );

    // DotAssign mode: covers `Stmt::Decl` (`Decl::Bind`) and `Expr::Annotated` handle flow.
    let dot_src = r#"
@foreign
struct HandleD {}

@foreign("c", "open_d")
open_d: () -> (Ptr(HandleD) with mustConsume(by: [close_d], else: "close handle")) | #lost;

@foreign("c", "close_d")
close_d: (h: Ptr(HandleD) with consumes()) -> i32 | #lost;

main() -> i64 = {
    h = @inline(never) (open_d() else #lost -> 0);
    _r = close_d(h) else #lost -> -1;
    (a, _) = (1, 2);
    a
};
"#;
    let (_, _, dot_typed, _) = check_src_mode(dot_src, SyntaxMode::DotAssign);
    assert!(
        !dot_typed.has_errors(),
        "dotassign handle flow errors: {:?}",
        dot_typed.diags.as_slice()
    );

    // Legacy annotated `local` binds exercise `Stmt::Decl(Decl::Bind)` handle flow.
    let ann_legacy_src = r#"
@foreign
struct HandleL {}

@foreign("c", "open_l")
open_l: () -> (Ptr(HandleL) with mustConsume(by: [close_l], else: "close handle")) | #lost;

@foreign("c", "close_l")
close_l: (h: Ptr(HandleL) with consumes()) -> i32 | #lost;

main() -> i64 = {
    @inline(never)
    local h2 = open_l() else #lost -> 0;
    local _r2 = close_l(h2) else #lost -> -1;
    @inline(never)
    local (p0, _) = (1, 2);
    p0
};
"#;
    let (_, _, ann_typed, _) = check_src_mode(ann_legacy_src, SyntaxMode::Legacy);
    assert!(
        !ann_typed.has_errors(),
        "annotated legacy handle flow errors: {:?}",
        ann_typed.diags.as_slice()
    );
}
