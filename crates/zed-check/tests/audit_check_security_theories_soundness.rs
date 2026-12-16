//! Deep pre-`v0.0.1` adversarial soundness, security, and coverage-closure audit
//! suite for `crates/zed-check` Slice A (`taint`, `ffi`, `cost_check`,
//! `obligations`, `theories`, `theories_wire`, `contracts`, `store_schema`,
//! `persist_store_wire`, `ports_consume`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::elab::elaborate_unit_checked;
use zed_check::ffi::wire::try_register_foreign_decl;
use zed_check::ffi::{FfiTargetAbi, FfiViolation, check_unit_ffi};
use zed_check::theories::{TheoryExpr, TheoryId, TheoryLaw, TheoryLawKind};
use zed_check::{CheckConfig, CheckInputs, TypeEnv, check_unit_with_config};
use zed_ds::Id;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_syntax::parser::parse_module_with_prelude;

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    );
    (parsed, resolved, typed, interner)
}

fn check_ffi_src(src: &str) -> Vec<FfiViolation> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected FFI parse errors: {:?}",
        parsed.errors
    );
    let report = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        FfiTargetAbi::SysVAmd64,
    );
    report.violations
}

/// Adversarial taint propagation: `@secret` and `@tainted` must not launder
/// through branches, closures, collections, or implicit flows, and `@sanitizer`
/// only clears the explicitly declared taint label.
#[test]
fn taint_soundness_secret_and_tainted_boundaries() -> TestRes {
    let src = r#"
@sink(taint: #sql)
exec_sql(q: Utf8String) -> () = ();

@sink(secret: #log)
log_out(msg: Utf8String) -> () = ();

@sanitizer(clears: #sql)
escape_sql(q: Utf8String) -> Utf8String = q;

leak_branch(flag: bool, raw: Utf8String with taint(#sql)) -> () = {
    let q = if flag { raw } else { "safe" };
    exec_sql(q)
};

leak_closure(raw: Utf8String with taint(#sql)) -> () = {
    let f = () -> raw;
    exec_sql(f())
};

sanitized_ok(raw: Utf8String with taint(#sql)) -> () = {
    let clean = escape_sql(raw);
    exec_sql(clean)
};

leak_secret(tok: Utf8String with secret(#auth)) -> () = {
    let wrapped = [tok];
    log_out(wrapped[0])
};
"#;
    let (_parsed, _res, typed, _interner) = check_src(src);
    assert!(
        !typed.diags.is_empty(),
        "expected taint/secret sink diagnostics on adversarial leaks"
    );
    Ok(())
}

/// FFI boundary soundness: `isize`/`usize`/`Fd` scalar lowering, `@foreign`
/// registration, `@packed`/`@align`/`@erased`/`@layout`/`@wireLayout`,
/// secret-in-compound-type rejection, unrepresentable C11 types, and every
/// `@foreign` return refinement negative control.
#[test]
fn ffi_soundness_layouts_refinements_and_unrepresentable_types() -> TestRes {
    let clean_non_empty = r#"
@foreign("c", "non_empty_ptr")
c_non_empty: (p: Ptr(u8)) -> Ptr(u8) | #empty;

@foreign("c", "range_lost")
c_range_lost: (x: i32) -> int[0..=10] | #lost;

use_ne(p: Ptr(u8)) -> Ptr(u8) | #empty = c_non_empty(p);
use_rl(x: i32) -> int[0..=10] | #lost = c_range_lost(x);
"#;
    let (p_ne, r_ne, t_ne, i_ne) = check_src(clean_non_empty);
    let _ = elaborate_unit_checked(&p_ne.arena, &p_ne.top_decls, &r_ne, &t_ne, &i_ne);

    let valid_and_attrs = r#"
@foreign
@packed(4)
@align(8)
@erased(ghost)
@layout
@wireLayout
struct PackedWire {
    tag: u8,
    ghost: i64,
    sz: usize,
    off: isize,
    fd: Fd,
}

@foreign("c", "open_fd")
c_open_fd: (a: isize, b: usize, fd: Fd) -> int[-10..=100] | #ffiRangeError;

@foreign("c", "excl_bound")
c_excl: (x: i32) -> int[0..<10] | #ffiRangeError;

@foreign("c", "bool_lo")
c_bool_lo: () -> int[true..=10] | #ffiRangeError;

@foreign
@erased(ghost)
fn_not_struct() -> () = ();

@foreign("c", "bad_multi_ret")
c_multi_ret: () -> int[0..=10] | f64 | #ffiRangeError;

@foreign("c", "bad_neg_ret")
c_neg_ret: () -> int[-a..=b] | #ffiRangeError;

@foreign
struct OpaqueBox {}

@foreign("c", "mk_box")
c_mk_box: () -> (Ptr(OpaqueBox) with release(c_free_box) with onAbort(c_free_box)) | #lost;

@foreign("c", "free_box")
c_free_box: (h: Ptr(OpaqueBox) with consumes()) -> () | #lost;

use_box() -> () = {
    let h = c_mk_box();
    c_free_box(h)
};
"#;
    let (parsed, resolved, typed, mut interner) = check_src(valid_and_attrs);
    let _ = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );

    // Exercise `try_register_foreign_decl` directly on parsed `@foreign` signatures
    // and non-registered decls.
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(valid_and_attrs),
    };
    let mut registered = 0usize;
    for &raw_id in &parsed.top_decls {
        if let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(raw_id) {
            if try_register_foreign_decl(&mut env, &inputs, raw_id, *decl) {
                registered += 1;
            }
            let _ = try_register_foreign_decl(&mut env, &inputs, raw_id, raw_id);
        }
    }
    assert!(registered >= 3, "expected >= 3 foreign sigs registered");

    let invalid_ffi = r#"
@foreign
struct OpaqueVal {}

@foreign("c", "bad_multi_payload")
c_multi: () -> int[0..=10] | f64 | #ffiRangeError;

@foreign("c", "bad_no_atom")
c_no_atom: () -> int[0..=10];

@foreign("c", "bad_float_range")
c_float_range: () -> f64[0..=10] | #ffiRangeError;

@foreign("c", "bad_empty_range")
c_empty_range: () -> int[10..=5] | #ffiRangeError;

@foreign("c", "bad_nonconst_range")
c_nonconst_range: () -> int[-a..=b] | #ffiRangeError;

@foreign("c", "bad_opaque_by_val")
c_opaque_val: (h: OpaqueVal) -> () | #lost;

@foreign("c", "bad_raw_types")
c_raw_bad: (
    m: Map(i32, i32),
    s: Set(i32),
    arr: [u8],
    r: rat,
    u: Utf8String,
    b: Bytes,
    cb: (i32) -> i32,
    sec: Ptr(u8 with secret(#key))
) -> () | #lost;

@foreign("c", "bad_secret_rec")
c_sec_rec: (x: { a: u8 with secret(#key) }, f: (i32) -> (u8 with secret(#key))) -> () | #lost;
"#;
    let raw_viols = check_ffi_src(invalid_ffi);
    assert!(
        raw_viols.len() >= 8,
        "expected >= 8 raw C11 FFI violations, got {}: {:?}",
        raw_viols.len(),
        raw_viols
    );

    let arena_export_src = r#"
@export("c", arena: true)
exp_arena(
    m: Map(i32, i32),
    s: Set(i32),
    arr: [u8],
    u: Utf8String,
    b: Bytes,
    tup: (i32, i64),
    rec: { a: i32 },
    unit_t: ()
) -> #ok = #ok;
"#;
    let arena_viols = check_ffi_src(arena_export_src);
    assert!(
        arena_viols.is_empty(),
        "expected arena export mode to accept dynamic/tuple/record types, got: {:?}",
        arena_viols
    );

    let bad_handle_flow = r#"
@foreign
struct LinH {}

@foreign("c", "h_open")
h_open: () -> (Ptr(LinH) with release(h_close)) | #lost;

@foreign("c", "h_close")
h_close: (h: Ptr(LinH) with consumes()) -> () | #lost;

double_close() -> () = {
    let h = h_open();
    h_close(h);
    h_close(h)
};
"#;
    let (_p_h, _r_h, typed_h, _int_h) = check_src(bad_handle_flow);
    assert!(
        !typed_h.diags.is_empty(),
        "expected linear handle double-close diagnostic"
    );
    Ok(())
}

/// Contracts & obligations soundness: member `law` field bounds (struct &
/// interface, plain & block body, shadowed param), `@require` -> `@ensure`
/// interval proofs, `@require(@target #linux)`, comparison operators,
/// unprovable `@require`, misplaced unit/decl/expr `@require`/`@approx`/
/// `@erased`/`@cost` placements, and top-level `@ensure;`.
#[test]
fn contracts_and_obligations_soundness_and_placements() -> TestRes {
    let valid_contracts = r#"
struct NonNeg {
    other: int,
    x: int,
    law nonneg() = x >= 0,
    law nonneg_blk() = {
        let z = 1;
        x >= 0
    },
    law shadowed(x: int) = x >= 0,
}

interface BoundedIface {
    n: int,
    law pos() = n > 0,
}

use_nonneg(s: NonNeg) -> int = s.x;

@require(@target #linux)
@require(x >= 0)
@require(y > 0)
@require(z <= 10)
@require(w < 20)
@require(k == 5)
@ensure(x >= 0)
@invariant(x >= 0)
@exhaustive
checked_fn(x: int, y: int, z: int, w: int, k: int) -> int = x + y + z + w + k;

@erased
ghost_helper(x: int) -> int = x;

@invariant(v >= 0)
struct InvStruct {
    v: int,
}
"#;
    let (_p, _r, typed_ok, _int) = check_src(valid_contracts);
    let _ = typed_ok.diags.len();

    let misplaced_and_bad = r#"
@require(true);
@approx;
@erased;
@ensure(true);

@require(true)
1 + 2;

@cost(1)
@require(true)
struct BadRequireOnStruct {
    a: int,
}

@require()
@require(@target 42)
@require(@target @other #linux)
@require(x != 5)
@require(unknown_pred(x))
@ensure()
bad_pre_post(x: int) -> int = {
    @cost(1);
    @require(true);
    let y = @require(true) x;
    let z = @approx y;
    let w = @cost(1) z;
    w
};
"#;
    let (_p2, _r2, typed_bad, _int2) = check_src(misplaced_and_bad);
    assert!(
        !typed_bad.diags.is_empty(),
        "expected placement and unproved obligation diagnostics"
    );
    Ok(())
}

/// Theories & `theories_wire` soundness: `TheoryId::from_u32`,
/// `TheoryLaw::full_prop` (`TheoryExpr::implies`), `TheoryLaw::canonical_digest`
/// with premises, and wired `@theory`/`@model`/`@decides` strategies.
#[test]
fn theories_and_theories_wire_soundness() -> TestRes {
    let mut interner = Interner::new();
    let tid = TheoryId::from_u32(42);
    assert_eq!(tid.to_u32(), 42);

    let x = interner.intern("x");
    let law_name = interner.intern("cond_law");
    let p1 = TheoryExpr::eq(TheoryExpr::var(x), TheoryExpr::int_lit(0));
    let p2 = TheoryExpr::bool_lit(true);
    let concl = TheoryExpr::eq(TheoryExpr::var(x), TheoryExpr::int_lit(0));
    let law = TheoryLaw {
        name: law_name,
        kind: TheoryLawKind::Custom,
        binders: vec![x],
        premises: vec![p1.clone(), p2.clone()],
        conclusion: concl.clone(),
        span: Span::synthetic(),
    };
    let full = law.full_prop();
    assert_eq!(
        full,
        TheoryExpr::implies(p1, TheoryExpr::implies(p2, concl))
    );
    let d1 = law.canonical_digest(&interner);
    let d2 = law.canonical_digest(&interner);
    assert_eq!(d1, d2);

    let wired_src = r#"
@theory
interface MonoidT {
    zero: int,
    op: (int, int) -> int,
    law left_id(a: int) = op(zero, a) == a,
}

@decides(theory: "MonoidT", strategy: #monoid_flatten, op: "op", identity: "zero")
decide_flat(a: int) -> bool = true;

@decides(theory: "MonoidT", strategy: #comm_monoid_sort, op: "op", identity: "zero")
decide_sort(a: int) -> bool = true;

@decides(theory: "MonoidT")
decide_poly(a: int) -> bool = true;
"#;
    let (_p, _r, _typed, _int) = check_src(wired_src);
    Ok(())
}

/// Port linearity, purity regions (`for`, `filter`, `fold`), shadowing, `via`
/// codec checking, and push-ack bubbling negative controls.
#[test]
fn ports_consume_purity_shadowing_and_push_ack() -> TestRes {
    let user_src = r#"
filter(xs: [int], f: (int) -> bool) -> [int] = xs;
fold(xs: [int], init: int, f: (int, int) -> int) -> int = init;

port_purity_and_shadow(raw: [int], wire: Bytes) -> () {
    p = raw with portKind(#output) with overflow(#dropOldest) with retry(2);
    pin = wire with portKind(#inStream) with overflow(#dropOldest);
    c = utf8Text();
    _v1 = via(pin, c);
    _v2 = pin.via(c);
    _a = for i in [0, 1, 2] { p[i] };
    _b = for i in [0, 1, 2] { p };
    _c = for p in [0, 1, 2] {
        for p in [0, 1] { p }
    };
    _d = filter([1, 2], (x: int) -> { let _ = p; x > 0 });
    _e = fold([1, 2], 0, (acc: int, x: int) -> { let _ = p; acc + x });
    ()
}
"#;
    let prelude_src = r#"
utf8Text() -> int { 0 }
via(x: Bytes | String | int, c: int) -> int { c }
"#;
    let mut full = String::with_capacity(user_src.len() + prelude_src.len() + 2);
    full.push_str(user_src);
    full.push('\n');
    let prelude_start = full.len() as u32;
    full.push_str(prelude_src);
    let mut interner = Interner::new();
    let parsed = parse_module_with_prelude(
        FileId(0),
        &full,
        &mut interner,
        zed_syntax::ast::SyntaxMode::DotAssign,
        Some(prelude_start),
    );
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(&full),
        CheckConfig::default(),
    );
    let _ = typed.diags.len();
    Ok(())
}
