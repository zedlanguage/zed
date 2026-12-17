//! Targeted Slice E2 coverage closure tests for `failure.rs`, `intrinsics.rs`,
//! `ops_reduce_coll.rs`, `prelude_corpus.rs`, and `member_res.rs`.

#![forbid(unsafe_code)]

use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::env::{FnSig, ParamSig, TypeEnv};
use zed_check::failure::bind_pat_type;
use zed_check::infer::CheckInputs;
use zed_check::intrinsics::{IntrinsicCheckConfig, check_unit_intrinsics_into_env};
use zed_check::{check_module_source, check_unit};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{Decl, Expr};
use zed_syntax::parse_module;

#[test]
fn cov_failure_bind_pat_type_all_variants() {
    let src = r#"
type E = #pair(int, int) | #named(x: int, y: int) | #tup((int, int)) | #one(int) | #err;

f(e: E) -> int = match e {
    #pair(a, b) -> a + b,
    #named(x:, y: yy) -> x + yy,
    #tup((p, q)) -> p + q,
    (#one(v) | #one(v)) -> v,
    #err -> 0,
    _ -> 0,
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let mut bound_any = false;
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { body, .. }) = parsed.arena.decl(did)
            && let Some(Expr::Match { arms, .. }) = parsed.arena.expr(*body)
        {
            for arm in arms {
                bind_pat_type(&mut env, &parsed.arena, &resolved, arm.pat, int_ty);
                bound_any = true;
            }
        }
    }
    assert!(bound_any);
}

#[test]
fn cov_intrinsics_into_env_with_fn_sig() {
    let src = r#"
@intrinsic("bit.popcount")
pop_ok(x: int) -> int = x;
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let fname = interner.intern("pop_ok");
    let pname = interner.intern("x");
    for &did in &parsed.top_decls {
        let mut inner = did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(inner) {
            inner = *decl;
        }
        if let Some(def_id) = resolved.decl_def(inner) {
            env.fn_sigs.insert(
                def_id,
                FnSig {
                    def_id,
                    name: fname,
                    params: vec![ParamSig {
                        name: pname,
                        ty: int_ty,
                        has_default: false,
                        span: Span::synthetic(),
                    }],
                    ret_ty: int_ty,
                    is_prelude: false,
                    is_method: false,
                    span: Span::synthetic(),
                    ret_span: Some(Span::synthetic()),
                },
            );
        }
    }
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };
    check_unit_intrinsics_into_env(
        &mut env,
        &inputs,
        &parsed.top_decls,
        IntrinsicCheckConfig {
            allow_intrinsic_decls: true,
            trusted_prelude_start: None,
        },
    );
}

#[test]
fn cov_ops_reduce_coll_prelude_is_and_member_res() {
    // 1. ops_reduce_coll.rs: BoolLit, closed record, union of empty/non-empty arrays, range var & unbounded endpoints
    let red_src = r#"
red_cases(flag: bool, lo: int, hi: int, s: Set(int), m: Map(int, int), c_rec: [{ a: int }]) = {
    rng = 0..=5;
    r1 = [true] >< (&&);
    r2 = c_rec >< ((x: { a: int }, _y: { a: int }) -> x);
    r3 = (if flag { [1] } else { [2, 3] }) >< (+);
    r4 = (if flag { [] } else { [] }) >< (+);
    r5 = rng >< (+);
    r6 = (lo..=hi) >< (+);
    r7 = (0..<5) >< (+);
    r8 = (10..=5) >< (+);
    r9 = s >< (+);
    r10 = m >< (+);
    r11 = (if flag { [1] } else { 42 }) >< (+);
    (r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11)
};
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), red_src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let _typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(red_src),
    );

    // 2. prelude_corpus::classify_atom_complement_is + member_res struct field & with lookup
    let elab_src = r#"
struct Pt { x: int, y: int }

check_is_and_struct(v: int | #err, w: #err, p: Pt) -> (bool, bool, bool, bool, bool, int) = {
    a = v is int;
    b = v is #_;
    c = v is (int | #err);
    d = v is Utf8String;
    e = w is int;
    q = p with { x: 10 };
    (a, b, c, d, e, p.x + q.y)
};

main() -> (bool, bool, bool, bool, bool, int) = check_is_and_struct(5, #err, Pt { x: 1, y: 2 });
"#;
    let mut interner2 = Interner::new();
    let (p2, r2, t2) = check_module_source(FileId(0), elab_src, &mut interner2);
    assert!(t2.diags.is_empty(), "elab_src diags: {:?}", t2.diags);
    let _ = lower_unit_to_zir(&p2.arena, &p2.top_decls, &r2, &t2, &interner2);
    let _ = lower_unit_to_kernel(&p2.arena, &p2.top_decls, &r2, &t2, &interner2);
}

#[test]
fn cov_final_three_ops_reduce_prelude_and_member_res() {
    // 1. ops_reduce_coll.rs: infinite indexed family (`Morphism { finite: false }`),
    //    annotated range, non-int range, union of empty collections
    let src = r#"
inf_seq[i in 0..] = i;

red_extra(flag: bool, s_empty: Set(never)) = {
    a = inf_seq >< (+);
    b = (@note (0..=5)) >< (+);
    c = (0.0..=5.0) >< (+);
    d = (if flag { [] } else { s_empty }) >< (+);
    e = mix(42, 1);
    f = mix((x: int) -> x, 1);
    (a, b, c, d, e, f)
};

struct BoxPt { x: int }
bad_member(p: BoxPt) = (p.missing_field, unresolved_var.x);
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert!(!typed.diags.is_empty());
}

#[test]
fn cov_final_two_prelude_and_member_res() {
    let src = r#"
struct Inner { v: int }
struct Outer { inner: Inner }

use_nested(o: Outer) -> int = {
    a = o;
    b = a;
    c = match b {
        m -> m.inner.v,
    };
    c
};

mix_zero_arg() = mix(() -> 1, 1);

main() -> int = use_nested(Outer(inner: Inner(v: 7)));
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let _typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
}
