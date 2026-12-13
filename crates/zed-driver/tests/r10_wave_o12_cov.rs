#![forbid(unsafe_code)]
//! Targeted edge-branch coverage for Wave O12 (`inline_small`, `inline_small_clone`,
//! `scalar_ret`, and `scalar_ret_lower`).

use std::error::Error;

use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::scalar_ret::analyze_scalar_returns;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, MiddleEndLevel, OracleConfig, compile_source, verify_differential,
};
use zed_intern::Interner;
use zed_opt::{InlineSmallConfig, inline_small_helpers};
use zed_zir::{
    FuncId, IntrinsicId, IntrinsicTag, TierVariantEntry, ZirAdKind, ZirAdSite, ZirCExport,
    ZirLinalgOp, ZirLinalgTag, ZirModule, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn compile_zir(src: &str, level: MiddleEndLevel) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: level,
        ..CompileConfig::default()
    };
    let out = compile_source("wave_o12_cov.zed", src, cfg)?;
    assert!(
        !out.diagnostics.has_errors(),
        "compile errors: {:?}",
        out.diagnostics.as_slice()
    );
    let zir = out
        .staged
        .residual
        .ok_or("missing residual")?
        .residual_module;
    Ok((zir, out.interner))
}

fn mark_special_funcs(zir: &mut ZirModule, sym: zed_intern::SymId) {
    zir.memoized_funcs.push(FuncId(0));
    if let Some(id) = IntrinsicId::from_u16(0) {
        zir.intrinsics.push(IntrinsicTag {
            func: FuncId(1),
            id,
        });
    }
    zir.c_exports.push(ZirCExport {
        func: FuncId(2),
        c_symbol: "c_h2".to_owned(),
        zed_name: "h2".to_owned(),
        arena_mode: false,
    });
    zir.linalg_tags.push(ZirLinalgTag {
        func: FuncId(3),
        op: ZirLinalgOp::MatvecDense { m: None, k: None },
        layout: None,
        dim_mismatch_atom: sym,
        singular_atom: sym,
    });
    zir.ad_sites.push(ZirAdSite {
        func: FuncId(4),
        primal_func: FuncId(0),
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    zir.tier_variants.push(TierVariantEntry {
        base_func: FuncId(5),
        tier_idx: 0,
        variant_func: FuncId(6),
    });
}

#[test]
fn inline_small_covers_empty_special_impure_budget_and_gamma() -> TestRes {
    let mut empty = ZirModule::new();
    assert_eq!(
        inline_small_helpers(&mut empty, &InlineSmallConfig::default()).inlined_calls,
        0
    );

    let src = r#"
h0(x: int) -> int = x + 1;
h1(x: int) -> int = x + 2;
h2(x: int) -> int = x + 3;
h3(x: int) -> int = x + 4;
h4(x: int) -> int = x + 5;
h5(x: int) -> int = x + 6;
h6(x: int) -> int = x + 7;
impure_loop(n: int) -> int = loop {
    initial .i: int = 0;
    while i < n;
    i' = i + 1;
}.i;
big_helper(x: int) -> int {
    a1 = x + 1; a2 = a1 + 2; a3 = a2 + 3; a4 = a3 + 4;
    a5 = a4 + 5; a6 = a5 + 6; a7 = a6 + 7; a8 = a7 + 8;
    a9 = a8 + 9; a10 = a9 + 10; a11 = a10 + 11; a12 = a11 + 12;
    a13 = a12 + 13; a14 = a13 + 14; a15 = a14 + 15; a16 = a15 + 16;
    a16
}
driver(x: int) -> int = h0(x) + h1(x) + h2(x) + h3(x) + h4(x) + h5(x) + h6(x) + impure_loop(x) + big_helper(x);
"#;
    let (mut zir, mut interner) = compile_zir(src, MiddleEndLevel::Off)?;
    let sym = interner.intern("dimMismatch");
    mark_special_funcs(&mut zir, sym);
    let cfg = InlineSmallConfig {
        max_callee_nodes: 8,
        ..InlineSmallConfig::default()
    };
    let st = inline_small_helpers(&mut zir, &cfg);
    assert!(st.skipped_impure_or_ports >= 7, "got {st:?}");
    assert!(st.skipped_too_large >= 1, "got {st:?}");
    validate_module(&zir)?;

    let src2 = r#"
tiny(x: int) -> (int, int) = if x > 0 then (x + 1, x + 2) else (x - 1, x - 2);
match_pair(opt: #some(int) | #none) -> (int, int) = match opt {
    #some(v) -> (v + 1, v + 2),
    #none -> (0, 0),
};
caller(n: int) -> int {
    (a, b) = tiny(n);
    (c, d) = tiny(a);
    (e, f) = tiny(c);
    (m0, m1) = match_pair(#some(n));
    a + b + c + d + e + f + m0 + m1
}
driver(x: int) -> int = caller(x);
"#;
    let (mut z2, _) = compile_zir(src2, MiddleEndLevel::Off)?;
    let cfg2 = InlineSmallConfig {
        max_caller_growth: 20,
        fold_projections: false,
        ..InlineSmallConfig::default()
    };
    let st2 = inline_small_helpers(&mut z2, &cfg2);
    assert!(st2.inlined_calls >= 1);
    assert!(st2.skipped_budget >= 1, "got {st2:?}");
    validate_module(&z2)?;
    Ok(())
}

#[test]
fn scalar_ret_covers_public_api_exclusions_escapes_and_cse_alias() -> TestRes {
    let empty = ZirModule::new();
    let empty_rc = plan_module_rc(&empty)?;
    let empty_opt = analyze_module_opts(&empty, &empty_rc, true);
    let empty_plan = analyze_scalar_returns(&empty, &empty_opt);
    assert_eq!(empty_plan.count(), 0);
    assert!(empty_plan.get(FuncId(0)).is_none());

    let src = r#"
struct Tri { a: int[0..=10], b: int[0..=10], c: int[0..=10] }
struct GoodRec { x: int[0..=100], y: f64 }
struct BoxRec { x: int[0..=100], label: Utf8String }

good_tup(a: int[0..=50]) -> (int[0..=51], int[0..=52]) = (a + 1, a + 2);
self_use_tup(a: int[0..=50]) -> (int[0..=51], int[0..=52]) { p = (a + 1, a + 2); _ = p[0]; p }
good_rec(a: int[0..=50], f: f64) -> GoodRec = GoodRec(x: a + 1, y: f + 1.0);
unused_tup(a: int[0..=50]) -> (int[0..=51], int[0..=52]) = (a + 1, a + 2);
esc_ret(a: int[0..=50]) -> (int[0..=51], int[0..=52]) = (a + 1, a + 2);
esc_pass(a: int[0..=50]) -> (int[0..=51], int[0..=52]) = (a + 1, a + 2);
consume_pair(p: (int[0..=51], int[0..=52])) -> int = p[0] + p[1];
tri_fn(a: int[0..=5]) -> Tri = Tri(a: a, b: a + 1, c: a + 2);
box_rec_fn(a: int[0..=5]) -> BoxRec = BoxRec(x: a + 1, label: "ok");
tri_tup(a: int[0..=5]) -> (int[0..=6], int[0..=7], int[0..=8]) = (a, a + 1, a + 2);
non_leaf(a: int[0..=50]) -> (int[0..=51], int[0..=52]) = if a > 0 then esc_ret(a) else (a + 1, a + 2);
fwd_esc(a: int[0..=50]) -> (int[0..=51], int[0..=52]) = esc_ret(a);

driver(x: int[0..=5], f: f64) -> int {
    (g0, g1) = good_tup(x);
    (su0, _su1) = self_use_tup(x);
    gr = good_rec(x, f);
    e1 = fwd_esc(x);
    e2 = consume_pair(esc_pass(x));
    t = tri_fn(x);
    br = box_rec_fn(x);
    (tt0, _tt1, _tt2) = tri_tup(x);
    (nl0, nl1) = non_leaf(x);
    c1 = g0 + g1;
    c2 = g0 + g1;
    c1 + c2 + gr.x + e1[0] + e2 + t.a + nl0 + nl1 + su0 + br.x + tt0
}
"#;
    let (mut zir, mut interner) = compile_zir(src, MiddleEndLevel::Off)?;
    let rc = plan_module_rc(&zir)?;
    let opt = analyze_module_opts(&zir, &rc, true);
    let plan = analyze_scalar_returns(&zir, &opt);
    assert!(plan.count() >= 2, "got {}", plan.count());

    let sym = interner.intern("ex");
    mark_special_funcs(&mut zir, sym);
    let plan_excl = analyze_scalar_returns(&zir, &opt);
    assert_eq!(plan_excl.count(), 0);

    let (zir_cse, mut int_cse) = compile_zir(src, MiddleEndLevel::Release)?;
    let rc_cse = plan_module_rc(&zir_cse)?;
    let atoms = AtomTable::from_interner(&mut int_cse);
    let _clif = dump_module_clif(&zir_cse, &rc_cse, atoms, OptLevel::Speed, true)?;
    let jcfg = JitConfig {
        atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let _jit = JitModule::compile(&zir_cse, &rc_cse, jcfg)?;

    // Exercise AOT ObjectModule / UnwindObjectModule scalar_ret wrapper re-boxing.
    let aot_src = r#"
pair_aot(a: int[0..=50]) -> (int[0..=51], int[0..=52]) = (a + 1, a + 2);
main() -> int {
    r = loop {
        initial .i: int[0..=50] = 0;
        initial .s: int = 0;
        while i < 10;
        (ni, v) = pair_aot(i);
        i' = if ni <= 50 then ni else 50;
        s' = s + v;
    }.s;
    r
}
"#;
    let ocfg = OracleConfig {
        middle_end: MiddleEndLevel::Off,
        ..OracleConfig::default()
    };
    let diff = verify_differential("wave_o12_cov_aot", aot_src, &ocfg)?;
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);
    Ok(())
}

#[test]
fn module_budget_and_pub_record2_wrapper_boxing() -> Result<(), Box<dyn Error>> {
    let src_budget = r#"
tiny(x: int) -> (int, int) = (x + 1, x + 2);
main() -> int {
    (a, b) = tiny(1);
    (c, d) = tiny(2);
    (e, f) = tiny(3);
    a + b + c + d + e + f
}
"#;
    let (mut zir, _) = compile_zir(src_budget, MiddleEndLevel::Off)?;
    let cfg = InlineSmallConfig {
        max_module_growth: 1,
        ..InlineSmallConfig::default()
    };
    let st = inline_small_helpers(&mut zir, &cfg);
    assert!(st.skipped_budget > 0, "expected module budget cap: {st:?}");

    let src_pub_rec = r#"
type Pair = { a: int, b: int };
make_pair(x: int[0..=50], y: int[0..=50]) -> Pair = { a: x + 1, b: y + 2 };
main() -> int {
    p = make_pair(10, 20);
    p.a + p.b
}
"#;
    let ocfg = OracleConfig {
        middle_end: MiddleEndLevel::Off,
        ..OracleConfig::default()
    };
    let diff = verify_differential("wave_o12_cov_rec2", src_pub_rec, &ocfg)?;
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);
    assert_eq!(diff.jit_post_pe_canonical, "int:33");
    Ok(())
}

#[test]
fn inline_small_covers_zero_result_callee_and_arity_mismatch() {
    use zed_intern::SymId;
    use zed_span::Span;
    use zed_zir::builder::{ModuleBuilder, ParamSpec};
    use zed_zir::{ApplyTarget, ConstVal, EdgeFact};

    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let pspec = [ParamSpec {
        name: None,
        fact: EdgeFact::default(),
    }];
    // Callee 0: 0 results -> hits ImpureOrSpecial (results.len() != 1).
    let (f_zero, body_zero, _) = b.begin_function(SymId(10), &[], false, sp).expect("f0");
    b.set_region_results(body_zero, &[]).expect("res0");

    // Callee 1: 1 param, 1 result (eligible).
    let (f_one, body_one, p_one) = b.begin_function(SymId(11), &pspec, false, sp).expect("f1");
    b.set_region_results(body_one, &p_one).expect("res1");

    // Caller: calls f_zero() and calls f_one() with 0 args (arity mismatch -> try_clone_direct_call None).
    let (_, body_main, _) = b.begin_function(SymId(12), &[], true, sp).expect("main");
    let _ = b
        .emit_apply(
            body_main,
            ApplyTarget::Direct(f_zero),
            &[],
            &[EdgeFact::default()],
            sp,
        )
        .expect("call0");
    let (_, r1) = b
        .emit_apply(
            body_main,
            ApplyTarget::Direct(f_one),
            &[],
            &[EdgeFact::default()],
            sp,
        )
        .expect("call1");
    let (_, _c) = b
        .emit_const(body_main, ConstVal::Bool(true), EdgeFact::default(), sp)
        .expect("c");
    b.set_region_results(body_main, &r1).expect("resm");

    let mut zir = b.finish();
    let st = inline_small_helpers(&mut zir, &InlineSmallConfig::default());
    assert_eq!(st.inlined_calls, 0);
}

#[test]
fn inline_small_skips_non_leaf_callee_inside_recursive_caller() {
    use zed_intern::SymId;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::builder::{ModuleBuilder, ParamSpec};
    use zed_zir::{ApplyTarget, ConstVal, EdgeFact, PrimOp, ZirType};

    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let pspec = [ParamSpec {
        name: None,
        fact: fi.clone(),
    }];

    // Leaf helper C: returns x + 1
    let (f_c, body_c, p_c) = b.begin_function(SymId(20), &pspec, false, sp).expect("fc");
    let (_, one) = b
        .emit_const(body_c, ConstVal::Int(Int::from(1i64)), fi.clone(), sp)
        .expect("1");
    let (_, c_add) = b
        .emit_prim(body_c, PrimOp::Add, &[p_c[0], one], fi.clone(), sp)
        .expect("ca");
    b.set_region_results(body_c, &[c_add]).expect("resc");

    // Non-leaf small helper B: calls C(x)
    let (f_b, body_b, p_b) = b.begin_function(SymId(21), &pspec, false, sp).expect("fb");
    let (_, b_out) = b
        .emit_apply(
            body_b,
            ApplyTarget::Direct(f_c),
            &p_b,
            std::slice::from_ref(&fi),
            sp,
        )
        .expect("callc");
    b.set_region_results(body_b, &b_out).expect("resb");

    // Self-recursive caller A: calls B(x) and A(x)
    let (f_a, body_a, p_a) = b.begin_function(SymId(22), &pspec, true, sp).expect("fa");
    b.set_entry(f_a);
    let (_, a_b) = b
        .emit_apply(
            body_a,
            ApplyTarget::Direct(f_b),
            &p_a,
            std::slice::from_ref(&fi),
            sp,
        )
        .expect("callb");
    let (_, a_rec) = b
        .emit_apply(
            body_a,
            ApplyTarget::Direct(f_a),
            &a_b,
            std::slice::from_ref(&fi),
            sp,
        )
        .expect("calla");
    b.set_region_results(body_a, &a_rec).expect("resa");

    let mut zir = b.finish();
    let st = inline_small_helpers(&mut zir, &InlineSmallConfig::default());
    // C may be inlined into B, or B skipped in A because A is recursive and B has direct calls.
    assert!(
        st.skipped_recursive >= 2,
        "expected recursive caller non-leaf skip + self-call skip: {st:?}"
    );
}

#[test]
fn inline_small_and_scalar_ret_never_inline_foreign_c_imports()
-> Result<(), Box<dyn std::error::Error>> {
    use zed_driver::{SyntaxMode, compile_source_with_mode};

    let src = r#"@foreign("c", "malloc")
c_malloc: (n: i64) -> i64 | #lost;

@foreign("c", "free")
c_free: (p: i64) -> () | #lost;

local alloc_and_free(n: i64) -> int {
    p = c_malloc(n) else #lost -> 0;
    if p <= 0 { -1 } else {
        _ = c_free(p) else #lost -> ();
        1
    }
}

main() -> int = alloc_and_free(64);
"#;
    let unit = compile_source_with_mode(
        "o12_foreign_import_guard",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    assert!(!res.residual_module.foreign_imports.is_empty());
    let jit = zed_codegen::JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        zed_codegen::JitConfig {
            atoms: unit.atoms,
            opt_level: zed_codegen::OptLevel::Speed,
            ..zed_codegen::JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = zed_rt::RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
    let val = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let got = val
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("main did not return int")?;
    ctx.heap.release(val)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(got, 1);
    Ok(())
}
