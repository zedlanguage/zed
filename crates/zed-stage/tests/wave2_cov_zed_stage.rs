//! Wave 2 coverage tests for `zed-stage` (`lib.rs`, `intrinsics_stage.rs`,
//! `dag_build_if.rs`, `unit_env_prune.rs`, `eval_r1.rs`, `interleave/waiter_ops.rs`,
//! `spec_dedup/emit.rs`, `eval_r1_kernel.rs`, `spec_dedup/fold.rs`,
//! `fact_wave/dag_wave.rs`, `residual_nodes.rs`).

use zed_check::IntrinsicCheckConfig;
use zed_check::effects::FactSummary;
use zed_check::taint::TaintConfig;
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::fact_wave::{
    FactGuardPred, FactWaveGuard, FactWaveInput, GuardArmSpec, SpecFactSeed, run_fact_waves,
};
use zed_stage::{
    CanonicalSpecHash, CanonicalSpecId, SpecDedupInput, StageLimits,
    build_deduplicated_residual_zir, build_residual_zir, compile_parsed_unit_interleaved,
    compile_unit_interleaved, compile_unit_interleaved_with_mode_and_hook,
    compile_unit_interleaved_with_taint, compile_unit_interleaved_with_taint_and_hook,
    stage_intrinsics_multi_tier, stage_intrinsics_single_target, tier_lowers_intrinsic_natively,
};
use zed_syntax::SyntaxMode;
use zed_zir::keypath::{KeyPath, KeyStep, LineageTransform, OriginDescriptor, ValueKeyPath};
use zed_zir::par_bool::ParBoolOp;
use zed_zir::patch::{DynamicPatchSpec, PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind};
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, EdgeFact, ElseArm, FuncId, IntrinsicId, IntrinsicTag,
    ModuleBuilder, ParamSpec, PrimOp, RegionKind, TargetArch, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bool_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

#[test]
fn lib_interleaved_wrappers_and_dag_build_if_external_deps() -> TestRes {
    // Exercises:
    // 1. lib.rs: compile_unit_interleaved_with_mode_and_hook,
    //    compile_unit_interleaved_with_taint_and_hook, compile_unit_interleaved_with_taint
    // 2. dag_build_if.rs: wire_sig_external_dep (L322-345) — recursive function without
    //    return annotation referencing top-level binding, annotated fn, unannotated fn, and type alias!
    let src = r#"
type Num = int;
k = 1;
helper_ann(x: Num) -> Num = x + k;
helper_inf(x: int) = x + 1;
rec_inf(n: Num) = if n <= 0 { helper_ann(k) + helper_inf(0) } else { rec_inf(n - 1) };
main() -> int = rec_inf(2);
"#;
    let mut interner = Interner::new();
    let mut hook_called = false;
    let u1 = compile_unit_interleaved_with_mode_and_hook(
        FileId(0),
        src,
        IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::default(),
        &mut |_, _, _, _| {
            hook_called = true;
        },
    )?;
    assert!(hook_called);
    assert!(u1.residual.is_some());

    let mut intr2 = Interner::new();
    let mut taint_hook_called = false;
    let taint_cfg = TaintConfig::default();
    let u2 = compile_unit_interleaved_with_taint_and_hook(
        FileId(0),
        src,
        IntrinsicCheckConfig::default(),
        &mut intr2,
        StageLimits::default(),
        SyntaxMode::default(),
        Some(&taint_cfg),
        &mut |_, _, _, _| {
            taint_hook_called = true;
        },
    )?;
    assert!(taint_hook_called);
    assert!(u2.residual.is_some());

    let mut intr3 = Interner::new();
    let u3 = compile_unit_interleaved_with_taint(
        FileId(0),
        src,
        IntrinsicCheckConfig::default(),
        &mut intr3,
        StageLimits::default(),
        SyntaxMode::default(),
        Some(&taint_cfg),
    )?;
    assert!(u3.residual.is_some());

    // Also cover `compile_parsed_unit_interleaved` (intrinsics_stage.rs:81-97)!
    let mut intr4 = Interner::new();
    let parsed4 = zed_syntax::parse_module(FileId(0), src, &mut intr4);
    let prelude4 = zed_check::standard_prelude_with_collections(&mut intr4);
    let resolved4 =
        zed_resolve::resolve_unit(&parsed4.arena, &parsed4.top_decls, &intr4, &prelude4);
    let u4 = compile_parsed_unit_interleaved(
        parsed4,
        resolved4,
        Some(src),
        &mut intr4,
        StageLimits::default(),
    )?;
    assert!(u4.residual.is_some());
    Ok(())
}

#[test]
fn intrinsics_stage_single_and_multi_tier_full_coverage() -> TestRes {
    let tier_base = CpuTierSpec::baseline(TargetArch::X86_64);
    let tier_v3 = CpuTierSpec::from_name("v3", TargetArch::X86_64)?;
    let mut tier_no_dit = tier_v3.clone();
    tier_no_dit.ct_dit_active = false;

    // 1. tier_lowers_intrinsic_natively across all native + non-native + cryptosafe/DIT combinations
    let all_ids = [
        IntrinsicId::BitPopcount,
        IntrinsicId::BitClz,
        IntrinsicId::BitCtz,
        IntrinsicId::BitRotl,
        IntrinsicId::BitRotr,
        IntrinsicId::BitBswap,
        IntrinsicId::BitBitreverse,
        IntrinsicId::MathSqrt,
        IntrinsicId::MathFma,
        IntrinsicId::MathAbs,
        IntrinsicId::MathFloor,
        IntrinsicId::MathCeil,
        IntrinsicId::MathTrunc,
        IntrinsicId::MathRoundEven,
        IntrinsicId::MathCopysign,
        IntrinsicId::MathMinIeee,
        IntrinsicId::MathMaxIeee,
    ];
    for id in all_ids {
        let _ = tier_lowers_intrinsic_natively(&tier_base, id, false);
        let _ = tier_lowers_intrinsic_natively(&tier_v3, id, false);
        let _ = tier_lowers_intrinsic_natively(&tier_v3, id, true);
        let _ = tier_lowers_intrinsic_natively(&tier_no_dit, id, true);
    }

    // 2. Build rich ZirModule with intrinsics, TargetHasIntrinsic, Gamma, Lambda, Theta,
    //    ElseHandle (arm + default), ParBool, cryptosafe caller, and plain tier-invariant func!
    let mut interner = Interner::new();
    let s_pop = interner.intern("bit_popcount");
    let s_sqrt = interner.intern("math_sqrt");
    let s_entry = interner.intern("entry");
    let s_cs = interner.intern("cs_caller");
    let s_plain = interner.intern("plain");
    let s_err = interner.intern("err");

    let mut b = ModuleBuilder::new();
    let (f_pop, r_pop, p_pop) =
        b.begin_function(s_pop, &[ParamSpec::new(int_fact())], true, sp())?;
    b.set_region_results(r_pop, &[p_pop[0]])?;
    b.record_intrinsic(f_pop, IntrinsicId::BitPopcount);

    let (f_sqrt, r_sqrt, p_sqrt) =
        b.begin_function(s_sqrt, &[ParamSpec::new(int_fact())], true, sp())?;
    b.set_region_results(r_sqrt, &[p_sqrt[0]])?;
    b.record_intrinsic(f_sqrt, IntrinsicId::MathSqrt);

    // entry(x): TargetHasIntrinsic(BitPopcount) -> Gamma, Lambda calling f_pop (lambda_calls!),
    // Theta, ElseHandle (arm + default), ParBool
    let (f_entry, r_entry, p_entry) =
        b.begin_function(s_entry, &[ParamSpec::new(int_fact())], true, sp())?;
    let (_, has_pop) = b.emit_prim(
        r_entry,
        PrimOp::TargetHasIntrinsic(IntrinsicId::BitPopcount),
        &[],
        bool_fact(),
        sp(),
    )?;
    let (gb0, gb0_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    let (_, c_pop) = b.emit_apply(
        gb0,
        ApplyTarget::Direct(f_pop),
        &[gb0_p[0]],
        &[int_fact()],
        sp(),
    )?;
    b.set_region_results(gb0, &[c_pop[0]])?;
    let (gb1, gb1_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(gb1, &[gb1_p[0]])?;
    let (_, g_out) = b.emit_gamma(
        r_entry,
        has_pop,
        &[p_entry[0]],
        &[gb0, gb1],
        &[int_fact()],
        sp(),
    )?;

    // Lambda calling f_pop -> triggers lambda_calls -> retains fallback!
    let (lam_r, lam_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_fact())])?;
    let (_, lam_call) = b.emit_apply(
        lam_r,
        ApplyTarget::Direct(f_pop),
        &[lam_p[0]],
        &[int_fact()],
        sp(),
    )?;
    b.set_region_results(lam_r, &[lam_call[0]])?;
    let lam_fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _lam_v) = b.emit_lambda(r_entry, lam_r, 1, 1, &[], lam_fact, sp())?;

    // Theta + ParBool + ElseHandle (with arm + default_arm)
    let (th_r, th_p) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_fact())])?;
    let (_, c_f) = b.emit_const(th_r, ConstVal::Bool(false), bool_fact(), sp())?;
    b.set_region_results(th_r, &[c_f, th_p[0]])?;
    let (_, th_o) = b.emit_theta(r_entry, th_r, &[g_out[0]], &[int_fact()], sp())?;

    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb0t) = b.emit_const(pb0, ConstVal::Bool(true), bool_fact(), sp())?;
    b.set_region_results(pb0, &[pb0t])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, pb1t) = b.emit_const(pb1, ConstVal::Bool(true), bool_fact(), sp())?;
    b.set_region_results(pb1, &[pb1t])?;
    let (_, _pb) = b.emit_par_bool(
        r_entry,
        ParBoolOp::And,
        false,
        &[],
        &[pb0, pb1],
        bool_fact(),
        sp(),
    )?;

    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_fact())])?;
    b.set_region_results(eb, &[ebp[0]])?;
    let (ea, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    b.set_region_results(ea, &[eap[0]])?;
    let (ed, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(int_fact()), ParamSpec::new(int_fact())],
    )?;
    b.set_region_results(ed, &[edp[0]])?;
    let (_, eh_o) = b.emit_else_handle(
        r_entry,
        eb,
        &[ElseArm {
            atom: s_err,
            handler: ea,
        }],
        Some(ed),
        &[th_o[0]],
        &[int_fact()],
        sp(),
    )?;
    b.set_region_results(r_entry, &[eh_o[0]])?;
    b.set_entry(f_entry);

    // Cryptosafe function calling f_sqrt (varies across ct_dit_active / native fallback!)
    let (f_cs, r_cs, p_cs) = b.begin_function(s_cs, &[ParamSpec::new(int_fact())], true, sp())?;
    let (_, cs_call) = b.emit_apply(
        r_cs,
        ApplyTarget::Direct(f_sqrt),
        &[p_cs[0]],
        &[int_fact()],
        sp(),
    )?;
    b.set_region_results(r_cs, &[cs_call[0]])?;
    b.record_cryptosafe(f_cs);

    // Plain tier-invariant function calling f_pop directly (not in lambda)
    let (_f_plain, r_plain, p_plain) =
        b.begin_function(s_plain, &[ParamSpec::new(int_fact())], true, sp())?;
    b.set_region_results(r_plain, &[p_plain[0]])?;

    let m = b.finish();

    // Single target
    let (_m1, _rc1, rep1) = stage_intrinsics_single_target(m.clone(), &tier_v3)?;
    assert!(rep1.pruned_queries >= 1);

    // Multi-tier with 0 tiers (fallback to baseline) & 1 tier
    let _ = stage_intrinsics_multi_tier(m.clone(), &[], &mut interner)?;
    let _ =
        stage_intrinsics_multi_tier(m.clone(), std::slice::from_ref(&tier_base), &mut interner)?;

    // Multi-tier with 2 distinct tiers (baseline vs v3 -> clones sensitive & cryptosafe variants!)
    let (_m2, _rc2, rep2) =
        stage_intrinsics_multi_tier(m.clone(), &[tier_base, tier_v3.clone()], &mut interner)?;
    assert!(rep2.tier_variants_created >= 2);

    // Also test no-entry / no-exported module (hits finish_intrinsic_shake roots_vec.is_empty() L437!)
    let mut b_no_exp = ModuleBuilder::new();
    let (_, r0, p0) = b_no_exp.begin_function(
        interner.intern("unexported"),
        &[ParamSpec::new(int_fact())],
        false,
        sp(),
    )?;
    b_no_exp.set_region_results(r0, &[p0[0]])?;
    let _ = stage_intrinsics_single_target(b_no_exp.finish(), &tier_v3)?;

    // Also test pruning a pure-native intrinsic whose fallback is NOT needed!
    let mut b_prunable = ModuleBuilder::new();
    let (fp, rp, pp) =
        b_prunable.begin_function(s_pop, &[ParamSpec::new(int_fact())], true, sp())?;
    b_prunable.set_region_results(rp, &[pp[0]])?;
    b_prunable.record_intrinsic(fp, IntrinsicId::BitPopcount);
    let (fe, re, pe) =
        b_prunable.begin_function(s_entry, &[ParamSpec::new(int_fact())], true, sp())?;
    let (_, cp) =
        b_prunable.emit_apply(re, ApplyTarget::Direct(fp), &[pe[0]], &[int_fact()], sp())?;
    b_prunable.set_region_results(re, &[cp[0]])?;
    b_prunable.set_entry(fe);
    let (_, _, rep_pruned) = stage_intrinsics_single_target(b_prunable.finish(), &tier_v3)?;
    assert_eq!(rep_pruned.fallbacks_pruned, 1);

    Ok(())
}

#[test]
fn eval_r1_kernel_spec_match_pow_and_unit_env_prune() -> TestRes {
    // 1. Specialization `match` on static literal -> calls `const_surface_eq` -> `eval_surface_eq_kernel`!
    //    Plus top-level constants exercising `eval_r1` & `eval_r1_kernel`:
    //    - str `+` (L268), `bitNot` (L320), `Utf8String(f32(...))` (L340), `show(())` (L364),
    //      `shr(5, 1000000)` (L408), pow edge cases, unary, short-circuit, string interp, rat.
    //    - built-in collection method/field (`arr.push(3)`, `arr.count`) -> hits `unit_env_prune.rs` L132, L140, L145-149!
    let src = r#"
c_add_str = "a" + "b";
c_bitnot = bitNot(5);
c_f32_str = Utf8String(f32(1));
c_show_unit = show(if false { 1 });
c_shr_pos = shr(5, 1000000);
c_shr_neg = shr(-5, 1000000);
c_pow_zero = 0 ^ 1000;
c_pow_one = 1 ^ 1000;
c_pow_neg1 = (-1) ^ 5;
c_pow_negexp = 2 ^ -1;
c_pow_f64 = 2.0 ^ 3;
c_pow_huge = 2 ^ 99999999999999999999999999;
c_pow_oom = 2 ^ 1000000;
c_short_and = false && true;
c_short_or = true || false;
c_unary_f32 = -(f32(1));
c_unary_rat = -(1 / 2);
c_interp = "hi\n{1 + 2}";
c_discard = { 1 + 2; 3 };

@memoized
classify(tag: int, x: int) -> int = match tag {
    1 -> x + 1,
    2 -> x + 2,
    _ -> x
};

coll_prune_test() -> int = {
    a = [1, 2];
    b = a.push(3);
    c = b.count;
    d = b.len;
    e = b.slice(0, 1);
    _ = (e, c);
    d
};

main(x: int) -> int = {
    _ = (c_add_str, c_bitnot, c_f32_str, c_show_unit, c_shr_pos, c_shr_neg, c_pow_zero, c_pow_one, c_pow_neg1, c_short_and, c_short_or, c_unary_f32, c_unary_rat, c_interp, c_discard);
    classify(1, x) + classify(2, x) + coll_prune_test()
};
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(!staged.resolved.defs.is_empty());

    // 2. Tiny memory limit on top-level constants -> hits `push_val(...)?` error branches
    //    in `eval_r1.rs` (L246, L259, L264, L275, L320, L326)!
    let mem_src = r#"
m_int = 123456789012345678901234567890;
m_flt = 1.5;
m_neg = -1;
m_add = 1 + 2;
m_and = false && true;
m_if = if false { 1 };
m_str = "hello_world_long_string";
main() -> int = 0;
"#;
    for mem_cap in [0usize, 1, 4, 8, 16, 24] {
        let mut intr_m = Interner::new();
        let _ = compile_unit_interleaved(
            FileId(0),
            mem_src,
            &mut intr_m,
            StageLimits {
                work_limit: 100_000,
                mem_limit_bytes: mem_cap,
            },
        );
    }

    // 3. unit_env_prune.rs: DotAssign syntax mode with top-level constant blocks
    //    (tail-less Form 2 block -> L50, record destructuring -> L57, stmt_dot_meta -> L259,
    //    decl_dot_meta -> L277, and pruned `if` arm)!
    let dot_src = r#"
struct Pair { a: int, b: int }

.top_tailless = {
    .x = 1;
};

.top_rec = {
    .p = Pair { a: 1, b: 2 };
    .{ a, b } = p;
    a + b
};

.dot_fn(p: Pair) -> int = {
    .{ a, b } = p;
    .res = if true { a + b } else { nonexistent_dead_sym };
    res
};

.main() -> int = dot_fn(Pair { a: 1, b: 2 });
"#;
    let mut intr_dot = Interner::new();
    let _ = compile_unit_interleaved_with_mode_and_hook(
        FileId(0),
        dot_src,
        IntrinsicCheckConfig::default(),
        &mut intr_dot,
        StageLimits::default(),
        SyntaxMode::DotAssign,
        &mut |_, _, _, _| {},
    )?;
    Ok(())
}

#[test]
fn residual_nodes_and_spec_dedup_metadata_copy_and_fact_wave_guards() -> TestRes {
    // 1. Build a specialized ZirModule (static arg `f(1, x)` so `staged.spec.specs` is NON-EMPTY!)
    //    carrying intrinsic, cryptosafe, memoized, keypath (with DynamicKey + source),
    //    and PatchPlan with DynamicPatchSpec (update_lambda: Some(f1)) so BOTH build_residual_zir
    //    (residual_nodes.rs:334-410) and build_deduplicated_residual_zir (spec_dedup/emit.rs:394-440,
    //    spec_dedup/fold.rs:178, 200-235) execute ALL metadata-copy closures!
    let mut interner = Interner::new();
    let src = r#"
pick__spec_0(x: int) -> int = x;
pick(mode: int, x: int) -> int =
    if mode > 0 { x + 1 } else { log <- Utf8String(x); x };
call_a(x: int) -> int = pick(1, x);
call_b(x: int) -> int = pick(2, x);
call_neg(x: int) -> int = pick(-1, x);
main() -> int = call_a(10) + call_b(20) + pick__spec_0(0);
"#;
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(
        !staged.spec.specs.is_empty(),
        "expected specialized clones for static args"
    );
    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let mut pre = elab.module.clone();
    let f0 = FuncId(0);
    let f1 = if pre.funcs.len() > 1 { FuncId(1) } else { f0 };
    // Attach intrinsic / cryptosafe / memoized metadata to `f0` (`pick__spec_0`, not `pick`
    // which is the specialized target) so specialization & dedup preserve `shared_count() == 2`
    // AND `emit_deduplicated_residual::copy_metadata` copies all metadata tags!
    pre.intrinsics.push(IntrinsicTag {
        func: f0,
        id: IntrinsicId::BitPopcount,
    });
    pre.cryptosafe_funcs.push(f0);
    if !pre.memoized_funcs.contains(&f0) {
        pre.memoized_funcs.push(f0);
    }

    // Grab two distinct live ValueIds from f1's body (`pick`) for keypath + DynamicPatchSpec
    let f1_body = pre.funcs.get(f1).ok_or("f1")?.body;
    let f1_reg = pre.regions.get(f1_body).ok_or("reg")?.clone();
    if let (Some(&v_param), Some(&v_res)) = (f1_reg.params.first(), f1_reg.results.first())
        && v_param != v_res
    {
        pre.keypaths.push(ValueKeyPath {
            value: v_res,
            source: Some(v_param),
            transform: LineageTransform::Preserve,
            keypath: KeyPath::root().child(KeyStep::DynamicKey(v_param)),
            origin: OriginDescriptor::new(None, sp()),
        });
        let dyn_spec = DynamicPatchSpec {
            delta_src: v_param,
            update_lambda: Some(f1),
            base_version_edge: None,
            post_version_edge: None,
            max_dynamic_edits: Some(4),
            may_contain_insert: true,
            may_contain_delete: true,
            may_contain_update: true,
            keys_statically_in_domain: false,
        };
        let pplan = PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            PatchDomainPrune {
                may_emit_exists: true,
                may_emit_missing: true,
                may_emit_oob: false,
            },
            vec![],
            None,
            sp(),
            &interner,
        )
        .with_dynamic_delta(dyn_spec, &interner);
        pre.patch_plans.push(pplan);
    }

    let settled = FastHashMap::default();
    let base_res = build_residual_zir(&pre, &settled, &interner)?;
    assert!(!base_res.residual_module.intrinsics.is_empty());
    assert!(!base_res.residual_module.memoized_funcs.is_empty());

    let dedup_in = SpecDedupInput {
        pre_spec: &pre,
        func_ids: &elab.func_ids,
        base_residual: &base_res,
        spec: &staged.spec,
        ast: &staged.parsed.arena,
        top_decls: &staged.parsed.top_decls,
        resolved: &staged.resolved,
        typed: &staged.typed,
        settled_fn_consts: &settled,
        extra_impure: &[],
    };
    let (dedup_res, dedup_unit) =
        build_deduplicated_residual_zir(&dedup_in, StageLimits::default(), &mut interner)?;
    assert!(
        dedup_unit.table.shared_count() > 0,
        "expected non-empty shared reps so emit_deduplicated_residual runs copy_metadata"
    );
    assert!(!dedup_res.residual_module.intrinsics.is_empty());
    assert!(!dedup_res.residual_module.memoized_funcs.is_empty());

    // 2. fact_wave/dag_wave.rs: Two chained FactWaveGuards!
    //    - s2 is pure; s1 owns guard 0 querying s2 (resolves decision = true in wave 1 -> else_callees.len() L263);
    //    - s0 owns guard 1 querying s1 (blocked by has_pending_in_cone in wave 1 -> L255;
    //      in wave 2 guard 0 is already Some -> L238, guard 1 resolves decision = true!).
    let s0 = CanonicalSpecId::Base(DefId(0));
    let s1 = CanonicalSpecId::Base(DefId(1));
    let s2 = CanonicalSpecId::Base(DefId(2));
    let s3 = CanonicalSpecId::Base(DefId(3));
    let mk_seed = |id: CanonicalSpecId, raw: u32| SpecFactSeed {
        id,
        source_def: DefId(raw),
        canonical_hash: CanonicalSpecHash(Digest::from_bytes([raw as u8; 32])),
        local_fact_digest: Digest::from_bytes([raw as u8; 32]),
        local_facts: FactSummary::default(),
        merged_keys: vec![],
        is_cryptosafe: false,
        clears_taints: false,
        has_pe_barrier: false,
        span: sp(),
    };
    let fw_in = FactWaveInput {
        seeds: vec![
            mk_seed(s0, 0),
            mk_seed(s1, 1),
            mk_seed(s2, 2),
            mk_seed(s3, 3),
        ],
        live_edges: vec![(s0, s1), (s1, s2)],
        upstream_pruned_edges: 0,
        guards: vec![
            FactWaveGuard {
                id: 0,
                owner: s1,
                subject: s2,
                predicate: FactGuardPred::IsPure,
                then_arm: GuardArmSpec {
                    local_facts: FactSummary::default(),
                    callees: vec![s2],
                },
                else_arm: GuardArmSpec {
                    local_facts: FactSummary::default(),
                    callees: vec![s3],
                },
                span: sp(),
            },
            FactWaveGuard {
                id: 1,
                owner: s0,
                subject: s1,
                predicate: FactGuardPred::IsPure,
                then_arm: GuardArmSpec {
                    local_facts: FactSummary::default(),
                    callees: vec![s1],
                },
                else_arm: GuardArmSpec {
                    local_facts: FactSummary::default(),
                    callees: vec![s3],
                },
                span: sp(),
            },
        ],
    };
    let rep = run_fact_waves(&fw_in, &interner, StageLimits::default())?;
    assert_eq!(rep.settled.len(), 4);
    assert!(rep.waves_run >= 2);
    Ok(())
}

#[test]
fn eval_r1_direct_memory_limit_pressure_paths() {
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_stage::{PeEvalOutcome, PureFnTable, ResidualReason, eval_r1_expr};
    use zed_syntax::parse_expr;

    // Directly exercise `eval_r1_expr` across tight `mem_limit_bytes` caps so every
    // `push_val(...)?` error branch (Int, Float, Unary, Binary, ShortLhs, IfCond, String) fires!
    let exprs = [
        "123456789012345678901234567890",
        "1.5",
        "-1",
        "1 + 2",
        "false && true",
        "if false { 1 }",
        "\"hello_world\"",
        "1 / 2",
        "{ x = 1; x }",
    ];
    let known = FastHashMap::default();
    let pure_fns = PureFnTable::default();
    let mut hit_mem = 0usize;
    for src in exprs {
        let mut intr = Interner::new();
        let (arena, root, errs) = parse_expr(FileId(0), src, &mut intr);
        assert!(errs.is_empty(), "parse failed for `{src}`: {errs:?}");
        let resolved = resolve_unit(&arena, &[], &intr, &PreludeConfig::default());
        for mem in (0usize..=64).step_by(4) {
            let out = eval_r1_expr(
                &arena,
                &resolved,
                &intr,
                root,
                &known,
                &pure_fns,
                StageLimits {
                    work_limit: 1000,
                    mem_limit_bytes: mem,
                },
            );
            if matches!(
                out,
                PeEvalOutcome::Residualized {
                    reason: ResidualReason::MemoryLimitExceeded
                }
            ) {
                hit_mem += 1;
            }
        }
    }
    assert!(hit_mem >= 6);

    // Also hit parse/resolve/call-arg/binary-OOM `?` error branches in `eval_r1.rs`
    // (L259, L282, L320, L322, L323, L326, L329, L330, L378)!
    use zed_intern::SymId;
    use zed_syntax::ast::{AstArena, CallArg, Expr};
    let mut intr = Interner::new();
    let bad_int_sym = intr.intern("not_an_int");
    let bad_rat_sym = intr.intern("not_a_rat");
    let bad_flt_sym = intr.intern("not_a_flt");
    let bad_str_sym = intr.intern("\\");
    let missing_sym = SymId(999_999);
    let mut arena = AstArena::new();
    let e_bad_int = arena.alloc_expr(Expr::Int(bad_int_sym), sp());
    let e_miss_rat = arena.alloc_expr(Expr::Rat(missing_sym), sp());
    let e_bad_rat = arena.alloc_expr(Expr::Rat(bad_rat_sym), sp());
    let e_bad_flt = arena.alloc_expr(Expr::Float(bad_flt_sym), sp());
    let e_miss_str = arena.alloc_expr(Expr::String(missing_sym), sp());
    let e_bad_str = arena.alloc_expr(Expr::String(bad_str_sym), sp());
    let callee = arena.alloc_expr(Expr::Name(bad_int_sym), sp());
    let e_empty_arg_call = arena.alloc_expr(
        Expr::Call {
            callee,
            args: vec![CallArg {
                label: None,
                value: None,
                span: sp(),
            }],
        },
        sp(),
    );
    let resolved = resolve_unit(&arena, &[], &intr, &PreludeConfig::default());
    for root in [
        e_bad_int,
        e_miss_rat,
        e_bad_rat,
        e_bad_flt,
        e_miss_str,
        e_bad_str,
        e_empty_arg_call,
    ] {
        let out = eval_r1_expr(
            &arena,
            &resolved,
            &intr,
            root,
            &known,
            &pure_fns,
            StageLimits::default(),
        );
        assert!(matches!(out, PeEvalOutcome::Residualized { .. }));
    }

    // Binary output larger than inputs -> hits L259 `push_val(out, ...)?` OOM!
    let mut intr_pow = Interner::new();
    let (pa, proot, perrs) = parse_expr(FileId(0), "2 ^ 400", &mut intr_pow);
    assert!(perrs.is_empty());
    let pres = resolve_unit(&pa, &[], &intr_pow, &PreludeConfig::default());
    let mut saw_pow_oom = false;
    for mem in (32usize..=128).step_by(4) {
        let out = eval_r1_expr(
            &pa,
            &pres,
            &intr_pow,
            proot,
            &known,
            &pure_fns,
            StageLimits {
                work_limit: 1000,
                mem_limit_bytes: mem,
            },
        );
        if matches!(
            out,
            PeEvalOutcome::Residualized {
                reason: ResidualReason::MemoryLimitExceeded
            }
        ) {
            saw_pow_oom = true;
        }
    }
    assert!(saw_pow_oom);
}

#[test]
fn interleave_waiter_ops_unified_executor_coverage() -> TestRes {
    use zed_stage::interleave::{
        DagSettleHooks, DynamicDemandReq, InterleaveDagScheduler, InterleaveOutcome,
        ParallelDagExecutor, ReadyConeItem, SerialConeRunner,
    };
    use zed_stage::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind};
    use zed_syntax::ast::{DeclId, ExprId};

    // Single `ParallelDagExecutor` + `DagSettleHooks` type exercising ALL waiter_ops paths
    // under one monomorphization (prune_roots, poison_from, drain_poison_queue,
    // promote_reverse_pe_cone + InReadyCheck demotion L79, solve_iterable_scc true & false,
    // settle_node + waiter wakeups, handle_stalled_sccs).
    struct Wave2WaiterExec {
        scc_ok: bool,
        on_once: Box<dyn Fn(ReadyConeItem) -> InterleaveOutcome + Sync>,
    }

    impl DagSettleHooks for Wave2WaiterExec {
        fn solve_iterable_scc(
            &mut self,
            _dag: &CompileDag,
            _members: &[CompileNodeId],
            _wto: &[zed_ds::WtoElem],
        ) -> bool {
            self.scc_ok
        }
    }

    impl ParallelDagExecutor for Wave2WaiterExec {
        fn eval_once(&self, _dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
            (self.on_once)(item)
        }
    }

    let s = sp();

    // Case 1: GuardSelect PruneArms + Iterable SCC (converges ok=true) + PromoteToPe + contam demotion (L79)
    {
        let mut dag = CompileDag::new();
        let g = dag.add_node(
            CompileNodeKind::GuardSelect {
                decl: DeclId(0),
                if_expr: ExprId(0),
                then_node: None,
                else_node: None,
            },
            "guard",
            s,
        );
        let dead_arm = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(1),
                def: Some(DefId(1)),
            },
            "dead_arm",
            s,
        );
        let dead_child = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(2),
                def: Some(DefId(2)),
            },
            "dead_child",
            s,
        );
        let live_arm = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(6),
                def: Some(DefId(6)),
            },
            "live_arm",
            s,
        );
        let shared_join = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(7),
                def: Some(DefId(7)),
            },
            "shared_join",
            s,
        );
        dag.add_edge(g, dead_arm, EdgeKind::HardDep);
        dag.add_edge(dead_arm, dead_child, EdgeKind::HardDep);
        dag.add_edge(dead_arm, shared_join, EdgeKind::HardDep);
        dag.add_edge(live_arm, shared_join, EdgeKind::HardDep);

        // Two-node Iterable SCC (Effects 0 <-> Effects 1) that solves normally
        let it0 = dag.add_node(CompileNodeKind::Effects(0), "it0", s);
        let it1 = dag.add_node(CompileNodeKind::Effects(1), "it1", s);
        dag.add_edge(it0, it1, EdgeKind::HardDep);
        dag.add_edge(it1, it0, EdgeKind::HardDep);

        // Second Iterable SCC already queued in `ready_scc_q`, then `pit0` is pruned by `g`
        // BEFORE `step_iterable_scc` pops it -> hits L153 early return!
        let pit0 = dag.add_node(CompileNodeKind::Effects(2), "pit0", s);
        let pit1 = dag.add_node(CompileNodeKind::Effects(3), "pit1", s);
        dag.add_edge(pit0, pit1, EdgeKind::HardDep);
        dag.add_edge(pit1, pit0, EdgeKind::HardDep);

        // Reverse PE cone promotion + downstream InReadyCheck node demoted to Pending (L79!)
        let src_a = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(3),
                def: Some(DefId(3)),
            },
            "src_a",
            s,
        );
        let ready_downstream = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(4),
                def: Some(DefId(4)),
            },
            "ready_downstream",
            s,
        );
        // `demander` yields dynamic demand on `src_a` (which has an edge to `ready_downstream`)
        let demander = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(5),
                def: Some(DefId(5)),
            },
            "demander",
            s,
        );
        dag.add_edge(src_a, ready_downstream, EdgeKind::HardDep);

        let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
        let mut exec = Wave2WaiterExec {
            scc_ok: true,
            on_once: Box::new(move |item| {
                let id = item.node_id();
                if id == g {
                    InterleaveOutcome::PruneArms {
                        guard_const: Some(ConstVal::Bool(true)),
                        // Duplicate entry hits `prune_roots` already-settled `continue` (L320-321),
                        // `dead_arm -> shared_join` hits L331, `pit0` hits `step_iterable_scc` L153!
                        pruned: vec![dead_arm, dead_arm, pit0],
                    }
                } else if id == demander && !item.is_pe {
                    InterleaveOutcome::YieldDynamicDemand {
                        demands: vec![DynamicDemandReq {
                            target: src_a,
                            edge_kind: EdgeKind::PePrecondition,
                            promote_target_to_pe: true,
                        }],
                    }
                } else if id == src_a && !item.is_pe {
                    InterleaveOutcome::PromoteToPe
                } else if item.is_pe {
                    InterleaveOutcome::SettledStatic(ConstVal::Bool(true))
                } else {
                    InterleaveOutcome::SettledDynamic
                }
            }),
        };
        let _metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
    }

    // Case 2: Iterable SCC fails (scc_ok = false -> poison_from + drain_poison_queue!)
    // + Once node returning Poisoned propagating to downstream waiter
    {
        let mut dag = CompileDag::new();
        let it0 = dag.add_node(CompileNodeKind::Effects(10), "bad_it0", s);
        let it1 = dag.add_node(CompileNodeKind::Effects(11), "bad_it1", s);
        let after_it = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(10),
                def: Some(DefId(10)),
            },
            "after_it",
            s,
        );
        dag.add_edge(it0, it1, EdgeKind::HardDep);
        dag.add_edge(it1, it0, EdgeKind::HardDep);
        dag.add_edge(it0, after_it, EdgeKind::HardDep);

        let bad_once = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(11),
                def: Some(DefId(11)),
            },
            "bad_once",
            s,
        );
        let wait_on_bad = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(12),
                def: Some(DefId(12)),
            },
            "wait_on_bad",
            s,
        );
        dag.add_edge(bad_once, wait_on_bad, EdgeKind::HardDep);

        let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
        let mut exec = Wave2WaiterExec {
            scc_ok: false,
            on_once: Box::new(move |item| {
                if item.node_id() == bad_once {
                    InterleaveOutcome::Poisoned
                } else {
                    InterleaveOutcome::SettledDynamic
                }
            }),
        };
        let _metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
    }

    // Case 3: Wait-SCC stall cycle (`a` dynamically demands `b`, `b` dynamically demands `a` -> handle_stalled_sccs!)
    // plus `killer -> already_dead` and `a -> already_dead` so L397 sees an already-settled outgoing successor!
    {
        let mut dag = CompileDag::new();
        let killer = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(19),
                def: Some(DefId(19)),
                key_hash: Digest::ZERO,
            },
            "killer",
            s,
        );
        let a = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(20),
                def: Some(DefId(20)),
            },
            "cyc_a",
            s,
        );
        let b = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(21),
                def: Some(DefId(21)),
            },
            "cyc_b",
            s,
        );
        let already_dead = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(22),
                def: Some(DefId(22)),
            },
            "already_dead",
            s,
        );
        dag.add_edge(killer, already_dead, EdgeKind::HardDep);
        dag.add_edge(a, already_dead, EdgeKind::HardDep);
        let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
        let mut exec = Wave2WaiterExec {
            scc_ok: true,
            on_once: Box::new(move |item| {
                if item.node_id() == killer {
                    return InterleaveOutcome::Poisoned;
                }
                let target = if item.node_id() == a { b } else { a };
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq {
                        target,
                        edge_kind: EdgeKind::PePrecondition,
                        promote_target_to_pe: true,
                    }],
                }
            }),
        };
        let metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
        assert!(!metrics.base.refused_cycles.is_empty());
    }

    // Case 4: Deferred poison under active PE contamination (`pe_dirty_preds > 0` -> L365!)
    // `pe_bad` (`EvalPe`) poisons `joined` while `pe_node` is still unsettled & pe_dirty!
    {
        let mut dag = CompileDag::new();
        let pe_bad = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(29),
                def: Some(DefId(29)),
                key_hash: Digest::ZERO,
            },
            "pe_bad",
            s,
        );
        let pe_gate = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(30),
                def: Some(DefId(30)),
                key_hash: Digest::ZERO,
            },
            "pe_gate",
            s,
        );
        let pe_node = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(31),
                def: Some(DefId(31)),
                key_hash: Digest::ZERO,
            },
            "pe_node",
            s,
        );
        let joined = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(33),
                def: Some(DefId(33)),
            },
            "joined",
            s,
        );
        dag.add_edge(pe_bad, joined, EdgeKind::HardDep);
        dag.add_edge(pe_gate, pe_node, EdgeKind::PeOutcome);
        dag.add_edge(pe_node, joined, EdgeKind::HardDep);

        let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
        let mut exec = Wave2WaiterExec {
            scc_ok: true,
            on_once: Box::new(move |item| {
                let id = item.node_id();
                if id == pe_bad {
                    InterleaveOutcome::Poisoned
                } else if item.is_pe {
                    InterleaveOutcome::SettledStatic(ConstVal::Bool(true))
                } else {
                    InterleaveOutcome::SettledDynamic
                }
            }),
        };
        let metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
        assert!(metrics.base.poisoned_nodes >= 2);
    }

    // Case 5: Work-limit exceeded inside `handle_stalled_sccs` (L382 `?`)
    {
        let mut saw_err = false;
        for wl in 1u64..=8 {
            let mut dag = CompileDag::new();
            let a = dag.add_node(
                CompileNodeKind::CheckDecl {
                    decl: DeclId(40),
                    def: Some(DefId(40)),
                },
                "lim_a",
                s,
            );
            let b = dag.add_node(
                CompileNodeKind::CheckDecl {
                    decl: DeclId(41),
                    def: Some(DefId(41)),
                },
                "lim_b",
                s,
            );
            let mut sched = InterleaveDagScheduler::new(
                &dag,
                None,
                StageLimits {
                    work_limit: wl,
                    mem_limit_bytes: 1024 * 1024,
                },
            );
            let mut exec = Wave2WaiterExec {
                scc_ok: true,
                on_once: Box::new(move |item| {
                    let target = if item.node_id() == a { b } else { a };
                    InterleaveOutcome::YieldDynamicDemand {
                        demands: vec![DynamicDemandReq {
                            target,
                            edge_kind: EdgeKind::PePrecondition,
                            promote_target_to_pe: true,
                        }],
                    }
                }),
            };
            if sched.run(&mut dag, &mut exec, &SerialConeRunner).is_err() {
                saw_err = true;
            }
        }
        assert!(saw_err);
    }

    // Case 6: Dynamic Iterable SCC discovered in `handle_stalled_sccs` (L404-410!)
    // Two `Effects` (Iterable) nodes dynamically demand each other via `HardDep` (no Pe edge).
    {
        let mut dag = CompileDag::new();
        let ia = dag.add_node(CompileNodeKind::Effects(50), "dyn_it_a", s);
        let ib = dag.add_node(CompileNodeKind::Effects(51), "dyn_it_b", s);
        let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
        let mut exec = Wave2WaiterExec {
            scc_ok: true,
            on_once: Box::new(move |item| {
                let target = if item.node_id() == ia { ib } else { ia };
                InterleaveOutcome::YieldDynamicDemand {
                    demands: vec![DynamicDemandReq {
                        target,
                        edge_kind: EdgeKind::HardDep,
                        promote_target_to_pe: false,
                    }],
                }
            }),
        };
        let metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
        assert!(metrics.iterable_sccs_solved >= 1);
    }

    // Case 7: Stalled dynamic Iterable SCC WITH a `PePrecondition` edge (no `Once` witness AND
    // `find_bottom_iterable_sccs` rejects `has_pe_edge`) -> falls through to `remaining` poison
    // fallback in `handle_stalled_sccs` (L411-417 + closure L414)!
    {
        let mut dag = CompileDag::new();
        let ia = dag.add_node(CompileNodeKind::Effects(60), "pe_it_a", s);
        let ib = dag.add_node(CompileNodeKind::Effects(61), "pe_it_b", s);
        let mut sched = InterleaveDagScheduler::new(&dag, None, StageLimits::default());
        let mut exec = Wave2WaiterExec {
            scc_ok: true,
            on_once: Box::new(move |item| {
                if item.node_id() == ia {
                    InterleaveOutcome::YieldDynamicDemand {
                        demands: vec![DynamicDemandReq {
                            target: ib,
                            edge_kind: EdgeKind::PePrecondition,
                            promote_target_to_pe: false,
                        }],
                    }
                } else {
                    InterleaveOutcome::YieldDynamicDemand {
                        demands: vec![DynamicDemandReq {
                            target: ia,
                            edge_kind: EdgeKind::HardDep,
                            promote_target_to_pe: false,
                        }],
                    }
                }
            }),
        };
        let metrics = sched.run(&mut dag, &mut exec, &SerialConeRunner)?;
        assert_eq!(metrics.base.refused_cycles.len(), 1);
        assert!(metrics.base.poisoned_nodes >= 1);
    }

    Ok(())
}
