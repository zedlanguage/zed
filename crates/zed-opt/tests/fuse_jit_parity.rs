//! Safe (zero `unsafe`) Cranelift JIT before-vs-after equivalence and
//! allocation-reduction tests for `R3-03a2/weld-fuse` across all 5 Weld
//! [`BuilderKind`]s, horizontal fusion, `LoadParam`, `Discard -> PrefixScan`,
//! and combined [`optimize_module`].

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel as CodegenOpt, rt_owned};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::{FuseConfig, FusionDirection, PipelineOptConfig, fuse_module, optimize_module};
use zed_rt::{OwnedWord, RtContext, RtStats};
use zed_span::Span;
use zed_verify::{
    BuilderKind, StepJustification, decode_verify_cert, encode_verify_cert, validate_verify_cert,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeId, NodeKind, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirRemapOp, ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_map_arr() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Array(Box::new(ZirType::Int))),
    ))
}

fn eval_jit_with_stats(
    module: &ZirModule,
    atoms: AtomTable,
    enable_proof_opts: bool,
    input_ints: &[i64],
) -> Result<(String, RtStats), Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    verify_rc_balance(module, &rc)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: CodegenOpt::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let entry_params = module
        .funcs
        .get(entry)
        .and_then(|f| module.regions.get(f.body))
        .map_or(0, |r| r.params.len());
    let mut owned_args: Vec<OwnedWord> = Vec::new();
    if entry_params >= 1 {
        let elems: Vec<OwnedWord> = input_ints.iter().map(|&n| OwnedWord::int(n)).collect();
        let refs: Vec<&OwnedWord> = elems.iter().collect();
        let arr = ctx.heap.alloc_pvec_owned(&refs)?;
        owned_args.push(arr);
    }
    if entry_params >= 2 {
        owned_args.push(OwnedWord::int(999));
    }
    let before_allocs = ctx.heap.stats().total_allocs;
    let arg_refs: Vec<&OwnedWord> = owned_args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &arg_refs)?;
    let mut stats = ctx.heap.stats();
    stats.total_allocs = stats.total_allocs.saturating_sub(before_allocs);
    let formatted = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for a in owned_args {
        ctx.heap.release(a)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak detected after JIT");
    Ok((formatted, stats))
}

fn assert_fuse_jit_parity(
    before: &ZirModule,
    interner: &Interner,
    atoms: AtomTable,
    config: &FuseConfig,
    expected_builder: BuilderKind,
    expect_fewer_allocs: bool,
    cases: &[&[i64]],
) -> Result<Vec<String>, Box<dyn Error>> {
    validate_module(before)?;
    let res = fuse_module(before, interner, config)?;
    validate_module(&res.module)?;
    let rc_after = plan_module_rc(&res.module)?;
    verify_rc_balance(&res.module, &rc_after)?;
    validate_verify_cert(&res.cert)?;

    let encoded = encode_verify_cert(&res.cert);
    let decoded = decode_verify_cert(&encoded)?;
    assert_eq!(decoded, res.cert, "VerifyCert binary codec round-trip");

    assert!(
        res.plans.iter().any(|p| p.builder == expected_builder),
        "expected {expected_builder:?} in plans: {:?}",
        res.plans
    );
    for step in &res.cert.steps {
        if let StepJustification::Fusion(fc) = &step.justification {
            assert!(!fc.producers.is_empty() && !fc.consumers.is_empty());
        }
    }
    for plan in &res.plans {
        if let Some(final_nid) = plan.final_fused {
            assert!(
                matches!(
                    res.module.nodes.get(final_nid).map(|n| n.kind),
                    Some(NodeKind::Theta { .. })
                ),
                "final_fused must point to a Theta node"
            );
        }
    }

    let mut outputs = Vec::with_capacity(cases.len());
    for (ci, input) in cases.iter().enumerate() {
        let mut last_out = String::new();
        for proof_opts in [false, true] {
            let (b_out, b_st) = eval_jit_with_stats(before, atoms, proof_opts, input)?;
            let (a_out, a_st) = eval_jit_with_stats(&res.module, atoms, proof_opts, input)?;
            assert_eq!(
                b_out, a_out,
                "JIT parity mismatch for {expected_builder:?} case #{ci} proof_opts={proof_opts}"
            );
            if expect_fewer_allocs && input.len() >= 4 && !proof_opts {
                assert!(
                    a_st.total_allocs < b_st.total_allocs,
                    "expected fewer heap allocs after fusion for {expected_builder:?}: before={} after={}",
                    b_st.total_allocs,
                    a_st.total_allocs
                );
                assert!(
                    a_st.peak_live_bytes <= b_st.peak_live_bytes,
                    "expected lower/equal peak bytes after fusion: before={} after={}",
                    b_st.peak_live_bytes,
                    a_st.peak_live_bytes
                );
            }
            last_out = a_out;
        }
        outputs.push(last_out);
    }
    Ok(outputs)
}

/// Helper: emits a guarded `map` Appender loop over `src`: `x -> mul * x + add`.
fn emit_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    mul: i64,
    add: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, cm) = b.emit_const(tb, ConstVal::Int(Int::from(mul)), f_int(), sp())?;
    let (_, ca) = b.emit_const(tb, ConstVal::Int(Int::from(add)), f_int(), sp())?;
    let (_, p) = b.emit_prim(tb, PrimOp::Mul, &[x, cm], f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Add, &[p, ca], f_int(), sp())?;
    let (_, next_acc) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc])?;
    let (_, touts) = b.emit_theta(lb, tb, &[zero, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(gouts[0])
}

/// Helper: emits a guarded `filter` Appender loop keeping elements `> threshold` (or `<=` if inverted).
fn emit_filter_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    threshold: i64,
    invert: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, thr) = b.emit_const(tb, ConstVal::Int(Int::from(threshold)), f_int(), sp())?;
    let (_, pred) = b.emit_prim(tb, PrimOp::Gt, &[x, thr], f_bool(), sp())?;
    let (skip_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(skip_br, &[tp[1]])?;
    let (keep_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pushed) = b.emit_prim(keep_br, PrimOp::ArrayPush, &[tp[1], x], f_arr_int(), sp())?;
    b.set_region_results(keep_br, &[pushed])?;
    let brs = if invert {
        [keep_br, skip_br]
    } else {
        [skip_br, keep_br]
    };
    let (_, next_acc) = b.emit_gamma(tb, pred, &[], &brs, &[f_arr_int()], sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc[0]])?;
    let (_, touts) = b.emit_theta(lb, tb, &[zero, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(gouts[0])
}

/// Helper: emits a guarded `flatMap` producer expanding each `x` to `[x, x + 10]`.
fn emit_flat_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, c10) = b.emit_const(tb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, x10) = b.emit_prim(tb, PrimOp::Add, &[x, c10], f_int(), sp())?;
    let (_, sub) = b.emit_prim(tb, PrimOp::ArrayMake, &[x, x10], f_arr_int(), sp())?;
    let (_, slen) = b.emit_prim(tb, PrimOp::ArrayLen, &[sub], f_int(), sp())?;
    let (_, iz) = b.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, shas) = b.emit_prim(tb, PrimOp::Lt, &[iz, slen], f_bool(), sp())?;
    let (seb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(seb, &[tp[1]])?;
    let (slb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (itb, itp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, z) = b.emit_prim(itb, PrimOp::ArrayGet, &[sub, itp[0]], f_int(), sp())?;
    let (_, pushed) = b.emit_prim(itb, PrimOp::ArrayPush, &[itp[1], z], f_arr_int(), sp())?;
    let (_, ione) = b.emit_const(itb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, nj) = b.emit_prim(itb, PrimOp::Add, &[itp[0], ione], f_int(), sp())?;
    let (_, icont) = b.emit_prim(itb, PrimOp::Lt, &[nj, slen], f_bool(), sp())?;
    b.set_region_results(itb, &[icont, nj, pushed])?;
    let (_, itouts) = b.emit_theta(slb, itb, &[iz, tp[1]], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(slb, &[itouts[1]])?;
    let (_, next_acc) = b.emit_gamma(tb, shas, &[], &[seb, slb], &[f_arr_int()], sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc[0]])?;
    let (_, touts) = b.emit_theta(lb, tb, &[zero, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok(gouts[0])
}

/// Helper: emits a guarded scalar reduction `Merger` loop (`Add` or `Mul` or `count`).
fn emit_fold_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    init_val: i64,
    op: PrimOp,
    count_only: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(init_val)), f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let rhs = if count_only {
        b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?
            .1
    } else {
        x
    };
    let (_, next_acc) = b.emit_prim(tb, op, &[tp[1], rhs], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc])?;
    let (_, touts) = b.emit_theta(lb, tb, &[zero, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok(gouts[0])
}

// ============================================================================
// 1. BuilderKind::Appender (map->filter->map, inverted filter, flatMap->map)
// ============================================================================

#[test]
fn jit_parity_appender_map_filter_flatmap_pipelines() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");

    // Pipeline A: map(x -> 2*x + 1) -> filter(x > 5) -> map(x -> x * 3)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let m1 = emit_map_loop(&mut b, rid, ps[0], 2, 1)?;
        let f1 = emit_filter_loop(&mut b, rid, m1, 5, false)?;
        let m2 = emit_map_loop(&mut b, rid, f1, 3, 0)?;
        b.set_region_results(rid, &[m2])?;
        let outs = assert_fuse_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            &FuseConfig::release(),
            BuilderKind::Appender,
            true,
            &[&[], &[1], &[1, 2, 3, 4, 5, 6]],
        )?;
        assert_eq!(outs[0], "array:[]");
        assert_eq!(outs[1], "array:[]");
        assert_eq!(outs[2], "array:[int:21,int:27,int:33,int:39]");
    }

    // Pipeline B: filter(inverted polarity: x <= 4) -> map(x -> x + 10)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let f1 = emit_filter_loop(&mut b, rid, ps[0], 4, true)?;
        let m1 = emit_map_loop(&mut b, rid, f1, 1, 10)?;
        b.set_region_results(rid, &[m1])?;
        let outs = assert_fuse_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            &FuseConfig::release(),
            BuilderKind::Appender,
            true,
            &[&[], &[1, 2, 5, 3, 7, 4]],
        )?;
        assert_eq!(outs[1], "array:[int:11,int:12,int:13,int:14]");
    }

    // Pipeline C: map(x -> x * 2) -> flatMap(x -> [x, x + 10]) -> map(x -> x + 1)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let m1 = emit_map_loop(&mut b, rid, ps[0], 2, 0)?;
        let fm = emit_flat_map_loop(&mut b, rid, m1)?;
        let m2 = emit_map_loop(&mut b, rid, fm, 1, 1)?;
        b.set_region_results(rid, &[m2])?;
        let outs = assert_fuse_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            &FuseConfig::release(),
            BuilderKind::Appender,
            true,
            &[&[], &[1, 2, 3, 4]],
        )?;
        assert_eq!(
            outs[1],
            "array:[int:3,int:13,int:5,int:15,int:7,int:17,int:9,int:19]"
        );
    }
    Ok(())
}

// ============================================================================
// 2. BuilderKind::Merger (Theta fold + High-ZIR Discard -> PrefixScan)
// ============================================================================

#[test]
fn jit_parity_merger_fold_and_discard_prefix_scan() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");

    // Pipeline A: map -> filter -> sum fold (0 heap allocs during fused fold!)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let m1 = emit_map_loop(&mut b, rid, ps[0], 3, 1)?;
        let f1 = emit_filter_loop(&mut b, rid, m1, 7, false)?;
        let sum = emit_fold_loop(&mut b, rid, f1, 0, PrimOp::Add, false)?;
        b.set_region_results(rid, &[sum])?;
        let before = b.finish();
        let res = fuse_module(&before, &interner, &FuseConfig::release())?;
        assert!(
            !res.plans[0].fold_plans.is_empty(),
            "expected FoldPlan metadata"
        );
        let outs = assert_fuse_jit_parity(
            &before,
            &interner,
            atoms,
            &FuseConfig::release(),
            BuilderKind::Merger,
            true,
            &[&[], &[1, 2], &[1, 2, 3, 4, 5, 6]],
        )?;
        assert_eq!(outs[0], "int:0");
        assert_eq!(outs[1], "int:0");
        assert_eq!(outs[2], "int:58");
    }

    // Pipeline B: High-ZIR Discard(1-arg & 2-arg) -> PrefixScan (inclusive & exclusive)
    for (pred_arity, exclusive, expected) in [
        (1usize, false, "array:[int:4,int:9,int:15]"),
        (2usize, true, "array:[int:10,int:14,int:19]"),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let p_specs = vec![ParamSpec::new(f_int()); pred_arity];
        let (pr, pp) = b.create_region(RegionKind::Lambda, &p_specs)?;
        let (_, thr) = b.emit_const(pr, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let val_p = pp[pred_arity - 1];
        let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[val_p, thr], f_bool(), sp())?;
        b.set_region_results(pr, &[gt])?;
        let (_, pred_lam) = b.emit_lambda(
            rid,
            pr,
            u32::try_from(pred_arity)?,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int; pred_arity],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dnid, disc) =
            b.emit_prim(rid, PrimOp::Discard, &[ps[0], pred_lam], f_map_int(), sp())?;
        let (sr, sp_ps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, added) = b.emit_prim(sr, PrimOp::Add, &[sp_ps[0], sp_ps[1]], f_int(), sp())?;
        b.set_region_results(sr, &[added])?;
        let (_, step_lam) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let raw_flags = 16i64 | i64::from(exclusive);
        let (_, fl_v) = b.emit_const(rid, ConstVal::Int(Int::from(raw_flags)), f_int(), sp())?;
        let init_n = if exclusive { 10 } else { 0 };
        let (_, init_v) = b.emit_const(rid, ConstVal::Int(Int::from(init_n)), f_int(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[disc, fl_v, step_lam, init_v],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dnid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let outs = assert_fuse_jit_parity(
            &m,
            &interner,
            atoms,
            &FuseConfig::release(),
            BuilderKind::Merger,
            true,
            &[&[], &[1, 2, 3, 4, 5, 6]],
        )?;
        assert_eq!(outs[0], "array:[]");
        assert_eq!(outs[1], expected);
    }

    // Pipeline C: Sequential f64 PrefixScan over Discard preserves exact bit-for-bit IEEE rounding.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(main_sym, &[], true, sp())?;
        b.set_entry(fid);
        let (_, f1) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.1)), f_f64(), sp())?;
        let (_, f2) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.2)), f_f64(), sp())?;
        let (_, f3) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.3)), f_f64(), sp())?;
        let (_, farr) = b.emit_prim(rid, PrimOp::ArrayMake, &[f1, f2, f3], f_arr_f64(), sp())?;
        let (pr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_f64())])?;
        let (_, bt) = b.emit_const(pr, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(pr, &[bt])?;
        let (_, plam) = b.emit_lambda(
            rid,
            pr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::F64],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dnid, disc) = b.emit_prim(
            rid,
            PrimOp::Discard,
            &[farr, plam],
            EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64))),
            sp(),
        )?;
        let (sr, sps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_f64()), ParamSpec::new(f_f64())],
        )?;
        let (_, fadd) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_f64(), sp())?;
        b.set_region_results(sr, &[fadd])?;
        let (_, slam) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::F64, ZirType::F64],
                results: vec![ZirType::F64],
            }),
            sp(),
        )?;
        let (_, fl_v) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (_, f0) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
        let (_, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[disc, fl_v, slam, f0],
            f_arr_f64(),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dnid,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        assert_fuse_jit_parity(
            &m,
            &interner,
            atoms,
            &FuseConfig::release(),
            BuilderKind::Merger,
            false,
            &[&[]],
        )?;
    }
    Ok(())
}

// ============================================================================
// 3. BuilderKind::DictMerger (reduceByKey) & GroupMerger (groupBy)
// ============================================================================

#[test]
fn jit_parity_dict_merger_and_group_merger() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");
    let nf = interner.intern("notFound");

    // DictMerger: map(x -> x * 2) -> reduceByKey(key = x % 3, sum)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mid = emit_map_loop(&mut b, rid, ps[0], 2, 0)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
        let (_, init_m) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init_m])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, c3) = b.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, k) = b.emit_prim(tb, PrimOp::Mod, &[x, c3], f_int(), sp())?;
        let (eh_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, mg) = b.emit_prim(eh_b, PrimOp::MapGet, &[tp[1], k], EdgeFact::default(), sp())?;
        b.set_region_results(eh_b, &[mg])?;
        let (eh_h, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, z0) = b.emit_const(eh_h, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(eh_h, &[z0])?;
        let (_, old_v) = b.emit_else_handle(
            tb,
            eh_b,
            &[ElseArm {
                atom: nf,
                handler: eh_h,
            }],
            None,
            &[],
            &[f_int()],
            sp(),
        )?;
        let (_, sum_v) = b.emit_prim(tb, PrimOp::Add, &[old_v[0], x], f_int(), sp())?;
        let (_, next_m) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], k, sum_v], f_map_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, next_m])?;
        let (_, touts) = b.emit_theta(lb, tb, &[zero, init_m], &[f_int(), f_map_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_int()], sp())?;
        b.set_region_results(rid, &[gouts[0]])?;
        let outs = assert_fuse_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            &FuseConfig::release(),
            BuilderKind::DictMerger,
            true,
            &[&[], &[1, 2, 3, 4, 5, 6]],
        )?;
        assert_eq!(outs[0], "map:{}");
        assert_eq!(outs[1], "map:{int:0=>int:18,int:1=>int:14,int:2=>int:10}");
    }

    // GroupMerger: filter(x > 1) -> groupBy(key = x % 2)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let mid = emit_filter_loop(&mut b, rid, ps[0], 1, false)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
        let (_, init_m) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_arr(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init_m])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_arr())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let (_, c2) = b.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, k) = b.emit_prim(tb, PrimOp::Mod, &[x, c2], f_int(), sp())?;
        let (eh_b, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, mg) = b.emit_prim(eh_b, PrimOp::MapGet, &[tp[1], k], EdgeFact::default(), sp())?;
        b.set_region_results(eh_b, &[mg])?;
        let (eh_h, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::default())],
        )?;
        let (_, empty_b) = b.emit_prim(eh_h, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        b.set_region_results(eh_h, &[empty_b])?;
        let (_, bucket) = b.emit_else_handle(
            tb,
            eh_b,
            &[ElseArm {
                atom: nf,
                handler: eh_h,
            }],
            None,
            &[],
            &[f_arr_int()],
            sp(),
        )?;
        let (_, nb) = b.emit_prim(tb, PrimOp::ArrayPush, &[bucket[0], x], f_arr_int(), sp())?;
        let (_, next_m) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], k, nb], f_map_arr(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, next_m])?;
        let (_, touts) = b.emit_theta(lb, tb, &[zero, init_m], &[f_int(), f_map_arr()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_arr()], sp())?;
        b.set_region_results(rid, &[gouts[0]])?;
        let outs = assert_fuse_jit_parity(
            &b.finish(),
            &interner,
            atoms,
            &FuseConfig::release(),
            BuilderKind::GroupMerger,
            true,
            &[&[], &[1, 2, 3, 4, 5, 6]],
        )?;
        assert_eq!(outs[0], "map:{}");
        assert_eq!(
            outs[1],
            "map:{int:0=>array:[int:2,int:4,int:6],int:1=>array:[int:3,int:5]}"
        );
    }
    Ok(())
}

// ============================================================================
// 4. BuilderKind::VecMerger (histogram scatter preserving unique reuse)
// ============================================================================

#[test]
fn jit_parity_vec_merger_histogram_preserves_unique_reuse() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b.set_entry(fid);
    let mid = emit_map_loop(&mut b, rid, ps[0], 1, 1)?;
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let mut unique_arr = f_arr_int();
    unique_arr.alias = AliasClass::Unique;
    let (_, hist0) = b.emit_prim(
        rid,
        PrimOp::ArrayMake,
        &[zero, zero, zero],
        unique_arr.clone(),
        sp(),
    )?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[hist0])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(unique_arr.clone())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
    let (_, c3) = b.emit_const(tb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, bin) = b.emit_prim(tb, PrimOp::Mod, &[x, c3], f_int(), sp())?;
    let (_, cur) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], bin], f_int(), sp())?;
    let (_, inc1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, next_cnt) = b.emit_prim(tb, PrimOp::Add, &[cur, inc1], f_int(), sp())?;
    let (_, next_h) = b.emit_prim(
        tb,
        PrimOp::ArraySet,
        &[tp[1], bin, next_cnt],
        unique_arr.clone(),
        sp(),
    )?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], inc1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_h])?;
    let (_, touts) = b.emit_theta(lb, tb, &[zero, hist0], &[f_int(), unique_arr.clone()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[unique_arr], sp())?;
    b.set_region_results(rid, &[gouts[0]])?;

    let before = b.finish();
    let res = fuse_module(&before, &interner, &FuseConfig::release())?;
    assert!(
        res.plans
            .iter()
            .any(|p| { p.builder == BuilderKind::VecMerger && p.preserves_unique_reuse })
    );
    let outs = assert_fuse_jit_parity(
        &before,
        &interner,
        atoms,
        &FuseConfig::release(),
        BuilderKind::VecMerger,
        true,
        &[&[], &[0, 1, 2, 3, 4, 5, 6]],
    )?;
    assert_eq!(outs[0], "array:[int:0,int:0,int:0]");
    assert_eq!(outs[1], "array:[int:2,int:3,int:2]");
    Ok(())
}

// ============================================================================
// 5. Horizontal Multi-Consumer Fusion + Simultaneous Deforestation
// ============================================================================

#[test]
fn jit_parity_horizontal_multi_consumer_and_deforestation() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");

    // mid = map(xs, x -> 2*x + 1); (sum(mid), prod(mid), count(mid))
    // Pass 1 horizontally fuses sum+prod+count over mid; vertical pass then deforests mid!
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(main_sym, &[ParamSpec::new(f_arr_int())], true, sp())?;
    b.set_entry(fid);
    let mid = emit_map_loop(&mut b, rid, ps[0], 2, 1)?;
    let sum = emit_fold_loop(&mut b, rid, mid, 0, PrimOp::Add, false)?;
    let prod = emit_fold_loop(&mut b, rid, mid, 1, PrimOp::Mul, false)?;
    let cnt = emit_fold_loop(&mut b, rid, mid, 0, PrimOp::Add, true)?;
    let (_, tup) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[sum, prod, cnt],
        EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::Int,
            ZirType::Int,
        ])),
        sp(),
    )?;
    b.set_region_results(rid, &[tup])?;

    let before = b.finish();
    let res = fuse_module(&before, &interner, &FuseConfig::release())?;
    assert!(res.stats.horizontal_fusions >= 1);
    assert!(res.stats.deforested_intermediates >= 1);
    assert!(
        res.plans
            .iter()
            .any(|p| p.direction == FusionDirection::Horizontal)
    );
    assert!(
        res.plans
            .iter()
            .any(|p| p.direction == FusionDirection::Vertical)
    );
    let outs = assert_fuse_jit_parity(
        &before,
        &interner,
        atoms,
        &FuseConfig::release(),
        BuilderKind::Merger,
        true,
        &[&[], &[1, 2, 3, 4]],
    )?;
    assert_eq!(outs[0], "tuple:(int:0,int:1,int:0)");
    assert_eq!(outs[1], "tuple:(int:24,int:945,int:4)");
    Ok(())
}

// ============================================================================
// 6. LoadParam in Loop Body & Combined optimize_module Contiguous VerifyCert
// ============================================================================

#[test]
fn jit_parity_load_param_and_combined_optimize_module() -> TestResult {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let main_sym = interner.intern("main");

    // main(xs, caller_noise = 999): dead pure Mul + map(using LoadParam(0)/(1)) -> sum fold.
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    // Dead pure node pruned by laws-28 (DeadPruning) before weld-fuse runs!
    let (_, c7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, _dead) = b.emit_prim(rid, PrimOp::Mul, &[ps[1], c7], f_int(), sp())?;

    // Producer using explicit LoadParam(0) and LoadParam(1) inside ThetaBody!
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, _) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, lp_i) = b.emit_load_param(tb, 0, f_int(), sp())?;
    let (_, lp_acc) = b.emit_load_param(tb, 1, f_arr_int(), sp())?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], lp_i], f_int(), sp())?;
    let (_, c10) = b.emit_const(tb, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Add, &[x, c10], f_int(), sp())?;
    let (_, next_acc) = b.emit_prim(tb, PrimOp::ArrayPush, &[lp_acc, y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[lp_i, one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc])?;
    let (_, touts) = b.emit_theta(lb, tb, &[zero, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (_, mid) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    let sum = emit_fold_loop(&mut b, rid, mid[0], 0, PrimOp::Add, false)?;
    b.set_region_results(rid, &[sum])?;

    let before = b.finish();
    let opt = optimize_module(&before, &interner, &PipelineOptConfig::release())?;
    validate_module(&opt.module)?;
    validate_verify_cert(&opt.cert)?;
    assert!(opt.law_stats.rewrites_applied >= 1);
    assert!(opt.fuse_stats.fusions_applied >= 1);
    assert!(opt.cert.steps.iter().any(|s| matches!(
        s.justification,
        StepJustification::Law { .. } | StepJustification::LawMulti { .. }
    )));
    assert!(
        opt.cert
            .steps
            .iter()
            .any(|s| matches!(s.justification, StepJustification::Fusion(_)))
    );

    let (b_out, _) = eval_jit_with_stats(&before, atoms, false, &[1, 2, 3, 4])?;
    let (a_out, _) = eval_jit_with_stats(&opt.module, atoms, true, &[1, 2, 3, 4])?;
    assert_eq!(b_out, "int:50");
    assert_eq!(a_out, "int:50");

    // Verify fused NodeId in every FusePlan points to a real Theta node.
    for p in &opt.fuse_plans {
        if let Some(nid) = p.final_fused {
            assert!(matches!(
                opt.module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Theta { .. })
            ));
        }
    }
    let _ = NodeId(0);
    Ok(())
}
