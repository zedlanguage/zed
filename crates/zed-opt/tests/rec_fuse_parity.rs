//! End-to-end `zed-opt::rec_fuse` Cranelift JIT before-vs-after execution parity
//! (`live_objects() == 0` under both `enable_proof_opts: false` and `true`),
//! independent `zed-verify::verify_rec_fuse_cert` + canonical binary codec round-trip,
//! `optimize_reuse` composition, metadata preservation, and 10,000-deep Value-Hole /
//! deforestation chain parity with strict failure-atom ordering (`R4-02b`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    RecFuseChainSpec, RecFuseConfig, RecFuseFoldOp, RecFuseStageOp, ReuseOptConfig,
    eval_rec_fuse_deforest_in_place, eval_rec_fuse_fused, eval_rec_fuse_reference,
    eval_rec_fuse_trmc_in_place, optimize_rec_fuse, optimize_reuse, verify_rec_fuse_chain_parity,
};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{
    ContainerFuseSubKind, RecFuseKind, RecFuseWitness, decode_rec_fuse_cert, encode_rec_fuse_cert,
    verify_rec_fuse_cert, verify_rec_fuse_step,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, FuncId, KeyPath,
    KeyStep, LineageTransform, ModuleBuilder, ModuleRcPlan, OriginDescriptor, ParamSpec, PrimOp,
    RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueHoleNode, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirType, ZirWitnessDetail, alpha_hash_cert, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn eval_jit(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    enable_proof_opts: bool,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let jit = JitModule::compile(
        module,
        rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

fn assert_jit_parity(
    before: &ZirModule,
    after: &ZirModule,
    atoms: AtomTable,
    inputs: &[i64],
) -> Result<Vec<String>, Box<dyn Error>> {
    let before_rc = plan_module_rc(before)?;
    let after_rc = plan_module_rc(after)?;
    let mut outs = Vec::with_capacity(inputs.len());
    for &n in inputs {
        let args = [OwnedWord::int(n)];
        let mut canon = String::new();
        for proof_opts in [false, true] {
            let b_out = eval_jit(before, &before_rc, atoms, proof_opts, &args)?;
            let a_out = eval_jit(after, &after_rc, atoms, proof_opts, &args)?;
            assert_eq!(
                b_out, a_out,
                "JIT parity mismatch at n={n}, proof_opts={proof_opts}"
            );
            canon = a_out;
        }
        outs.push(canon);
    }
    Ok(outs)
}

fn verify_cert_and_codec(
    before: &ZirModule,
    after: &ZirModule,
    cert: &zed_verify::RecFuseCert,
    interner: &Interner,
) -> Result<zed_verify::RecFuseAuditReport, Box<dyn Error>> {
    let report = verify_rec_fuse_cert(before, after, cert, interner)?;
    let bytes = encode_rec_fuse_cert(cert);
    let decoded = decode_rec_fuse_cert(&bytes)?;
    assert_eq!(&decoded, cert);
    assert_eq!(encode_rec_fuse_cert(&decoded), bytes);
    let report2 = verify_rec_fuse_cert(before, after, &decoded, interner)?;
    assert_eq!(report, report2);
    Ok(report)
}

/// Emits list builder `(n, (n-1, ..., (1, #nil)))` in `erid` from integer length `n_val`.
fn emit_list_builder(
    b: &mut ModuleBuilder,
    erid: RegionId,
    n_val: ValueId,
    nil: zed_intern::SymId,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has_n) = b.emit_prim(erid, PrimOp::Gt, &[n_val, z], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, enil) = b.emit_const(eb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(eb, &[enil])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, lnil) = b.emit_const(lb, ConstVal::Atom(nil), f_unk(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cell) = b.emit_prim(tb, PrimOp::TupleMake, &[ni, tp[1]], f_unk(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, n_val], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, cell])?;
    let (_, to) = b.emit_theta(lb, tb, &[z, lnil], &[f_int(), f_unk()], sp())?;
    b.set_region_results(lb, &[to[1]])?;
    let (_, lv) = b.emit_gamma(erid, has_n, &[], &[eb, lb], &[f_unk()], sp())?;
    Ok(lv[0])
}

/// Adds `map_list(xs[, extra]) = if is_nil(xs) then #nil else (hd * mul_k + add_k [+ extra], map(tl[, extra]))`.
fn add_trmc_map_func(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: zed_intern::SymId,
    mul_k: i64,
    add_k: i64,
    with_extra_int: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let fname = interner.intern(name);
    let specs = if with_extra_int {
        vec![ParamSpec::new(f_unk()), ParamSpec::new(f_int())]
    } else {
        vec![ParamSpec::new(f_unk())]
    };
    let (fid, rid, ps) = b.begin_function(fname, &specs, false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, cm) = b.emit_const(br_rec, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
    let (_, ca) = b.emit_const(br_rec, ConstVal::Int(Int::from(add_k)), f_int(), sp())?;
    let (_, prod) = b.emit_prim(br_rec, PrimOp::Mul, &[hd, cm], f_int(), sp())?;
    let (_, shifted) = b.emit_prim(br_rec, PrimOp::Add, &[prod, ca], f_int(), sp())?;
    let mapped = if with_extra_int {
        b.emit_prim(br_rec, PrimOp::Add, &[shifted, rp[1]], f_int(), sp())?
            .1
    } else {
        shifted
    };
    let rec_args = if with_extra_int {
        vec![tl, rp[1]]
    } else {
        vec![tl]
    };
    let (_, rec) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &rec_args,
        &[f_unk()],
        sp(),
    )?;
    let (_, cons) = b.emit_prim(br_rec, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_rec, &[cons])?;
    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, nv) = b.emit_const(br_base, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_base, &[nv])?;
    let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br_rec, br_base], &[f_unk()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

/// Adds tail-recursive `sum_list(xs, acc)` (`list_slot = 0`) or `sum_list(acc, xs)` (`list_slot = 1`).
fn add_tail_fold_func(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: zed_intern::SymId,
    list_slot: usize,
) -> Result<FuncId, Box<dyn Error>> {
    let fname = interner.intern(name);
    let specs = if list_slot == 0 {
        [ParamSpec::new(f_unk()), ParamSpec::new(f_int())]
    } else {
        [ParamSpec::new(f_int()), ParamSpec::new(f_unk())]
    };
    let acc_slot = 1 - list_slot;
    let (fid, rid, ps) = b.begin_function(fname, &specs, false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[list_slot]], f_bool(), sp())?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[list_slot]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[list_slot]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(br_rec, PrimOp::Add, &[rp[acc_slot], hd], f_int(), sp())?;
    let call_args = if list_slot == 0 {
        [tl, nacc]
    } else {
        [nacc, tl]
    };
    let (_, tail) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &call_args,
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(br_rec, &[tail[0]])?;
    let (br_base, bp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(br_base, &[bp[acc_slot]])?;
    let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br_rec, br_base], &[f_int()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

fn build_deforest_module(
    interner: &mut Interner,
    list_slot: usize,
) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let map_fid = add_trmc_map_func(&mut b, interner, "map_list", nil, 3, 2, false)?;
    let sum_fid = add_tail_fold_func(&mut b, interner, "sum_list", nil, list_slot)?;
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let xs = emit_list_builder(&mut b, erid, eps[0], nil)?;
    let (_, mapped) = b.emit_apply(erid, ApplyTarget::Direct(map_fid), &[xs], &[f_unk()], sp())?;
    let (_, init_acc) = b.emit_const(erid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let sum_args = if list_slot == 0 {
        [mapped[0], init_acc]
    } else {
        [init_acc, mapped[0]]
    };
    let (_, ans) = b.emit_apply(
        erid,
        ApplyTarget::Direct(sum_fid),
        &sum_args,
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(erid, &[ans[0]])?;
    Ok((b.finish(), AtomTable::from_interner(interner)))
}

#[test]
fn rec_deforest_jit_parity_and_cert_both_slots() -> TestRes {
    for list_slot in [0usize, 1usize] {
        let mut interner = Interner::new();
        let (module, atoms) = build_deforest_module(&mut interner, list_slot)?;
        let res = optimize_rec_fuse(&module, &interner, &RecFuseConfig::release())?;
        assert_eq!(res.stats.deforest_fusions, 1);
        assert_eq!(res.stats.steps_applied, 1);
        assert_eq!(res.stats.deforested_allocs, 1);
        assert_eq!(res.cert.steps[0].kind, RecFuseKind::RecDeforest);
        let audit = verify_cert_and_codec(&module, &res.module, &res.cert, &interner)?;
        assert_eq!(audit.deforest_steps, 1);
        assert_eq!(audit.total_deforested_allocs, 1);
        verify_rec_fuse_step(&module, &res.module, &res.cert.steps[0], &interner)?;

        // Real Cranelift JIT parity (`n = 0, 1, 5, 20`) with `live_objects() == 0`.
        let outs = assert_jit_parity(&module, &res.module, atoms, &[0, 1, 5, 20])?;
        // Sum_{i=1..n} (3*i + 2) + 10 = 3*n*(n+1)/2 + 2*n + 10.
        assert_eq!(outs, vec!["int:10", "int:15", "int:65", "int:680"]);

        // Idempotence: second pass emits 0 steps and still verifies cleanly.
        let res2 = optimize_rec_fuse(&res.module, &interner, &RecFuseConfig::release())?;
        assert_eq!(res2.stats.steps_applied, 0);
        verify_cert_and_codec(&res.module, &res2.module, &res2.cert, &interner)?;

        // Composition with `optimize_reuse` preserves JIT parity and RC balance.
        let reuse = optimize_reuse(&res.module, &interner, &ReuseOptConfig::release())?;
        let outs_r = assert_jit_parity(&module, &reuse.module, atoms, &[0, 1, 5])?;
        assert_eq!(outs_r, vec!["int:10", "int:15", "int:65"]);
    }
    Ok(())
}

fn build_trmc_two_stage_module(
    interner: &mut Interner,
    with_extra: bool,
) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let f1 = add_trmc_map_func(&mut b, interner, "stage1", nil, 2, 1, false)?;
    let f2 = add_trmc_map_func(&mut b, interner, "stage2", nil, 3, 5, with_extra)?;
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let xs = emit_list_builder(&mut b, erid, eps[0], nil)?;
    let (_, mid) = b.emit_apply(erid, ApplyTarget::Direct(f1), &[xs], &[f_unk()], sp())?;
    let s2_args = if with_extra {
        let (_, k) = b.emit_const(erid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        vec![mid[0], k]
    } else {
        vec![mid[0]]
    };
    let (_, out) = b.emit_apply(erid, ApplyTarget::Direct(f2), &s2_args, &[f_unk()], sp())?;
    b.set_region_results(erid, &[out[0]])?;
    Ok((b.finish(), AtomTable::from_interner(interner)))
}

#[test]
fn trmc_stage_fuse_jit_parity_and_reuse_composition() -> TestRes {
    for with_extra in [false, true] {
        let mut interner = Interner::new();
        let (module, atoms) = build_trmc_two_stage_module(&mut interner, with_extra)?;
        let res = optimize_rec_fuse(&module, &interner, &RecFuseConfig::release())?;
        assert_eq!(res.stats.trmc_stage_fusions, 1);
        assert_eq!(res.stats.steps_applied, 1);
        assert_eq!(res.cert.steps[0].kind, RecFuseKind::TrmcStageFuse);
        let audit = verify_cert_and_codec(&module, &res.module, &res.cert, &interner)?;
        assert_eq!(audit.trmc_stage_steps, 1);

        let outs = assert_jit_parity(&module, &res.module, atoms, &[0, 1, 4, 10])?;
        assert!(outs[0].starts_with("atom:"));
        if with_extra {
            // n=1: stage1(1)=3, stage2(3, 7)=3*3+5+7=21
            assert!(outs[1].contains("int:21"), "got {}", outs[1]);
        } else {
            // n=1: stage1(1)=3, stage2(3)=3*3+5=14
            assert!(outs[1].contains("int:14"), "got {}", outs[1]);
        }

        // Compose with `optimize_reuse` and verify JIT parity stays bit-identical.
        let reuse = optimize_reuse(&res.module, &interner, &ReuseOptConfig::release())?;
        let outs_r = assert_jit_parity(&module, &reuse.module, atoms, &[0, 1, 4])?;
        assert_eq!(&outs_r[..3], &outs[..3]);
    }
    Ok(())
}

/// Emits canonical guarded `0..len` array fold `Gamma(len > 0, [empty -> init_acc, run -> Theta])`.
fn emit_guarded_array_fold(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr_val: ValueId,
    init_acc: ValueId,
    fold_op: PrimOp,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr_val], f_int(), sp())?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has_el) = b.emit_prim(rid, PrimOp::Gt, &[len_v, z0], f_bool(), sp())?;
    let b_specs = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (eb, ep) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    b.set_region_results(eb, &[ep[2]])?;

    let (rb, rp) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[0], tp[0]], f_int(), sp())?;
    let (_, nacc) = b.emit_prim(tb, fold_op, &[tp[1], elem], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, rp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nacc])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;

    let (_, gout) = b.emit_gamma(
        rid,
        has_el,
        &[arr_val, len_v, init_acc],
        &[eb, rb],
        &[f_int()],
        sp(),
    )?;
    Ok(gout[0])
}

fn build_theta_stream_module(
    interner: &mut Interner,
    with_filter: bool,
) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, arr0) = b.emit_prim(erid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, one) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], one], f_int(), sp())?;
    let (_, two) = b.emit_const(pb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, mapped) = b.emit_prim(pb, PrimOp::Mul, &[ni, two], f_int(), sp())?;
    let next_arr = if with_filter {
        let (_, cut) = b.emit_const(pb, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, keep) = b.emit_prim(pb, PrimOp::Ge, &[mapped, cut], f_bool(), sp())?;
        let g_specs = [ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())];
        let (skip_b, sp0) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
        b.set_region_results(skip_b, &[sp0[0]])?;
        let (push_b, pp0) = b.create_region(RegionKind::GammaBranch, &g_specs)?;
        let (_, pushed) = b.emit_prim(
            push_b,
            PrimOp::ArrayPush,
            &[pp0[0], pp0[1]],
            f_arr_int(),
            sp(),
        )?;
        b.set_region_results(push_b, &[pushed])?;
        b.emit_gamma(
            pb,
            keep,
            &[pp[1], mapped],
            &[skip_b, push_b],
            &[f_arr_int()],
            sp(),
        )?
        .1[0]
    } else {
        b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], mapped], f_arr_int(), sp())?
            .1
    };
    let (_, cont) = b.emit_prim(pb, PrimOp::Lt, &[ni, eps[0]], f_bool(), sp())?;
    b.set_region_results(pb, &[cont, ni, next_arr])?;
    let (_, po) = b.emit_theta(erid, pb, &[z, arr0], &[f_int(), f_arr_int()], sp())?;
    let (_, acc0) = b.emit_const(erid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let ans = emit_guarded_array_fold(&mut b, erid, po[1], acc0, PrimOp::Add)?;
    b.set_region_results(erid, &[ans])?;
    Ok((b.finish(), AtomTable::from_interner(interner)))
}

#[test]
fn theta_stream_to_fold_direct_and_filtered_jit_parity() -> TestRes {
    for with_filter in [false, true] {
        let mut interner = Interner::new();
        let (module, atoms) = build_theta_stream_module(&mut interner, with_filter)?;
        let res = optimize_rec_fuse(&module, &interner, &RecFuseConfig::release())?;
        assert_eq!(res.stats.container_stage_fusions, 1);
        assert_eq!(res.stats.steps_applied, 1);
        assert_eq!(res.cert.steps[0].kind, RecFuseKind::RecContainerFuse);
        assert!(matches!(
            res.cert.steps[0].witness,
            RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
                uses_linear_stride: false,
                ..
            }
        ));
        let audit = verify_cert_and_codec(&module, &res.module, &res.cert, &interner)?;
        assert_eq!(audit.container_stage_steps, 1);

        // `n=1` & `n=2` test empty filter result (`0` pushed elements)!
        let outs = assert_jit_parity(&module, &res.module, atoms, &[1, 2, 5, 10])?;
        if with_filter {
            // keep 2*i >= 6 => i >= 3. n=1,2: 5; n=5: 5+6+8+10=29; n=10: 5+6+8+..+20=109
            assert_eq!(outs, vec!["int:5", "int:5", "int:29", "int:109"]);
        } else {
            // 5 + 2*n*(n+1)/2: n=1->7, n=2->11, n=5->35, n=10->115
            assert_eq!(outs, vec!["int:7", "int:11", "int:35", "int:115"]);
        }
    }
    Ok(())
}

fn affine_bijection_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::from_bytes([0u8; 32]),
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::from(3),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn non_affine_xor_swizzle_cert(interner: &Interner) -> ZirInjectivityCert {
    // Entry 10 GF(2) 3-bit non-diagonal involution on Z: k ^ ((k & 4) >> 2).
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::from_bytes([0u8; 32]),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: vec![0b001, 0b010, 0b101],
            inverse_masks: vec![0b001, 0b010, 0b101],
            outer_affine: Some((Int::from(8), Int::zero())),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn build_reindex_map_fold_module(
    interner: &mut Interner,
    affine: bool,
    fold_op: PrimOp,
    init_val: i64,
    share_key_fn: bool,
) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);

    // Build Map<Int, Int> with keys 0..n and values (k + 1) * 3.
    let (_, m0) = b.emit_prim(erid, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (mb, mp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
    )?;
    let (_, one) = b.emit_const(mb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, kp1) = b.emit_prim(mb, PrimOp::Add, &[mp[0], one], f_int(), sp())?;
    let (_, three) = b.emit_const(mb, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, val) = b.emit_prim(mb, PrimOp::Mul, &[kp1, three], f_int(), sp())?;
    let (_, nm) = b.emit_prim(mb, PrimOp::MapSet, &[mp[1], mp[0], val], f_map_int(), sp())?;
    let (_, cont) = b.emit_prim(mb, PrimOp::Lt, &[kp1, eps[0]], f_bool(), sp())?;
    b.set_region_results(mb, &[cont, kp1, nm])?;
    let (_, mo) = b.emit_theta(erid, mb, &[z, m0], &[f_int(), f_map_int()], sp())?;

    // Bijective TotalPure key_fn lambda: k*2+3 (affine) or k ^ ((k & 4) >> 2) (Entry-10 non-affine swizzle).
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let new_k = if affine {
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, c3) = b.emit_const(kfr, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (_, mul) = b.emit_prim(kfr, PrimOp::Mul, &[kfp[0], c2], f_int(), sp())?;
        b.emit_prim(kfr, PrimOp::Add, &[mul, c3], f_int(), sp())?.1
    } else {
        let (_, c4) = b.emit_const(kfr, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, b2) = b.emit_prim(kfr, PrimOp::BitAnd, &[kfp[0], c4], f_int(), sp())?;
        let (_, sh) = b.emit_prim(kfr, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
        b.emit_prim(kfr, PrimOp::BitXor, &[kfp[0], sh], f_int(), sp())?
            .1
    };
    b.set_region_results(kfr, &[new_k])?;
    let (_, key_fn) = b.emit_lambda(erid, kfr, 1, 1, &[], f_fn_int(), sp())?;

    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: if affine {
            affine_bijection_cert(interner)
        } else {
            non_affine_xor_swizzle_cert(interner)
        },
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (_, reindexed) = b.emit_reindex(erid, mo[1], key_fn, None, spec, f_map_int(), sp())?;
    let (_, vals) = b.emit_prim(erid, PrimOp::MapValues, &[reindexed], f_arr_int(), sp())?;
    let (_, init_acc) = b.emit_const(erid, ConstVal::Int(Int::from(init_val)), f_int(), sp())?;
    let fold_ans = emit_guarded_array_fold(&mut b, erid, vals, init_acc, fold_op)?;
    let final_ans = if share_key_fn {
        let (_, k_applied) = b.emit_apply(
            erid,
            ApplyTarget::Indirect,
            &[key_fn, eps[0]],
            &[f_int()],
            sp(),
        )?;
        b.emit_prim(erid, PrimOp::Add, &[fold_ans, k_applied[0]], f_int(), sp())?
            .1
    } else {
        fold_ans
    };
    b.set_region_results(erid, &[final_ans])?;
    Ok((b.finish(), AtomTable::from_interner(interner)))
}

#[test]
fn reindex_map_fold_affine_and_entry10_xor_swizzle_jit_parity() -> TestRes {
    let cases = [
        (true, PrimOp::Add, 0i64, false),
        (false, PrimOp::Add, 0i64, false),
        (false, PrimOp::Mul, 1i64, false),
        (true, PrimOp::BitXor, 0i64, true),
    ];
    for (affine, op, init_v, share_kf) in cases {
        let mut interner = Interner::new();
        let (module, atoms) =
            build_reindex_map_fold_module(&mut interner, affine, op, init_v, share_kf)?;
        let res = optimize_rec_fuse(&module, &interner, &RecFuseConfig::release())?;
        assert_eq!(res.stats.container_stage_fusions, 1);
        assert_eq!(res.stats.steps_applied, 1);
        assert!(matches!(
            res.cert.steps[0].witness,
            RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                is_affine_layout,
                uses_linear_stride,
                ..
            } if is_affine_layout == affine && uses_linear_stride == affine
        ));
        let audit = verify_cert_and_codec(&module, &res.module, &res.cert, &interner)?;
        assert_eq!(audit.container_stage_steps, 1);
        assert!(res.module.remaps.is_empty());

        let outs = assert_jit_parity(&module, &res.module, atoms, &[1, 4, 8])?;
        assert_eq!(outs.len(), 3);
    }
    Ok(())
}

#[test]
fn metadata_preservation_alias_downgrade_debug_and_budget_controls() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let field_sym = interner.intern("x");
    let err_atom = interner.intern("err");
    let mut b = ModuleBuilder::new();
    let map_fid = add_trmc_map_func(&mut b, &mut interner, "map_list", nil, 2, 1, false)?;
    let sum_fid = add_tail_fold_func(&mut b, &mut interner, "sum_list", nil, 0)?;

    // Helper function carrying keypaths (root + derived with DynamicKey), Discard remap,
    // AliasClass::Region, AliasClass::Unique multi-use, LoadParam, ElseHandle, PortCall, Return.
    let helper_sym = interner.intern("helper_meta");
    let f_unique_int = EdgeFact {
        alias: AliasClass::Unique,
        ..f_int()
    };
    let (_, hrid, hps) = b.begin_function(
        helper_sym,
        &[
            ParamSpec::new(f_unique_int.clone()),
            ParamSpec::new(f_map_int()),
        ],
        false,
        sp(),
    )?;
    let f_reg_int = EdgeFact {
        alias: AliasClass::Region(hrid),
        ..f_int()
    };
    let (_, lp) = b.emit_load_param(hrid, 0, f_unique_int, sp())?;
    let (_, one_h) = b.emit_const(hrid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, sum_u) = b.emit_prim(hrid, PrimOp::Add, &[lp, one_h], f_reg_int, sp())?;
    let (pr_r, pr_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, z) = b.emit_const(pr_r, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt) = b.emit_prim(pr_r, PrimOp::Gt, &[pr_p[0], z], f_bool(), sp())?;
    b.set_region_results(pr_r, &[gt])?;
    let (_, pred_fn) = b.emit_lambda(hrid, pr_r, 1, 1, &[], f_fn_int(), sp())?;
    let (_, disc) = b.emit_discard(
        hrid,
        hps[1],
        pred_fn,
        true,
        EmptyLevelPolicy::PreserveEmpty,
        None,
        f_map_int(),
        sp(),
    )?;
    let kp_root = ValueKeyPath::root(hps[1], KeyPath::root(), OriginDescriptor::synthetic());
    let kp_der = ValueKeyPath::derived(
        disc,
        hps[1],
        LineageTransform::Preserve,
        KeyPath::root()
            .child(KeyStep::Field(field_sym))
            .child(KeyStep::DynamicKey(sum_u)),
        OriginDescriptor::synthetic(),
    );
    b.attach_keypath(kp_root)?;
    b.attach_keypath(kp_der)?;
    let (body_eh, bep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
    b.set_region_results(body_eh, &[bep[0]])?;
    let (eb, ep) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    b.set_region_results(eb, &[ep[0]])?;
    let (_, eh) = b.emit_else_handle(
        hrid,
        body_eh,
        &[ElseArm {
            atom: err_atom,
            handler: eb,
        }],
        None,
        &[sum_u],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(hrid, &[eh[0]])?;

    // Entry function with 2 sequential fusible deforest pairs (tests budget=1 vs release=2).
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let xs1 = emit_list_builder(&mut b, erid, eps[0], nil)?;
    let (_, m1) = b.emit_apply(erid, ApplyTarget::Direct(map_fid), &[xs1], &[f_unk()], sp())?;
    let (_, z0) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, s1) = b.emit_apply(
        erid,
        ApplyTarget::Direct(sum_fid),
        &[m1[0], z0],
        &[f_int()],
        sp(),
    )?;
    let xs2 = emit_list_builder(&mut b, erid, eps[0], nil)?;
    let (_, m2) = b.emit_apply(erid, ApplyTarget::Direct(map_fid), &[xs2], &[f_unk()], sp())?;
    let (_, s2) = b.emit_apply(
        erid,
        ApplyTarget::Direct(sum_fid),
        &[m2[0], s1[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(erid, &[s2[0]])?;

    let module = b.finish();
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. Debug mode: 0 steps, verified identity cert.
    let dbg = optimize_rec_fuse(&module, &interner, &RecFuseConfig::debug())?;
    assert_eq!(dbg.stats.steps_applied, 0);
    verify_cert_and_codec(&module, &dbg.module, &dbg.cert, &interner)?;

    // 2. Budget = 1: fuses exactly 1 pair, preserves remaps & keypaths.
    let b1_cfg = RecFuseConfig {
        max_fusions: 1,
        ..RecFuseConfig::release()
    };
    let b1 = optimize_rec_fuse(&module, &interner, &b1_cfg)?;
    assert_eq!(b1.stats.steps_applied, 1);
    assert!(b1.stats.budget_exhausted);
    assert_eq!(b1.module.remaps.len(), 1);
    assert_eq!(b1.module.keypaths.len(), 2);
    verify_cert_and_codec(&module, &b1.module, &b1.cert, &interner)?;

    // 3. Release mode: fuses BOTH pairs in a multi-step verified chain + JIT parity!
    let full = optimize_rec_fuse(&module, &interner, &RecFuseConfig::release())?;
    assert_eq!(full.stats.steps_applied, 2);
    assert_eq!(full.stats.deforest_fusions, 2);
    assert_eq!(full.module.remaps.len(), 1);
    assert_eq!(full.module.keypaths.len(), 2);
    verify_cert_and_codec(&module, &full.module, &full.cert, &interner)?;
    let outs = assert_jit_parity(&module, &full.module, atoms, &[0, 3, 7])?;
    assert_eq!(outs, vec!["int:0", "int:30", "int:126"]);
    Ok(())
}

#[test]
fn value_hole_and_deforest_10000_deep_chain_parity_and_failure_order() -> TestRes {
    let deep: Vec<i64> = (1..=10_000).collect();

    // 1. 10,000-deep DeforestMapFold (`Sum`, `WeightedSum`) + `0`-alloc in-place parity.
    for (fold_op, init_acc) in [
        (RecFuseFoldOp::Sum, 7i64),
        (RecFuseFoldOp::WeightedSum, 1i64),
    ] {
        let stage = RecFuseStageOp::MapAffine { scale: 3, bias: 1 };
        let spec = RecFuseChainSpec::DeforestMapFold {
            stage1: stage,
            fold_op,
            init_acc,
        };
        let rep = verify_rec_fuse_chain_parity(&deep, spec)?;
        assert_eq!(rep.fused.max_stack_depth, 1);
        assert_eq!(rep.fused.intermediate_cell_allocs, 0);
        assert_eq!(rep.fused.live_objects, 0);
        assert_eq!(rep.reference.intermediate_cell_allocs, deep.len());
        let (ip_res, ip_stats) = eval_rec_fuse_deforest_in_place(&deep, stage, fold_op, init_acc);
        assert_eq!(ip_stats.intermediate_cell_allocs, 0);
        assert_eq!(ip_stats.output_cell_allocs, 0);
        let fused_out = eval_rec_fuse_fused(&deep, spec).outcome;
        assert_eq!(ip_res.map(|v| vec![v]), fused_out);
    }

    // 2. 10,000-deep TrmcTwoStage (unique in-place = 0 allocs; shared = N output allocs, 0 intermediates).
    for input_unique in [true, false] {
        let spec = RecFuseChainSpec::TrmcTwoStage {
            stage1: RecFuseStageOp::MapAffine { scale: 2, bias: 3 },
            stage2: RecFuseStageOp::MapAffine { scale: 5, bias: -1 },
            input_unique,
        };
        let rep = verify_rec_fuse_chain_parity(&deep, spec)?;
        assert_eq!(rep.fused.max_stack_depth, 1);
        assert_eq!(rep.fused.intermediate_cell_allocs, 0);
        assert_eq!(rep.fused.live_objects, 0);
        assert_eq!(
            rep.fused.output_cell_allocs,
            if input_unique { 0 } else { deep.len() }
        );
    }
    let mut arena: Vec<ValueHoleNode> = deep
        .iter()
        .enumerate()
        .map(|(i, &v)| ValueHoleNode {
            head: v,
            tail: (i + 1 < deep.len()).then_some(i + 1),
            rc: 1,
        })
        .collect();
    let (trmc_ok, trmc_st) = eval_rec_fuse_trmc_in_place(
        &mut arena,
        Some(0),
        RecFuseStageOp::MapAffine { scale: 2, bias: 3 },
        RecFuseStageOp::MapAffine { scale: 5, bias: -1 },
        true,
    );
    assert!(trmc_ok.is_ok());
    assert_eq!(trmc_st.intermediate_cell_allocs, 0);
    assert_eq!(trmc_st.output_cell_allocs, 0);
    assert_eq!(trmc_st.in_place_reuses, 10_000);
    assert_eq!(arena[0].head, 24);
    assert_eq!(arena[9_999].head, (10_000 * 2 + 3) * 5 - 1);

    // 3. FilterAtLeast 10,000-deep parity + exact empty filter result.
    let fspec = RecFuseChainSpec::DeforestMapFold {
        stage1: RecFuseStageOp::FilterAtLeast { threshold: 5_001 },
        fold_op: RecFuseFoldOp::Sum,
        init_acc: 0,
    };
    let frep = verify_rec_fuse_chain_parity(&deep, fspec)?;
    assert_eq!(frep.fused.intermediate_cell_allocs, 0);
    let _ = verify_rec_fuse_chain_parity(&[1, 2, 3], fspec)?;

    // 4. Mid-chain failure-atom parity & drop safety: when stage1 fails at index 17,
    //    BOTH reference & fused return Err(42), `live_objects == 0`, AND `stage2_invocations == 17`!
    let fail_spec = RecFuseChainSpec::TrmcTwoStage {
        stage1: RecFuseStageOp::MapFallible {
            bias: 1,
            abort_on: 18,
            fail_atom_id: 42,
        },
        stage2: RecFuseStageOp::MapAffine { scale: 7, bias: 1 },
        input_unique: false,
    };
    let r_ref = eval_rec_fuse_reference(&deep, fail_spec);
    let r_fus = eval_rec_fuse_fused(&deep, fail_spec);
    assert_eq!(r_ref.outcome, r_fus.outcome);
    assert_eq!(r_fus.outcome, Err(42));
    assert_eq!(r_fus.stats.live_objects, 0);
    assert_eq!(r_fus.stats.stage2_invocations, 17);
    let mut farena: Vec<ValueHoleNode> = [1, 2, 18, 4]
        .iter()
        .enumerate()
        .map(|(i, &v)| ValueHoleNode {
            head: v,
            tail: (i + 1 < 4).then_some(i + 1),
            rc: 1,
        })
        .collect();
    let (ip_err, ip_st) = eval_rec_fuse_trmc_in_place(
        &mut farena,
        Some(0),
        RecFuseStageOp::MapFallible {
            bias: 1,
            abort_on: 18,
            fail_atom_id: 42,
        },
        RecFuseStageOp::MapAffine { scale: 7, bias: 1 },
        true,
    );
    assert_eq!(ip_err, Err(42));
    assert_eq!(ip_st.stage2_invocations, 2);

    // 5. Stage2 failure on element 5 + DeforestMapFold producer/consumer failure atoms.
    let s2_fail = RecFuseChainSpec::TrmcTwoStage {
        stage1: RecFuseStageOp::MapAffine { scale: 1, bias: 0 },
        stage2: RecFuseStageOp::MapFallible {
            bias: 2,
            abort_on: 6,
            fail_atom_id: 99,
        },
        input_unique: true,
    };
    let rep2 = verify_rec_fuse_chain_parity(&deep[..20], s2_fail)?;
    assert_eq!(rep2.fused.live_objects, 0);
    let df_fail = RecFuseChainSpec::DeforestMapFold {
        stage1: RecFuseStageOp::MapFallible {
            bias: 0,
            abort_on: 5,
            fail_atom_id: 77,
        },
        fold_op: RecFuseFoldOp::Sum,
        init_acc: 0,
    };
    let _ = verify_rec_fuse_chain_parity(&deep[..20], df_fail)?;
    let (df_ip, _) = eval_rec_fuse_deforest_in_place(
        &deep[..20],
        RecFuseStageOp::MapFallible {
            bias: 0,
            abort_on: 5,
            fail_atom_id: 77,
        },
        RecFuseFoldOp::Sum,
        0,
    );
    assert_eq!(df_ip, Err(77));
    let fold_fail = RecFuseChainSpec::DeforestMapFold {
        stage1: RecFuseStageOp::MapAffine { scale: 1, bias: 0 },
        fold_op: RecFuseFoldOp::SumFallible {
            abort_on: 4,
            fail_atom_id: 88,
        },
        init_acc: 0,
    };
    let _ = verify_rec_fuse_chain_parity(&deep[..20], fold_fail)?;
    Ok(())
}
