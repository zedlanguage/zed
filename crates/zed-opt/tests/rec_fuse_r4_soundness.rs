//! Ring-4 soundness and scaling regression tests for `zed-opt::rec_fuse`:
//! - Pre-`Gamma` & `next_prod_args` `MayFailPure` rejection in both
//!   `RecDeforest` and `TrmcStageFuse` (plus live Cranelift JIT before-vs-after parity),
//! - `Eq`/`Ne`/`ArrayPush(_, elem)` non-bubbling rejection vs `ArrayPush(arr, _)` &
//!   canonical `Theta` stream -> guarded `ArrayGet` acceptance with live Cranelift
//!   JIT parity (both normal and failing inputs),
//! - Forged `EdgeFact::typed(Map(_, Int))` and `init_acc` rejection,
//! - `key_fn` structural binding, unbounded `BitSwizzle`, and diverging
//!   `NodeKind::Theta` rejection vs bounded-domain `BitSwizzle` acceptance,
//! - `300`-step (`> 256`) fusion + verification and zero-fusion lazy-clone parity.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{RecFuseConfig, optimize_rec_fuse};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{decode_rec_fuse_cert, encode_rec_fuse_cert, verify_rec_fuse_cert};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, FuncId, IntInterval,
    LineageTransform, ModuleBuilder, ModuleRcPlan, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ReindexEmitSpec, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirType, ZirWitnessDetail,
    alpha_hash_cert, plan_module_rc, validate_module,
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
                "JIT parity mismatch at input={n}, proof_opts={proof_opts}"
            );
            canon = a_out;
        }
        outs.push(canon);
    }
    Ok(outs)
}

fn add_tail_sum(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    nil: zed_intern::SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner.intern("sum_list");
    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (fid, rid, ps) = b.begin_function(sym, &specs, false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(br_r, PrimOp::Add, &[rp[1], hd], f_int(), sp())?;
    let (_, tail) = b.emit_apply(
        br_r,
        ApplyTarget::Direct(fid),
        &[tl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(br_r, &[tail[0]])?;
    let (br_b, bp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(br_b, &[bp[1]])?;
    let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br_r, br_b], &[f_int()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

fn add_trmc_map(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: zed_intern::SymId,
    mul_k: i64,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner.intern(name);
    let (fid, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, cm) = b.emit_const(br_r, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
    let (_, mapped) = b.emit_prim(br_r, PrimOp::Mul, &[hd, cm], f_int(), sp())?;
    let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, g) = b.emit_gamma(rid, is_n, &[ps[0]], &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

fn emit_guarded_sum_fold(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr_val: ValueId,
    init_acc: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr_val], f_int(), sp())?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt) = b.emit_prim(rid, PrimOp::Gt, &[len_v, z0], f_bool(), sp())?;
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
    let (_, nacc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], elem], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, rp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nacc])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (gn, go) = b.emit_gamma(
        rid,
        gt,
        &[arr_val, len_v, init_acc],
        &[eb, rb],
        &[f_int()],
        sp(),
    )?;
    Ok((gn, go[0]))
}

fn build_prod_with_may_fail_control(
    interner: &mut Interner,
    in_header: bool,
    trmc_pair: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let p_sym = interner.intern("prod_ctl");
    let p_specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (pfid, prid, pps) = b.begin_function(p_sym, &p_specs, false, sp())?;
    let (_, c10) = b.emit_const(prid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, is_n) = b.emit_prim(prid, PrimOp::AtomIs(nil), &[pps[0]], f_bool(), sp())?;
    let d_for_gamma = if in_header {
        b.emit_prim(prid, PrimOp::Div, &[c10, pps[1]], f_int(), sp())?
            .1
    } else {
        pps[1]
    };
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &p_specs)?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, out_hd) = b.emit_prim(br_r, PrimOp::Add, &[hd, rp[1]], f_int(), sp())?;
    let next_d = if in_header {
        rp[1]
    } else {
        let (_, c100) = b.emit_const(br_r, ConstVal::Int(Int::from(100)), f_int(), sp())?;
        b.emit_prim(br_r, PrimOp::Div, &[c100, rp[1]], f_int(), sp())?
            .1
    };
    let (_, rec) = b.emit_apply(
        br_r,
        ApplyTarget::Direct(pfid),
        &[tl, next_d],
        &[f_unk()],
        sp(),
    )?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[out_hd, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &p_specs)?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, g) = b.emit_gamma(
        prid,
        is_n,
        &[pps[0], d_for_gamma],
        &[br_r, br_b],
        &[f_unk()],
        sp(),
    )?;
    b.set_region_results(prid, &[g[0]])?;

    let second = if trmc_pair {
        add_trmc_map(&mut b, interner, "stage2", nil, 2)?
    } else {
        add_tail_sum(&mut b, interner, nil)?
    };
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let (_, nv) = b.emit_const(erid, ConstVal::Atom(nil), f_unk(), sp())?;
    let (_, two) = b.emit_const(erid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, cell2) = b.emit_prim(erid, PrimOp::TupleMake, &[two, nv], f_unk(), sp())?;
    let (_, one) = b.emit_const(erid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, cell) = b.emit_prim(erid, PrimOp::TupleMake, &[one, cell2], f_unk(), sp())?;
    let (_, produced) = b.emit_apply(
        erid,
        ApplyTarget::Direct(pfid),
        &[cell, eps[0]],
        &[f_unk()],
        sp(),
    )?;
    if trmc_pair {
        let (_, res) = b.emit_apply(
            erid,
            ApplyTarget::Direct(second),
            &[produced[0]],
            &[f_unk()],
            sp(),
        )?;
        b.set_region_results(erid, &[res[0]])?;
    } else {
        let (_, z0) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, res) = b.emit_apply(
            erid,
            ApplyTarget::Direct(second),
            &[produced[0], z0],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(erid, &[res[0]])?;
    }
    Ok(b.finish())
}

#[test]
fn rejects_may_fail_header_and_next_args_in_rec_and_trmc() -> TestRes {
    let cfg = RecFuseConfig::release();
    for trmc_pair in [false, true] {
        for in_header in [true, false] {
            let mut interner = Interner::new();
            let module = build_prod_with_may_fail_control(&mut interner, in_header, trmc_pair)?;
            let res = optimize_rec_fuse(&module, &interner, &cfg)?;
            assert_eq!(
                res.stats.steps_applied, 0,
                "must refuse fusion for trmc_pair={trmc_pair}, in_header={in_header}"
            );
            // Live Cranelift JIT parity confirms before == after on normal & div-by-zero inputs.
            let atoms = AtomTable::from_interner(&mut interner);
            let outs = assert_jit_parity(&module, &res.module, atoms, &[0, 2])?;
            assert!(
                outs[0].contains("atom:") && outs[0] != outs[1],
                "div-by-zero input must preserve failure atom, got {} vs {}",
                outs[0],
                outs[1]
            );
        }
    }
    Ok(())
}

fn build_may_fail_prod_consumer_module(
    interner: &mut Interner,
    cons_mode: u8,
) -> Result<ZirModule, Box<dyn Error>> {
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    // Producer: map_div(xs, d) = if is_nil(xs) then #nil else (xs.0 / d, map_div(xs.1, d)).
    let psym = interner.intern("map_div");
    let pspecs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (pfid, prid, pps) = b.begin_function(psym, &pspecs, false, sp())?;
    let (_, is_n) = b.emit_prim(prid, PrimOp::AtomIs(nil), &[pps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &pspecs)?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, q) = b.emit_prim(br_r, PrimOp::Div, &[hd, rp[1]], f_int(), sp())?;
    let (_, rec) = b.emit_apply(
        br_r,
        ApplyTarget::Direct(pfid),
        &[tl, rp[1]],
        &[f_unk()],
        sp(),
    )?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[q, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &pspecs)?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, g) = b.emit_gamma(prid, is_n, &pps, &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(prid, &[g[0]])?;

    // Consumer with non-bubbling prim op (`Eq`, `Ne`, or `ArrayPush(acc, elem)`).
    let csym = interner.intern("cons_nb");
    let acc_fact = if cons_mode == 2 { f_arr_int() } else { f_int() };
    let cspecs = [ParamSpec::new(f_unk()), ParamSpec::new(acc_fact.clone())];
    let (cfid, crid, cps) = b.begin_function(csym, &cspecs, false, sp())?;
    let (_, cis_n) = b.emit_prim(crid, PrimOp::AtomIs(nil), &[cps[0]], f_bool(), sp())?;
    let (cbr_r, crp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    let (_, chd) = b.emit_prim(cbr_r, PrimOp::TupleGet(0), &[crp[0]], f_int(), sp())?;
    let (_, ctl) = b.emit_prim(cbr_r, PrimOp::TupleGet(1), &[crp[0]], f_unk(), sp())?;
    let nacc = match cons_mode {
        0 => {
            let (_, z) = b.emit_const(cbr_r, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, eq) = b.emit_prim(cbr_r, PrimOp::Eq, &[chd, z], f_bool(), sp())?;
            let (_, one) = b.emit_const(cbr_r, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (t_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(t_b, &[one])?;
            let (f_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(f_b, &[z])?;
            let (_, inc) = b.emit_gamma(cbr_r, eq, &[], &[f_b, t_b], &[f_int()], sp())?;
            b.emit_prim(cbr_r, PrimOp::Add, &[crp[1], inc[0]], f_int(), sp())?
                .1
        }
        1 => {
            let (_, z) = b.emit_const(cbr_r, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, ne) = b.emit_prim(cbr_r, PrimOp::Ne, &[chd, z], f_bool(), sp())?;
            let (_, one) = b.emit_const(cbr_r, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (t_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(t_b, &[one])?;
            let (f_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(f_b, &[z])?;
            let (_, inc) = b.emit_gamma(cbr_r, ne, &[], &[f_b, t_b], &[f_int()], sp())?;
            b.emit_prim(cbr_r, PrimOp::Add, &[crp[1], inc[0]], f_int(), sp())?
                .1
        }
        _ => {
            b.emit_prim(cbr_r, PrimOp::ArrayPush, &[crp[1], chd], f_arr_int(), sp())?
                .1
        }
    };
    let (_, ctail) = b.emit_apply(
        cbr_r,
        ApplyTarget::Direct(cfid),
        &[ctl, nacc],
        std::slice::from_ref(&acc_fact),
        sp(),
    )?;
    b.set_region_results(cbr_r, &[ctail[0]])?;
    let (cbr_b, cbp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    b.set_region_results(cbr_b, &[cbp[1]])?;
    let (_, cg) = b.emit_gamma(
        crid,
        cis_n,
        &cps,
        &[cbr_r, cbr_b],
        std::slice::from_ref(&acc_fact),
        sp(),
    )?;
    b.set_region_results(crid, &[cg[0]])?;

    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(
        main_sym,
        &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(efid);
    let (_, mapped) = b.emit_apply(
        erid,
        ApplyTarget::Direct(pfid),
        &[eps[0], eps[1]],
        &[f_unk()],
        sp(),
    )?;
    let init = if cons_mode == 2 {
        b.emit_prim(erid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
            .1
    } else {
        b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?
            .1
    };
    let (_, out) = b.emit_apply(
        erid,
        ApplyTarget::Direct(cfid),
        &[mapped[0], init],
        &[acc_fact],
        sp(),
    )?;
    b.set_region_results(erid, &[out[0]])?;
    Ok(b.finish())
}

#[test]
fn rejects_non_bubbling_ops_and_accepts_strict_theta_stream() -> TestRes {
    let cfg = RecFuseConfig::release();
    // 1. Negative controls: `Eq` (0), `Ne` (1), and `ArrayPush(acc, elem)` (2) do NOT bubble.
    for mode in [0u8, 1, 2] {
        let mut interner = Interner::new();
        let m = build_may_fail_prod_consumer_module(&mut interner, mode)?;
        let res = optimize_rec_fuse(&m, &interner, &cfg)?;
        assert_eq!(
            res.stats.steps_applied, 0,
            "consumer mode {mode} must NOT fuse MayFailPure producer"
        );
    }

    // 2. Positive control: `MayFailPure` `Theta` stream producer
    //    (computes `100 / div` per step) -> canonical guarded `ArrayGet` -> `Add` consumer
    //    MUST fuse, verify, and match live Cranelift JIT before-vs-after on both normal
    //    (`div = 2, 5`) and failing (`div = 0`) inputs!
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let fmain = interner.intern("stream_div_fold");
    let (fid, rid, ps) = b.begin_function(fmain, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, n5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, empty) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, c100) = b.emit_const(ptb, ConstVal::Int(Int::from(100)), f_int(), sp())?;
    let (_, q) = b.emit_prim(ptb, PrimOp::Div, &[c100, ps[0]], f_int(), sp())?;
    let (_, v) = b.emit_prim(ptb, PrimOp::Add, &[q, ptp[0]], f_int(), sp())?;
    let (_, pushed) = b.emit_prim(ptb, PrimOp::ArrayPush, &[ptp[1], v], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(ptb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(ptb, PrimOp::Lt, &[ni, n5], f_bool(), sp())?;
    b.set_region_results(ptb, &[cont, ni, pushed])?;
    let (_, pto) = b.emit_theta(rid, ptb, &[z, empty], &[f_int(), f_arr_int()], sp())?;
    let (_, ans) = emit_guarded_sum_fold(&mut b, rid, pto[1], z)?;
    b.set_region_results(rid, &[ans])?;
    let module = b.finish();

    let res = optimize_rec_fuse(&module, &interner, &cfg)?;
    assert_eq!(res.stats.steps_applied, 1);
    assert_eq!(res.stats.container_stage_fusions, 1);
    let rep = verify_rec_fuse_cert(&module, &res.module, &res.cert, &interner)?;
    assert_eq!(rep.container_stage_steps, 1);

    let atoms = AtomTable::from_interner(&mut interner);
    let outs = assert_jit_parity(&module, &res.module, atoms, &[0, 2, 5])?;
    assert!(
        outs[0].starts_with("atom:"),
        "expected div_zero atom, got {}",
        outs[0]
    );
    assert_eq!(outs[1], "int:260");
    assert_eq!(outs[2], "int:110");
    Ok(())
}

fn signed_affine_spec(interner: &Interner) -> ReindexEmitSpec {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::one(),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    }
}

fn emit_affine_2k_plus_1(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, c1) = b.emit_const(kfr, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, mul) = b.emit_prim(kfr, PrimOp::Mul, &[kfp[0], c2], f_int(), sp())?;
    let (_, out) = b.emit_prim(kfr, PrimOp::Add, &[mul, c1], f_int(), sp())?;
    b.set_region_results(kfr, &[out])?;
    Ok(b.emit_lambda(rid, kfr, 1, 1, &[], f_fn_int(), sp())?.1)
}

#[test]
fn rejects_forged_reindex_and_accepts_bounded_swizzle() -> TestRes {
    let cfg = RecFuseConfig::release();

    // 1. Forged `MapMake` carrying failure atom under forged `Map(Int, Int)` edge fact -> refused.
    {
        let mut interner = Interner::new();
        let boom = interner.intern("boom");
        let spec = signed_affine_spec(&interner);
        let mut b = ModuleBuilder::new();
        let fmain = interner.intern("forged_map_make");
        let (fid, rid, _) = b.begin_function(fmain, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, bad_v) = b.emit_const(rid, ConstVal::Atom(boom), f_int(), sp())?;
        let (_, m) = b.emit_prim(rid, PrimOp::MapMake, &[k0, bad_v], f_map_int(), sp())?;
        let key_fn = emit_affine_2k_plus_1(&mut b, rid)?;
        let (_, mid) = b.emit_reindex(rid, m, key_fn, None, spec, f_map_int(), sp())?;
        let (_, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, ans) = emit_guarded_sum_fold(&mut b, rid, vals, z)?;
        b.set_region_results(rid, &[ans])?;
        let res = optimize_rec_fuse(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.steps_applied, 0);
    }

    // 2. Forged `init_acc` carrying failure atom under forged `EdgeFact::typed(Int)` -> refused.
    {
        let mut interner = Interner::new();
        let boom = interner.intern("boom");
        let spec = signed_affine_spec(&interner);
        let mut b = ModuleBuilder::new();
        let fmain = interner.intern("forged_init_acc");
        let (fid, rid, ps) = b.begin_function(fmain, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let key_fn = emit_affine_2k_plus_1(&mut b, rid)?;
        let (_, mid) = b.emit_reindex(rid, ps[0], key_fn, None, spec, f_map_int(), sp())?;
        let (_, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
        let (_, bad_init) = b.emit_const(rid, ConstVal::Atom(boom), f_int(), sp())?;
        let (_, ans) = emit_guarded_sum_fold(&mut b, rid, vals, bad_init)?;
        b.set_region_results(rid, &[ans])?;
        let res = optimize_rec_fuse(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.steps_applied, 0);
    }

    // 3. Mismatched `key_fn` body (`Const(0)`) vs signed `MonotoneIntAffine` -> refused.
    {
        let mut interner = Interner::new();
        let spec = signed_affine_spec(&interner);
        let mut b = ModuleBuilder::new();
        let fmain = interner.intern("mismatched_key_fn");
        let (fid, rid, ps) = b.begin_function(fmain, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let (kfr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, z0) = b.emit_const(kfr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(kfr, &[z0])?;
        let (_, key_fn) = b.emit_lambda(rid, kfr, 1, 1, &[], f_fn_int(), sp())?;
        let (_, mid) = b.emit_reindex(rid, ps[0], key_fn, None, spec, f_map_int(), sp())?;
        let (_, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, ans) = emit_guarded_sum_fold(&mut b, rid, vals, z)?;
        b.set_region_results(rid, &[ans])?;
        let res = optimize_rec_fuse(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.steps_applied, 0);
    }

    // 4. Unbounded `BitSwizzle` (`outer_affine: None` without `[0, 7]` domain) -> refused;
    //    with proven `[0, 7]` `DomainSummary` -> ACCEPTED & verified!
    for bounded in [false, true] {
        let mut interner = Interner::new();
        let mut cert = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::BitSwizzleAffine,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail: ZirWitnessDetail::BitSwizzle {
                width_bits: 3,
                basis_masks: vec![0b001, 0b010, 0b101],
                inverse_masks: vec![0b001, 0b010, 0b101],
                outer_affine: None,
            },
            sub_witnesses: Vec::new(),
        };
        cert.digest = alpha_hash_cert(&cert, &interner);
        let spec = ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            keypath: None,
        };
        let mut b = ModuleBuilder::new();
        let fmain = interner.intern("swizzle_dom");
        let (fid, rid, ps) = b.begin_function(fmain, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let mut kp_fact = f_int();
        if bounded {
            kp_fact.domain = Some(DomainSummary::from_interval(IntInterval {
                lo: Some(Int::zero()),
                hi: Some(Int::from(7)),
            }));
        }
        let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(kp_fact)])?;
        let (_, c4) = b.emit_const(kfr, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, b2) = b.emit_prim(kfr, PrimOp::BitAnd, &[kfp[0], c4], f_int(), sp())?;
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, sh) = b.emit_prim(kfr, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
        let (_, nk) = b.emit_prim(kfr, PrimOp::BitXor, &[kfp[0], sh], f_int(), sp())?;
        b.set_region_results(kfr, &[nk])?;
        let (_, key_fn) = b.emit_lambda(rid, kfr, 1, 1, &[], f_fn_int(), sp())?;
        let (_, mid) = b.emit_reindex(rid, ps[0], key_fn, None, spec, f_map_int(), sp())?;
        let (_, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, ans) = emit_guarded_sum_fold(&mut b, rid, vals, z)?;
        b.set_region_results(rid, &[ans])?;
        let module = b.finish();
        let res = optimize_rec_fuse(&module, &interner, &cfg)?;
        if bounded {
            assert_eq!(res.stats.steps_applied, 1);
            let rep = verify_rec_fuse_cert(&module, &res.module, &res.cert, &interner)?;
            assert_eq!(rep.container_stage_steps, 1);
        } else {
            assert_eq!(res.stats.steps_applied, 0);
        }
    }

    // 5. Pure diverging `NodeKind::Theta` inside `key_fn` -> refused!
    {
        let mut interner = Interner::new();
        let spec = signed_affine_spec(&interner);
        let mut b = ModuleBuilder::new();
        let fmain = interner.intern("theta_key_fn");
        let (fid, rid, ps) = b.begin_function(fmain, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
        let (_, ttrue) = b.emit_const(tb, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(tb, &[ttrue, tp[0]])?;
        let (_, to) = b.emit_theta(kfr, tb, &[kfp[0]], &[f_int()], sp())?;
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, c1) = b.emit_const(kfr, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, mul) = b.emit_prim(kfr, PrimOp::Mul, &[to[0], c2], f_int(), sp())?;
        let (_, out) = b.emit_prim(kfr, PrimOp::Add, &[mul, c1], f_int(), sp())?;
        b.set_region_results(kfr, &[out])?;
        let (_, key_fn) = b.emit_lambda(rid, kfr, 1, 1, &[], f_fn_int(), sp())?;
        let (_, mid) = b.emit_reindex(rid, ps[0], key_fn, None, spec, f_map_int(), sp())?;
        let (_, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, ans) = emit_guarded_sum_fold(&mut b, rid, vals, z)?;
        b.set_region_results(rid, &[ans])?;
        let res = optimize_rec_fuse(&b.finish(), &interner, &cfg)?;
        assert_eq!(res.stats.steps_applied, 0);
    }

    Ok(())
}

#[test]
fn fuses_and_verifies_300_sites_unbounded() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let map1 = add_trmc_map(&mut b, &mut interner, "map1", nil, 3)?;
    let map2 = add_trmc_map(&mut b, &mut interner, "map2", nil, 5)?;
    let sum_f = add_tail_sum(&mut b, &mut interner, nil)?;

    const SITES: usize = 300;
    for i in 0..SITES {
        let cname = interner.intern(&format!("site_{i}"));
        let (fid, rid, ps) = b.begin_function(cname, &[ParamSpec::new(f_unk())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        if i % 2 == 0 {
            let (_, m1) =
                b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
            let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, ans) = b.emit_apply(
                rid,
                ApplyTarget::Direct(sum_f),
                &[m1[0], z0],
                &[f_int()],
                sp(),
            )?;
            b.set_region_results(rid, &[ans[0]])?;
        } else {
            let (_, m1) =
                b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
            let (_, m2) =
                b.emit_apply(rid, ApplyTarget::Direct(map2), &[m1[0]], &[f_unk()], sp())?;
            b.set_region_results(rid, &[m2[0]])?;
        }
    }
    let module = b.finish();
    let cfg = RecFuseConfig::release();
    assert_eq!(cfg.max_fusions, usize::MAX);

    let res = optimize_rec_fuse(&module, &interner, &cfg)?;
    assert_eq!(res.stats.steps_applied, SITES);
    assert_eq!(res.stats.deforest_fusions, SITES / 2);
    assert_eq!(res.stats.trmc_stage_fusions, SITES / 2);
    assert!(!res.stats.budget_exhausted);

    let bytes = encode_rec_fuse_cert(&res.cert);
    let decoded = decode_rec_fuse_cert(&bytes)?;
    let rep = verify_rec_fuse_cert(&module, &res.module, &decoded, &interner)?;
    assert_eq!(rep.steps_verified, SITES);
    assert_eq!(rep.deforest_steps, SITES / 2);
    assert_eq!(rep.trmc_stage_steps, SITES / 2);
    Ok(())
}
