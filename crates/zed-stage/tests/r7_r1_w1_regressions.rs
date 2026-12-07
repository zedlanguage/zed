//! Dedicated regression suite for `zed-stage` partial evaluation, BTA,
//! runtime compilation admission, `decides` soundness, and user-grammar ZIR
//! scanner lowering.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;

use zed_check::facet::{CheckerStageProfile, ProofGrade};
use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_kernel::{Term, TermArena, Value as KernelValue};
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::bta::{BtaConfig, BtaSeeds, analyze_bta};
use zed_stage::decides::{
    DecidesError, DecidesNormalizerKind, DecidesRegistry, DecidesSpec, MixQuiescenceProof,
    ReflectRequest, SoundnessLawSpec, run_decides_reflection,
};
use zed_stage::grammar_mix::stage_user_grammar_source;
use zed_stage::mix::{
    EquivConfig, EquivalenceMismatch, MixConfig, mix_module, verify_mix_equivalence,
};
use zed_stage::rt_compile::{
    CompileCapabilityGrant, FallbackPolicy, InputTaint, RtCompileCache, RtCompileConfig,
    RtCompileError, RtCompileRefusal, RtCompileRequest, SecondProjectionRequest, StaticInput,
    project_rt_compile, rt_compile_second_projection,
};
use zed_stage::{
    BindingTime, MixResidualCache, SpecArg, SpecMask, StageLimits, compile_unit_interleaved,
};
use zed_syntax::user_grammar::{
    CORPUS_JSON_GRAMMAR_SOURCE, CORPUS_RPC_GRAMMAR_SOURCE, parse_user_grammar_spec,
};
use zed_verify::{
    BinOp, Grade, LawContext, ProofExpr, ProofKernel, ProofTerm, ProofVal, expr_digest,
};
use zed_zir::{
    ApplyTarget, Congruence, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource,
    DagScheduleEmitSpec, DomainSummary, EdgeFact, ForkMode, IntInterval, JoinMode, ModuleBuilder,
    NodeKind, ParForkEmitSpec, ParamSpec, PortOp, PrimOp, Purity, RegionKind, WorkQuantum,
    ZirModule, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mix_default(module: &ZirModule, interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    Ok(mix_module(
        module,
        &BtaSeeds::default(),
        interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?
    .residual
    .residual_module)
}

fn add_id_fn(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    val_f: &EdgeFact,
    sp: Span,
) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, reg, ps) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(bool_f), ParamSpec::new(val_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(reg, &[ps[1]])?;
    b.emit_return(reg, &[ps[1]], sp)?;
    Ok(fid)
}

fn build_two_identities_module(
    interner: &mut Interner,
    f0: EdgeFact,
    f1: EdgeFact,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let id0 = add_id_fn(&mut b, interner, "id_a", &f0, sp)?;
    let id1 = add_id_fn(&mut b, interner, "id_b", &f1, sp)?;
    let (main_f, rm, pm) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(f0.clone()), ParamSpec::new(f1.clone())],
        true,
        sp,
    )?;
    let (_, kt) = b.emit_const(rm, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    let (_, o0) = b.emit_apply(
        rm,
        ApplyTarget::Direct(id0),
        &[kt, pm[0]],
        std::slice::from_ref(&f0),
        sp,
    )?;
    let (_, o1) = b.emit_apply(
        rm,
        ApplyTarget::Direct(id1),
        &[kt, pm[1]],
        std::slice::from_ref(&f1),
        sp,
    )?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![f0.ty, f1.ty]));
    let (_, tup) = b.emit_prim(rm, PrimOp::TupleMake, &[o0[0], o1[0]], tup_f, sp)?;
    b.set_region_results(rm, &[tup])?;
    b.emit_return(rm, &[tup], sp)?;
    b.set_entry(main_f);
    Ok(b.finish())
}

fn entry_direct_targets(rmod: &ZirModule) -> Result<Vec<zed_zir::FuncId>, Box<dyn Error>> {
    let entry = rmod.entry.ok_or("missing entry")?;
    let reg = rmod
        .regions
        .get(rmod.funcs.get(entry).ok_or("entry def")?.body)
        .ok_or("entry body")?;
    Ok(reg
        .nodes
        .iter()
        .filter_map(|&nid| match rmod.nodes.get(nid)?.kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(cf),
            } => Some(cf),
            _ => None,
        })
        .collect())
}

#[test]
fn mix_l2_dedup_never_merges_distinct_types_or_purities() -> TestRes {
    let mut interner = Interner::new();
    let m_ty = build_two_identities_module(
        &mut interner,
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Str),
    )?;
    validate_module(&m_ty)?;
    let rmod = mix_default(&m_ty, &mut interner)?;
    validate_module(&rmod)?;
    let _ = plan_module_rc(&rmod)?;
    let targets = entry_direct_targets(&rmod)?;
    assert_eq!(targets.len(), 2);
    assert_ne!(targets[0], targets[1]);
    let param_ty = |fid| {
        rmod.funcs
            .get(fid)
            .and_then(|f| rmod.regions.get(f.body))
            .and_then(|r| r.params.first())
            .and_then(|&v| rmod.edge_fact(v))
            .map(|ef| ef.ty.clone())
    };
    assert_eq!(param_ty(targets[0]), Some(ZirType::Int));
    assert_eq!(param_ty(targets[1]), Some(ZirType::Str));

    let m_pur = build_two_identities_module(
        &mut interner,
        EdgeFact::typed(ZirType::Int).with_purity(Purity::Pure),
        EdgeFact::typed(ZirType::Int).with_purity(Purity::Impure),
    )?;
    let rm2 = mix_default(&m_pur, &mut interner)?;
    validate_module(&rm2)?;
    let t2 = entry_direct_targets(&rm2)?;
    assert_eq!(t2.len(), 2);
    assert_ne!(t2[0], t2[1]);
    Ok(())
}

#[test]
fn equiv_verifier_checks_all_region_results_finite_and_probed() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fname = interner.intern("pair_bool");

    let build_bool_pair =
        |invert_second: bool, drop_second: bool| -> Result<ZirModule, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (f, r, p) = b.begin_function(fname, &[ParamSpec::new(bool_f.clone())], true, sp)?;
            let second = if invert_second {
                b.emit_prim(r, PrimOp::Not, &[p[0]], bool_f.clone(), sp)?.1
            } else {
                p[0]
            };
            if drop_second {
                b.set_region_results(r, &[p[0]])?;
            } else {
                b.set_region_results(r, &[p[0], second])?;
            }
            b.set_entry(f);
            Ok(b.finish())
        };
    let (m_before, m_after_bad, m_after_short) = (
        build_bool_pair(true, false)?,
        build_bool_pair(false, false)?,
        build_bool_pair(true, true)?,
    );
    let eq_cfg = EquivConfig::default();
    assert!(matches!(
        verify_mix_equivalence(&m_before, &m_after_bad, None, &mut interner, eq_cfg.clone()),
        Err(EquivalenceMismatch::ValueDivergence { .. })
    ));
    assert!(matches!(
        verify_mix_equivalence(
            &m_before,
            &m_after_short,
            None,
            &mut interner,
            eq_cfg.clone()
        ),
        Err(EquivalenceMismatch::SignatureMismatch { .. })
    ));

    let int_f = EdgeFact::typed(ZirType::Int);
    let pname = interner.intern("pair_int");
    let build_int_pair = |delta: i64| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (f, r, p) = b.begin_function(pname, &[ParamSpec::new(int_f.clone())], true, sp)?;
        let (_, k) = b.emit_const(r, ConstVal::Int(Int::from(delta)), int_f.clone(), sp)?;
        let (_, y) = b.emit_prim(r, PrimOp::Add, &[p[0], k], int_f.clone(), sp)?;
        b.set_region_results(r, &[p[0], y])?;
        b.set_entry(f);
        Ok(b.finish())
    };
    let (mi_a, mi_b) = (build_int_pair(1)?, build_int_pair(2)?);
    assert!(matches!(
        verify_mix_equivalence(&mi_a, &mi_b, None, &mut interner, eq_cfg),
        Err(EquivalenceMismatch::ValueDivergence { .. })
    ));
    Ok(())
}

fn count_prim(module: &ZirModule, target: PrimOp) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| n.kind == NodeKind::Prim(target))
        .count()
}

#[test]
fn absorbing_prim_folds_preserve_trapping_div_and_deep_chains() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    for case in 0..7u8 {
        let mut b = ModuleBuilder::new();
        let (f, r, p) = b.begin_function(
            interner.intern(&format!("trap_{case}")),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        let (_, k1) = b.emit_const(r, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, k0) = b.emit_const(r, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, kf) = b.emit_const(r, ConstVal::Bool(false), bool_f.clone(), sp)?;
        let (_, kt) = b.emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)?;
        let (_, q) = b.emit_prim(r, PrimOp::Div, &[k1, p[0]], int_f.clone(), sp)?;
        let (_, eq0) = b.emit_prim(r, PrimOp::Eq, &[q, k0], bool_f.clone(), sp)?;
        let (_, out) = match case {
            0 => b.emit_prim(r, PrimOp::Mul, &[k0, q], int_f.clone(), sp)?,
            1 => b.emit_prim(r, PrimOp::Mul, &[q, k0], int_f.clone(), sp)?,
            2 => b.emit_prim(r, PrimOp::Sub, &[q, q], int_f.clone(), sp)?,
            3 => b.emit_prim(r, PrimOp::And, &[kf, eq0], bool_f.clone(), sp)?,
            4 => b.emit_prim(r, PrimOp::And, &[eq0, kf], bool_f.clone(), sp)?,
            5 => b.emit_prim(r, PrimOp::Or, &[kt, eq0], bool_f.clone(), sp)?,
            _ => b.emit_prim(r, PrimOp::Or, &[eq0, kt], bool_f.clone(), sp)?,
        };
        b.set_region_results(r, &[out])?;
        b.set_entry(f);
        let rm = mix_default(&b.finish(), &mut interner)?;
        assert_eq!(count_prim(&rm, PrimOp::Div), 1);
    }

    let mut b_deep = ModuleBuilder::new();
    let (fd, rd, pd) = b_deep.begin_function(
        interner.intern("deep_chain"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, one) = b_deep.emit_const(rd, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, zero) = b_deep.emit_const(rd, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let mut cur = pd[0];
    for _ in 0..70 {
        cur = b_deep
            .emit_prim(rd, PrimOp::Add, &[cur, one], int_f.clone(), sp)?
            .1;
    }
    let (_, out_d) = b_deep.emit_prim(rd, PrimOp::Mul, &[zero, cur], int_f, sp)?;
    b_deep.set_region_results(rd, &[out_d])?;
    b_deep.set_entry(fd);
    assert_eq!(
        count_prim(&mix_default(&b_deep.finish(), &mut interner)?, PrimOp::Mul),
        1
    );
    Ok(())
}

#[test]
fn absorbing_prim_folds_still_fold_total_typed_scalars() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (ft, rt, pt) = b.begin_function(
        interner.intern("total_ok"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, lp) = b.emit_load_param(rt, 0, int_f.clone(), sp)?;
    let (_, k0) = b.emit_const(rt, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, k1) = b.emit_const(rt, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, kf) = b.emit_const(rt, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, kt) = b.emit_const(rt, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, add) = b.emit_prim(rt, PrimOp::Add, &[lp, k1], int_f.clone(), sp)?;
    let (_, mul0) = b.emit_prim(rt, PrimOp::Mul, &[k0, add], int_f.clone(), sp)?;
    let (_, sub0) = b.emit_prim(rt, PrimOp::Sub, &[pt[0], pt[0]], int_f.clone(), sp)?;
    let (_, not_b) = b.emit_prim(rt, PrimOp::Not, &[pt[1]], bool_f.clone(), sp)?;
    let (_, and_f) = b.emit_prim(rt, PrimOp::And, &[kf, not_b], bool_f.clone(), sp)?;
    let (_, or_t) = b.emit_prim(rt, PrimOp::Or, &[kt, pt[1]], bool_f, sp)?;
    let (_, sum) = b.emit_prim(rt, PrimOp::Add, &[mul0, sub0], int_f, sp)?;
    b.set_region_results(rt, &[sum, and_f, or_t])?;
    b.set_entry(ft);
    let rm = mix_default(&b.finish(), &mut interner)?;
    for op in [PrimOp::Mul, PrimOp::Sub, PrimOp::And, PrimOp::Or] {
        assert_eq!(count_prim(&rm, op), 0);
    }
    Ok(())
}

fn add_par_fork_part(
    b: &mut ModuleBuilder,
    body: zed_zir::RegionId,
    guard: Option<zed_zir::ValueId>,
    inp: zed_zir::ValueId,
    sp: Span,
) -> Result<Vec<zed_zir::ValueId>, Box<dyn Error>> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (b0, p0) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k2) = b.emit_const(b0, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, k3) = b.emit_const(b0, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    let (_, k5) = b.emit_prim(b0, PrimOp::Add, &[k2, k3], int_f.clone(), sp)?;
    let (_, r0) = b.emit_prim(b0, PrimOp::Add, &[p0[0], k5], int_f.clone(), sp)?;
    b.set_region_results(b0, &[r0])?;
    let (b1, p1) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k10) = b.emit_const(b1, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, r1) = b.emit_prim(b1, PrimOp::Add, &[p1[0], k10], int_f.clone(), sp)?;
    b.set_region_results(b1, &[r1])?;
    let spec = ParForkEmitSpec {
        join_mode: JoinMode::All,
        fork_mode: if guard.is_some() {
            ForkMode::Guarded
        } else {
            ForkMode::Always
        },
        spec_arm_mask: 0,
        guard,
        forwarded_inputs: &[inp],
        branches: &[b0, b1],
        branch_quanta: vec![WorkQuantum::constant(40, 60, 0); 2],
        out_facts: &[int_f.clone(), int_f],
        spec_mem_headroom_pct: 15,
        cryptosafe: false,
    };
    Ok(b.emit_par_fork(body, spec, sp)?.1)
}

fn build_par_fork_and_dag_module(
    interner: &mut Interner,
    guarded_pf: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let pspec = [
        ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (fid, body, ps) = b.begin_function(interner.intern("par_and_dag"), &pspec, true, sp)?;
    let pf_outs = add_par_fork_part(&mut b, body, guarded_pf.then_some(ps[0]), ps[1], sp)?;
    let (c0, c0p) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(int_f.clone())])?;
    let (_, k1) = b.emit_const(c0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, c0r) = b.emit_prim(c0, PrimOp::Add, &[c0p[0], k1], int_f.clone(), sp)?;
    b.set_region_results(c0, &[c0r])?;
    let two_i = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
    let (c1, c1p) = b.create_region(RegionKind::DagChunk, &two_i)?;
    let (_, c1r) = b.emit_prim(c1, PrimOp::Add, &[c1p[0], c1p[1]], int_f.clone(), sp)?;
    b.set_region_results(c1, &[c1r])?;
    let q = WorkQuantum::constant(40, 60, 0);
    let mk_meta = |region, rank, lane, input_sources| DagChunkMeta {
        region,
        quantum: q,
        heft_rank: rank,
        lpt_rank: rank,
        heft_lane: lane,
        input_sources,
        result_count: 1,
    };
    let dag_spec = DagScheduleEmitSpec {
        fork_mode: ForkMode::Always,
        guard: None,
        outer_inputs: &[pf_outs[0], ps[2]],
        chunks: vec![
            mk_meta(c0, 20, 0, vec![DagInputSource::OuterInput(0)]),
            mk_meta(
                c1,
                10,
                1,
                vec![
                    DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    },
                    DagInputSource::OuterInput(1),
                ],
            ),
        ],
        edges: vec![DagChunkEdge {
            from_chunk: 0,
            to_chunk: 1,
        }],
        output_sources: vec![(1, 0)],
        out_facts: std::slice::from_ref(&int_f),
    };
    let (_, dag_outs) = b.emit_dag_schedule(body, dag_spec, sp)?;
    let (_, total) = b.emit_prim(body, PrimOp::Add, &[dag_outs[0], pf_outs[1]], int_f, sp)?;
    b.set_region_results(body, &[total])?;
    b.emit_return(body, &[total], sp)?;
    b.set_entry(fid);
    Ok(b.finish())
}

#[test]
fn mix_module_preserves_par_fork_and_dag_schedule_plans() -> TestRes {
    let mut interner = Interner::new();
    for guarded_pf in [true, false] {
        let module = build_par_fork_and_dag_module(&mut interner, guarded_pf)?;
        validate_module(&module)?;
        let rm = mix_default(&module, &mut interner)?;
        validate_module(&rm)?;
        let _ = plan_module_rc(&rm)?;
        assert_eq!(rm.par_fork_plans.len(), 1);
        assert_eq!(rm.par_fork_plans[0].spec_mem_headroom_pct, 15);
        assert_eq!(rm.dag_schedules.len(), 1);
        assert_eq!(rm.dag_schedules[0].chunks.len(), 2);
        assert_eq!(rm.dag_schedules[0].edges.len(), 1);
    }
    verify_non_total_absorbing_guards(&mut interner)
}

fn verify_non_total_absorbing_guards(interner: &mut Interner) -> TestRes {
    let sp = Span::synthetic();
    let (int_f, unk_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Unknown),
    );
    let mut b = ModuleBuilder::new();
    let (h_f, r_h, p_h) = b.begin_function(
        interner.intern("opaque_h"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(r_h, &[p_h[0]])?;
    let ps = [ParamSpec::new(int_f.clone()), ParamSpec::new(unk_f)];
    let (m_f, r_m, pm) = b.begin_function(interner.intern("non_total_guards"), &ps, true, sp)?;
    let (_, k0) = b.emit_const(r_m, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, k1) = b.emit_const(r_m, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, sec_m) = b.emit_prim(r_m, PrimOp::Mul, &[k0, pm[0]], int_f.clone(), sp)?;
    let (_, unk_a) = b.emit_prim(r_m, PrimOp::Add, &[pm[1], k1], int_f.clone(), sp)?;
    let (_, unk_m) = b.emit_prim(r_m, PrimOp::Mul, &[k0, unk_a], int_f.clone(), sp)?;
    let (_, unk_d) = b.emit_prim(r_m, PrimOp::Mul, &[k0, pm[1]], int_f.clone(), sp)?;
    let (_, app_r) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(h_f),
        &[pm[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, app_m) = b.emit_prim(r_m, PrimOp::Mul, &[k0, app_r[0]], int_f, sp)?;
    b.set_region_results(r_m, &[sec_m, unk_m, unk_d, app_m])?;
    b.set_entry(m_f);
    let mut seeds = BtaSeeds::default();
    seeds.secret_params.insert((m_f, 0));
    let res = mix_module(
        &b.finish(),
        &seeds,
        interner,
        MixConfig::default(),
        &mut MixResidualCache::default(),
    )?;
    assert!(count_prim(&res.residual.residual_module, PrimOp::Mul) >= 2);
    Ok(())
}

#[test]
fn bta_indirect_call_on_opaque_closures_stays_dynamic_and_impure() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let fn_f = EdgeFact::typed(fn_ty.clone());
    let io_port = interner.intern("io");
    let state_f = EdgeFact::typed(ZirType::State(io_port));
    let mut b = ModuleBuilder::new();
    let (mk_fn, r_mk, _) = b.begin_function(
        interner.intern("mk_opaque_fn"),
        &[ParamSpec::new(fn_f.clone())],
        false,
        sp,
    )?;
    let (_, lp0) = b.emit_load_param(r_mk, 0, fn_f.clone(), sp)?;
    b.set_region_results(r_mk, &[lp0])?;
    let (main_f, r_m, pm) = b.begin_function(
        interner.intern("call_opaques"),
        &[
            ParamSpec::new(fn_f.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![fn_ty]))),
            ParamSpec::new(state_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, k7) = b.emit_const(r_m, ConstVal::Int(Int::from(7)), int_f.clone(), sp)?;
    let (_, unp) = b.emit_prim(r_m, PrimOp::TupleGet(0), &[pm[1]], fn_f.clone(), sp)?;
    let (_, d_fn) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(mk_fn),
        &[pm[0]],
        std::slice::from_ref(&fn_f),
        sp,
    )?;
    let (_, i_fn) = b.emit_apply(
        r_m,
        ApplyTarget::Indirect,
        &[pm[0], k7],
        std::slice::from_ref(&fn_f),
        sp,
    )?;
    let (_, p_fn) = b.emit_port_call(r_m, io_port, PortOp::Read, &[pm[2]], &[fn_f, state_f], sp)?;
    let mut outs = Vec::with_capacity(5);
    for callee in [pm[0], unp, d_fn[0], i_fn[0], p_fn[0]] {
        outs.push(
            b.emit_apply(
                r_m,
                ApplyTarget::Indirect,
                &[callee, k7],
                std::slice::from_ref(&int_f),
                sp,
            )?
            .1[0],
        );
    }
    b.set_region_results(r_m, &outs)?;
    b.set_entry(main_f);
    let rep = analyze_bta(
        &b.finish(),
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )?;
    for v in outs {
        assert_eq!(
            rep.value_bta(v).ok_or("missing bta")?.bt,
            BindingTime::Dynamic
        );
    }
    assert!(!rep.funcs[main_f.index()].is_pure_static_callable);
    Ok(())
}

#[test]
fn bta_digest_is_invariant_to_interner_symbol_ids_for_prim_op_consumers() -> TestRes {
    let build_with_offset = |pad_syms: usize| -> Result<Digest, Box<dyn Error>> {
        let mut interner = Interner::new();
        for i in 0..pad_syms {
            interner.intern(&format!("pad_sym_{i}"));
        }
        let sp = Span::synthetic();
        let (tag_a, field_k) = (interner.intern("tagAlpha"), interner.intern("fieldKey"));
        let ps_spec = [
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(tag_a)))),
            ParamSpec::new(EdgeFact::typed(ZirType::Record(vec![(
                field_k,
                ZirType::Int,
            )]))),
        ];
        let mut b = ModuleBuilder::new();
        let (f, r, ps) = b.begin_function(interner.intern("check_sym_ops"), &ps_spec, true, sp)?;
        let (_, is_a) = b.emit_prim(
            r,
            PrimOp::AtomIs(tag_a),
            &[ps[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, fld) = b.emit_prim(
            r,
            PrimOp::RecordGet(field_k),
            &[ps[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        b.set_region_results(r, &[is_a, fld])?;
        b.set_entry(f);
        Ok(analyze_bta(
            &b.finish(),
            &BtaSeeds::default(),
            &interner,
            BtaConfig::default(),
        )?
        .digest)
    };
    assert_eq!(build_with_offset(0)?, build_with_offset(17)?);
    Ok(())
}

fn build_caller_helper_module(
    interner: &mut Interner,
) -> Result<(ZirModule, [zed_zir::FuncId; 2], zed_zir::ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let two_i = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
    let mut b = ModuleBuilder::new();
    let (hf, rh, ph) = b.begin_function(interner.intern("secret_helper"), &two_i, false, sp)?;
    let (_, h_sum) = b.emit_prim(rh, PrimOp::Add, &[ph[0], ph[1]], int_f.clone(), sp)?;
    b.set_region_results(rh, &[h_sum])?;
    let (cf, rc, pc) = b.begin_function(interner.intern("public_caller"), &two_i, true, sp)?;
    let (_, co) = b.emit_apply(rc, ApplyTarget::Direct(hf), &[pc[0], pc[1]], &[int_f], sp)?;
    b.set_region_results(rc, &co)?;
    b.set_entry(cf);
    Ok((b.finish(), [cf, hf], h_sum))
}

#[test]
fn rt_compile_refuses_transitive_secret_cryptosafe_and_fact_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let (module, [caller_f, helper_f], h_sum) = build_caller_helper_module(&mut interner)?;
    let cap = CompileCapabilityGrant::new(1, "test-host", StageLimits::default());
    let static_inputs = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(5)))),
        StaticInput::clean(SpecArg::Dynamic),
    ];
    let (mut rt_cache, mut mix_cache) = (RtCompileCache::default(), MixResidualCache::default());
    for mode in 0..3u8 {
        let mut seeds = BtaSeeds::default();
        match mode {
            0 => _ = seeds.cryptosafe_funcs.insert(helper_f),
            1 => _ = seeds.secret_params.insert((helper_f, 1)),
            _ => _ = seeds.secret_values.insert(h_sum),
        }
        let req = RtCompileRequest {
            pre_spec: &module,
            target: Some(caller_f),
            static_inputs: &static_inputs,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        };
        assert!(matches!(
            project_rt_compile(&req, &mut rt_cache, &mut mix_cache, &mut interner),
            Err(RtCompileError::Refused(
                RtCompileRefusal::SecretInputForbidden { .. }
            ))
        ));
        let req2 = SecondProjectionRequest {
            interp_zir: &module,
            interp_func: caller_f,
            program_mask: SpecMask::from_indices(2, vec![0]),
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        };
        assert!(matches!(
            rt_compile_second_projection(&req2, &interner),
            Err(RtCompileError::Refused(
                RtCompileRefusal::SecretInputForbidden { .. }
            ))
        ));
    }
    verify_static_arg_fact_refusals(&mut interner, &cap)
}

fn check_single_fact_case(
    interner: &mut Interner,
    cap: &CompileCapabilityGrant,
    idx: usize,
    ef: EdgeFact,
    cv: ConstVal,
    expect_ok: bool,
) -> TestRes {
    let mut b = ModuleBuilder::new();
    let (f, r, p) = b.begin_function(
        interner.intern(&format!("fact_case_{idx}")),
        &[ParamSpec::new(ef)],
        true,
        Span::synthetic(),
    )?;
    b.set_region_results(r, &[p[0]])?;
    b.set_entry(f);
    let m = b.finish();
    let si = [StaticInput::clean(SpecArg::Const(cv))];
    let req = RtCompileRequest {
        pre_spec: &m,
        target: Some(f),
        static_inputs: &si,
        source_taint: InputTaint::Clean,
        seeds: &BtaSeeds::default(),
        capability: Some(cap),
        config: RtCompileConfig {
            fallback_policy: FallbackPolicy::FailClosed,
            ..RtCompileConfig::default()
        },
    };
    let res = project_rt_compile(
        &req,
        &mut RtCompileCache::default(),
        &mut MixResidualCache::default(),
        interner,
    );
    if expect_ok {
        assert!(res.is_ok(), "case {idx}: {res:?}");
    } else {
        assert!(matches!(
            res,
            Err(RtCompileError::Refused(
                RtCompileRefusal::InvalidTarget { .. }
            ))
        ));
    }
    Ok(())
}

fn verify_static_arg_fact_refusals(
    interner: &mut Interner,
    cap: &CompileCapabilityGrant,
) -> TestRes {
    let (ok_sym, bad_sym) = (interner.intern("okAtom"), interner.intern("badAtom"));
    let iv = IntInterval::closed(Int::from(10), Int::from(20));
    let u_ib = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Bool]));
    let c = |v: i64| ConstVal::Int(Int::from(v));
    let dom = |interval, congruence, finite_set| {
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
            interval,
            congruence,
            finite_set,
            is_bottom: false,
        })
    };
    let cg = |r: i64, m: i64| dom(None, Congruence::new(Int::from(r), Int::from(m)), None);
    let cases = [
        (
            EdgeFact::typed(ZirType::Int),
            ConstVal::Str("x".into()),
            false,
        ),
        (
            EdgeFact::typed(ZirType::Atom(Some(ok_sym))),
            ConstVal::Atom(bad_sym),
            false,
        ),
        (u_ib.clone(), ConstVal::Bool(true), true),
        (u_ib, ConstVal::Str("no".into()), false),
        (
            EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::bottom()),
            c(1),
            false,
        ),
        (dom(Some(iv.clone()), None, None), c(5), false),
        (dom(Some(iv), None, None), c(25), false),
        (cg(1, 4), c(6), false),
        (cg(1, 4), c(5), true),
        (cg(7, 0), c(8), false),
        (cg(7, 0), c(7), true),
        (
            dom(None, None, Some(vec![Int::from(2), Int::from(4)])),
            c(3),
            false,
        ),
    ];
    for (i, (ef, cv, ok)) in cases.into_iter().enumerate() {
        check_single_fact_case(interner, cap, i, ef, cv, ok)?;
    }
    Ok(())
}

struct DecidesFixture {
    post_mix: MixQuiescenceProof,
    th_dig: Digest,
    law_ctx: LawContext,
    sound: SoundnessLawSpec,
    valid_kind: DecidesNormalizerKind,
    profile: CheckerStageProfile,
}

fn setup_always_true_decides(interner: &mut Interner) -> Result<DecidesFixture, Box<dyn Error>> {
    let src = "c = 1 + 2;\nmain() -> int = c;\n";
    let staged = compile_unit_interleaved(FileId(0), src, interner, StageLimits::default())?;
    let post_mix = MixQuiescenceProof::from_staged_unit(&staged)?;
    let mut th_h = Hasher::new(Domain::Cert);
    th_h.write_str("theory.AlwaysTrueReg");
    let dec_true = interner.intern("always_true_dec");
    let (eval_sym, f_var, env_var) = (
        interner.intern("ev"),
        interner.intern("f"),
        interner.intern("env"),
    );
    let mut law_ctx = LawContext::new();
    let prop = ProofExpr::implies(
        ProofExpr::call(dec_true, vec![ProofExpr::var(f_var)]),
        ProofExpr::call(
            eval_sym,
            vec![ProofExpr::var(f_var), ProofExpr::var(env_var)],
        ),
    );
    let ax_id = law_ctx.register_axiom(vec![f_var, env_var], prop.clone())?;
    let args = vec![ProofExpr::var(f_var), ProofExpr::var(env_var)];
    let thm = ProofKernel::verify(&law_ctx, &prop, &ProofTerm::Use { rule: ax_id, args })?;
    let law_id = law_ctx.register_theorem(vec![f_var, env_var], &thm)?;
    let sound = SoundnessLawSpec {
        law_id,
        decide_sym: dec_true,
        eval_sym,
        formula_var: f_var,
        env_var,
    };
    let mut karena = TermArena::new();
    let root_true = karena.alloc(Term::Lit(KernelValue::Bool(true)));
    let valid_kind = DecidesNormalizerKind::staged_kernel_term(karena, root_true, f_var, interner);
    let profile = CheckerStageProfile {
        name: "always_true_dec".to_owned(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Proved,
        span: Span::synthetic(),
    };
    Ok(DecidesFixture {
        post_mix,
        th_dig: th_h.finish(),
        law_ctx,
        sound,
        valid_kind,
        profile,
    })
}

#[test]
fn decides_staged_kernel_term_cannot_mint_proved_or_forge_law_binding() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fx = setup_always_true_decides(&mut interner)?;
    let (dec_true, dec_other) = (fx.sound.decide_sym, interner.intern("other_dec"));
    let mut reg = DecidesRegistry::new();
    let mk_spec = |name, kind| DecidesSpec {
        name,
        theory_interface_digest: fx.th_dig,
        soundness: fx.sound,
        stage_profile: fx.profile.clone(),
        kind,
        span: sp,
    };
    assert!(matches!(
        reg.register(
            mk_spec(dec_other, fx.valid_kind.clone()),
            &fx.law_ctx,
            &interner
        ),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));
    let mut forged_kind = fx.valid_kind.clone();
    if let DecidesNormalizerKind::StagedKernelTerm { body_digest, .. } = &mut forged_kind {
        *body_digest = Digest::ZERO;
    }
    assert!(matches!(
        reg.register(mk_spec(dec_true, forged_kind), &fx.law_ctx, &interner),
        Err(DecidesError::SoundnessLawInvalid { .. })
    ));
    let did = reg.register(mk_spec(dec_true, fx.valid_kind), &fx.law_ctx, &interner)?;
    let false_goal = ProofExpr::binary(
        BinOp::Eq,
        ProofExpr::Val(ProofVal::Int(Int::from(0))),
        ProofExpr::Val(ProofVal::Int(Int::from(1))),
    );
    let verdict = run_decides_reflection(
        &reg,
        &fx.post_mix,
        &fx.law_ctx,
        &ReflectRequest {
            normalizer: did,
            expected_theory_digest: fx.th_dig,
            goal: &false_goal,
            reified_formula: &false_goal,
            declared_formula_digest: expr_digest(&false_goal),
            provider_impl_digest: Digest::ZERO,
        },
        &interner,
        StageLimits::default(),
    )?;
    assert_eq!(verdict.grade, Grade::Checked);
    assert!(verdict.sealed_theorem.is_none());
    Ok(())
}

#[test]
fn grammar_mix_emits_real_scanners_without_bool_true_stubs_and_scales_256_rules() -> TestRes {
    let extra_edges = "type Tok = Utf8String matching grammar { alpha+ };\n\
        type CsvTok = Utf8String matching grammar { digit+ sep \",\" };\n\
        struct PhraseList grammar { items: Tok+ sep_end: CsvTok }\n\
        struct LrAdd grammar { lhs: LrExpr \"+\" rhs: Tok }\n\
        struct LrLit grammar { \"@\" }\n\
        type LrExpr = LrAdd | LrLit | Tok;";
    let extra_bits = "struct OddBits grammar { a: u8 with bits(3) with bitorder(#msb) b: u8 with bits(5) with bitorder(#msb) c: u8 }";
    for src in [
        CORPUS_JSON_GRAMMAR_SOURCE,
        CORPUS_RPC_GRAMMAR_SOURCE,
        extra_edges,
        extra_bits,
    ] {
        let plan = stage_user_grammar_source(src, StageLimits::default())?;
        validate_module(&plan.parser_zir)?;
        let _ = plan_module_rc(&plan.parser_zir)?;
        for (fid, fdef) in plan.parser_zir.funcs.iter_enumerated() {
            let fname = plan.zir_interner.resolve(fdef.name).unwrap_or("");
            if !fname.ends_with("__parse_text") && !fname.ends_with("__parse_bytes") {
                continue;
            }
            let reg = plan
                .parser_zir
                .regions
                .get(fdef.body)
                .ok_or("missing body")?;
            let (mut has_scan, mut has_true) = (false, false);
            for &nid in &reg.nodes {
                if let Some(nd) = plan.parser_zir.nodes.get(nid) {
                    match nd.kind {
                        NodeKind::Apply {
                            target: ApplyTarget::Direct(cf),
                        } => {
                            has_scan |= plan
                                .parser_zir
                                .funcs
                                .get(cf)
                                .and_then(|d| plan.zir_interner.resolve(d.name))
                                .is_some_and(|n| n.ends_with("__scan"));
                        }
                        NodeKind::Const(cid) => {
                            has_true |=
                                plan.parser_zir.const_val(cid) == Some(&ConstVal::Bool(true));
                        }
                        _ => {}
                    }
                }
            }
            assert!(has_scan, "{fname} ({fid:?}) missing __scan call");
            assert!(!has_true, "{fname} ({fid:?}) still has Bool(true) stub");
        }
    }
    let mut big_src = String::with_capacity(256 * 80 + 64);
    big_src.push_str("type Tok = Utf8String matching grammar { alpha+ };\n");
    for i in 0..256 {
        let _ = writeln!(
            big_src,
            r#"struct Rec{i:04} grammar {{ "r{i:04}" ":" a: Tok "," b: int }}"#
        );
    }
    let plan_256 = zed_stage::grammar_mix::stage_user_grammar(
        &parse_user_grammar_spec(&big_src)?,
        StageLimits::default(),
    )?;
    validate_module(&plan_256.parser_zir)?;
    assert_eq!(plan_256.parser_zir.funcs.len(), 257 * 2);
    Ok(())
}
