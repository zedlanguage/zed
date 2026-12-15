//! Regression and structural-digest coverage tests for `STG-B-001`:
//! `rt_compile` cache keys commit to exact ordered arena/function structure
//! (while remaining binder-name and `SymId`-order α-invariant) and verify
//! `pre_spec_hash` on every cache hit.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::rt_compile::{
    CachedProjection, CompileCapabilityGrant, EvictionPolicy, InputTaint, RtCompileCache,
    RtCompileConfig, RtCompileOutcome, RtCompileRequest, SecondProjectionRequest, StaticInput,
    project_rt_compile, rt_compile_second_projection,
};
use zed_stage::{BtaSeeds, MixResidualCache, SpecArg, SpecMask, StageLimits};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource,
    DagScheduleEmitSpec, EdgeFact, ElseArm, ForkMode, FuncId, JoinMode, ModuleBuilder, ParBoolOp,
    ParForkEmitSpec, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, WorkQuantum,
    ZirModule, ZirType, alpha_hash_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn emit_bin_const_fn(
    b: &mut ModuleBuilder,
    int: &mut Interner,
    name: &str,
    op: PrimOp,
    k: i64,
) -> Result<FuncId, Box<dyn Error>> {
    let syn = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let ps_spec = [ParamSpec::new(fi.clone()), ParamSpec::new(fi.clone())];
    let (fid, body, ps) = b.begin_function(int.intern(name), &ps_spec, true, syn)?;
    let (_, ck) = b.emit_const(body, ConstVal::Int(Int::from(k)), fi.clone(), syn)?;
    let (_, r0) = b.emit_prim(body, op, &[ps[0], ps[1]], fi.clone(), syn)?;
    let (_, r1) = b.emit_prim(body, PrimOp::Add, &[r0, ck], fi, syn)?;
    b.set_region_results(body, &[r1])?;
    Ok(fid)
}

fn build_reordered_pair(
    fg_order: bool,
    int: &mut Interner,
    suffix: &str,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    if fg_order {
        let _ = emit_bin_const_fn(&mut b, int, &format!("f_{suffix}"), PrimOp::Add, 10)?;
        let _ = emit_bin_const_fn(&mut b, int, &format!("g_{suffix}"), PrimOp::Mul, 99)?;
    } else {
        let _ = emit_bin_const_fn(&mut b, int, &format!("g_{suffix}"), PrimOp::Mul, 99)?;
        let _ = emit_bin_const_fn(&mut b, int, &format!("f_{suffix}"), PrimOp::Add, 10)?;
    }
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

struct ProjCaches {
    rt: RtCompileCache,
    mix: MixResidualCache,
    int: Interner,
}

fn run_proj(
    pre_spec: &ZirModule,
    target: Option<FuncId>,
    static_inputs: &[StaticInput],
    seeds: &BtaSeeds,
    cap: &CompileCapabilityGrant,
    c: &mut ProjCaches,
) -> Result<RtCompileOutcome, Box<dyn Error>> {
    Ok(project_rt_compile(
        &RtCompileRequest {
            pre_spec,
            target,
            static_inputs,
            source_taint: InputTaint::Clean,
            seeds,
            capability: Some(cap),
            config: RtCompileConfig::default(),
        },
        &mut c.rt,
        &mut c.mix,
        &mut c.int,
    )?)
}

fn make_else_handler(b: &mut ModuleBuilder, fi: &EdgeFact) -> Result<RegionId, Box<dyn Error>> {
    let specs = [
        ParamSpec::new(EdgeFact::unknown()),
        ParamSpec::new(fi.clone()),
    ];
    let (eh, ehp) = b.create_region(RegionKind::ElseHandler, &specs)?;
    b.set_region_results(eh, &[ehp[1]])?;
    Ok(eh)
}

#[test]
fn reordered_functions_never_collide_on_func_id_zero_while_alpha_renaming_hits() -> TestRes {
    let mut int1 = Interner::new();
    let m_fg = build_reordered_pair(true, &mut int1, "a")?;
    let m_gf = build_reordered_pair(false, &mut int1, "a")?;

    // Unordered multiset module digests are identical for `[f, g]` and `[g, f]`!
    assert_eq!(
        alpha_hash_module(&m_fg, &int1)?,
        alpha_hash_module(&m_gf, &int1)?
    );

    let cap = CompileCapabilityGrant::new(1, "host", StageLimits::default());
    let seeds = BtaSeeds::default();
    let inputs = [
        StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(5)))),
        StaticInput::dynamic(),
    ];
    let mut c1 = ProjCaches {
        rt: RtCompileCache::new(8, 1 << 20, EvictionPolicy::Lru)?,
        mix: MixResidualCache::default(),
        int: int1,
    };

    let out_fg = run_proj(&m_fg, Some(FuncId(0)), &inputs, &seeds, &cap, &mut c1)?;
    let out_gf = run_proj(&m_gf, Some(FuncId(0)), &inputs, &seeds, &cap, &mut c1)?;
    assert_ne!(out_fg.key(), out_gf.key());
    let (
        RtCompileOutcome::Compiled {
            residual_hash: rh_fg,
            cache_hit: hit_fg,
            residual: res_fg,
            stats: st_fg,
            ..
        },
        RtCompileOutcome::Compiled {
            residual_hash: rh_gf,
            cache_hit: hit_gf,
            ..
        },
    ) = (&out_fg, &out_gf)
    else {
        return Err("expected compiled outcomes".into());
    };
    assert!(!hit_fg && !hit_gf && rh_fg != rh_gf);

    // 2nd Futamura `compiler_digest` also distinguishes `(m_fg, FuncId(0))` from `(m_gf, FuncId(0))`.
    let mk_sec = |m| {
        rt_compile_second_projection(
            &SecondProjectionRequest {
                interp_zir: m,
                interp_func: FuncId(0),
                program_mask: SpecMask::from_indices(2, vec![0]),
                source_taint: InputTaint::Clean,
                seeds: &seeds,
                capability: Some(&cap),
                config: RtCompileConfig::default(),
            },
            &c1.int,
        )
    };
    assert_ne!(
        mk_sec(&m_fg)?.compiler_digest(),
        mk_sec(&m_gf)?.compiler_digest()
    );

    // Alpha-renamed `[f_renamed, g_renamed]` under a shifted interner STILL hits `out_fg` in cache!
    let mut int2 = Interner::new();
    for s in ["pad0", "pad1", "pad2"] {
        let _ = int2.intern(s);
    }
    let m_fg_renamed = build_reordered_pair(true, &mut int2, "renamed")?;
    let saved_int1 = std::mem::replace(&mut c1.int, int2);
    let out_fg_hit = run_proj(
        &m_fg_renamed,
        Some(FuncId(0)),
        &inputs,
        &seeds,
        &cap,
        &mut c1,
    )?;
    c1.int = saved_int1;
    assert_eq!(out_fg_hit.key(), out_fg.key());
    assert!(matches!(
        out_fg_hit,
        RtCompileOutcome::Compiled {
            cache_hit: true,
            ..
        }
    ));

    // Defense-in-depth: a forged cache entry with mismatched `pre_spec_hash` is rejected!
    let _ = c1.rt.insert(CachedProjection {
        key: out_fg.key(),
        residual: (**res_fg).clone(),
        pre_spec_hash: Digest::from_bytes([0xEE; 32]),
        residual_hash: *rh_fg,
        target_func: Some(FuncId(0)),
        surviving_params: vec![1],
        stats: **st_fg,
        equiv_cert: None,
        estimated_bytes: 256,
        hit_count: 0,
    });
    let hits_before = c1.rt.stats().hits;
    let out_recomputed = run_proj(&m_fg, Some(FuncId(0)), &inputs, &seeds, &cap, &mut c1)?;
    assert_eq!(c1.rt.stats().hits, hits_before);
    assert!(matches!(
        out_recomputed,
        RtCompileOutcome::Compiled {
            cache_hit: false,
            ..
        }
    ));
    Ok(())
}

#[test]
fn structural_key_distinguishes_renumbered_values_and_covers_all_zir_node_kinds() -> TestRes {
    let syn = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let mut int = Interner::new();

    // Build two alpha-equivalent single-function modules with swapped `ValueId` order.
    let build_swapped = |swap: bool,
                         int: &mut Interner|
     -> Result<(ZirModule, ValueId), Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (fid, body, ps) =
            b.begin_function(int.intern("sw"), &[ParamSpec::new(fi.clone())], true, syn)?;
        b.set_entry(fid);
        let (a, b_val) = if !swap { (10, 20) } else { (20, 10) };
        let (_, c_first) = b.emit_const(body, ConstVal::Int(Int::from(a)), fi.clone(), syn)?;
        let (_, c_second) = b.emit_const(body, ConstVal::Int(Int::from(b_val)), fi.clone(), syn)?;
        let (v10, v20) = if !swap {
            (c_first, c_second)
        } else {
            (c_second, c_first)
        };
        let (_, lhs) = b.emit_prim(body, PrimOp::Add, &[ps[0], v10], fi.clone(), syn)?;
        let (_, rhs) = b.emit_prim(body, PrimOp::Add, &[lhs, v20], fi.clone(), syn)?;
        b.set_region_results(body, &[rhs])?;
        Ok((b.finish(), c_first))
    };
    let (m1, first_vid1) = build_swapped(false, &mut int)?;
    let (m2, first_vid2) = build_swapped(true, &mut int)?;
    assert_eq!(first_vid1, first_vid2);
    assert_eq!(alpha_hash_module(&m1, &int)?, alpha_hash_module(&m2, &int)?);

    let mut seeds = BtaSeeds::default();
    seeds.hint_values.insert(first_vid1);
    let cap = CompileCapabilityGrant::new(1, "host", StageLimits::default());
    let mut c2 = ProjCaches {
        rt: RtCompileCache::new(8, 1 << 20, EvictionPolicy::Fifo)?,
        mix: MixResidualCache::default(),
        int,
    };
    let one_in = [StaticInput::clean(SpecArg::Const(ConstVal::Int(
        Int::from(1),
    )))];
    let k1 = run_proj(&m1, Some(FuncId(0)), &one_in, &seeds, &cap, &mut c2)?;
    let k2 = run_proj(&m2, Some(FuncId(0)), &one_in, &seeds, &cap, &mut c2)?;
    assert_ne!(k1.key(), k2.key());

    // Build a multi-node module exercising all remaining `NodeKind` + `AliasClass::Region` arms.
    let q = WorkQuantum::constant(20, 40, 0);
    let st_f = EdgeFact::typed(ZirType::State(c2.int.intern("io")));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    let (f_cal, r_cal, p_cal) = b.begin_function(
        c2.int.intern("cal"),
        &[ParamSpec::new(fi.clone())],
        false,
        syn,
    )?;
    let _ = b.emit_return(r_cal, &p_cal, syn)?;
    b.set_region_results(r_cal, &p_cal)?;

    let all_ps = [
        ParamSpec::new(fb.clone()),
        ParamSpec::new(fi.clone()),
        ParamSpec::new(st_f.clone()),
    ];
    let (f_all, r0, p0) = b.begin_function(c2.int.intern("all_kinds"), &all_ps, true, syn)?;
    b.set_entry(f_all);

    // Direct, Lambda + LoadParam, Indirect, Gamma, and Theta.
    let fis = std::slice::from_ref(&fi);
    let (_, d_out) = b.emit_apply(r0, ApplyTarget::Direct(f_cal), &[p0[1]], fis, syn)?;
    let (lr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(fi.clone())])?;
    let (_, l_lp) = b.emit_load_param(lr, 0, fi.clone(), syn)?;
    b.set_region_results(lr, &[l_lp])?;
    let (_, lam_v) = b.emit_lambda(r0, lr, 1, 1, &[], fn_f, syn)?;
    let (_, i_out) = b.emit_apply(r0, ApplyTarget::Indirect, &[lam_v, d_out[0]], fis, syn)?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(gb0, &gp0)?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(gb1, &gp1)?;
    let (_, g_out) = b.emit_gamma(r0, p0[0], &[i_out[0]], &[gb0, gb1], fis, syn)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi.clone())])?;
    let (_, f_c) = b.emit_const(tb, ConstVal::Bool(false), fb.clone(), syn)?;
    b.set_region_results(tb, &[f_c, tp[0]])?;
    let (_, th_out) = b.emit_theta(r0, tb, &[g_out[0]], fis, syn)?;

    // ParBool And + Or, ParFork, and DagSchedule.
    for op in [ParBoolOp::And, ParBoolOp::Or] {
        let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, bt0) = b.emit_const(pb0, ConstVal::Bool(true), fb.clone(), syn)?;
        b.set_region_results(pb0, &[bt0])?;
        let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, bt1) = b.emit_const(pb1, ConstVal::Bool(false), fb.clone(), syn)?;
        b.set_region_results(pb1, &[bt1])?;
        let _ = b.emit_par_bool(r0, op, false, &[], &[pb0, pb1], fb.clone(), syn)?;
    }
    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pfc0) = b.emit_const(pf0, ConstVal::Int(Int::from(1)), fi.clone(), syn)?;
    b.set_region_results(pf0, &[pfc0])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pfc1) = b.emit_const(pf1, ConstVal::Int(Int::from(2)), fi.clone(), syn)?;
    b.set_region_results(pf1, &[pfc1])?;
    let _ = b.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[pf0, pf1],
            branch_quanta: vec![q, q],
            out_facts: &[fi.clone(), fi.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        syn,
    )?;
    let (dc0, dp0) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(dc0, &dp0)?;
    let (dc1, dp1) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(dc1, &dp1)?;
    let _ = b.emit_dag_schedule(
        r0,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[th_out[0]],
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: q,
                    heft_rank: 20,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
                    quantum: q,
                    heft_rank: 10,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    }],
                    result_count: 1,
                },
            ],
            edges: vec![DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            }],
            output_sources: vec![(1, 0)],
            out_facts: fis,
        },
        syn,
    )?;

    // ElseHandle with arm + Some(default) and with None default.
    let err_sym = c2.int.intern("fail");
    let (eb0, ep0) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(eb0, &ep0)?;
    let (eh0, ed0) = (
        make_else_handler(&mut b, &fi)?,
        make_else_handler(&mut b, &fi)?,
    );
    let arm0 = [ElseArm {
        atom: err_sym,
        handler: eh0,
    }];
    let (_, e_out1) = b.emit_else_handle(r0, eb0, &arm0, Some(ed0), &[th_out[0]], fis, syn)?;
    let (eb1, ep1) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(eb1, &ep1)?;
    let eh1 = make_else_handler(&mut b, &fi)?;
    let arm1 = [ElseArm {
        atom: err_sym,
        handler: eh1,
    }];
    let (_, e_out2) = b.emit_else_handle(r0, eb1, &arm1, None, &[e_out1[0]], fis, syn)?;

    // PortCall Read, Push, Sync.
    let port = c2.int.intern("io");
    let (_, pr) = b.emit_port_call(
        r0,
        port,
        PortOp::Read,
        &[p0[2]],
        &[fi.clone(), st_f.clone()],
        syn,
    )?;
    let (_, pp) = b.emit_port_call(
        r0,
        port,
        PortOp::Push,
        &[pr[1], pr[0]],
        std::slice::from_ref(&st_f),
        syn,
    )?;
    let (_, psync) = b.emit_port_call(
        r0,
        port,
        PortOp::Sync,
        &[pp[0], e_out2[0]],
        &[st_f, fi],
        syn,
    )?;
    b.set_region_results(r0, &[psync[1], psync[0]])?;

    let mut m_all = b.finish();
    m_all.edge_facts[p0[1].0 as usize].alias = AliasClass::Region(r0);
    validate_module(&m_all)?;

    let out_all = run_proj(&m_all, None, &[], &BtaSeeds::default(), &cap, &mut c2)?;
    assert!(out_all.is_compiled());
    Ok(())
}
