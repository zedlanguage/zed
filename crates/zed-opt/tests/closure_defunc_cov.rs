//! Targeted branch- and edge-case coverage tests for [`zed_opt::closure_defunc`].

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::closure_defunc::{
    ClosureDefuncConfig, ClosureDefuncError, defunctionalize_known_closures,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ElseArm, ForkMode, FuncId,
    JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, WorkQuantum,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn fn1_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn build_const_factory(
    b: &mut ModuleBuilder,
    name: SymId,
    span: Span,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, rid, p) = b.begin_function(name, &[ParamSpec::new(int_f())], false, span)?;
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), int_f(), span)?;
    let (lb, lp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
        ],
    )?;
    let (_, s) = b.emit_prim(lb, PrimOp::Add, &[lp[0], lp[1]], int_f(), span)?;
    let (_, s2) = b.emit_prim(lb, PrimOp::Add, &[s, lp[2]], int_f(), span)?;
    b.set_region_results(lb, &[s2])?;
    let (_, lv) = b.emit_lambda(rid, lb, 1, 1, &[p[0], c10], fn1_f(), span)?;
    b.set_region_results(rid, &[lv])?;
    Ok(fid)
}

#[test]
fn invalid_module_and_factory_rejection_guards() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();

    // 1. Invalid module triggers ClosureDefuncError::InvalidZir in mod.rs.
    let mut empty = ZirModule::new();
    empty.entry = Some(FuncId(99));
    assert!(matches!(
        defunctionalize_known_closures(&mut empty, &interner, &ClosureDefuncConfig::release()),
        Err(ClosureDefuncError::InvalidZir(_))
    ));

    // 2. Non-factory (has Prim before Lambda), non-lambda return, @cryptosafe factory,
    //    unknown indirect callee, max_factory_nodes & max_captures guards.
    let mut b = ModuleBuilder::new();
    let s_impure = interner.intern("impure_fac");
    let s_ret_int = interner.intern("ret_int");
    let s_crypto_fac = interner.intern("crypto_fac");
    let s_const_fac = interner.intern("const_fac");
    let s_main = interner.intern("main");

    let (f_impure, r_imp, p_imp) =
        b.begin_function(s_impure, &[ParamSpec::new(int_f())], false, span)?;
    let (_, doubled) = b.emit_prim(r_imp, PrimOp::Add, &[p_imp[0], p_imp[0]], int_f(), span)?;
    let (lb_i, lp_i) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, add_i) = b.emit_prim(lb_i, PrimOp::Add, &[lp_i[0], lp_i[1]], int_f(), span)?;
    b.set_region_results(lb_i, &[add_i])?;
    let (_, lv_i) = b.emit_lambda(r_imp, lb_i, 1, 1, &[doubled], fn1_f(), span)?;
    b.set_region_results(r_imp, &[lv_i])?;

    let (_, r_ri, p_ri) = b.begin_function(s_ret_int, &[ParamSpec::new(int_f())], false, span)?;
    b.set_region_results(r_ri, &[p_ri[0], p_ri[0]])?;

    let (f_cfac, r_cf, p_cf) =
        b.begin_function(s_crypto_fac, &[ParamSpec::new(int_f())], false, span)?;
    let (lb_c, lp_c) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    b.set_region_results(lb_c, &[lp_c[0]])?;
    let (_, lv_c) = b.emit_lambda(r_cf, lb_c, 1, 1, &[p_cf[0]], fn1_f(), span)?;
    b.set_region_results(r_cf, &[lv_c])?;

    let f_const = build_const_factory(&mut b, s_const_fac, span)?;

    let (f_main, r_m, p_m) = b.begin_function(
        s_main,
        &[ParamSpec::new(int_f()), ParamSpec::new(fn1_f())],
        true,
        span,
    )?;
    // Unknown function param call (skipped).
    let (_, u_out) = b.emit_apply(
        r_m,
        ApplyTarget::Indirect,
        &[p_m[1], p_m[0]],
        &[int_f()],
        span,
    )?;
    // Impure factory call (not a factory, so call stays indirect).
    let (_, imp_f) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_impure),
        &[u_out[0]],
        &[fn1_f()],
        span,
    )?;
    let (_, imp_r) = b.emit_apply(
        r_m,
        ApplyTarget::Indirect,
        &[imp_f[0], p_m[0]],
        &[int_f()],
        span,
    )?;
    // Const-bearing factory call (non-param capture in factory -> rejected as non-param capture).
    let (_, cf_f) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_const),
        &[imp_r[0]],
        &[fn1_f()],
        span,
    )?;
    let (_, cf_r) = b.emit_apply(
        r_m,
        ApplyTarget::Indirect,
        &[cf_f[0], p_m[0]],
        &[int_f()],
        span,
    )?;
    // Direct lambda with 2 captures (exceeds max_captures = 1 when configured).
    let (lb_big, lp_big) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
        ],
    )?;
    let (_, b1) = b.emit_prim(lb_big, PrimOp::Add, &[lp_big[0], lp_big[1]], int_f(), span)?;
    let (_, b2) = b.emit_prim(lb_big, PrimOp::Add, &[b1, lp_big[2]], int_f(), span)?;
    b.set_region_results(lb_big, &[b2])?;
    let (_, lv_big) = b.emit_lambda(r_m, lb_big, 1, 1, &[p_m[0], cf_r[0]], fn1_f(), span)?;
    let (_, big_r) = b.emit_apply(
        r_m,
        ApplyTarget::Indirect,
        &[lv_big, p_m[0]],
        &[int_f()],
        span,
    )?;

    b.set_region_results(r_m, &[big_r[0]])?;
    b.set_entry(f_main);
    let mut m = b.finish();
    m.cryptosafe_funcs.push(f_cfac);

    // Tight limits reject big lambda (max_captures = 1, max_factory_nodes = 1).
    let mut tight = ClosureDefuncConfig::release();
    tight.max_captures = 1;
    tight.max_factory_nodes = 1;
    let r_tight = defunctionalize_known_closures(&mut m.clone(), &interner, &tight)?;
    assert_eq!(r_tight.stats.direct_calls_devirtualized, 0);

    // Tight max_factory_nodes = 1 alone rejects 2-node lambda.
    let mut tight_nodes = ClosureDefuncConfig::release();
    tight_nodes.max_factory_nodes = 0;
    let r_nodes = defunctionalize_known_closures(&mut m.clone(), &interner, &tight_nodes)?;
    assert_eq!(r_nodes.stats.direct_calls_devirtualized, 1);

    // Release config devirtualizes lv_big cleanly.
    let r_rel = defunctionalize_known_closures(&mut m, &interner, &ClosureDefuncConfig::release())?;
    assert_eq!(r_rel.stats.direct_calls_devirtualized, 1);
    Ok(())
}

#[test]
fn escaping_lambda_capture_pruning_and_clone_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let s_main = interner.intern("main");
    let s_err = interner.intern("err");
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_any = EdgeFact::typed(ZirType::Atom(None));

    let mut b = ModuleBuilder::new();
    let (mfid, rid, mp) = b.begin_function(
        s_main,
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f.clone())],
        true,
        span,
    )?;

    // Inner known lambda capturing mp[0].
    let (in_b, in_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, in_add) = b.emit_prim(in_b, PrimOp::Add, &[in_p[0], in_p[1]], int_f(), span)?;
    b.set_region_results(in_b, &[in_add])?;
    let (_, inner_lam) = b.emit_lambda(rid, in_b, 1, 1, &[mp[0]], fn1_f(), span)?;

    // Specialized lambda containing: nested Lambda, guarded ParFork, ElseHandle(default_arm=None).
    let (sp_b, sp_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(bool_f.clone())],
    )?;
    let (nl_b, nl_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f())])?;
    b.set_region_results(nl_b, &[nl_p[0]])?;
    let (_, _nl_v) = b.emit_lambda(sp_b, nl_b, 1, 1, &[], fn1_f(), span)?;

    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(pf0, &[sp_p[0]])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    b.set_region_results(pf1, &[sp_p[0]])?;
    let _ = b.emit_par_fork(
        sp_b,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(sp_p[1]),
            forwarded_inputs: &[],
            branches: &[pf0, pf1],
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &[int_f(), int_f()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        span,
    )?;

    let (dc0, _) = b.create_region(RegionKind::DagChunk, &[])?;
    b.set_region_results(dc0, &[sp_p[0]])?;
    let (dc1, _) = b.create_region(RegionKind::DagChunk, &[])?;
    b.set_region_results(dc1, &[sp_p[0]])?;
    let _ = b.emit_dag_schedule(
        sp_b,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Inline,
            guard: None,
            outer_inputs: &[],
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: WorkQuantum::default(),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 0,
                    input_sources: Vec::new(),
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
                    quantum: WorkQuantum::default(),
                    heft_rank: 1,
                    lpt_rank: 1,
                    heft_lane: 1,
                    input_sources: Vec::new(),
                    result_count: 1,
                },
            ],
            edges: Vec::new(),
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[int_f(), int_f()],
        },
        span,
    )?;

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[sp_p[0]])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_any)])?;
    b.set_region_results(eh, &[sp_p[0]])?;
    let (_, eo) = b.emit_else_handle(
        sp_b,
        eb,
        &[ElseArm {
            atom: s_err,
            handler: eh,
        }],
        None,
        &[],
        &[int_f()],
        span,
    )?;
    b.set_region_results(sp_b, &[eo[0]])?;
    let (_, sp_lam) = b.emit_lambda(rid, sp_b, 1, 1, &[mp[1]], fn1_f(), span)?;
    let (_, sp_res) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[sp_lam, mp[0]],
        &[int_f()],
        span,
    )?;

    // Escaping Lambda (returned from main) that captures inner_lam AND sp_res[0], calls inner_lam.
    // prune_lambda_captures must prune inner_lam while keeping sp_res[0] and forwarded mp[0]!
    let (esc_b, esc_p) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(fn1_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
        ],
    )?;
    let (_, esc_c) = b.emit_apply(
        esc_b,
        ApplyTarget::Indirect,
        &[esc_p[1], esc_p[0]],
        &[int_f()],
        span,
    )?;
    let (_, esc_sum) = b.emit_prim(esc_b, PrimOp::Add, &[esc_c[0], esc_p[2]], int_f(), span)?;
    b.set_region_results(esc_b, &[esc_sum])?;
    let (_, esc_lam) = b.emit_lambda(
        rid,
        esc_b,
        1,
        1,
        &[inner_lam, sp_res[0], mp[0]],
        fn1_f(),
        span,
    )?;

    b.set_region_results(rid, &[esc_lam])?;
    b.set_entry(mfid);
    let mut m = b.finish();

    let res = defunctionalize_known_closures(&mut m, &interner, &ClosureDefuncConfig::release())?;
    assert_eq!(res.stats.total_devirtualized(), 2);
    assert!(res.stats.total_eliminated() >= 2);
    assert!(res.stats.lambdas_eliminated >= 2);
    assert_eq!(res.audit.ok_or("missing audit")?.indirect_after, 0);
    Ok(())
}
