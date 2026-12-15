#![forbid(unsafe_code)]

//! Unit tests covering verified recursive SCC certificate filtering, Tarjan call
//! graph traversal, topological `DagSchedule` chunk ordering, and disjoint-write
//! witness extraction in [`super`].

use super::*;
use crate::{CompileConfig, compile_source};
use zed_hash::Digest;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{TerminationMemberSpec, TerminationSccCert};
use zed_zir::{
    DagChunkEdge, DagChunkMeta, DagSchedulePlan, EdgeFact, ElseArm, ForkMode, FuncDef, IdSpan,
    ModuleBuilder, NodeId, ParamSpec, ValueDdgRank, VersionRank, WorkQuantum, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[test]
fn topo_ordered_dag_chunks_respects_plan_edges_and_fallback() -> TestRes {
    let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, root, _) = b.begin_function(
        it.intern("f"),
        std::slice::from_ref(&ParamSpec::new(int_f.clone())),
        true,
        sp,
    )?;
    let (r0, _) = b.create_region(RegionKind::DagChunk, &[])?;
    let (r1, _) = b.create_region(RegionKind::DagChunk, &[])?;
    let (r2, _) = b.create_region(RegionKind::DagChunk, &[])?;
    for (r, n) in [(r0, 1), (r1, 2), (r2, 3), (root, 0)] {
        let (_, c) = b.emit_const(r, ConstVal::Int(Int::from(n)), int_f.clone(), sp)?;
        b.set_region_results(r, &[c])?;
    }
    let mut m = b.finish();
    let start = u32::try_from(m.region_pool.len())?;
    m.region_pool.extend_from_slice(&[r0, r1, r2]);
    let span1 = IdSpan { start, len: 1 };
    let span2 = IdSpan { start, len: 2 };
    let span3 = IdSpan { start, len: 3 };
    let mk = |region| DagChunkMeta {
        region,
        quantum: WorkQuantum::ZERO,
        heft_rank: 0,
        lpt_rank: 0,
        heft_lane: 0,
        input_sources: Vec::new(),
        result_count: 1,
    };
    let sched2 = u32::try_from(m.dag_schedules.len())?;
    m.dag_schedules.push(DagSchedulePlan {
        node: NodeId(0),
        fork_mode: ForkMode::Inline,
        chunks: vec![mk(r0), mk(r1)],
        edges: vec![DagChunkEdge {
            from_chunk: 1,
            to_chunk: 0,
        }],
        output_sources: Vec::new(),
    });
    let sched3 = u32::try_from(m.dag_schedules.len())?;
    m.dag_schedules.push(DagSchedulePlan {
        node: NodeId(0),
        fork_mode: ForkMode::Inline,
        chunks: vec![mk(r0), mk(r1), mk(r2)],
        edges: vec![
            DagChunkEdge {
                from_chunk: 2,
                to_chunk: 0,
            },
            DagChunkEdge {
                from_chunk: 1,
                to_chunk: 0,
            },
            DagChunkEdge {
                from_chunk: 0,
                to_chunk: 0,
            },
            DagChunkEdge {
                from_chunk: 99,
                to_chunk: 0,
            },
            DagChunkEdge {
                from_chunk: 0,
                to_chunk: 99,
            },
        ],
        output_sources: Vec::new(),
    });
    assert_eq!(topo_ordered_dag_chunks(&m, span2, sched2), vec![r1, r0]);
    assert_eq!(topo_ordered_dag_chunks(&m, span2, u32::MAX), vec![r0, r1]);
    assert_eq!(topo_ordered_dag_chunks(&m, span1, sched2), vec![r0]);
    assert_eq!(topo_ordered_dag_chunks(&m, span3, sched2), vec![r0, r1, r2]);
    assert_eq!(topo_ordered_dag_chunks(&m, span3, sched3), vec![r1, r2, r0]);
    assert!(topo_ordered_dag_chunks(&m, IdSpan::new(9999, 2), sched2).is_empty());
    Ok(())
}

#[test]
fn collect_verified_rec_certs_filters_invalid_and_handles_edge_sccs() -> TestRes {
    let src = r#"
@total
unused_fn(x: int) -> int = x + 2;

@total
helper_inc(x: int) -> int = x + 1;

@total
sum_down(n: int) -> int =
    if n <= 0 { 0 } else { helper_inc(n - 1) + sum_down(n - 1) };

@total
is_even(n: int) -> bool = if n <= 0 { true } else { is_odd(n - 1) };

@total
is_odd(n: int) -> bool = if n <= 0 { false } else { is_even(n - 1) };

main() -> int = sum_down(4) + (if is_even(4) { 1 } else { 0 });
"#;
    let cu = compile_source("ddg_rec_cov", src, CompileConfig::default())?;
    assert!(!cu.has_errors());
    let m = cu.elaborated().ok_or("missing elab")?.module.clone();
    let fx = cu.staged.rec_effects.clone();

    let (empty_m_certs, _) = collect_verified_rec_certs(&ZirModule::new(), &fx, &cu.interner);
    assert!(empty_m_certs.is_empty());
    let (empty_fx_certs, _) =
        collect_verified_rec_certs(&m, &RecEffectsTable::default(), &cu.interner);
    assert!(empty_fx_certs.is_empty());

    let (base_certs, base_sccs) = collect_verified_rec_certs(&m, &fx, &cu.interner);
    assert!(base_certs.len() >= 2 && base_sccs.len() == 3);

    // Tamper one SCC cert digest to drive `filter_valid_rec_certs` fallback keep + pop paths.
    let mut fx_mixed = fx.clone();
    for scc in &mut fx_mixed.sccs {
        if let Some(tc) = &mut scc.cert
            && tc.scc.members.iter().any(|mem| mem.name == "is_even")
        {
            tc.digest = Digest::ZERO;
        }
    }
    let (kept_certs, kept_sccs) = collect_verified_rec_certs(&m, &fx_mixed, &cu.interner);
    assert_eq!(kept_certs.len() + 1, base_certs.len());
    assert_eq!(kept_sccs.len(), 1);

    // Exercise `mark_needed_sccs` report/cert None and arity-mismatch rejections + empty candidates.
    let mut fx_reject = fx.clone();
    for scc in &mut fx_reject.sccs {
        if let Some(tc) = &mut scc.cert
            && tc.scc.members.iter().any(|mem| mem.name == "sum_down")
        {
            tc.scc.members[0].param_count += 5;
        } else {
            scc.cert = None;
        }
    }
    let (rej_certs, rej_sccs) = collect_verified_rec_certs(&m, &fx_reject, &cu.interner);
    assert!(rej_certs.is_empty() && rej_sccs.is_empty());

    // Duplicate func name (`and_modify(|slot| *slot = None)`), missing body, and unresolvable SymId.
    let mut m_dup = m;
    let sp = Span::synthetic();
    let sum_names: Vec<SymId> = m_dup
        .funcs
        .values()
        .filter(|f| cu.interner.resolve(f.name) == Some("sum_down"))
        .map(|f| f.name)
        .collect();
    for name in sum_names {
        m_dup.funcs.push(FuncDef {
            name,
            body: RegionId(999),
            exported: false,
            span: sp,
        });
    }
    let mut b_unres = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (f_u, r_u, p_u) = b_unres.begin_function(
        SymId(999_999),
        std::slice::from_ref(&ParamSpec::new(int_f.clone())),
        false,
        sp,
    )?;
    let (_, ap_u) = b_unres.emit_apply(
        r_u,
        ApplyTarget::Direct(f_u),
        &[p_u[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b_unres.set_region_results(r_u, &ap_u)?;
    let m_unres = b_unres.finish();
    let (dup_certs, _) = collect_verified_rec_certs(&m_dup, &fx, &cu.interner);
    assert!(dup_certs.len() < base_certs.len());
    let (unres_certs, _) = collect_verified_rec_certs(&m_unres, &fx, &cu.interner);
    assert!(unres_certs.is_empty());
    Ok(())
}

#[test]
fn scan_func_calls_traverses_nested_control_and_malformed_spans() -> TestRes {
    let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let out_i = std::slice::from_ref(&int_f);
    let (f0, root, ps) = b.begin_function(
        it.intern("nest_rec"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[ps[0]])?;

    let (lam_r, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (tb_r, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, self_ap) = b.emit_apply(tb_r, ApplyTarget::Direct(f0), &[tp[0], ps[1]], out_i, sp)?;
    let _ = b.emit_apply(tb_r, ApplyTarget::Direct(FuncId(999)), &[], out_i, sp)?;
    b.set_region_results(tb_r, &[ps[1], self_ap[0]])?;
    let (_, th_o) = b.emit_theta(lam_r, tb_r, &[lp[0]], out_i, sp)?;
    b.set_region_results(lam_r, &th_o)?;

    let (eh_arm, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(unk_f.clone())])?;
    let _ = b.emit_lambda(eh_arm, lam_r, 1, 1, &[], unk_f.clone(), sp)?;
    b.set_region_results(eh_arm, &[ps[0]])?;

    let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb, &[ps[0]])?;
    let (eh_def, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(unk_f)])?;
    let (bad_g, _) = b.emit_gamma(eh_def, ps[1], &[], &[gb, gb], out_i, sp)?;
    b.set_region_results(eh_def, &[ps[0]])?;

    let arms = [ElseArm {
        atom: it.intern("e"),
        handler: eh_arm,
    }];
    let (_, eh_o) = b.emit_else_handle(root, eb, &arms, Some(eh_def), &[], out_i, sp)?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb2, &[ps[0]])?;
    let (bad_eh, _) = b.emit_else_handle(root, eb2, &[], None, &[], out_i, sp)?;
    b.set_region_results(root, &eh_o)?;

    let mut m = b.finish();
    if let Some(n) = m.nodes.get_mut(bad_g) {
        n.kind = NodeKind::Gamma {
            branches: IdSpan::new(9999, 2),
        };
    }
    if let Some(n) = m.nodes.get_mut(bad_eh) {
        n.kind = NodeKind::ElseHandle {
            body: eb2,
            arms: IdSpan::new(9999, 1),
            default_arm: None,
        };
    }
    assert!(find_recursive_funcs(&m).contains(&f0));
    Ok(())
}

#[test]
fn extract_disjoint_write_witnesses_covers_all_rejection_and_success_branches() -> TestRes {
    let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, root, ps) = b.begin_function(
        it.intern("dw_fn"),
        std::slice::from_ref(&ParamSpec::new(int_f.clone())),
        true,
        sp,
    )?;
    let mut ks = Vec::new();
    for k in [0i64, 1, 2, 3, 4, 5, 7, 9] {
        let (_, kv) = b.emit_const(root, ConstVal::Int(Int::from(k)), int_f.clone(), sp)?;
        ks.push(kv);
    }
    // Non-ThetaBody ArraySet inside `root` must be ignored.
    let (_, root_as) = b.emit_prim(
        root,
        PrimOp::ArraySet,
        &[ps[0], ks[0], ps[0]],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(root, &[root_as])?;

    let (tb_one, p1) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, v_one) = b.emit_prim(
        tb_one,
        PrimOp::ArraySet,
        &[p1[0], ks[0], p1[0]],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(tb_one, &[v_one])?;

    let (tb_dup, p2) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, d1) = b.emit_prim(
        tb_dup,
        PrimOp::MapSet,
        &[p2[0], ks[3], p2[0]],
        int_f.clone(),
        sp,
    )?;
    let (_, d2) = b.emit_prim(
        tb_dup,
        PrimOp::MapSet,
        &[d1, ks[3], p2[0]],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(tb_dup, &[d2])?;

    let (tb_clm, p3) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_prim(
        tb_clm,
        PrimOp::SetInsert,
        &[p3[0], ks[1]],
        int_f.clone(),
        sp,
    )?;
    let (_, c2) = b.emit_prim(tb_clm, PrimOp::SetInsert, &[c1, ks[2]], int_f.clone(), sp)?;
    b.set_region_results(tb_clm, &[c2])?;

    let (tb_bad, p4) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, bt1) = b.emit_prim(
        tb_bad,
        PrimOp::MapRemove,
        &[p4[0], ks[4]],
        int_f.clone(),
        sp,
    )?;
    let (_, bt2) = b.emit_prim(tb_bad, PrimOp::MapRemove, &[bt1, ks[5]], int_f.clone(), sp)?;
    b.set_region_results(tb_bad, &[bt2])?;

    let (tb_norank, p5) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, nr1) = b.emit_prim(
        tb_norank,
        PrimOp::SetRemove,
        &[p5[0], ks[6]],
        int_f.clone(),
        sp,
    )?;
    let (_, nr2) = b.emit_prim(
        tb_norank,
        PrimOp::SetRemove,
        &[nr1, ks[2]],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(tb_norank, &[nr2])?;

    let (tb_hole, p6) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, h1) = b.emit_prim(
        tb_hole,
        PrimOp::ArraySet,
        &[p6[0], ks[1], p6[0]],
        int_f.clone(),
        sp,
    )?;
    let (_, h2) = b.emit_prim(
        tb_hole,
        PrimOp::WriteHoleSlot,
        &[ks[1], h1],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(tb_hole, &[h2])?;

    let (tb_ok, p7) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, ok1) = b.emit_prim(
        tb_ok,
        PrimOp::ArraySet,
        &[p7[0], ks[7], p7[0]],
        int_f.clone(),
        sp,
    )?;
    let (_, ok2) = b.emit_prim(tb_ok, PrimOp::ArraySet, &[ok1, ks[1], p7[0]], int_f, sp)?;
    b.set_region_results(tb_ok, &[ok2])?;

    let mut m = b.finish();
    if let Some(v) = m.values.get_mut(bt2) {
        v.region = root;
    }
    m.ddg_ranks.push(ValueDdgRank::new(
        ok2,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    let mut rank_idx = FastHashMap::default();
    rank_idx.insert(ok2, 0usize);
    let mut claimed = FastHashSet::default();
    claimed.insert(c2);
    let mut out = Vec::new();

    extract_disjoint_write_witnesses(&mut m, &[], &rank_idx, &mut claimed, &mut out);
    assert!(out.is_empty());

    let bodies = [tb_one, tb_dup, tb_clm, tb_bad, tb_norank, tb_hole, tb_ok];
    extract_disjoint_write_witnesses(&mut m, &bodies, &rank_idx, &mut claimed, &mut out);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].target_value, ok2);
    assert_eq!(out[0].partition_keys, vec![1, 9]);
    assert!(matches!(
        m.ddg_ranks[0].edge_rank,
        DdgEdgeRank::Tier2DisjointWrite { witness_id: 0 }
    ));
    Ok(())
}

#[test]
fn upgrade_rec_cert_with_thetas_covers_non_rec_zero_theta_and_reject_paths() -> TestRes {
    let mut intr = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, f_reg, fp) = b.begin_function(
        intr.intern("f_th"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (tb, tbp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, c_false) = b.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(tb, &[c_false, tbp[0]])?;
    let (_, t_out) = b.emit_theta(f_reg, tb, &[fp[0]], std::slice::from_ref(&int_f), sp)?;
    b.set_region_results(f_reg, &[t_out[0]])?;
    let m = b.finish();

    let mk_member = |name: &str| TerminationMemberSpec {
        name: name.to_owned(),
        param_count: 1,
        own_frame_bytes: 16,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    };
    let member = mk_member("f_th");
    let acyc = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![member.clone()],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(upgrade_rec_cert_with_thetas(&m, &intr, &acyc).is_none());

    let no_match = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![mk_member("missing_fn")],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    assert!(upgrade_rec_cert_with_thetas(&m, &intr, &no_match).is_none());

    let bogus_rec = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members: vec![member],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });
    let up = upgrade_rec_cert_with_thetas(&m, &intr, &bogus_rec).ok_or("expected upgrade")?;
    assert!(matches!(
        up.scc.proof,
        TerminationProofWitness::RecursiveWithLoops { .. }
    ));
    // Upgraded cert for a non-recursive bogus SCC must still fail full verification (kept.pop()).
    let kept = filter_valid_rec_certs(&m, &intr, vec![bogus_rec]);
    assert!(kept.is_empty());
    Ok(())
}
