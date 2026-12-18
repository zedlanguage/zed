//! Unit tests for root constant-folding pass [`super::fold_constants`].

#![forbid(unsafe_code)]

use zed_zir::{NodeId, ZirGraph, ZirNode, ZirOp, ZirRegion};

use super::*;

#[test]
fn folds_add_sub_mul_and_leaves_overflow_and_other_ops_intact() {
    let graph = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(19),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(23),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
                ZirNode {
                    op: ZirOp::SubI64,
                    inputs: vec![NodeId(2), NodeId(0)],
                },
                ZirNode {
                    op: ZirOp::MulI64,
                    inputs: vec![NodeId(3), NodeId(0)],
                },
                ZirNode {
                    op: ZirOp::ConstBool(true),
                    inputs: vec![],
                },
            ],
            result: Some(NodeId(4)),
        }],
    };
    let (opt, cert) = fold_constants(&graph).unwrap();
    assert_eq!(opt.regions[0].nodes[2].op, ZirOp::ConstI64(42));
    assert_eq!(opt.regions[0].nodes[3].op, ZirOp::ConstI64(23));
    assert_eq!(opt.regions[0].nodes[4].op, ZirOp::ConstI64(437));
    assert_eq!(cert.steps.len(), 1);
    assert_eq!(cert.initial, graph.content_address());
    assert_eq!(cert.final_addr, opt.content_address());

    let (opt2, cert2) = fold_constants(&opt).unwrap();
    assert_eq!(opt2, opt);
    assert!(cert2.steps.is_empty());

    let overflow = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(i64::MAX),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(1),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
            ],
            result: Some(NodeId(2)),
        }],
    };
    let (opt_ovf, cert_ovf) = fold_constants(&overflow).unwrap();
    assert_eq!(opt_ovf.regions[0].nodes[2].op, ZirOp::AddI64);
    assert!(cert_ovf.steps.is_empty());

    assert!(matches!(
        fold_constants(&ZirGraph::default()),
        Err(OptError::InvalidZir(_))
    ));
}

mod interproc_arr_domain_extra_tests {
    use std::error::Error;

    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder,
        ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    };

    use crate::interproc_arr_domain::{
        domain_fits_i64, propagate_interproc_arr_domains, propagate_interproc_arr_domains_validated,
    };

    type Res = Result<(), Box<dyn Error>>;
    fn sp() -> Span {
        Span::synthetic()
    }
    fn iv(lo: i64, hi: i64) -> EdgeFact {
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(lo), Int::from(hi)),
        ))
    }
    fn p(fact: EdgeFact) -> ParamSpec {
        ParamSpec { name: None, fact }
    }
    fn arr1_ty() -> ZirType {
        ZirType::Array(Box::new(ZirType::Int))
    }
    fn arr2_ty() -> ZirType {
        ZirType::Array(Box::new(arr1_ty()))
    }

    #[test]
    fn load_param_direct_arr2_get_and_non_int_array_ops_covered() -> Res {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let str_arr_ty = ZirType::Array(Box::new(ZirType::Str));

        // Local helper using explicit LoadParam, direct arr1 ArrayGet on [[int]], and Str-array ops.
        let (hfid, hroot, _hpv) = b.begin_function(
            interner.intern("load_helper"),
            &[
                p(EdgeFact::typed(arr2_ty())),
                p(EdgeFact::typed(str_arr_ty.clone())),
            ],
            false,
            sp(),
        )?;
        let (_, lp_mat) = b.emit_load_param(hroot, 0, EdgeFact::typed(arr2_ty()), sp())?;
        let (_, lp_sarr) =
            b.emit_load_param(hroot, 1, EdgeFact::typed(str_arr_ty.clone()), sp())?;
        let (_, z0) = b.emit_const(hroot, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
        // Direct (non-Union) ArrayGet on [[int]] -> [int].
        let (_, row_direct) = b.emit_prim(
            hroot,
            PrimOp::ArrayGet,
            &[lp_mat, z0],
            EdgeFact::typed(arr1_ty()),
            sp(),
        )?;
        // ArraySet on [[int]].
        let (_, mat_set) = b.emit_prim(
            hroot,
            PrimOp::ArraySet,
            &[lp_mat, z0, row_direct],
            EdgeFact::typed(arr2_ty()),
            sp(),
        )?;
        let (_, row2) = b.emit_prim(
            hroot,
            PrimOp::ArrayGet,
            &[mat_set, z0],
            EdgeFact::typed(arr1_ty()),
            sp(),
        )?;
        let (_, elem) = b.emit_prim(
            hroot,
            PrimOp::ArrayGet,
            &[row2, z0],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        // Non-int Str array ops (ArrayGet, ArrayPush, ArrayConcat) exercise non-int branches cleanly.
        let (_, s_el) = b.emit_prim(
            hroot,
            PrimOp::ArrayGet,
            &[lp_sarr, z0],
            EdgeFact::typed(ZirType::Str),
            sp(),
        )?;
        let (_, s_push) = b.emit_prim(
            hroot,
            PrimOp::ArrayPush,
            &[lp_sarr, s_el],
            EdgeFact::typed(str_arr_ty.clone()),
            sp(),
        )?;
        let (_, _s_cat) = b.emit_prim(
            hroot,
            PrimOp::ArrayConcat,
            &[lp_sarr, s_push],
            EdgeFact::typed(str_arr_ty.clone()),
            sp(),
        )?;
        b.set_region_results(hroot, &[elem])?;

        let (mfid, mroot, mpv) = b.begin_function(
            interner.intern("main"),
            &[p(EdgeFact::typed(str_arr_ty))],
            true,
            sp(),
        )?;
        b.set_entry(mfid);
        let (_, c42) = b.emit_const(mroot, ConstVal::Int(Int::from(42)), iv(42, 42), sp())?;
        let (_, row) = b.emit_prim(
            mroot,
            PrimOp::ArrayMake,
            &[c42],
            EdgeFact::typed(arr1_ty()),
            sp(),
        )?;
        let (_, mat) = b.emit_prim(
            mroot,
            PrimOp::ArrayMake,
            &[row],
            EdgeFact::typed(arr2_ty()),
            sp(),
        )?;
        let (_, res) = b.emit_apply(
            mroot,
            ApplyTarget::Direct(hfid),
            &[mat, mpv[0]],
            &[EdgeFact::typed(ZirType::Int)],
            sp(),
        )?;
        b.set_region_results(mroot, &[res[0]])?;

        let mut m = b.finish();
        let rep = propagate_interproc_arr_domains_validated(&mut m);
        assert!(rep.changed());
        assert!(
            m.edge_fact(elem)
                .and_then(|f| f.domain.as_ref())
                .is_some_and(domain_fits_i64)
        );
        Ok(())
    }

    #[test]
    fn theta_widening_clears_stale_array_get_domain() -> Res {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, root, pv) = b.begin_function(
            interner.intern("widen_body_get"),
            &[
                p(EdgeFact::typed(ZirType::Int)),
                p(EdgeFact::typed(ZirType::Bool)),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
        let (_, init_a) = b.emit_prim(
            root,
            PrimOp::ArrayMake,
            &[c0],
            EdgeFact::typed(arr1_ty()),
            sp(),
        )?;
        let (tb, tbp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                p(EdgeFact::typed(arr1_ty())),
                p(EdgeFact::typed(ZirType::Int)),
                p(EdgeFact::typed(ZirType::Bool)),
            ],
        )?;
        let (_, body_get) = b.emit_prim(
            tb,
            PrimOp::ArrayGet,
            &[tbp[0], c0],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        let (_, next_v) = b.emit_prim(
            tb,
            PrimOp::Add,
            &[body_get, tbp[1]],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        let (_, next_a) = b.emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tbp[0], c0, next_v],
            EdgeFact::typed(arr1_ty()),
            sp(),
        )?;
        b.set_region_results(tb, &[tbp[2], next_a, tbp[1], tbp[2]])?;
        let (_, touts) = b.emit_theta(
            root,
            tb,
            &[init_a, pv[0], pv[1]],
            &[
                EdgeFact::typed(arr1_ty()),
                EdgeFact::typed(ZirType::Int),
                EdgeFact::typed(ZirType::Bool),
            ],
            sp(),
        )?;
        let (_, out_get) = b.emit_prim(
            root,
            PrimOp::ArrayGet,
            &[touts[0], c0],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(root, &[out_get])?;
        let mut m = b.finish();
        let rep = propagate_interproc_arr_domains_validated(&mut m);
        assert!(!rep.changed());
        assert!(
            m.edge_fact(body_get)
                .and_then(|f| f.domain.as_ref())
                .is_none()
        );
        assert!(
            m.edge_fact(out_get)
                .and_then(|f| f.domain.as_ref())
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn theta_non_convergent_widens_to_top() -> Res {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, root, pv) = b.begin_function(
            interner.intern("rot6"),
            &[p(EdgeFact::typed(ZirType::Bool))],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let mut arrs = Vec::new();
        for i in 0..6i64 {
            let (_, ci) = b.emit_const(root, ConstVal::Int(Int::from(i)), iv(i, i), sp())?;
            let (_, ai) = b.emit_prim(
                root,
                PrimOp::ArrayMake,
                &[ci],
                EdgeFact::typed(arr1_ty()),
                sp(),
            )?;
            arrs.push(ai);
        }
        let mut tps = vec![p(EdgeFact::typed(arr1_ty())); 6];
        tps.push(p(EdgeFact::typed(ZirType::Bool)));
        let (tb, tbp) = b.create_region(RegionKind::ThetaBody, &tps)?;
        // Rotate 6 slots: takes 5 iterations to propagate slot 5 -> slot 0, exceeding MAX_THETA_ITERS=4.
        b.set_region_results(
            tb,
            &[
                tbp[6], tbp[1], tbp[2], tbp[3], tbp[4], tbp[5], tbp[0], tbp[6],
            ],
        )?;
        let mut tins = arrs;
        tins.push(pv[0]);
        let mut tout_f = vec![EdgeFact::typed(arr1_ty()); 6];
        tout_f.push(EdgeFact::typed(ZirType::Bool));
        let (_, touts) = b.emit_theta(root, tb, &tins, &tout_f, sp())?;
        let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
        let (_, g0) = b.emit_prim(
            root,
            PrimOp::ArrayGet,
            &[touts[0], c0],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(root, &[g0])?;
        let mut m = b.finish();
        let rep = propagate_interproc_arr_domains_validated(&mut m);
        assert!(!rep.changed());
        assert!(m.edge_fact(g0).and_then(|f| f.domain.as_ref()).is_none());
        Ok(())
    }

    #[test]
    fn malformed_ir_defensive_paths_are_safe() -> Res {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (fid, root, pv) = b.begin_function(
            interner.intern("def"),
            &[p(EdgeFact::typed(ZirType::Bool))],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
        let (p_nid, _) = b.emit_prim(
            root,
            PrimOp::ArrayGet,
            &[c0],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        let (g_nid, _) = b.emit_gamma(root, pv[0], &[], &[], &[], sp())?;
        let (tb, _tbp) =
            b.create_region(RegionKind::ThetaBody, &[p(EdgeFact::typed(ZirType::Bool))])?;
        b.set_region_results(tb, &[])?;
        let (t_nid, _) =
            b.emit_theta(root, tb, &[pv[0]], &[EdgeFact::typed(ZirType::Bool)], sp())?;
        let (t_bad, _) =
            b.emit_theta(root, tb, &[pv[0]], &[EdgeFact::typed(ZirType::Bool)], sp())?;
        b.set_region_results(root, &[c0])?;
        let mut m = b.finish();
        // Corrupt spans/IDs to exercise defensive early-returns without panicking.
        m.nodes.get_mut(p_nid).expect("p").outputs = zed_zir::IdSpan::new(0, 0);
        m.nodes.get_mut(t_bad).expect("t").kind = zed_zir::NodeKind::Theta {
            body: zed_zir::RegionId(999),
        };
        let _ = g_nid;
        let _ = t_nid;
        m.regions
            .get_mut(root)
            .expect("root")
            .nodes
            .push(zed_zir::NodeId(999));
        // Also add a second function with dangling body region.
        let mut bad_fn = *m.funcs.get(fid).expect("fn");
        bad_fn.body = zed_zir::RegionId(998);
        m.funcs.push(bad_fn);
        let rep = propagate_interproc_arr_domains(&mut m);
        assert!(!rep.changed());
        Ok(())
    }

    #[test]
    fn empty_and_invalid_modules_are_noops() {
        let mut empty = ZirModule::default();
        let rep = propagate_interproc_arr_domains(&mut empty);
        assert!(!rep.changed());

        let mut invalid = ZirModule {
            entry: Some(FuncId(77)),
            ..ZirModule::default()
        };
        let rep2 = propagate_interproc_arr_domains_validated(&mut invalid);
        assert!(!rep2.changed());
    }

    #[test]
    fn stream_fuse_eval_failure_prop_stateful() -> Result<(), Box<dyn std::error::Error>> {
        use crate::{
            DEFAULT_OVERFLOW_ATOM as OV, StreamEvalOutcome, StreamPlanExecutor, StreamRow,
        };
        use std::collections::BTreeMap;
        use zed_zir::{
            OrderTag, StreamEffect, StreamPlan, StreamStage, StreamStageId as S,
            StreamStageKind as K, WaveScopeDepth,
        };
        let eff = StreamEffect::MayFailPure { failure_tag: OV };
        let st = |id, kind| StreamStage {
            id: S(id),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: eff,
            kind,
        };
        let stages = vec![
            st(
                0,
                K::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            st(1, K::Distinct { input: S(0) }),
            st(
                2,
                K::Delay {
                    input: S(1),
                    depth: 1,
                },
            ),
            st(3, K::Integrate { input: S(2) }),
            st(4, K::Differentiate { input: S(3) }),
            st(
                5,
                K::TumblingWindow {
                    input: S(4),
                    width: 10,
                    allowed_lateness: 0,
                },
            ),
        ];
        let mut ex = StreamPlanExecutor::new(StreamPlan {
            stages,
            outputs: vec![S(5)],
        })?;
        let src = BTreeMap::from([(
            0,
            vec![StreamRow::new(1, 1, i64::MAX), StreamRow::new(1, 1, 1)],
        )]);
        assert_eq!(
            ex.step_wave(&src)?,
            vec![StreamEvalOutcome::FailureAtom(OV)]
        );
        Ok(())
    }
}
