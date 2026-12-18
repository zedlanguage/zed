//! Targeted coverage tests for `hoist_intra`, `hoist_map_entries`, and
//! `hoist_map_pipe` rejection guards and edge cases.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::par_fold_flags::op as pf_op;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirError,
    ZirType,
};

use super::{CrossFnFuseConfig, fuse_cross_function_collections};

type TestRes = Result<(), ZirError>;

fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn ff() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn fm() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn fa() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn emit_map_prod(
    b: &mut ModuleBuilder,
    root: zed_zir::RegionId,
    n: zed_zir::ValueId,
    with_remove: bool,
) -> Result<zed_zir::ValueId, ZirError> {
    let c0 = b
        .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
        .1;
    let c1 = b
        .emit_const(root, ConstVal::Int(Int::from(1)), fi(), sp())?
        .1;
    let em = b.emit_prim(root, PrimOp::MapMake, &[], fm(), sp())?.1;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fm())],
    )?;
    let v = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
    let m1 = b
        .emit_prim(tb, PrimOp::MapSet, &[tp[1], tp[0], v], fm(), sp())?
        .1;
    let m_next = if with_remove {
        b.emit_prim(tb, PrimOp::MapRemove, &[m1, c0], fm(), sp())?.1
    } else {
        m1
    };
    let ni = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
    let cont = b.emit_prim(tb, PrimOp::Lt, &[ni, n], fb(), sp())?.1;
    b.set_region_results(tb, &[cont, ni, m_next])?;
    Ok(b.emit_node(
        root,
        NodeKind::Theta { body: tb },
        &[c0, em],
        &[fi(), fm()],
        sp(),
    )?
    .1[1])
}

#[derive(Clone, Copy)]
enum ElsePfBad {
    HasRemove,
    TwoResults,
    ResultIsParam,
    SrcIsParam,
    WrongProjInput,
    UnsupportedProjOp,
}

#[test]
fn cov_else_parfold_rejections_and_pure_setup_guards() -> TestRes {
    let cases = [
        ElsePfBad::HasRemove,
        ElsePfBad::TwoResults,
        ElsePfBad::ResultIsParam,
        ElsePfBad::SrcIsParam,
        ElsePfBad::WrongProjInput,
        ElsePfBad::UnsupportedProjOp,
    ];
    for kind in cases {
        let mut b = ModuleBuilder::new();
        let mut int = Interner::new();
        let em = int.intern("empty");
        let (fid, root, ps) =
            b.begin_function(int.intern("bad_pf"), &[ParamSpec::new(fi())], true, sp())?;
        b.set_entry(fid);
        let m = emit_map_prod(&mut b, root, ps[0], matches!(kind, ElsePfBad::HasRemove))?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let cf = b
            .emit_const(
                eb,
                ConstVal::Int(Int::from(i64::from(pf_op::ADD))),
                fi(),
                sp(),
            )?
            .1;
        let out_facts = match kind {
            ElsePfBad::TwoResults => {
                let vs = b.emit_prim(eb, PrimOp::MapValues, &[m], fa(), sp())?.1;
                let pf = b.emit_prim(eb, PrimOp::ParFold, &[vs, cf], fi(), sp())?.1;
                b.set_region_results(eb, &[pf, pf])?;
                vec![fi(), fi()]
            }
            ElsePfBad::ResultIsParam => {
                let _ = b.emit_prim(eb, PrimOp::MapValues, &[m], fa(), sp())?.1;
                b.set_region_results(eb, &[ps[0]])?;
                vec![fi()]
            }
            ElsePfBad::SrcIsParam => {
                let _ = b.emit_prim(eb, PrimOp::MapValues, &[m], fa(), sp())?.1;
                let pf = b
                    .emit_prim(eb, PrimOp::ParFold, &[ps[0], cf], fi(), sp())?
                    .1;
                b.set_region_results(eb, &[pf])?;
                vec![fi()]
            }
            ElsePfBad::WrongProjInput => {
                let m2 = b.emit_prim(eb, PrimOp::MapMake, &[], fm(), sp())?.1;
                let _ = b.emit_prim(eb, PrimOp::MapLen, &[m], fi(), sp())?.1;
                let vs = b.emit_prim(eb, PrimOp::MapValues, &[m2], fa(), sp())?.1;
                let pf = b.emit_prim(eb, PrimOp::ParFold, &[vs, cf], fi(), sp())?.1;
                b.set_region_results(eb, &[pf])?;
                vec![fi()]
            }
            ElsePfBad::UnsupportedProjOp => {
                let ml = b.emit_prim(eb, PrimOp::MapLen, &[m], fi(), sp())?.1;
                let pf = b.emit_prim(eb, PrimOp::ParFold, &[ml, cf], fi(), sp())?.1;
                b.set_region_results(eb, &[pf])?;
                vec![fi()]
            }
            ElsePfBad::HasRemove => {
                let vs = b.emit_prim(eb, PrimOp::MapValues, &[m], fa(), sp())?.1;
                let pf = b.emit_prim(eb, PrimOp::ParFold, &[vs, cf], fi(), sp())?.1;
                b.set_region_results(eb, &[pf])?;
                vec![fi()]
            }
        };
        let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
        let h0 = b.emit_const(eh, ConstVal::Int(Int::from(0)), fi(), sp())?.1;
        let h_res = vec![h0; out_facts.len()];
        b.set_region_results(eh, &h_res)?;
        let out = b
            .emit_else_handle(
                root,
                eb,
                &[ElseArm {
                    atom: em,
                    handler: eh,
                }],
                None,
                &[],
                &out_facts,
                sp(),
            )?
            .1[0];
        b.set_region_results(root, &[out])?;
        let res = fuse_cross_function_collections(&b.finish(), &int, &CrossFnFuseConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.stats.cross_fn_collections_fused, 0);
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum EntryEdgeKind {
    TwoThetasInBranch,
    ImpureSetupInBranch,
    TwoLiveNonIvAccs,
    FloatAcc,
    NonInvDeadSlot,
    NonInvLiveSlot,
    ConstUpdate,
    AccPlusAcc,
    ImpureRhsDep,
    DupKeyDep,
}

fn run_entry_edge(kind: EntryEdgeKind) -> Result<usize, ZirError> {
    let mut b = ModuleBuilder::new();
    let mut int = Interner::new();
    let nf = int.intern("notFound");
    let _ = int.intern("empty");
    let (fid, root, ps) = b.begin_function(
        int.intern("entry_edge"),
        &[ParamSpec::new(fi())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let c0 = b
        .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
        .1;
    let c1 = b
        .emit_const(root, ConstVal::Int(Int::from(1)), fi(), sp())?
        .1;
    let cf0 = b
        .emit_const(root, ConstVal::F64(CanonF64::new(0.0)), ff(), sp())?
        .1;
    let m = emit_map_prod(&mut b, root, ps[0], false)?;
    let ks = b.emit_prim(root, PrimOp::MapKeys, &[m], fa(), sp())?.1;
    let klen = b.emit_prim(root, PrimOp::ArrayLen, &[ks], fi(), sp())?.1;
    let guard = b.emit_prim(root, PrimOp::Lt, &[c0, klen], fb(), sp())?.1;

    let acc_fact = if matches!(kind, EntryEdgeKind::FloatAcc) {
        ff()
    } else {
        fi()
    };
    let acc_init = if matches!(kind, EntryEdgeKind::FloatAcc) {
        cf0
    } else {
        c0
    };
    let (zbr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (rbr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let extra_init = if matches!(kind, EntryEdgeKind::ImpureSetupInBranch) {
        b.emit_prim(rbr, PrimOp::Add, &[c0, c1], fi(), sp())?.1
    } else {
        c0
    };
    let licm_len = b.emit_prim(rbr, PrimOp::ArrayLen, &[ks], fi(), sp())?.1;

    let t_specs = vec![
        ParamSpec::new(fi()),
        ParamSpec::new(acc_fact.clone()),
        ParamSpec::new(fi()),
        ParamSpec::new(fi()),
    ];
    let t_inits = vec![c0, acc_init, extra_init, licm_len];
    let t_facts = vec![fi(), acc_fact.clone(), fi(), fi()];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &t_specs)?;
    let k = b
        .emit_prim(tb, PrimOp::ArrayGet, &[ks, tp[0]], fi(), sp())?
        .1;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let gv = b.emit_prim(eb, PrimOp::MapGet, &[m, k], fi(), sp())?.1;
    b.set_region_results(eb, &[gv])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
    let h0 = b.emit_const(eh, ConstVal::Int(Int::from(0)), fi(), sp())?.1;
    b.set_region_results(eh, &[h0])?;
    let v = b
        .emit_else_handle(
            tb,
            eb,
            &[ElseArm {
                atom: nf,
                handler: eh,
            }],
            None,
            &[],
            &[fi()],
            sp(),
        )?
        .1[0];
    let acc_next = match kind {
        EntryEdgeKind::FloatAcc => b.emit_prim(tb, PrimOp::Add, &[tp[1], cf0], ff(), sp())?.1,
        EntryEdgeKind::ConstUpdate => b.emit_const(tb, ConstVal::Int(Int::from(7)), fi(), sp())?.1,
        EntryEdgeKind::AccPlusAcc => b.emit_prim(tb, PrimOp::Add, &[tp[1], tp[1]], fi(), sp())?.1,
        EntryEdgeKind::ImpureRhsDep => {
            let extra = b.emit_prim(tb, PrimOp::Div, &[v, c1], fi(), sp())?.1;
            b.emit_prim(tb, PrimOp::Add, &[tp[1], extra], fi(), sp())?.1
        }
        EntryEdgeKind::NonInvLiveSlot => {
            let s1 = b.emit_prim(tb, PrimOp::Add, &[tp[1], tp[2]], fi(), sp())?.1;
            b.emit_prim(tb, PrimOp::Add, &[s1, v], fi(), sp())?.1
        }
        EntryEdgeKind::DupKeyDep => {
            let kk = b.emit_prim(tb, PrimOp::Add, &[k, k], fi(), sp())?.1;
            let kv = b.emit_prim(tb, PrimOp::Add, &[kk, v], fi(), sp())?.1;
            b.emit_prim(tb, PrimOp::Add, &[tp[1], kv], fi(), sp())?.1
        }
        _ => {
            let s1 = b.emit_prim(tb, PrimOp::Add, &[tp[1], k], fi(), sp())?.1;
            b.emit_prim(tb, PrimOp::Add, &[s1, v], fi(), sp())?.1
        }
    };
    let slot2_next = match kind {
        EntryEdgeKind::NonInvDeadSlot | EntryEdgeKind::NonInvLiveSlot => c1,
        _ => tp[2],
    };
    let j_next = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
    let cont = b.emit_prim(tb, PrimOp::Lt, &[j_next, tp[3]], fb(), sp())?.1;
    b.set_region_results(tb, &[cont, j_next, acc_next, slot2_next, tp[3]])?;
    let touts = b
        .emit_node(rbr, NodeKind::Theta { body: tb }, &t_inits, &t_facts, sp())?
        .1;
    if matches!(kind, EntryEdgeKind::TwoThetasInBranch) {
        let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi())])?;
        let cf_false = b.emit_const(tb2, ConstVal::Bool(false), fb(), sp())?.1;
        b.set_region_results(tb2, &[cf_false, tp2[0]])?;
        let _ = b.emit_node(rbr, NodeKind::Theta { body: tb2 }, &[c0], &[fi()], sp())?;
    }
    b.set_region_results(zbr, &[c0, acc_init, c0])?;
    b.set_region_results(rbr, &[touts[0], touts[1], touts[2]])?;
    let gouts = b
        .emit_gamma(root, guard, &[], &[zbr, rbr], &[fi(), acc_fact, fi()], sp())?
        .1;
    let ret = if matches!(kind, EntryEdgeKind::TwoLiveNonIvAccs) {
        b.emit_prim(root, PrimOp::Add, &[gouts[1], gouts[2]], fi(), sp())?
            .1
    } else {
        gouts[1]
    };
    b.set_region_results(root, &[ret])?;
    let res = fuse_cross_function_collections(&b.finish(), &int, &CrossFnFuseConfig::default())
        .map_err(|_| ZirError::EmptyGraph)?;
    Ok(res.stats.cross_fn_collections_fused)
}

#[test]
fn cov_entry_fold_edges_and_m2c_outer_invariant() -> TestRes {
    assert_eq!(run_entry_edge(EntryEdgeKind::NonInvDeadSlot)?, 1);
    assert_eq!(run_entry_edge(EntryEdgeKind::DupKeyDep)?, 1);
    for bad in [
        EntryEdgeKind::TwoThetasInBranch,
        EntryEdgeKind::ImpureSetupInBranch,
        EntryEdgeKind::TwoLiveNonIvAccs,
        EntryEdgeKind::FloatAcc,
        EntryEdgeKind::NonInvLiveSlot,
        EntryEdgeKind::ConstUpdate,
        EntryEdgeKind::AccPlusAcc,
        EntryEdgeKind::ImpureRhsDep,
    ] {
        assert_eq!(run_entry_edge(bad)?, 0);
    }

    // Law M2c pipeline with outer invariant `ps[0]` used in value expression (covers hoist_map_pipe L241).
    let mut b = ModuleBuilder::new();
    let mut int = Interner::new();
    let nf = int.intern("notFound");
    let _ = int.intern("empty");
    let (fid, root, ps) = b.begin_function(
        int.intern("pipe_outer_inv"),
        &[ParamSpec::new(fi())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let c0 = b
        .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
        .1;
    let c1 = b
        .emit_const(root, ConstVal::Int(Int::from(1)), fi(), sp())?
        .1;
    let m1 = emit_map_prod(&mut b, root, ps[0], false)?;
    let ks = b.emit_prim(root, PrimOp::MapKeys, &[m1], fa(), sp())?.1;
    let klen = b.emit_prim(root, PrimOp::ArrayLen, &[ks], fi(), sp())?.1;
    let guard = b.emit_prim(root, PrimOp::Lt, &[c0, klen], fb(), sp())?.1;
    let m2_init = b.emit_prim(root, PrimOp::MapMake, &[], fm(), sp())?.1;
    let (zbr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(zbr, &[c0, m2_init])?;
    let (rbr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fm())],
    )?;
    let k = b
        .emit_prim(tb, PrimOp::ArrayGet, &[ks, tp[0]], fi(), sp())?
        .1;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let gv = b.emit_prim(eb, PrimOp::MapGet, &[m1, k], fi(), sp())?.1;
    b.set_region_results(eb, &[gv])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
    let h0 = b.emit_const(eh, ConstVal::Int(Int::from(0)), fi(), sp())?.1;
    b.set_region_results(eh, &[h0])?;
    let v = b
        .emit_else_handle(
            tb,
            eb,
            &[ElseArm {
                atom: nf,
                handler: eh,
            }],
            None,
            &[],
            &[fi()],
            sp(),
        )?
        .1[0];
    let v_plus_n = b.emit_prim(tb, PrimOp::Add, &[v, ps[0]], fi(), sp())?.1;
    let m2_next = b
        .emit_prim(tb, PrimOp::MapSet, &[tp[1], k, v_plus_n], fm(), sp())?
        .1;
    let j_next = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
    let cont = b.emit_prim(tb, PrimOp::Lt, &[j_next, klen], fb(), sp())?.1;
    b.set_region_results(tb, &[cont, j_next, m2_next])?;
    let touts = b
        .emit_node(
            rbr,
            NodeKind::Theta { body: tb },
            &[c0, m2_init],
            &[fi(), fm()],
            sp(),
        )?
        .1;
    b.set_region_results(rbr, &[touts[0], touts[1]])?;
    let m2 = b
        .emit_gamma(root, guard, &[], &[zbr, rbr], &[fi(), fm()], sp())?
        .1[1];
    let res_len = b.emit_prim(root, PrimOp::MapLen, &[m2], fi(), sp())?.1;
    b.set_region_results(root, &[res_len])?;
    let res = fuse_cross_function_collections(&b.finish(), &int, &CrossFnFuseConfig::default())
        .map_err(|_| ZirError::EmptyGraph)?;
    assert!(res.stats.cross_fn_collections_fused >= 1);
    Ok(())
}

#[test]
fn cov_lambda_capture_and_gamma_result_escape_prevent_fusion() -> TestRes {
    // 1. Lambda capture prevents fusion.
    {
        let mut b = ModuleBuilder::new();
        let mut int = Interner::new();
        let (fid, root, ps) = b.begin_function(
            int.intern("lambda_cap"),
            &[ParamSpec::new(fi())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let m = emit_map_prod(&mut b, root, ps[0], false)?;
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(fi())])?;
        let gv = b
            .emit_prim(lb, PrimOp::MapContains, &[m, lp[0]], fb(), sp())?
            .1;
        b.set_region_results(lb, &[gv])?;
        let lam = b
            .emit_node(
                root,
                NodeKind::Lambda {
                    body: lb,
                    param_count: 1,
                    result_count: 1,
                },
                &[],
                &[EdgeFact::default()],
                sp(),
            )?
            .1[0];
        b.set_region_results(root, &[lam])?;
        let res = fuse_cross_function_collections(&b.finish(), &int, &CrossFnFuseConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.stats.cross_fn_collections_fused, 0);
    }

    // 2. Gamma branch returning `m` directly (covers `node_subtree_uses_val` `creg.results`)
    //    + explicit `Return` node (covers `collect_direct_uses_in_region` `NodeKind::Return`).
    {
        let mut b = ModuleBuilder::new();
        let mut int = Interner::new();
        let (fid, root, ps) = b.begin_function(
            int.intern("gamma_ret_esc"),
            &[ParamSpec::new(fi())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let c0 = b
            .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
            .1;
        let p = b.emit_prim(root, PrimOp::Gt, &[ps[0], c0], fb(), sp())?.1;
        let m = emit_map_prod(&mut b, root, ps[0], false)?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[m])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g1, &[m])?;
        let gm = b.emit_gamma(root, p, &[], &[g0, g1], &[fm()], sp())?.1[0];
        let _ = b.emit_node(root, NodeKind::Return, &[gm], &[], sp())?;
        b.set_region_results(root, &[gm])?;
        let res = fuse_cross_function_collections(&b.finish(), &int, &CrossFnFuseConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.stats.cross_fn_collections_fused, 0);
    }
    Ok(())
}
