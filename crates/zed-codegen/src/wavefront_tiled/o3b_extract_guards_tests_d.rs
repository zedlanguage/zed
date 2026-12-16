//! Part D of negative-guard unit tests closing every remaining short-circuit and
//! structural guard region in `wavefront_tiled/extract.rs`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, ModuleBuilder, ModuleRcPlan, NodeId, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

use super::extract::extract_wavefront_2d_families;
use crate::proof_opts::analyze_module_opts;

struct GuardedWfFixture {
    base: ZirModule,
    ib: RegionId,
    ob: RegionId,
    gp: OuterGammaParts,
    out_nid: NodeId,
    cj_nid: NodeId,
    set_nid: NodeId,
    ci_nid: NodeId,
    c0_nid: NodeId,
    c0: ValueId,
    c1: ValueId,
    rps: Vec<ValueId>,
    ips: Vec<ValueId>,
    ops: Vec<ValueId>,
}

struct OuterGammaParts {
    br_z: RegionId,
    br_r: RegionId,
    br_r_param: ValueId,
    in_nid: NodeId,
    g_nid: NodeId,
    g_cond_nid: NodeId,
    lg_nid: NodeId,
    lp_nid: NodeId,
    g_out: ValueId,
    col_out: ValueId,
}

fn sp() -> Span {
    Span::synthetic()
}

fn build_inner_j_region(
    b: &mut ModuleBuilder,
    c1: ValueId,
    prev_row: ValueId,
    hi1: ValueId,
) -> (RegionId, Vec<ValueId>, NodeId, NodeId) {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (ib, ips) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
        )
        .expect("ib");
    let (_, pj_next) = b
        .emit_prim(ib, PrimOp::Add, &[ips[0], c1], int_f.clone(), sp())
        .expect("jn");
    let (cj_nid, cj_v) = b
        .emit_prim(ib, PrimOp::Le, &[pj_next, hi1], bool_f, sp())
        .expect("cj");
    let (_, up_v) = b
        .emit_prim(
            ib,
            PrimOp::ArrayGet,
            &[prev_row, ips[0]],
            int_f.clone(),
            sp(),
        )
        .expect("up");
    let (_, rhs_v) = b
        .emit_prim(ib, PrimOp::Add, &[up_v, c1], int_f, sp())
        .expect("rhs");
    let (set_nid, set_v) = b
        .emit_prim(ib, PrimOp::ArraySet, &[ips[1], ips[0], rhs_v], arr_f, sp())
        .expect("set");
    b.set_region_results(ib, &[cj_v, pj_next, set_v])
        .expect("ibr");
    (ib, ips, cj_nid, set_nid)
}

fn build_outer_gamma_and_last_col(
    b: &mut ModuleBuilder,
    ob: RegionId,
    ib: RegionId,
    vals: (ValueId, ValueId, ValueId, ValueId),
) -> OuterGammaParts {
    let (c1, hi1, c0_set, p_col) = vals;
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let p_a = ParamSpec::new(arr_f.clone());
    let (g_cond_nid, g_cond) = b
        .emit_prim(ob, PrimOp::Le, &[c1, hi1], bool_f, sp())
        .expect("gc");
    let (br_z, zps) = b
        .create_region(RegionKind::GammaBranch, std::slice::from_ref(&p_a))
        .expect("bz");
    b.set_region_results(br_z, &[zps[0]]).expect("bzr");
    let (br_r, brps) = b
        .create_region(RegionKind::GammaBranch, std::slice::from_ref(&p_a))
        .expect("br");
    let (in_nid, in_outs) = b
        .emit_theta(
            br_r,
            ib,
            &[c1, brps[0]],
            &[int_f.clone(), arr_f.clone()],
            sp(),
        )
        .expect("it");
    b.set_region_results(br_r, &[in_outs[1]]).expect("brr");
    let (g_nid, g_outs) = b
        .emit_gamma(
            ob,
            g_cond,
            &[c0_set],
            &[br_z, br_r],
            std::slice::from_ref(&arr_f),
            sp(),
        )
        .expect("gm");
    let (lg_nid, last_v) = b
        .emit_prim(ob, PrimOp::ArrayGet, &[g_outs[0], hi1], int_f, sp())
        .expect("lg");
    let (lp_nid, col_out) = b
        .emit_prim(ob, PrimOp::ArrayPush, &[p_col, last_v], arr_f, sp())
        .expect("lp");
    OuterGammaParts {
        br_z,
        br_r,
        br_r_param: brps[0],
        in_nid,
        g_nid,
        g_cond_nid,
        lg_nid,
        lp_nid,
        g_out: g_outs[0],
        col_out,
    }
}

fn build_guarded_last_col_fixture() -> GuardedWfFixture {
    let mut intr = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (p_i, p_a) = (ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone()));
    let mut b = ModuleBuilder::new();
    let (fid, root, rps) = b
        .begin_function(
            intr.intern("wf_guarded"),
            &[
                p_a.clone(),
                p_a.clone(),
                p_a.clone(),
                p_i.clone(),
                p_i.clone(),
            ],
            true,
            sp(),
        )
        .expect("fn");
    b.set_entry(fid);
    let (_, c0) = b
        .emit_const(root, ConstVal::Int(Int::from(0)), int_f.clone(), sp())
        .expect("c0");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (ob, ops) = b
        .create_region(RegionKind::ThetaBody, &[p_i, p_a.clone(), p_a.clone(), p_a])
        .expect("ob");
    let (ib, ips, cj_nid, set_nid) = build_inner_j_region(&mut b, c1, ops[1], rps[4]);
    let (_, pi_next) = b
        .emit_prim(ob, PrimOp::Add, &[ops[0], c1], int_f.clone(), sp())
        .expect("in");
    let (ci_nid, ci_v) = b
        .emit_prim(ob, PrimOp::Le, &[pi_next, rps[3]], bool_f, sp())
        .expect("ci");
    let (c0_nid, c0_set) = b
        .emit_prim(
            ob,
            PrimOp::ArraySet,
            &[ops[2], c0, ops[0]],
            arr_f.clone(),
            sp(),
        )
        .expect("c0s");
    let gp = build_outer_gamma_and_last_col(&mut b, ob, ib, (c1, rps[4], c0_set, ops[3]));
    b.set_region_results(ob, &[ci_v, pi_next, gp.g_out, ops[1], gp.col_out])
        .expect("obr");
    let (out_nid, o_outs) = b
        .emit_theta(
            root,
            ob,
            &[c1, rps[0], rps[1], rps[2]],
            &[int_f, arr_f.clone(), arr_f.clone(), arr_f],
            sp(),
        )
        .expect("ot");
    b.set_region_results(root, &[o_outs[1]]).expect("rr");
    GuardedWfFixture {
        base: b.finish(),
        ib,
        ob,
        gp,
        out_nid,
        cj_nid,
        set_nid,
        ci_nid,
        c0_nid,
        c0,
        c1,
        rps,
        ips,
        ops,
    }
}

fn assert_rejected(base: &ZirModule, mutate: impl FnOnce(&mut ZirModule)) {
    let mut mc = base.clone();
    mutate(&mut mc);
    let opt = analyze_module_opts(&mc, &ModuleRcPlan::default(), false);
    assert!(extract_wavefront_2d_families(&mc, &opt).is_empty());
}

fn set_in(m: &mut ZirModule, nid: NodeId, idx: usize, v: ValueId) {
    let s = m.nodes.get(nid).unwrap().inputs.start as usize;
    m.value_pool[s + idx] = v;
}

#[test]
fn extract_guarded_inner_and_gamma_unwrap_short_circuits() {
    let f = build_guarded_last_col_fixture();
    let opt = analyze_module_opts(&f.base, &ModuleRcPlan::default(), false);
    assert_eq!(extract_wavefront_2d_families(&f.base, &opt).len(), 1);

    assert_rejected(&f.base, |m| set_in(m, f.gp.g_cond_nid, 1, f.rps[3]));
    assert_rejected(&f.base, |m| set_in(m, f.gp.in_nid, 1, f.ops[2]));
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.ib).unwrap().results.pop();
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.cj_nid).unwrap().inputs = IdSpan::EMPTY;
    });
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.ib).unwrap().results[0] = f.ips[0];
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.set_nid).unwrap().inputs = IdSpan::EMPTY;
    });
    assert_rejected(&f.base, |m| set_in(m, f.set_nid, 1, f.c1));
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.ib).unwrap().results[2] = f.ips[1];
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.g_nid).unwrap().inputs.len = 1;
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.g_cond_nid).unwrap().inputs = IdSpan::EMPTY;
    });
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.gp.br_z).unwrap().params.clear();
    });
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.gp.br_r).unwrap().params.clear();
    });
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.gp.br_r).unwrap().results[0] = f.gp.br_r_param;
    });
}

#[test]
fn extract_outer_o_ins_oreg_c0_and_needs_last_col_short_circuits() {
    let f = build_guarded_last_col_fixture();
    assert_rejected(&f.base, |m| set_in(m, f.out_nid, 0, f.c0));
    assert_rejected(&f.base, |m| set_in(m, f.out_nid, 1, f.rps[3]));
    assert_rejected(&f.base, |m| set_in(m, f.out_nid, 2, f.rps[3]));
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.ob).unwrap().results.pop();
    });
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.ob).unwrap().results[3] = f.ops[2];
    });
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.ob).unwrap().results[0] = f.ops[0];
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.ci_nid).unwrap().inputs = IdSpan::EMPTY;
    });
    assert_rejected(&f.base, |m| set_in(m, f.gp.g_nid, 1, f.ops[2]));
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.c0_nid).unwrap().inputs = IdSpan::EMPTY;
    });
    assert_rejected(&f.base, |m| set_in(m, f.c0_nid, 0, f.ops[1]));
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.ob).unwrap().results[4] = f.ops[1];
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.lp_nid).unwrap().inputs = IdSpan::EMPTY;
    });
    assert_rejected(&f.base, |m| set_in(m, f.gp.lp_nid, 1, f.ops[0]));
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.lg_nid).unwrap().inputs = IdSpan::EMPTY;
    });
    assert_rejected(&f.base, |m| set_in(m, f.gp.lg_nid, 1, f.rps[3]));
    assert_rejected(&f.base, |m| {
        set_in(m, f.out_nid, 0, f.c0);
        set_in(m, f.gp.in_nid, 0, f.c0);
    });
    assert_rejected(&f.base, |m| {
        set_in(m, f.gp.g_nid, 0, f.ops[0]);
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.lp_nid).unwrap().kind = zed_zir::NodeKind::Prim(zed_zir::PrimOp::Add);
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.ci_nid).unwrap().kind = zed_zir::NodeKind::Prim(zed_zir::PrimOp::Add);
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.c0_nid).unwrap().kind = zed_zir::NodeKind::Prim(zed_zir::PrimOp::Add);
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.lg_nid).unwrap().kind = zed_zir::NodeKind::Prim(zed_zir::PrimOp::Add);
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.g_cond_nid).unwrap().kind =
            zed_zir::NodeKind::Prim(zed_zir::PrimOp::Add);
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.out_nid).unwrap().inputs = IdSpan {
            start: 9999,
            len: 2,
        };
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.out_nid).unwrap().outputs = IdSpan {
            start: 9999,
            len: 2,
        };
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.out_nid).unwrap().kind = zed_zir::NodeKind::Theta {
            body: zed_zir::RegionId(9999),
        };
    });
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.ob).unwrap().results[4] = zed_zir::ValueId(99999);
    });
    assert_rejected(&f.base, |m| {
        set_in(m, f.c0_nid, 2, zed_zir::ValueId(99999));
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.in_nid).unwrap().inputs = IdSpan {
            start: 9999,
            len: 2,
        };
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.in_nid).unwrap().kind = zed_zir::NodeKind::Theta {
            body: zed_zir::RegionId(9999),
        };
    });
    assert_rejected(&f.base, |m| {
        m.nodes.get_mut(f.gp.g_nid).unwrap().inputs = IdSpan {
            start: 9999,
            len: 2,
        };
    });
    assert_rejected(&f.base, |m| {
        m.regions.get_mut(f.gp.br_r).unwrap().results[0] = zed_zir::ValueId(99999);
    });
    assert_rejected(&f.base, |m| {
        let br_span = match m.nodes.get(f.gp.g_nid).unwrap().kind {
            zed_zir::NodeKind::Gamma { branches } => branches,
            _ => unreachable!(),
        };
        m.region_pool[br_span.start as usize] = zed_zir::RegionId(9999);
    });
    assert_rejected(&f.base, |m| {
        let br_span = match m.nodes.get(f.gp.g_nid).unwrap().kind {
            zed_zir::NodeKind::Gamma { branches } => branches,
            _ => unreachable!(),
        };
        m.region_pool[br_span.start as usize + 1] = zed_zir::RegionId(9999);
    });
    let mut m_dup = f.base.clone();
    let bad_nid = zed_zir::NodeId(m_dup.nodes.len() as u32);
    let mut bad_node = *m_dup.nodes.get(f.gp.in_nid).unwrap();
    bad_node.kind = zed_zir::NodeKind::Theta {
        body: zed_zir::RegionId(9999),
    };
    m_dup.nodes.push(bad_node);
    m_dup.regions.get_mut(f.ob).unwrap().nodes.push(f.gp.g_nid);
    m_dup
        .regions
        .get_mut(f.ob)
        .unwrap()
        .nodes
        .push(zed_zir::NodeId(9999));
    m_dup.regions.get_mut(f.ob).unwrap().nodes.push(bad_nid);
    let opt = analyze_module_opts(&m_dup, &ModuleRcPlan::default(), false);
    assert!(!extract_wavefront_2d_families(&m_dup, &opt).is_empty());
}
