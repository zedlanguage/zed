//! Unvalidated structural guard coverage tests for [`crate::assoc_tre`].

#![forbid(unsafe_code)]

use zed_num::Rat;
use zed_zir::{ConstVal, NodeKind, PrimOp, Purity, ZirModule, ZirType};

use super::{LinearRecSpec, TestRes, build_linear_rec_module, int_add_spec};
use crate::assoc_tre::{AssocTreConfig, assoc_tre_module_validated};

#[test]
fn covers_monoid_carrier_and_unvalidated_guards() -> TestRes {
    let cfg = AssocTreConfig::release();
    let (m_rat, _) = build_linear_rec_module(&LinearRecSpec {
        ty: ZirType::Rat,
        comb_op: PrimOp::BitXor,
        base_const: ConstVal::Rat(Rat::zero()),
        step_delta: ConstVal::Rat(Rat::one()),
        ..int_add_spec()
    })?;
    assert_eq!(
        assoc_tre_module_validated(&m_rat, &cfg)?
            .stats
            .funcs_lowered,
        0
    );

    let (orig, fid) = build_linear_rec_module(&int_add_spec())?;
    let brs: Vec<_> = orig.regions.iter_enumerated().map(|(id, _)| id).collect();
    let (br1, br2) = (brs[1], brs[2]);
    let body = orig.funcs.get(fid).ok_or("f")?.body;
    let first_nid = orig.regions.get(body).ok_or("b")?.nodes[0];

    type MutFn = Box<dyn FnOnce(&mut ZirModule)>;
    let mutations: Vec<MutFn> = vec![
        Box::new(move |m| {
            if let Some(ov) = m.node_outputs(first_nid).and_then(|o| o.first().copied())
                && let Some(f) = m.edge_facts.get_mut(ov.0 as usize)
            {
                f.purity = Purity::Impure;
            }
        }),
        Box::new(move |m| {
            if let Some(r) = m.regions.get_mut(br1) {
                r.results.clear();
            }
        }),
        Box::new(move |m| {
            if let Some(r) = m.regions.get_mut(br2) {
                r.results.clear();
            }
        }),
        Box::new(move |m| {
            if let Some(&bv) = m.regions.get(br1).and_then(|r| r.results.first())
                && let Some(f) = m.edge_facts.get_mut(bv.0 as usize)
            {
                f.ty = ZirType::Bool;
            }
        }),
        Box::new(move |m| {
            if let Some(f) = m.funcs.get_mut(fid) {
                f.body = zed_zir::RegionId(999);
            }
        }),
        Box::new(move |m| {
            if let Some(r) = m.regions.get_mut(body) {
                r.results[0] = zed_zir::ValueId(9999);
            }
        }),
        Box::new(move |m| {
            if let Some(b0) = m.region_pool.get_mut(0) {
                *b0 = zed_zir::RegionId(999);
            }
        }),
        Box::new(move |m| {
            if let Some(b1) = m.region_pool.get_mut(1) {
                *b1 = zed_zir::RegionId(999);
            }
        }),
        Box::new(move |m| {
            if let Some(&sn) = m.regions.get(br2).and_then(|r| {
                r.nodes.iter().find(|&&n| {
                    matches!(m.nodes.get(n).map(|x| x.kind), Some(NodeKind::Apply { .. }))
                })
            }) && let Some(n) = m.nodes.get_mut(sn)
            {
                n.inputs.len = 0;
            }
        }),
        Box::new(move |m| {
            if let Some(&sn) = m.regions.get(br2).and_then(|r| {
                r.nodes.iter().find(|&&n| {
                    matches!(m.nodes.get(n).map(|x| x.kind), Some(NodeKind::Apply { .. }))
                })
            }) && let Some(n) = m.nodes.get_mut(sn)
            {
                n.outputs.len = 0;
            }
        }),
        Box::new(move |m| {
            if let Some(&sn) = m.regions.get(br2).and_then(|r| {
                r.nodes.iter().find(|&&n| {
                    matches!(m.nodes.get(n).map(|x| x.kind), Some(NodeKind::Apply { .. }))
                })
            }) && let Some(&av) = m.node_inputs(sn).and_then(|i| i.first())
                && let Some(f) = m.edge_facts.get_mut(av.0 as usize)
            {
                f.ty = ZirType::Bool;
            }
        }),
        Box::new(move |m| {
            if let Some(&rv) = m.regions.get(br2).and_then(|r| r.results.first())
                && let Some(zed_zir::ValueOrigin::NodeOutput { node, .. }) =
                    m.values.get(rv).map(|v| v.origin)
                && let Some(n) = m.nodes.get_mut(node)
            {
                n.inputs.len = 1;
            }
        }),
        Box::new(move |m| {
            if let Some(&rv) = m.regions.get(br2).and_then(|r| r.results.first())
                && let Some(zed_zir::ValueOrigin::NodeOutput { node, .. }) =
                    m.values.get(rv).map(|v| v.origin)
                && let Some(&tv) = m.node_inputs(node).and_then(|i| i.first())
                && let Some(f) = m.edge_facts.get_mut(tv.0 as usize)
            {
                f.ty = ZirType::Bool;
            }
        }),
    ];
    for mutate in mutations {
        let mut mc = orig.clone();
        mutate(&mut mc);
        assert_eq!(
            assoc_tre_module_validated(&mc, &cfg)?.stats.funcs_lowered,
            0
        );
    }
    Ok(())
}
