//! `ElseHandle` cloning and eligibility helpers for [`crate::inline_small`] (`Wave O18`).
//!
//! Enables inlining small pure wrapper helpers such as `get_f(xs, i) = xs[i] else #outOfBounds -> 0.0`
//! and `get_i(xs, i) = xs[i] else #outOfBounds -> 0` directly into hot `Theta` loops so downstream
//! `ElseHandle(ArrayGet)` fusion and flat-array LICM fire across record-field array accesses.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{ElseArm, IdSpan, NodeKind, Region, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::inline_small_clone::{alloc_value_pub, clone_region_nodes};

/// Pushes all child regions of an `ElseHandle` onto `work` during callee classification.
pub(crate) fn push_else_handle_regions(
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    work: &mut Vec<RegionId>,
) {
    work.push(body);
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        work.push(arm.handler);
    }
    if let Some(d) = default_arm {
        work.push(d);
    }
}

fn clone_sub_region(
    module: &mut ZirModule,
    src_rid: RegionId,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> Option<RegionId> {
    let (kind, src_params) = {
        let r = module.regions.get(src_rid)?;
        (r.kind, r.params.clone())
    };
    let new_rid = module.regions.push(Region {
        kind,
        params: Vec::with_capacity(src_params.len()),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let mut local_map = outer_map.clone();
    let mut new_params = Vec::with_capacity(src_params.len());
    for (idx, old_p) in src_params.into_iter().enumerate() {
        let fact = module.edge_fact(old_p).cloned().unwrap_or_default();
        let name = module.values.get(old_p).and_then(|d| d.name);
        let fresh = alloc_value_pub(
            module,
            new_rid,
            ValueOrigin::RegionParam {
                region: new_rid,
                index: idx as u32,
            },
            name,
            fact,
        );
        local_map.insert(old_p, fresh);
        new_params.push(fresh);
    }
    let (nodes, results) =
        clone_region_nodes(module, src_rid, new_rid, false, &[], &mut local_map)?;
    if let Some(r) = module.regions.get_mut(new_rid) {
        r.params = new_params;
        r.nodes = nodes;
        r.results = results;
    }
    Some(new_rid)
}

/// Deep-clones a `NodeKind::ElseHandle` (`body`, `arms`, and optional `default_arm`)
/// into fresh regions under `outer_map`.
pub(crate) fn clone_else_handle(
    module: &mut ZirModule,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> Option<NodeKind> {
    let new_body = clone_sub_region(module, body, outer_map)?;
    let src_arms: Vec<ElseArm> = module.else_arms(arms).unwrap_or(&[]).to_vec();
    let mut new_arms = Vec::with_capacity(src_arms.len());
    for arm in src_arms {
        let new_handler = clone_sub_region(module, arm.handler, outer_map)?;
        new_arms.push(ElseArm {
            atom: arm.atom,
            handler: new_handler,
        });
    }
    let start = module.else_arm_pool.len() as u32;
    module.else_arm_pool.extend_from_slice(&new_arms);
    let new_default = match default_arm {
        Some(dr) => Some(clone_sub_region(module, dr, outer_map)?),
        None => None,
    };
    Some(NodeKind::ElseHandle {
        body: new_body,
        arms: IdSpan::new(start, new_arms.len() as u32),
        default_arm: new_default,
    })
}

/// Builds the mask of special functions (memoized, intrinsics, FFI, linalg, AD, tier variants)
/// that must not be inlined.
pub(crate) fn build_special_func_mask(module: &ZirModule) -> Vec<bool> {
    let n = module.funcs.len();
    let mut special = vec![false; n];
    let mut mark = |fid: zed_zir::FuncId| {
        if zed_ds::Id::index(fid) < n {
            special[zed_ds::Id::index(fid)] = true;
        }
    };
    for &fid in &module.memoized_funcs {
        mark(fid);
    }
    for tag in &module.intrinsics {
        mark(tag.func);
    }
    for exp in &module.c_exports {
        mark(exp.func);
    }
    for imp in &module.foreign_imports {
        mark(imp.func);
    }
    for tag in &module.linalg_tags {
        mark(tag.func);
    }
    for site in &module.ad_sites {
        mark(site.func);
    }
    for tv in &module.tier_variants {
        mark(tv.base_func);
        mark(tv.variant_func);
    }
    special
}

pub(crate) struct ThetaCommit<'a> {
    pub(crate) parent_rid: RegionId,
    pub(crate) theta_nid: zed_zir::NodeId,
    pub(crate) body_rid: RegionId,
    pub(crate) new_ins: &'a [ValueId],
    pub(crate) new_outs: &'a [ValueId],
    pub(crate) new_params: Vec<ValueId>,
    pub(crate) new_results: Vec<ValueId>,
    pub(crate) pre_nodes: &'a [zed_zir::NodeId],
    pub(crate) post_nodes: &'a [zed_zir::NodeId],
    pub(crate) proj_map: &'a FastHashMap<ValueId, ValueId>,
    pub(crate) dead_nodes: &'a [zed_zir::NodeId],
}

pub(crate) fn emit_sroa_node(
    module: &mut ZirModule,
    region: RegionId,
    kind: NodeKind,
    inputs: &[ValueId],
    out_fact: zed_zir::EdgeFact,
    span: zed_span::Span,
) -> (zed_zir::NodeId, ValueId) {
    let nid = zed_zir::NodeId(u32::try_from(module.nodes.len()).unwrap_or(u32::MAX));
    let in_span = crate::wave_o8_util::push_value_pool(module, inputs);
    let ov = crate::wave_o8_util::alloc_value(
        module,
        region,
        zed_zir::ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        out_fact,
    );
    let out_span = crate::wave_o8_util::push_value_pool(module, &[ov]);
    let pushed = module.nodes.push(zed_zir::Node {
        region,
        kind,
        inputs: in_span,
        outputs: out_span,
    });
    module.node_spans.push(span);
    (pushed, ov)
}

pub(crate) fn emit_theta_recon(
    module: &mut ZirModule,
    parent_rid: RegionId,
    shape: &crate::loop_record_sroa::AggShape,
    slot_exits: Vec<ValueId>,
    old_out: ValueId,
    span: zed_span::Span,
    post_nodes: &mut Vec<zed_zir::NodeId>,
) {
    use crate::loop_record_sroa::AggShape;
    let (rkind, args) = match shape {
        AggShape::Tuple(_) => (NodeKind::Prim(zed_zir::PrimOp::TupleMake), slot_exits),
        AggShape::Record(ks) => {
            let mut a = Vec::with_capacity(ks.len() * 2);
            for (&sym, ev) in ks.iter().zip(slot_exits) {
                let cid = module.consts.push(zed_zir::ConstVal::Atom(sym));
                let (kn, kv) = emit_sroa_node(
                    module,
                    parent_rid,
                    NodeKind::Const(cid),
                    &[],
                    zed_zir::EdgeFact::typed(zed_zir::ZirType::Atom(Some(sym))),
                    span,
                );
                post_nodes.push(kn);
                a.extend([kv, ev]);
            }
            (NodeKind::Prim(zed_zir::PrimOp::RecordMake), a)
        }
    };
    let in_sp = crate::wave_o8_util::push_value_pool(module, &args);
    let out_sp = crate::wave_o8_util::push_value_pool(module, &[old_out]);
    let rnid = module.nodes.push(zed_zir::Node {
        region: parent_rid,
        kind: rkind,
        inputs: in_sp,
        outputs: out_sp,
    });
    module.node_spans.push(span);
    if let Some(d) = module.values.get_mut(old_out) {
        (d.region, d.origin) = (
            parent_rid,
            zed_zir::ValueOrigin::NodeOutput {
                node: rnid,
                index: 0,
            },
        );
    }
    post_nodes.push(rnid);
}

pub(crate) fn commit_theta_sroa(
    module: &mut ZirModule,
    c: ThetaCommit<'_>,
    unit_cid: &mut Option<zed_zir::ConstId>,
) {
    for (i, &v) in c.new_params.iter().enumerate() {
        if let Some(d) = module.values.get_mut(v) {
            d.origin = zed_zir::ValueOrigin::RegionParam {
                region: c.body_rid,
                index: i as u32,
            };
        }
    }
    for (i, &v) in c.new_outs.iter().enumerate() {
        if let Some(d) = module.values.get_mut(v) {
            d.origin = zed_zir::ValueOrigin::NodeOutput {
                node: c.theta_nid,
                index: i as u32,
            };
        }
    }
    let in_sp = crate::wave_o8_util::push_value_pool(module, c.new_ins);
    let out_sp = crate::wave_o8_util::push_value_pool(module, c.new_outs);
    if let Some(tn) = module.nodes.get_mut(c.theta_nid) {
        (tn.inputs, tn.outputs) = (in_sp, out_sp);
    }
    if let Some(br) = module.regions.get_mut(c.body_rid) {
        br.params = c.new_params;
        br.results = c
            .new_results
            .into_iter()
            .map(|v| c.proj_map.get(&v).copied().unwrap_or(v))
            .collect();
    }
    if !c.proj_map.is_empty() {
        crate::wave_o8_util::rewrite_uses_map_in_region_tree(module, c.body_rid, c.proj_map);
    }
    let cid = *unit_cid.get_or_insert_with(|| module.consts.push(zed_zir::ConstVal::Unit));
    for &nid in c.dead_nodes {
        crate::loop_record_sroa::neutralize_dead_node(module, nid, cid);
    }
    if let Some(pr) = module.regions.get_mut(c.parent_rid) {
        let mut rebuilt =
            Vec::with_capacity(pr.nodes.len() + c.pre_nodes.len() + c.post_nodes.len());
        for &nid in &pr.nodes {
            if nid == c.theta_nid {
                rebuilt.extend_from_slice(c.pre_nodes);
                rebuilt.push(c.theta_nid);
                rebuilt.extend_from_slice(c.post_nodes);
            } else {
                rebuilt.push(nid);
            }
        }
        pr.nodes = rebuilt;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, FuncId, ModuleBuilder, TierVariantEntry, ZirAdKind, ZirAdSite,
        ZirCExport, ZirFfiPrim, ZirForeignImport, ZirLinalgOp, ZirLinalgTag, ZirType,
    };

    fn build_two_fn_module() -> (Interner, ZirModule, FuncId, FuncId, RegionId, RegionId) {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let mut mb = ModuleBuilder::new();
        let (f0, r0, _) = mb
            .begin_function(
                interner.intern("f0"),
                &[zed_zir::ParamSpec {
                    name: Some(interner.intern("p")),
                    fact: EdgeFact::typed(ZirType::Int),
                }],
                true,
                sp,
            )
            .expect("f0");
        let (f1, r1, _) = mb
            .begin_function(interner.intern("f1"), &[], false, sp)
            .expect("f1");
        let (_, c1) = mb
            .emit_const(
                r0,
                ConstVal::Int(1.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("c1");
        mb.set_region_results(r0, &[c1]).expect("r0");
        let (_, c2) = mb
            .emit_const(
                r1,
                ConstVal::Int(2.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("c2");
        mb.set_region_results(r1, &[c2]).expect("r1");
        (interner, mb.finish(), f0, f1, r0, r1)
    }

    #[test]
    fn special_func_mask_marks_memo_c_export_ffi_ad_and_tier() {
        let (mut interner, mut zir, f0, f1, _, _) = build_two_fn_module();
        zir.memoized_funcs.push(f0);
        zir.memoized_funcs
            .push(<zed_zir::FuncId as zed_ds::Id>::from_u32(99));
        zir.c_exports.push(ZirCExport {
            func: f0,
            c_symbol: "c_f0".into(),
            zed_name: "f0".into(),
            arena_mode: false,
        });
        zir.foreign_imports.push(ZirForeignImport {
            func: f1,
            library: "m".into(),
            symbol: "ext_f1".into(),
            isolated: false,
            commutes_all: false,
            params: Vec::new(),
            param_consumes: Vec::new(),
            ret: ZirFfiPrim::I64,
            ret_must_consume: false,
            release_symbol: None,
            lost_atom: u32::MAX,
            signal_atom: u32::MAX,
            exit_atom: u32::MAX,
            none_atom: u32::MAX,
            ret_refinement: None,
        });
        zir.ad_sites.push(ZirAdSite {
            func: f0,
            primal_func: f1,
            kind: ZirAdKind::Grad,
            axis: 0,
            use_reals: false,
            kinks_zero: false,
            checkpoints: None,
            steps: None,
            lowered: false,
        });
        zir.linalg_tags.push(ZirLinalgTag {
            func: f1,
            op: ZirLinalgOp::MatmulDense {
                m: None,
                k: None,
                n: None,
                swizzle: None,
            },
            layout: None,
            dim_mismatch_atom: interner.intern("dimensionMismatch"),
            singular_atom: interner.intern("singularMatrix"),
        });
        zir.tier_variants.push(TierVariantEntry {
            base_func: f0,
            tier_idx: 0,
            variant_func: f1,
        });
        assert_eq!(build_special_func_mask(&zir), vec![true, true]);
    }

    #[test]
    fn else_handle_default_arm_push_and_clone() {
        let (mut interner, mut zir, _, _, r0, r1) = build_two_fn_module();
        zir.else_arm_pool.push(ElseArm {
            atom: interner.intern("oob"),
            handler: r1,
        });
        let arm_span = IdSpan::new(0, 1);
        let mut work = Vec::new();
        push_else_handle_regions(&zir, r0, arm_span, Some(r1), &mut work);
        assert_eq!(work, vec![r0, r1, r1]);
        let m0 = FastHashMap::default();
        let c1 = clone_else_handle(&mut zir, r0, arm_span, Some(r1), &m0);
        let c2 = clone_else_handle(&mut zir, r0, arm_span, None, &m0);
        assert!(matches!(
            c1,
            Some(NodeKind::ElseHandle {
                default_arm: Some(_),
                ..
            })
        ));
        assert!(matches!(
            c2,
            Some(NodeKind::ElseHandle {
                default_arm: None,
                ..
            })
        ));
        let bad = RegionId(999);
        assert!(
            clone_else_handle(&mut zir, bad, arm_span, None, &m0).is_none()
                && clone_else_handle(&mut zir, r0, arm_span, Some(bad), &m0).is_none()
        );
    }

    #[test]
    fn theta_sroa_nested_record_tuple() -> Result<(), Box<dyn std::error::Error>> {
        use zed_intern::SymId as S;
        use zed_zir::{
            ConstVal as C, EdgeFact as E, ModuleBuilder as B, ParamSpec as P, PrimOp as O,
            RegionKind as K, ZirType as T,
        };
        let (sp, fi, fb, ka, kb) = (
            zed_span::Span::synthetic(),
            E::typed(T::Int),
            E::typed(T::Bool),
            S(10),
            S(11),
        );
        let tt = T::Tuple(vec![T::Int, T::Int]);
        let (ft, fr, mut mb) = (
            E::typed(tt.clone()),
            E::typed(T::Record(vec![(ka, tt), (kb, T::Int)])),
            B::new(),
        );
        let (_, r, ps) = mb.begin_function(S(1), &[P::new(fr.clone())], true, sp)?;
        let (tb, tp) = mb.create_region(K::ThetaBody, &[P::new(fr.clone())])?;
        let ta = mb
            .emit_prim(tb, O::RecordGet(ka), &[tp[0]], ft.clone(), sp)?
            .1;
        let t0 = mb.emit_prim(tb, O::TupleGet(0), &[ta], fi.clone(), sp)?.1;
        let t1 = mb.emit_prim(tb, O::TupleGet(1), &[ta], fi.clone(), sp)?.1;
        let vb = mb.emit_prim(tb, O::RecordGet(kb), &[tp[0]], fi, sp)?.1;
        let nt = mb.emit_prim(tb, O::TupleMake, &[t1, t0], ft, sp)?.1;
        let cka = mb
            .emit_const(tb, C::Atom(ka), E::typed(T::Atom(Some(ka))), sp)?
            .1;
        let ckb = mb
            .emit_const(tb, C::Atom(kb), E::typed(T::Atom(Some(kb))), sp)?
            .1;
        let nr = mb
            .emit_prim(tb, O::RecordMake, &[cka, nt, ckb, vb], fr.clone(), sp)?
            .1;
        let cond = mb.emit_const(tb, C::Bool(false), fb, sp)?.1;
        mb.set_region_results(tb, &[cond, nr])?;
        let to = mb.emit_theta(r, tb, &[ps[0]], &[fr], sp)?.1;
        mb.set_region_results(r, &to)?;
        let mut m = mb.finish();
        let rep = crate::loop_record_sroa::sroa_loop_records(&mut m)?;
        assert!(
            rep.record_makes_eliminated >= 2
                && m.regions.get(tb).map(|x| x.params.len()) == Some(3)
        );
        assert!(
            crate::inline_leaf::theta_field_facts(
                &m,
                ps[0],
                &crate::loop_record_sroa::AggShape::Tuple(9)
            )
            .is_none()
        );
        Ok(())
    }
}
