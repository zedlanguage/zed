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
        let cloned = clone_else_handle(&mut zir, r0, arm_span, Some(r1), &FastHashMap::default());
        assert!(matches!(
            cloned,
            Some(NodeKind::ElseHandle {
                default_arm: Some(_),
                ..
            })
        ));
        let cloned_none = clone_else_handle(&mut zir, r0, arm_span, None, &FastHashMap::default());
        assert!(matches!(
            cloned_none,
            Some(NodeKind::ElseHandle {
                default_arm: None,
                ..
            })
        ));
        let bad = RegionId(999);
        assert!(
            clone_else_handle(&mut zir, bad, arm_span, None, &FastHashMap::default()).is_none()
        );
        assert!(
            clone_else_handle(&mut zir, r0, arm_span, Some(bad), &FastHashMap::default()).is_none()
        );
    }
}
