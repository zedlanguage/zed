//! Independent `@cryptosafe` per-function isolation and 6-table metadata
//! preservation checks for `zed-verify::law_replay`.
//!
//! Ensures algebraic law certificates can never target nodes inside a
//! `@cryptosafe` function (`module.cryptosafe_funcs`) and can never drop or
//! mutate preserved module side tables (`cryptosafe_funcs`, `memoized_funcs`,
//! `foreign_imports`, `c_exports`, `linalg_tags`, `ad_sites`) across replay.

#![forbid(unsafe_code)]

use zed_hash::FxHashSet;
use zed_zir::{NodeId, RegionId, ZirModule};

use crate::cert::AlgebraLawId;

use super::error::LawReplayError;
use super::purity_cache::for_each_child_region;

/// Builds the set of regions reachable from `module.cryptosafe_funcs` in
/// strictly `O(|cryptosafe_bodies|)` iterative time.
fn collect_cryptosafe_regions(module: &ZirModule) -> FxHashSet<RegionId> {
    let mut regions = FxHashSet::default();
    let mut stack = Vec::with_capacity(module.cryptosafe_funcs.len());
    for &fid in &module.cryptosafe_funcs {
        if let Some(func) = module.funcs.get(fid)
            && regions.insert(func.body)
        {
            stack.push(func.body);
        }
    }
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            for_each_child_region(module, nid, |child| {
                if regions.insert(child) {
                    stack.push(child);
                }
            });
        }
    }
    regions
}

/// Fail-closed guard rejecting any algebraic-law matched node located inside a
/// `@cryptosafe` function. Returns `Ok(())` in `O(1)` with zero allocation when
/// `module.cryptosafe_funcs` is empty.
pub(super) fn reject_cryptosafe_matched(
    module: &ZirModule,
    m_compact: &[u32],
    m_nodes: &[NodeId],
    step_idx: usize,
    law: AlgebraLawId,
) -> Result<(), LawReplayError> {
    if module.cryptosafe_funcs.is_empty() {
        return Ok(());
    }
    let cs_regions = collect_cryptosafe_regions(module);
    for (&compact_id, &nid) in m_compact.iter().zip(m_nodes.iter()) {
        if module
            .nodes
            .get(nid)
            .is_some_and(|node| cs_regions.contains(&node.region))
        {
            return Err(LawReplayError::SideConditionFailed {
                step: step_idx,
                law,
                node: compact_id,
            });
        }
    }
    Ok(())
}

/// Verifies that all 6 module-level side-table metadata lists preserved across
/// compaction (`cryptosafe_funcs`, `memoized_funcs`, `foreign_imports`,
/// `c_exports`, `linalg_tags`, `ad_sites`) are identical between `before` and
/// `after`.
pub(super) fn check_preserved_side_tables(
    before: &ZirModule,
    after: &ZirModule,
    step: usize,
) -> Result<(), LawReplayError> {
    let preserved = before.cryptosafe_funcs == after.cryptosafe_funcs
        && before.memoized_funcs == after.memoized_funcs
        && before.foreign_imports == after.foreign_imports
        && before.c_exports == after.c_exports
        && before.linalg_tags == after.linalg_tags
        && before.ad_sites == after.ad_sites;
    if !preserved {
        return Err(LawReplayError::AfterHashMismatch { step });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
        alpha_hash_module,
    };

    use super::*;
    use crate::cert::{RewriteStep, StepJustification, VerifyCert};
    use crate::law_replay::{LawReplayContext, replay_law_cert, replay_law_step, replay_law_trace};

    fn build_mixed_cs_module(interner: &mut Interner) -> (ZirModule, NodeId, NodeId) {
        let mut b = ModuleBuilder::new();
        let (sp, i_f, b_f) = (
            Span::synthetic(),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
        );
        let (f_cs, r_cs, p_cs) = b
            .begin_function(
                interner.intern("cs_fn"),
                &[ParamSpec::new(i_f.clone())],
                true,
                sp,
            )
            .unwrap();
        let (_, cond) = b.emit_const(r_cs, ConstVal::Bool(true), b_f, sp).unwrap();
        let (br0, bp0) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])
            .unwrap();
        let (n_inner, v_in) = b
            .emit_prim(br0, PrimOp::Add, &[bp0[0], bp0[0]], i_f.clone(), sp)
            .unwrap();
        b.set_region_results(br0, &[v_in]).unwrap();
        let (br1, bp1) = b
            .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])
            .unwrap();
        b.set_region_results(br1, &[bp1[0]]).unwrap();
        let (_, g_out) = b
            .emit_gamma(
                r_cs,
                cond,
                &[p_cs[0]],
                &[br0, br1],
                std::slice::from_ref(&i_f),
                sp,
            )
            .unwrap();
        b.set_region_results(r_cs, &[g_out[0]]).unwrap();

        let (_f_pub, r_pub, p_pub) = b
            .begin_function(
                interner.intern("pub_fn"),
                &[ParamSpec::new(i_f.clone())],
                true,
                sp,
            )
            .unwrap();
        let (n_pub, v_pub) = b
            .emit_prim(r_pub, PrimOp::Add, &[p_pub[0], p_pub[0]], i_f, sp)
            .unwrap();
        b.set_region_results(r_pub, &[v_pub]).unwrap();
        b.set_entry(f_cs);
        let mut m = b.finish();
        m.cryptosafe_funcs.push(f_cs);
        (m, n_inner, n_pub)
    }

    #[test]
    fn reject_cryptosafe_matched_and_check_six_tables_cover_all_branches() {
        let mut interner = Interner::new();
        let (mut m, n_inner, n_pub) = build_mixed_cs_module(&mut interner);

        assert!(
            reject_cryptosafe_matched(&m, &[n_pub.0], &[n_pub], 0, AlgebraLawId::DeadPruning)
                .is_ok()
        );
        let err =
            reject_cryptosafe_matched(&m, &[n_inner.0], &[n_inner], 2, AlgebraLawId::DeadPruning)
                .unwrap_err();
        assert_eq!(
            err,
            LawReplayError::SideConditionFailed {
                step: 2,
                law: AlgebraLawId::DeadPruning,
                node: n_inner.0,
            }
        );

        let mut plain = m.clone();
        plain.cryptosafe_funcs.clear();
        assert!(
            reject_cryptosafe_matched(
                &plain,
                &[n_inner.0],
                &[n_inner],
                0,
                AlgebraLawId::DeadPruning
            )
            .is_ok()
        );
        assert!(check_preserved_side_tables(&m, &m, 0).is_ok());
        assert_eq!(
            check_preserved_side_tables(&m, &plain, 1),
            Err(LawReplayError::AfterHashMismatch { step: 1 })
        );

        let h = alpha_hash_module(&m, &interner).unwrap();
        let step = RewriteStep {
            before: h,
            after: h,
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
            matched: vec![n_inner.0],
        };
        let cert = VerifyCert {
            initial: h,
            final_addr: h,
            steps: vec![step.clone()],
        };
        let ctx = LawReplayContext::strict();
        assert!(matches!(
            replay_law_step(&m, &m, &step, &interner, &ctx),
            Err(LawReplayError::SideConditionFailed { .. })
        ));
        assert!(matches!(
            replay_law_cert(&m, &m, &cert, &interner, &ctx),
            Err(LawReplayError::SideConditionFailed { .. })
        ));
        assert!(matches!(
            replay_law_step(&m, &plain, &step, &interner, &ctx),
            Err(LawReplayError::AfterHashMismatch { step: 0 })
        ));
        let empty_cert = VerifyCert {
            initial: h,
            final_addr: h,
            steps: Vec::new(),
        };
        assert!(matches!(
            replay_law_cert(&m, &plain, &empty_cert, &interner, &ctx),
            Err(LawReplayError::AfterHashMismatch { step: 0 })
        ));
        assert!(matches!(
            replay_law_trace(&m, &[&plain], &cert, &interner, &ctx),
            Err(LawReplayError::AfterHashMismatch { step: 0 })
        ));
        m.cryptosafe_funcs.push(m.cryptosafe_funcs[0]);
        assert!(
            reject_cryptosafe_matched(&m, &[n_pub.0], &[n_pub], 0, AlgebraLawId::DeadPruning)
                .is_ok()
        );
    }
}
