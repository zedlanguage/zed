//! `PreSpecZir` vs [`ResidualZir`] construction, constant `EdgeFact`
//! tightening (`const_to_edge_fact`), and Perceus unboxed-scalar preservation.

use zed_ds::DenseMap;
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleRcPlan, Purity, ValueId,
    ValueRepr, ZirModule, ZirType, alpha_hash_module, apply_alias_facts, plan_module_rc,
    validate_module, verify_rc_balance,
};

use crate::residual_fold::ResidualBudget;
use crate::residual_rewrite::rewrite_residual_module_with_impure;
use crate::tree_shake::{TreeShakeStats, shake_residual_module_default};
use crate::{StageError, StageLimits};

/// Per-value staging classification stored in [`ResidualZir::side_table`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StageTag {
    /// Value remains dynamic at runtime.
    Dynamic,
    /// Value folded deterministically to a compile-time constant.
    StaticConst(ConstVal),
    /// Value belongs to a dead branch pruned before runtime execution.
    Pruned,
}

/// Parallel side-table mapping `PreSpecZir` [`ValueId`]s to [`StageTag`]s.
pub type StageSideTable = DenseMap<ValueId, StageTag>;

/// Specialized residual ZIR artifact paired with its immutable pre-specialization
/// `PreSpecZir` BLAKE3 content hash and staging side-table.
#[derive(Clone, Debug)]
pub struct ResidualZir {
    /// Canonical α-invariant BLAKE3 hash of the unmodified `PreSpecZir` module.
    pub pre_spec_hash: Digest,
    /// Specialized ZIR module with emitted `Const` values and spliced constant branches.
    pub residual_module: ZirModule,
    /// Verified Perceus RC plan for [`Self::residual_module`].
    pub residual_rc_plan: ModuleRcPlan,
    /// Per-`PreSpecZir` [`ValueId`] staging classification table.
    pub side_table: StageSideTable,
    /// Number of value edges folded to compile-time constants.
    pub folded_values: usize,
    /// Number of `Gamma` branch regions pruned statically.
    pub pruned_branches: usize,
    /// Post-specialization interprocedural IR tree-shaking statistics and dense `FuncId` remap.
    pub tree_shake_stats: TreeShakeStats,
}

/// Builds a specialized [`ResidualZir`] from a validated `PreSpecZir` module
/// and settled compile-time function constants under default [`StageLimits`].
pub fn build_residual_zir(
    pre_spec: &ZirModule,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    interner: &Interner,
) -> Result<ResidualZir, StageError> {
    build_residual_zir_with_limits(
        pre_spec,
        settled_fn_consts,
        interner,
        StageLimits::default(),
    )
}

/// Builds a specialized [`ResidualZir`] from a validated `PreSpecZir` module
/// and settled compile-time function constants, strictly governed by `limits`.
///
/// Guarantees:
/// 1. `pre_spec_hash` is computed from the unmodified `pre_spec` module.
/// 2. Pure constant operations and calls emit actual `NodeKind::Const` values
///    and statically decided `Gamma` branches are spliced to their taken arm.
/// 3. `StageTag::Pruned` is attributed strictly by each value's defining region.
/// 4. `residual_module` passes `validate_module`, `plan_module_rc`, and
///    `verify_rc_balance`.
pub fn build_residual_zir_with_limits(
    pre_spec: &ZirModule,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    interner: &Interner,
    limits: StageLimits,
) -> Result<ResidualZir, StageError> {
    build_residual_zir_with_limits_and_impure(pre_spec, settled_fn_consts, &[], interner, limits)
}

/// Builds a compact post-deduplication [`ResidualZir`] and
/// [`crate::spec_dedup::DeduplicatedSpecUnit`] under explicit `limits`.
pub fn build_deduplicated_residual_zir(
    input: &crate::spec_dedup::SpecDedupInput<'_>,
    limits: StageLimits,
    interner: &mut zed_intern::Interner,
) -> Result<(ResidualZir, crate::spec_dedup::DeduplicatedSpecUnit), StageError> {
    crate::spec_dedup::deduplicate_specializations(input, limits, interner)
}

pub(crate) fn build_residual_zir_with_limits_and_impure(
    pre_spec: &ZirModule,
    settled_fn_consts: &FastHashMap<FuncId, ConstVal>,
    extra_impure: &[FuncId],
    interner: &Interner,
    limits: StageLimits,
) -> Result<ResidualZir, StageError> {
    validate_module(pre_spec)?;
    let pre_spec_hash = alpha_hash_module(pre_spec, interner)?;

    let budget = ResidualBudget::new(limits);
    let rewritten = rewrite_residual_module_with_impure(
        pre_spec,
        settled_fn_consts,
        extra_impure,
        interner,
        budget,
    )?;

    let (iv_mod, iv_folded) = crate::interval_set_pe::fold_static_interval_sets(rewritten.module)?;
    let (shaken_mod, rc_plan, tree_shake_stats) = shake_residual_module_default(iv_mod)?;

    Ok(ResidualZir {
        pre_spec_hash,
        residual_module: shaken_mod,
        residual_rc_plan: rc_plan,
        side_table: rewritten.side_table,
        folded_values: rewritten.folded_values.saturating_add(iv_folded),
        pruned_branches: rewritten.pruned_branches,
        tree_shake_stats,
    })
}

pub(crate) fn plan_and_verify_rc(
    module: &mut ZirModule,
) -> Result<ModuleRcPlan, zed_zir::RcPlanError> {
    let rc_plan = plan_module_rc(module)?;
    apply_alias_facts(module, &rc_plan);
    verify_rc_balance(module, &rc_plan)?;
    Ok(rc_plan)
}

/// Builds a tight singleton [`EdgeFact`] (`ValueRepr::UnboxedScalar` for scalars)
/// from a settled compile-time constant.
#[must_use]
pub fn const_to_edge_fact(val: &ConstVal) -> EdgeFact {
    match val {
        ConstVal::Unit => EdgeFact::typed(ZirType::Unit),
        ConstVal::Bool(_) => EdgeFact::typed(ZirType::Bool),
        ConstVal::Int(n) => {
            let mut f = EdgeFact::typed(ZirType::Int);
            f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
                n.clone(),
                n.clone(),
            )));
            f
        }
        ConstVal::Rat(_) => EdgeFact::typed(ZirType::Rat),
        ConstVal::F64(_) => EdgeFact::typed(ZirType::F64),
        ConstVal::F32(_) => EdgeFact::typed(ZirType::F32),
        ConstVal::Str(_) => EdgeFact::typed(ZirType::Str),
        ConstVal::Bytes(b)
            if zed_zir::is_interval_set_spec_bytes(b)
                || zed_zir::is_interval_set_make_marker(b)
                || zed_zir::is_type_test_spec_bytes(b) =>
        {
            EdgeFact::typed(ZirType::Unit)
        }
        ConstVal::Bytes(_) => EdgeFact::typed(ZirType::Bytes),
        ConstVal::Atom(sym) => EdgeFact::typed(ZirType::Atom(Some(*sym))),
    }
}

/// Returns `true` when `fact` qualifies for unboxed scalar representation (zero RC).
#[must_use]
pub fn is_unboxed_scalar_fact(fact: &EdgeFact) -> bool {
    fact.purity == Purity::Pure && fact.value_repr() == ValueRepr::UnboxedScalar
}

/// Builds an [`EdgeFact`] for a folded compile-time constant while preserving
/// boundary representation compatibility with `orig_fact`.
///
/// Pure `ZirType::Int` values folded to `ConstVal::Int` keep their tight
/// `UnboxedScalar` singleton domain (since pure `Int` can never flow into a
/// `HeapRc` parameter); any other narrowing or polarity flip (e.g. a `Mixed`
/// union or `HeapRc` edge folded to an unboxed scalar `#none`) retains
/// `ValueRepr::Mixed` (`ZirType::Unknown`) so downstream `Apply`/`Gamma`/`Theta`
/// boundaries never hit `BoundaryReprMismatch`.
#[must_use]
pub(crate) fn folded_const_edge_fact(val: &ConstVal, orig_fact: Option<&EdgeFact>) -> EdgeFact {
    let mut fact = const_to_edge_fact(val);
    if let Some(orig) = orig_fact
        && orig.value_repr() != fact.value_repr()
        && !(orig.ty == ZirType::Int && matches!(val, ConstVal::Int(_)))
    {
        fact.ty = ZirType::Unknown;
        fact.domain = None;
    }
    fact
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::{CanonF32, CanonF64, Int, Rat};
    use zed_span::Span;
    use zed_zir::{ModuleBuilder, RegionId};

    use super::*;

    #[test]
    fn const_to_edge_fact_and_rc_plan_error_paths_behave_deterministically() {
        let mut interner = Interner::new();
        let sym = interner.intern("ok");
        assert!(is_unboxed_scalar_fact(&const_to_edge_fact(&ConstVal::Unit)));
        assert!(is_unboxed_scalar_fact(&const_to_edge_fact(
            &ConstVal::Bool(true)
        )));
        assert!(is_unboxed_scalar_fact(&const_to_edge_fact(&ConstVal::Int(
            Int::from(7)
        ))));
        assert!(is_unboxed_scalar_fact(&const_to_edge_fact(&ConstVal::F64(
            CanonF64::new(1.5)
        ))));
        let union_orig =
            EdgeFact::typed(ZirType::Union(vec![ZirType::Str, ZirType::Atom(Some(sym))]));
        let folded_union = folded_const_edge_fact(&ConstVal::Atom(sym), Some(&union_orig));
        assert_eq!(folded_union.value_repr(), zed_zir::ValueRepr::Mixed);
        let int_orig = EdgeFact::typed(ZirType::Int);
        let folded_int = folded_const_edge_fact(&ConstVal::Int(Int::from(42)), Some(&int_orig));
        assert_eq!(folded_int.value_repr(), zed_zir::ValueRepr::UnboxedScalar);
        let arr_orig = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
        let folded_arr = folded_const_edge_fact(&ConstVal::Atom(sym), Some(&arr_orig));
        assert_eq!(folded_arr.value_repr(), zed_zir::ValueRepr::Mixed);
        assert!(is_unboxed_scalar_fact(&const_to_edge_fact(&ConstVal::F32(
            CanonF32::new(2.5)
        ))));
        assert!(is_unboxed_scalar_fact(&const_to_edge_fact(
            &ConstVal::Atom(sym)
        )));
        assert!(!is_unboxed_scalar_fact(&const_to_edge_fact(
            &ConstVal::Rat(Rat::one())
        )));
        assert!(!is_unboxed_scalar_fact(&const_to_edge_fact(
            &ConstVal::Str("hi".into())
        )));
        assert!(!is_unboxed_scalar_fact(&const_to_edge_fact(
            &ConstVal::Bytes(vec![1, 2])
        )));

        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b
            .begin_function(sym, &[], true, Span::synthetic())
            .expect("fn");
        let (_, c) = b
            .emit_const(
                body,
                ConstVal::Int(Int::from(1)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("c");
        b.set_region_results(body, &[c]).expect("res");
        let mut ok_mod = b.finish();
        assert!(plan_and_verify_rc(&mut ok_mod).is_ok());

        let mut bad = ok_mod;
        bad.funcs.get_mut(fid).expect("fid").body = RegionId(99);
        assert!(plan_and_verify_rc(&mut bad).is_err());
    }
}
