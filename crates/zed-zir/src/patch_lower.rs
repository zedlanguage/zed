//! Strictly iterative `O(E)` RVSDG lowering for validated [`PatchPlan`] and
//! [`SplicePlan`] descriptors (`design/03-04 §4.5`, `design/04-01:198-199`).
//!
//! Emits faithful `Gamma`/`Theta`-structured RVSDG regions preserving sticky
//! failure atoms (`PrimOp::IsAnyAtom`), exact atomic-wave `RankArray` and `Seq`
//! `splice` ordering, distinct `EmitFailureAtom(id)` symbols, and static guard
//! elision when domain-pruned; verifies [`validate_module`], [`plan_module_rc`],
//! [`apply_alias_facts`], and [`verify_rc_balance`].

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{CostHint, EdgeFact, Purity, ZirType};
use crate::hash::alpha_hash_module;
use crate::ir::{ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId, ZirModule};
use crate::patch::{
    PatchEditKind, PatchEditSpec, PatchOpKind, PatchPlan, PatchTargetKind, PatchUpdateOp,
    SplicePlan,
};
use crate::patch_hash::compute_patch_lowered_digest;
use crate::patch_lower_map::lower_map_patch;
use crate::patch_lower_rank::{lower_rank_patch, lower_rank_splice};
use crate::patch_lower_seq::{lower_seq_patch, lower_seq_splice};
use crate::patch_validate::{PatchPlanError, validate_patch_plan, validate_splice_plan};
use crate::rc_insert::{ModuleRcPlan, apply_alias_facts, plan_module_rc};
use crate::rc_verify::verify_rc_balance;
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact};
use crate::validate::validate_module;

/// Interned failure and internal sentinel atoms threaded through patch lowering.
pub(crate) struct LowerAtoms {
    pub(crate) exists: SymId,
    pub(crate) missing: SymId,
    pub(crate) oob: SymId,
    pub(crate) deleted_sentinel: SymId,
    pub(crate) custom: BTreeMap<u32, SymId>,
}

impl LowerAtoms {
    pub(crate) fn intern_custom(&mut self, id: u32, interner: &mut Interner) -> SymId {
        *self
            .custom
            .entry(id)
            .or_insert_with(|| interner.intern(&format!("patch_fail_{id}")))
    }
}

/// Complete lowered and RC-verified RVSDG bundle for a [`PatchPlan`] or [`SplicePlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchLoweredIr {
    /// Original validated `PatchPlan`.
    pub plan: PatchPlan,
    /// Emitted driver function executing the structured `patch`/`splice`.
    pub driver_fn: FuncId,
    /// Interned `#exists` failure atom symbol.
    pub exists_atom: SymId,
    /// Interned `#missing` failure atom symbol.
    pub missing_atom: SymId,
    /// Interned `#outOfBounds` failure atom symbol.
    pub oob_atom: SymId,
    /// Sorted `(atom_id, SymId)` table for distinct `PatchUpdateOp::EmitFailureAtom(id)` values.
    pub custom_atoms: Vec<(u32, SymId)>,
    /// Verified static Perceus RC plan (`verify_rc_balance == Ok(())`).
    pub rc_plan: ModuleRcPlan,
    /// Framed BLAKE3-256 digest over `(plan.digest, driver_fn, alpha_hash_module)`.
    pub digest: Digest,
}

impl PatchLoweredIr {
    /// Returns `true` iff both `plan` and `digest` match recomputed α-invariant hashes.
    #[must_use]
    pub fn verify_digest(&self, module: &ZirModule, interner: &Interner) -> bool {
        self.plan.verify_digest(interner)
            && alpha_hash_module(module, interner).is_ok_and(|h| {
                self.digest == compute_patch_lowered_digest(self.plan.digest, self.driver_fn, h)
            })
    }
}

/// Validates `plan`, verifies its α-invariant digest, appends an `O(E)`
/// structured RVSDG driver into `module`, and verifies ZIR structural validity
/// plus Perceus RC balance (`0` leaks).
pub fn lower_patch_plan_to_zir(
    module: &mut ZirModule,
    plan: &PatchPlan,
    interner: &mut Interner,
) -> Result<PatchLoweredIr, PatchPlanError> {
    validate_patch_plan(plan)?;
    if !plan.verify_digest(interner) {
        return Err(PatchPlanError::DigestMismatch);
    }
    let mut atoms = LowerAtoms {
        exists: interner.intern("exists"),
        missing: interner.intern("missing"),
        oob: interner.intern("outOfBounds"),
        deleted_sentinel: interner.intern("__zed_patch_deleted"),
        custom: BTreeMap::new(),
    };
    let driver_fn = {
        let mut app = ZirAppender::new(module);
        let fid = build_patch_driver(&mut app, plan, &mut atoms, interner);
        app.take_err()?;
        fid
    };
    if module.entry.is_none() {
        module.entry = Some(driver_fn);
    }
    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    apply_alias_facts(module, &rc_plan);
    verify_rc_balance(module, &rc_plan)?;
    let mod_hash = alpha_hash_module(module, interner)?;
    let digest = compute_patch_lowered_digest(plan.digest, driver_fn, mod_hash);
    Ok(PatchLoweredIr {
        plan: plan.clone(),
        driver_fn,
        exists_atom: atoms.exists,
        missing_atom: atoms.missing,
        oob_atom: atoms.oob,
        custom_atoms: atoms.custom.into_iter().collect(),
        rc_plan,
        digest,
    })
}

/// Validates and lowers a [`SplicePlan`] into `module`.
pub fn lower_splice_plan_to_zir(
    module: &mut ZirModule,
    plan: &SplicePlan,
    interner: &mut Interner,
) -> Result<PatchLoweredIr, PatchPlanError> {
    validate_splice_plan(plan)?;
    lower_patch_plan_to_zir(module, &plan.inner, interner)
}

fn build_patch_driver(
    a: &mut ZirAppender<'_>,
    plan: &PatchPlan,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
) -> FuncId {
    let fn_name = interner.intern(match plan.op_kind {
        PatchOpKind::Patch => "__zed_patch_driver",
        PatchOpKind::Splice => "__zed_splice_driver",
    });
    let coll_ty = collection_type(plan, atoms);
    let coll_fact = pure_fact(coll_ty.clone(), CostHint::Linear);
    let out_fact = result_fact(plan, &coll_ty, atoms);
    let target_sym = interner.intern("target");
    let (fid, body, pvals) = a.begin_function(
        fn_name,
        &[ParamSpec::named(target_sym, coll_fact.clone())],
        true,
        plan.span,
    );
    let res = match (plan.op_kind, plan.target_kind) {
        (PatchOpKind::Patch, PatchTargetKind::Map | PatchTargetKind::FunctionOverride) => {
            lower_map_patch(a, body, pvals[0], plan, &coll_fact, atoms, interner)
        }
        (PatchOpKind::Patch, PatchTargetKind::RankArray) => lower_rank_patch(
            a, body, pvals[0], plan, &coll_fact, &out_fact, atoms, interner,
        ),
        (PatchOpKind::Patch, PatchTargetKind::Seq) => {
            lower_seq_patch(a, body, pvals[0], plan, &coll_fact, atoms, interner)
        }
        (PatchOpKind::Splice, PatchTargetKind::RankArray) => lower_rank_splice(
            a, body, pvals[0], plan, &coll_fact, &out_fact, atoms, interner,
        ),
        (PatchOpKind::Splice, PatchTargetKind::Seq) => lower_seq_splice(
            a, body, pvals[0], plan, &coll_fact, &out_fact, atoms, interner,
        ),
        _ => pvals[0],
    };
    a.set_region_results(body, &[res]);
    fid
}

#[expect(
    clippy::too_many_arguments,
    reason = "update op emitter threads appender, region, value, op, fact, atoms, interner, and span"
)]
pub(crate) fn emit_update_op(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    old_v: ValueId,
    op: PatchUpdateOp,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> ValueId {
    match op {
        PatchUpdateOp::Identity => old_v,
        PatchUpdateOp::AddConst(d) => {
            let dv = a.emit_int(reg, d, span);
            a.emit_prim(reg, PrimOp::Add, &[old_v, dv], val_fact.clone(), span)
        }
        PatchUpdateOp::MulConst(m) => {
            let mv = a.emit_int(reg, m, span);
            a.emit_prim(reg, PrimOp::Mul, &[old_v, mv], val_fact.clone(), span)
        }
        PatchUpdateOp::EmitFailureAtom(id) => {
            let sym = atoms.intern_custom(id, interner);
            a.emit_const(reg, ConstVal::Atom(sym), atom_fact(sym), span)
        }
    }
}

/// Folds a slice of entry edits (`Set`/`Delete`/`Update`) over `(present, val)`
/// in `EditRank` order while preserving sticky loose failure atoms via `IsAnyAtom`.
#[expect(
    clippy::too_many_arguments,
    reason = "slot folder threads appender, region, presence/val pair, edits, fact, atoms, interner, and span"
)]
pub(crate) fn fold_slot_edits_zir(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    mut present: ValueId,
    mut val: ValueId,
    edits: &[PatchEditSpec],
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> (ValueId, ValueId) {
    for edit in edits {
        match edit.kind {
            PatchEditKind::Set => {
                present = a.emit_const(reg, ConstVal::Bool(true), pure_bool_fact(), span);
                val = a.emit_int(reg, edit.value.unwrap_or(0), span);
            }
            PatchEditKind::Delete => {
                (present, val) =
                    fold_slot_delete(a, reg, present, val, val_fact, atoms.missing, span);
            }
            PatchEditKind::Update => {
                let op = edit.update_op.unwrap_or(PatchUpdateOp::Identity);
                (present, val) =
                    fold_slot_update(a, reg, present, val, op, val_fact, atoms, interner, span);
            }
            PatchEditKind::Insert => {}
        }
    }
    (present, val)
}

fn fold_slot_delete(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    present: ValueId,
    val: ValueId,
    val_fact: &EdgeFact,
    missing: SymId,
    span: Span,
) -> (ValueId, ValueId) {
    let out_facts = [pure_bool_fact(), val_fact.clone()];
    let specs = [ParamSpec::new(val_fact.clone())];
    let (br_abs, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let t = a.emit_const(br_abs, ConstVal::Bool(true), pure_bool_fact(), span);
    let m = a.emit_const(br_abs, ConstVal::Atom(missing), atom_fact(missing), span);
    a.set_region_results(br_abs, &[t, m]);

    let (br_pres, pp) = a.create_region(RegionKind::GammaBranch, &specs);
    let is_atom = a.emit_prim(br_pres, PrimOp::IsAnyAtom, &[pp[0]], pure_bool_fact(), span);
    let (br_ok, po) = a.create_region(RegionKind::GammaBranch, &specs);
    let f = a.emit_const(br_ok, ConstVal::Bool(false), pure_bool_fact(), span);
    a.set_region_results(br_ok, &[f, po[0]]);
    let (br_st, ps) = a.create_region(RegionKind::GammaBranch, &specs);
    let t2 = a.emit_const(br_st, ConstVal::Bool(true), pure_bool_fact(), span);
    a.set_region_results(br_st, &[t2, ps[0]]);
    let inner = a.emit_gamma(
        br_pres,
        is_atom,
        &[pp[0]],
        &[br_ok, br_st],
        &out_facts,
        span,
    );
    a.set_region_results(br_pres, &inner);

    let outs = a.emit_gamma(reg, present, &[val], &[br_abs, br_pres], &out_facts, span);
    (outs[0], outs[1])
}

#[expect(
    clippy::too_many_arguments,
    reason = "slot update helper threads appender, region, presence/val pair, op, fact, atoms, interner, and span"
)]
fn fold_slot_update(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    present: ValueId,
    val: ValueId,
    op: PatchUpdateOp,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> (ValueId, ValueId) {
    let out_facts = [pure_bool_fact(), val_fact.clone()];
    let specs = [ParamSpec::new(val_fact.clone())];
    let (br_abs, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let t = a.emit_const(br_abs, ConstVal::Bool(true), pure_bool_fact(), span);
    let m = a.emit_const(
        br_abs,
        ConstVal::Atom(atoms.missing),
        atom_fact(atoms.missing),
        span,
    );
    a.set_region_results(br_abs, &[t, m]);

    let (br_pres, pp) = a.create_region(RegionKind::GammaBranch, &specs);
    let is_atom = a.emit_prim(br_pres, PrimOp::IsAnyAtom, &[pp[0]], pure_bool_fact(), span);
    let (br_ok, po) = a.create_region(RegionKind::GammaBranch, &specs);
    let t1 = a.emit_const(br_ok, ConstVal::Bool(true), pure_bool_fact(), span);
    let nv = emit_update_op(a, br_ok, po[0], op, val_fact, atoms, interner, span);
    a.set_region_results(br_ok, &[t1, nv]);
    let (br_st, ps) = a.create_region(RegionKind::GammaBranch, &specs);
    let t2 = a.emit_const(br_st, ConstVal::Bool(true), pure_bool_fact(), span);
    a.set_region_results(br_st, &[t2, ps[0]]);
    let inner = a.emit_gamma(
        br_pres,
        is_atom,
        &[pp[0]],
        &[br_ok, br_st],
        &out_facts,
        span,
    );
    a.set_region_results(br_pres, &inner);

    let outs = a.emit_gamma(reg, present, &[val], &[br_abs, br_pres], &out_facts, span);
    (outs[0], outs[1])
}

pub(crate) fn elem_val_fact(plan: &PatchPlan, atoms: &LowerAtoms) -> EdgeFact {
    let mut members = vec![plan.val_ty.clone()];
    if plan.domain_prune.may_emit_exists {
        members.push(ZirType::Atom(Some(atoms.exists)));
    }
    if plan.domain_prune.may_emit_missing {
        members.push(ZirType::Atom(Some(atoms.missing)));
    }
    let ty = if members.len() == 1 {
        plan.val_ty.clone()
    } else {
        ZirType::Union(members)
    };
    pure_fact(ty, CostHint::Constant(1))
}

pub(crate) fn collection_type(plan: &PatchPlan, atoms: &LowerAtoms) -> ZirType {
    let elem = elem_val_fact(plan, atoms).ty;
    match plan.target_kind {
        PatchTargetKind::Map | PatchTargetKind::FunctionOverride => {
            ZirType::Map(Box::new(plan.key_ty.clone()), Box::new(elem))
        }
        PatchTargetKind::RankArray => ZirType::Array(Box::new(elem)),
        PatchTargetKind::Seq => {
            ZirType::Array(Box::new(ZirType::Tuple(vec![plan.key_ty.clone(), elem])))
        }
    }
}

pub(crate) fn result_fact(plan: &PatchPlan, coll_ty: &ZirType, atoms: &LowerAtoms) -> EdgeFact {
    let mut members = vec![coll_ty.clone()];
    if plan.domain_prune.may_emit_oob {
        members.push(ZirType::Atom(Some(atoms.oob)));
    }
    if plan.op_kind == PatchOpKind::Splice
        && plan.target_kind == PatchTargetKind::Seq
        && plan.domain_prune.may_emit_missing
    {
        members.push(ZirType::Atom(Some(atoms.missing)));
    }
    let ty = if members.len() == 1 {
        coll_ty.clone()
    } else {
        ZirType::Union(members)
    };
    pure_fact(ty, CostHint::Linear)
}

pub(crate) fn pure_fact(ty: ZirType, cost: CostHint) -> EdgeFact {
    EdgeFact::typed(ty)
        .with_purity(Purity::Pure)
        .with_cost(cost)
}

pub(crate) fn select_value_or_deleted(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    present: ValueId,
    val: ValueId,
    deleted_sentinel: SymId,
    val_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let specs = [ParamSpec::new(val_fact.clone())];
    let (br_del, _) = a.create_region(RegionKind::GammaBranch, &specs);
    let del_v = a.emit_const(
        br_del,
        ConstVal::Atom(deleted_sentinel),
        atom_fact(deleted_sentinel),
        span,
    );
    a.set_region_results(br_del, &[del_v]);
    let (br_keep, pk) = a.create_region(RegionKind::GammaBranch, &specs);
    a.set_region_results(br_keep, &[pk[0]]);
    a.emit_gamma(
        reg,
        present,
        &[val],
        &[br_del, br_keep],
        std::slice::from_ref(val_fact),
        span,
    )
    .first()
    .copied()
    .unwrap_or(val)
}

pub(crate) fn seq_pair_fact(plan: &PatchPlan, val_fact: &EdgeFact) -> EdgeFact {
    pure_fact(
        ZirType::Tuple(vec![plan.key_ty.clone(), val_fact.ty.clone()]),
        CostHint::Constant(1),
    )
}

pub(crate) fn seq_index_fact(plan: &PatchPlan) -> EdgeFact {
    pure_fact(
        ZirType::Map(Box::new(plan.key_ty.clone()), Box::new(ZirType::Int)),
        CostHint::Linear,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "Seq entry rank-update helper threads appender, region, entries, rank, key, ops, facts, atoms, interner, and span"
)]
pub(crate) fn emit_seq_entry_update_at_rank(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    cur_entries: ValueId,
    rank: ValueId,
    key_v: ValueId,
    ops: &[PatchEditSpec],
    coll_fact: &EdgeFact,
    pair_fact: &EdgeFact,
    val_fact: &EdgeFact,
    atoms: &mut LowerAtoms,
    interner: &mut Interner,
    span: Span,
) -> ValueId {
    let old_pair = a.emit_prim(
        reg,
        PrimOp::ArrayGet,
        &[cur_entries, rank],
        pair_fact.clone(),
        span,
    );
    let old_v = a.emit_prim(
        reg,
        PrimOp::TupleGet(1),
        &[old_pair],
        val_fact.clone(),
        span,
    );
    let init_t = a.emit_const(reg, ConstVal::Bool(true), pure_bool_fact(), span);
    let (fp, fv) = fold_slot_edits_zir(a, reg, init_t, old_v, ops, val_fact, atoms, interner, span);
    let next_v = select_value_or_deleted(a, reg, fp, fv, atoms.deleted_sentinel, val_fact, span);
    let new_pair = a.emit_prim(
        reg,
        PrimOp::TupleMake,
        &[key_v, next_v],
        pair_fact.clone(),
        span,
    );
    a.emit_prim(
        reg,
        PrimOp::ArraySet,
        &[cur_entries, rank, new_pair],
        coll_fact.clone(),
        span,
    )
}
