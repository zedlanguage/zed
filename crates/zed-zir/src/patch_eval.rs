//! Deterministic reference parity evaluator for [`PatchPlan`] and [`SplicePlan`]
//! across `Map`, `RankArray`, `Seq`, and lazy `FunctionOverride` targets
//! (`design/03-04 §4.5`).

use std::collections::{BTreeMap, BTreeSet};

use crate::patch::{
    PatchEditKind, PatchEditSpec, PatchOpKind, PatchPlan, PatchTargetKind, PatchUpdateOp,
    SplicePlan,
};
use crate::patch_validate::{PatchPlanError, validate_patch_plan, validate_splice_plan};

/// Canonical `#exists` atom ID matching `zed-rt::PATCH_ATOM_EXISTS`.
pub const PATCH_EVAL_ATOM_EXISTS: u32 = 0x1001;

/// Canonical `#missing` atom ID matching `zed-rt::PATCH_ATOM_MISSING`.
pub const PATCH_EVAL_ATOM_MISSING: u32 = 0x1002;

/// Canonical `#outOfBounds` atom ID matching `zed-rt::PATCH_ATOM_OUT_OF_BOUNDS`.
pub const PATCH_EVAL_ATOM_OOB: u32 = 3;

/// Configurable failure atom IDs for [`eval_patch_plan`] / [`eval_splice_plan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PatchEvalAtoms {
    /// `#exists` atom ID.
    pub exists: u32,
    /// `#missing` atom ID.
    pub missing: u32,
    /// `#outOfBounds` atom ID.
    pub out_of_bounds: u32,
}

impl Default for PatchEvalAtoms {
    #[inline]
    fn default() -> Self {
        Self::canonical()
    }
}

impl PatchEvalAtoms {
    /// Returns canonical atom IDs matching `zed-rt::PatchAtoms::canonical()`.
    #[must_use]
    pub const fn canonical() -> Self {
        Self {
            exists: PATCH_EVAL_ATOM_EXISTS,
            missing: PATCH_EVAL_ATOM_MISSING,
            out_of_bounds: PATCH_EVAL_ATOM_OOB,
        }
    }
}

/// Scalar value or loose failure atom stored in evaluated collections.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PatchEvalVal {
    /// Normal integer value.
    Int(i64),
    /// Loose failure atom carried as data (`#exists`, `#missing`, `#outOfBounds`, or updater atom).
    Atom(u32),
}

/// Runtime input collection for [`eval_patch_plan`] / [`eval_splice_plan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatchEvalInput {
    /// Ordered key-value map (`Map`).
    Map(BTreeMap<i64, PatchEvalVal>),
    /// Dense rank array (`RankArray`).
    RankArray(Vec<PatchEvalVal>),
    /// Origin-keyed sequence (`Seq`): ordered `(origin_key, value)` pairs.
    Seq(Vec<(i64, PatchEvalVal)>),
    /// Base function table (`FunctionOverride`) with optional divergent keys that
    /// MUST NOT be evaluated unless lazily queried without an eager override.
    FunctionOverride {
        /// Base function outputs for non-divergent keys.
        base: BTreeMap<i64, PatchEvalVal>,
        /// Keys whose base evaluation diverges (`eval_at` returns `Err` only if forced).
        divergent_keys: BTreeSet<i64>,
    },
}

/// Persistent override slot produced by evaluating a `FunctionOverride` `PatchPlan`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalFunctionSlot {
    /// Eagerly bound value or loose failure atom (never forces base function).
    Value(PatchEvalVal),
    /// Explicit tombstone (key absent without forcing base function).
    Tombstone,
    /// Deferred ranked edit chain folded lazily against base function upon lookup.
    Deferred(Vec<PatchEditSpec>),
}

/// Persistent evaluated function overlay (`f.patch(delta)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalFunctionOverlay {
    /// Override map keyed by `i64`.
    pub overrides: BTreeMap<i64, EvalFunctionSlot>,
    /// Underlying base map for non-divergent keys.
    pub base: BTreeMap<i64, PatchEvalVal>,
    /// Keys whose base evaluation diverges if forced.
    pub divergent_keys: BTreeSet<i64>,
    /// Atom identifiers used for lazy fold failures.
    pub atoms: PatchEvalAtoms,
}

impl EvalFunctionOverlay {
    /// Evaluates the patched function at `key`, forcing `base(key)` ONLY when
    /// `key` has no eager `Value`/`Tombstone` override.
    pub fn eval_at(&self, key: i64) -> Result<Option<PatchEvalVal>, PatchPlanError> {
        if let Some(slot) = self.overrides.get(&key) {
            return match slot {
                EvalFunctionSlot::Value(v) => Ok(Some(*v)),
                EvalFunctionSlot::Tombstone => Ok(None),
                EvalFunctionSlot::Deferred(chain) => {
                    self.ensure_not_divergent(key)?;
                    let init = EvalFoldSlot::from_opt(self.base.get(&key).copied());
                    Ok(fold_eval_edits(init, chain, self.atoms).into_opt())
                }
            };
        }
        self.ensure_not_divergent(key)?;
        Ok(self.base.get(&key).copied())
    }

    fn ensure_not_divergent(&self, key: i64) -> Result<(), PatchPlanError> {
        if self.divergent_keys.contains(&key) {
            return Err(PatchPlanError::Eval {
                reason: "forced evaluation of divergent base function key",
            });
        }
        Ok(())
    }
}

/// Result returned by [`eval_patch_plan`] and [`eval_splice_plan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatchEvalResult {
    /// Patched keyed map.
    Map(BTreeMap<i64, PatchEvalVal>),
    /// Patched or spliced rank array.
    RankArray(Vec<PatchEvalVal>),
    /// Patched or spliced origin-keyed `Seq`.
    Seq(Vec<(i64, PatchEvalVal)>),
    /// Lazily patched function overlay.
    FunctionOverlay(EvalFunctionOverlay),
    /// Pre-validation rejected out-of-bounds rank index before any edit ran.
    OutOfBounds(u32),
    /// Pre-validation rejected unknown `Seq` origin key before any edit ran.
    MissingOrigin(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EvalFoldSlot {
    Absent,
    Present(i64),
    Failed(u32),
}

impl EvalFoldSlot {
    const fn from_opt(opt: Option<PatchEvalVal>) -> Self {
        match opt {
            Some(PatchEvalVal::Int(v)) => Self::Present(v),
            Some(PatchEvalVal::Atom(id)) => Self::Failed(id),
            None => Self::Absent,
        }
    }

    const fn into_opt(self) -> Option<PatchEvalVal> {
        match self {
            Self::Absent => None,
            Self::Present(v) => Some(PatchEvalVal::Int(v)),
            Self::Failed(id) => Some(PatchEvalVal::Atom(id)),
        }
    }
}

/// Validates and evaluates `plan` against `input` using exact `design/03-04 §4.5` semantics.
pub fn eval_patch_plan(
    plan: &PatchPlan,
    input: &PatchEvalInput,
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    validate_patch_plan(plan)?;
    match (plan.op_kind, plan.target_kind, input) {
        (PatchOpKind::Patch, PatchTargetKind::Map, PatchEvalInput::Map(m)) => {
            Ok(PatchEvalResult::Map(eval_map_patch(m, &plan.edits, atoms)))
        }
        (PatchOpKind::Patch, PatchTargetKind::RankArray, PatchEvalInput::RankArray(xs)) => {
            Ok(eval_rank_patch(xs, &plan.edits, atoms))
        }
        (PatchOpKind::Patch, PatchTargetKind::Seq, PatchEvalInput::Seq(seq)) => {
            eval_seq_patch(seq, &plan.edits, atoms)
        }
        (
            PatchOpKind::Patch,
            PatchTargetKind::FunctionOverride,
            PatchEvalInput::FunctionOverride {
                base,
                divergent_keys,
            },
        ) => Ok(PatchEvalResult::FunctionOverlay(eval_fn_patch(
            base,
            divergent_keys,
            &plan.edits,
            atoms,
        ))),
        (PatchOpKind::Splice, PatchTargetKind::RankArray, PatchEvalInput::RankArray(xs)) => {
            Ok(eval_rank_splice(xs, &plan.edits, atoms))
        }
        (PatchOpKind::Splice, PatchTargetKind::Seq, PatchEvalInput::Seq(seq)) => {
            eval_seq_splice(seq, &plan.edits, atoms)
        }
        _ => Err(PatchPlanError::Eval {
            reason: "input collection kind does not match plan target_kind",
        }),
    }
}

/// Validates and evaluates a [`SplicePlan`] against `input`.
pub fn eval_splice_plan(
    plan: &SplicePlan,
    input: &PatchEvalInput,
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    validate_splice_plan(plan)?;
    eval_patch_plan(&plan.inner, input, atoms)
}

fn next_key_group<'a>(edits: &'a [PatchEditSpec], i: &mut usize) -> (i64, &'a [PatchEditSpec]) {
    let key = edits[*i].key;
    let start = *i;
    while *i < edits.len() && edits[*i].key == key {
        *i += 1;
    }
    (key, &edits[start..*i])
}

fn eval_map_patch(
    base: &BTreeMap<i64, PatchEvalVal>,
    edits: &[PatchEditSpec],
    atoms: PatchEvalAtoms,
) -> BTreeMap<i64, PatchEvalVal> {
    let mut merged: Vec<(i64, PatchEvalVal)> = Vec::with_capacity(base.len() + edits.len());
    let mut base_it = base.iter().peekable();
    let mut i = 0usize;
    while i < edits.len() {
        let (key, group) = next_key_group(edits, &mut i);
        while let Some(&(&bk, &bv)) = base_it.peek() {
            if bk < key {
                merged.push((bk, bv));
                base_it.next();
            } else {
                break;
            }
        }
        let existing = if base_it.peek().is_some_and(|&(&bk, _)| bk == key) {
            base_it.next().map(|(_, &bv)| bv)
        } else {
            None
        };
        if let Some(v) = fold_eval_edits(EvalFoldSlot::from_opt(existing), group, atoms).into_opt()
        {
            merged.push((key, v));
        }
    }
    merged.extend(base_it.map(|(&bk, &bv)| (bk, bv)));
    merged.into_iter().collect()
}

fn eval_rank_patch(
    base: &[PatchEvalVal],
    edits: &[PatchEditSpec],
    atoms: PatchEvalAtoms,
) -> PatchEvalResult {
    let len = base.len() as u64;
    if edits.iter().any(|e| e.key < 0 || (e.key as u64) >= len) {
        return PatchEvalResult::OutOfBounds(atoms.out_of_bounds);
    }
    let mut out = base.to_vec();
    let mut i = 0usize;
    while i < edits.len() {
        let (key, group) = next_key_group(edits, &mut i);
        let idx = key as usize;
        if let Some(v) =
            fold_eval_edits(EvalFoldSlot::from_opt(Some(out[idx])), group, atoms).into_opt()
        {
            out[idx] = v;
        }
    }
    PatchEvalResult::RankArray(out)
}

fn eval_rank_splice(
    base: &[PatchEvalVal],
    edits: &[PatchEditSpec],
    atoms: PatchEvalAtoms,
) -> PatchEvalResult {
    let len = base.len() as u64;
    let oob = edits.iter().any(|e| {
        e.key < 0
            || (e.key as u64) > len
            || (e.kind != PatchEditKind::Insert && e.key as u64 == len)
    });
    if oob {
        return PatchEvalResult::OutOfBounds(atoms.out_of_bounds);
    }
    let mut out = Vec::with_capacity(base.len());
    let mut cursor = 0usize;
    let mut entry_ops = Vec::new();
    for pos in 0..=base.len() {
        entry_ops.clear();
        while cursor < edits.len() && edits[cursor].key as usize == pos {
            let e = &edits[cursor];
            if e.kind == PatchEditKind::Insert {
                out.push(PatchEvalVal::Int(e.value.unwrap_or(0)));
            } else {
                entry_ops.push(e.clone());
            }
            cursor += 1;
        }
        if let Some(&orig) = base.get(pos) {
            let val_opt = if entry_ops.is_empty() {
                Some(orig)
            } else {
                fold_eval_edits(EvalFoldSlot::from_opt(Some(orig)), &entry_ops, atoms).into_opt()
            };
            if let Some(v) = val_opt {
                out.push(v);
            }
        }
    }
    PatchEvalResult::RankArray(out)
}

fn index_seq_origins(base: &[(i64, PatchEvalVal)]) -> Result<BTreeMap<i64, usize>, PatchPlanError> {
    let mut map = BTreeMap::new();
    for (idx, &(ok, _)) in base.iter().enumerate() {
        if map.insert(ok, idx).is_some() {
            return Err(PatchPlanError::Eval {
                reason: "duplicate origin key in input Seq",
            });
        }
    }
    Ok(map)
}

fn eval_seq_patch(
    base: &[(i64, PatchEvalVal)],
    edits: &[PatchEditSpec],
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    let origin_to_pos = index_seq_origins(base)?;
    let mut updated_slots: Vec<Option<(i64, PatchEvalVal)>> =
        base.iter().copied().map(Some).collect();
    let mut appends: Vec<(i64, PatchEvalVal)> = Vec::new();
    let mut i = 0usize;
    while i < edits.len() {
        let (key, group) = next_key_group(edits, &mut i);
        if let Some(&pos) = origin_to_pos.get(&key) {
            let init = EvalFoldSlot::from_opt(Some(base[pos].1));
            updated_slots[pos] = fold_eval_edits(init, group, atoms)
                .into_opt()
                .map(|v| (key, v));
        } else if let Some(v) = fold_eval_edits(EvalFoldSlot::Absent, group, atoms).into_opt() {
            appends.push((key, v));
        }
    }
    let mut out: Vec<(i64, PatchEvalVal)> = updated_slots.into_iter().flatten().collect();
    out.extend(appends);
    Ok(PatchEvalResult::Seq(out))
}

fn eval_seq_splice(
    base: &[(i64, PatchEvalVal)],
    edits: &[PatchEditSpec],
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    let origin_to_pos = index_seq_origins(base)?;
    let mut by_rank: BTreeMap<usize, Vec<&PatchEditSpec>> = BTreeMap::new();
    for edit in edits {
        let rank = if edit.is_seq_end {
            base.len()
        } else if let Some(&pos) = origin_to_pos.get(&edit.key) {
            pos
        } else {
            return Ok(PatchEvalResult::MissingOrigin(atoms.missing));
        };
        by_rank.entry(rank).or_default().push(edit);
    }
    let mut out: Vec<(i64, PatchEvalVal)> = Vec::with_capacity(base.len());
    let mut seen: BTreeSet<i64> = BTreeSet::new();
    let mut entry_ops: Vec<PatchEditSpec> = Vec::new();
    for pos in 0..=base.len() {
        entry_ops.clear();
        if let Some(group) = by_rank.get(&pos) {
            for &e in group {
                if e.kind == PatchEditKind::Insert {
                    let ins_k = e.insert_origin_key.unwrap_or(0);
                    if !seen.insert(ins_k) {
                        return Err(PatchPlanError::Eval {
                            reason: "Seq splice insert collided with existing origin key",
                        });
                    }
                    out.push((ins_k, PatchEvalVal::Int(e.value.unwrap_or(0))));
                } else {
                    entry_ops.push(e.clone());
                }
            }
        }
        if let Some(&(orig_k, orig_v)) = base.get(pos) {
            let final_opt = if entry_ops.is_empty() {
                Some(orig_v)
            } else {
                fold_eval_edits(EvalFoldSlot::from_opt(Some(orig_v)), &entry_ops, atoms).into_opt()
            };
            if let Some(v) = final_opt {
                if !seen.insert(orig_k) {
                    return Err(PatchPlanError::Eval {
                        reason: "Seq splice insert collided with kept origin key",
                    });
                }
                out.push((orig_k, v));
            }
        }
    }
    Ok(PatchEvalResult::Seq(out))
}

fn eval_fn_patch(
    base: &BTreeMap<i64, PatchEvalVal>,
    divergent_keys: &BTreeSet<i64>,
    edits: &[PatchEditSpec],
    atoms: PatchEvalAtoms,
) -> EvalFunctionOverlay {
    let mut overrides: BTreeMap<i64, EvalFunctionSlot> = BTreeMap::new();
    let mut i = 0usize;
    while i < edits.len() {
        let (key, group) = next_key_group(edits, &mut i);
        let slot = if let Some(last_set) = group.iter().rposition(|e| e.kind == PatchEditKind::Set)
        {
            match fold_eval_edits(EvalFoldSlot::Absent, &group[last_set..], atoms).into_opt() {
                Some(v) => EvalFunctionSlot::Value(v),
                None => EvalFunctionSlot::Tombstone,
            }
        } else {
            EvalFunctionSlot::Deferred(group.to_vec())
        };
        overrides.insert(key, slot);
    }
    EvalFunctionOverlay {
        overrides,
        base: base.clone(),
        divergent_keys: divergent_keys.clone(),
        atoms,
    }
}

fn fold_eval_edits(
    initial: EvalFoldSlot,
    edits: &[PatchEditSpec],
    atoms: PatchEvalAtoms,
) -> EvalFoldSlot {
    let mut state = initial;
    for edit in edits {
        state = match (state, edit.kind) {
            (_, PatchEditKind::Set) => EvalFoldSlot::Present(edit.value.unwrap_or(0)),
            (EvalFoldSlot::Absent, PatchEditKind::Insert) => {
                EvalFoldSlot::Present(edit.value.unwrap_or(0))
            }
            (EvalFoldSlot::Present(_), PatchEditKind::Insert) => EvalFoldSlot::Failed(atoms.exists),
            (
                EvalFoldSlot::Failed(a),
                PatchEditKind::Insert | PatchEditKind::Delete | PatchEditKind::Update,
            ) => EvalFoldSlot::Failed(a),
            (EvalFoldSlot::Present(_), PatchEditKind::Delete) => EvalFoldSlot::Absent,
            (EvalFoldSlot::Absent, PatchEditKind::Delete | PatchEditKind::Update) => {
                EvalFoldSlot::Failed(atoms.missing)
            }
            (EvalFoldSlot::Present(old), PatchEditKind::Update) => {
                apply_eval_update(old, edit.update_op.unwrap_or(PatchUpdateOp::Identity))
            }
        };
    }
    state
}

fn apply_eval_update(old: i64, op: PatchUpdateOp) -> EvalFoldSlot {
    match op {
        PatchUpdateOp::Identity => EvalFoldSlot::Present(old),
        PatchUpdateOp::AddConst(d) => match old.checked_add(d) {
            Some(v) => EvalFoldSlot::Present(v),
            None => EvalFoldSlot::Failed(2),
        },
        PatchUpdateOp::MulConst(m) => match old.checked_mul(m) {
            Some(v) => EvalFoldSlot::Present(v),
            None => EvalFoldSlot::Failed(2),
        },
        PatchUpdateOp::EmitFailureAtom(id) => EvalFoldSlot::Failed(id),
    }
}
