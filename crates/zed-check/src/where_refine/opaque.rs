//! Alpha-normalized opaque refinement atoms, DNF opaque formulas, and
//! transitive implication store (`design/04-02 §1.2, §3.4`, `design/04-01 §2.3`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};
use std::fmt;

use zed_hash::{Digest, FastHashMap, FastHashSet, Hasher};

/// Upper cap on canonical DNF clauses in [`OpaqueFormula`] before collapsing
/// deterministically to a single opaque digest atom (prevents `2^k` blowup).
const MAX_DNF_CLAUSES: usize = 64;
use zed_intern::{Interner, SymId};
use zed_types::{TypeArena, TypeId};

use super::opaque_hash::{compute_opaque_atom_id, derive_outer_bound};
use super::predicate::WhereExpr;

/// Alpha-normalized BLAKE3 content address of an opaque `where` predicate atom.
///
/// Renaming the refined binder (`p` vs `q`) yields the exact same [`OpaqueAtomId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OpaqueAtomId(pub Digest);

impl OpaqueAtomId {
    /// Returns the underlying BLAKE3 [`Digest`].
    #[must_use]
    pub const fn digest(self) -> Digest {
        self.0
    }
}

impl fmt::Display for OpaqueAtomId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "opaque:{}", self.0.to_short_hex())
    }
}

/// One positive or negated opaque predicate atom with optional outer domain bound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpaqueAtom {
    /// Alpha-normalized canonical content address.
    pub id: OpaqueAtomId,
    /// `true` for `P`, `false` for `!P`.
    pub positive: bool,
    /// Optional conservative outer domain bound derived for positive `P` (e.g. `int[-9..=9]`).
    pub outer_bound: Option<TypeId>,
}

impl OpaqueAtom {
    /// Constructs a positive opaque atom for `expr` with any derived outer bound.
    #[must_use]
    pub fn positive_for(
        arena: &mut TypeArena,
        interner: &Interner,
        binder: SymId,
        expr: &WhereExpr,
    ) -> Self {
        let id = compute_opaque_atom_id(expr, binder, arena, interner);
        let outer_bound = derive_outer_bound(arena, binder, expr);
        Self {
            id,
            positive: true,
            outer_bound,
        }
    }

    /// Negates this atom (`P` <-> `!P`), dropping positive-only outer bounds.
    #[must_use]
    pub const fn negate(&self) -> Self {
        Self {
            id: self.id,
            positive: !self.positive,
            outer_bound: None,
        }
    }
}

/// Canonical DNF over opaque refinement atoms supporting exact `P && !P == Bottom`
/// and `P || !P == Top` reasoning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpaqueFormula {
    /// Unconstrained (100% transparent predicate).
    Top,
    /// Unsatisfiable (`P && !P`).
    Bottom,
    /// Non-empty list of consistent conjunction clauses (`clause_0 || clause_1 || ...`).
    /// Each clause maps `OpaqueAtomId -> polarity`.
    Disj(Vec<BTreeMap<OpaqueAtomId, bool>>),
}

impl OpaqueFormula {
    /// Builds a formula containing a single signed opaque atom.
    #[must_use]
    pub fn atom(id: OpaqueAtomId, positive: bool) -> Self {
        let mut clause = BTreeMap::new();
        clause.insert(id, positive);
        Self::Disj(vec![clause])
    }

    /// Returns `true` iff this formula imposes no opaque constraint.
    #[must_use]
    pub const fn is_top(&self) -> bool {
        matches!(self, Self::Top)
    }

    /// Returns `true` iff this formula is statically contradictory.
    #[must_use]
    pub const fn is_bottom(&self) -> bool {
        matches!(self, Self::Bottom)
    }

    /// Conjunction `self && other` collapsing complementary literals to [`Self::Bottom`].
    #[must_use]
    pub fn and(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Bottom, _) | (_, Self::Bottom) => Self::Bottom,
            (Self::Top, x) | (x, Self::Top) => x.clone(),
            (Self::Disj(cs1), Self::Disj(cs2)) => {
                if cs1.len().saturating_mul(cs2.len()) > MAX_DNF_CLAUSES {
                    return collapse_formula_atom(0x01, cs1, cs2);
                }
                let mut out = Vec::new();
                for c1 in cs1 {
                    for c2 in cs2 {
                        if let Some(merged) = merge_clauses(c1, c2) {
                            push_unique_clause(&mut out, merged);
                        }
                    }
                }
                normalize_disj(out)
            }
        }
    }

    /// Disjunction `self || other` collapsing complementary singletons `P || !P` to [`Self::Top`].
    #[must_use]
    pub fn or(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            (Self::Bottom, x) | (x, Self::Bottom) => x.clone(),
            (Self::Disj(cs1), Self::Disj(cs2)) => {
                if cs1.len().saturating_add(cs2.len()) > MAX_DNF_CLAUSES {
                    return collapse_formula_atom(0x02, cs1, cs2);
                }
                let mut out = cs1.clone();
                for c in cs2 {
                    push_unique_clause(&mut out, c.clone());
                }
                normalize_disj(out)
            }
        }
    }

    /// Checks whether `self` entails `sup` under `store` (`∀c1 ∈ self. ∃c2 ∈ sup. c1 => c2`).
    #[must_use]
    pub fn implies(&self, sup: &Self, store: &ImplicationStore) -> bool {
        match (self, sup) {
            (Self::Bottom, _) | (_, Self::Top) => true,
            (Self::Top, Self::Bottom | Self::Disj(_)) | (Self::Disj(_), Self::Bottom) => false,
            (Self::Disj(sub_cs), Self::Disj(sup_cs)) => sub_cs
                .iter()
                .all(|sc| sup_cs.iter().any(|tc| clause_implies(sc, tc, store))),
        }
    }

    /// Returns `true` iff `self` and `other` cannot both hold under `store`.
    #[must_use]
    pub fn is_disjoint(&self, other: &Self, store: &ImplicationStore) -> bool {
        let conj = self.and(other);
        match conj {
            Self::Bottom => true,
            Self::Top => false,
            Self::Disj(clauses) => clauses.iter().all(|c| clause_is_unsat(c, store)),
        }
    }
}

fn collapse_formula_atom(
    tag: u8,
    cs1: &[BTreeMap<OpaqueAtomId, bool>],
    cs2: &[BTreeMap<OpaqueAtomId, bool>],
) -> OpaqueFormula {
    let (a, b) = if cs1 <= cs2 { (cs1, cs2) } else { (cs2, cs1) };
    let mut h = Hasher::with_domain("zed.check.where.dnf_cap.v1");
    h.write_tag(tag);
    for side in [a, b] {
        h.write_u32(side.len() as u32);
        for clause in side {
            h.write_u32(clause.len() as u32);
            for (atom, &pol) in clause {
                h.write_digest(atom.0);
                h.write_bool(pol);
            }
        }
    }
    OpaqueFormula::atom(OpaqueAtomId(h.finish()), true)
}

fn merge_clauses(
    a: &BTreeMap<OpaqueAtomId, bool>,
    b: &BTreeMap<OpaqueAtomId, bool>,
) -> Option<BTreeMap<OpaqueAtomId, bool>> {
    let mut merged = a.clone();
    for (&k, &pol) in b {
        if let Some(&prev) = merged.get(&k) {
            if prev != pol {
                return None;
            }
        } else {
            merged.insert(k, pol);
        }
    }
    Some(merged)
}

fn push_unique_clause(
    out: &mut Vec<BTreeMap<OpaqueAtomId, bool>>,
    clause: BTreeMap<OpaqueAtomId, bool>,
) {
    if !out.contains(&clause) {
        out.push(clause);
    }
}

fn normalize_disj(mut clauses: Vec<BTreeMap<OpaqueAtomId, bool>>) -> OpaqueFormula {
    if clauses.is_empty() {
        return OpaqueFormula::Bottom;
    }
    if clauses.iter().any(BTreeMap::is_empty) {
        return OpaqueFormula::Top;
    }
    let mut singles = FastHashMap::default();
    for c in &clauses {
        if c.len() == 1
            && let Some((&id, &pol)) = c.iter().next()
        {
            if let Some(&prev) = singles.get(&id)
                && prev != pol
            {
                return OpaqueFormula::Top;
            }
            singles.insert(id, pol);
        }
    }
    clauses.sort();
    clauses.dedup();
    OpaqueFormula::Disj(clauses)
}

fn clause_implies(
    sub: &BTreeMap<OpaqueAtomId, bool>,
    sup: &BTreeMap<OpaqueAtomId, bool>,
    store: &ImplicationStore,
) -> bool {
    let pos_known: Vec<OpaqueAtomId> = sub
        .iter()
        .filter_map(|(&id, &pol)| pol.then_some(id))
        .collect();
    for (&need_id, &need_pol) in sup {
        if sub.get(&need_id) == Some(&need_pol) {
            continue;
        }
        if need_pol && store.implies(&pos_known, need_id) {
            continue;
        }
        return false;
    }
    true
}

fn clause_is_unsat(clause: &BTreeMap<OpaqueAtomId, bool>, store: &ImplicationStore) -> bool {
    let pos_known: Vec<OpaqueAtomId> = clause
        .iter()
        .filter_map(|(&id, &pol)| pol.then_some(id))
        .collect();
    for (&id, &pol) in clause {
        if !pol && store.implies(&pos_known, id) {
            return true;
        }
    }
    false
}

/// Recorded implication store for opaque `where` atoms and nominal grammar types
/// (`design/04-01 §2.3`, `design/04-02 §1.2.4`).
#[derive(Clone, Debug, Default)]
pub struct ImplicationStore {
    opaque_edges: FastHashMap<OpaqueAtomId, Vec<OpaqueAtomId>>,
    nominal_edges: FastHashMap<TypeId, Vec<TypeId>>,
}

impl ImplicationStore {
    /// Creates an empty implication store.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Records a proved implication `antecedent => consequent` between opaque atoms.
    pub fn add_opaque_implication(&mut self, antecedent: OpaqueAtomId, consequent: OpaqueAtomId) {
        self.opaque_edges
            .entry(antecedent)
            .or_default()
            .push(consequent);
    }

    /// Records a nominal implication `sub <: sup` (e.g. between grammar-refined string types).
    pub fn add_nominal_implication(&mut self, sub: TypeId, sup: TypeId) {
        self.nominal_edges.entry(sub).or_default().push(sup);
    }

    /// Checks via iterative BFS whether `known` transitively entails `target`.
    #[must_use]
    pub fn implies(&self, known: &[OpaqueAtomId], target: OpaqueAtomId) -> bool {
        let mut visited: FastHashSet<OpaqueAtomId> = FastHashSet::default();
        let mut queue: VecDeque<OpaqueAtomId> = VecDeque::new();
        for &id in known {
            if id == target {
                return true;
            }
            if visited.insert(id) {
                queue.push_back(id);
            }
        }
        while let Some(cur) = queue.pop_front() {
            if let Some(nexts) = self.opaque_edges.get(&cur) {
                for &nxt in nexts {
                    if nxt == target {
                        return true;
                    }
                    if visited.insert(nxt) {
                        queue.push_back(nxt);
                    }
                }
            }
        }
        false
    }

    /// Checks via iterative BFS whether nominal `sub` transitively implies `sup`.
    #[must_use]
    pub fn implies_nominal(&self, sub: TypeId, sup: TypeId) -> bool {
        if sub == sup {
            return true;
        }
        let mut visited: FastHashSet<TypeId> = FastHashSet::default();
        let mut queue: VecDeque<TypeId> = VecDeque::new();
        visited.insert(sub);
        queue.push_back(sub);
        while let Some(cur) = queue.pop_front() {
            if let Some(nexts) = self.nominal_edges.get(&cur) {
                for &nxt in nexts {
                    if nxt == sup {
                        return true;
                    }
                    if visited.insert(nxt) {
                        queue.push_back(nxt);
                    }
                }
            }
        }
        false
    }
}

/// Records a lowered struct field's [`super::ExtraRefinement`] for constructor checks
/// and attaches its deterministic `field_refines` provenance onto `struct_def`.
pub(crate) fn record_struct_field_refinement(
    env: &mut crate::env::TypeEnv,
    struct_def: zed_resolve::DefId,
    field_name: zed_intern::SymId,
    ast_ty: zed_syntax::ast::TypeId,
) {
    let Some(ex) = env.refined_metas.get(&ast_ty).cloned() else {
        return;
    };
    env.struct_field_refined
        .insert((struct_def, field_name), ex.clone());
    let entry = env.alias_refined.entry(struct_def).or_default();
    let scalar = ex.scalar_only();
    if !scalar.is_empty() {
        entry.field_refines.insert(vec![field_name], scalar);
    }
    for (sub_path, sub_ex) in ex.field_refines {
        let mut full = Vec::with_capacity(sub_path.len() + 1);
        full.push(field_name);
        full.extend(sub_path);
        entry.field_refines.insert(full, sub_ex);
    }
}

/// Updates deterministic `field_refines` provenance across `base with { path = val, ... }`:
/// strips overwritten paths unless `val` proves the prior constraint or carries its own.
pub(crate) fn propagate_with_expr_refinement(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    with_id: zed_syntax::ast::ExprId,
    updates: &[zed_syntax::ast::FieldUpdate],
) {
    let Some(zed_syntax::ast::Expr::With { base, .. }) = inputs.ast.expr(with_id) else {
        return;
    };
    let mut out =
        super::subtype::resolve_expr_extra_refinement(env, inputs, *base).unwrap_or_default();
    for upd in updates {
        let prev = out.field_refines.get(&upd.path).cloned();
        out.field_refines.retain(|k, _| !k.starts_with(&upd.path));
        if let Some(vex) = super::subtype::resolve_expr_extra_refinement(env, inputs, upd.value) {
            let scalar = vex.scalar_only();
            if !scalar.is_empty() {
                out.field_refines.insert(upd.path.clone(), scalar);
            }
            for (sub, sub_ex) in vex.field_refines {
                let mut full = upd.path.clone();
                full.extend(sub);
                out.field_refines.insert(full, sub_ex);
            }
        } else if let Some(exp) = prev
            && super::normalize_cmp::extra_proved_by_expr_quiet(env, inputs, &exp, upd.value)
        {
            out.field_refines.insert(upd.path.clone(), exp);
        }
    }
    if !out.is_empty() {
        env.expr_refined.insert(with_id, out);
    }
}

pub(super) fn check_ctor_refinements(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: zed_syntax::ast::ExprId,
    struct_def: zed_resolve::DefId,
    call_args: &[zed_syntax::ast::CallArg],
    arg_tys: &[TypeId],
) {
    let mut ty_idx = 0usize;
    for (idx, arg) in call_args.iter().enumerate() {
        let src = arg
            .value
            .map(super::subtype::RefineValSource::Expr)
            .or_else(|| {
                arg.label.map(|lbl| {
                    super::subtype::RefineValSource::PunDef(resolve_pun_arg_def(
                        env, call_id, idx, lbl,
                    ))
                })
            });
        let Some(src) = src else {
            continue;
        };
        let vty = arg_tys.get(ty_idx).copied().unwrap_or(env.arena.any);
        ty_idx += 1;
        if let Some(lbl) = arg.label
            && let Some(ex) = env.struct_field_refined.get(&(struct_def, lbl)).cloned()
        {
            super::subtype::check_extra_refinement_src(env, inputs, &ex, src, vty, arg.span, None);
        }
    }
    if let Some(struct_ex) = env.alias_refined.get(&struct_def).cloned() {
        env.expr_refined.insert(call_id, struct_ex);
    }
}

pub(super) fn resolve_pun_arg_def(
    env: &crate::env::TypeEnv,
    call_id: zed_syntax::ast::ExprId,
    arg_idx: usize,
    lbl: zed_intern::SymId,
) -> Option<zed_resolve::DefId> {
    let idx_u32 = u32::try_from(arg_idx).unwrap_or(u32::MAX);
    env.selected_puns
        .get(&crate::infer_step::PunSite::CallArg(call_id, idx_u32))
        .copied()
        .flatten()
        .or_else(|| env.lookup_scope_sym(lbl))
}

pub(super) fn record_lit_field_proves(
    env: &crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    expr: zed_syntax::ast::ExprId,
    field: zed_intern::SymId,
    expected: &super::ExtraRefinement,
) -> bool {
    let Some(zed_syntax::ast::Expr::Record(fields)) = inputs.ast.expr(expr) else {
        return false;
    };
    fields
        .iter()
        .find(|f| f.name == field)
        .and_then(|f| f.value)
        .is_some_and(|v| super::normalize_cmp::extra_proved_by_expr_quiet(env, inputs, expected, v))
}
