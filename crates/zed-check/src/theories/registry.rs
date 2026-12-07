//! Algebraic `theory` registry, `O(V + E)` iterative diamond import expansion,
//! and interface-pinned BLAKE3 signature hashing (`design/04-01 §8.1`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_types::TypeArena;

use super::conform::{check_model_conformance_impl, topo_order_batch};
use super::error::TheoryError;
use super::expr_rename::{rename_law, rename_op_spec};
use super::hash::compute_theory_interface_digest;
use super::law_shape::law_kind_matches_ast;
use super::model::{
    ConformanceReport, ExpandedTheory, ModelDecl, TheoryDecl, TheoryId, TheoryImport, TheoryLaw,
    TheoryLawKind, TheoryOpSpec, TheoryPredicateSpec,
};

/// Flat-arena registry of validated algebraic theories and cached model conformance verdicts.
#[derive(Clone, Debug, Default)]
pub struct TheoryRegistry {
    decls: Vec<TheoryDecl>,
    expanded: Vec<ExpandedTheory>,
    by_name: FastHashMap<SymId, TheoryId>,
    conformance_cache: FastHashMap<Digest, ConformanceReport>,
}

impl TheoryRegistry {
    /// Creates an empty theory registry.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of registered theories.
    #[must_use]
    pub fn len(&self) -> usize {
        self.decls.len()
    }

    /// Returns `true` when zero theories are registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    /// Looks up a registered theory by name in `O(1)` time with zero allocations.
    #[inline]
    #[must_use]
    pub fn lookup_by_name(&self, name: SymId) -> Option<TheoryId> {
        self.by_name.get(&name).copied()
    }

    /// Returns the expanded view of theory `id` in `O(1)` time with zero allocations.
    #[inline]
    #[must_use]
    pub fn expanded(&self, id: TheoryId) -> Option<&ExpandedTheory> {
        self.expanded.get(id.index())
    }

    /// Returns the interface-pinned BLAKE3 digest of theory `id` in `O(1)` time
    /// with zero allocations.
    #[inline]
    #[must_use]
    pub fn interface_digest(&self, id: TheoryId) -> Option<Digest> {
        self.expanded.get(id.index()).map(|e| e.interface_digest)
    }

    /// Looks up a cached model conformance verdict by precomputed key digest in
    /// `O(1)` time with zero allocations.
    #[inline]
    #[must_use]
    pub fn lookup_cached_conformance(&self, key_digest: Digest) -> Option<ConformanceReport> {
        self.conformance_cache.get(&key_digest).copied()
    }

    /// Registers and validates a new algebraic `theory` declaration, expanding
    /// diamond base-theory imports iteratively in `O(V + E)` and computing its
    /// interface-pinned BLAKE3 digest.
    ///
    /// # Errors
    /// Returns all validation errors if the theory has forward references,
    /// unknown/cyclic base imports, conflicting members, or zero laws.
    pub fn register_theory(
        &mut self,
        decl: TheoryDecl,
        type_arena: &TypeArena,
        interner: &Interner,
    ) -> Result<TheoryId, Vec<TheoryError>> {
        let mut errs = Vec::new();
        let tname = sym_str(interner, decl.name);
        if self.by_name.contains_key(&decl.name) {
            errs.push(TheoryError::DuplicateMember {
                theory: tname.to_owned(),
                member: tname.to_owned(),
                detail: "theory with this name is already registered".to_owned(),
                span: decl.span,
            });
            return Err(errs);
        }
        let next_id = TheoryId(u32::try_from(self.decls.len()).unwrap_or(u32::MAX));
        validate_own_ops(&decl, tname, interner, &mut errs);
        validate_base_imports(&decl, next_id, self.decls.len(), tname, &mut errs);
        if !errs.is_empty() {
            return Err(errs);
        }
        let expanded = expand_theory_dag(
            &self.expanded,
            next_id,
            &decl,
            tname,
            type_arena,
            interner,
            &mut errs,
        );
        if !errs.is_empty() {
            return Err(errs);
        }
        self.by_name.insert(decl.name, next_id);
        self.decls.push(decl);
        self.expanded.push(expanded);
        Ok(next_id)
    }

    /// Validates an entire batch of theories that may reference each other in any
    /// order, rejecting cycles iteratively via DFS 3-color cycle detection (`O(V + E)`).
    ///
    /// # Errors
    /// Returns [`TheoryError::ImportCycle`] if any import cycle exists, or any
    /// per-theory registration error.
    pub fn register_batch_with_imports(
        &mut self,
        decls: Vec<(TheoryDecl, Vec<SymId>)>,
        type_arena: &TypeArena,
        interner: &Interner,
    ) -> Result<Vec<TheoryId>, Vec<TheoryError>> {
        let order = topo_order_batch(&decls, &self.by_name, interner)?;
        let mut name_to_id: FastHashMap<SymId, TheoryId> = self.by_name.clone();
        let mut results = vec![TheoryId(0); decls.len()];
        let mut opts: Vec<Option<(TheoryDecl, Vec<SymId>)>> = decls.into_iter().map(Some).collect();
        for idx in order {
            let Some((mut decl, base_names)) = opts[idx].take() else {
                continue;
            };
            for base_sym in base_names {
                let Some(&base_id) = name_to_id.get(&base_sym) else {
                    return Err(vec![TheoryError::UnknownBaseTheory {
                        theory: sym_str(interner, decl.name).to_owned(),
                        base: TheoryId(u32::MAX),
                        span: decl.span,
                    }]);
                };
                decl.imports.push(TheoryImport::plain(base_id, decl.span));
            }
            let dname = decl.name;
            let tid = self.register_theory(decl, type_arena, interner)?;
            name_to_id.insert(dname, tid);
            results[idx] = tid;
        }
        Ok(results)
    }

    /// Verifies that `model` structurally and proof-grade satisfies every
    /// operation (including partial intersection arrows), `@erased` predicate,
    /// carrier axiom requirement, and law of `theory_id`.
    ///
    /// # Errors
    /// Returns all conformance violations when the model fails any requirement.
    pub fn check_model_conformance(
        &mut self,
        theory_id: TheoryId,
        model: &ModelDecl,
        type_arena: &TypeArena,
        interner: &Interner,
    ) -> Result<ConformanceReport, Vec<TheoryError>> {
        check_model_conformance_impl(
            &self.expanded,
            &mut self.conformance_cache,
            theory_id,
            model,
            type_arena,
            interner,
        )
    }
}

fn validate_own_ops(
    decl: &TheoryDecl,
    tname: &str,
    interner: &Interner,
    errs: &mut Vec<TheoryError>,
) {
    let mut later_counts: FastHashMap<SymId, usize> =
        FastHashMap::with_capacity_and_hasher(decl.ops.len(), Default::default());
    for op in &decl.ops {
        *later_counts.entry(op.name).or_insert(0) += 1;
    }
    let mut seen: FastHashSet<SymId> =
        FastHashSet::with_capacity_and_hasher(decl.ops.len(), Default::default());
    for op in &decl.ops {
        if let Some(c) = later_counts.get_mut(&op.name) {
            if *c <= 1 {
                later_counts.remove(&op.name);
            } else {
                *c -= 1;
            }
        }
        if !seen.insert(op.name) {
            errs.push(TheoryError::DuplicateMember {
                theory: tname.to_owned(),
                member: sym_str(interner, op.name).to_owned(),
                detail: "duplicate operation in theory declaration".to_owned(),
                span: op.span,
            });
            continue;
        }
        for &ref_op in &op.referenced_ops {
            if later_counts.contains_key(&ref_op) && !seen.contains(&ref_op) {
                errs.push(TheoryError::ForwardRef {
                    theory: tname.to_owned(),
                    op: sym_str(interner, op.name).to_owned(),
                    target: sym_str(interner, ref_op).to_owned(),
                    span: op.span,
                });
            }
        }
    }
}

fn validate_base_imports(
    decl: &TheoryDecl,
    next_id: TheoryId,
    registered_len: usize,
    tname: &str,
    errs: &mut Vec<TheoryError>,
) {
    for imp in &decl.imports {
        if imp.base == next_id {
            errs.push(TheoryError::ImportCycle {
                cycle: format!("{tname} -> {tname}"),
                span: imp.span,
            });
        } else if imp.base.index() >= registered_len {
            errs.push(TheoryError::UnknownBaseTheory {
                theory: tname.to_owned(),
                base: imp.base,
                span: imp.span,
            });
        }
    }
}

struct ExpandAcc<'a> {
    tname: &'a str,
    interner: &'a Interner,
    errs: &'a mut Vec<TheoryError>,
    ops: Vec<TheoryOpSpec>,
    op_index: FastHashMap<SymId, usize>,
    preds: Vec<TheoryPredicateSpec>,
    pred_seen: FastHashMap<SymId, Digest>,
    laws: Vec<TheoryLaw>,
    law_index: FastHashMap<SymId, usize>,
}

impl<'a> ExpandAcc<'a> {
    fn new(tname: &'a str, interner: &'a Interner, errs: &'a mut Vec<TheoryError>) -> Self {
        Self {
            tname,
            interner,
            errs,
            ops: Vec::new(),
            op_index: FastHashMap::default(),
            preds: Vec::new(),
            pred_seen: FastHashMap::default(),
            laws: Vec::new(),
            law_index: FastHashMap::default(),
        }
    }

    fn merge_items(
        &mut self,
        ops: &[TheoryOpSpec],
        op_renames: Option<&FastHashMap<SymId, SymId>>,
        law_renames: Option<&FastHashMap<SymId, SymId>>,
        preds: &[TheoryPredicateSpec],
        laws: &[TheoryLaw],
    ) {
        for op in ops {
            let renamed = op_renames.map_or_else(|| op.clone(), |m| rename_op_spec(op, m));
            self.merge_op(renamed);
        }
        for pred in preds {
            self.merge_pred(pred.clone());
        }
        for law in laws {
            let renamed =
                op_renames.map_or_else(|| law.clone(), |m| rename_law(law, m, law_renames));
            self.merge_law(renamed);
        }
    }

    fn merge_op(&mut self, op: TheoryOpSpec) {
        if let Some(&idx) = self.op_index.get(&op.name) {
            if self.ops[idx].arity != op.arity || self.ops[idx].arrows != op.arrows {
                self.errs.push(TheoryError::DuplicateMember {
                    theory: self.tname.to_owned(),
                    member: sym_str(self.interner, op.name).to_owned(),
                    detail: "conflicting operation signature across imported/declared members"
                        .to_owned(),
                    span: op.span,
                });
            }
            return;
        }
        self.op_index.insert(op.name, self.ops.len());
        self.ops.push(op);
    }

    fn merge_pred(&mut self, pred: TheoryPredicateSpec) {
        if let Some(&prev_sig) = self.pred_seen.get(&pred.name) {
            if prev_sig != pred.signature_digest {
                self.errs.push(TheoryError::DuplicateMember {
                    theory: self.tname.to_owned(),
                    member: sym_str(self.interner, pred.name).to_owned(),
                    detail: "conflicting `@erased` predicate signature".to_owned(),
                    span: pred.span,
                });
            }
            return;
        }
        self.pred_seen.insert(pred.name, pred.signature_digest);
        self.preds.push(pred);
    }

    fn merge_law(&mut self, law: TheoryLaw) {
        if !law_kind_matches_ast(&law) {
            self.errs.push(TheoryError::MemberMismatch {
                model: self.tname.to_owned(),
                theory: self.tname.to_owned(),
                member: sym_str(self.interner, law.name).to_owned(),
                detail: format!("law AST shape does not match declared `{:?}` tag", law.kind),
                span: law.span,
            });
            return;
        }
        if let Some(&idx) = self.law_index.get(&law.name) {
            if self.laws[idx].canonical_digest(self.interner) != law.canonical_digest(self.interner)
            {
                self.errs.push(TheoryError::DuplicateMember {
                    theory: self.tname.to_owned(),
                    member: sym_str(self.interner, law.name).to_owned(),
                    detail: "conflicting law body across imported/declared members".to_owned(),
                    span: law.span,
                });
            }
            return;
        }
        self.law_index.insert(law.name, self.laws.len());
        self.laws.push(law);
    }
}

type ImportVisitKey = (TheoryId, Vec<(SymId, SymId)>, Vec<(SymId, SymId)>);

fn expand_theory_dag(
    existing: &[ExpandedTheory],
    id: TheoryId,
    decl: &TheoryDecl,
    tname: &str,
    type_arena: &TypeArena,
    interner: &Interner,
    errs: &mut Vec<TheoryError>,
) -> ExpandedTheory {
    let mut acc = ExpandAcc::new(tname, interner, errs);
    let mut visited: FastHashSet<ImportVisitKey> = FastHashSet::default();
    for imp in &decl.imports {
        let mut canon_ops = imp.op_renames.clone();
        canon_ops.sort_unstable();
        let mut canon_laws = imp.law_renames.clone();
        canon_laws.sort_unstable();
        if !visited.insert((imp.base, canon_ops, canon_laws)) {
            continue;
        }
        let Some(base) = existing.get(imp.base.index()) else {
            continue;
        };
        let op_map: FastHashMap<SymId, SymId> = imp.op_renames.iter().copied().collect();
        let law_map: FastHashMap<SymId, SymId> = imp.law_renames.iter().copied().collect();
        acc.merge_items(
            &base.ops,
            Some(&op_map),
            Some(&law_map),
            &base.erased_predicates,
            &base.laws,
        );
    }
    acc.merge_items(&decl.ops, None, None, &decl.erased_predicates, &decl.laws);
    if acc.laws.is_empty() {
        acc.errs.push(TheoryError::NoLaws {
            theory: tname.to_owned(),
            span: decl.span,
        });
    }
    finalize_expanded(
        id,
        decl,
        acc.ops,
        acc.op_index,
        acc.preds,
        acc.laws,
        acc.law_index,
        type_arena,
        interner,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "assembles validated expanded theory fields and canonical interface digest"
)]
fn finalize_expanded(
    id: TheoryId,
    decl: &TheoryDecl,
    ops: Vec<TheoryOpSpec>,
    op_index: FastHashMap<SymId, usize>,
    erased_predicates: Vec<TheoryPredicateSpec>,
    laws: Vec<TheoryLaw>,
    law_index: FastHashMap<SymId, usize>,
    type_arena: &TypeArena,
    interner: &Interner,
) -> ExpandedTheory {
    let add_sym = find_op_by_str(&ops, interner, "add");
    let mul_sym = find_op_by_str(&ops, interner, "mul");
    let has_inv_op = find_op_by_str(&ops, interner, "inv").is_some();
    let has_commutative_add =
        add_sym.is_some_and(|s| laws.iter().any(|l| l.kind == TheoryLawKind::Commutative(s)));
    let has_commutative_mul =
        mul_sym.is_some_and(|s| laws.iter().any(|l| l.kind == TheoryLawKind::Commutative(s)));
    let interface_digest = compute_theory_interface_digest(
        decl.name,
        &decl.type_params,
        &ops,
        &erased_predicates,
        &laws,
        type_arena,
        interner,
    );
    ExpandedTheory {
        id,
        name: decl.name,
        type_params: decl.type_params.clone(),
        ops,
        erased_predicates,
        laws,
        op_index,
        law_index,
        has_commutative_add,
        has_commutative_mul,
        has_inv_op,
        interface_digest,
    }
}

fn find_op_by_str(ops: &[TheoryOpSpec], interner: &Interner, target: &str) -> Option<SymId> {
    ops.iter()
        .find(|o| interner.resolve(o.name) == Some(target))
        .map(|o| o.name)
}

pub(crate) fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("_")
}
