//! Canonical named-field atom schema tracking and positional slot planning.
//!
//! Named-field atom types (`#fileTooLarge(name: Utf8String, len: int)`,
//! `#open(id: Utf8String)`, `#syntaxError(pos: int, expected: [Utf8String], ...)`)
//! keep canonical positional payloads (`T` for 1 field, `(T0, ..., Tn)` for
//! `>= 2` fields) so both positional destructuring (`#fileTooLarge(name, len)`)
//! and named/reordered destructuring (`#fileTooLarge(len:, name:)`) share one
//! runtime layout while explicit record payloads (`#pt({ a: int, b: int })`)
//! remain on `RecordGet` / `PatNode::Record` (`design/02-02 §5(4)`,
//! `design/04-03 §3.1-§3.2`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{ExprId, PatField, PatId};
use zed_types::{
    PatArena, PatIdx, PatNode, TypeArena, TypeId, TypeNode, project_record_field,
    project_tuple_elem,
};

use crate::calls::ResolvedCallArg;
use crate::env::TypedUnit;
use crate::rec::peel_mu_head;

/// Ordered field-name schema declared on a named-field atom tag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AtomFieldLayout {
    /// Canonical declaration-order field names (`fields[slot]`).
    pub(crate) fields: Vec<SymId>,
}

/// Slot mapping resolved for one named-field `Pat::Atom` site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AtomFieldSlotPlan {
    /// Total positional payload arity (`1` = direct payload, `>= 2` = tuple).
    pub(crate) total_arity: usize,
    /// Positional slot index for each `PatField` in AST order.
    pub(crate) field_slots: Vec<usize>,
}

/// Per-unit table of named-field atom schemas, reordered constructor
/// permutations, and resolved pattern slot plans.
#[derive(Clone, Debug, Default)]
pub(crate) struct AtomFieldTable {
    schemas: FastHashMap<SymId, Vec<AtomFieldLayout>>,
    ctor_orders: FastHashMap<ExprId, Vec<usize>>,
    pat_slot_plans: FastHashMap<PatId, AtomFieldSlotPlan>,
}

impl AtomFieldTable {
    /// Creates a table pre-seeded with the fixed prelude codec failure atom
    /// schemas (`design/03-03 §3.8`).
    #[must_use]
    pub(crate) fn new(interner: &mut Interner) -> Self {
        let mut tbl = Self::default();
        let seeds: &[(&str, &[&str])] = &[
            ("open", &["rule", "pos"]),
            ("badEncoding", &["at", "layer", "why"]),
            ("syntaxError", &["pos", "expected", "open"]),
            ("syntaxError", &["pos"]),
            ("parseError", &["pos", "expected", "open", "msg"]),
        ];
        for &(tag_name, field_names) in seeds {
            let tag = interner.intern(tag_name);
            let fields: Vec<SymId> = field_names.iter().map(|n| interner.intern(n)).collect();
            tbl.insert_layout(tag, fields);
        }
        tbl
    }

    /// Registers an ordered named-field schema from `AstType::AtomApply` when
    /// every argument carries a distinct field label.
    pub(crate) fn register_type_fields(&mut self, tag: SymId, labels: &[Option<SymId>]) {
        if labels.is_empty() {
            return;
        }
        let mut fields = Vec::with_capacity(labels.len());
        let mut seen = FastHashSet::default();
        for label in labels {
            let Some(sym) = *label else {
                return;
            };
            if !seen.insert(sym) {
                return;
            }
            fields.push(sym);
        }
        self.insert_layout(tag, fields);
    }

    fn insert_layout(&mut self, tag: SymId, fields: Vec<SymId>) {
        let entry = self.schemas.entry(tag).or_default();
        if !entry.iter().any(|l| l.fields == fields) {
            entry.push(AtomFieldLayout { fields });
        }
    }

    /// Canonicalizes an all-labeled atom constructor call (`#tag(b:, a:)`) to
    /// the declared field order, recording any non-identity permutation by
    /// `call_id` and returning `Some(perm)` where `perm[slot]` indexes `args`.
    pub(crate) fn canonicalize_ctor_args(
        &mut self,
        _arena: &TypeArena,
        call_id: ExprId,
        tag: SymId,
        args: &[ResolvedCallArg],
    ) -> Option<Vec<usize>> {
        if args.is_empty() {
            return None;
        }
        let mut call_labels = Vec::with_capacity(args.len());
        let mut seen = FastHashSet::default();
        for a in args {
            let sym = a.label?;
            if !seen.insert(sym) {
                return None;
            }
            call_labels.push(sym);
        }
        if let Some(layouts) = self.schemas.get(&tag) {
            for layout in layouts {
                if let Some(perm) = match_full_permutation(&layout.fields, &call_labels) {
                    if is_identity_perm(&perm) {
                        return None;
                    }
                    self.ctor_orders.insert(call_id, perm.clone());
                    return Some(perm);
                }
            }
        }
        // Unannotated first-seen named atom constructor defines its canonical order.
        self.insert_layout(tag, call_labels);
        None
    }

    /// Resolves a named-field `Pat::Atom` (`#tag(a:, b: p)`) to its positional
    /// payload slots when matching a named-field atom payload, returning `None`
    /// for explicit record payloads (`#pt({ a: int, b: int })`).
    pub(crate) fn resolve_pat_slot_plan(
        &mut self,
        arena: &TypeArena,
        pid: PatId,
        tag: SymId,
        fields: &[PatField],
        pay_ty: TypeId,
    ) -> Option<AtomFieldSlotPlan> {
        if fields.is_empty() || pay_ty == arena.never {
            return None;
        }
        let layouts = self.schemas.get(&tag)?;
        let plan = pick_best_slot_plan(arena, layouts, fields, pay_ty)?;
        self.pat_slot_plans.insert(pid, plan.clone());
        Some(plan)
    }

    /// Returns the recorded slot plan for `pid`, if any.
    #[must_use]
    pub(crate) fn pat_slot_plan(&self, pid: PatId) -> Option<&AtomFieldSlotPlan> {
        self.pat_slot_plans.get(&pid)
    }

    /// Returns the recorded argument reorder permutation for atom constructor
    /// `call_id`, if any.
    #[must_use]
    pub(crate) fn ctor_arg_order(&self, call_id: ExprId) -> Option<&[usize]> {
        self.ctor_orders.get(&call_id).map(Vec::as_slice)
    }
}

impl TypedUnit {
    /// Returns the positional slot plan for named-field atom pattern `pid`.
    #[must_use]
    pub(crate) fn atom_pat_slot_plan(&self, pid: PatId) -> Option<&AtomFieldSlotPlan> {
        self.atom_fields.pat_slot_plan(pid)
    }

    /// Returns the canonical argument permutation for named-field atom
    /// constructor `call_id`, if arguments were supplied out of schema order.
    #[must_use]
    pub(crate) fn atom_ctor_order(&self, call_id: ExprId) -> Option<&[usize]> {
        self.atom_fields.ctor_arg_order(call_id)
    }
}

/// Projects the type of field `field_idx` inside an atom pattern payload, using
/// positional slots when `slot_plan` is present or record projection otherwise.
#[must_use]
pub(crate) fn project_atom_field_ty(
    arena: &mut TypeArena,
    pay_ty: TypeId,
    field_name: SymId,
    field_idx: usize,
    slot_plan: Option<&AtomFieldSlotPlan>,
) -> TypeId {
    let Some(plan) = slot_plan else {
        return project_record_field(arena, pay_ty, field_name);
    };
    if plan.total_arity == 1 {
        return pay_ty;
    }
    match plan.field_slots.get(field_idx).copied() {
        Some(slot) => project_tuple_elem(arena, pay_ty, plan.total_arity, slot),
        None => arena.any,
    }
}

/// Builds the lowered [`PatNode`] payload for a named-field `Pat::Atom` mapped
/// onto positional slots, filling omitted fields with [`PatNode::Wild`].
#[must_use]
pub(crate) fn build_atom_slot_pat_payload(
    pat_arena: &mut PatArena,
    subs: Vec<PatIdx>,
    plan: AtomFieldSlotPlan,
) -> Option<PatIdx> {
    if plan.total_arity == 0 {
        return None;
    }
    if plan.total_arity == 1 {
        return Some(
            subs.into_iter()
                .next()
                .unwrap_or_else(|| pat_arena.alloc(PatNode::Wild)),
        );
    }
    let wild = pat_arena.alloc(PatNode::Wild);
    let mut slots = vec![wild; plan.total_arity];
    for (sub, slot) in subs.into_iter().zip(plan.field_slots) {
        if let Some(cell) = slots.get_mut(slot) {
            *cell = sub;
        }
    }
    Some(pat_arena.alloc(PatNode::Tuple(slots)))
}

fn match_full_permutation(schema: &[SymId], call_labels: &[SymId]) -> Option<Vec<usize>> {
    if schema.len() != call_labels.len() {
        return None;
    }
    let label_pos: FastHashMap<SymId, usize> = call_labels
        .iter()
        .enumerate()
        .map(|(i, &s)| (s, i))
        .collect();
    let mut perm = Vec::with_capacity(schema.len());
    for expected in schema {
        perm.push(*label_pos.get(expected)?);
    }
    Some(perm)
}

fn is_identity_perm(perm: &[usize]) -> bool {
    perm.iter().enumerate().all(|(i, &p)| i == p)
}

fn pick_best_slot_plan(
    arena: &TypeArena,
    layouts: &[AtomFieldLayout],
    fields: &[PatField],
    pay_ty: TypeId,
) -> Option<AtomFieldSlotPlan> {
    let shape = inspect_payload_shape(arena, pay_ty, fields);
    let mut best: Option<(u8, AtomFieldSlotPlan)> = None;
    for layout in layouts {
        let Some(field_slots) = map_fields_to_layout(&layout.fields, fields) else {
            continue;
        };
        let arity = layout.fields.len();
        let Some(rank) = compatibility_rank(arity, fields.len(), &shape) else {
            continue;
        };
        let plan = AtomFieldSlotPlan {
            total_arity: arity,
            field_slots,
        };
        if best.as_ref().is_none_or(|(prev, _)| rank > *prev) {
            best = Some((rank, plan));
        }
    }
    best.map(|(_, plan)| plan)
}

fn map_fields_to_layout(schema: &[SymId], fields: &[PatField]) -> Option<Vec<usize>> {
    let schema_pos: FastHashMap<SymId, usize> =
        schema.iter().enumerate().map(|(i, &s)| (s, i)).collect();
    let mut slots = Vec::with_capacity(fields.len());
    let mut seen = FastHashSet::default();
    for f in fields {
        let pos = *schema_pos.get(&f.name)?;
        if !seen.insert(pos) {
            return None;
        }
        slots.push(pos);
    }
    Some(slots)
}

pub(crate) struct PayloadShape {
    pub(crate) is_any: bool,
    pub(crate) tuple_arities: Vec<usize>,
    pub(crate) has_non_tuple: bool,
    pub(crate) has_record: bool,
}

pub(crate) fn inspect_payload_shape(
    arena: &TypeArena,
    root: TypeId,
    fields: &[PatField],
) -> PayloadShape {
    let mut shape = PayloadShape {
        is_any: false,
        tuple_arities: Vec::new(),
        has_non_tuple: false,
        has_record: false,
    };
    let mut work = vec![root];
    while let Some(tid) = work.pop() {
        let head = peel_mu_head(arena, tid);
        match arena.get(head) {
            Some(TypeNode::Never) | None => {}
            Some(TypeNode::Any) => shape.is_any = true,
            Some(TypeNode::Union(arms)) => work.extend(arms.iter().copied()),
            Some(TypeNode::Tuple(elems)) => {
                if !shape.tuple_arities.contains(&elems.len()) {
                    shape.tuple_arities.push(elems.len());
                }
            }
            Some(TypeNode::Record(rec)) => {
                let record_has_pat_fields = !fields.is_empty()
                    && fields.iter().all(|f| {
                        rec.fields
                            .binary_search_by_key(&f.name, |rf| rf.name)
                            .is_ok()
                    });
                if record_has_pat_fields {
                    shape.has_record = true;
                } else {
                    shape.has_non_tuple = true;
                }
            }
            Some(_) => shape.has_non_tuple = true,
        }
    }
    shape
}

/// Returns `true` iff `root` contains any named-field atom pattern
/// (`#tag(a: p, ...)`), the sole construct requiring scrutinee type projection
/// during [`crate::match_pat::lower_ast_pat`].
pub(crate) fn pat_has_named_atom_fields(ast: &zed_syntax::ast::AstArena, root: PatId) -> bool {
    use zed_syntax::ast::Pat;
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Atom {
                fields, positional, ..
            } => {
                if !fields.is_empty() && positional.is_empty() {
                    return true;
                }
                stack.extend(positional.iter().copied());
                stack.extend(fields.iter().filter_map(|f| f.pat));
            }
            Pat::Tuple(items) | Pat::Or(items) => stack.extend(items.iter().copied()),
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                stack.extend(fields.iter().filter_map(|f| f.pat));
            }
            Pat::List { items, .. } => stack.extend(items.iter().copied()),
            _ => {}
        }
    }
    false
}

pub(crate) fn compatibility_rank(arity: usize, pat_len: usize, shape: &PayloadShape) -> Option<u8> {
    if arity >= 2 {
        if shape.tuple_arities.contains(&arity) {
            return Some(if arity == pat_len { 4 } else { 3 });
        }
        if shape.is_any {
            return Some(if arity == pat_len { 2 } else { 1 });
        }
        // Explicit record payloads (`#pt({ a: int, b: int })`) have no tuple
        // carrier and must fall through to `RecordGet` / `PatNode::Record`.
        return None;
    }
    if arity == 1 {
        if shape.has_non_tuple {
            return Some(4);
        }
        if shape.is_any {
            return Some(2);
        }
        if shape.tuple_arities.contains(&1) {
            return Some(3);
        }
        if shape.tuple_arities.is_empty() && !shape.has_record {
            return Some(1);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_kernel::Value;
    use zed_resolve::resolve_unit;
    use zed_span::FileId;
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    use crate::elab::lower_unit_to_kernel;
    use crate::{check_unit, standard_prelude_with_collections};

    fn check_and_eval_dot(src: &str) -> Value {
        let mut i = Interner::new();
        let p = parse_module_with_mode(FileId(0), src, &mut i, SyntaxMode::DotAssign);
        assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
        let pre = standard_prelude_with_collections(&mut i);
        let r = resolve_unit(&p.arena, &p.top_decls, &i, &pre);
        assert!(r.errors.is_empty(), "resolve: {:?}", r.errors);
        let t = check_unit(&p.arena, &p.top_decls, &r, &mut i, Some(src));
        assert!(!t.has_errors(), "check: {:?}", t.diags);
        let o = lower_unit_to_kernel(&p.arena, &p.top_decls, &r, &t, &i);
        assert!(o.is_ok(), "kernel lower: {:?}", o.err());
        o.ok()
            .and_then(|k| k.eval_entry(&mut i).ok().flatten())
            .unwrap_or(Value::Unit)
    }

    #[test]
    fn named_field_atoms_support_positional_named_reordered_and_explicit_record_patterns() {
        let src = r#"
struct Decl { line: int, tag: int }
type SpanErr = #fileTooLarge(name: Utf8String, len: int) | #one(decl: Decl) | #pt({ a: int, b: int }) | #none;
inspect(e: SpanErr) -> int = match e {
  #fileTooLarge(len: 0) -> 100, #fileTooLarge(len:, name:) -> len + name::len,
  #one(decl:) -> decl.line + decl.tag, #pt(a: 0, b:) -> b + 50, #pt(a:, b:) -> a + b, #none -> 0,
};
inspect_pos(e: SpanErr) -> int = match e {
  #fileTooLarge(name, len) -> len * 10 + name::len, #one(d) -> d.line * 10 + d.tag,
  #pt(r) -> r.a * 10 + r.b, #none -> 0,
};
inspect_any(v: Any) -> int = match v {
  #fileTooLarge(len: _, name: _) -> 1, #one(decl: _) -> 2, #syntaxError(pos: _) -> 3, _ -> 0,
};
main() -> int {
  a = inspect(#fileTooLarge(len: 5, name: "abc")); b = inspect(#fileTooLarge(name: "xy", len: 0));
  c = inspect(#one(decl: Decl(line: 3, tag: 4))); d = inspect(#pt({ a: 0, b: 7 }));
  e = inspect(#pt({ a: 2, b: 9 })); f = inspect_pos(#fileTooLarge("hi", 4));
  g = inspect_any(#fileTooLarge(len: 1, name: "z")); a + b + c + d + e + f + g
}
"#;
        assert_eq!(
            check_and_eval_dot(src),
            Value::Int(zed_num::Int::from(8 + 100 + 7 + 57 + 11 + 42 + 1))
        );
    }

    #[test]
    fn dot_assign_stmt_indexed_def_elaborates_and_evaluates_in_kernel() {
        let src = "sum_prefix(n: int) -> int { acc[i in 0..<n] = acc[i - 1] + i + 1 with acc[-1] = 0; acc[n - 1] else #notFound -> 0 }\nmain() -> int = sum_prefix(5);\n";
        assert_eq!(check_and_eval_dot(src), Value::Int(zed_num::Int::from(15)));
    }
}
