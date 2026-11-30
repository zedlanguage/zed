//! Deterministic, allocation-order-independent Zed canonical type formatter
//! ([`build_ty_doc`], [`format_type`]) and subtype diff renderer
//! ([`format_type_diff`]).
//!
//! All traversals are strictly iterative (explicit work stack, zero native
//! recursion) and emit structured [`TyDoc`] trees with minimal parentheses and
//! zero Unicode sentinel characters.

use std::cmp::Ordering;

use zed_domains::IntDomain;
use zed_intern::{Interner, SymId};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::Carrier;
use crate::coll_rules::is_finite_type;
use crate::float_domain::FloatDomain;
use crate::int_set::cmp_int_domain;
use crate::print_doc::{
    MorphPrintKind, PREC_ARROW, PREC_ATOM, PREC_DIFF, PREC_INTER, PREC_NOT, PREC_UNION,
    finish_array_doc, finish_morphism_doc, finish_range_doc, finish_record_doc,
    format_float_domain, format_int_domain, node_sort_rank, sorted_record_fields_for_print,
    wrap_if,
};
pub use crate::print_doc::{TyDoc, TypeDiffDoc};
use crate::subtype::is_subtype;

/// Builds a canonical [`TyDoc`] for `id` with minimal parentheses and
/// allocation-order-independent `Union`/`Inter` sorting.
#[must_use]
pub fn build_ty_doc(arena: &TypeArena, interner: &Interner, id: TypeId) -> TyDoc {
    if arena.get(id).is_none() {
        return TyDoc::Text("<invalid-type>".to_owned());
    }
    let (doc, _) = build_doc_iterative(arena, interner, id);
    doc
}

/// Formats `id` in canonical Zed surface syntax (independent of arena `TypeId`
/// allocation order).
#[must_use]
pub fn format_type(arena: &TypeArena, interner: &Interner, id: TypeId) -> String {
    build_ty_doc(arena, interner, id).render()
}

/// Computes a structured [`TypeDiffDoc`] comparing `found` against `expected`.
#[must_use]
pub fn format_type_diff(
    arena: &TypeArena,
    interner: &Interner,
    expected: TypeId,
    found: TypeId,
) -> TypeDiffDoc {
    let expected_str = format_type(arena, interner, expected);
    let found_str = format_type(arena, interner, found);
    let extra_carriers: Vec<Carrier> = arena
        .carriers(found)
        .diff(arena.carriers(expected))
        .iter()
        .collect();
    let verdict = is_subtype(arena, found, expected);
    TypeDiffDoc {
        expected: expected_str,
        found: found_str,
        extra_carriers,
        verdict,
    }
}

impl TypeArena {
    /// Formats `id` in canonical Zed surface type notation.
    #[must_use]
    pub fn format_type(&self, id: TypeId, interner: &Interner) -> String {
        format_type(self, interner, id)
    }

    /// Builds a structured [`TyDoc`] for `id`.
    #[must_use]
    pub fn ty_doc(&self, id: TypeId, interner: &Interner) -> TyDoc {
        build_ty_doc(self, interner, id)
    }
}

enum BuildStep {
    Enter(TypeId),
    FinishAtomPayload(SymId),
    FinishTuple(usize),
    FinishRecord {
        names: Vec<SymId>,
        open: bool,
    },
    FinishFn {
        param_count: usize,
        single_tuple: bool,
    },
    FinishArray(Option<IntDomain>),
    FinishSet,
    FinishRange(bool),
    FinishMorphism(MorphPrintKind),
    FinishUnion(TypeId),
    FinishInter(TypeId),
    FinishNeg,
    FinishDiff {
        lhs_is_diff: bool,
    },
}

fn build_doc_iterative(arena: &TypeArena, interner: &Interner, root: TypeId) -> (TyDoc, u8) {
    let mut work: Vec<BuildStep> = vec![BuildStep::Enter(root)];
    let mut out: Vec<(TyDoc, u8)> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            BuildStep::Enter(id) => enter_node(arena, interner, id, &mut work, &mut out),
            BuildStep::FinishAtomPayload(tag) => finish_atom_payload(interner, tag, &mut out),
            BuildStep::FinishTuple(n) => finish_tuple(n, &mut out),
            BuildStep::FinishRecord { names, open } => {
                finish_record_doc(interner, &names, open, &mut out);
            }
            BuildStep::FinishFn {
                param_count,
                single_tuple,
            } => finish_fn(param_count, single_tuple, &mut out),
            BuildStep::FinishArray(len) => finish_array_doc(len.as_ref(), &mut out),
            BuildStep::FinishSet => finish_unary("Set(", ")", &mut out),
            BuildStep::FinishRange(exp_fin) => finish_range_doc(exp_fin, &mut out),
            BuildStep::FinishMorphism(kind) => finish_morphism_doc(kind, &mut out),
            BuildStep::FinishUnion(parent) => {
                if let Some(TypeNode::Union(ids)) = arena.get(parent) {
                    finish_assoc_op(arena, interner, ids, " | ", PREC_UNION, &mut out);
                }
            }
            BuildStep::FinishInter(parent) => {
                if let Some(TypeNode::Inter(ids)) = arena.get(parent) {
                    finish_assoc_op(arena, interner, ids, " & ", PREC_INTER, &mut out);
                }
            }
            BuildStep::FinishNeg => {
                let (inner, prec) = pop_doc(&mut out);
                let wrapped = wrap_if(inner, prec < PREC_NOT);
                out.push((
                    TyDoc::Seq(vec![TyDoc::Text("!".to_owned()), wrapped]),
                    PREC_NOT,
                ));
            }
            BuildStep::FinishDiff { lhs_is_diff } => {
                let (rhs, rhs_prec) = pop_doc(&mut out);
                let (lhs, lhs_prec) = pop_doc(&mut out);
                let lhs_w = wrap_if(lhs, !lhs_is_diff && lhs_prec < PREC_NOT);
                let rhs_w = wrap_if(rhs, rhs_prec < PREC_NOT);
                out.push((
                    TyDoc::Seq(vec![lhs_w, TyDoc::Text(" \\ ".to_owned()), rhs_w]),
                    PREC_DIFF,
                ));
            }
        }
    }
    pop_doc(&mut out)
}

fn pop_doc(out: &mut Vec<(TyDoc, u8)>) -> (TyDoc, u8) {
    out.pop()
        .unwrap_or_else(|| (TyDoc::Text("<invalid-type>".to_owned()), PREC_ATOM))
}

fn finish_atom_payload(interner: &Interner, tag: SymId, out: &mut Vec<(TyDoc, u8)>) {
    let (payload_doc, _) = pop_doc(out);
    let name = interner.resolve(tag).unwrap_or("?");
    out.push((
        TyDoc::Seq(vec![
            TyDoc::Text(format!("#{name}(")),
            payload_doc,
            TyDoc::Text(")".to_owned()),
        ]),
        PREC_ATOM,
    ));
}

fn finish_tuple(n: usize, out: &mut Vec<(TyDoc, u8)>) {
    let start = out.len().saturating_sub(n);
    let parts: Vec<TyDoc> = out.drain(start..).map(|(d, _)| d).collect();
    let doc = if parts.len() == 1 {
        TyDoc::Group {
            open: "(",
            sep: "",
            close: ",)",
            parts,
        }
    } else {
        TyDoc::Group {
            open: "(",
            sep: ", ",
            close: ")",
            parts,
        }
    };
    out.push((doc, PREC_ATOM));
}

fn finish_fn(param_count: usize, single_tuple: bool, out: &mut Vec<(TyDoc, u8)>) {
    let (ret_doc, _) = pop_doc(out);
    let start = out.len().saturating_sub(param_count);
    let params: Vec<TyDoc> = out.drain(start..).map(|(d, _)| d).collect();
    let sep = if single_tuple { "" } else { ", " };
    let param_doc = TyDoc::Group {
        open: "(",
        sep,
        close: ")",
        parts: params,
    };
    out.push((
        TyDoc::Seq(vec![param_doc, TyDoc::Text(" -> ".to_owned()), ret_doc]),
        PREC_ARROW,
    ));
}

fn finish_unary(open: &'static str, close: &'static str, out: &mut Vec<(TyDoc, u8)>) {
    let (elem, _) = pop_doc(out);
    out.push((
        TyDoc::Group {
            open,
            sep: "",
            close,
            parts: vec![elem],
        },
        PREC_ATOM,
    ));
}

fn enter_node(
    arena: &TypeArena,
    interner: &Interner,
    id: TypeId,
    work: &mut Vec<BuildStep>,
    out: &mut Vec<(TyDoc, u8)>,
) {
    let Some(node) = arena.get(id) else {
        out.push((TyDoc::Text("<invalid-type>".to_owned()), PREC_ATOM));
        return;
    };
    match node {
        TypeNode::Never => out.push((TyDoc::Text("never".to_owned()), PREC_ATOM)),
        TypeNode::Any => out.push((TyDoc::Text("any".to_owned()), PREC_ATOM)),
        TypeNode::Unit => out.push((TyDoc::Text("()".to_owned()), PREC_ATOM)),
        TypeNode::Bool => out.push((TyDoc::Text("bool".to_owned()), PREC_ATOM)),
        TypeNode::BoolLit(true) => out.push((TyDoc::Text("true".to_owned()), PREC_ATOM)),
        TypeNode::BoolLit(false) => out.push((TyDoc::Text("false".to_owned()), PREC_ATOM)),
        TypeNode::Int(dom) => out.push((TyDoc::Text(format_int_domain(dom)), PREC_ATOM)),
        TypeNode::Rat => out.push((TyDoc::Text("rat".to_owned()), PREC_ATOM)),
        TypeNode::Float(fd) => {
            let (text, prec) = format_float_domain(*fd);
            out.push((TyDoc::Text(text), prec));
        }
        TypeNode::Utf8String => out.push((TyDoc::Text("Utf8String".to_owned()), PREC_ATOM)),
        TypeNode::Bytes => out.push((TyDoc::Text("Bytes".to_owned()), PREC_ATOM)),
        TypeNode::AnyAtom => out.push((TyDoc::Text("#_".to_owned()), PREC_ATOM)),
        TypeNode::Atom(sym) => {
            let name = interner.resolve(*sym).unwrap_or("?");
            out.push((TyDoc::Text(format!("#{name}")), PREC_ATOM));
        }
        _ => enter_compound_node(arena, interner, id, node, work, out),
    }
}

fn enter_compound_node(
    arena: &TypeArena,
    interner: &Interner,
    id: TypeId,
    node: &TypeNode,
    work: &mut Vec<BuildStep>,
    out: &mut Vec<(TyDoc, u8)>,
) {
    match node {
        TypeNode::AtomPayload { tag, payload } => {
            if *payload == arena.any {
                let name = interner.resolve(*tag).unwrap_or("?");
                out.push((TyDoc::Text(format!("#{name}(..)")), PREC_ATOM));
            } else {
                work.push(BuildStep::FinishAtomPayload(*tag));
                work.push(BuildStep::Enter(*payload));
            }
        }
        TypeNode::Tuple(items) => {
            work.push(BuildStep::FinishTuple(items.len()));
            for &child in items.iter().rev() {
                work.push(BuildStep::Enter(child));
            }
        }
        TypeNode::Record(rec) if rec.fields.is_empty() => {
            out.push((
                TyDoc::Text(if rec.open { "{..}" } else { "{}" }.to_owned()),
                PREC_ATOM,
            ));
        }
        TypeNode::Record(rec) => {
            let sorted = sorted_record_fields_for_print(rec, interner);
            work.push(BuildStep::FinishRecord {
                names: sorted.iter().map(|f| f.name).collect(),
                open: rec.open,
            });
            for f in sorted.into_iter().rev() {
                work.push(BuildStep::Enter(f.ty));
            }
        }
        TypeNode::Fn { params, ret } => {
            let single_tuple =
                params.len() == 1 && matches!(arena.get(params[0]), Some(TypeNode::Tuple(_)));
            work.push(BuildStep::FinishFn {
                param_count: params.len(),
                single_tuple,
            });
            work.push(BuildStep::Enter(*ret));
            for &p in params.iter().rev() {
                work.push(BuildStep::Enter(p));
            }
        }
        _ => enter_container_or_bool_node(arena, id, node, work),
    }
}

fn enter_container_or_bool_node(
    arena: &TypeArena,
    id: TypeId,
    node: &TypeNode,
    work: &mut Vec<BuildStep>,
) {
    match node {
        TypeNode::Array { elem, len } => {
            work.push(BuildStep::FinishArray(len.clone()));
            work.push(BuildStep::Enter(*elem));
        }
        TypeNode::Set(elem) => {
            work.push(BuildStep::FinishSet);
            work.push(BuildStep::Enter(*elem));
        }
        TypeNode::Range { elem, finite } => {
            let explicit_finite = *finite && !is_finite_type(arena, *elem);
            work.push(BuildStep::FinishRange(explicit_finite));
            work.push(BuildStep::Enter(*elem));
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        } => {
            if *guarantee == arena.never {
                let kind = if *finite {
                    MorphPrintKind::Map
                } else {
                    MorphPrintKind::Partial
                };
                work.push(BuildStep::FinishMorphism(kind));
                work.push(BuildStep::Enter(*val));
                work.push(BuildStep::Enter(*permission));
            } else if *guarantee == *permission && !*finite {
                work.push(BuildStep::FinishMorphism(MorphPrintKind::Exact));
                work.push(BuildStep::Enter(*val));
                work.push(BuildStep::Enter(*guarantee));
            } else {
                work.push(BuildStep::FinishMorphism(MorphPrintKind::TwoBound {
                    finite: *finite,
                }));
                work.push(BuildStep::Enter(*val));
                work.push(BuildStep::Enter(*permission));
                work.push(BuildStep::Enter(*guarantee));
            }
        }
        TypeNode::Union(items) => {
            work.push(BuildStep::FinishUnion(id));
            for &child in items.iter().rev() {
                work.push(BuildStep::Enter(child));
            }
        }
        TypeNode::Inter(items) => {
            work.push(BuildStep::FinishInter(id));
            for &child in items.iter().rev() {
                work.push(BuildStep::Enter(child));
            }
        }
        TypeNode::Neg(inner) => {
            work.push(BuildStep::FinishNeg);
            work.push(BuildStep::Enter(*inner));
        }
        TypeNode::Diff(lhs, rhs) => {
            let lhs_is_diff = matches!(arena.get(*lhs), Some(TypeNode::Diff(_, _)));
            work.push(BuildStep::FinishDiff { lhs_is_diff });
            work.push(BuildStep::Enter(*rhs));
            work.push(BuildStep::Enter(*lhs));
        }
        _ => {}
    }
}

enum SortKey<'a> {
    Unit,
    Int(&'a IntDomain),
    Float(FloatDomain),
    Atom(&'a str),
    AtomPayload(&'a str, Option<String>),
    Text(Option<String>),
}

fn make_sort_key<'a>(
    arena: &'a TypeArena,
    interner: &'a Interner,
    id: TypeId,
    doc: &TyDoc,
) -> (usize, SortKey<'a>) {
    let rank = usize::from(node_sort_rank(arena, id));
    let key = match arena.get(id) {
        Some(
            TypeNode::Never
            | TypeNode::Unit
            | TypeNode::Rat
            | TypeNode::Utf8String
            | TypeNode::Bytes
            | TypeNode::AnyAtom
            | TypeNode::Any,
        ) => SortKey::Unit,
        Some(TypeNode::Int(dom)) => SortKey::Int(dom),
        Some(TypeNode::Float(fd)) => SortKey::Float(*fd),
        Some(TypeNode::Atom(sym)) => SortKey::Atom(interner.resolve(*sym).unwrap_or("?")),
        Some(TypeNode::AtomPayload { tag, .. }) => {
            let name = interner.resolve(*tag).unwrap_or("?");
            let rendered = (!matches!(doc, TyDoc::Text(_))).then(|| doc.render());
            SortKey::AtomPayload(name, rendered)
        }
        _ => {
            let rendered = (!matches!(doc, TyDoc::Text(_))).then(|| doc.render());
            SortKey::Text(rendered)
        }
    };
    (rank.min(26), key)
}

fn doc_text<'a>(doc: &'a TyDoc, rendered: &'a Option<String>) -> &'a str {
    if let Some(s) = rendered.as_deref() {
        s
    } else if let TyDoc::Text(s) = doc {
        s.as_str()
    } else {
        ""
    }
}

fn cmp_bucket_entry(a: &(SortKey<'_>, TyDoc), b: &(SortKey<'_>, TyDoc)) -> Ordering {
    match (&a.0, &b.0) {
        (SortKey::Unit, SortKey::Unit) => Ordering::Equal,
        (SortKey::Int(da), SortKey::Int(db)) => cmp_int_domain(da, db),
        (SortKey::Float(fa), SortKey::Float(fb)) => fa.cmp_canonical(*fb),
        (SortKey::Atom(sa), SortKey::Atom(sb)) => sa.cmp(sb),
        (SortKey::AtomPayload(ta, ra), SortKey::AtomPayload(tb, rb)) => ta
            .cmp(tb)
            .then_with(|| doc_text(&a.1, ra).cmp(doc_text(&b.1, rb))),
        (SortKey::Text(ra), SortKey::Text(rb)) => doc_text(&a.1, ra).cmp(doc_text(&b.1, rb)),
        _ => Ordering::Equal,
    }
}

fn finish_assoc_op(
    arena: &TypeArena,
    interner: &Interner,
    ids: &[TypeId],
    sep: &'static str,
    op_prec: u8,
    out: &mut Vec<(TyDoc, u8)>,
) {
    let start = out.len().saturating_sub(ids.len());
    let mut buckets: [Vec<(SortKey<'_>, TyDoc)>; 27] = std::array::from_fn(|_| Vec::new());
    for (&id, (doc, prec)) in ids.iter().zip(out.drain(start..)) {
        let need_paren = prec < op_prec || prec == PREC_DIFF;
        let wrapped = wrap_if(doc, need_paren);
        let (bucket, key) = make_sort_key(arena, interner, id, &wrapped);
        buckets[bucket].push((key, wrapped));
    }
    let mut parts = Vec::with_capacity(ids.len());
    for mut bucket in buckets {
        if bucket.len() > 1 {
            bucket.sort_by(cmp_bucket_entry);
        }
        parts.extend(bucket.into_iter().map(|(_, doc)| doc));
    }
    out.push((
        TyDoc::Group {
            open: "",
            sep,
            close: "",
            parts,
        },
        op_prec,
    ));
}
