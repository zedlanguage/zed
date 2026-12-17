//! Allocation-order-independent canonical member sorting for `Union`/`Inter`
//! `TyDoc` construction via lazy streaming lexicographic comparison (`S3-26`).
//!
//! Avoids calling `TyDoc::render()` at each nesting level so deeply nested
//! compound chains sort in `O(n log n)` total work and bytes rather than `O(n^2)`.

use std::cmp::Ordering;

use zed_domains::IntDomain;
use zed_intern::Interner;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::float_domain::{FloatDomain, FloatKind};
use crate::int_set::cmp_int_domain;
use crate::print_doc::{PREC_DIFF, TyDoc, wrap_if};

enum CursorFrame<'a> {
    Doc(&'a TyDoc),
    Seq(&'a [TyDoc]),
    Group {
        sep: &'static str,
        close: &'static str,
        parts: &'a [TyDoc],
    },
    Lit(&'static str),
}

struct DocCursor<'a> {
    stack: Vec<CursorFrame<'a>>,
    cur: &'a str,
}

impl<'a> DocCursor<'a> {
    fn new(root: &'a TyDoc) -> Self {
        Self {
            stack: vec![CursorFrame::Doc(root)],
            cur: "",
        }
    }

    fn push_seq(&mut self, parts: &'a [TyDoc]) {
        if let Some((first, rest)) = parts.split_first() {
            if !rest.is_empty() {
                self.stack.push(CursorFrame::Seq(rest));
            }
            self.stack.push(CursorFrame::Doc(first));
        }
    }

    fn refill(&mut self) {
        while self.cur.is_empty() {
            let Some(frame) = self.stack.pop() else {
                return;
            };
            match frame {
                CursorFrame::Lit(s) => self.cur = s,
                CursorFrame::Doc(TyDoc::Text(s)) => self.cur = s.as_str(),
                CursorFrame::Doc(TyDoc::Seq(parts)) => self.push_seq(parts.as_slice()),
                CursorFrame::Seq(parts) => self.push_seq(parts),
                CursorFrame::Doc(TyDoc::Paren(inner)) => {
                    self.stack.push(CursorFrame::Lit(")"));
                    self.stack.push(CursorFrame::Doc(inner));
                    self.cur = "(";
                }
                CursorFrame::Doc(TyDoc::Group {
                    open,
                    sep,
                    close,
                    parts,
                }) => {
                    if let Some((first, rest)) = parts.split_first() {
                        self.stack.push(CursorFrame::Group {
                            sep,
                            close,
                            parts: rest,
                        });
                        self.stack.push(CursorFrame::Doc(first));
                    } else if !close.is_empty() {
                        self.stack.push(CursorFrame::Lit(close));
                    }
                    self.cur = open;
                }
                CursorFrame::Group { sep, close, parts } => {
                    if let Some((first, rest)) = parts.split_first() {
                        self.stack.push(CursorFrame::Group {
                            sep,
                            close,
                            parts: rest,
                        });
                        self.stack.push(CursorFrame::Doc(first));
                        self.cur = sep;
                    } else {
                        self.cur = close;
                    }
                }
            }
        }
    }
}

/// Compares two [`TyDoc`] trees lexicographically by their rendered UTF-8 output
/// without allocating intermediate rendered strings.
pub(crate) fn cmp_doc_lex(a: &TyDoc, b: &TyDoc) -> Ordering {
    if let (TyDoc::Text(sa), TyDoc::Text(sb)) = (a, b) {
        return sa.cmp(sb);
    }
    let mut ca = DocCursor::new(a);
    let mut cb = DocCursor::new(b);
    loop {
        ca.refill();
        cb.refill();
        match (ca.cur.is_empty(), cb.cur.is_empty()) {
            (true, true) => return Ordering::Equal,
            (true, false) => return Ordering::Less,
            (false, true) => return Ordering::Greater,
            (false, false) => {
                let n = ca.cur.len().min(cb.cur.len());
                match ca.cur.as_bytes()[..n].cmp(&cb.cur.as_bytes()[..n]) {
                    Ordering::Equal => {
                        ca.cur = &ca.cur[n..];
                        cb.cur = &cb.cur[n..];
                    }
                    ord => return ord,
                }
            }
        }
    }
}

fn node_sort_rank(arena: &TypeArena, id: TypeId) -> u8 {
    let Some(node) = arena.get(id) else {
        return 255;
    };
    match node {
        TypeNode::Never => 0,
        TypeNode::Unit => 1,
        TypeNode::Bool | TypeNode::BoolLit(_) => 2,
        TypeNode::Int(_) => 3,
        TypeNode::Rat => 4,
        TypeNode::Float(fd) => match fd.kind() {
            FloatKind::F16 => 5,
            FloatKind::Bf16 => 6,
            FloatKind::F32 => 7,
            FloatKind::F64 => 8,
        },
        TypeNode::Utf8String => 9,
        TypeNode::Bytes => 10,
        TypeNode::Tuple(_) => 11,
        TypeNode::Record(_) => 12,
        TypeNode::Array { .. } => 13,
        TypeNode::Set(_) => 14,
        TypeNode::Morphism { .. } | TypeNode::BiMap { .. } => 15,
        TypeNode::Range { .. } => 16,
        TypeNode::Fn { .. } => 17,
        TypeNode::Inter(_) => 18,
        TypeNode::Diff(_, _) => 19,
        TypeNode::Neg(_) => 20,
        TypeNode::Union(_) => 21,
        TypeNode::Atom(_) => 22,
        TypeNode::AtomPayload { .. } => 23,
        TypeNode::AnyAtom => 24,
        TypeNode::Any => 25,
        TypeNode::Mu { .. } => 26,
        TypeNode::MuVar(_) => 27,
    }
}

enum SortKey<'a> {
    Unit,
    Int(&'a IntDomain),
    Float(FloatDomain),
    Atom(&'a str),
    AtomPayload(&'a str),
    Text,
}

fn make_sort_key<'a>(
    arena: &'a TypeArena,
    interner: &'a Interner,
    id: TypeId,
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
            SortKey::AtomPayload(interner.resolve(*tag).unwrap_or("?"))
        }
        _ => SortKey::Text,
    };
    (rank.min(28), key)
}

fn cmp_bucket_entry(a: &(SortKey<'_>, TyDoc), b: &(SortKey<'_>, TyDoc)) -> Ordering {
    match (&a.0, &b.0) {
        (SortKey::Unit, SortKey::Unit) => Ordering::Equal,
        (SortKey::Int(da), SortKey::Int(db)) => cmp_int_domain(da, db),
        (SortKey::Float(fa), SortKey::Float(fb)) => fa.cmp_canonical(*fb),
        (SortKey::Atom(sa), SortKey::Atom(sb)) => sa.cmp(sb),
        (SortKey::AtomPayload(ta), SortKey::AtomPayload(tb)) => {
            ta.cmp(tb).then_with(|| cmp_doc_lex(&a.1, &b.1))
        }
        (SortKey::Text, SortKey::Text) => cmp_doc_lex(&a.1, &b.1),
        _ => Ordering::Equal,
    }
}

pub(crate) fn finish_assoc_op(
    arena: &TypeArena,
    interner: &Interner,
    ids: &[TypeId],
    sep: &'static str,
    op_prec: u8,
    out: &mut Vec<(TyDoc, u8)>,
) {
    let start = out.len().saturating_sub(ids.len());
    let mut buckets: [Vec<(SortKey<'_>, TyDoc)>; 29] = std::array::from_fn(|_| Vec::new());
    for (&id, (doc, prec)) in ids.iter().zip(out.drain(start..)) {
        let need_paren = prec < op_prec || prec == PREC_DIFF;
        let wrapped = wrap_if(doc, need_paren);
        let (bucket, key) = make_sort_key(arena, interner, id);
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
