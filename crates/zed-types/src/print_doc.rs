//! Structured canonical type document IR ([`TyDoc`]), subtype diff report
//! ([`TypeDiffDoc`]), and scalar domain formatters.

use zed_domains::{Bound, CanonFloat, FloatInterval, IntDomain, Interval};
use zed_intern::{Interner, SymId};

use crate::arena::{TypeArena, TypeId, TypeNode, is_int_top};
use crate::carrier::Carrier;
use crate::error::TypeRefusal;
use crate::float_domain::{FloatDomain, FloatKind, format_float_endpoint};
use crate::record::{RecordField, RecordType};

pub(crate) const PREC_ARROW: u8 = 1;
pub(crate) const PREC_UNION: u8 = 2;
pub(crate) const PREC_INTER: u8 = 3;
pub(crate) const PREC_DIFF: u8 = 4;
pub(crate) const PREC_NOT: u8 = 5;
pub(crate) const PREC_ATOM: u8 = 6;

/// Structured type formatting document IR (zero string-sentinel hacks).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TyDoc {
    /// Atomic literal text fragment.
    Text(String),
    /// Adjacent sequence of sub-documents.
    Seq(Vec<Self>),
    /// Delimited separator-joined sequence (`open`, `parts.join(sep)`, `close`).
    Group {
        /// Opening delimiter (may be empty).
        open: &'static str,
        /// Separator between adjacent parts.
        sep: &'static str,
        /// Closing delimiter (may be empty).
        close: &'static str,
        /// Ordered child documents.
        parts: Vec<Self>,
    },
    /// Parenthesized sub-document `(<inner>)`.
    Paren(Box<Self>),
}

impl TyDoc {
    /// Computes the exact UTF-8 byte length of [`Self::render`] iteratively in
    /// `O(nodes)` time and `O(depth)` stack space.
    #[must_use]
    pub fn rendered_len(&self) -> usize {
        let mut total = 0usize;
        let mut stack: Vec<&Self> = vec![self];
        while let Some(doc) = stack.pop() {
            match doc {
                Self::Text(s) => total += s.len(),
                Self::Seq(parts) => stack.extend(parts.iter()),
                Self::Paren(inner) => {
                    total += 2;
                    stack.push(inner);
                }
                Self::Group {
                    open,
                    sep,
                    close,
                    parts,
                } => {
                    total += open.len() + close.len();
                    if parts.len() > 1 {
                        total += sep.len() * (parts.len() - 1);
                    }
                    stack.extend(parts.iter());
                }
            }
        }
        total
    }

    /// Iteratively renders this document tree into a canonical UTF-8 [`String`]
    /// using `O(depth)` stack space and a single output allocation.
    #[must_use]
    pub fn render(&self) -> String {
        if let Self::Text(s) = self {
            return s.clone();
        }
        let mut out = String::with_capacity(self.rendered_len());
        self.render_into(&mut out);
        out
    }

    pub(crate) fn render_into(&self, out: &mut String) {
        enum Item<'a> {
            Doc(&'a TyDoc),
            SeqRest(&'a [TyDoc]),
            GroupRest {
                sep: &'static str,
                close: &'static str,
                parts: &'a [TyDoc],
            },
            Lit(&'static str),
        }
        let mut stack: Vec<Item<'_>> = vec![Item::Doc(self)];
        while let Some(item) = stack.pop() {
            match item {
                Item::Lit(s) => out.push_str(s),
                Item::Doc(Self::Text(s)) => out.push_str(s),
                Item::Doc(Self::Seq(parts)) => {
                    if let Some((first, rest)) = parts.split_first() {
                        if !rest.is_empty() {
                            stack.push(Item::SeqRest(rest));
                        }
                        stack.push(Item::Doc(first));
                    }
                }
                Item::SeqRest(parts) => {
                    if let Some((first, rest)) = parts.split_first() {
                        if !rest.is_empty() {
                            stack.push(Item::SeqRest(rest));
                        }
                        stack.push(Item::Doc(first));
                    }
                }
                Item::Doc(Self::Paren(inner)) => {
                    stack.push(Item::Lit(")"));
                    stack.push(Item::Doc(inner));
                    out.push('(');
                }
                Item::Doc(Self::Group {
                    open,
                    sep,
                    close,
                    parts,
                }) => {
                    out.push_str(open);
                    if let Some((first, rest)) = parts.split_first() {
                        stack.push(Item::GroupRest {
                            sep,
                            close,
                            parts: rest,
                        });
                        stack.push(Item::Doc(first));
                    } else {
                        out.push_str(close);
                    }
                }
                Item::GroupRest { sep, close, parts } => {
                    if let Some((first, rest)) = parts.split_first() {
                        out.push_str(sep);
                        stack.push(Item::GroupRest {
                            sep,
                            close,
                            parts: rest,
                        });
                        stack.push(Item::Doc(first));
                    } else {
                        out.push_str(close);
                    }
                }
            }
        }
    }
}

/// Structured comparison report explaining a subtype check `found <: expected`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDiffDoc {
    /// Canonical formatted expected supertype.
    pub expected: String,
    /// Canonical formatted candidate subtype.
    pub found: String,
    /// Disjoint carriers present in `found` that cannot inhabit `expected`.
    pub extra_carriers: Vec<Carrier>,
    /// Semantic subtyping outcome (`Ok(true)` if `found <: expected`).
    pub verdict: Result<bool, TypeRefusal>,
}

impl TypeDiffDoc {
    /// Formats a plain-English summary line suitable for type diagnostics.
    #[must_use]
    pub fn summary(&self) -> String {
        match &self.verdict {
            Ok(true) => format!("`{}` satisfies `{}`", self.found, self.expected),
            Ok(false) => {
                if self.extra_carriers.is_empty() {
                    format!(
                        "expected `{}`, found `{}` (refinement or member mismatch)",
                        self.expected, self.found
                    )
                } else {
                    let extras: Vec<&str> = self.extra_carriers.iter().map(|c| c.name()).collect();
                    format!(
                        "expected `{}`, found `{}` (incompatible carriers: {})",
                        self.expected,
                        self.found,
                        extras.join(", ")
                    )
                }
            }
            Err(refusal) => format!(
                "could not verify `{}` against `{}`: {refusal}",
                self.found, self.expected
            ),
        }
    }
}

pub(crate) fn wrap_if(doc: TyDoc, parens: bool) -> TyDoc {
    if parens {
        TyDoc::Paren(Box::new(doc))
    } else {
        doc
    }
}

pub(crate) fn format_int_domain(dom: &IntDomain) -> String {
    if is_int_top(dom) {
        return "int".to_owned();
    }
    if let Some(set) = dom.finite_set() {
        let elems = set.as_slice();
        if elems.len() == 1 {
            return elems[0].to_string();
        }
        let parts: Vec<String> = elems.iter().map(ToString::to_string).collect();
        return format!("{{{}}}", parts.join(", "));
    }
    let iv_text = format_int_interval_inner(dom.interval());
    let cong = dom.congruence();
    if cong.is_top() {
        format!("int[{iv_text}]")
    } else if iv_text.is_empty() {
        format!("int[x mod {} == {}]", cong.modulus, cong.residue)
    } else {
        format!("int[{iv_text}, x mod {} == {}]", cong.modulus, cong.residue)
    }
}

fn format_int_interval_inner(iv: &Interval) -> String {
    match iv {
        Interval::Empty
        | Interval::Range {
            lo: Bound::NegInf,
            hi: Bound::PosInf,
        } => String::new(),
        Interval::Range { lo, hi } => {
            let lo_s = match lo {
                Bound::NegInf => String::new(),
                Bound::Finite(n) => n.to_string(),
                Bound::PosInf => "+inf".to_owned(),
            };
            let hi_s = match hi {
                Bound::PosInf => String::new(),
                Bound::Finite(n) => format!("={n}"),
                Bound::NegInf => "-inf".to_owned(),
            };
            format!("{lo_s}..{hi_s}")
        }
    }
}

pub(crate) fn format_float_domain(fd: FloatDomain) -> (String, u8) {
    match fd {
        FloatDomain::F16(iv) => format_float_iv("f16", iv),
        FloatDomain::Bf16(iv) => format_float_iv("bf16", iv),
        FloatDomain::F32(iv) => format_float_iv("f32", iv),
        FloatDomain::F64(iv) => format_float_iv("f64", iv),
    }
}

fn format_float_iv<F: CanonFloat>(name: &str, iv: FloatInterval<F>) -> (String, u8) {
    if iv == FloatInterval::top() {
        return (name.to_owned(), PREC_ATOM);
    }
    match (iv.bounds(), iv.may_nan()) {
        (None, false) => ("never".to_owned(), PREC_ATOM),
        (None, true) => (format!("{name}[NaN]"), PREC_ATOM),
        (Some((lo, hi)), may_nan) => {
            let range = if lo == F::neg_inf() && hi == F::pos_inf() {
                format!("{name}[!NaN]")
            } else if lo == F::neg_inf() {
                format!("{name}[..={}]", format_float_endpoint(hi))
            } else if hi == F::pos_inf() {
                format!("{name}[{}..]", format_float_endpoint(lo))
            } else {
                format!(
                    "{name}[{}..={}]",
                    format_float_endpoint(lo),
                    format_float_endpoint(hi)
                )
            };
            if may_nan {
                (format!("{range} | {name}[NaN]"), PREC_UNION)
            } else {
                (range, PREC_ATOM)
            }
        }
    }
}

pub(crate) fn node_sort_rank(arena: &TypeArena, id: TypeId) -> u8 {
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
        TypeNode::Morphism { .. } => 15,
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
    }
}

pub(crate) fn sorted_record_fields_for_print(
    rec: &RecordType,
    interner: &Interner,
) -> Vec<RecordField> {
    let mut sorted: Vec<RecordField> = rec.fields.to_vec();
    sorted.sort_by(|a, b| {
        interner
            .resolve(a.name)
            .unwrap_or("?")
            .cmp(interner.resolve(b.name).unwrap_or("?"))
    });
    sorted
}

pub(crate) fn finish_record_doc(
    interner: &Interner,
    names: &[SymId],
    open: bool,
    out: &mut Vec<(TyDoc, u8)>,
) {
    let start = out.len().saturating_sub(names.len());
    let val_docs: Vec<TyDoc> = out.drain(start..).map(|(d, _)| d).collect();
    let parts: Vec<TyDoc> = names
        .iter()
        .zip(val_docs)
        .map(|(&sym, val_doc)| {
            let fname = interner.resolve(sym).unwrap_or("?");
            TyDoc::Seq(vec![TyDoc::Text(format!("{fname}: ")), val_doc])
        })
        .collect();
    let (open_d, close_d) = if open { ("{ ", " }") } else { ("{| ", " |}") };
    out.push((
        TyDoc::Group {
            open: open_d,
            sep: ", ",
            close: close_d,
            parts,
        },
        PREC_ATOM,
    ));
}

fn pop_doc(out: &mut Vec<(TyDoc, u8)>) -> (TyDoc, u8) {
    if let Some(item) = out.pop() {
        item
    } else {
        (TyDoc::Text("<invalid-type>".to_owned()), PREC_ATOM)
    }
}

pub(crate) fn finish_array_doc(len: Option<&IntDomain>, out: &mut Vec<(TyDoc, u8)>) {
    let (elem, _) = pop_doc(out);
    let Some(dom) = len else {
        out.push((
            TyDoc::Group {
                open: "[",
                sep: "",
                close: "]",
                parts: vec![elem],
            },
            PREC_ATOM,
        ));
        return;
    };
    let len_suffix = if let Some(single) = dom.interval().as_singleton() {
        format!("; {single}]")
    } else {
        format!("; len {}]", format_int_interval_inner(dom.interval()))
    };
    out.push((
        TyDoc::Seq(vec![
            TyDoc::Text("[".to_owned()),
            elem,
            TyDoc::Text(len_suffix),
        ]),
        PREC_ATOM,
    ));
}

pub(crate) fn finish_range_doc(explicit_finite: bool, out: &mut Vec<(TyDoc, u8)>) {
    let (elem, _) = pop_doc(out);
    let close = if explicit_finite { ")[finite]" } else { ")" };
    out.push((
        TyDoc::Group {
            open: "Range(",
            sep: "",
            close,
            parts: vec![elem],
        },
        PREC_ATOM,
    ));
}

#[derive(Clone, Copy)]
pub(crate) enum MorphPrintKind {
    Map,
    Partial,
    Exact,
    TwoBound { finite: bool },
}

pub(crate) fn finish_morphism_doc(kind: MorphPrintKind, out: &mut Vec<(TyDoc, u8)>) {
    let (val_doc, _) = pop_doc(out);
    match kind {
        MorphPrintKind::Map => {
            let (key_doc, _) = pop_doc(out);
            out.push((
                TyDoc::Group {
                    open: "Map(",
                    sep: ", ",
                    close: ")",
                    parts: vec![key_doc, val_doc],
                },
                PREC_ATOM,
            ));
        }
        MorphPrintKind::Partial | MorphPrintKind::Exact => {
            let (key_doc, key_prec) = pop_doc(out);
            let key_wrapped = wrap_if(key_doc, key_prec <= PREC_ARROW);
            let arrow = if matches!(kind, MorphPrintKind::Partial) {
                " ->? "
            } else {
                " -> "
            };
            out.push((
                TyDoc::Seq(vec![key_wrapped, TyDoc::Text(arrow.to_owned()), val_doc]),
                PREC_ARROW,
            ));
        }
        MorphPrintKind::TwoBound { finite } => {
            let (perm_doc, perm_prec) = pop_doc(out);
            let (guar_doc, guar_prec) = pop_doc(out);
            if finite {
                let bounds = TyDoc::Seq(vec![
                    wrap_if(guar_doc, guar_prec <= PREC_ARROW),
                    TyDoc::Text(" .. ".to_owned()),
                    wrap_if(perm_doc, perm_prec <= PREC_ARROW),
                ]);
                out.push((
                    TyDoc::Group {
                        open: "Map(",
                        sep: ", ",
                        close: ")",
                        parts: vec![bounds, val_doc],
                    },
                    PREC_ATOM,
                ));
            } else {
                out.push((
                    TyDoc::Seq(vec![
                        wrap_if(guar_doc, guar_prec <= PREC_ARROW),
                        TyDoc::Text(" .. ".to_owned()),
                        wrap_if(perm_doc, perm_prec <= PREC_ARROW),
                        TyDoc::Text(" -> ".to_owned()),
                        val_doc,
                    ]),
                    PREC_ARROW,
                ));
            }
        }
    }
}
