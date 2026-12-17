//! Structured canonical type document IR ([`TyDoc`]), subtype diff report
//! ([`TypeDiffDoc`]), and scalar domain formatters.

use zed_domains::{Bound, CanonFloat, FloatInterval, IntDomain, Interval};
use zed_intern::{Interner, SymId};

use crate::arena::is_int_top;
use crate::carrier::Carrier;
use crate::error::TypeRefusal;
use crate::float_domain::{FloatDomain, format_float_endpoint};
use crate::record::{RecordField, RecordType};

pub(crate) const PREC_MU: u8 = 0;
pub(crate) const PREC_ARROW: u8 = 1;
pub(crate) const PREC_UNION: u8 = 2;
pub(crate) const PREC_INTER: u8 = 3;
pub(crate) const PREC_DIFF: u8 = 4;
pub(crate) const PREC_NOT: u8 = 5;
pub(crate) const PREC_ATOM: u8 = 6;

pub use crate::print_tydoc::TyDoc;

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
    format!("int[{}]", format_int_domain_constraint(dom))
}

fn format_int_domain_constraint(dom: &IntDomain) -> String {
    let iv_text = format_int_interval_inner(dom.interval());
    let cong = dom.congruence();
    if cong.is_top() {
        iv_text
    } else if iv_text.is_empty() {
        format!("x mod {} == {}", cong.modulus, cong.residue)
    } else {
        format!("{iv_text}, x mod {} == {}", cong.modulus, cong.residue)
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
    if !fd.may_nan() && is_exact_finite_float_domain(fd) {
        return (format!("{}[finite]", fd.kind().name()), PREC_ATOM);
    }
    match fd {
        FloatDomain::F16(iv) => format_float_iv("f16", iv),
        FloatDomain::Bf16(iv) => format_float_iv("bf16", iv),
        FloatDomain::F32(iv) => format_float_iv("f32", iv),
        FloatDomain::F64(iv) => format_float_iv("f64", iv),
    }
}

fn is_exact_finite_float_domain(fd: FloatDomain) -> bool {
    match (FloatDomain::top(fd.kind()).key_range(), fd.key_range()) {
        (Some((neg_inf, pos_inf)), Some((lo, hi))) => {
            lo == neg_inf.saturating_add(1) && hi == pos_inf.saturating_sub(1)
        }
        _ => false,
    }
}

fn format_float_iv<F: CanonFloat>(name: &str, iv: FloatInterval<F>) -> (String, u8) {
    if iv == FloatInterval::top() {
        return (name.to_owned(), PREC_ATOM);
    }
    match (iv.bounds(), iv.may_nan()) {
        (None, false) => ("never".to_owned(), PREC_ATOM),
        (None, true) => (format!("{name} \\ {name}[_..]"), PREC_DIFF),
        (Some((lo, hi)), may_nan) => {
            let range = if lo == F::neg_inf() && hi == F::pos_inf() {
                format!("{name}[_..]")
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
                (format!("{range} | ({name} \\ {name}[_..])"), PREC_UNION)
            } else {
                (range, PREC_ATOM)
            }
        }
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
    } else if let Some(set) = dom.finite_set() {
        let parts: Vec<String> = set.as_slice().iter().map(ToString::to_string).collect();
        format!("; len {{{}}}]", parts.join(", "))
    } else {
        format!("; len {}]", format_int_domain_constraint(dom))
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
    TwoBound,
    BiMap { total: bool },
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
        MorphPrintKind::Partial => {
            let (key_doc, key_prec) = pop_doc(out);
            let key_wrapped = wrap_if(key_doc, key_prec < PREC_NOT);
            out.push((
                TyDoc::Seq(vec![key_wrapped, TyDoc::Text(" ->? ".to_owned()), val_doc]),
                PREC_ARROW,
            ));
        }
        MorphPrintKind::TwoBound => {
            let (perm_doc, perm_prec) = pop_doc(out);
            let (guar_doc, guar_prec) = pop_doc(out);
            out.push((
                TyDoc::Seq(vec![
                    wrap_if(guar_doc, guar_prec < PREC_NOT),
                    TyDoc::Text(" .. ".to_owned()),
                    wrap_if(perm_doc, perm_prec < PREC_NOT),
                    TyDoc::Text(" -> ".to_owned()),
                    val_doc,
                ]),
                PREC_ARROW,
            ));
        }
        MorphPrintKind::BiMap { total } => {
            let (key_doc, key_prec) = pop_doc(out);
            let key_wrapped = wrap_if(key_doc, key_prec < PREC_NOT);
            let op = if total { " <-> " } else { " <->? " };
            out.push((
                TyDoc::Seq(vec![key_wrapped, TyDoc::Text(op.to_owned()), val_doc]),
                PREC_ARROW,
            ));
        }
    }
}
