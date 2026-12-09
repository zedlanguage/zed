//! Concrete missing-case witness types, public queries, and surface formatting
//! (`R2-02` `union-narrow`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};

use crate::arena::{TypeArena, TypeId};
use crate::error::TypeRefusal;
use crate::float_domain::FloatKind;
use crate::print::format_type;
use crate::union_witness_compound::witness_to_exact_type;
use crate::union_witness_synth::synth_witness_iter;

/// Concrete missing-case witness synthesized from an uninhabited-check residue.
///
/// Uses iterative [`Drop`], [`Clone`], and [`PartialEq`] implementations so
/// deeply nested compound witnesses never recurse on the native stack.
#[derive(Debug, Eq)]
pub enum TypeWitness {
    /// Unit literal `()`.
    Unit,
    /// Boolean literal `true` or `false`.
    Bool(bool),
    /// Exact integer literal.
    Int(Int),
    /// Exact rational literal.
    Rat(Rat),
    /// Concrete IEEE floating-point literal (or `NaN`).
    Float {
        /// IEEE precision.
        kind: FloatKind,
        /// Rendered surface literal text (`"0.0"`, `"-1.0"`, `"NaN"`, etc.).
        text: String,
    },
    /// Concrete UTF-8 string literal.
    Str(String),
    /// Arbitrary `Bytes` value (`(_ is Bytes)`).
    Bytes,
    /// Bare atom `#name` or payload-carrying atom `#name(payload)`.
    Atom {
        /// Interned atom tag name.
        name: SymId,
        /// Optional concrete payload witness.
        payload: Option<Box<Self>>,
    },
    /// Any remaining atom outside a finite excluded set (`(_ is #_)`).
    AnyAtom,
    /// Fixed-arity tuple of concrete element witnesses.
    Tuple(Vec<Self>),
    /// Structural record with concrete field witnesses.
    Record(Vec<(SymId, Self)>),
    /// Any structural record (`{}`).
    AnyRecord,
    /// Typed wildcard fallback for function/array/set/map or opaque carriers.
    TypedWild(TypeId),
}

impl Drop for TypeWitness {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        drain_witness_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_witness_children(&mut node, &mut stack);
        }
    }
}

fn drain_witness_children(w: &mut TypeWitness, stack: &mut Vec<TypeWitness>) {
    match w {
        TypeWitness::Atom { payload, .. } => {
            if let Some(inner) = payload.take() {
                stack.push(*inner);
            }
        }
        TypeWitness::Tuple(elems) => stack.append(elems),
        TypeWitness::Record(fields) => stack.extend(fields.drain(..).map(|(_, v)| v)),
        _ => {}
    }
}

impl PartialEq for TypeWitness {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (Self::Unit, Self::Unit)
                | (Self::Bytes, Self::Bytes)
                | (Self::AnyAtom, Self::AnyAtom)
                | (Self::AnyRecord, Self::AnyRecord) => {}
                (Self::Bool(x), Self::Bool(y)) if x == y => {}
                (Self::Int(x), Self::Int(y)) if x == y => {}
                (Self::Rat(x), Self::Rat(y)) if x == y => {}
                (Self::Float { kind: k1, text: t1 }, Self::Float { kind: k2, text: t2 })
                    if k1 == k2 && t1 == t2 => {}
                (Self::Str(x), Self::Str(y)) if x == y => {}
                (Self::TypedWild(x), Self::TypedWild(y)) if x == y => {}
                (
                    Self::Atom {
                        name: n1,
                        payload: p1,
                    },
                    Self::Atom {
                        name: n2,
                        payload: p2,
                    },
                ) if n1 == n2 => match (p1, p2) {
                    (None, None) => {}
                    (Some(x), Some(y)) => stack.push((x, y)),
                    _ => return false,
                },
                (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                    stack.extend(xs.iter().zip(ys.iter()));
                }
                (Self::Record(xs), Self::Record(ys)) if xs.len() == ys.len() => {
                    for ((k1, v1), (k2, v2)) in xs.iter().zip(ys.iter()) {
                        if k1 != k2 {
                            return false;
                        }
                        stack.push((v1, v2));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Clone for TypeWitness {
    fn clone(&self) -> Self {
        enum Step<'a> {
            Enter(&'a TypeWitness),
            FinishAtom(SymId),
            FinishTuple(usize),
            FinishRecord(Vec<SymId>),
        }
        let mut work = vec![Step::Enter(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(Self::Unit) => out.push(Self::Unit),
                Step::Enter(Self::Bool(b)) => out.push(Self::Bool(*b)),
                Step::Enter(Self::Int(n)) => out.push(Self::Int(n.clone())),
                Step::Enter(Self::Rat(r)) => out.push(Self::Rat(r.clone())),
                Step::Enter(Self::Float { kind, text }) => out.push(Self::Float {
                    kind: *kind,
                    text: text.clone(),
                }),
                Step::Enter(Self::Str(s)) => out.push(Self::Str(s.clone())),
                Step::Enter(Self::Bytes) => out.push(Self::Bytes),
                Step::Enter(Self::AnyAtom) => out.push(Self::AnyAtom),
                Step::Enter(Self::AnyRecord) => out.push(Self::AnyRecord),
                Step::Enter(Self::TypedWild(id)) => out.push(Self::TypedWild(*id)),
                Step::Enter(Self::Atom {
                    name,
                    payload: None,
                }) => out.push(Self::Atom {
                    name: *name,
                    payload: None,
                }),
                Step::Enter(Self::Atom {
                    name,
                    payload: Some(inner),
                }) => {
                    work.push(Step::FinishAtom(*name));
                    work.push(Step::Enter(inner));
                }
                Step::Enter(Self::Tuple(elems)) => {
                    work.push(Step::FinishTuple(elems.len()));
                    for e in elems.iter().rev() {
                        work.push(Step::Enter(e));
                    }
                }
                Step::Enter(Self::Record(fields)) => {
                    let names: Vec<SymId> = fields.iter().map(|(n, _)| *n).collect();
                    work.push(Step::FinishRecord(names));
                    for (_, v) in fields.iter().rev() {
                        work.push(Step::Enter(v));
                    }
                }
                Step::FinishAtom(name) => {
                    let inner = out.pop().unwrap_or(Self::Unit);
                    out.push(Self::Atom {
                        name,
                        payload: Some(Box::new(inner)),
                    });
                }
                Step::FinishTuple(n) => {
                    let start = out.len().saturating_sub(n);
                    let elems: Vec<Self> = out.drain(start..).collect();
                    out.push(Self::Tuple(elems));
                }
                Step::FinishRecord(names) => {
                    let start = out.len().saturating_sub(names.len());
                    let fields: Vec<(SymId, Self)> =
                        names.into_iter().zip(out.drain(start..)).collect();
                    out.push(Self::Record(fields));
                }
            }
        }
        out.pop().unwrap_or(Self::Unit)
    }
}

/// Optional literal exclusions already matched by earlier arms so synthesized
/// string/rational witnesses avoid duplicating matched literals.
#[derive(Clone, Copy, Debug)]
pub struct WitnessHints<'a> {
    /// Interned string literals already covered by earlier unguarded arms.
    pub excluded_strs: &'a FastHashSet<SymId>,
    /// Rational literals already covered by earlier unguarded arms.
    pub excluded_rats: &'a [Rat],
}

/// Synthesizes one concrete witness from `ty`, returning `Ok(None)` iff `ty` is
/// semantically empty.
pub fn find_witness(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
) -> Result<Option<TypeWitness>, TypeRefusal> {
    let empty_strs = FastHashSet::default();
    let hints = WitnessHints {
        excluded_strs: &empty_strs,
        excluded_rats: &[],
    };
    let mut out = find_witnesses_with_hints(arena, interner, ty, &hints, 1)?;
    Ok(out.pop())
}

/// Synthesizes up to `max` distinct concrete witnesses from `ty`.
pub fn find_witnesses(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    max: usize,
) -> Result<Vec<TypeWitness>, TypeRefusal> {
    let empty_strs = FastHashSet::default();
    let hints = WitnessHints {
        excluded_strs: &empty_strs,
        excluded_rats: &[],
    };
    find_witnesses_with_hints(arena, interner, ty, &hints, max)
}

/// Synthesizes up to `max` distinct concrete witnesses from `ty`, avoiding
/// string/rational literals listed in `hints`.
pub fn find_witnesses_with_hints(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    hints: &WitnessHints<'_>,
    max: usize,
) -> Result<Vec<TypeWitness>, TypeRefusal> {
    arena.check_capacity()?;
    if max == 0 || ty == arena.never {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    let mut cur = ty;
    for _ in 0..max {
        let Some(w) = synth_witness_iter(arena, interner, cur, hints)? else {
            break;
        };
        let sub_ty = witness_to_exact_type(arena, &w);
        if !out.contains(&w) {
            out.push(w);
        }
        if let Some(st) = sub_ty {
            let next = arena.diff(cur, st);
            if next == cur {
                break;
            }
            cur = next;
        } else {
            break;
        }
    }
    Ok(out)
}

/// Formats `witness` iteratively as valid Zed surface pattern syntax in
/// `O(output_len)` time and heap bytes via a single top-down buffer pass.
#[must_use]
pub fn format_witness(arena: &TypeArena, interner: &Interner, witness: &TypeWitness) -> String {
    use std::fmt::Write as _;

    let mut work = vec![FmtStep::Visit(witness)];
    let mut buf = String::new();
    while let Some(step) = work.pop() {
        match step {
            FmtStep::Visit(w) => push_fmt_node(arena, interner, w, &mut work, &mut buf),
            FmtStep::Str(text) => buf.push_str(text),
            FmtStep::FieldPrefix(sym) => {
                let _ = write!(buf, "{}: ", interner.resolve(sym).unwrap_or("?"));
            }
        }
    }
    buf
}

enum FmtStep<'a> {
    Visit(&'a TypeWitness),
    Str(&'static str),
    FieldPrefix(SymId),
}

/// Scale a reduced fraction to an integer over a power of ten. A factor other
/// than two or five in the denominator has no finite decimal spelling.
fn rat_pattern(r: &Rat) -> Option<String> {
    if r.is_integer() {
        return Some(r.to_string());
    }
    let mut den = r.den();
    let mut digits = r.num_ref().abs();
    let mut places = 0;
    while den != Int::one() {
        let factor = den.gcd(&Int::from(10));
        if factor == Int::one() {
            return None;
        }
        den = den.div_euclid(&factor).ok()?;
        digits = digits.mul(&Int::from(10).div_euclid(&factor).ok()?);
        places += 1;
    }
    let text = digits.to_string();
    let split = text.len().saturating_sub(places);
    let sign = if r.num_ref().is_negative() { "-" } else { "" };
    let whole = if split == 0 { "0" } else { &text[..split] };
    let pad = "0".repeat(places.saturating_sub(text.len()));
    Some(format!("{sign}{whole}.{pad}{}r", &text[split..]))
}

fn push_fmt_node<'a>(
    arena: &TypeArena,
    interner: &Interner,
    w: &'a TypeWitness,
    work: &mut Vec<FmtStep<'a>>,
    buf: &mut String,
) {
    use std::fmt::Write as _;

    match w {
        TypeWitness::Unit => buf.push_str("()"),
        TypeWitness::Bool(true) => buf.push_str("true"),
        TypeWitness::Bool(false) => buf.push_str("false"),
        TypeWitness::Int(n) => {
            let _ = write!(buf, "{n}");
        }
        TypeWitness::Rat(r) => {
            buf.push_str(&rat_pattern(r).unwrap_or_else(|| "(is rat)".to_owned()));
        }
        TypeWitness::Float { kind, text } => {
            if text == "NaN" || text == "-inf" || text == "+inf" {
                let _ = write!(buf, "(_ is {})", kind.name());
            } else {
                buf.push_str(text);
                if *kind != FloatKind::F64 {
                    buf.push_str(kind.name());
                }
            }
        }
        TypeWitness::Str(s) => {
            let _ = write!(buf, "{s:?}");
        }
        TypeWitness::Bytes => buf.push_str("(_ is Bytes)"),
        TypeWitness::Atom {
            name,
            payload: None,
        } => {
            buf.push('#');
            buf.push_str(interner.resolve(*name).unwrap_or("?"));
        }
        TypeWitness::Atom {
            name,
            payload: Some(inner),
        } => {
            let is_multi = matches!(inner.as_ref(), TypeWitness::Tuple(es) if es.len() > 1);
            buf.push('#');
            buf.push_str(interner.resolve(*name).unwrap_or("?"));
            if !is_multi {
                buf.push('(');
                work.push(FmtStep::Str(")"));
            }
            work.push(FmtStep::Visit(inner));
        }
        TypeWitness::AnyAtom => buf.push_str("(_ is #_)"),
        TypeWitness::Tuple(elems) => push_fmt_tuple(elems, work, buf),
        TypeWitness::Record(fields) => push_fmt_record(fields, work, buf),
        TypeWitness::AnyRecord => buf.push_str("{}"),
        TypeWitness::TypedWild(ty) => {
            let _ = write!(buf, "(_ is {})", format_type(arena, interner, *ty));
        }
    }
}

fn push_fmt_tuple<'a>(elems: &'a [TypeWitness], work: &mut Vec<FmtStep<'a>>, buf: &mut String) {
    match elems {
        [] => buf.push_str("()"),
        [only] => {
            buf.push('(');
            work.push(FmtStep::Str(",)"));
            work.push(FmtStep::Visit(only));
        }
        many => {
            buf.push('(');
            work.push(FmtStep::Str(")"));
            for (i, e) in many.iter().enumerate().rev() {
                work.push(FmtStep::Visit(e));
                if i > 0 {
                    work.push(FmtStep::Str(", "));
                }
            }
        }
    }
}

fn push_fmt_record<'a>(
    fields: &'a [(SymId, TypeWitness)],
    work: &mut Vec<FmtStep<'a>>,
    buf: &mut String,
) {
    if fields.is_empty() {
        buf.push_str("{}");
        return;
    }
    buf.push_str("{ ");
    work.push(FmtStep::Str(" }"));
    for (i, (sym, v)) in fields.iter().enumerate().rev() {
        work.push(FmtStep::Visit(v));
        work.push(FmtStep::FieldPrefix(*sym));
        if i > 0 {
            work.push(FmtStep::Str(", "));
        }
    }
}
