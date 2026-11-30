//! Concrete missing-case witness types, public queries, and surface formatting
//! (`R2-02` `union-narrow`).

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

/// Formats `witness` iteratively as valid Zed surface pattern syntax.
#[must_use]
pub fn format_witness(arena: &TypeArena, interner: &Interner, witness: &TypeWitness) -> String {
    let mut work = vec![FmtStep::Visit(witness)];
    let mut out: Vec<String> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            FmtStep::Visit(w) => push_fmt_node(arena, interner, w, &mut work, &mut out),
            FmtStep::FinishAtom(tag, is_multi_tuple) => {
                let inner = out.pop().unwrap_or_default();
                let name = interner.resolve(tag).unwrap_or("?");
                if is_multi_tuple {
                    out.push(format!("#{name}{inner}"));
                } else {
                    out.push(format!("#{name}({inner})"));
                }
            }
            FmtStep::FinishTuple(n) => {
                let start = out.len().saturating_sub(n);
                let parts: Vec<String> = out.drain(start..).collect();
                match parts.as_slice() {
                    [] => out.push("()".to_owned()),
                    [only] => out.push(format!("({only},)")),
                    many => out.push(format!("({})", many.join(", "))),
                }
            }
            FmtStep::FinishRecord(names) => {
                let start = out.len().saturating_sub(names.len());
                let vals: Vec<String> = out.drain(start..).collect();
                let parts: Vec<String> = names
                    .into_iter()
                    .zip(vals)
                    .map(|(sym, v)| format!("{}: {v}", interner.resolve(sym).unwrap_or("?")))
                    .collect();
                out.push(format!("{{ {} }}", parts.join(", ")));
            }
        }
    }
    out.pop().unwrap_or_default()
}

enum FmtStep<'a> {
    Visit(&'a TypeWitness),
    FinishAtom(SymId, bool),
    FinishTuple(usize),
    FinishRecord(Vec<SymId>),
}

fn push_fmt_node<'a>(
    arena: &TypeArena,
    interner: &Interner,
    w: &'a TypeWitness,
    work: &mut Vec<FmtStep<'a>>,
    out: &mut Vec<String>,
) {
    match w {
        TypeWitness::Unit => out.push("()".to_owned()),
        TypeWitness::Bool(true) => out.push("true".to_owned()),
        TypeWitness::Bool(false) => out.push("false".to_owned()),
        TypeWitness::Int(n) => out.push(n.to_string()),
        TypeWitness::Rat(r) => out.push(r.to_string()),
        TypeWitness::Float { kind, text } => {
            if text == "NaN" || text == "-inf" || text == "+inf" {
                out.push(format!("(_ is {})", kind.name()));
            } else {
                out.push(text.clone());
            }
        }
        TypeWitness::Str(s) => out.push(format!("{s:?}")),
        TypeWitness::Bytes => out.push("(_ is Bytes)".to_owned()),
        TypeWitness::Atom {
            name,
            payload: None,
        } => out.push(format!("#{}", interner.resolve(*name).unwrap_or("?"))),
        TypeWitness::Atom {
            name,
            payload: Some(inner),
        } => {
            let is_multi = matches!(inner.as_ref(), TypeWitness::Tuple(es) if es.len() > 1);
            work.push(FmtStep::FinishAtom(*name, is_multi));
            work.push(FmtStep::Visit(inner));
        }
        TypeWitness::AnyAtom => out.push("(_ is #_)".to_owned()),
        TypeWitness::Tuple(elems) => {
            work.push(FmtStep::FinishTuple(elems.len()));
            for e in elems.iter().rev() {
                work.push(FmtStep::Visit(e));
            }
        }
        TypeWitness::Record(fields) if fields.is_empty() => out.push("{}".to_owned()),
        TypeWitness::Record(fields) => {
            let names: Vec<SymId> = fields.iter().map(|(n, _)| *n).collect();
            work.push(FmtStep::FinishRecord(names));
            for (_, v) in fields.iter().rev() {
                work.push(FmtStep::Visit(v));
            }
        }
        TypeWitness::AnyRecord => out.push("{}".to_owned()),
        TypeWitness::TypedWild(ty) => {
            out.push(format!("(_ is {})", format_type(arena, interner, *ty)));
        }
    }
}
