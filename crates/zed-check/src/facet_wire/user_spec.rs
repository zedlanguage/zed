//! Builds a declared user facet's transfer tables and checks its laws
//! (`design/04-04 §2.2`).
//!
//! The checker evaluates the facet's `transfer` lambda (see [`super::user_eval`])
//! on every operator and every tuple of lattice elements, giving finite
//! tables. It evaluates `holds`, `evalUnary`, and `evalBinary` over the
//! sample integers `-8..=8` and every value one operator reaches from them,
//! then runs the existing law check ([`UserFacetChecker::register_user_facet`]):
//! lattice laws and transfer monotonicity exhaustively, and `holds` soundness
//! over the samples. Because the samples do not cover every `int`, a facet
//! that passes gets proof grade `Unproved`, so its facts reject programs but
//! license no rewrite; elaboration erases them.

#![forbid(unsafe_code)]

use std::fmt;
use std::ops::RangeInclusive;

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId};
use zed_types::{
    FacetDef, FacetDefInput, FacetKind, FacetOpBinary, FacetOpUnary, FacetRegistry, FacetTarget,
    FiniteLattice, PrintedForm, TransferClass, TypeChangeKind,
};

use super::user_eval::{Eval, EvalErr, Val};
use crate::facet::{
    CheckerStageProfile, E_FACET_DECL_INVALID, E_FACET_UNCHECKABLE, FiniteFacetSpec, ProofGrade,
};
use crate::unit_check::UserFacetChecker;

/// The `UnaryOp` atoms of `design/04-04 §2.2`, in [`FacetOpUnary`] order.
pub(super) const UNARY_OPS: [(FacetOpUnary, &str); 3] = [
    (FacetOpUnary::Neg, "neg"),
    (FacetOpUnary::Abs, "abs"),
    (FacetOpUnary::Not, "not"),
];

/// The `BinaryOp` atoms of `design/04-04 §2.2`, in [`FacetOpBinary`] order.
pub(super) const BINARY_OPS: [(FacetOpBinary, &str); 7] = [
    (FacetOpBinary::Add, "add"),
    (FacetOpBinary::Sub, "sub"),
    (FacetOpBinary::Mul, "mul"),
    (FacetOpBinary::Div, "div"),
    (FacetOpBinary::Mod, "mod"),
    (FacetOpBinary::And, "and"),
    (FacetOpBinary::Or, "or"),
];

/// `Facet` fields the checker evaluates; any other field is rejected.
const EVALUATED_FIELDS: &[&str] = &[
    "kind",
    "lattice",
    "holds",
    "transfer",
    "evalUnary",
    "evalBinary",
];

/// Sample integers for the `holds` soundness laws.
const SAMPLES: RangeInclusive<i64> = -8..=8;

/// Upper bound on user-declared facet lattice elements to prevent `O(n^2)` DoS (CHK-S-11).
const MAX_USER_FACET_ELEMS: usize = 64;

/// The parsed form of `name: Facet(E, V) = Facet(...)`.
pub(super) struct DeclForm {
    pub(super) name: SymId,
    pub(super) kind: FacetKind,
    /// Lattice elements in `flat([...], top:)` order, top last.
    pub(super) atoms: Vec<SymId>,
    /// `(field, value, argument span)` in source order.
    pub(super) fields: Vec<(&'static str, ExprId, Span)>,
    /// `V` is `int`.
    pub(super) v_int: bool,
    pub(super) span: Span,
}

impl DeclForm {
    fn field(&self, name: &str) -> Option<ExprId> {
        self.fields.iter().find(|f| f.0 == name).map(|f| f.1)
    }
}

/// An accepted user facet: its flat lattice and transfer tables.
pub(super) struct UserFacet {
    pub(super) kind: FacetKind,
    pub(super) atoms: Vec<SymId>,
    pub(super) holds: Option<ExprId>,
    un: Vec<u16>,
    bin: Vec<u16>,
}

impl UserFacet {
    pub(super) fn top(&self) -> u16 {
        u16::try_from(self.atoms.len().saturating_sub(1)).unwrap_or(u16::MAX)
    }

    pub(super) fn le(&self, a: u16, b: u16) -> bool {
        a == b || b == self.top()
    }

    pub(super) fn join(&self, a: u16, b: u16) -> u16 {
        if a == b { a } else { self.top() }
    }

    pub(super) fn unary(&self, op: FacetOpUnary, a: u16) -> u16 {
        self.un[op as usize * self.atoms.len() + usize::from(a)]
    }

    pub(super) fn binary(&self, op: FacetOpBinary, a: u16, b: u16) -> u16 {
        let n = self.atoms.len();
        self.bin[(op as usize * n + usize::from(a)) * n + usize::from(b)]
    }

    pub(super) fn elem(&self, atom: SymId) -> Option<u16> {
        self.atoms
            .iter()
            .position(|&a| a == atom)
            .and_then(|i| u16::try_from(i).ok())
    }
}

/// A carrier value in the law check. `NoValue` is the result of an operation
/// without a value (`div` by zero), about which every fact holds vacuously.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IntV {
    Int(i64),
    NoValue,
}

impl fmt::Display for IntV {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(i) => write!(f, "{i}"),
            Self::NoValue => write!(f, "no value"),
        }
    }
}

/// Builds and law-checks the facet `form` declares.
pub(super) fn build_user_facet(
    ast: &AstArena,
    interner: &Interner,
    form: &DeclForm,
) -> Result<UserFacet, Vec<DiagDoc>> {
    check_fields(form)?;
    if form.atoms.len() > MAX_USER_FACET_ELEMS {
        return Err(vec![*decl_err(
            form.span,
            format!(
                "user facet lattice has {} elements, exceeding the limit of {MAX_USER_FACET_ELEMS}",
                form.atoms.len()
            ),
        )]);
    }
    let names: Vec<&str> = form
        .atoms
        .iter()
        .map(|&a| interner.resolve(a).unwrap_or_default())
        .collect();
    let mut ev = Eval::new(ast, interner);
    let (un, bin) = transfer_tables(&mut ev, form, &names).map_err(one_err)?;
    let (eu, eb) = eval_tables(&mut ev, form).map_err(one_err)?;
    let holds = match form.field("holds") {
        Some(lam) => {
            Some(holds_table(&mut ev, (lam, form.span), &names, &eu, &eb).map_err(one_err)?)
        }
        None => None,
    };
    let facet = UserFacet {
        kind: form.kind,
        atoms: form.atoms.clone(),
        holds: form.field("holds"),
        un,
        bin,
    };
    let def = facet_def(form, &names, interner, holds.is_some()).map_err(one_err)?;
    let spec = law_spec(def, &facet, (eu, eb), holds);
    let stage = CheckerStageProfile {
        name: spec.def.name.clone(),
        is_evidence: form.kind == FacetKind::Evidence,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::CheckedExhaustive,
        span: form.span,
    };
    let mut reg = FacetRegistry::with_prelude();
    UserFacetChecker::with_prelude(&reg).register_user_facet(&mut reg, &spec, &stage)?;
    Ok(facet)
}

fn check_fields(form: &DeclForm) -> Result<(), Vec<DiagDoc>> {
    if let Some(&(f, _, span)) = form
        .fields
        .iter()
        .find(|f| !EVALUATED_FIELDS.contains(&f.0))
    {
        let msg = format!(
            "the checker does not evaluate field `{f}` of a user facet; omit it to keep its default"
        );
        return Err(vec![DiagDoc::error(E_FACET_UNCHECKABLE, span, msg)]);
    }
    if form.field("holds").is_some() != (form.kind == FacetKind::Evidence) {
        let msg = "`holds` is given exactly when `kind` is `#evidence` (design/04-04 §2.2)";
        return Err(vec![DiagDoc::error(E_FACET_DECL_INVALID, form.span, msg)]);
    }
    if form.kind == FacetKind::Evidence && !form.v_int {
        let msg = "the checker evaluates `#evidence` user facets over `V = int` only";
        return Err(vec![DiagDoc::error(E_FACET_UNCHECKABLE, form.span, msg)]);
    }
    Ok(())
}

type SpecErr = Box<DiagDoc>;
type HoldsPred = Box<dyn Fn(u16, &IntV) -> bool>;

fn one_err(d: SpecErr) -> Vec<DiagDoc> {
    vec![*d]
}

fn decl_err(span: Span, msg: String) -> SpecErr {
    Box::new(DiagDoc::error(E_FACET_DECL_INVALID, span, msg))
}

fn eval_failed(field: &str, args: &Val<'_>, x: &EvalErr) -> SpecErr {
    decl_err(
        x.span,
        format!("`{field}{args}` has no definite value: {}", x.msg),
    )
}

/// Tables of `transfer(op, (a,))` and `transfer(op, (a, b))`; without a
/// `transfer` field every result is top (`design/04-04 §3`, class 4).
fn transfer_tables<'a>(
    ev: &mut Eval<'a>,
    form: &DeclForm,
    names: &[&'a str],
) -> Result<(Vec<u16>, Vec<u16>), SpecErr> {
    let n = names.len();
    let top = u16::try_from(n.saturating_sub(1)).unwrap_or(u16::MAX);
    let Some(lam) = form.field("transfer") else {
        return Ok((
            vec![top; UNARY_OPS.len() * n],
            vec![top; BINARY_OPS.len() * n * n],
        ));
    };
    let mut run = |args: Vec<Val<'a>>| {
        let shown = Val::Tuple(args.clone());
        match ev.apply(lam, args) {
            Ok(Val::Atom(a)) if names.contains(&a) => Ok(u16::try_from(
                names.iter().position(|x| *x == a).unwrap_or_default(),
            )
            .unwrap_or(top)),
            Ok(v) => Err(decl_err(
                form.span,
                format!("`transfer{shown}` is `{v}`, not an element of the lattice"),
            )),
            Err(x) => Err(eval_failed("transfer", &shown, &x)),
        }
    };
    let mut un = Vec::with_capacity(UNARY_OPS.len() * n);
    for (_, op) in UNARY_OPS {
        for a in names {
            un.push(run(vec![Val::Atom(op), Val::Tuple(vec![Val::Atom(a)])])?);
        }
    }
    let mut bin = Vec::with_capacity(BINARY_OPS.len() * n * n);
    for (_, op) in BINARY_OPS {
        for a in names {
            for b in names {
                bin.push(run(vec![
                    Val::Atom(op),
                    Val::Tuple(vec![Val::Atom(a), Val::Atom(b)]),
                ])?);
            }
        }
    }
    Ok((un, bin))
}

fn sample_index(x: i64) -> Option<usize> {
    SAMPLES
        .contains(&x)
        .then(|| usize::try_from(x - SAMPLES.start()).ok())
        .flatten()
}

/// `int` operations (`design/03-01`): Euclidean `div`, `mod` by a positive
/// modulus; `#not`, `#and`, `#or` have no `int` value.
fn native(op: Result<FacetOpUnary, FacetOpBinary>, x: i64, y: i64) -> Option<i64> {
    match op {
        Ok(FacetOpUnary::Neg) => x.checked_neg(),
        Ok(FacetOpUnary::Abs) => x.checked_abs(),
        Err(FacetOpBinary::Add) => x.checked_add(y),
        Err(FacetOpBinary::Sub) => x.checked_sub(y),
        Err(FacetOpBinary::Mul) => x.checked_mul(y),
        Err(FacetOpBinary::Div) => x.checked_div_euclid(y),
        Err(FacetOpBinary::Mod) => (y > 0).then(|| x.rem_euclid(y)),
        Ok(FacetOpUnary::Not) | Err(FacetOpBinary::And | FacetOpBinary::Or) => None,
    }
}

/// `evalUnary(op, x)` and `evalBinary(op, x, y)` over the samples, from the
/// user's lambda when given and from the `int` operations otherwise.
fn eval_tables(ev: &mut Eval<'_>, form: &DeclForm) -> Result<(Vec<IntV>, Vec<IntV>), SpecErr> {
    let mut run = |field: &str, op: &'static str, xs: &[i64], native_v: Option<i64>| match form
        .field(field)
    {
        None => Ok(native_v.map_or(IntV::NoValue, IntV::Int)),
        Some(lam) => {
            let mut args = vec![Val::Atom(op)];
            args.extend(xs.iter().map(|&x| Val::Int(x)));
            let shown = Val::Tuple(args.clone());
            match ev.apply(lam, args) {
                Ok(Val::Int(i)) => Ok(IntV::Int(i)),
                Err(x) if x.no_value => Ok(IntV::NoValue),
                Ok(v) => Err(decl_err(
                    form.span,
                    format!("`{field}{shown}` is `{v}`, not an int"),
                )),
                Err(x) => Err(eval_failed(field, &shown, &x)),
            }
        }
    };
    let mut eu = Vec::new();
    for (op, name) in UNARY_OPS {
        for x in SAMPLES {
            eu.push(run("evalUnary", name, &[x], native(Ok(op), x, 0))?);
        }
    }
    let mut eb = Vec::new();
    for (op, name) in BINARY_OPS {
        for x in SAMPLES {
            for y in SAMPLES {
                eb.push(run("evalBinary", name, &[x, y], native(Err(op), x, y))?);
            }
        }
    }
    Ok((eu, eb))
}

type HoldsTable = FastHashMap<i64, Vec<bool>>;

/// `holds(e, x)` for every element `e` and every sample or one-operation result `x`.
fn holds_table<'a>(
    ev: &mut Eval<'a>,
    (lam, span): (ExprId, Span),
    names: &[&'a str],
    eu: &[IntV],
    eb: &[IntV],
) -> Result<HoldsTable, SpecErr> {
    let mut xs: Vec<i64> = SAMPLES.collect();
    xs.extend(eu.iter().chain(eb).filter_map(|v| match v {
        IntV::Int(i) => Some(*i),
        IntV::NoValue => None,
    }));
    xs.sort_unstable();
    xs.dedup();
    let mut table = HoldsTable::default();
    for x in xs {
        let mut row = Vec::with_capacity(names.len());
        for a in names {
            let args = vec![Val::Atom(a), Val::Int(x)];
            let shown = Val::Tuple(args.clone());
            match ev.apply(lam, args) {
                Ok(Val::Bool(b)) => row.push(b),
                Ok(v) => {
                    return Err(decl_err(
                        span,
                        format!("`holds{shown}` is `{v}`, not a bool"),
                    ));
                }
                Err(x) => return Err(eval_failed("holds", &shown, &x)),
            }
        }
        table.insert(x, row);
    }
    Ok(table)
}

fn facet_def(
    form: &DeclForm,
    names: &[&str],
    interner: &Interner,
    has_holds: bool,
) -> Result<FacetDef, SpecErr> {
    let mut atoms: Vec<String> = names.iter().map(|&s| s.to_owned()).collect();
    let top = atoms.pop().unwrap_or_default();
    let lattice = match FiniteLattice::flat(atoms, top) {
        Ok(l) => l,
        Err(e) => return Err(decl_err(form.span, e.to_string())),
    };
    match FacetDef::new(FacetDefInput {
        name: interner.resolve(form.name).unwrap_or_default().to_owned(),
        kind: form.kind,
        transfer_class: if form.kind == FacetKind::Semantic {
            TransferClass::Flow
        } else {
            TransferClass::EvidenceHint
        },
        lattice,
        has_holds,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    }) {
        Ok(def) => Ok(def),
        Err(e) => Err(decl_err(form.span, e.to_string())),
    }
}

fn law_spec(
    def: FacetDef,
    facet: &UserFacet,
    (eu, eb): (Vec<IntV>, Vec<IntV>),
    holds: Option<HoldsTable>,
) -> FiniteFacetSpec<IntV> {
    let m = SAMPLES.clone().count();
    let (un, bin, n) = (facet.un.clone(), facet.bin.clone(), facet.atoms.len());
    let at = move |table: &[IntV], row: usize, x: &IntV| match x {
        IntV::Int(i) => sample_index(*i).map_or(IntV::NoValue, |c| table[row * m + c]),
        IntV::NoValue => IntV::NoValue,
    };
    FiniteFacetSpec {
        def,
        values: SAMPLES.map(IntV::Int).collect(),
        domain_complete: false,
        holds: holds.map(|t| -> HoldsPred {
            Box::new(move |e, v| match v {
                IntV::Int(x) => t.get(x).is_some_and(|row| row[usize::from(e)]),
                IntV::NoValue => true,
            })
        }),
        eval_unary: Box::new(move |op, x| at(&eu, op as usize, x)),
        eval_binary: Box::new(move |op, x, y| match sample_index_of(x) {
            Some(cx) => at(&eb, op as usize * m + cx, y),
            None => IntV::NoValue,
        }),
        transfer_unary: Box::new(move |op, a| un[op as usize * n + usize::from(a)]),
        transfer_binary: Box::new(move |op, a, b| {
            bin[(op as usize * n + usize::from(a)) * n + usize::from(b)]
        }),
        project1: None,
        project2: None,
        shares: None,
    }
}

fn sample_index_of(v: &IntV) -> Option<usize> {
    match v {
        IntV::Int(i) => sample_index(*i),
        IntV::NoValue => None,
    }
}
