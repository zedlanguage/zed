//! User-declared facets (`design/04-04 §2.2`) and unknown-facet rejection
//! (`§2.3`).
//!
//! A top-level binding `name: Facet(E, V) = Facet(kind: ..., lattice: ..., ...)`
//! declares the facet `name`. `kind:` must be an atom, `lattice:` must be
//! `flat([#a, ...], top: #t)` over distinct atoms, and every other argument
//! must name a `Facet` field. The checker evaluates the facet's lambdas as
//! data ([`super::user_spec`]) and checks its laws; each fact must name one
//! element of the lattice. `#evidence` and `#semantic` facts are then checked
//! through the unit ([`super::user_flow`]); `#hint` facts carry no
//! obligation. Elaboration erases every user fact.
//!
//! Every `with name(...)` and `without name` facet must name a prelude facet,
//! a language-defined fact, a facet the language specifies elsewhere
//! ([`SPECIFIED_FACETS`]), or a user facet declared in the unit.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Type, TypeId};
use zed_types::{language_defined_facts, prelude_facet_defs};

use zed_types::FacetKind;

use super::user_spec::{DeclForm, UserFacet, build_user_facet};
use crate::facet::{E_FACET_ARG_INVALID, E_FACET_DECL_INVALID, E_FACET_UNKNOWN};

/// Facets the language specifies outside the prelude registry and the
/// language-defined facts: binary-format facets (`design/03-08`), port and
/// effect facets (`design/03-06`, `05-05`), FFI handle facets (`design/05-06`),
/// the `secret` taint alias (`design/04-04 §6`), and `brand` (`design/04-01`).
const SPECIFIED_FACETS: &[&str] = &[
    "align",
    "alt",
    "at",
    "bitorder",
    "bound",
    "brand",
    "cancel",
    "cap",
    "capability",
    "check",
    "clock",
    "coalesce",
    "commit",
    "commitMode",
    "commutes",
    "consumes",
    "countedIn",
    "dropsHeld",
    "failure",
    "finite",
    "grants",
    "handedBack",
    "handles",
    "held",
    "idempotencyKey",
    "inStream",
    "join",
    "keeps",
    "length",
    "notPassed",
    "onAbort",
    "orderIndependent",
    "outStream",
    "overflow",
    "portKind",
    "priority",
    "pull",
    "push",
    "reducer",
    "release",
    "restrict",
    "secret",
    "store",
    "tagged",
    "terminated",
    "transfer",
];

/// Fields of the prelude struct `Facet(E, V)` (`design/04-04 §2.2`).
const FACET_FIELDS: &[&str] = &[
    "kind",
    "lattice",
    "holds",
    "evalUnary",
    "evalBinary",
    "transfer",
    "abstract",
    "project1",
    "project2",
    "shares",
    "show",
    "reject",
    "printedForm",
    "typeChange",
    "removable",
    "repeatable",
];

/// Static structure, collection-level metadata, and target-intrinsic `::`
/// reads (`design/04-04 §3`, `design/04-06 §8.1`, `introspect/queries.rs`).
const READ_FACET_BUILTINS: &[&str] = &[
    "shape",
    "fields",
    "members",
    "values",
    "name",
    "names",
    "keypath",
    "keypaths",
    "origin",
    "zir",
    "residual",
    "constraints",
    "min",
    "max",
    "range",
    "residue",
    "minLen",
    "maxLen",
    "domain",
    "card",
    "count",
    "len",
    "u8",
    "chars",
    "codepoints",
    "nfc",
    "nfd",
    "nfkc",
    "nfkd",
    "frames",
    "reachableUses",
    "costWithMultipliers",
    "depthWithMultipliers",
    "plan",
    "effects",
    "pure",
    "total",
    "target",
    "isa",
    "features",
    "has_intrinsic",
    "intrinsics",
    "pointerWidth",
    "endian",
    "os",
    "arch",
    "stdin",
    "stdout",
    "stderr",
    "args",
    "env",
    "files",
    "dir",
    "bytes",
    "signals",
    "clock",
    "net",
    "log",
    "process",
    "time",
];

/// User facets of one unit: every declared name, and each accepted facet.
struct Declared {
    names: FastHashSet<SymId>,
    facets: FastHashMap<SymId, UserFacet>,
}

/// Checks user facet declarations and every facet name and user-facet
/// argument in the unit. Returns the accepted user facets and the
/// diagnostics.
pub(super) fn check_user_facets(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> (FastHashMap<SymId, UserFacet>, Vec<DiagDoc>) {
    let mut diags = Vec::new();
    let declared = scan_decls(ast, top_decls, interner, &mut diags);
    let mut known: FastHashSet<&str> = SPECIFIED_FACETS.iter().copied().collect();
    known.extend(language_defined_facts().iter().map(|f| f.name));
    let prelude = prelude_facet_defs();
    known.extend(prelude.iter().map(|d| d.name.as_str()));
    let mut check = |facet: SymId, args: Option<&[CallArg]>, span: Span| {
        let name = interner.resolve(facet).unwrap_or_default();
        if !known.contains(name) && !declared.names.contains(&facet) {
            diags.push(DiagDoc::error(
                E_FACET_UNKNOWN,
                span,
                format!(
                    "unknown facet `{name}`; declare it as `{name}: Facet(E, V) = Facet(...)` (design/04-04 §2.2)"
                ),
            ));
        } else if let (Some(f), Some(args)) = (declared.facets.get(&facet), args) {
            check_fact_args(ast, (name, f), args, span, interner, &mut diags);
        }
    };
    for i in 0..ast.type_count() {
        for f in ast.type_facets(TypeId(i as u32)).unwrap_or_default() {
            check(f.facet, Some(&f.args), f.span);
        }
    }
    for i in 0..ast.expr_count() {
        let eid = ExprId(i as u32);
        let span = || ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        match ast.expr(eid) {
            Some(Expr::WithFacet { facet, args, .. }) => check(*facet, Some(args), span()),
            Some(Expr::Without { facet, .. }) => check(*facet, None, span()),
            Some(Expr::ReadFacet { facet, .. }) => {
                let name = interner.resolve(*facet).unwrap_or_default();
                if !READ_FACET_BUILTINS.contains(&name) {
                    check(*facet, None, span());
                }
            }
            _ => {}
        }
    }
    (declared.facets, diags)
}

/// Returns `true` iff `ty` is the prelude type `Facet(E, V)`.
#[must_use]
pub fn is_facet_type(ast: &AstArena, ty: TypeId, interner: &Interner) -> bool {
    matches!(ast.ty(ty), Some(Type::Apply { path, .. })
        if path.len() == 1 && interner.resolve(path[0]) == Some("Facet"))
}

/// Records the declared element type `E` of a top-level
/// `name: Facet(E, V) = Facet(...)` binding so `x::name` reads synthesize `E`.
pub fn register_user_facet_decl_type(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    decl_id: DeclId,
) {
    let Some(Decl::Bind {
        targets,
        ty: Some(tid),
        ..
    }) = inputs.ast.decl(decl_id)
    else {
        return;
    };
    let [BindTarget::Name(name)] = targets.as_slice() else {
        return;
    };
    if !is_facet_type(inputs.ast, *tid, inputs.interner) {
        return;
    }
    if let Some(Type::Apply { args, .. }) = inputs.ast.ty(*tid)
        && let Some(elem_arg) = args.first()
    {
        let elem_ty = crate::ty_lower::lower_type(
            env,
            inputs.ast,
            inputs.resolved,
            inputs.interner,
            elem_arg.ty,
        );
        env.user_facet_elem_types.insert(*name, elem_ty);
    }
}

fn scan_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) -> Declared {
    let mut out = Declared {
        names: FastHashSet::default(),
        facets: FastHashMap::default(),
    };
    for &did in top_decls {
        let Some(Decl::Bind {
            targets,
            ty: Some(ty),
            value,
            ..
        }) = ast.decl(did)
        else {
            continue;
        };
        let ([BindTarget::Name(name)], true) =
            (targets.as_slice(), is_facet_type(ast, *ty, interner))
        else {
            continue;
        };
        out.names.insert(*name);
        let span = ast.expr_span(*value).unwrap_or_else(Span::synthetic);
        let v_int = matches!(ast.ty(*ty), Some(Type::Apply { args, .. }) if args.len() == 2
            && matches!(ast.ty(args[1].ty), Some(Type::Name(p)) if p.len() == 1 && interner.resolve(p[0]) == Some("int")));
        match parse_decl(ast, *value, interner) {
            Ok((kind, atoms, fields)) => {
                let form = DeclForm {
                    name: *name,
                    kind,
                    atoms,
                    fields,
                    v_int,
                    span,
                };
                match build_user_facet(ast, interner, &form) {
                    Ok(f) => {
                        out.facets.insert(*name, f);
                    }
                    Err(ds) => diags.extend(ds),
                }
            }
            Err((at, msg)) => diags.push(DiagDoc::error(
                E_FACET_DECL_INVALID,
                at.unwrap_or(span),
                msg,
            )),
        }
    }
    out
}

type DeclErr = (Option<Span>, String);

type Fields = Vec<(&'static str, ExprId, Span)>;

/// Reads `Facet(kind: #k, lattice: flat([#a, ...], top: #t), ...)` and
/// returns the kind, the lattice elements (top last), and every field.
fn parse_decl(
    ast: &AstArena,
    value: ExprId,
    interner: &Interner,
) -> Result<(FacetKind, Vec<SymId>, Fields), DeclErr> {
    let name_of = |e: ExprId| match ast.expr(e) {
        Some(Expr::Name(s)) => interner.resolve(*s),
        _ => None,
    };
    let Some(Expr::Call { callee, args }) = ast.expr(value) else {
        return Err((
            None,
            "a `Facet(E, V)` binding's value must be a `Facet(...)` call".into(),
        ));
    };
    if name_of(*callee) != Some("Facet") {
        return Err((
            None,
            "a `Facet(E, V)` binding's value must be a `Facet(...)` call".into(),
        ));
    }
    let mut fields: Fields = Vec::new();
    let (mut kind, mut lattice) = (None, None);
    for a in args {
        let label = a.label.and_then(|l| interner.resolve(l));
        let (Some(label), Some(v)) = (label, a.value) else {
            return Err((
                Some(a.span),
                "every `Facet(...)` argument must be `field: value`".into(),
            ));
        };
        let Some(&label) = FACET_FIELDS.iter().find(|f| **f == label) else {
            return Err((Some(a.span), format!("`Facet` has no field `{label}`")));
        };
        if fields.iter().any(|f| f.0 == label) {
            return Err((Some(a.span), format!("field `{label}` is given twice")));
        }
        fields.push((label, v, a.span));
        match label {
            "kind" => kind = Some((v, a.span)),
            "lattice" => lattice = Some((v, a.span)),
            _ => {}
        }
    }
    let Some((kv, kspan)) = kind else {
        return Err((
            None,
            "`Facet(...)` needs `kind: #semantic | #evidence | #hint`".into(),
        ));
    };
    let kind = match ast.expr(kv).and_then(|e| match e {
        Expr::Atom(s) => interner.resolve(*s),
        _ => None,
    }) {
        Some("semantic") => Some(FacetKind::Semantic),
        Some("evidence") => Some(FacetKind::Evidence),
        Some("hint") => Some(FacetKind::Hint),
        _ => None,
    };
    let Some(kind) = kind else {
        return Err((
            Some(kspan),
            "`kind` must be `#semantic`, `#evidence`, or `#hint`".into(),
        ));
    };
    let Some((lv, lspan)) = lattice else {
        return Err((None, "`Facet(...)` needs a `lattice:` field".into()));
    };
    let elems = flat_lattice(ast, lv, interner).ok_or_else(|| {
        (
            Some(lspan),
            "the lattice must be `flat([#a, ...], top: #t)` over distinct atoms".to_owned(),
        )
    })?;
    Ok((kind, elems, fields))
}

/// Reads `flat([#a, ...], top: #t)` over distinct atoms, top last.
fn flat_lattice(ast: &AstArena, e: ExprId, interner: &Interner) -> Option<Vec<SymId>> {
    let Some(Expr::Call { callee, args }) = ast.expr(e) else {
        return None;
    };
    let is_flat =
        matches!(ast.expr(*callee), Some(Expr::Name(s)) if interner.resolve(*s) == Some("flat"));
    let [elems, top] = args.as_slice() else {
        return None;
    };
    let top_ok = top.label.and_then(|l| interner.resolve(l)) == Some("top");
    if !is_flat || elems.label.is_some() || !top_ok {
        return None;
    }
    let atom = |v: Option<ExprId>| match v.and_then(|v| ast.expr(v)) {
        Some(Expr::Atom(s)) => Some(*s),
        _ => None,
    };
    let Some(Expr::Array(items)) = elems.value.and_then(|v| ast.expr(v)) else {
        return None;
    };
    let top = top.value?;
    let mut out = Vec::with_capacity(items.len() + 1);
    for &item in items.iter().chain([&top]) {
        let a = atom(Some(item))?;
        if out.contains(&a) {
            return None;
        }
        out.push(a);
    }
    Some(out)
}

/// A user fact takes exactly one argument, an element of its lattice.
fn check_fact_args(
    ast: &AstArena,
    (name, f): (&str, &UserFacet),
    args: &[CallArg],
    span: Span,
    interner: &Interner,
    diags: &mut Vec<DiagDoc>,
) {
    let arg = match args {
        [a] if a.label.is_none() => a.value.and_then(|v| ast.expr(v)),
        _ => None,
    };
    if let Some(Expr::Atom(s)) = arg
        && f.elem(*s).is_some()
    {
        return;
    }
    let names: Vec<&str> = f
        .atoms
        .iter()
        .filter_map(|s| interner.resolve(*s))
        .collect();
    diags.push(DiagDoc::error(
        E_FACET_ARG_INVALID,
        span,
        format!(
            "`{name}(...)` takes one element of its lattice: #{}",
            names.join(", #")
        ),
    ));
}
