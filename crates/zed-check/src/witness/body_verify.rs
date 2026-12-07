//! Sound body-level injectivity/bijectivity verification for `@injective` and
//! `@bijective` declarations (`design/03-03 §3.2(9)`).
//!
//! Never certifies a function merely because it carries an `@injective` or
//! `@bijective` annotation: verifies the body directly through the spec-versioned
//! `zed-domains` catalog with empty `@injective`/`@unique` witness tables so
//! annotations can never circularly self-justify.

#![forbid(unsafe_code)]

use zed_domains::{
    EdgeInvertibility, FacetProofGrade, InjectivityOutcome, IntDomain, check_injective,
};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, Param, Type as AstType, TypeId as AstTypeId,
};
use zed_types::{TypeArena, TypeId, TypeNode};

use super::domain::build_coord_domains;
use super::extract::extract_key_expr;
use super::{InjectiveFnInfo, WitnessContext, format_witness_val};

/// Outcome of verifying a surface `@injective` or `@bijective` function body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum BodyInjectiveVerdict {
    /// Body was mechanically verified by the catalog (`Bijective` when `require_bijective`).
    Proved,
    /// Concrete 2-point collision counterexample refuted injectivity.
    Refuted { witness: String },
    /// Body could not be verified injective (or lacked bijectivity when required).
    Unproved,
}

struct BodyTarget<'a> {
    params: &'a [Param],
    body: ExprId,
    require_bijective: bool,
}

/// Verifies whether a declaration body is genuinely injective (or bijective when
/// `require_bijective == true`) using a resolved unit and pre-indexed `binder_defs`.
fn verify_decl_injective_body(
    ast: &AstArena,
    target: BodyTarget<'_>,
    resolved: &ResolvedUnit,
    interner: &Interner,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    arena: &mut TypeArena,
) -> FacetProofGrade {
    match verify_body_impl(ast, target, resolved, interner, Some(binder_defs), arena) {
        BodyInjectiveVerdict::Proved => FacetProofGrade::Proved,
        BodyInjectiveVerdict::Refuted { .. } | BodyInjectiveVerdict::Unproved => {
            FacetProofGrade::Assumed
        }
    }
}

/// Verifies an `@injective` or `@bijective` obligation purely from the surface AST
/// (for `obligations::check_unit_obligations`).
pub(crate) fn verify_ast_injective_claim(
    ast: &AstArena,
    params: &[Param],
    body: ExprId,
    interner: &Interner,
    require_bijective: bool,
) -> BodyInjectiveVerdict {
    let empty_resolved =
        zed_resolve::resolve_unit(ast, &[], interner, &zed_resolve::PreludeConfig::default());
    let mut arena = TypeArena::new();
    let target = BodyTarget {
        params,
        body,
        require_bijective,
    };
    verify_body_impl(ast, target, &empty_resolved, interner, None, &mut arena)
}

fn verify_body_impl(
    ast: &AstArena,
    target: BodyTarget<'_>,
    resolved: &ResolvedUnit,
    interner: &Interner,
    binder_defs: Option<&FastHashMap<(SymId, Span), DefId>>,
    arena: &mut TypeArena,
) -> BodyInjectiveVerdict {
    if target.params.is_empty() {
        return BodyInjectiveVerdict::Unproved;
    }
    let mut key_params = Vec::with_capacity(target.params.len());
    let mut lowered_exact = true;
    for p in target.params {
        let def_id = binder_defs.and_then(|m| m.get(&(p.name, p.span)).copied());
        let (ty, ty_exact) = lower_ast_param_ty(ast, p.ty, interner, arena);
        lowered_exact &= ty_exact;
        key_params.push((p.name, def_id, ty));
    }
    // Empty `injective_fns` and `unique_fields` prevent circular self-certification.
    let ctx = WitnessContext {
        ast,
        resolved,
        interner,
        arena,
        key_params,
        value_param: None,
        injective_fns: FastHashMap::default(),
        unique_fields: FastHashMap::default(),
    };
    let (domains, all_exact) = build_coord_domains(&ctx);
    let exact_domain = lowered_exact && all_exact;
    let (key_expr, _) = extract_key_expr(&ctx, target.body);
    match check_injective(&key_expr, &domains) {
        InjectivityOutcome::Proven(w) => {
            let tier_ok = if target.require_bijective {
                w.invertibility == EdgeInvertibility::Bijective
            } else {
                matches!(
                    w.invertibility,
                    EdgeInvertibility::Bijective | EdgeInvertibility::Injective
                )
            };
            if !w.requires_collision_atom && tier_ok {
                BodyInjectiveVerdict::Proved
            } else {
                BodyInjectiveVerdict::Unproved
            }
        }
        InjectivityOutcome::Collision(col) if exact_domain => BodyInjectiveVerdict::Refuted {
            witness: format!(
                "{} != {} both map to {}",
                format_witness_val(&col.first_key, interner),
                format_witness_val(&col.second_key, interner),
                format_witness_val(&col.shared_output, interner),
            ),
        },
        InjectivityOutcome::Collision(_) | InjectivityOutcome::Refused(_) => {
            BodyInjectiveVerdict::Unproved
        }
    }
}

fn lower_ast_param_ty(
    ast: &AstArena,
    ty_id: Option<AstTypeId>,
    interner: &Interner,
    arena: &mut TypeArena,
) -> (TypeId, bool) {
    let Some(root) = ty_id else {
        return (arena.any, false);
    };
    enum Step {
        Visit(AstTypeId),
        BuildTuple(usize),
    }
    let mut stack = vec![Step::Visit(root)];
    let mut out: Vec<TypeId> = Vec::new();
    let mut exact = true;
    while let Some(step) = stack.pop() {
        match step {
            Step::Visit(id) => match ast.ty(id) {
                Some(AstType::Name(segs)) if segs.len() == 1 => {
                    let (ty, e) = lower_named_scalar(interner.resolve(segs[0]), arena);
                    exact &= e;
                    out.push(ty);
                }
                Some(AstType::Tuple(elems)) => {
                    stack.push(Step::BuildTuple(elems.len()));
                    for &e in elems.iter().rev() {
                        stack.push(Step::Visit(e));
                    }
                }
                Some(AstType::Atom(sym)) => out.push(arena.intern(TypeNode::Atom(*sym))),
                _ => {
                    exact = false;
                    out.push(arena.any);
                }
            },
            Step::BuildTuple(n) => {
                let start = out.len().saturating_sub(n);
                let elems = out.split_off(start);
                out.push(arena.intern(TypeNode::Tuple(elems.into())));
            }
        }
    }
    (out.pop().unwrap_or(arena.any), exact)
}

fn lower_named_scalar(name: Option<&str>, arena: &mut TypeArena) -> (TypeId, bool) {
    match name {
        Some("int") => (arena.intern(TypeNode::Int(IntDomain::top())), true),
        Some("rat") => (arena.intern(TypeNode::Rat), true),
        Some("bool") => (arena.intern(TypeNode::Bool), true),
        Some("Utf8String" | "String") => (arena.intern(TypeNode::Utf8String), true),
        Some("Never") => (arena.never, true),
        _ => (arena.any, false),
    }
}

/// Scans one top-level declaration for `@injective`/`@bijective`/`@assume(#injective)`
/// and grades it [`FacetProofGrade::Proved`] only when body verification succeeds.
pub(crate) fn scan_single_decl_injective(
    ast: &AstArena,
    root: DeclId,
    resolved: &ResolvedUnit,
    interner: &Interner,
    binder_defs: &mut Option<FastHashMap<(SymId, Span), DefId>>,
    arena: &mut Option<TypeArena>,
) -> Option<InjectiveFnInfo> {
    let mut cur = root;
    let mut claimed = false;
    let mut assumed = false;
    let mut bijective = false;
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(cur) {
        for a in annots {
            match interner.resolve(a.name) {
                Some("injective") => claimed = true,
                Some("bijective") => {
                    claimed = true;
                    bijective = true;
                }
                Some("assume") => {
                    for arg in &a.args {
                        if let Some(e) = arg.value
                            && let Some(Expr::Atom(sym) | Expr::Name(sym)) = ast.expr(e)
                            && interner.resolve(*sym) == Some("injective")
                        {
                            assumed = true;
                        }
                    }
                }
                _ => {}
            }
        }
        cur = *decl;
    }
    if !claimed && !assumed {
        return None;
    }
    let def_id = match resolved.decl_def(cur) {
        Some(d) => d,
        None => resolved.decl_def(root)?,
    };
    let (Decl::Function {
        name, params, body, ..
    }
    | Decl::Method {
        name, params, body, ..
    }) = ast.decl(cur)?
    else {
        return None;
    };
    let grade = if assumed {
        FacetProofGrade::Assumed
    } else {
        let defs = binder_defs.get_or_insert_with(|| {
            resolved
                .defs
                .iter_enumerated()
                .map(|(id, d)| ((d.name, d.span), id))
                .collect()
        });
        let ty_arena = arena.get_or_insert_with(TypeArena::new);
        let target = BodyTarget {
            params,
            body: *body,
            require_bijective: bijective,
        };
        verify_decl_injective_body(ast, target, resolved, interner, defs, ty_arena)
    };
    Some(InjectiveFnInfo {
        def_id,
        name: *name,
        grade,
        bijective,
    })
}
