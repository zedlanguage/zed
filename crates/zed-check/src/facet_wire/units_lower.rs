//! Checks the units of every function, method, and top-level binding body and
//! records the runtime rewrites the checked plans need (`design/04-04 §4.1`,
//! `§4.6`, `§4.7`, `§4.9`–`§4.11`).
//!
//! Each body is lowered into the unit-checking IR by [`walk`], which never
//! skips a body: an expression without a unit rule is opaque, and only the
//! obligations whose operands have an unknown unit go unchecked (see the
//! [`walk`] module documentation). Unannotated numeric parameters are
//! unit-polymorphic (`§4.1`), so their values are unknown. Parameters and
//! results keep their `assumedUnits` bit. The checker's conversion,
//! comparison, point-scale, and argument-rescale plans become
//! [`crate::unit_rewrite::UnitRewrite`]s in `typed`, which both elaborators
//! emit, so the kernel, JIT, and AOT paths compute the converted values.

#![forbid(unsafe_code)]

mod ad_units;
mod ho_fn;
mod ho_fn_sub;
mod plan;
mod rewrites;
mod sigs;
mod walk;
mod walk_build;
mod walk_call;

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId};

use self::rewrites::{Outcome, translate};
use self::sigs::{
    FnBody, Shared, all_fn_decls, callee_sig, carrier_ty, register_fn, register_lambdas,
    register_value,
};
use self::walk::Walker;
use crate::ad::E_AD_UNIT_MISMATCH;
use crate::elab::{build_binder_index, unwrap_annotated};
use crate::env::TypedUnit;
use crate::unit_check::{
    E_UNIT_CONVERSION_REJECTED, QuantityType, UnitCheckContext, UnitCheckEnv, UnitCheckMode,
    UnitOrigin, check_unit_expr,
};
use zed_domains::units::{Unit, UnitForm};
use zed_domains::units_affine::NumericKind;

/// Checks the units of every body in the unit, stores the runtime rewrites
/// in `typed`, and returns the unit diagnostics (at most one per body: the
/// checker stops at a body's first error).
pub fn check_unit_bodies(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &mut TypedUnit,
    interner: &mut Interner,
) -> Vec<DiagDoc> {
    let mut out = Outcome::default();
    {
        let hole_sym = interner.intern("%u_");
        let mut sh = Shared {
            ast,
            resolved,
            typed: &*typed,
            interner,
            binders: build_binder_index(resolved),
            values: FastHashMap::default(),
            callees: FastHashMap::default(),
            ho_callees: FastHashMap::default(),
            ad_expr_callees: FastHashMap::default(),
            fn_bodies: FastHashMap::default(),
            lambda_params: FastHashMap::default(),
            top_fn_bindings: Vec::new(),
            def_syms: FastHashMap::default(),
            hole_sym,
        };
        let fn_decls = all_fn_decls(ast, sh.interner);
        let fns: Vec<FnBody> = fn_decls
            .into_iter()
            .filter_map(|(d, annot)| register_fn(&mut sh, env, d, annot))
            .collect();
        let tops: Vec<(ExprId, Option<QuantityType>)> = top_decls
            .iter()
            .filter_map(|&d| top_root(&mut sh, env, d))
            .collect();
        register_lambdas(&mut sh, env);
        let mut ctx = UnitCheckContext::default();
        for c in sh.callees.values() {
            ctx.fns.insert(c.sym, callee_sig(c));
        }
        ad_units::register_ad_unit_callees(&mut sh, env, &mut ctx, &mut out.diags);
        ho_fn::check_ho_fn_call_sites(&mut sh, env, &mut ctx, &mut out.diags);
        for f in fns {
            check_body(&mut sh, env, &mut ctx, f, &mut out);
        }
        for (body, ret) in tops {
            let f = FnBody {
                body,
                params: Vec::new(),
                ret,
            };
            check_body(&mut sh, env, &mut ctx, f, &mut out);
        }
    }
    for (eid, numeric) in out.widen {
        let ty = carrier_ty(&typed.arena, numeric);
        typed.expr_types.insert(eid.0, ty);
    }
    typed.unit_rewrites.extend(out.rewrites);
    out.diags
}

/// The root of a top-level binding or expression, with its declared quantity.
fn top_root(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    did: DeclId,
) -> Option<(ExprId, Option<QuantityType>)> {
    let did = unwrap_annotated(sh.ast, did);
    match sh.ast.decl(did)? {
        Decl::Bind { .. } => register_value(sh, env, did),
        Decl::Expr(value) => Some((*value, None)),
        _ => None,
    }
}

fn check_body(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    f: FnBody,
    out: &mut Outcome,
) {
    ctx.vars.clear();
    let mut known: FastHashMap<DefId, _> = FastHashMap::default();
    for (def, q) in f.params {
        let sym = sh.def_sym(def);
        ctx.vars.insert(sym, q);
        known.insert(def, sym);
    }
    let low = Walker::new(sh, known, f.ret.clone()).run(f.body);
    for (span, what) in low.unknown_recv {
        out.diags.push(unknown_recv_diag(span, what));
    }
    let mode = match f.ret.filter(|_| !low.root.unknown) {
        Some(q) => UnitCheckMode::Check {
            expected_numeric: q.numeric,
            expected_unit: q.unit,
            rescale_site: None,
        },
        None => UnitCheckMode::Synth,
    };
    match check_unit_expr(env, &low.arena, ctx, low.root.id, &mode, sh.interner) {
        Ok(checked) => translate(sh.ast, &sh.typed.arena, &low.sites, &checked, out),
        Err(d) => out.diags.push(*d),
    }
}

fn unknown_recv_diag(span: Span, what: &str) -> DiagDoc {
    DiagDoc::error(
        E_UNIT_CONVERSION_REJECTED,
        span,
        format!(
            "{what} needs the receiver's unit, which is not known here; \
             annotate it with `with units(...)`"
        ),
    )
}

fn extract_delta_unit(
    env: &UnitCheckEnv,
    q: &QuantityType,
    span: Span,
    interner: &zed_intern::Interner,
) -> Result<Unit, Box<DiagDoc>> {
    let u = q.effective_unit();
    match u.form {
        UnitForm::Linear => Ok(u),
        UnitForm::Point { axis, .. } => Ok(env
            .registry()
            .resolved_by_axis(axis)
            .map(|r| r.underlying_linear.clone())
            .unwrap_or_else(Unit::one)),
        UnitForm::Log { .. } => Err(Box::new(DiagDoc::error(
            E_AD_UNIT_MISMATCH,
            span,
            format!(
                "logarithmic unit `{}` cannot be differentiated or integrated directly",
                env.format_unit_diag(&u, interner),
            ),
        ))),
    }
}

fn combine_delta(
    env: &UnitCheckEnv,
    y_opt: Option<&QuantityType>,
    x_opt: Option<&QuantityType>,
    is_div: bool,
    fallback: NumericKind,
    span: Span,
    interner: &zed_intern::Interner,
) -> Result<Option<QuantityType>, Box<DiagDoc>> {
    if y_opt.is_none() && x_opt.is_none() {
        return Ok(None);
    }
    let num = y_opt
        .map(|q| q.numeric)
        .or_else(|| x_opt.map(|q| q.numeric))
        .unwrap_or(fallback);
    let uy = match y_opt {
        Some(q) => extract_delta_unit(env, q, span, interner)?,
        None => Unit::one(),
    };
    let ux = match x_opt {
        Some(q) => extract_delta_unit(env, q, span, interner)?,
        None => Unit::one(),
    };
    let out_vec = if is_div {
        uy.vec.div(&ux.vec)
    } else {
        uy.vec.mul(&ux.vec)
    };
    let out_kind = if uy.kind == ux.kind { None } else { uy.kind };
    let unit = Unit::linear(out_vec, out_kind);
    let assumed = y_opt.is_some_and(|q| q.unit.as_ref().is_some_and(|g| g.assumed))
        || x_opt.is_some_and(|q| q.unit.as_ref().is_some_and(|g| g.assumed));
    let qty = if assumed {
        QuantityType::assumed(num, unit, UnitOrigin::Derived)
    } else {
        QuantityType::strict(num, unit, UnitOrigin::Derived)
    };
    Ok(Some(qty))
}

fn delta_quantity(
    env: &UnitCheckEnv,
    q: &QuantityType,
    span: Span,
    interner: &zed_intern::Interner,
) -> Result<QuantityType, Box<DiagDoc>> {
    let unit = extract_delta_unit(env, q, span, interner)?;
    let assumed = q.unit.as_ref().is_some_and(|g| g.assumed);
    Ok(if assumed {
        QuantityType::assumed(q.numeric, unit, UnitOrigin::Derived)
    } else {
        QuantityType::strict(q.numeric, unit, UnitOrigin::Derived)
    })
}
