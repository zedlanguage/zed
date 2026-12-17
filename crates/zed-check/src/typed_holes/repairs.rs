//! Subtype-verified expression-hole repair synthesis and surface-printable
//! canonical type helpers for [`super`].

#![forbid(unsafe_code)]

use zed_diag::{RepairOption, RepairSafety};
use zed_domains::{Bound, Congruence, IntDomain, Interval, ScalarDomain};
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{Carrier, TypeArena, TypeId, TypeNode, is_subtype};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::ops_num::type_to_scalar_domain;

use super::HoleCandidate;

pub(super) fn build_expr_hole_repairs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expected: TypeId,
    span: Span,
    candidates: &[HoleCandidate],
) -> Vec<RepairOption> {
    if !span_editable(span, inputs.source) {
        return Vec::new();
    }
    let mut repairs = Vec::new();
    for cand in candidates {
        repairs.push(
            RepairOption::single(
                span,
                cand.replacement.clone(),
                format!("replace `?` with `{}` (`{}`)", cand.replacement, cand.ty),
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        );
    }
    for (lit_text, lit_label) in
        canonical_literal_templates(&mut env.arena, inputs.interner, expected)
    {
        repairs.push(
            RepairOption::single(
                span,
                lit_text.clone(),
                format!("replace `?` with {lit_label} `{lit_text}`"),
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        );
    }
    repairs
}

fn canonical_literal_templates(
    arena: &mut TypeArena,
    interner: &Interner,
    expected: TypeId,
) -> Vec<(String, &'static str)> {
    let mut out = Vec::new();
    if expected == arena.any {
        out.push(("0".to_owned(), "placeholder literal"));
        return out;
    }
    let mask = arena.carriers(expected);
    if mask.contains(Carrier::Int)
        && let Some(lit) = pick_int_literal(arena, expected)
    {
        out.push((lit, "integer literal"));
    }
    if mask.contains(Carrier::Bool) {
        let f_ty = arena.bool_lit(false);
        let t_ty = arena.bool_lit(true);
        if is_subtype(arena, f_ty, expected).unwrap_or(false) {
            out.push(("false".to_owned(), "boolean literal"));
        } else if is_subtype(arena, t_ty, expected).unwrap_or(false) {
            out.push(("true".to_owned(), "boolean literal"));
        }
    }
    if mask.contains(Carrier::F64) && is_subtype(arena, arena.f64_ty, expected).unwrap_or(false) {
        out.push(("0.0".to_owned(), "float literal"));
    } else if mask.contains(Carrier::F32)
        && is_subtype(arena, arena.f32_ty, expected).unwrap_or(false)
    {
        out.push(("0.0f32".to_owned(), "float literal"));
    }
    if mask.contains(Carrier::Rat) && is_subtype(arena, arena.rat_ty, expected).unwrap_or(false) {
        out.push(("0r".to_owned(), "rational literal"));
    }
    if mask.contains(Carrier::Utf8String)
        && is_subtype(arena, arena.str_ty, expected).unwrap_or(false)
    {
        out.push(("\"\"".to_owned(), "string literal"));
    }
    if mask.contains(Carrier::Unit) && is_subtype(arena, arena.unit, expected).unwrap_or(false) {
        out.push(("()".to_owned(), "unit literal"));
    }
    if mask.contains(Carrier::Array) {
        let empty_arr = arena.array_exact_len(arena.never, 0);
        if is_subtype(arena, empty_arr, expected).unwrap_or(false) {
            out.push(("[]".to_owned(), "empty array literal"));
        }
    }
    if mask.contains(Carrier::Atom)
        && let Some(TypeNode::Atom(sym)) = arena.get(expected)
        && let Some(tag) = interner.resolve(*sym)
    {
        out.push((format!("#{tag}"), "atom literal"));
    }
    out
}

fn pick_int_literal(arena: &mut TypeArena, expected: TypeId) -> Option<String> {
    let zero_ty = arena.int_singleton(0.into());
    if is_subtype(arena, zero_ty, expected).unwrap_or(false) {
        return Some("0".to_owned());
    }
    if let ScalarDomain::Int(dom) = type_to_scalar_domain(arena, expected)
        && let Interval::Range { lo, hi } = dom.interval()
    {
        let witness = match (lo, hi) {
            (Bound::Finite(v), _) | (Bound::NegInf, Bound::Finite(v)) => Some(v.clone()),
            _ => None,
        };
        if let Some(v) = witness {
            let v_ty = arena.int_singleton(v.clone());
            if is_subtype(arena, v_ty, expected).unwrap_or(false) {
                return Some(v.to_string());
            }
        }
    }
    None
}

pub(super) fn to_surface_type(arena: &mut TypeArena, ty: TypeId) -> TypeId {
    match arena.get(ty).cloned() {
        Some(TypeNode::Record(rec)) if !rec.open => {
            arena.record(rec.fields.iter().map(|f| (f.name, f.ty)))
        }
        Some(TypeNode::Int(dom))
            if dom.finite_set().is_none()
                && dom.interval().as_singleton().is_none()
                && *dom.congruence() != Congruence::top() =>
        {
            IntDomain::reduce(dom.interval().clone(), Congruence::top(), None)
                .map_or(arena.int_ty, |clean| arena.int_domain(clean))
        }
        _ => ty,
    }
}

pub(super) fn widened_carrier_name(
    arena: &TypeArena,
    ty: TypeId,
    canonical: &str,
) -> Option<&'static str> {
    let single = arena.carriers(ty).single()?;
    let base = match single {
        Carrier::Int => "int",
        Carrier::Bool => "bool",
        Carrier::F64 => "f64",
        Carrier::F32 => "f32",
        Carrier::Rat => "rat",
        Carrier::Utf8String => "Utf8String",
        _ => return None,
    };
    (canonical != base).then_some(base)
}

pub(super) fn span_editable(span: Span, source: Option<&str>) -> bool {
    if span.is_synthetic() || span.start.0 > span.end.0 {
        return false;
    }
    match source {
        Some(src) => {
            let s = span.start.0 as usize;
            let e = span.end.0 as usize;
            e <= src.len() && src.is_char_boundary(s) && src.is_char_boundary(e)
        }
        None => true,
    }
}

pub(super) fn push_collection_expr_roots(
    expr: &zed_syntax::ast::Expr,
    owner: Option<zed_intern::SymId>,
    expr_stack: &mut Vec<(zed_syntax::ast::ExprId, Option<zed_intern::SymId>)>,
) {
    use zed_syntax::ast::{DisplayExpr, Expr, StringPart};
    match expr {
        Expr::Without { base, args, .. } => {
            if let Some(al) = args {
                for a in al.iter().rev() {
                    if let Some(v) = a.value {
                        expr_stack.push((v, owner));
                    }
                }
            }
            expr_stack.push((*base, owner));
        }
        Expr::Tuple(xs)
        | Expr::Array(xs)
        | Expr::ParBool { operands: xs, .. }
        | Expr::Display(DisplayExpr::Set(xs)) => {
            for &x in xs.iter().rev() {
                expr_stack.push((x, owner));
            }
        }
        Expr::Record(fs) => {
            for f in fs.iter().rev() {
                if let Some(v) = f.value {
                    expr_stack.push((v, owner));
                }
            }
        }
        Expr::Display(DisplayExpr::Map(ps)) => {
            for &(k, v) in ps.iter().rev() {
                expr_stack.push((v, owner));
                expr_stack.push((k, owner));
            }
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                expr_stack.push((u.value, owner));
            }
            expr_stack.push((*base, owner));
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts.iter().rev() {
                if let StringPart::Hole(h) = p {
                    expr_stack.push((*h, owner));
                }
            }
        }
        Expr::Remap(r) => {
            if let Some(red) = r.reducer {
                expr_stack.push((red, owner));
            }
            expr_stack.push((r.out_val, owner));
            for k in r.out_keys.iter().rev() {
                expr_stack.push((k.expr, owner));
            }
            expr_stack.push((r.source, owner));
        }
        Expr::Else { expr: base, arms } => {
            for a in arms.iter().rev() {
                expr_stack.push((a.body, owner));
            }
            expr_stack.push((*base, owner));
        }
        _ => {}
    }
}

#[cfg(test)]
mod cov_tests {
    use crate::CheckInputs;
    use crate::env::TypeEnv;
    use crate::typed_holes::{CheckMode, check_expr_hole};
    use zed_intern::Interner;
    use zed_resolve::{DefId, PreludeConfig, resolve_unit};
    use zed_span::{FileId, Span};
    use zed_syntax::parse_module;

    #[test]
    fn typed_holes_prelude_cutoff_and_active_fn_fallback() {
        let src = "a: int = 1;\nb: int = 2;\nfn_x() -> int = ?;\n";
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        let pre = PreludeConfig::standard(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &pre);
        let mut env = TypeEnv::new(&resolved, &mut interner);
        env.intrinsic_config.trusted_prelude_start = Some(0);
        let fn_def = DefId((resolved.defs.len() - 1) as u32);
        env.active_fn_def = Some(fn_def);
        env.holes.active_decl_name = None;
        let inputs = CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(src),
        };
        let int_ty = env.arena.int_ty;
        let _ = check_expr_hole(
            &mut env,
            &inputs,
            CheckMode::Check(int_ty),
            Span::synthetic(),
        );
        assert!(!env.into_typed_unit().typed_holes.is_empty());
    }
}
