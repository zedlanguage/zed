//! Facet expression checking (`ReadFacet` and `WithFacet`) and
//! display/index completion helpers shared with [`crate::infer`].

use zed_diag::DiagDoc;
use zed_domains::Interval;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{DisplayExpr, Expr, ExprId};
use zed_types::{FacetRegistry, TypeId, extract_atoms, is_disjoint, is_subtype, without_atoms};

use crate::coll_ops::CollectionOp;
use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode, Step, record};
use crate::infer_step::push_synth_rev;

/// Enters `Expr::ReadFacet` or `Expr::WithFacet`, scheduling synthesis of the
/// receiver/base and every explicit facet argument expression.
pub(crate) fn enter_facet_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    expr: &Expr,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) -> bool {
    match expr {
        Expr::ReadFacet { receiver, facet } => {
            if crate::intrinsics::is_target_intrinsics_expr(inputs.ast, inputs.interner, id) {
                record(env, id, env.arena.any, vals);
                return true;
            }
            work.push(Step::FinishFacet {
                id,
                arg_count: 0,
                keep_base: false,
                facet: Some(*facet),
            });
            push_synth_rev(&[*receiver], work);
            true
        }
        Expr::WithFacet { base, facet, args } => {
            if matches!(
                inputs.interner.resolve(*facet),
                Some("store" | "commit" | "commitMode" | "check")
            ) {
                work.push(Step::FinishFacet {
                    id,
                    arg_count: 0,
                    keep_base: true,
                    facet: None,
                });
                push_synth_rev(&[*base], work);
                return true;
            }
            let arg_exprs: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
            work.push(Step::FinishFacet {
                id,
                arg_count: arg_exprs.len(),
                keep_base: true,
                facet: None,
            });
            push_synth_rev(&arg_exprs, work);
            push_synth_rev(&[*base], work);
            true
        }
        Expr::Without { base, facet, args } => {
            let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
            let facet_name = inputs.interner.resolve(*facet).unwrap_or("_");
            let reg = FacetRegistry::with_prelude();
            let removable = reg
                .id_by_name(facet_name)
                .and_then(|fid| reg.get_by_id(fid))
                .is_some_and(|decl| decl.removable);
            if !removable {
                crate::diag_constraints::push_constrained_diag(
                    env,
                    inputs.interner,
                    DiagDoc::error(
                        crate::facet::E_FACET_INVALID_WITHOUT,
                        span,
                        format!(
                            "facet `{facet_name}` is not removable with `without` (`design/04-04 §2.3.5`)"
                        ),
                    ),
                );
            }
            let arg_exprs: Vec<ExprId> = args
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .filter_map(|a| a.value)
                .collect();
            work.push(Step::FinishFacet {
                id,
                arg_count: arg_exprs.len(),
                keep_base: true,
                facet: None,
            });
            push_synth_rev(&arg_exprs, work);
            push_synth_rev(&[*base], work);
            true
        }
        _ => false,
    }
}

/// Finishes `Step::FinishFacet`, consuming checked facet argument types and
/// recording `base_ty` for `WithFacet`, `Utf8String` for `::units`, runtime
/// `Utf8String` views (`::u8`, `::codepoints`), or `any` for other static
/// `ReadFacet` queries.
pub(crate) fn finish_facet_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    arg_count: usize,
    keep_base: bool,
    facet: Option<SymId>,
    vals: &mut Vec<TypeId>,
) {
    let interner = inputs.interner;
    let arg_start = vals.len().saturating_sub(arg_count);
    vals.truncate(arg_start);
    let base_ty = vals.pop().unwrap_or(env.arena.never);
    let res = if keep_base {
        base_ty
    } else if facet.and_then(|s| interner.resolve(s)) == Some("units") {
        // `x::units` is the static unit text of `x` (`design/04-04 §3`); the
        // unit pass records its value.
        env.arena.str_ty
    } else if let Some(&elem_ty) = facet.and_then(|s| env.user_facet_elem_types.get(&s)) {
        elem_ty
    } else if facet.and_then(|s| interner.resolve(s)) == Some("inexact") {
        env.arena.bool_ty
    } else if facet.and_then(|s| interner.resolve(s)) == Some("precision") {
        let tags: Vec<TypeId> = ["exact", "ieee", "approx", "quantized"]
            .into_iter()
            .filter_map(|n| interner.get(n))
            .map(|s| env.arena.atom(s))
            .collect();
        if tags.len() == 4 {
            env.arena.union(tags)
        } else {
            env.arena.any_atom
        }
    } else if let Some(ty) =
        crate::keypath_check::try_check_keypath_read_facet(env, inputs, id, base_ty, facet)
    {
        ty
    } else if let Some(ty) = try_check_str_read_facet(env, interner, id, base_ty, facet) {
        ty
    } else if let Some(ty) =
        crate::coll_corpus::try_check_corpus_read_facet(env, interner, id, base_ty, facet)
    {
        ty
    } else {
        env.arena.any
    };
    record(env, id, res, vals);
}

fn try_check_str_read_facet(
    env: &mut TypeEnv,
    interner: &Interner,
    id: ExprId,
    recv_ty: TypeId,
    facet: Option<SymId>,
) -> Option<TypeId> {
    let fname = facet.and_then(|s| interner.resolve(s))?;
    if !matches!(
        fname,
        "u8" | "codepoints" | "chars" | "nfc" | "nfd" | "nfkc" | "nfkd"
    ) {
        return None;
    }
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    let pure = without_atoms(&mut env.arena, recv_ty);
    if pure == env.arena.never || !is_subtype(&env.arena, pure, env.arena.str_ty).unwrap_or(false) {
        return None;
    }
    let (cop, out_ty) = match fname {
        "u8" => (CollectionOp::StrBytes, env.arena.bytes_ty),
        "codepoints" | "chars" => {
            let low = env.arena.int_interval(Interval::from_i64(0, 0xD7FF));
            let high = env
                .arena
                .int_interval(Interval::from_i64(0xE000, 0x10_FFFF));
            let cp_ty = env.arena.union([low, high]);
            (CollectionOp::StrCodepoints, env.arena.array(cp_ty))
        }
        "nfc" => (CollectionOp::StrNfc, env.arena.str_ty),
        "nfd" => (CollectionOp::StrNfd, env.arena.str_ty),
        "nfkc" => (CollectionOp::StrNfkc, env.arena.str_ty),
        "nfkd" => (CollectionOp::StrNfkd, env.arena.str_ty),
        _ => return None,
    };
    env.coll_ops.insert(id, cop);
    Some(if atoms == env.arena.never {
        out_ty
    } else {
        env.arena.union([out_ty, atoms])
    })
}

/// Schedules synthesis for `Expr::Display` (`{}`, `{ 1, 2 }`, `{ k -> v }`).
pub(crate) fn enter_display_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    display: &DisplayExpr,
    mode: CheckMode,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match display {
        DisplayExpr::Empty => {
            let empty_map = env.arena.map(env.arena.never, env.arena.never);
            let empty_set = env.arena.set(env.arena.never);
            let want_set = matches!(
                mode,
                CheckMode::Check(exp)
                    if !is_subtype(&env.arena, empty_map, exp).unwrap_or(false)
                        && is_subtype(&env.arena, empty_set, exp).unwrap_or(false)
            );
            let (op, ty) = if want_set {
                (crate::coll_ops::CollectionOp::SetMake, empty_set)
            } else {
                env.const_maps.record_empty(id);
                (crate::coll_ops::CollectionOp::MapMake, empty_map)
            };
            env.coll_ops.insert(id, op);
            env.set_expr_type(id, ty);
            vals.push(ty);
        }
        DisplayExpr::Set(items) => {
            let spans = items
                .iter()
                .map(|&e| inputs.ast.expr_span(e).unwrap_or_else(Span::synthetic))
                .collect();
            work.push(Step::FinishDisplay {
                id,
                is_map: false,
                spans,
            });
            push_synth_rev(items, work);
        }
        DisplayExpr::BiMap(entries) => {
            crate::bimap::check_dup_bimap_entries(env, inputs, entries);
            let spans = entries
                .iter()
                .map(|&(k, _)| inputs.ast.expr_span(k).unwrap_or_else(Span::synthetic))
                .collect();
            work.push(Step::FinishDisplay {
                id,
                is_map: true,
                spans,
            });
            for &(k, v) in entries.iter().rev() {
                work.push(Step::EnterExpr {
                    id: v,
                    mode: CheckMode::Synth,
                });
                work.push(Step::EnterExpr {
                    id: k,
                    mode: CheckMode::Synth,
                });
            }
        }
        DisplayExpr::Map(entries) => {
            check_dup_map_literal_keys(env, inputs, entries);
            let spans = entries
                .iter()
                .map(|&(k, _)| inputs.ast.expr_span(k).unwrap_or_else(Span::synthetic))
                .collect();
            work.push(Step::FinishDisplay {
                id,
                is_map: true,
                spans,
            });
            for &(k, v) in entries.iter().rev() {
                work.push(Step::EnterExpr {
                    id: v,
                    mode: CheckMode::Synth,
                });
                work.push(Step::EnterExpr {
                    id: k,
                    mode: CheckMode::Synth,
                });
            }
        }
    }
}

/// Finishes synthesis for set and map display literals (`{ 1, 2 }`, `{ k -> v }`).
pub(crate) fn finish_display_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    is_map: bool,
    spans: &[Span],
    vals: &mut Vec<TypeId>,
) -> TypeId {
    if !is_map {
        let start = vals.len().saturating_sub(spans.len());
        let elems: Vec<TypeId> = vals.drain(start..).collect();
        for (&ty, &sp) in elems.iter().zip(spans) {
            crate::coll_ops::check_key_type(env, inputs.interner, ty, sp);
        }
        env.coll_ops
            .insert(id, crate::coll_ops::CollectionOp::SetMake);
        let elem_ty = env.arena.union(elems);
        return env.arena.set(elem_ty);
    }
    let start = vals.len().saturating_sub(spans.len() * 2);
    let raw: Vec<TypeId> = vals.drain(start..).collect();
    let mut keys = Vec::with_capacity(spans.len());
    let mut vs = Vec::with_capacity(spans.len());
    if let Some(Expr::Display(DisplayExpr::BiMap(entries))) = inputs.ast.expr(id) {
        for &[k, v] in raw.as_chunks::<2>().0 {
            keys.push(k);
            vs.push(v);
        }
        let val_spans: Vec<Span> = entries
            .iter()
            .map(|&(_, v)| inputs.ast.expr_span(v).unwrap_or_else(Span::synthetic))
            .collect();
        return crate::bimap::synthesize_bimap_literal(
            env, inputs, id, &keys, &vs, spans, &val_spans,
        );
    }
    for (&[k, v], &sp) in raw.as_chunks::<2>().0.iter().zip(spans) {
        crate::coll_ops::check_key_type(env, inputs.interner, k, sp);
        keys.push(k);
        vs.push(v);
    }
    env.coll_ops
        .insert(id, crate::coll_ops::CollectionOp::MapMake);
    crate::coll_ops::map_guarantee::synthesize_map_literal(
        env,
        inputs.ast,
        inputs.interner,
        id,
        &keys,
        &vs,
    )
}

/// Completes indexing synthesis for `receiver[index]`.
pub(crate) fn finish_index_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    vals: &mut Vec<TypeId>,
) -> TypeId {
    let idx_ty = vals.pop().unwrap_or(env.arena.never);
    let recv_ty = vals.pop().unwrap_or(env.arena.never);
    let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    crate::coll_ops::check_index_op(env, inputs, id, recv_ty, idx_ty, span)
}

/// Completes `expr is [not] T` synthesis.
pub(crate) fn finish_is(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    negated: bool,
    ast_ty: zed_syntax::ast::TypeId,
    vals: &mut Vec<TypeId>,
) -> TypeId {
    let expr_ty = vals.pop().unwrap_or(env.arena.never);
    let test_ty = crate::narrow::lower_is_test_type(
        env,
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        ast_ty,
    );
    env.is_test_types.insert(id, test_ty);
    if is_subtype(&env.arena, expr_ty, test_ty).unwrap_or(false) {
        env.arena.bool_lit(!negated)
    } else if is_disjoint(&env.arena, expr_ty, test_ty).unwrap_or(false) {
        env.arena.bool_lit(negated)
    } else {
        env.arena.bool_ty
    }
}

/// Schedules synthesis for parallel boolean (`&&&`/`|||`) and indexing expressions.
pub(crate) fn enter_par_or_index(id: ExprId, expr: &Expr, span: Span, work: &mut Vec<Step>) {
    match expr {
        Expr::ParBool { op, operands } => {
            work.push(Step::FinishParBool {
                id,
                op: *op,
                operands: operands.clone(),
                span,
            });
            push_synth_rev(operands, work);
        }
        Expr::Index { receiver, index } => {
            work.push(Step::FinishIndex { id });
            push_synth_rev(&[*receiver, *index], work);
        }
        _ => {}
    }
}

/// Expressions whose synthesis intentionally yields `any` without child typing.
pub(crate) const fn is_any_synth_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::OpFunc(_)
            | Expr::Error
            | Expr::For { .. }
            | Expr::Loop { .. }
            | Expr::MutMethodCall { .. }
    )
}

/// Permanent diagnostic code for duplicate static literal keys in a map display (`SPEC-04`).
pub const E_DUP_MAP_KEY: &str = "E_DUP_MAP_KEY";

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum MapLitKey {
    Int(zed_num::Int),
    FloatBits(u64),
    Str(String),
    Bool(bool),
    Atom(SymId),
    Tuple(Vec<MapLitKey>),
}

fn static_map_lit_key(inputs: &CheckInputs<'_>, mut key: ExprId) -> Option<MapLitKey> {
    while let Some(Expr::Annotated { expr, .. }) = inputs.ast.expr(key) {
        key = *expr;
    }
    if let Some(n) = crate::lit::eval_const_int(inputs.ast, inputs.interner, key) {
        return Some(MapLitKey::Int(n));
    }
    if let Some(f) = crate::lit::eval_const_f64(inputs.ast, inputs.interner, key)
        && !f.is_nan()
    {
        let bits = if f == 0.0 {
            0.0_f64.to_bits()
        } else {
            f.to_bits()
        };
        return Some(MapLitKey::FloatBits(bits));
    }
    match inputs.ast.expr(key)? {
        Expr::String(sym) => {
            crate::lit::unescape_string_lit(inputs.interner.resolve(*sym)?).map(MapLitKey::Str)
        }
        Expr::Bool(b) => Some(MapLitKey::Bool(*b)),
        Expr::Atom(sym) => Some(MapLitKey::Atom(*sym)),
        Expr::Tuple(es) => {
            let mut out = Vec::with_capacity(es.len());
            for &sub in es {
                out.push(static_map_lit_key(inputs, sub)?);
            }
            Some(MapLitKey::Tuple(out))
        }
        _ => None,
    }
}

fn check_dup_map_literal_keys(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    entries: &[(ExprId, ExprId)],
) {
    let mut seen: FastHashSet<MapLitKey> = FastHashSet::default();
    for &(k, _) in entries {
        let Some(lit) = static_map_lit_key(inputs, k) else {
            continue;
        };
        if !seen.insert(lit) {
            let sp = inputs.ast.expr_span(k).unwrap_or_else(Span::synthetic);
            env.diags.push(DiagDoc::error(
                E_DUP_MAP_KEY,
                sp,
                "duplicate literal key in map display (`design/06-04`)",
            ));
        }
    }
}
