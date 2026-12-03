//! Surface AST lambda and key-extractor analysis for [`OrderKeyId`] and
//! element-wise `.map` order propagation (`R3-02b2`).
//!
//! 100% iterative (zero native AST recursion).

use zed_domains::{InjectivityOutcome, KeyDomain, check_injective};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_syntax::ast::{AstArena, Expr, ExprId, UnaryOp};
use zed_types::{TypeArena, TypeId};

use crate::infer::CheckInputs;
use crate::lit::parse_int_lexeme;
use crate::order::ast_walk::{contains_control_or_discarded_stmt, expr_uses_param};
use crate::order::check_helpers::preserves_field_path;
use crate::order::field_alg::{canonicalize_key_expr, fold_field_algebra, resolve_field_path_type};
use crate::order::lattice::{OrderKeyId, OrderRelation, SeqOrderFact};
use crate::order::mono_alg::{Monotonicity, propagate_monotone_order};
use crate::order::monotone::classify_key_expr_monotonicity;
use crate::witness::{WitnessContext, extract_key_expr, resolved_expr_def, type_to_key_domain};

/// Canonicalized key extractor extracted from a surface lambda or function reference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ExtractedOrderKey {
    /// Canonical alpha-equivalent identifier of the full key expression.
    pub(crate) key_id: OrderKeyId,
    /// Optional underlying base key together with proven monotonicity relative to it.
    pub(crate) derived_from: Option<(OrderKeyId, Monotonicity)>,
    /// `true` when a 2-arg callback may depend on its first (index/key) parameter
    /// and therefore does NOT induce a reusable post-sort sequence order.
    pub(crate) position_dependent: bool,
    /// `true` when the callback is literally `(k, _v) -> k` (direct map/set key projection).
    pub(crate) is_first_param_proj: bool,
}

impl ExtractedOrderKey {
    pub(crate) fn direct(key_id: OrderKeyId) -> Self {
        Self {
            derived_from: Some((key_id.clone(), Monotonicity::StrictIncreasing)),
            key_id,
            position_dependent: false,
            is_first_param_proj: false,
        }
    }

    pub(crate) fn opaque(key_id: OrderKeyId) -> Self {
        Self {
            key_id,
            derived_from: None,
            position_dependent: false,
            is_first_param_proj: false,
        }
    }

    pub(crate) fn pos_dependent(key_id: OrderKeyId, is_first_param_proj: bool) -> Self {
        Self {
            key_id,
            derived_from: None,
            position_dependent: true,
            is_first_param_proj,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ParamRef {
    pub(crate) sym: SymId,
    pub(crate) def: Option<DefId>,
}

/// Extracts a canonical [`ExtractedOrderKey`] from the first argument expression
/// in `arg_exprs`, falling back to the identity key when absent.
pub(crate) fn extract_first_arg_key(
    inputs: &CheckInputs<'_>,
    arena: &mut TypeArena,
    binder_defs: &FastHashMap<(SymId, zed_span::Span), DefId>,
    arg_exprs: &[ExprId],
    elem_ty: TypeId,
    two_arg: bool,
) -> ExtractedOrderKey {
    if let Some(&ke) = arg_exprs.first() {
        extract_order_key(inputs, arena, binder_defs, ke, elem_ty, two_arg)
    } else {
        ExtractedOrderKey::direct(OrderKeyId::identity())
    }
}

/// Extracts a canonical [`ExtractedOrderKey`] from a key-extractor expression.
pub(crate) fn extract_order_key(
    inputs: &CheckInputs<'_>,
    arena: &mut TypeArena,
    binder_defs: &FastHashMap<(SymId, zed_span::Span), DefId>,
    key_expr: ExprId,
    elem_ty: TypeId,
    two_arg: bool,
) -> ExtractedOrderKey {
    let expr = unwrap_trivial_blocks(inputs.ast, key_expr);
    if let Some(Expr::Name(sym)) = inputs.ast.expr(expr) {
        let name = inputs.interner.resolve(*sym).unwrap_or("?");
        let key_id = match resolved_expr_def(inputs.resolved, expr) {
            Some(def) => OrderKeyId::from_canonical(format!("fn:{name}#{}", def.0)),
            None => OrderKeyId::named_fn(name),
        };
        return if two_arg {
            ExtractedOrderKey::pos_dependent(key_id, false)
        } else {
            ExtractedOrderKey::direct(key_id)
        };
    }
    let Some(Expr::Lambda { params, body }) = inputs.ast.expr(expr) else {
        let kid = OrderKeyId::from_canonical(format!("expr:{}", expr.0));
        return if two_arg {
            ExtractedOrderKey::pos_dependent(kid, false)
        } else {
            ExtractedOrderKey::opaque(kid)
        };
    };
    let Some(param) = params.first() else {
        return ExtractedOrderKey::opaque(OrderKeyId::from_canonical("const:unit"));
    };
    let body = unwrap_trivial_blocks(inputs.ast, *body);
    if params.len() == 2 {
        let key_param = ParamRef {
            sym: param.name,
            def: binder_defs.get(&(param.name, param.span)).copied(),
        };
        if matches_param(inputs, body, key_param) {
            return ExtractedOrderKey::pos_dependent(OrderKeyId::from_canonical("map_key"), true);
        }
        if expr_uses_param(inputs, body, key_param.sym, key_param.def) {
            return ExtractedOrderKey::pos_dependent(
                OrderKeyId::from_canonical(format!("pos_lambda:{}", body.0)),
                false,
            );
        }
    }
    let val_param = if params.len() == 2 { &params[1] } else { param };
    let target = ParamRef {
        sym: val_param.name,
        def: binder_defs.get(&(val_param.name, val_param.span)).copied(),
    };
    extract_body_order_key(inputs, arena, target, body, elem_ty)
}

pub(crate) fn unwrap_trivial_blocks(ast: &AstArena, mut id: ExprId) -> ExprId {
    while let Some(Expr::Block {
        stmts,
        tail: Some(t),
    }) = ast.expr(id)
    {
        if stmts.is_empty() {
            id = *t;
        } else {
            break;
        }
    }
    id
}

pub(crate) fn matches_param(inputs: &CheckInputs<'_>, eid: ExprId, param: ParamRef) -> bool {
    let Some(Expr::Name(sym)) = inputs.ast.expr(eid) else {
        return false;
    };
    if let Some(pdef) = param.def
        && let Some(edef) = resolved_expr_def(inputs.resolved, eid)
    {
        return pdef == edef;
    }
    *sym == param.sym
}

fn extract_body_order_key(
    inputs: &CheckInputs<'_>,
    arena: &mut TypeArena,
    param: ParamRef,
    body: ExprId,
    elem_ty: TypeId,
) -> ExtractedOrderKey {
    if matches_param(inputs, body, param) {
        return ExtractedOrderKey::direct(OrderKeyId::identity());
    }
    if let Some(path) = peel_field_path(inputs, body, param) {
        let refs: Vec<&str> = path.iter().map(String::as_str).collect();
        return ExtractedOrderKey::direct(OrderKeyId::field_path(&refs));
    }
    if let Some(indices) = peel_tuple_indices(inputs, body, param) {
        return ExtractedOrderKey::direct(OrderKeyId::tuple_index(&indices));
    }
    if let Some(Expr::Tuple(elems)) = inputs.ast.expr(body)
        && !elems.is_empty()
    {
        return extract_tuple_key(inputs, arena, param, elems, elem_ty);
    }
    if let Some(extracted) = extract_direct_algebra_key(inputs, arena, param, body, elem_ty) {
        return extracted;
    }
    if let Some(extracted) = extract_field_algebra_key(inputs, arena, param, body, elem_ty) {
        return extracted;
    }
    ExtractedOrderKey::opaque(OrderKeyId::from_canonical(format!("lambda:{}", body.0)))
}

fn extract_tuple_key(
    inputs: &CheckInputs<'_>,
    arena: &mut TypeArena,
    param: ParamRef,
    root_elems: &[ExprId],
    elem_ty: TypeId,
) -> ExtractedOrderKey {
    enum Step {
        Eval(ExprId),
        Join(usize),
    }
    let mut work = vec![Step::Join(root_elems.len())];
    for &e in root_elems.iter().rev() {
        work.push(Step::Eval(e));
    }
    let mut parts: Vec<OrderKeyId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Join(n) => {
                let start = parts.len().saturating_sub(n);
                let elems: Vec<OrderKeyId> = parts.drain(start..).collect();
                parts.push(OrderKeyId::tuple_composite(&elems));
            }
            Step::Eval(eid) => {
                let cur = unwrap_trivial_blocks(inputs.ast, eid);
                if let Some(Expr::Tuple(nested)) = inputs.ast.expr(cur)
                    && !nested.is_empty()
                {
                    work.push(Step::Join(nested.len()));
                    for &sub in nested.iter().rev() {
                        work.push(Step::Eval(sub));
                    }
                } else {
                    parts.push(extract_scalar_subkey(inputs, arena, param, cur, elem_ty));
                }
            }
        }
    }
    ExtractedOrderKey::direct(parts.pop().unwrap_or_else(OrderKeyId::identity))
}

fn extract_scalar_subkey(
    inputs: &CheckInputs<'_>,
    arena: &mut TypeArena,
    param: ParamRef,
    body: ExprId,
    elem_ty: TypeId,
) -> OrderKeyId {
    if matches_param(inputs, body, param) {
        return OrderKeyId::identity();
    }
    if let Some(path) = peel_field_path(inputs, body, param) {
        let refs: Vec<&str> = path.iter().map(String::as_str).collect();
        return OrderKeyId::field_path(&refs);
    }
    if let Some(indices) = peel_tuple_indices(inputs, body, param) {
        return OrderKeyId::tuple_index(&indices);
    }
    if let Some(ext) = extract_direct_algebra_key(inputs, arena, param, body, elem_ty) {
        return ext.key_id;
    }
    if let Some(ext) = extract_field_algebra_key(inputs, arena, param, body, elem_ty) {
        return ext.key_id;
    }
    OrderKeyId::from_canonical(format!("lambda:{}", body.0))
}

pub(crate) fn peel_field_path(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    param: ParamRef,
) -> Option<Vec<String>> {
    let mut rev_segs = Vec::new();
    let mut cur = unwrap_trivial_blocks(inputs.ast, root);
    while let Some(Expr::Field { receiver, field }) = inputs.ast.expr(cur) {
        let name = inputs.interner.resolve(*field)?;
        rev_segs.push(name.to_owned());
        cur = unwrap_trivial_blocks(inputs.ast, *receiver);
    }
    if rev_segs.is_empty() || !matches_param(inputs, cur, param) {
        return None;
    }
    rev_segs.reverse();
    Some(rev_segs)
}

fn peel_tuple_indices(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    param: ParamRef,
) -> Option<Vec<usize>> {
    let mut rev_idx = Vec::new();
    let mut cur = unwrap_trivial_blocks(inputs.ast, root);
    while let Some(Expr::Index { receiver, index }) = inputs.ast.expr(cur) {
        let Some(Expr::Int(sym)) = inputs.ast.expr(*index) else {
            return None;
        };
        let n = inputs
            .interner
            .resolve(*sym)
            .and_then(|s| parse_int_lexeme(s, false))
            .and_then(|v| v.to_i64())
            .and_then(|v| usize::try_from(v).ok())?;
        rev_idx.push(n);
        cur = unwrap_trivial_blocks(inputs.ast, *receiver);
    }
    if rev_idx.is_empty() || !matches_param(inputs, cur, param) {
        return None;
    }
    rev_idx.reverse();
    Some(rev_idx)
}

fn extract_direct_algebra_key(
    inputs: &CheckInputs<'_>,
    arena: &TypeArena,
    param: ParamRef,
    body: ExprId,
    elem_ty: TypeId,
) -> Option<ExtractedOrderKey> {
    if contains_control_or_discarded_stmt(inputs.ast, body) {
        return None;
    }
    let dom = type_to_key_domain(arena, elem_ty);
    if !matches!(dom, KeyDomain::Int(_) | KeyDomain::Rat { .. }) {
        return extract_pure_literal_const_key(inputs, body);
    }
    let ctx = WitnessContext {
        ast: inputs.ast,
        resolved: inputs.resolved,
        interner: inputs.interner,
        arena,
        key_params: vec![(param.sym, param.def, elem_ty)],
        value_param: None,
        injective_fns: FastHashMap::default(),
        unique_fields: FastHashMap::default(),
    };
    let (key_expr, _targets) = extract_key_expr(&ctx, body);
    let canonical = canonicalize_key_expr(&key_expr, "id", inputs.interner)?;
    let witness = match check_injective(&key_expr, std::slice::from_ref(&dom)) {
        InjectivityOutcome::Proven(w) => Some(w),
        _ => None,
    };
    let mono = classify_key_expr_monotonicity(&key_expr, &dom, witness.as_ref());
    Some(ExtractedOrderKey {
        key_id: OrderKeyId::from_canonical(canonical),
        derived_from: mono.is_monotone().then(|| (OrderKeyId::identity(), mono)),
        position_dependent: false,
        is_first_param_proj: false,
    })
}

fn extract_pure_literal_const_key(
    inputs: &CheckInputs<'_>,
    body: ExprId,
) -> Option<ExtractedOrderKey> {
    let canonical = match inputs.ast.expr(body)? {
        Expr::Int(sym) => {
            let n = inputs
                .interner
                .resolve(*sym)
                .and_then(|s| parse_int_lexeme(s, false))?;
            format!("int:{n}")
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            let Expr::Int(sym) = inputs.ast.expr(*operand)? else {
                return None;
            };
            let n = inputs
                .interner
                .resolve(*sym)
                .and_then(|s| parse_int_lexeme(s, true))?;
            format!("int:{n}")
        }
        Expr::Bool(b) => format!("bool:{b}"),
        Expr::Atom(sym) => format!("atom:#{}", inputs.interner.resolve(*sym)?),
        _ => return None,
    };
    Some(ExtractedOrderKey {
        key_id: OrderKeyId::from_canonical(canonical),
        derived_from: Some((OrderKeyId::identity(), Monotonicity::Constant)),
        position_dependent: false,
        is_first_param_proj: false,
    })
}

fn extract_field_algebra_key(
    inputs: &CheckInputs<'_>,
    arena: &mut TypeArena,
    param: ParamRef,
    body: ExprId,
    elem_ty: TypeId,
) -> Option<ExtractedOrderKey> {
    if contains_control_or_discarded_stmt(inputs.ast, body) {
        return None;
    }
    let (field_path, key_expr) = fold_field_algebra(inputs, param, body)?;
    let refs: Vec<&str> = field_path.iter().map(String::as_str).collect();
    let base_key = OrderKeyId::field_path(&refs);
    let field_ty =
        resolve_field_path_type(arena, inputs.interner, elem_ty, &refs).unwrap_or(arena.any);
    let dom = type_to_key_domain(arena, field_ty);
    if !matches!(dom, KeyDomain::Int(_) | KeyDomain::Rat { .. }) {
        return None;
    }
    let witness = match check_injective(&key_expr, std::slice::from_ref(&dom)) {
        InjectivityOutcome::Proven(w) => Some(w),
        _ => None,
    };
    let mono = classify_key_expr_monotonicity(&key_expr, &dom, witness.as_ref());
    let canonical = canonicalize_key_expr(&key_expr, &base_key.canonical, inputs.interner)?;
    Some(ExtractedOrderKey {
        key_id: OrderKeyId::from_canonical(canonical),
        derived_from: mono.is_monotone().then_some((base_key, mono)),
        position_dependent: false,
        is_first_param_proj: false,
    })
}

/// Propagates `input_order` through a `.map(f)` lambda expression, returning
/// `(output_order, classified_monotonicity)`.
pub(crate) fn propagate_map_lambda_order(
    inputs: &CheckInputs<'_>,
    arena: &mut TypeArena,
    binder_defs: &FastHashMap<(SymId, zed_span::Span), DefId>,
    input_order: &SeqOrderFact,
    map_fn: ExprId,
    elem_ty: TypeId,
) -> (SeqOrderFact, Monotonicity) {
    if input_order.is_trivial() {
        return (SeqOrderFact::Trivial, Monotonicity::StrictIncreasing);
    }
    let expr = unwrap_trivial_blocks(inputs.ast, map_fn);
    let Some(Expr::Lambda { params, body }) = inputs.ast.expr(expr) else {
        return (SeqOrderFact::Unknown, Monotonicity::NonMonotone);
    };
    if params.len() != 1 {
        return (SeqOrderFact::Unknown, Monotonicity::NonMonotone);
    }
    let p0 = &params[0];
    let param = ParamRef {
        sym: p0.name,
        def: binder_defs.get(&(p0.name, p0.span)).copied(),
    };
    let body = unwrap_trivial_blocks(inputs.ast, *body);

    if let SeqOrderFact::Ordered(rel) = input_order
        && let Some(key_path) = rel.key_id.as_field_path()
        && !contains_control_or_discarded_stmt(inputs.ast, body)
        && preserves_field_path(inputs, param, body, &key_path)
    {
        return (
            SeqOrderFact::Ordered(rel.clone()),
            Monotonicity::StrictIncreasing,
        );
    }

    let extracted = extract_body_order_key(inputs, arena, param, body, elem_ty);
    let Some((base_key, mono)) = extracted.derived_from else {
        return (SeqOrderFact::Unknown, Monotonicity::NonMonotone);
    };
    if mono == Monotonicity::Constant {
        return (propagate_monotone_order(input_order, mono), mono);
    }
    match input_order {
        SeqOrderFact::Ordered(rel) if rel.key_id == base_key => {
            let projected = SeqOrderFact::Ordered(OrderRelation::new(
                OrderKeyId::identity(),
                rel.dir,
                rel.strict,
                rel.stable,
            ));
            (propagate_monotone_order(&projected, mono), mono)
        }
        _ => (SeqOrderFact::Unknown, Monotonicity::NonMonotone),
    }
}
