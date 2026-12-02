//! Canonical interner-independent [`KeyExpr`] formatting, iterative
//! field-projected algebraic folding (`e.ts div 60`, `-e.score`), and field/tuple
//! path type resolution (`R3-02b2`).

use zed_domains::{Bound, Interval, KeyExpr, PieceBranch};
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{BinOp, Expr, ExprId, UnaryOp};
use zed_types::{TypeArena, TypeId, TypeNode, record_field_type, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::lit::parse_int_lexeme;
use crate::order::key_extract::{ParamRef, peel_field_path, unwrap_trivial_blocks};
use crate::order::lattice::{OrderDir, SeqOrderFact};
use crate::order::monotone::extract_univariate_linear;
use crate::remap::CollShape;

enum CanonStep<'a> {
    Visit(&'a KeyExpr),
    WrapPrefix(String),
    WrapSuffix(String),
    JoinTuple(usize),
}

/// Formats a [`KeyExpr`] into a deterministic, interner-independent canonical
/// string over coordinate label `coord_label` (e.g., `"id"` or `"field:ts"`).
///
/// 100% iterative using an explicit worklist stack.
#[must_use]
pub fn canonicalize_key_expr(
    root: &KeyExpr,
    coord_label: &str,
    interner: &Interner,
) -> Option<String> {
    let mut work = vec![CanonStep::Visit(root)];
    let mut parts: Vec<String> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            CanonStep::WrapPrefix(prefix) => {
                let inner = parts.pop()?;
                parts.push(format!("{prefix}{inner}"));
            }
            CanonStep::WrapSuffix(suffix) => {
                let inner = parts.pop()?;
                parts.push(format!("{inner}{suffix}"));
            }
            CanonStep::JoinTuple(n) => {
                let start = parts.len().checked_sub(n)?;
                let elems: Vec<String> = parts.drain(start..).collect();
                parts.push(format!("tuple:({})", elems.join(",")));
            }
            CanonStep::Visit(expr) => {
                visit_canon_expr(expr, coord_label, interner, &mut work, &mut parts)?;
            }
        }
    }
    parts.pop()
}

fn visit_canon_expr<'a>(
    expr: &'a KeyExpr,
    coord_label: &str,
    interner: &Interner,
    work: &mut Vec<CanonStep<'a>>,
    parts: &mut Vec<String>,
) -> Option<()> {
    match expr {
        KeyExpr::Coord(0) => parts.push(coord_label.to_owned()),
        KeyExpr::Coord(c) => parts.push(format!("k{c}")),
        KeyExpr::ConstInt(n) => parts.push(format!("int:{n}")),
        KeyExpr::ConstRat(r) => parts.push(format!("rat:{r}")),
        KeyExpr::ConstTag(t) => {
            let s = interner.resolve(SymId(*t)).unwrap_or("tag");
            parts.push(format!("atom:#{s}"));
        }
        KeyExpr::IntLinear { terms, offset } => {
            parts.push(format_int_linear(terms, offset, coord_label));
        }
        KeyExpr::RatLinear { terms, offset } => {
            parts.push(format_rat_linear(terms, offset, coord_label));
        }
        KeyExpr::IntPow { coord: 0, exp } => parts.push(format!("pow({coord_label},{exp})")),
        KeyExpr::IntPow { coord, exp } => parts.push(format!("pow(k{coord},{exp})")),
        KeyExpr::Div { inner, divisor } => {
            work.push(CanonStep::WrapSuffix(format!(",{divisor})")));
            work.push(CanonStep::WrapPrefix("div(".to_owned()));
            work.push(CanonStep::Visit(inner));
        }
        KeyExpr::Mod { inner, modulus } => {
            work.push(CanonStep::WrapSuffix(format!(",{modulus})")));
            work.push(CanonStep::WrapPrefix("mod(".to_owned()));
            work.push(CanonStep::Visit(inner));
        }
        KeyExpr::Tag { tag_id, inner } => {
            let s = interner.resolve(SymId(*tag_id)).unwrap_or("tag");
            work.push(CanonStep::WrapSuffix(")".to_owned()));
            work.push(CanonStep::WrapPrefix(format!("tag:#{s}(")));
            work.push(CanonStep::Visit(inner));
        }
        KeyExpr::Tuple(elems) => {
            work.push(CanonStep::JoinTuple(elems.len()));
            for e in elems.iter().rev() {
                work.push(CanonStep::Visit(e));
            }
        }
        KeyExpr::Piecewise { branches, .. } => {
            parts.push(format_piecewise_canonical(branches, coord_label));
        }
        KeyExpr::VerifiedCall { .. }
        | KeyExpr::UniqueField { .. }
        | KeyExpr::BitSwizzle { .. }
        | KeyExpr::Opaque { .. } => {
            return None;
        }
    }
    Some(())
}

fn format_int_linear(terms: &[(u32, Int)], offset: &Int, coord_label: &str) -> String {
    let mut parts = Vec::with_capacity(terms.len());
    for (c, v) in terms {
        let cname = if *c == 0 {
            coord_label.to_owned()
        } else {
            format!("k{c}")
        };
        parts.push(format!("{v}*{cname}"));
    }
    format!("int_lin({}+{offset})", parts.join("+"))
}

fn format_rat_linear(terms: &[(u32, Rat)], offset: &Rat, coord_label: &str) -> String {
    let mut parts = Vec::with_capacity(terms.len());
    for (c, v) in terms {
        let cname = if *c == 0 {
            coord_label.to_owned()
        } else {
            format!("k{c}")
        };
        parts.push(format!("{v}*{cname}"));
    }
    format!("rat_lin({}+{offset})", parts.join("+"))
}

fn format_piecewise_canonical(branches: &[PieceBranch], coord_label: &str) -> String {
    let mut items = Vec::with_capacity(branches.len());
    for br in branches {
        let dom = format!("{}", br.domain);
        let lin = match extract_univariate_linear(&br.expr) {
            Some((a, b)) => format!("{a}*{coord_label}+{b}"),
            None => "?".to_owned(),
        };
        items.push(format!("{dom}=>{lin}"));
    }
    format!("piecewise({})", items.join(";"))
}

/// Iteratively folds algebraic expressions referencing a single common field
/// path on `param` (e.g., `e.ts div 60`, `-e.score`, `2 * e.x + 1`).
pub(crate) fn fold_field_algebra(
    inputs: &CheckInputs<'_>,
    param: ParamRef,
    root: ExprId,
) -> Option<(Vec<String>, KeyExpr)> {
    enum Step {
        Eval(ExprId),
        Neg,
        Bin(BinOp),
    }
    let mut common_path: Option<Vec<String>> = None;
    let mut work = vec![Step::Eval(root)];
    let mut vals: Vec<KeyExpr> = Vec::new();

    while let Some(step) = work.pop() {
        match step {
            Step::Neg => {
                let inner = vals.pop()?;
                vals.push(negate_simple(inner)?);
            }
            Step::Bin(op) => {
                let rhs = vals.pop()?;
                let lhs = vals.pop()?;
                vals.push(combine_simple(op, lhs, rhs)?);
            }
            Step::Eval(eid) => {
                let cur = unwrap_trivial_blocks(inputs.ast, eid);
                if let Some(path) = peel_field_path(inputs, cur, param) {
                    if let Some(prev) = &common_path {
                        if *prev != path {
                            return None;
                        }
                    } else {
                        common_path = Some(path);
                    }
                    vals.push(KeyExpr::Coord(0));
                    continue;
                }
                match inputs.ast.expr(cur) {
                    Some(Expr::Int(sym)) => {
                        let n = inputs
                            .interner
                            .resolve(*sym)
                            .and_then(|s| parse_int_lexeme(s, false))?;
                        vals.push(KeyExpr::ConstInt(n));
                    }
                    Some(Expr::Unary {
                        op: UnaryOp::Neg,
                        operand,
                    }) => {
                        work.push(Step::Neg);
                        work.push(Step::Eval(*operand));
                    }
                    Some(Expr::Binary { op, lhs, rhs }) => {
                        work.push(Step::Bin(*op));
                        work.push(Step::Eval(*rhs));
                        work.push(Step::Eval(*lhs));
                    }
                    _ => return None,
                }
            }
        }
    }
    Some((common_path?, vals.pop()?))
}

fn negate_simple(expr: KeyExpr) -> Option<KeyExpr> {
    match expr {
        KeyExpr::ConstInt(n) => Some(KeyExpr::ConstInt(n.neg())),
        KeyExpr::Coord(c) => Some(KeyExpr::IntLinear {
            terms: vec![(c, Int::one().neg())],
            offset: Int::zero(),
        }),
        KeyExpr::IntLinear { terms, offset } => Some(KeyExpr::IntLinear {
            terms: terms.into_iter().map(|(c, v)| (c, v.neg())).collect(),
            offset: offset.neg(),
        }),
        _ => None,
    }
}

fn combine_simple(op: BinOp, lhs: KeyExpr, rhs: KeyExpr) -> Option<KeyExpr> {
    match op {
        BinOp::Add => add_linear(lhs, rhs),
        BinOp::Sub => add_linear(lhs, negate_simple(rhs)?),
        BinOp::Mul => mul_linear(lhs, rhs),
        BinOp::IntDiv => match rhs {
            KeyExpr::ConstInt(d) if d.is_positive() => Some(KeyExpr::Div {
                inner: Box::new(lhs),
                divisor: d,
            }),
            _ => None,
        },
        BinOp::Pow => match (lhs, rhs) {
            (KeyExpr::Coord(coord), KeyExpr::ConstInt(e)) => {
                let small = e.as_small()?;
                let exp = u32::try_from(small).ok()?;
                Some(KeyExpr::IntPow { coord, exp })
            }
            _ => None,
        },
        _ => None,
    }
}

fn make_univariate_lin(slope: Int, offset: Int) -> KeyExpr {
    if slope.is_zero() {
        KeyExpr::ConstInt(offset)
    } else if slope == Int::one() && offset.is_zero() {
        KeyExpr::Coord(0)
    } else {
        KeyExpr::IntLinear {
            terms: vec![(0, slope)],
            offset,
        }
    }
}

fn add_linear(lhs: KeyExpr, rhs: KeyExpr) -> Option<KeyExpr> {
    let (la, lb) = extract_univariate_linear(&lhs)?;
    let (ra, rb) = extract_univariate_linear(&rhs)?;
    Some(make_univariate_lin(la.add(&ra), lb.add(&rb)))
}

fn mul_linear(lhs: KeyExpr, rhs: KeyExpr) -> Option<KeyExpr> {
    if let KeyExpr::ConstInt(k) = lhs {
        let (a, b) = extract_univariate_linear(&rhs)?;
        return Some(make_univariate_lin(a.mul(&k), b.mul(&k)));
    }
    if let KeyExpr::ConstInt(k) = rhs {
        let (a, b) = extract_univariate_linear(&lhs)?;
        return Some(make_univariate_lin(a.mul(&k), b.mul(&k)));
    }
    None
}

/// Resolves the type of a dotted field path `segments` (e.g. `["a", "b"]`) on `ty`
/// iteratively using [`zed_types::record_field_type`].
#[must_use]
pub(crate) fn resolve_field_path_type(
    arena: &mut TypeArena,
    interner: &Interner,
    mut ty: TypeId,
    segments: &[&str],
) -> Option<TypeId> {
    for &seg in segments {
        let sym = interner.get(seg)?;
        ty = record_field_type(arena, ty, sym)?;
    }
    Some(ty)
}

/// Resolves the type of a tuple index chain `indices` on `ty` iteratively.
#[must_use]
pub(crate) fn resolve_tuple_index_type(
    arena: &TypeArena,
    mut ty: TypeId,
    indices: &[usize],
) -> Option<TypeId> {
    for &idx in indices {
        let Some(TypeNode::Tuple(items)) = arena.get(ty) else {
            return None;
        };
        ty = *items.get(idx)?;
    }
    Some(ty)
}

/// Preserves exact or joined array length bounds across length-invariant order
/// transforms (`sort`, `sortBy`, `reverse`, `orderedValues`).
pub(crate) fn preserve_array_len_type(
    arena: &mut TypeArena,
    pure_r: TypeId,
    elem: TypeId,
) -> TypeId {
    if let Some(d) = joined_array_len(arena, pure_r) {
        arena.array_len(elem, d)
    } else {
        arena.array(elem)
    }
}

fn joined_array_len(arena: &TypeArena, pure_r: TypeId) -> Option<zed_domains::IntDomain> {
    match arena.get(pure_r) {
        Some(TypeNode::Array { len: Some(d), .. }) => Some(d.clone()),
        Some(TypeNode::Union(members)) => {
            let mut acc: Option<zed_domains::IntDomain> = None;
            for &m in members {
                let Some(TypeNode::Array { len: Some(d), .. }) = arena.get(m) else {
                    return None;
                };
                acc = Some(match acc {
                    None => d.clone(),
                    Some(prev) => prev.join(d),
                });
            }
            acc
        }
        _ => None,
    }
}

/// Returns `true` iff collection type `ty` statically proves `len <= 1`.
pub(crate) fn is_type_len_le_one(arena: &TypeArena, ty: TypeId) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Array { len: Some(dom), .. }) => dom
            .interval()
            .hi()
            .is_some_and(|hi| *hi <= Bound::Finite(Int::one())),
        Some(TypeNode::Range { elem, .. }) => is_int_type_len_le_one(arena, *elem),
        _ => false,
    }
}

/// Returns `true` iff integer range element domain `ty` is empty or singleton.
pub(crate) fn is_int_type_len_le_one(arena: &TypeArena, ty: TypeId) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Never) => true,
        Some(TypeNode::Int(dom)) => dom.interval().as_singleton().is_some(),
        _ => false,
    }
}

/// Returns `true` iff integer argument type `ty` is empty or bounded above by `1`.
pub(crate) fn is_int_at_most_one(arena: &TypeArena, ty: TypeId) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Never) => true,
        Some(TypeNode::Int(dom)) => dom
            .interval()
            .hi()
            .is_some_and(|hi| *hi <= Bound::Finite(Int::one())),
        _ => false,
    }
}

/// Normalized collection shape for `Bytes` receivers (`[0..=255]` elements).
pub(crate) fn bytes_shape(arena: &mut TypeArena) -> CollShape {
    let byte_ty = arena.int_interval(Interval::from_i64(0, 255));
    let non_neg = arena.int_interval(Interval::at_least(Int::zero()));
    CollShape {
        guarantee: arena.never,
        permission: non_neg,
        val: byte_ty,
        finite: true,
        is_array: true,
        is_set: false,
    }
}

/// Parses an explicit `#asc` / `#desc` direction atom argument, diagnosing invalid values.
pub(crate) fn parse_dir_arg(
    env: &mut TypeEnv,
    interner: &Interner,
    arg: ResolvedCallArg,
) -> OrderDir {
    if let Some(TypeNode::Atom(sym)) = env.arena.get(arg.ty) {
        match interner.resolve(*sym) {
            Some("asc") => return OrderDir::Asc,
            Some("desc") => return OrderDir::Desc,
            _ => {}
        }
    }
    let d = invalid_op_diag(
        &env.arena,
        interner,
        arg.span,
        "sortBy",
        &[arg.ty],
        "order direction argument must be `#asc` or `#desc`",
    );
    push_constrained_diag(env, interner, d);
    OrderDir::Asc
}

/// Returns finite `(lo, hi)` length bounds for an array type when statically known.
pub(crate) fn array_len_bounds(arena: &TypeArena, ty: TypeId) -> Option<(Int, Int)> {
    let Some(TypeNode::Array { len: Some(dom), .. }) = arena.get(ty) else {
        return None;
    };
    let Bound::Finite(lo) = dom.interval().lo()? else {
        return None;
    };
    let Bound::Finite(hi) = dom.interval().hi()? else {
        return None;
    };
    Some((lo.clone(), hi.clone()))
}

/// Propagates the receiver's tracked sort-key `TypeId` onto `dst_id` when
/// `output_order` preserves a non-map `Ordered` key relation.
pub(crate) fn preserve_recv_key_type(
    env: &mut TypeEnv,
    recv_expr: Option<ExprId>,
    dst_id: ExprId,
    output_order: &SeqOrderFact,
) {
    if matches!(output_order, SeqOrderFact::Ordered(r) if r.key_id.canonical != "map_key")
        && let Some(re) = recv_expr
        && let Some(kty) = env.orders.expr_key_type(re)
    {
        env.orders.set_expr_key_type(dst_id, kty);
    }
}

/// Returns `true` iff `ty` (ignoring atoms) is a function type or an
/// intersection containing at least one function member.
pub(crate) fn is_callable_arg(arena: &mut TypeArena, ty: TypeId) -> bool {
    let pure = without_atoms(arena, ty);
    match arena.get(pure) {
        Some(TypeNode::Fn { .. }) => true,
        Some(TypeNode::Inter(members)) => members
            .iter()
            .any(|&m| matches!(arena.get(m), Some(TypeNode::Fn { .. }))),
        _ => false,
    }
}

/// Slices source text covered by non-synthetic `span`.
pub(crate) fn slice_span_text(src: &str, span: Span) -> Option<&str> {
    if span.is_synthetic() {
        return None;
    }
    src.get(span.start.0 as usize..span.end.0 as usize)
}
