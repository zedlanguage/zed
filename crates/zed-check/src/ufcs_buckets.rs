//! First-parameter dispatch buckets (`ParamBucket`, `OverloadBuckets`),
//! value-position overload selection, and infix precedence guard
//! (`E_INFIX_PRECEDENCE`) with verified closed repairs for [`crate::ufcs`].

mod alias_call;
mod value_sel;

pub(crate) use self::alias_call::try_finish_alias_call;
pub(crate) use self::value_sel::{enter_name_expr, eval_pun_arg, expected_call_arg_types_labeled};

use zed_diag::{DiagDoc, RepairOption, TextEdit};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{BytePos, Span};
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};
use zed_types::{Carrier, TypeArena, TypeId, TypeNode};

use crate::diag::E_INFIX_PRECEDENCE;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::repairs::{push_verified, slice_span, wrap_span_repair};

/// Cache key identifying a bucketed candidate set on [`TypeEnv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BucketCacheKey {
    Chain(u32, u32),
    UfcsName(SymId),
    /// Per-unit index of top-level single-name `Decl::Bind` overload aliases.
    TopAliasTable,
}

/// Per-unit top-level `Decl::Bind` overload-alias index cached once on
/// [`TypeEnv::overload_buckets`] under [`BucketCacheKey::TopAliasTable`].
pub(crate) struct TopOverloadAliases {
    /// Maps single-name top-level `Decl::Bind` RHS `ExprId` -> `(DefId, has_type_annotation)`.
    pub(crate) rhs_to_def: FastHashMap<ExprId, (DefId, bool)>,
    /// Maps top-level multi-arm overload alias `DefId` -> target `OverloadSetId`.
    pub(crate) aliases: FastHashMap<DefId, zed_resolve::OverloadSetId>,
}

/// First-parameter dispatch bucket for `O(1)` overload filtering and `O(N log N)`
/// declaration-site coherence checking.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum ParamBucket {
    IntLit(Int),
    Atom(SymId),
    AtomPayload(SymId),
    BoolLit(bool),
    TupleArity(usize),
    SingleCarrier(Carrier),
    Wide,
}

impl ParamBucket {
    pub(crate) const fn parent_carrier(&self) -> Option<Carrier> {
        match self {
            Self::IntLit(_) => Some(Carrier::Int),
            Self::Atom(_) | Self::AtomPayload(_) => Some(Carrier::Atom),
            Self::BoolLit(_) => Some(Carrier::Bool),
            Self::TupleArity(_) => Some(Carrier::Tuple),
            Self::SingleCarrier(_) | Self::Wide => None,
        }
    }
}

fn is_empty_int_dom(dom: &zed_domains::IntDomain) -> bool {
    matches!(dom.interval(), zed_domains::Interval::Empty)
        || dom
            .finite_set()
            .is_some_and(zed_domains::FiniteSet::is_empty)
}

/// Classifies a parameter type into its finest sound first-argument bucket.
pub(crate) fn classify_param_bucket(arena: &TypeArena, ty: TypeId) -> ParamBucket {
    match arena.get(ty) {
        Some(TypeNode::Int(dom)) => {
            if is_empty_int_dom(dom) {
                ParamBucket::Wide
            } else if let Some(val) = dom.interval().as_singleton()
                && dom.contains(val)
            {
                ParamBucket::IntLit(val.clone())
            } else {
                ParamBucket::SingleCarrier(Carrier::Int)
            }
        }
        Some(TypeNode::Atom(sym)) => ParamBucket::Atom(*sym),
        Some(TypeNode::AtomPayload { tag, .. }) => ParamBucket::AtomPayload(*tag),
        Some(TypeNode::BoolLit(b)) => ParamBucket::BoolLit(*b),
        Some(TypeNode::Tuple(elems)) => ParamBucket::TupleArity(elems.len()),
        _ => {
            let mask = arena.carriers(ty);
            let mut iter = mask.iter();
            if let Some(first) = iter.next()
                && iter.next().is_none()
            {
                return ParamBucket::SingleCarrier(first);
            }
            ParamBucket::Wide
        }
    }
}

/// Pre-bucketed candidate index enabling `O(1)` lookup on singleton, atom-tag,
/// tuple-arity, and carrier-partitioned overload sets with exact semantics at
/// every candidate-set size.
pub(crate) struct OverloadBuckets {
    source_len: usize,
    first_def: Option<DefId>,
    last_def: Option<DefId>,
    by_bucket: FastHashMap<ParamBucket, Vec<DefId>>,
    wide: Vec<DefId>,
    pub(crate) top_aliases: Option<Box<TopOverloadAliases>>,
}

impl OverloadBuckets {
    pub(crate) fn from_top_aliases(table: TopOverloadAliases) -> Self {
        Self {
            source_len: 0,
            first_def: None,
            last_def: None,
            by_bucket: FastHashMap::default(),
            wide: Vec::new(),
            top_aliases: Some(Box::new(table)),
        }
    }

    pub(crate) fn build(env: &TypeEnv, candidates: &[DefId]) -> Self {
        let mut by_bucket: FastHashMap<ParamBucket, Vec<DefId>> = FastHashMap::default();
        let mut wide = Vec::new();
        for &def_id in candidates {
            let key = env
                .fn_sigs
                .get(&def_id)
                .and_then(|s| s.params.first())
                .filter(|p| !p.has_default)
                .map_or(ParamBucket::Wide, |p| {
                    classify_param_bucket(&env.arena, p.ty)
                });
            if key == ParamBucket::Wide {
                wide.push(def_id);
            } else {
                by_bucket.entry(key).or_default().push(def_id);
            }
        }
        Self {
            source_len: candidates.len(),
            first_def: candidates.first().copied(),
            last_def: candidates.last().copied(),
            by_bucket,
            wide,
            top_aliases: None,
        }
    }

    pub(crate) fn matches_candidates(&self, candidates: &[DefId]) -> bool {
        self.source_len == candidates.len()
            && self.first_def == candidates.first().copied()
            && self.last_def == candidates.last().copied()
    }

    pub(crate) fn collect_for_arg0(
        &self,
        arena: &TypeArena,
        arg0_ty: TypeId,
    ) -> Option<Vec<DefId>> {
        let mut out = Vec::new();
        self.collect_for_arg0_into(arena, arg0_ty, &mut out)
            .then_some(out)
    }

    pub(crate) fn collect_for_arg0_into(
        &self,
        arena: &TypeArena,
        arg0_ty: TypeId,
        out: &mut Vec<DefId>,
    ) -> bool {
        let Some(key) = bucket_key_for_arg0(arena, arg0_ty) else {
            return false;
        };
        if let Some(exact) = self.by_bucket.get(&key) {
            out.extend_from_slice(exact);
        }
        if let Some(carrier) = key.parent_carrier()
            && let Some(parent) = self.by_bucket.get(&ParamBucket::SingleCarrier(carrier))
        {
            out.extend_from_slice(parent);
        }
        out.extend_from_slice(&self.wide);
        true
    }
}

fn bucket_key_for_arg0(arena: &TypeArena, arg0_ty: TypeId) -> Option<ParamBucket> {
    match arena.get(arg0_ty)? {
        TypeNode::Int(dom) if !is_empty_int_dom(dom) => Some(classify_param_bucket(arena, arg0_ty)),
        TypeNode::Float(_)
        | TypeNode::Atom(_)
        | TypeNode::AtomPayload { .. }
        | TypeNode::BoolLit(_)
        | TypeNode::Bool
        | TypeNode::Rat
        | TypeNode::Utf8String
        | TypeNode::Bytes
        | TypeNode::Unit
        | TypeNode::Record(_)
        | TypeNode::Tuple(_)
        | TypeNode::Array { .. }
        | TypeNode::Set(_)
        | TypeNode::Morphism { .. }
        | TypeNode::Range { .. }
        | TypeNode::Fn { .. } => Some(classify_param_bucket(arena, arg0_ty)),
        _ => None,
    }
}

/// Narrows one immutable candidate chain `(chain_id, slice)` against `arg0_ty`
/// in `O(1)` amortized time, reusing a cached per-chain [`OverloadBuckets`]
/// index for large chains and appending tiny (`<= 4`) per-block chains directly.
pub(crate) fn narrow_chain_for_arg0(
    env: &mut TypeEnv,
    chain_id: u32,
    slice: &[DefId],
    arg0_ty: TypeId,
    out: &mut Vec<DefId>,
) -> bool {
    // Equivalence proof for the `<= 4` fast path (`RUST_STANDARDS.md §4`):
    // Let `S` be the candidate slice and `M(X)` the set of candidates in `X`
    // that pass full argument matching in `collect_matching_candidates`
    // (`crates/zed-check/src/ufcs.rs`). Bucket narrowing computes a sound
    // superset `B(S, arg0_ty)` satisfying `M(S) ⊆ B(S, arg0_ty) ⊆ S`, and the
    // caller (`narrow_two_chains` / `resolve_overload_set`) immediately filters
    // the returned slice through `collect_matching_candidates` + `dedup`. Hence
    // `M(B(S, arg0_ty)) == M(S)` for every `S` and `arg0_ty`, so appending `S`
    // unfiltered when `|S| <= 4` yields the exact same matched candidate set
    // and selected overload as bucketing `S`, avoiding hash-map build overhead
    // on tiny block-local chains.
    if slice.len() <= 4 {
        out.extend_from_slice(slice);
        return true;
    }
    let Ok(len) = u32::try_from(slice.len()) else {
        return false;
    };
    let key = BucketCacheKey::Chain(chain_id, len);
    let needs_build = env
        .overload_buckets
        .get(&key)
        .is_none_or(|b| !b.matches_candidates(slice));
    if needs_build {
        let built = OverloadBuckets::build(env, slice);
        env.overload_buckets.insert(key, built);
    }
    env.overload_buckets
        .get(&key)
        .is_some_and(|b| b.collect_for_arg0_into(&env.arena, arg0_ty, out))
}

/// Validates Zed's infix precedence guard on `lhs ~op~ rhs`: unparenthesized
/// arithmetic, power, or prefix operands adjacent to `~op~` (allowing negative
/// numeric literals such as `-1` only on the right-hand side) are rejected with
/// [`E_INFIX_PRECEDENCE`] and a verified closed repair menu offering both valid
/// parenthesized groupings.
pub(crate) fn check_infix_precedence(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    outer_span: Span,
    op: SymId,
    lhs: ExprId,
    rhs: ExprId,
) {
    let op_name = inputs.interner.resolve(op).unwrap_or("?");
    check_infix_operand(env, inputs, outer_span, op_name, lhs, true);
    check_infix_operand(env, inputs, outer_span, op_name, rhs, false);
}

fn check_infix_operand(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    outer_span: Span,
    op_name: &str,
    operand: ExprId,
    is_lhs: bool,
) {
    let Some(expr) = inputs.ast.expr(operand) else {
        return;
    };
    let child_span = inputs.ast.expr_span(operand).unwrap_or(outer_span);
    if !needs_infix_parens(inputs.ast, expr, is_lhs) {
        return;
    }
    if is_wrapped_in_parens(inputs.source, outer_span, child_span, is_lhs) {
        return;
    }

    let side = if is_lhs { "left" } else { "right" };
    let repairs =
        build_infix_prec_repairs(inputs, outer_span, operand, child_span, is_lhs, op_name);
    let mut diag = DiagDoc::error(
        E_INFIX_PRECEDENCE,
        outer_span,
        format!(
            "unparenthesized operator expression on {side} side of `~{op_name}~` requires explicit parentheses"
        ),
    )
    .with_note("mixing arithmetic/prefix operators with `~infix~` calls requires parentheses to disambiguate grouping");
    diag.repairs = repairs;
    env.push_diag(diag);
}

const fn is_infix_guarded_binop(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add
            | BinOp::Sub
            | BinOp::Concat
            | BinOp::Mul
            | BinOp::Div
            | BinOp::IntDiv
            | BinOp::Mod
            | BinOp::Pow
    )
}

fn needs_infix_parens(ast: &AstArena, expr: &Expr, is_lhs: bool) -> bool {
    match expr {
        Expr::Binary { op, .. } => is_infix_guarded_binop(*op),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            is_lhs
                || !matches!(
                    ast.expr(*operand),
                    Some(Expr::Int(_) | Expr::Float(_) | Expr::Rat(_))
                )
        }
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => true,
        _ => false,
    }
}

fn is_wrapped_in_parens(
    source: Option<&str>,
    outer_span: Span,
    child_span: Span,
    is_lhs: bool,
) -> bool {
    if let Some(src) = source {
        let before = Span::new(outer_span.file, outer_span.start, child_span.start);
        let after = Span::new(outer_span.file, child_span.end, outer_span.end);
        let has_open = slice_span(src, before)
            .and_then(|s| s.bytes().rev().find(|b| !b.is_ascii_whitespace()))
            == Some(b'(');
        let has_close = slice_span(src, after)
            .and_then(|s| s.bytes().find(|b| !b.is_ascii_whitespace()))
            == Some(b')');
        return has_open && has_close;
    }
    if is_lhs {
        child_span.start > outer_span.start
    } else {
        child_span.end < outer_span.end
    }
}

fn build_infix_prec_repairs(
    inputs: &CheckInputs<'_>,
    outer_span: Span,
    operand: ExprId,
    child_span: Span,
    is_lhs: bool,
    op_name: &str,
) -> Vec<RepairOption> {
    let mut repairs = Vec::new();
    let alt = if is_lhs {
        adjacent_spine_span(inputs.ast, inputs.source, operand, child_span, true).map(|sp| {
            (
                Span::new(outer_span.file, sp.start, sp.start),
                Span::new(outer_span.file, outer_span.end, outer_span.end),
                format!("parenthesize `~{op_name}~` call on the right"),
            )
        })
    } else {
        adjacent_spine_span(inputs.ast, inputs.source, operand, child_span, false).map(|sp| {
            (
                Span::new(outer_span.file, outer_span.start, outer_span.start),
                Span::new(outer_span.file, sp.end, sp.end),
                format!("parenthesize `~{op_name}~` call on the left"),
            )
        })
    };

    // Reserve `FormatOnly` strictly for unambiguous grouping-preserving edits;
    // competing parenthesizations select distinct evaluations and require user choice.
    let primary_safety = if alt.is_some() {
        zed_diag::RepairSafety::LocalControlOrFallback
    } else {
        zed_diag::RepairSafety::FormatOnly
    };
    let wrap_desc = if is_lhs {
        format!("parenthesize left operand before `~{op_name}~`")
    } else {
        format!("parenthesize right operand after `~{op_name}~`")
    };
    if let Some(opt) = wrap_span_repair(child_span, "(", ")", wrap_desc, inputs.source) {
        repairs.push(opt.with_safety(primary_safety));
    }

    if let Some((open_sp, close_sp, desc)) = alt {
        let opt = RepairOption::multi(
            desc,
            vec![
                TextEdit {
                    span: open_sp,
                    replacement: "(".into(),
                },
                TextEdit {
                    span: close_sp,
                    replacement: ")".into(),
                },
            ],
        )
        .with_safety(zed_diag::RepairSafety::LocalControlOrFallback);
        push_verified(&mut repairs, opt, inputs.source, outer_span);
    }
    repairs
}

fn adjacent_spine_span(
    ast: &AstArena,
    source: Option<&str>,
    root: ExprId,
    root_span: Span,
    walk_right: bool,
) -> Option<Span> {
    let mut cur = root;
    let mut cur_span = root_span;
    let mut moved = false;
    loop {
        let next = match ast.expr(cur)? {
            Expr::Binary { op, lhs, rhs } if is_infix_guarded_binop(*op) => {
                if walk_right {
                    *rhs
                } else {
                    *lhs
                }
            }
            Expr::Unary {
                op: UnaryOp::Neg | UnaryOp::Not,
                operand,
            } if walk_right => *operand,
            _ => break,
        };
        let next_span = ast.expr_span(next)?;
        if is_wrapped_in_parens(source, cur_span, next_span, !walk_right) {
            return Some(expand_paren_span(source, cur_span, next_span, walk_right));
        }
        cur = next;
        cur_span = next_span;
        moved = true;
    }
    moved.then_some(cur_span)
}

fn expand_paren_span(source: Option<&str>, outer: Span, inner: Span, expand_left: bool) -> Span {
    let Some(src) = source else {
        return inner;
    };
    if expand_left {
        let before = Span::new(outer.file, outer.start, inner.start);
        if let Some(s) = slice_span(src, before)
            && let Some(rel) = s.rfind('(')
        {
            let pos = outer.start.as_usize().saturating_add(rel);
            return Span::new(
                inner.file,
                BytePos(u32::try_from(pos).unwrap_or(inner.start.0)),
                inner.end,
            );
        }
    } else {
        let after = Span::new(outer.file, inner.end, outer.end);
        if let Some(s) = slice_span(src, after)
            && let Some(rel) = s.find(')')
        {
            let pos = inner.end.as_usize().saturating_add(rel + 1);
            return Span::new(
                inner.file,
                inner.start,
                BytePos(u32::try_from(pos).unwrap_or(inner.end.0)),
            );
        }
    }
    inner
}
