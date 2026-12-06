//! Explicit heap worklist frames (`Step`) driving iterative bidirectional
//! expression synthesis and checking without native AST recursion.

use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, BinOp, BindTarget, CallArg, ElseArm, ExprId, FieldUpdate, MatchArm, ParBoolOp, Param,
    RangeKind, RecordField as AstRecordField, StmtId, UnaryOp,
};
use zed_types::TypeId;

use crate::infer::{CheckMode, FnContext};
use crate::match_check::MatchCheckState;
use crate::tx::TxMark;

/// Per-callable return-checking frame pushed for the enclosing function,
/// each lambda expression, and each block-local function declaration.
pub(crate) struct CallableFrame {
    pub(crate) ctx: FnContext,
    pub(crate) return_tys: Vec<TypeId>,
}

impl CallableFrame {
    pub(crate) const fn new(ctx: FnContext) -> Self {
        Self {
            ctx,
            return_tys: Vec::new(),
        }
    }
}

/// Identifies the originating call argument or record literal field of a
/// punned value reference (`f(g:)` / `{ g: }`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PunSite {
    CallArg(ExprId, u32),
    RecordField(ExprId, u32),
}

pub(crate) struct LocalFnBodySpec {
    pub(crate) def_id: Option<DefId>,
    pub(crate) params: Vec<Param>,
    pub(crate) param_tys: Vec<TypeId>,
    pub(crate) declared_ret: Option<(TypeId, Span)>,
    pub(crate) body: ExprId,
    pub(crate) this_ty: Option<TypeId>,
    pub(crate) decl_span: Span,
    pub(crate) annots: Vec<Annot>,
}

pub(crate) struct LocalFnFinishSpec {
    pub(crate) def_id: Option<DefId>,
    pub(crate) param_tys: Vec<TypeId>,
    pub(crate) declared_ret: Option<(TypeId, Span)>,
    pub(crate) body: ExprId,
    pub(crate) decl_span: Span,
    pub(crate) has_checked_annot: bool,
    pub(crate) mark: TxMark,
}

pub(crate) struct IfElseFrame {
    pub(crate) id: ExprId,
    pub(crate) then_br: ExprId,
    pub(crate) else_br: Option<ExprId>,
    pub(crate) else_mark: TxMark,
    pub(crate) then_unreachable: bool,
    pub(crate) else_unreachable: bool,
}

pub(crate) enum Step {
    EnterExpr {
        id: ExprId,
        mode: CheckMode,
    },
    FinishUnary {
        id: ExprId,
        op: UnaryOp,
        span: Span,
    },
    FinishBinary {
        id: ExprId,
        op: BinOp,
        rhs_span: Span,
        span: Span,
    },
    FinishIs {
        id: ExprId,
        negated: bool,
        ast_ty: zed_syntax::ast::TypeId,
    },
    FinishRange {
        id: ExprId,
        kind: RangeKind,
        has_end: bool,
        span: Span,
    },
    FinishTuple {
        id: ExprId,
        count: usize,
    },
    FinishArray {
        id: ExprId,
        count: usize,
    },
    FinishStringInterp {
        id: ExprId,
        holes: Vec<ExprId>,
        span: Span,
    },
    FinishDisplay {
        id: ExprId,
        is_map: bool,
        spans: Vec<Span>,
    },
    FinishIndex {
        id: ExprId,
    },
    EnterRecord {
        id: ExprId,
        fields: Vec<AstRecordField>,
        mode: CheckMode,
        span: Span,
    },
    FinishRecord {
        id: ExprId,
        field_meta: Vec<(SymId, Span)>,
        span: Span,
    },
    FinishField {
        id: ExprId,
        field: SymId,
        safe: bool,
        recv_span: Span,
        span: Span,
    },
    EnterWith {
        id: ExprId,
        base: ExprId,
        updates: Vec<FieldUpdate>,
        span: Span,
    },
    FinishWith {
        id: ExprId,
        updates: Vec<FieldUpdate>,
        span: Span,
    },
    EnterBlock {
        id: ExprId,
        stmts: Vec<StmtId>,
        tail: Option<ExprId>,
        mode: CheckMode,
    },
    ExecStmt(StmtId),
    FinishBindStmt {
        targets: Vec<BindTarget>,
        ann_ty: Option<(TypeId, Span)>,
        val_expr: ExprId,
        stmt_span: Span,
    },
    FinishReturnStmt {
        expr_id: Option<ExprId>,
        count: usize,
        span: Span,
    },
    EnterLocalFnBody(Box<LocalFnBodySpec>),
    FinishLocalFn(Box<LocalFnFinishSpec>),
    FinishLocalExpect {
        expected: TypeId,
        expr_id: ExprId,
        annot_span: Option<Span>,
        span: Span,
        context: &'static str,
    },
    FinishLocalContractPred {
        annot_name: SymId,
        span: Span,
    },
    AfterShortCircuitLhs {
        id: ExprId,
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
        span: Span,
    },
    FinishShortCircuit {
        id: ExprId,
        op: BinOp,
        mark: TxMark,
        rhs_unreachable: bool,
        span: Span,
    },
    FinishParBool {
        id: ExprId,
        op: ParBoolOp,
        operands: Vec<ExprId>,
        span: Span,
    },
    FinishAnnotated {
        id: ExprId,
    },
    EvalPunArg {
        name: SymId,
        span: Span,
        site: PunSite,
        mode: CheckMode,
    },
    FinishBlock {
        id: ExprId,
        has_tail: bool,
        diverges: bool,
        mark: TxMark,
    },
    EnterIf {
        id: ExprId,
        cond: ExprId,
        then_br: ExprId,
        else_br: Option<ExprId>,
        mode: CheckMode,
    },
    AfterIfCond {
        id: ExprId,
        cond: ExprId,
        then_br: ExprId,
        else_br: Option<ExprId>,
        mode: CheckMode,
    },
    AfterIfThen {
        id: ExprId,
        cond: ExprId,
        then_br: ExprId,
        else_br: Option<ExprId>,
        mode: CheckMode,
        then_mark: TxMark,
        then_unreachable: bool,
    },
    AfterIfElse(Box<IfElseFrame>),
    EnterLambda {
        id: ExprId,
        params: Vec<Param>,
        body: ExprId,
        mode: CheckMode,
    },
    FinishLambda {
        id: ExprId,
        param_tys: Vec<TypeId>,
        mark: TxMark,
    },
    EnterCall {
        id: ExprId,
        callee: ExprId,
        args: Vec<CallArg>,
        span: Span,
    },
    AfterCallCallee {
        id: ExprId,
        callee: ExprId,
        args: Vec<CallArg>,
        span: Span,
    },
    FinishCall {
        id: ExprId,
        callee: Option<ExprId>,
        callee_name: SymId,
        arg_meta: Vec<(Option<SymId>, Span)>,
        has_callee_ty: bool,
        span: Span,
    },
    EnterMethodCall {
        id: ExprId,
        receiver: ExprId,
        method: SymId,
        args: Vec<CallArg>,
        span: Span,
    },
    AfterMethodRecv {
        id: ExprId,
        method: SymId,
        args: Vec<CallArg>,
        recv_span: Span,
        span: Span,
    },
    EnterElse {
        id: ExprId,
        base: ExprId,
        arms: Vec<ElseArm>,
        mode: CheckMode,
    },
    AfterElseBase {
        id: ExprId,
        arms: Vec<ElseArm>,
        mode: CheckMode,
    },
    NextElseArm {
        id: ExprId,
        arms: Vec<ElseArm>,
        idx: usize,
        non_atom: TypeId,
        remaining_atoms: TypeId,
        arm_tys: Vec<TypeId>,
        mode: CheckMode,
    },
    AfterElseArm {
        id: ExprId,
        arms: Vec<ElseArm>,
        idx: usize,
        non_atom: TypeId,
        remaining_atoms: TypeId,
        arm_tys: Vec<TypeId>,
        mode: CheckMode,
        mark: TxMark,
    },
    EnterMatch {
        id: ExprId,
        scrutinee: ExprId,
        arms: Vec<MatchArm>,
        mode: CheckMode,
    },
    AfterMatchScrutinee {
        id: ExprId,
        scrutinee: ExprId,
        arms: Vec<MatchArm>,
        mode: CheckMode,
    },
    NextMatchArm(Box<MatchCheckState>),
    AfterMatchGuard {
        guard_expr: ExprId,
        arm_body: ExprId,
        mode: CheckMode,
    },
    AfterMatchArm {
        state: Box<MatchCheckState>,
        mark: TxMark,
    },
    PopDiscard,
}

impl Step {
    /// Returns the expression handle whose typing finishes on this worklist step
    /// (for automatic `SeqOrderFact` propagation in `check_expr_iter`).
    pub(crate) fn order_expr_id(&self) -> Option<ExprId> {
        match self {
            Self::EnterExpr { id, .. }
            | Self::FinishRange { id, .. }
            | Self::FinishArray { id, .. }
            | Self::FinishDisplay { id, .. }
            | Self::FinishBlock { id, .. }
            | Self::FinishField { id, .. }
            | Self::FinishCall { id, .. }
            | Self::NextElseArm { id, .. } => Some(*id),
            Self::AfterIfElse(f) => Some(f.id),
            Self::NextMatchArm(st) => Some(st.id),
            _ => None,
        }
    }
}

/// Schedules synthesis for `Expr::Display` (`{}`, `{ 1, 2 }`, `{ k -> v }`).
pub(crate) fn enter_display_expr(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    id: ExprId,
    display: &zed_syntax::ast::DisplayExpr,
    mode: CheckMode,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    match display {
        zed_syntax::ast::DisplayExpr::Empty => {
            let empty_map = env.arena.map(env.arena.never, env.arena.never);
            let empty_set = env.arena.set(env.arena.never);
            let want_set = matches!(
                mode,
                CheckMode::Check(exp)
                    if !zed_types::is_subtype(&env.arena, empty_map, exp).unwrap_or(false)
                        && zed_types::is_subtype(&env.arena, empty_set, exp).unwrap_or(false)
            );
            let (op, ty) = if want_set {
                (crate::coll_ops::CollectionOp::SetMake, empty_set)
            } else {
                (crate::coll_ops::CollectionOp::MapMake, empty_map)
            };
            env.coll_ops.insert(id, op);
            env.set_expr_type(id, ty);
            vals.push(ty);
        }
        zed_syntax::ast::DisplayExpr::Set(items) => {
            let spans = items
                .iter()
                .map(|&e| inputs.ast.expr_span(e).unwrap_or_else(Span::synthetic))
                .collect();
            work.push(Step::FinishDisplay {
                id,
                is_map: false,
                spans,
            });
            for &e in items.iter().rev() {
                work.push(Step::EnterExpr {
                    id: e,
                    mode: CheckMode::Synth,
                });
            }
        }
        zed_syntax::ast::DisplayExpr::Map(entries) => {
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
    env: &mut crate::env::TypeEnv,
    interner: &zed_intern::Interner,
    id: ExprId,
    is_map: bool,
    spans: &[Span],
    vals: &mut Vec<TypeId>,
) -> TypeId {
    if !is_map {
        let start = vals.len().saturating_sub(spans.len());
        let elems: Vec<TypeId> = vals.drain(start..).collect();
        for (&ty, &sp) in elems.iter().zip(spans) {
            crate::coll_ops::check_key_type(env, interner, ty, sp);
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
    for (&[k, v], &sp) in raw.as_chunks::<2>().0.iter().zip(spans) {
        crate::coll_ops::check_key_type(env, interner, k, sp);
        keys.push(k);
        vs.push(v);
    }
    env.coll_ops
        .insert(id, crate::coll_ops::CollectionOp::MapMake);
    let k_ty = env.arena.union(keys);
    let v_ty = env.arena.union(vs);
    env.arena.map(k_ty, v_ty)
}

/// Completes indexing synthesis for `receiver[index]`.
pub(crate) fn finish_index_expr(
    env: &mut crate::env::TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    id: ExprId,
    vals: &mut Vec<TypeId>,
) -> TypeId {
    let idx_ty = vals.pop().unwrap_or(env.arena.never);
    let recv_ty = vals.pop().unwrap_or(env.arena.never);
    let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    crate::coll_ops::check_index_op(env, inputs.interner, id, recv_ty, idx_ty, span)
}

pub(crate) fn push_synth_rev(items: &[ExprId], work: &mut Vec<Step>) {
    for &it in items.iter().rev() {
        work.push(Step::EnterExpr {
            id: it,
            mode: CheckMode::Synth,
        });
    }
}

pub(crate) const fn is_any_synth_expr(expr: &zed_syntax::ast::Expr) -> bool {
    matches!(
        expr,
        zed_syntax::ast::Expr::OpFunc(_)
            | zed_syntax::ast::Expr::Error
            | zed_syntax::ast::Expr::ReadFacet { .. }
            | zed_syntax::ast::Expr::For { .. }
            | zed_syntax::ast::Expr::Loop { .. }
            | zed_syntax::ast::Expr::MutMethodCall { .. }
            | zed_syntax::ast::Expr::WithFacet { .. }
    )
}
