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
    pub(crate) fn_def: Option<DefId>,
    pub(crate) return_tys: Vec<TypeId>,
}

impl CallableFrame {
    pub(crate) const fn new(ctx: FnContext) -> Self {
        Self::with_def(ctx, None)
    }

    pub(crate) const fn with_def(ctx: FnContext, fn_def: Option<DefId>) -> Self {
        Self {
            ctx,
            fn_def,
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
    pub(crate) ret_hole_ast: Option<zed_syntax::ast::TypeId>,
    pub(crate) body: ExprId,
    pub(crate) this_ty: Option<TypeId>,
    pub(crate) is_method: bool,
    pub(crate) decl_span: Span,
    pub(crate) annots: Vec<Annot>,
    pub(crate) proofs: Vec<ExprId>,
}

pub(crate) struct LocalFnFinishSpec {
    pub(crate) def_id: Option<DefId>,
    pub(crate) param_tys: Vec<TypeId>,
    pub(crate) declared_ret: Option<(TypeId, Span)>,
    pub(crate) ret_hole_ast: Option<zed_syntax::ast::TypeId>,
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
    AfterReduceLhs {
        id: ExprId,
        lhs: ExprId,
        rhs: ExprId,
        span: Span,
    },
    FinishReduce {
        id: ExprId,
        lhs: ExprId,
        lhs_ty: TypeId,
        rhs: ExprId,
        span: Span,
    },
    AfterRemapSource {
        id: ExprId,
        span: Span,
    },
    FinishRemap(Box<crate::remap_expr::RemapFinishState>),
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
    FinishFacet {
        id: ExprId,
        arg_count: usize,
        keep_base: bool,
        facet: Option<SymId>,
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
    FinishLambdaInterBranch(Box<crate::infer_lambda_inter::LambdaInterFrame>),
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
            | Self::FinishFacet { id, .. }
            | Self::NextElseArm { id, .. } => Some(*id),
            Self::AfterIfElse(f) => Some(f.id),
            Self::NextMatchArm(st) => Some(st.id),
            _ => None,
        }
    }
}

pub(crate) fn push_synth_rev(items: &[ExprId], work: &mut Vec<Step>) {
    for &it in items.iter().rev() {
        work.push(Step::EnterExpr {
            id: it,
            mode: CheckMode::Synth,
        });
    }
}

/// Fails loudly in debug/test builds if a `Step` sub-router ever receives an
/// unexpected variant.
pub(crate) fn unrouted_step(router: &'static str, step: &Step) {
    debug_assert!(
        false,
        "unrouted Step variant {:?} reached {router}",
        std::mem::discriminant(step)
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "unrouted Step variant")]
    fn unrouted_step_panics_in_debug_builds() {
        unrouted_step("test_router", &Step::PopDiscard);
    }

    #[test]
    #[cfg(not(debug_assertions))]
    fn unrouted_step_is_noop_in_release_builds() {
        unrouted_step("test_router", &Step::PopDiscard);
    }
}
