//! Worklist step definitions and literal emitters for [`KernelLowerer`].

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::CanonF64;
use zed_span::Span;
use zed_syntax::ast::{
    BinOp, BindTarget, ElseArm, ExprId, MatchArm, Param, PatId, StmtId, UnaryOp,
};

use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_coll::KCollStep;
use crate::elab::kernel_bridge_r3::KR3Step;
use crate::elab::kernel_bridge_record::KRecordStep;
use crate::elab::kernel_bridge_remap::KRemapStep;
use crate::elab::lower_ty::{parse_rat_lit, unescape_string_lit};
use crate::elab::{ArgSource, ElabError};
use crate::lit::{parse_float_lexeme, parse_int_lexeme};

pub(crate) enum KCallKind {
    Direct(SymId),
    Indirect,
    Atom(SymId),
    Prelude {
        name: SymId,
        arg_is_str: bool,
        identity_ok: bool,
    },
}

pub(crate) enum KBlockItem {
    Bind {
        targets: Vec<BindTarget>,
        span: Span,
    },
    BindDef {
        sym: SymId,
        span: Span,
    },
    Discard,
    Return {
        count: usize,
        span: Span,
    },
}

pub(crate) enum KStep {
    EnterExpr(ExprId),
    EnterKBlock {
        stmts: Vec<StmtId>,
        tail: Option<ExprId>,
        prefix_discard: Option<ExprId>,
        span: Span,
    },
    EvalArg(ArgSource),
    PushNonTail,
    PopNonTail,
    PushScopeMark,
    PopScopeMark,
    BindKStmt {
        targets: Vec<BindTarget>,
        span: Span,
    },
    BindLocalSym {
        name: SymId,
        synth: SymId,
    },
    EnterKLambda {
        params: Vec<Param>,
        body: ExprId,
        self_rec_sym: Option<(SymId, SymId)>,
        span: Span,
    },
    BindElseArm(Option<PatId>),
    BindMatchArm(PatId),
    FinishUnary {
        op: UnaryOp,
        span: Span,
    },
    FinishBinary {
        op: BinOp,
        use_fdiv: bool,
        span: Span,
    },
    FinishShortCircuit {
        is_and: bool,
        span: Span,
    },
    FinishTuple {
        count: usize,
        span: Span,
    },
    FinishRange {
        inclusive: bool,
        has_end: bool,
        span: Span,
    },
    FinishIs {
        negated: bool,
        atom_tag: Option<SymId>,
        const_bool: Option<bool>,
        span: Span,
    },
    FinishIf {
        has_else: bool,
        span: Span,
    },
    FinishLambda {
        params: Vec<SymId>,
        mark: usize,
        prev_non_tail: u32,
        self_rec_sym: Option<SymId>,
        span: Span,
    },
    FinishCall {
        call_id: ExprId,
        kind: KCallKind,
        arg_count: usize,
        span: Span,
    },
    FinishBlock {
        bindings: Vec<KBlockItem>,
        has_result: bool,
        mark: usize,
        span: Span,
    },
    FinishElse {
        arms: Vec<ElseArm>,
        span: Span,
    },
    FinishMatch {
        scrutinee_ty: zed_types::TypeId,
        arms: Vec<MatchArm>,
        span: Span,
    },
    Record(KRecordStep),
    Coll(KCollStep),
    Remap(Box<KRemapStep>),
    R3(Box<KR3Step>),
}

pub(crate) fn emit_kint(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let n = parse_int_lexeme(raw, false).ok_or(ElabError::InvalidLiteral { kind: "int", span })?;
    vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Int(n)), span));
    Ok(())
}

pub(crate) fn emit_krat(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let r = parse_rat_lit(raw).ok_or(ElabError::InvalidLiteral { kind: "rat", span })?;
    vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Rat(r)), span));
    Ok(())
}

pub(crate) fn emit_kfloat(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let (v, _) = parse_float_lexeme(raw, false).ok_or(ElabError::InvalidLiteral {
        kind: "float",
        span,
    })?;
    vals.push(
        ctx.arena
            .alloc_spanned(Term::Lit(Value::F64(CanonF64::new(v))), span),
    );
    Ok(())
}

pub(crate) fn emit_kstr(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let s = unescape_string_lit(raw).ok_or(ElabError::InvalidLiteral {
        kind: "string",
        span,
    })?;
    vals.push(ctx.arena.alloc_spanned(Term::Lit(Value::Str(s)), span));
    Ok(())
}

pub(crate) fn pop_term(vals: &mut Vec<TermId>) -> TermId {
    vals.pop().unwrap_or(TermId(0))
}

pub(crate) fn drain_terms(vals: &mut Vec<TermId>, count: usize) -> Vec<TermId> {
    let start = vals.len().saturating_sub(count);
    vals.drain(start..).collect()
}

pub(crate) fn finish_kunary(
    ctx: &mut KernelLowerer<'_>,
    op: UnaryOp,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let operand = pop_term(vals);
    let prim = match op {
        UnaryOp::Neg => Prim::Neg,
        UnaryOp::Not => Prim::Not,
    };
    vals.push(ctx.arena.alloc_spanned(
        Term::Prim {
            prim,
            args: vec![operand],
        },
        span,
    ));
    Ok(())
}

pub(crate) fn finish_kbinary(
    ctx: &mut KernelLowerer<'_>,
    op: BinOp,
    use_fdiv: bool,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let rhs = pop_term(vals);
    let lhs = pop_term(vals);
    let prim = binop_to_kprim(op, use_fdiv);
    vals.push(ctx.arena.alloc_spanned(
        Term::Prim {
            prim,
            args: vec![lhs, rhs],
        },
        span,
    ));
    Ok(())
}

pub(crate) fn finish_kshort(
    ctx: &mut KernelLowerer<'_>,
    is_and: bool,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let rhs = pop_term(vals);
    let lhs = pop_term(vals);
    let short = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Bool(!is_and)), span);
    let (then_br, else_br) = if is_and { (rhs, short) } else { (short, rhs) };
    vals.push(ctx.arena.alloc_spanned(
        Term::If {
            cond: lhs,
            then_br,
            else_br,
        },
        span,
    ));
    Ok(())
}

pub(crate) fn finish_kis(
    ctx: &mut KernelLowerer<'_>,
    negated: bool,
    atom_tag: Option<SymId>,
    const_bool: Option<bool>,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let target = pop_term(vals);
    let term = if let Some(tag) = atom_tag {
        let tag_lit = ctx.arena.alloc_spanned(Term::Lit(Value::atom(tag)), span);
        let mut t = ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::IsAtom,
                args: vec![target, tag_lit],
            },
            span,
        );
        if negated {
            t = ctx.arena.alloc_spanned(
                Term::Prim {
                    prim: Prim::Not,
                    args: vec![t],
                },
                span,
            );
        }
        t
    } else {
        let b = const_bool.unwrap_or(!negated);
        ctx.arena.alloc_spanned(Term::Lit(Value::Bool(b)), span)
    };
    vals.push(term);
    Ok(())
}

const fn binop_to_kprim(op: BinOp, use_fdiv: bool) -> Prim {
    match op {
        BinOp::Add => Prim::Add,
        BinOp::Sub => Prim::Sub,
        BinOp::Mul => Prim::Mul,
        BinOp::Div => {
            if use_fdiv {
                Prim::FDiv
            } else {
                Prim::Div
            }
        }
        BinOp::IntDiv => Prim::Div,
        BinOp::Mod => Prim::Mod,
        BinOp::Pow => Prim::Pow,
        BinOp::Eq => Prim::Eq,
        BinOp::Ne => Prim::Ne,
        BinOp::Lt => Prim::Lt,
        BinOp::Le => Prim::Le,
        BinOp::Gt => Prim::Gt,
        BinOp::Ge => Prim::Ge,
        BinOp::Concat => Prim::Concat,
        _ => Prim::Add,
    }
}

pub(crate) fn emit_kprelude(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    arg_is_str: bool,
    identity_ok: bool,
    args: &[TermId],
    span: Span,
) -> Result<TermId, ElabError> {
    let text = ctx.interner.resolve(sym).unwrap_or("");
    match (text, args) {
        ("abs", [x]) => Ok(ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::Abs,
                args: vec![*x],
            },
            span,
        )),
        ("min", [a, b]) => Ok(ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::Min,
                args: vec![*a, *b],
            },
            span,
        )),
        ("max", [a, b]) => Ok(ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::Max,
                args: vec![*a, *b],
            },
            span,
        )),
        ("len", [x]) if arg_is_str => Ok(ctx.arena.alloc_spanned(
            Term::Prim {
                prim: Prim::StrLen,
                args: vec![*x],
            },
            span,
        )),
        ("int" | "f64" | "f32", [x]) if identity_ok => Ok(*x),
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported prelude function",
            span,
        }),
    }
}
