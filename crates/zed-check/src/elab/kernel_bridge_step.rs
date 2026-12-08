//! Worklist step definitions and literal emitters for [`KernelLowerer`].

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::CanonF64;
use zed_span::Span;
use zed_syntax::ast::{BinOp, BindTarget, ElseArm, ExprId, MatchArm, Param, PatId, UnaryOp};

use crate::elab::block_elab::{KBlockFinish, emit_kprint_sink};
use crate::elab::block_plan::BlockStmtSlice;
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
    TargetHasIntrinsic,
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
    DiscardGuard {
        span: Span,
    },
    BindGuard {
        targets: Vec<BindTarget>,
        wild_slots: Vec<usize>,
        span: Span,
    },
    Return {
        count: usize,
        span: Span,
    },
}

pub(crate) enum KStep {
    EnterExpr(ExprId),
    EnterKBlock {
        stmts: BlockStmtSlice,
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
    PushUnit(Span),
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
    ParBool(Box<crate::elab::lower_par_bool::KParBoolStep>),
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
        kind: crate::interval_set::IsTestKind,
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
    FinishBlock(Box<KBlockFinish>),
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
    FinishStringInterp(crate::elab::lower_interp::KInterpStep),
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
    let prim = binop_to_kprim(op, use_fdiv, span)?;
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
    kind: crate::interval_set::IsTestKind,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let target = pop_term(vals);
    let term = match kind {
        crate::interval_set::IsTestKind::Atom(tag) => {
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
        }
        crate::interval_set::IsTestKind::Const(b) => {
            ctx.arena.alloc_spanned(Term::Lit(Value::Bool(b)), span)
        }
        crate::interval_set::IsTestKind::IntervalSet(spec) => {
            crate::interval_set::emit_kernel_test_interval_set(ctx, &spec, target, span)
        }
    };
    vals.push(term);
    Ok(())
}

pub(crate) fn binop_to_kprim(op: BinOp, use_fdiv: bool, span: Span) -> Result<Prim, ElabError> {
    match op {
        BinOp::Add => Ok(Prim::Add),
        BinOp::Sub => Ok(Prim::Sub),
        BinOp::Mul => Ok(Prim::Mul),
        BinOp::Div => Ok(if use_fdiv { Prim::FDiv } else { Prim::Div }),
        BinOp::IntDiv => Ok(Prim::Div),
        BinOp::Mod => Ok(Prim::Mod),
        BinOp::Pow => Ok(Prim::Pow),
        BinOp::Eq => Ok(Prim::Eq),
        BinOp::Ne => Ok(Prim::Ne),
        BinOp::Lt => Ok(Prim::Lt),
        BinOp::Le => Ok(Prim::Le),
        BinOp::Gt => Ok(Prim::Gt),
        BinOp::Ge => Ok(Prim::Ge),
        BinOp::Concat => Ok(Prim::Concat),
        BinOp::Or | BinOp::And | BinOp::In | BinOp::NotIn | BinOp::Reduce => {
            Err(ElabError::UnsupportedExpr {
                kind: op.as_str(),
                span,
            })
        }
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
    if let Some(tid) = emit_kprelude_bit_op(ctx, text, args, span) {
        return Ok(tid);
    }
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
        ("int" | "f64" | "f32" | "Utf8String", [x]) if identity_ok => Ok(*x),
        ("print" | "println" | "eprint" | "eprintln", [x])
            if !ctx.typed.blocks.block_forms.is_empty() =>
        {
            Ok(emit_kprint_sink(ctx, *x, span))
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported prelude function",
            span,
        }),
    }
}

fn emit_kprelude_bit_op(
    ctx: &mut KernelLowerer<'_>,
    text: &str,
    args: &[TermId],
    span: Span,
) -> Option<TermId> {
    let [a, b] = args else {
        return None;
    };
    let prim = match text {
        "bitXor" => Prim::BitXor,
        "bitAnd" => Prim::BitAnd,
        "bitOr" => Prim::BitOr,
        "shl" => return Some(emit_kprelude_shift(ctx, true, *a, *b, span)),
        "shr" => return Some(emit_kprelude_shift(ctx, false, *a, *b, span)),
        _ => return None,
    };
    Some(kprim(ctx, prim, vec![*a, *b], span))
}

fn kprim(ctx: &mut KernelLowerer<'_>, prim: Prim, args: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
}

fn kint(ctx: &mut KernelLowerer<'_>, val: zed_num::Int, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Lit(Value::Int(val)), span)
}

fn emit_kprelude_shift(
    ctx: &mut KernelLowerer<'_>,
    is_shl: bool,
    a: TermId,
    b: TermId,
    span: Span,
) -> TermId {
    let (sa_sym, sb_sym) = (ctx.fresh_sym(), ctx.fresh_sym());
    let sa = ctx.arena.alloc_spanned(Term::Var(sa_sym), span);
    let sb = ctx.arena.alloc_spanned(Term::Var(sb_sym), span);
    let zero = kint(ctx, zed_num::Int::zero(), span);
    let two = kint(ctx, zed_num::Int::from(2), span);
    let pow2 = kprim(ctx, Prim::Pow, vec![two, sb], span);
    let op = if is_shl { Prim::Mul } else { Prim::Div };
    let normal = kprim(ctx, op, vec![sa, pow2], span);
    let neg_b = kprim(ctx, Prim::Lt, vec![sb, zero], span);
    let non_neg = if is_shl {
        let abs_a = kprim(ctx, Prim::Abs, vec![sa], span);
        let one = kint(ctx, zed_num::Int::one(), span);
        let a_zero = kprim(ctx, Prim::Lt, vec![abs_a, one], span);
        ctx.arena.alloc_spanned(
            Term::If {
                cond: a_zero,
                then_br: zero,
                else_br: normal,
            },
            span,
        )
    } else {
        let cap = kint(ctx, zed_num::Int::from(zed_num::DEFAULT_POW_MAX_BITS), span);
        let huge_b = kprim(ctx, Prim::Ge, vec![sb, cap], span);
        let neg_a = kprim(ctx, Prim::Lt, vec![sa, zero], span);
        let neg_one = kint(ctx, zed_num::Int::from(-1), span);
        let sat = ctx.arena.alloc_spanned(
            Term::If {
                cond: neg_a,
                then_br: neg_one,
                else_br: zero,
            },
            span,
        );
        ctx.arena.alloc_spanned(
            Term::If {
                cond: huge_b,
                then_br: sat,
                else_br: normal,
            },
            span,
        )
    };
    let body = ctx.arena.alloc_spanned(
        Term::If {
            cond: neg_b,
            then_br: normal,
            else_br: non_neg,
        },
        span,
    );
    let let_b = ctx.arena.alloc_spanned(
        Term::Let {
            name: sb_sym,
            value: b,
            body,
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: sa_sym,
            value: a,
            body: let_b,
        },
        span,
    )
}
