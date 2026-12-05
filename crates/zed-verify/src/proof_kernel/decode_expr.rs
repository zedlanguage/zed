//! Strictly iterative canonical decoders for [`ProofExpr`], [`ProofVal`],
//! [`ProofPath`], [`EvalDomain`], and [`CaseDomain`].

use zed_intern::SymId;

use crate::cert_error::CertError;
use crate::codec::Reader;
use crate::proof_kernel::expr::{BinOp, ProofExpr, ProofVal, UnOp};
use crate::proof_kernel::term::{CaseDomain, EvalDomain, PathStep, ProofPath};

enum ValFrame {
    Read,
    BuildTuple(usize),
}

pub(crate) fn read_val(r: &mut Reader<'_>) -> Result<ProofVal, CertError> {
    let mut frames = vec![ValFrame::Read];
    let mut vals: Vec<ProofVal> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            ValFrame::Read => {
                let offset = r.offset();
                match r.byte()? {
                    0 => vals.push(ProofVal::Bool(read_flag(r)?)),
                    1 => vals.push(ProofVal::Int(r.int()?)),
                    2 => vals.push(ProofVal::Atom(SymId(r.u32v()?))),
                    3 => {
                        let n = r.count_min(2)?;
                        frames.push(ValFrame::BuildTuple(n));
                        for _ in 0..n {
                            frames.push(ValFrame::Read);
                        }
                    }
                    tag => return Err(CertError::InvalidTag { offset, tag }),
                }
            }
            ValFrame::BuildTuple(n) => {
                let elems = pop_many_vals(&mut vals, n);
                vals.push(ProofVal::Tuple(elems));
            }
        }
    }
    Ok(match vals.pop() {
        Some(v) => v,
        None => ProofVal::Bool(false),
    })
}

enum ExprFrame {
    Read,
    BuildUnary(UnOp),
    BuildBinary(BinOp),
    BuildIf,
    BuildTuple(usize),
    BuildCall(SymId, usize),
    BuildLet(SymId),
}

pub(crate) fn read_expr(r: &mut Reader<'_>) -> Result<ProofExpr, CertError> {
    let mut frames = vec![ExprFrame::Read];
    let mut exprs: Vec<ProofExpr> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            ExprFrame::Read => read_expr_head(r, &mut frames, &mut exprs)?,
            ExprFrame::BuildUnary(op) => {
                let arg = pop_expr(&mut exprs);
                exprs.push(ProofExpr::unary(op, arg));
            }
            ExprFrame::BuildBinary(op) => {
                let rhs = pop_expr(&mut exprs);
                let lhs = pop_expr(&mut exprs);
                exprs.push(ProofExpr::binary(op, lhs, rhs));
            }
            ExprFrame::BuildIf => {
                let else_branch = pop_expr(&mut exprs);
                let then_branch = pop_expr(&mut exprs);
                let cond = pop_expr(&mut exprs);
                exprs.push(ProofExpr::If {
                    cond: Box::new(cond),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                });
            }
            ExprFrame::BuildTuple(n) => {
                let elems = pop_many_exprs(&mut exprs, n);
                exprs.push(ProofExpr::Tuple(elems));
            }
            ExprFrame::BuildCall(func, n) => {
                let args = pop_many_exprs(&mut exprs, n);
                exprs.push(ProofExpr::Call { func, args });
            }
            ExprFrame::BuildLet(name) => {
                let body = pop_expr(&mut exprs);
                let value = pop_expr(&mut exprs);
                exprs.push(ProofExpr::Let {
                    name,
                    value: Box::new(value),
                    body: Box::new(body),
                });
            }
        }
    }
    Ok(pop_expr(&mut exprs))
}

fn read_expr_head(
    r: &mut Reader<'_>,
    frames: &mut Vec<ExprFrame>,
    exprs: &mut Vec<ProofExpr>,
) -> Result<(), CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => exprs.push(ProofExpr::Val(read_val(r)?)),
        1 => exprs.push(ProofExpr::Var(SymId(r.u32v()?))),
        2 => {
            let op = read_unop(r)?;
            frames.push(ExprFrame::BuildUnary(op));
            frames.push(ExprFrame::Read);
        }
        3 => {
            let op = read_binop(r)?;
            frames.push(ExprFrame::BuildBinary(op));
            frames.push(ExprFrame::Read);
            frames.push(ExprFrame::Read);
        }
        4 => {
            frames.push(ExprFrame::BuildIf);
            frames.push(ExprFrame::Read);
            frames.push(ExprFrame::Read);
            frames.push(ExprFrame::Read);
        }
        5 => {
            let n = r.count_min(2)?;
            frames.push(ExprFrame::BuildTuple(n));
            for _ in 0..n {
                frames.push(ExprFrame::Read);
            }
        }
        6 => {
            let func = SymId(r.u32v()?);
            let n = r.count_min(2)?;
            frames.push(ExprFrame::BuildCall(func, n));
            for _ in 0..n {
                frames.push(ExprFrame::Read);
            }
        }
        7 => {
            let name = SymId(r.u32v()?);
            frames.push(ExprFrame::BuildLet(name));
            frames.push(ExprFrame::Read);
            frames.push(ExprFrame::Read);
        }
        tag => return Err(CertError::InvalidTag { offset, tag }),
    }
    Ok(())
}

pub(crate) fn read_eval_domain(r: &mut Reader<'_>) -> Result<EvalDomain, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(EvalDomain::Bool),
        1 => Ok(EvalDomain::IntRange {
            lo: r.int()?,
            hi: r.int()?,
        }),
        2 => {
            let n = r.count_min(2)?;
            let mut vals = Vec::with_capacity(n);
            for _ in 0..n {
                vals.push(read_val(r)?);
            }
            Ok(EvalDomain::FiniteVals(vals))
        }
        tag => Err(CertError::InvalidTag { offset, tag }),
    }
}

pub(crate) fn read_case_domain(r: &mut Reader<'_>) -> Result<CaseDomain, CertError> {
    let offset = r.offset();
    match r.byte()? {
        0 => Ok(CaseDomain::Bool),
        1 => Ok(CaseDomain::FiniteAtoms(read_syms(r)?)),
        2 => Ok(CaseDomain::IntRange {
            lo: r.int()?,
            hi: r.int()?,
        }),
        tag => Err(CertError::InvalidTag { offset, tag }),
    }
}

pub(crate) fn read_path(r: &mut Reader<'_>) -> Result<ProofPath, CertError> {
    let n = r.count()?;
    let mut steps = Vec::with_capacity(n);
    for _ in 0..n {
        let offset = r.offset();
        let step = match r.byte()? {
            0 => PathStep::UnaryArg,
            1 => PathStep::BinaryLhs,
            2 => PathStep::BinaryRhs,
            3 => PathStep::IfCond,
            4 => PathStep::IfThen,
            5 => PathStep::IfElse,
            6 => PathStep::TupleElem(r.u32v()?),
            7 => PathStep::CallArg(r.u32v()?),
            8 => PathStep::LetValue,
            9 => PathStep::LetBody,
            tag => return Err(CertError::InvalidTag { offset, tag }),
        };
        steps.push(step);
    }
    Ok(ProofPath(steps))
}

pub(crate) fn read_syms(r: &mut Reader<'_>) -> Result<Vec<SymId>, CertError> {
    let n = r.count()?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(SymId(r.u32v()?));
    }
    Ok(out)
}

fn read_unop(r: &mut Reader<'_>) -> Result<UnOp, CertError> {
    read_tag(r, |t| match t {
        0 => Some(UnOp::Neg),
        1 => Some(UnOp::Not),
        2 => Some(UnOp::Abs),
        _ => None,
    })
}

fn read_binop(r: &mut Reader<'_>) -> Result<BinOp, CertError> {
    read_tag(r, |t| match t {
        0 => Some(BinOp::Add),
        1 => Some(BinOp::Sub),
        2 => Some(BinOp::Mul),
        3 => Some(BinOp::DivEuclid),
        4 => Some(BinOp::ModEuclid),
        5 => Some(BinOp::Eq),
        6 => Some(BinOp::Ne),
        7 => Some(BinOp::Lt),
        8 => Some(BinOp::Le),
        9 => Some(BinOp::Gt),
        10 => Some(BinOp::Ge),
        11 => Some(BinOp::And),
        12 => Some(BinOp::Or),
        13 => Some(BinOp::Implies),
        _ => None,
    })
}

pub(crate) fn read_tag<T>(
    r: &mut Reader<'_>,
    decode: impl FnOnce(u8) -> Option<T>,
) -> Result<T, CertError> {
    let offset = r.offset();
    let tag = r.byte()?;
    decode(tag).ok_or(CertError::InvalidTag { offset, tag })
}

pub(crate) fn read_flag(r: &mut Reader<'_>) -> Result<bool, CertError> {
    read_tag(r, |t| match t {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    })
}

fn pop_expr(stack: &mut Vec<ProofExpr>) -> ProofExpr {
    match stack.pop() {
        Some(expr) => expr,
        None => ProofExpr::bool_lit(false),
    }
}

fn pop_many_exprs(stack: &mut Vec<ProofExpr>, n: usize) -> Vec<ProofExpr> {
    let start = stack.len().saturating_sub(n);
    stack.split_off(start)
}

pub(crate) fn pop_many_vals(stack: &mut Vec<ProofVal>, n: usize) -> Vec<ProofVal> {
    let start = stack.len().saturating_sub(n);
    stack.split_off(start)
}
