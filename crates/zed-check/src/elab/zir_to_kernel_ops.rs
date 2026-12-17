//! Compound RVSDG region (`Lambda`, `Gamma`, `Theta`, `ElseHandle`) and
//! `PrimOp` translators for [`super::zir_to_kernel`] (`R6-02b`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{MatchArm, Pattern, PortOp as KernelPortOp, Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::elab::ElabError;
use crate::elab::zir_to_kernel::{ZirKernelCtx, val_sym};
use crate::elab::zir_to_kernel_coll::{lower_coll_or_reduce_prim, wrap_z_combinator};

pub(crate) fn lower_const(
    ctx: &mut ZirKernelCtx<'_>,
    cval: Option<&ConstVal>,
    span: Span,
) -> TermId {
    let val = match cval {
        Some(ConstVal::Unit) | None => Value::Unit,
        Some(ConstVal::Bool(b)) => Value::Bool(*b),
        Some(ConstVal::Int(i)) => Value::Int(i.clone()),
        Some(ConstVal::Rat(r)) => Value::Rat(r.clone()),
        Some(ConstVal::F64(f)) => Value::F64(*f),
        Some(ConstVal::F32(f)) => Value::F64(zed_num::CanonF64::new(f64::from(f.get()))),
        Some(ConstVal::Str(s)) => Value::Str(s.clone()),
        Some(ConstVal::Bytes(b)) => Value::Bytes(b.clone()),
        Some(ConstVal::Atom(name)) => Value::Atom {
            name: *name,
            payload: Vec::new(),
        },
    };
    ctx.alloc(Term::Lit(val), span)
}

pub(crate) fn lower_lambda(
    ctx: &mut ZirKernelCtx<'_>,
    body: RegionId,
    param_count: usize,
    captures: &[ValueId],
    reg_terms: &FastHashMap<RegionId, TermId>,
    span: Span,
) -> TermId {
    let bparams = ctx.module.regions.get(body).map_or(&[][..], |r| &r.params);
    let params: Vec<SymId> = bparams[..param_count.min(bparams.len())]
        .iter()
        .map(|&v| val_sym(v))
        .collect();
    let lam = ctx.alloc(
        Term::Lambda {
            params,
            body: reg_terms[&body],
        },
        span,
    );
    let cap_binds: Vec<(SymId, TermId)> = bparams
        .iter()
        .skip(param_count)
        .zip(captures.iter())
        .map(|(&cap_p, &outer_v)| (val_sym(cap_p), ctx.val_var(outer_v, span)))
        .collect();
    ctx.wrap_lets(&cap_binds, lam, span)
}

pub(crate) fn lower_gamma(
    ctx: &mut ZirKernelCtx<'_>,
    branches: IdSpan,
    ins: &[ValueId],
    reg_terms: &FastHashMap<RegionId, TermId>,
    span: Span,
) -> TermId {
    let (&sel_v, fwd) = ins.split_first().unwrap_or((&ValueId(0), &[]));
    let sel = ctx.val_var(sel_v, span);
    let brs = ctx.module.gamma_branches(branches).unwrap_or(&[]);
    let mut lowered_brs = Vec::with_capacity(brs.len());
    for &br in brs {
        let binds: Vec<(SymId, TermId)> = ctx
            .module
            .regions
            .get(br)
            .map_or(&[][..], |r| &r.params)
            .iter()
            .zip(fwd.iter())
            .map(|(&bp, &fv)| (val_sym(bp), ctx.val_var(fv, span)))
            .collect();
        lowered_brs.push(ctx.wrap_lets(&binds, reg_terms[&br], span));
    }
    let mut arms = Vec::with_capacity(lowered_brs.len() + 2);
    if lowered_brs.len() == 2 {
        arms.push(MatchArm {
            pattern: Pattern::Lit(Value::Bool(false)),
            body: lowered_brs[0],
        });
        arms.push(MatchArm {
            pattern: Pattern::Lit(Value::Bool(true)),
            body: lowered_brs[1],
        });
        arms.push(MatchArm {
            pattern: Pattern::Lit(Value::Int(Int::from(0))),
            body: lowered_brs[0],
        });
        arms.push(MatchArm {
            pattern: Pattern::Wildcard,
            body: lowered_brs[1],
        });
    } else if let Some((&last, init)) = lowered_brs.split_last() {
        for (idx, &br_t) in init.iter().enumerate() {
            arms.push(MatchArm {
                pattern: Pattern::Lit(Value::Int(Int::from(idx as i64))),
                body: br_t,
            });
        }
        arms.push(MatchArm {
            pattern: Pattern::Wildcard,
            body: last,
        });
    }
    ctx.alloc(
        Term::Match {
            scrutinee: sel,
            arms,
        },
        span,
    )
}

pub(crate) fn lower_theta(
    ctx: &mut ZirKernelCtx<'_>,
    body: RegionId,
    ins: &[ValueId],
    reg_terms: &FastHashMap<RegionId, TermId>,
    span: Span,
) -> TermId {
    let params: Vec<SymId> = ctx
        .module
        .regions
        .get(body)
        .map_or(&[][..], |r| &r.params)
        .iter()
        .map(|&v| val_sym(v))
        .collect();
    let k = params.len();
    let (loop_sym, res_sym) = (ctx.fresh_sym(), ctx.fresh_sym());
    let cond = if k == 0 {
        ctx.var(res_sym, span)
    } else {
        let rv = ctx.var(res_sym, span);
        ctx.tuple_get(rv, 0, span)
    };
    let next_args: Vec<TermId> = (0..k)
        .map(|i| {
            let rv = ctx.var(res_sym, span);
            ctx.tuple_get(rv, i + 1, span)
        })
        .collect();
    let loop_ref = ctx.var(loop_sym, span);
    let then_br = ctx.alloc(
        Term::App {
            callee: loop_ref,
            args: next_args.clone(),
        },
        span,
    );
    let else_br = match next_args.as_slice() {
        [] => ctx.alloc(Term::Lit(Value::Unit), span),
        &[one] => one,
        many => ctx.alloc(Term::Tuple(many.to_vec()), span),
    };
    let branch = ctx.alloc(
        Term::If {
            cond,
            then_br,
            else_br,
        },
        span,
    );
    let step_body = ctx.alloc(
        Term::Let {
            name: res_sym,
            value: reg_terms[&body],
            body: branch,
        },
        span,
    );
    let inner_lam = ctx.alloc(
        Term::Lambda {
            params,
            body: step_body,
        },
        span,
    );
    let z_loop = wrap_z_combinator(ctx, loop_sym, inner_lam, Some(k), span);
    let init_args: Vec<TermId> = ins.iter().map(|&v| ctx.val_var(v, span)).collect();
    ctx.alloc(
        Term::App {
            callee: z_loop,
            args: init_args,
        },
        span,
    )
}

pub(crate) fn lower_else_handle(
    ctx: &mut ZirKernelCtx<'_>,
    body: RegionId,
    arms_span: IdSpan,
    default_arm: Option<RegionId>,
    ins: &[ValueId],
    reg_terms: &FastHashMap<RegionId, TermId>,
    span: Span,
) -> TermId {
    let body_binds: Vec<(SymId, TermId)> = ctx
        .module
        .regions
        .get(body)
        .map_or(&[][..], |r| &r.params)
        .iter()
        .zip(ins.iter())
        .map(|(&p, &v)| (val_sym(p), ctx.val_var(v, span)))
        .collect();
    let guarded = ctx.wrap_lets(&body_binds, reg_terms[&body], span);
    let scrut_sym = ctx.fresh_sym();
    let bind_handler = |c: &mut ZirKernelCtx<'_>, h_rid: RegionId| -> TermId {
        let hparams = c.module.regions.get(h_rid).map_or(&[][..], |r| &r.params);
        let mut hbinds = Vec::with_capacity(hparams.len());
        if let Some((&atom_p, rest)) = hparams.split_first() {
            hbinds.push((val_sym(atom_p), c.var(scrut_sym, span)));
            for (&hp, &iv) in rest.iter().zip(ins.iter()) {
                hbinds.push((val_sym(hp), c.val_var(iv, span)));
            }
        }
        c.wrap_lets(&hbinds, reg_terms[&h_rid], span)
    };
    let mut match_arms = Vec::new();
    for arm in ctx.module.else_arms(arms_span).unwrap_or(&[]) {
        let hterm = bind_handler(ctx, arm.handler);
        match_arms.push(MatchArm {
            pattern: Pattern::Atom {
                name: arm.atom,
                payload: Vec::new(),
            },
            body: hterm,
        });
        match_arms.push(MatchArm {
            pattern: Pattern::Atom {
                name: arm.atom,
                payload: vec![Pattern::Wildcard],
            },
            body: hterm,
        });
    }
    if let Some(def_rid) = default_arm {
        let dterm = bind_handler(ctx, def_rid);
        match_arms.push(MatchArm {
            pattern: Pattern::AnyAtom(None),
            body: dterm,
        });
    }
    let ok_val = ctx.var(scrut_sym, span);
    match_arms.push(MatchArm {
        pattern: Pattern::Wildcard,
        body: ok_val,
    });
    let scrut_ref = ctx.var(scrut_sym, span);
    let matched = ctx.alloc(
        Term::Match {
            scrutinee: scrut_ref,
            arms: match_arms,
        },
        span,
    );
    ctx.alloc(
        Term::Let {
            name: scrut_sym,
            value: guarded,
            body: matched,
        },
        span,
    )
}

pub(crate) fn lower_prim(
    ctx: &mut ZirKernelCtx<'_>,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    span: Span,
) -> Result<TermId, ElabError> {
    let args: Vec<TermId> = ins.iter().map(|&v| ctx.val_var(v, span)).collect();
    match op {
        PrimOp::TupleMake => Ok(ctx.alloc(Term::Tuple(args), span)),
        PrimOp::TupleGet(idx) => Ok(ctx.tuple_get(args[0], idx as usize, span)),
        PrimOp::ArrayMake => Ok(ctx.prim(Prim::SeqMake, args, span)),
        PrimOp::ArrayGet => Ok(ctx.prim(Prim::TupleGet, args, span)),
        PrimOp::RecordMake => lower_record_make(ctx, ins, span),
        PrimOp::RecordGet(field) => Ok(ctx.alloc(
            Term::Field {
                target: args[0],
                field,
            },
            span,
        )),
        PrimOp::RecordWith(field) => Ok(ctx.alloc(
            Term::RecordWith {
                target: args[0],
                updates: vec![(field, args[1])],
            },
            span,
        )),
        PrimOp::AtomWrap(name) => Ok(ctx.alloc(
            Term::Atom {
                name,
                payload: args,
            },
            span,
        )),
        PrimOp::AtomIs(_) | PrimOp::IsAnyAtom | PrimOp::Div | PrimOp::Shl | PrimOp::Shr => {
            Ok(lower_atom_or_div_prim(ctx, op, ins, args, span))
        }
        // String interpolation concatenates with a `Str`-typed `Add`.
        PrimOp::Add if ctx.is_str(ins.first()) => Ok(ctx.prim(Prim::Concat, args, span)),
        other => match map_simple_prim(other) {
            Some(prim) => Ok(ctx.prim(prim, args, span)),
            None => lower_coll_or_reduce_prim(ctx, nid, other, ins, args, span),
        },
    }
}

fn lower_atom_or_div_prim(
    ctx: &mut ZirKernelCtx<'_>,
    op: PrimOp,
    ins: &[ValueId],
    args: Vec<TermId>,
    span: Span,
) -> TermId {
    match op {
        PrimOp::AtomIs(name) => {
            let tag = ctx.alloc(
                Term::Lit(Value::Atom {
                    name,
                    payload: Vec::new(),
                }),
                span,
            );
            ctx.prim(Prim::IsAtom, vec![args[0], tag], span)
        }
        PrimOp::IsAnyAtom => {
            let t_true = ctx.alloc(Term::Lit(Value::Bool(true)), span);
            let t_false = ctx.alloc(Term::Lit(Value::Bool(false)), span);
            ctx.alloc(
                Term::Match {
                    scrutinee: args[0],
                    arms: vec![
                        MatchArm {
                            pattern: Pattern::AnyAtom(None),
                            body: t_true,
                        },
                        MatchArm {
                            pattern: Pattern::Wildcard,
                            body: t_false,
                        },
                    ],
                },
                span,
            )
        }
        PrimOp::Div => {
            let is_int = ins
                .first()
                .and_then(|&v| ctx.module.edge_fact(v))
                .is_some_and(|f| f.ty == ZirType::Int);
            let prim = if is_int { Prim::Div } else { Prim::FDiv };
            ctx.alloc(Term::Prim { prim, args }, span)
        }
        _ => {
            let two = ctx.alloc(Term::Lit(Value::Int(Int::from(2))), span);
            let scale = ctx.prim(Prim::Pow, vec![two, args[1]], span);
            let prim = if op == PrimOp::Shl {
                Prim::Mul
            } else {
                Prim::Div
            };
            ctx.prim(prim, vec![args[0], scale], span)
        }
    }
}

fn lower_record_make(
    ctx: &mut ZirKernelCtx<'_>,
    ins: &[ValueId],
    span: Span,
) -> Result<TermId, ElabError> {
    let mut fields = Vec::with_capacity(ins.len() / 2);
    for &[k, v] in ins.as_chunks::<2>().0 {
        let field = extract_atom_const(ctx.module, k).ok_or(ElabError::UnsupportedExpr {
            kind: "non-constant record field key in ZIR",
            span,
        })?;
        fields.push((field, ctx.val_var(v, span)));
    }
    Ok(ctx.alloc(Term::Record(fields), span))
}

fn extract_atom_const(module: &ZirModule, vid: ValueId) -> Option<SymId> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Atom(sym) => Some(*sym),
        _ => None,
    }
}

const fn map_simple_prim(op: PrimOp) -> Option<Prim> {
    Some(match op {
        PrimOp::Add => Prim::Add,
        PrimOp::Sub => Prim::Sub,
        PrimOp::Mul => Prim::Mul,
        PrimOp::Mod => Prim::Mod,
        PrimOp::Neg => Prim::Neg,
        PrimOp::Abs => Prim::Abs,
        PrimOp::Pow => Prim::Pow,
        PrimOp::Eq => Prim::Eq,
        PrimOp::Ne | PrimOp::Xor => Prim::Ne,
        PrimOp::Lt => Prim::Lt,
        PrimOp::Le => Prim::Le,
        PrimOp::Gt => Prim::Gt,
        PrimOp::Ge => Prim::Ge,
        PrimOp::And => Prim::And,
        PrimOp::Or => Prim::Or,
        PrimOp::Not => Prim::Not,
        PrimOp::BitAnd => Prim::BitAnd,
        PrimOp::BitOr => Prim::BitOr,
        PrimOp::BitXor => Prim::BitXor,
        PrimOp::BitNot => Prim::BitNot,
        PrimOp::ArrayLen => Prim::ArrayLen,
        PrimOp::ArrayPush => Prim::ArrayPush,
        PrimOp::ArrayPop => Prim::ArrayPop,
        PrimOp::ArraySet => Prim::ArraySet,
        PrimOp::ArraySlice => Prim::ArraySlice,
        PrimOp::ArrayConcat => Prim::ArrayConcat,
        PrimOp::BytesMake => Prim::BytesMake,
        PrimOp::BytesLen => Prim::BytesLen,
        PrimOp::BytesGet => Prim::BytesGet,
        PrimOp::BytesSlice => Prim::BytesSlice,
        PrimOp::BytesConcat => Prim::BytesConcat,
        PrimOp::StrFromCodepoint => Prim::StrFromCodepoint,
        PrimOp::StrCharAt => Prim::StrCharAt,
        PrimOp::StrSlice => Prim::StrSlice,
        PrimOp::StrByteAt => Prim::StrByteAt,
        PrimOp::StrLen => Prim::StrLen,
        PrimOp::StrByteLen => Prim::StrByteLen,
        PrimOp::StrBytes => Prim::StrBytes,
        PrimOp::StrFromBytes => Prim::StrFromBytes,
        PrimOp::StrCodepoints => Prim::StrCodepoints,
        PrimOp::StrSplit => Prim::StrSplit,
        PrimOp::StrJoin => Prim::StrJoin,
        PrimOp::StrLower => Prim::StrLower,
        PrimOp::StrUpper => Prim::StrUpper,
        PrimOp::StrTrim => Prim::StrTrim,
        PrimOp::StrNfc => Prim::StrNfc,
        PrimOp::StrNfd => Prim::StrNfd,
        PrimOp::StrNfkc => Prim::StrNfkc,
        PrimOp::StrNfkd => Prim::StrNfkd,
        PrimOp::CastToInt => Prim::CastToInt,
        PrimOp::CastToF64 => Prim::CastToF64,
        PrimOp::CastToF32 => Prim::CastToF32,
        PrimOp::CastFloatFormat => Prim::CastFloatFormat,
        PrimOp::CastToStr => Prim::CastToStr,
        PrimOp::CastF32ToStr => Prim::CastF32ToStr,
        _ => return None,
    })
}

pub(crate) fn lower_port_push(
    ctx: &mut ZirKernelCtx<'_>,
    port: SymId,
    ins: &[ValueId],
    span: Span,
) -> TermId {
    let value = match ins.get(1) {
        Some(&v) => ctx.val_var(v, span),
        None => ctx.alloc(Term::Lit(Value::Unit), span),
    };
    let op = KernelPortOp::Push {
        port,
        key: None,
        value,
    };
    ctx.alloc(Term::Port(op), span)
}
