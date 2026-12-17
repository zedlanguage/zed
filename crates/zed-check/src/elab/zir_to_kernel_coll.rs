//! Collection, parallel-reduction (`PrimOp::ParFold`), prefix-scan (`PrimOp::PrefixScan`),
//! sequence, range, join, and filter translators for [`super::zir_to_kernel`] (`R6-02b`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{
    ClassesMode, DiscardMode, FoldOp, FoldPolicy, MatchArm, ParBoolOp as KernelParBoolOp, Pattern,
    Prim, Term, TermId, Value,
};
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::par_fold_flags::{self, ParFoldFlags};
use zed_zir::{
    ConstVal, IdSpan, NodeId, NodeKind, ParBoolOp as ZirParBoolOp, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirClassesMode, ZirModule, ZirRemapOp, ZirType,
};

use crate::elab::ElabError;
use crate::elab::zir_to_kernel::ZirKernelCtx;

const fn unsupported_prim(span: Span) -> ElabError {
    ElabError::UnsupportedExpr {
        kind: "unsupported PrimOp in AD kernel oracle",
        span,
    }
}

/// Lowers collection, reduction (`ParFold`), prefix-scan (`PrefixScan`), range,
/// sequence, join, discard, and host `PrimOp`s into `zed-kernel` terms.
pub(crate) fn lower_coll_or_reduce_prim(
    ctx: &mut ZirKernelCtx<'_>,
    nid: NodeId,
    op: PrimOp,
    ins: &[ValueId],
    args: Vec<TermId>,
    span: Span,
) -> Result<TermId, ElabError> {
    match op {
        PrimOp::ParFold => lower_par_fold(ctx, ins, span),
        PrimOp::AtomTag if args.len() == 1 => Ok(lower_atom_access(ctx, true, args[0], span)),
        PrimOp::AtomPayload if args.len() == 1 => Ok(lower_atom_access(ctx, false, args[0], span)),
        PrimOp::RangeMake { inclusive } if args.len() == 2 => {
            let t = Term::Range {
                start: args[0],
                end: Some(args[1]),
                inclusive,
            };
            Ok(ctx.alloc(t, span))
        }
        PrimOp::RangeMakeOpen if args.len() == 1 => {
            let t = Term::Range {
                start: args[0],
                end: None,
                inclusive: false,
            };
            Ok(ctx.alloc(t, span))
        }
        PrimOp::MapContains | PrimOp::SetContains if args.len() == 2 => {
            Ok(ctx.prim(Prim::ContainsKey, vec![args[1], args[0]], span))
        }
        PrimOp::RangeContains if ins.len() == 2 && args.len() == 2 => {
            let is_spec = zed_zir::decode_test_interval_set_value(ctx.module, ins[0]).is_some()
                || zed_zir::type_test_spec_bytes(ctx.module, ins[0]).is_some();
            let prim = if is_spec {
                Prim::TestIntervalSet
            } else {
                Prim::RangeContains
            };
            Ok(ctx.prim(prim, args, span))
        }
        PrimOp::SetMake
            if !ins.is_empty() && zed_zir::is_interval_set_make_value(ctx.module, ins[0]) =>
        {
            Ok(ctx.prim(Prim::IntervalSetMake, args[1..].to_vec(), span))
        }
        PrimOp::SeqRangeSummary => Ok(lower_range_summary(ctx, nid, args, span)),
        PrimOp::Discard if ins.len() == 2 => Ok(lower_discard_prim(ctx, nid, ins[1], &args, span)),
        PrimOp::Classes => Ok(lower_classes_prim(ctx, nid, args, span)),
        other => {
            let prim = map_direct_coll_prim(other).ok_or_else(|| unsupported_prim(span))?;
            Ok(ctx.prim(prim, args, span))
        }
    }
}

fn extract_i64_const(module: &ZirModule, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Int(i) => i.to_i64(),
        _ => None,
    }
}

const fn par_fold_flags_valid(f: ParFoldFlags) -> bool {
    let policy_ok = f.policy == par_fold_flags::policy::CANONICAL_TREE
        || (f.op == par_fold_flags::op::ADD
            && matches!(
                f.carrier,
                par_fold_flags::carrier::AUTO | par_fold_flags::carrier::F64
            ));
    use par_fold_flags::{carrier as c, op as o};
    let carrier_ok = match f.carrier {
        c::INT => !matches!(f.op, o::AND | o::OR),
        c::F64 => matches!(f.op, o::ADD | o::MUL | o::MIN | o::MAX),
        c::BOOL => matches!(f.op, o::AND | o::OR),
        _ => true,
    };
    policy_ok && carrier_ok
}

const fn par_fold_op_to_prim(op: u8) -> Prim {
    match op {
        par_fold_flags::op::MUL => Prim::Mul,
        par_fold_flags::op::MIN => Prim::Min,
        par_fold_flags::op::MAX => Prim::Max,
        par_fold_flags::op::AND => Prim::And,
        par_fold_flags::op::OR => Prim::Or,
        par_fold_flags::op::BIT_AND => Prim::BitAnd,
        par_fold_flags::op::BIT_OR => Prim::BitOr,
        par_fold_flags::op::BIT_XOR => Prim::BitXor,
        _ => Prim::Add,
    }
}

fn lower_par_fold(
    ctx: &mut ZirKernelCtx<'_>,
    ins: &[ValueId],
    span: Span,
) -> Result<TermId, ElabError> {
    let [coll_v, flags_v] = ins else {
        return Err(unsupported_prim(span));
    };
    let flags = extract_i64_const(ctx.module, *flags_v)
        .and_then(ParFoldFlags::decode)
        .filter(|f| par_fold_flags_valid(*f))
        .ok_or_else(|| unsupported_prim(span))?;
    let prim = par_fold_op_to_prim(flags.op);
    let policy = match flags.policy {
        par_fold_flags::policy::COMPENSATED_F64 => FoldPolicy::Compensated,
        par_fold_flags::policy::EXACT_F64 => FoldPolicy::Exact,
        _ => FoldPolicy::CanonicalTree,
    };
    let fn_term = emit_binary_prim_lambda(ctx, prim, span);
    let coll_term = ctx.val_var(*coll_v, span);
    let ordered = ctx.prim(Prim::SeqOrderedValues, vec![coll_term], span);
    if flags.empty_returns_atom && policy == FoldPolicy::CanonicalTree {
        return Ok(emit_array_fold(ctx, ordered, fn_term, policy, span));
    }
    Ok(emit_guarded_par_fold(
        ctx, ordered, fn_term, flags, policy, span,
    ))
}

fn emit_binary_prim_lambda(ctx: &mut ZirKernelCtx<'_>, prim: Prim, span: Span) -> TermId {
    let (a, b) = (ctx.fresh_sym(), ctx.fresh_sym());
    let (va, vb) = (ctx.var(a, span), ctx.var(b, span));
    let body = ctx.prim(prim, vec![va, vb], span);
    ctx.lam(vec![a, b], body, span)
}

fn emit_array_fold(
    ctx: &mut ZirKernelCtx<'_>,
    ordered: TermId,
    fn_term: TermId,
    policy: FoldPolicy,
    span: Span,
) -> TermId {
    let family = ctx.prim(Prim::ArrayToFamily, vec![ordered], span);
    ctx.alloc(
        Term::Fold {
            source: family,
            op: FoldOp::Func {
                func: fn_term,
                consumes_atoms: false,
            },
            identity: None,
            depth: 1,
            policy,
        },
        span,
    )
}

fn emit_guarded_par_fold(
    ctx: &mut ZirKernelCtx<'_>,
    ordered: TermId,
    fn_term: TermId,
    flags: ParFoldFlags,
    policy: FoldPolicy,
    span: Span,
) -> TermId {
    let ord_sym = ctx.fresh_sym();
    let ord_len_arg = ctx.var(ord_sym, span);
    let len_t = ctx.prim(Prim::ArrayLen, vec![ord_len_arg], span);
    let zero_t = ctx.alloc(Term::Lit(Value::Int(Int::zero())), span);
    let is_empty = ctx.prim(Prim::Eq, vec![len_t, zero_t], span);
    let then_br = par_fold_empty_term(ctx, ord_sym, fn_term, flags, span);
    let ord_fold_arg = ctx.var(ord_sym, span);
    let else_br = emit_array_fold(ctx, ord_fold_arg, fn_term, policy, span);
    let branch = ctx.alloc(
        Term::If {
            cond: is_empty,
            then_br,
            else_br,
        },
        span,
    );
    ctx.wrap_lets(&[(ord_sym, ordered)], branch, span)
}

fn par_fold_empty_term(
    ctx: &mut ZirKernelCtx<'_>,
    ord_sym: SymId,
    fn_term: TermId,
    flags: ParFoldFlags,
    span: Span,
) -> TermId {
    if flags.empty_returns_atom
        || matches!(flags.op, par_fold_flags::op::MIN | par_fold_flags::op::MAX)
    {
        let ord_var = ctx.var(ord_sym, span);
        return emit_array_fold(ctx, ord_var, fn_term, FoldPolicy::CanonicalTree, span);
    }
    let val = match (flags.carrier, flags.op) {
        (par_fold_flags::carrier::F64, par_fold_flags::op::ADD) => Value::F64(CanonF64::new(-0.0)),
        (par_fold_flags::carrier::F64, _) => Value::F64(CanonF64::new(1.0)),
        (_, par_fold_flags::op::ADD) if flags.policy != par_fold_flags::policy::CANONICAL_TREE => {
            Value::F64(CanonF64::new(-0.0))
        }
        (_, par_fold_flags::op::MUL) => Value::Int(Int::one()),
        (_, par_fold_flags::op::BIT_AND) => Value::Int(Int::from(-1)),
        (_, par_fold_flags::op::AND) => Value::Bool(true),
        (_, par_fold_flags::op::OR) => Value::Bool(false),
        _ => Value::Int(Int::zero()),
    };
    ctx.alloc(Term::Lit(val), span)
}

fn lower_range_summary(
    ctx: &mut ZirKernelCtx<'_>,
    nid: NodeId,
    mut args: Vec<TermId>,
    span: Span,
) -> TermId {
    if args.len() == 3
        && let Some(&out_v) = ctx.module.node_outputs(nid).and_then(|o| o.first())
        && let Some(hint) = range_summary_hint(ctx.module, out_v)
    {
        args.push(ctx.alloc(Term::Lit(Value::Int(Int::from(hint))), span));
    }
    ctx.prim(Prim::SeqRangeSummary, args, span)
}

fn range_summary_hint(module: &ZirModule, out_v: ValueId) -> Option<i64> {
    let mut stack = vec![&module.edge_fact(out_v)?.ty];
    let mut found = None;
    while let Some(ty) = stack.pop() {
        let h = match ty {
            ZirType::Int => 1,
            ZirType::F64 | ZirType::F32 => 2,
            ZirType::Rat => 3,
            ZirType::Atom(_) => continue,
            ZirType::Union(arms) => {
                stack.extend(arms.iter());
                continue;
            }
            _ => return None,
        };
        if found.replace(h).is_some_and(|prev| prev != h) {
            return None;
        }
    }
    found
}

fn lower_atom_access(ctx: &mut ZirKernelCtx<'_>, is_tag: bool, arg: TermId, span: Span) -> TermId {
    let syms = ctx.atom_syms.clone();
    let mut arms = Vec::with_capacity(syms.len() + 1);
    for name in syms {
        let (payload, body) = if is_tag {
            (
                vec![Pattern::Wildcard],
                ctx.alloc(Term::Lit(Value::atom(name)), span),
            )
        } else {
            let p_sym = ctx.fresh_sym();
            (vec![Pattern::Bind(p_sym)], ctx.var(p_sym, span))
        };
        arms.push(MatchArm {
            pattern: Pattern::Atom { name, payload },
            body,
        });
    }
    let body = if is_tag {
        arg
    } else {
        ctx.alloc(Term::Lit(Value::Unit), span)
    };
    arms.push(MatchArm {
        pattern: Pattern::Wildcard,
        body,
    });
    ctx.alloc(
        Term::Match {
            scrutinee: arg,
            arms,
        },
        span,
    )
}

fn lower_discard_prim(
    ctx: &mut ZirKernelCtx<'_>,
    nid: NodeId,
    pred_v: ValueId,
    args: &[TermId],
    span: Span,
) -> TermId {
    let (src_t, pred_t) = (args[0], args[1]);
    let source = ctx.prim(Prim::ArrayToFamily, vec![src_t], span);
    let two_arg = ctx
        .module
        .edge_fact(pred_v)
        .is_some_and(|f| matches!(&f.ty, ZirType::Function { params, .. } if params.len() == 2));
    let mode = match ctx.module.remap_of(nid).map(|r| r.op) {
        Some(ZirRemapOp::Discard { top_down: true }) => DiscardMode::TopDown,
        _ => DiscardMode::Shallow,
    };
    let (pred_sym, key_var, val_var) = (ctx.fresh_sym(), ctx.fresh_sym(), ctx.fresh_sym());
    let callee = ctx.var(pred_sym, span);
    let call_args = if two_arg {
        vec![ctx.var(key_var, span), ctx.var(val_var, span)]
    } else {
        vec![ctx.var(val_var, span)]
    };
    let pred = ctx.app(callee, call_args, span);
    let disc_t = Term::Discard {
        source,
        key_var,
        val_var,
        pred,
        mode,
    };
    let disc = ctx.alloc(disc_t, span);
    let (scrutinee, atom_sym) = (ctx.var(pred_sym, span), ctx.fresh_sym());
    let ret_atom = ctx.var(atom_sym, span);
    let arms = vec![
        MatchArm {
            pattern: Pattern::AnyAtom(Some(atom_sym)),
            body: ret_atom,
        },
        MatchArm {
            pattern: Pattern::Wildcard,
            body: disc,
        },
    ];
    let guarded = ctx.alloc(Term::Match { scrutinee, arms }, span);
    ctx.wrap_lets(&[(pred_sym, pred_t)], guarded, span)
}

fn lower_classes_prim(
    ctx: &mut ZirKernelCtx<'_>,
    nid: NodeId,
    args: Vec<TermId>,
    span: Span,
) -> TermId {
    let mode = match ctx.module.remap_of(nid).map(|r| r.op) {
        Some(ZirRemapOp::Classes(ZirClassesMode::PairSet)) => ClassesMode::PairSet,
        Some(ZirRemapOp::Classes(ZirClassesMode::LinkMap)) => ClassesMode::LinkMap,
        Some(ZirRemapOp::Classes(ZirClassesMode::AdjMap)) => ClassesMode::AdjMap,
        _ => ClassesMode::PairSeq,
    };
    ctx.prim(Prim::Classes(mode), args, span)
}

const fn map_direct_coll_prim(op: PrimOp) -> Option<Prim> {
    Some(match op {
        PrimOp::PrefixScan => Prim::PrefixScan,
        PrimOp::SeqMake => Prim::SeqMake,
        PrimOp::SeqConcat => Prim::SeqConcat,
        PrimOp::SeqSlice => Prim::SeqSlice,
        PrimOp::SeqSliceByKey => Prim::SeqSliceByKey,
        PrimOp::SeqSort => Prim::SeqSort,
        PrimOp::SeqChunkBy => Prim::SeqChunkBy,
        PrimOp::SeqOrderedValues => Prim::SeqOrderedValues,
        PrimOp::Join3 => Prim::Join3,
        PrimOp::JoinDiff => Prim::JoinDiff,
        PrimOp::JoinNWay => Prim::JoinNWay,
        PrimOp::CollPartWin => Prim::CollPartWin,
        PrimOp::MapMake => Prim::MapMake,
        PrimOp::MapGet => Prim::MapGet,
        PrimOp::MapSet => Prim::MapSet,
        PrimOp::MapRemove => Prim::MapRemove,
        PrimOp::MapLen | PrimOp::SetLen | PrimOp::RangeLen => Prim::Count,
        PrimOp::MapKeys => Prim::MapKeys,
        PrimOp::MapValues => Prim::MapValues,
        PrimOp::MapInverse => Prim::MapInverse,
        PrimOp::MapImage => Prim::MapImage,
        PrimOp::Group => Prim::Group,
        PrimOp::SetMake => Prim::SetMake,
        PrimOp::SetInsert => Prim::SetInsert,
        PrimOp::SetRemove => Prim::SetRemove,
        PrimOp::SetUnion => Prim::SetUnion,
        PrimOp::SetInter => Prim::SetInter,
        PrimOp::SetDiff => Prim::SetDiff,
        PrimOp::RangeGet => Prim::RangeGet,
        PrimOp::RangeSlice => Prim::RangeSlice,
        PrimOp::KeypathShow => Prim::KeypathShow,
        PrimOp::KeypathOrigin => Prim::KeypathOrigin,
        PrimOp::KeypathOriginShow => Prim::KeypathOriginShow,
        PrimOp::KeypathShard => Prim::KeypathShard,
        PrimOp::KeypathEntries => Prim::KeypathEntries,
        PrimOp::CodecApply => Prim::CodecApply,
        PrimOp::DbspApply => Prim::DbspApply,
        PrimOp::RtCompile => Prim::RtCompile,
        PrimOp::GrammarParse => Prim::GrammarParse,
        PrimOp::GrammarSerialize => Prim::GrammarSerialize,
        PrimOp::GrammarParseRecover => Prim::GrammarParseRecover,
        PrimOp::StoreOp => Prim::StoreOp,
        _ => return None,
    })
}

pub(crate) fn lower_par_bool(
    ctx: &mut ZirKernelCtx<'_>,
    op: ZirParBoolOp,
    full_scan: bool,
    branches: IdSpan,
    reg_terms: &FastHashMap<RegionId, TermId>,
    span: Span,
) -> TermId {
    let brs = ctx.module.gamma_branches(branches).unwrap_or(&[]);
    let operands = brs
        .iter()
        .filter_map(|br| reg_terms.get(br).copied())
        .collect();
    let kop = if matches!(op, ZirParBoolOp::And) {
        KernelParBoolOp::And
    } else {
        KernelParBoolOp::Or
    };
    ctx.alloc(
        Term::ParBool {
            op: kop,
            full_scan,
            operands,
        },
        span,
    )
}

pub(crate) fn wrap_z_combinator(
    ctx: &mut ZirKernelCtx<'_>,
    fn_sym: SymId,
    inner_lam: TermId,
    arity: Option<usize>,
    span: Span,
) -> TermId {
    let gen_f = ctx.lam(vec![fn_sym], inner_lam, span);
    apply_z_fixed(ctx, gen_f, arity, span)
}

pub(crate) fn apply_z_fixed(
    ctx: &mut ZirKernelCtx<'_>,
    gen_term: TermId,
    arity: Option<usize>,
    span: Span,
) -> TermId {
    let f_sym = ctx.fresh_sym();
    let (h1, h2) = (
        z_half(ctx, f_sym, arity, span),
        z_half(ctx, f_sym, arity, span),
    );
    let app = ctx.app(h1, vec![h2], span);
    ctx.wrap_lets(&[(f_sym, gen_term)], app, span)
}
fn z_half(ctx: &mut ZirKernelCtx<'_>, f_sym: SymId, arity: Option<usize>, span: Span) -> TermId {
    let x_sym = ctx.fresh_sym();
    let (x1, x2) = (ctx.var(x_sym, span), ctx.var(x_sym, span));
    let xx = ctx.app(x1, vec![x2], span);
    let wrapped = match arity {
        Some(n) => {
            let syms: Vec<SymId> = (0..n).map(|_| ctx.fresh_sym()).collect();
            let fwd = syms.iter().map(|&s| ctx.var(s, span)).collect();
            let eta = ctx.app(xx, fwd, span);
            ctx.lam(syms, eta, span)
        }
        None => ctx.lam(Vec::new(), xx, span),
    };
    let f_ref = ctx.var(f_sym, span);
    let call_f = ctx.app(f_ref, vec![wrapped], span);
    ctx.lam(vec![x_sym], call_f, span)
}
