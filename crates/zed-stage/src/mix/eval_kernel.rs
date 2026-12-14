//! Single-semantic `zed-kernel` primitive evaluator bridge for direct partial
//! evaluation (`R7-01/mix-eval`, `design/05-02 §3.3`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, MemoryPorts, Prim, Term, TermArena, Value, eval_with_ports,
};
use zed_num::{CanonF32, DEFAULT_POW_MAX_BITS, Int};
use zed_zir::{ConstVal, PrimOp, ValueId};

use crate::eval_ops::{
    const_to_kernel_value, const_val_mem_bytes, eval_zir_prim_const, kernel_value_to_const,
};

/// Outcome of evaluating a single pure static [`PrimOp`] through `zed-kernel`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum KernelPrimOutcome {
    /// Successfully reduced to a representable [`ConstVal`] within `(W, M)`.
    Evaluated {
        value: ConstVal,
        work: u64,
        bytes: usize,
    },
    /// Evaluation hit the remaining `StageLimits::work_limit`.
    WorkLimitExceeded,
    /// Produced constant exceeded the remaining `StageLimits::mem_limit_bytes`.
    MemoryLimitExceeded,
    /// Operation is non-foldable or raised a runtime failure atom; residualize.
    Residualize,
}

/// Evaluates a pure static ZIR [`PrimOp`] against concrete [`ConstVal`] operands
/// using the single shared `zed-kernel` reference evaluator under remaining `(W, M)`.
pub(crate) fn eval_static_prim_via_kernel(
    op: PrimOp,
    args: &[ConstVal],
    interner: &mut Interner,
    remaining_work: u64,
    remaining_mem: usize,
) -> KernelPrimOutcome {
    if remaining_work == 0 {
        return KernelPrimOutcome::WorkLimitExceeded;
    }
    if let Some(outcome) = try_eval_non_kernel_scalar_prim(op, args, remaining_mem) {
        return outcome;
    }
    let Some(k_prim) = map_zir_prim_to_kernel(op, args) else {
        return KernelPrimOutcome::Residualize;
    };
    let mut arena = TermArena::new();
    let mut term_args = Vec::with_capacity(args.len() + 1);
    for a in args {
        term_args.push(arena.alloc(Term::Lit(const_to_kernel_value(a))));
    }
    if let PrimOp::AtomIs(sym) = op {
        term_args.push(arena.alloc(Term::Lit(Value::atom(sym))));
    }
    let root = arena.alloc(Term::Prim {
        prim: k_prim,
        args: term_args,
    });
    let atoms = BuiltinAtoms::from_interner(interner);
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::new();
    let cfg = EvalConfig {
        fuel: Some(remaining_work),
        ..EvalConfig::default()
    };
    match eval_with_ports(&arena, root, &mut env, &mut ports, atoms, cfg) {
        Ok(Value::Atom { .. }) if !matches!(op, PrimOp::AtomTag) => KernelPrimOutcome::Residualize,
        Ok(val) => match kernel_value_to_const(&val) {
            Some(c) => finish_const_outcome(c, remaining_mem),
            None => KernelPrimOutcome::Residualize,
        },
        Err(zed_kernel::KernelError::OutOfFuel) => KernelPrimOutcome::WorkLimitExceeded,
        Err(_) => KernelPrimOutcome::Residualize,
    }
}

pub(super) fn finish_const_outcome(value: ConstVal, remaining_mem: usize) -> KernelPrimOutcome {
    let bytes = const_val_mem_bytes(&value);
    if bytes > remaining_mem {
        return KernelPrimOutcome::MemoryLimitExceeded;
    }
    KernelPrimOutcome::Evaluated {
        value,
        work: 1,
        bytes,
    }
}

fn try_eval_non_kernel_scalar_prim(
    op: PrimOp,
    args: &[ConstVal],
    remaining_mem: usize,
) -> Option<KernelPrimOutcome> {
    if let Some(res) = super::eval_cast_const::try_eval_cast_or_str_ext(op, args, remaining_mem) {
        return Some(res);
    }
    if args.iter().any(|a| matches!(a, ConstVal::F32(_))) {
        return Some(eval_f32_prim(op, args, remaining_mem));
    }
    match (op, args) {
        (PrimOp::Xor, [ConstVal::Bool(a), ConstVal::Bool(b)]) => {
            Some(finish_const_outcome(ConstVal::Bool(*a ^ *b), remaining_mem))
        }
        (PrimOp::IsAnyAtom, [val]) => Some(finish_const_outcome(
            ConstVal::Bool(matches!(val, ConstVal::Atom(_))),
            remaining_mem,
        )),
        (PrimOp::AtomTag, [ConstVal::Atom(sym)]) => {
            Some(finish_const_outcome(ConstVal::Atom(*sym), remaining_mem))
        }
        (PrimOp::Pow, [ConstVal::Int(a), ConstVal::Int(b)]) if !b.is_negative() => {
            let mem_bits = (remaining_mem.saturating_mul(8) as u64).max(64);
            let cap_bits = mem_bits.min(DEFAULT_POW_MAX_BITS);
            match a.pow_checked(b, cap_bits) {
                Ok(n) => Some(finish_const_outcome(ConstVal::Int(n), remaining_mem)),
                Err(_)
                    if cap_bits < DEFAULT_POW_MAX_BITS
                        && a.pow_checked(b, DEFAULT_POW_MAX_BITS).is_ok() =>
                {
                    Some(KernelPrimOutcome::MemoryLimitExceeded)
                }
                Err(_) => Some(KernelPrimOutcome::Residualize),
            }
        }
        _ => None,
    }
}

fn eval_f32_prim(op: PrimOp, args: &[ConstVal], remaining_mem: usize) -> KernelPrimOutcome {
    let ids = [ValueId(0), ValueId(1)];
    let lookup = |v: ValueId| args.get(v.index());
    let ins = match args.len() {
        1 => &ids[..1],
        2 => &ids[..2],
        _ => return KernelPrimOutcome::Residualize,
    };
    let Some(res) = eval_zir_prim_const(op, ins, lookup, 64) else {
        return KernelPrimOutcome::Residualize;
    };
    let clean = match res {
        ConstVal::F32(f) => ConstVal::F32(CanonF32::new(f.get())),
        other => other,
    };
    finish_const_outcome(clean, remaining_mem)
}

fn map_zir_prim_to_kernel(op: PrimOp, args: &[ConstVal]) -> Option<Prim> {
    match op {
        PrimOp::Add => match args {
            [ConstVal::Str(_), ConstVal::Str(_)] => Some(Prim::Concat),
            _ => Some(Prim::Add),
        },
        PrimOp::Sub => Some(Prim::Sub),
        PrimOp::Mul => Some(Prim::Mul),
        PrimOp::Div => match args {
            [ConstVal::F64(_), ConstVal::F64(_)] | [ConstVal::Rat(_), ConstVal::Rat(_)] => {
                Some(Prim::FDiv)
            }
            _ => Some(Prim::Div),
        },
        PrimOp::Mod => Some(Prim::Mod),
        PrimOp::Neg => Some(Prim::Neg),
        PrimOp::Abs => Some(Prim::Abs),
        PrimOp::Pow => Some(Prim::Pow),
        PrimOp::Eq => Some(Prim::Eq),
        PrimOp::Ne => Some(Prim::Ne),
        PrimOp::Lt => Some(Prim::Lt),
        PrimOp::Le => Some(Prim::Le),
        PrimOp::Gt => Some(Prim::Gt),
        PrimOp::Ge => Some(Prim::Ge),
        PrimOp::And => Some(Prim::And),
        PrimOp::Or => Some(Prim::Or),
        PrimOp::Not => Some(Prim::Not),
        PrimOp::BitAnd => Some(Prim::BitAnd),
        PrimOp::BitOr => Some(Prim::BitOr),
        PrimOp::BitXor => Some(Prim::BitXor),
        PrimOp::BitNot => Some(Prim::BitNot),
        PrimOp::AtomIs(_) => Some(Prim::IsAtom),
        PrimOp::BytesLen => Some(Prim::BytesLen),
        PrimOp::BytesGet => Some(Prim::BytesGet),
        PrimOp::BytesConcat => Some(Prim::BytesConcat),
        PrimOp::StrFromCodepoint => Some(Prim::StrFromCodepoint),
        PrimOp::StrCharAt => Some(Prim::StrCharAt),
        PrimOp::StrSlice => Some(Prim::StrSlice),
        PrimOp::StrByteAt => Some(Prim::StrByteAt),
        PrimOp::StrLen => Some(Prim::StrLen),
        PrimOp::StrByteLen => Some(Prim::StrByteLen),
        PrimOp::StrBytes => Some(Prim::StrBytes),
        PrimOp::StrFromBytes => Some(Prim::StrFromBytes),
        _ => None,
    }
}

/// Checks whether `val` is a compile-time integer constant equal to `expected`.
#[must_use]
pub(crate) fn is_const_int(val: &ConstVal, expected: i64) -> bool {
    matches!(val, ConstVal::Int(n) if *n == Int::from(expected))
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstId, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind,
        ParamSpec, PrimOp, Purity, RegionId, RegionKind, ValueId, ValueOrigin, ZirType,
    };

    use crate::StageLimits;
    use crate::mix::eval_zir::{ZirEvalStop, eval_zir_func_metered};
    use crate::mix::local_hash::{extract_pure_const_body, hash_specialized_body};

    #[test]
    fn eval_zir_limits_and_corrupt_edges_fail_closed() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let fn_n = interner.intern("ev");
        let def = StageLimits::default();

        let mut bp = ModuleBuilder::new();
        let r0 = bp.begin_function(fn_n, &[], true, sp);
        assert!(r0.is_ok());
        let (pf, pr, _) = r0.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let r1 = bp.emit_const(pr, ConstVal::Int(Int::from(2)), int_f.clone(), sp);
        let r2 = bp.emit_const(pr, ConstVal::Int(Int::from(50_000)), int_f.clone(), sp);
        assert!(r1.is_ok() && r2.is_ok());
        let (_, base) = r1.unwrap_or((NodeId(0), ValueId(0)));
        let (_, exp) = r2.unwrap_or((NodeId(0), ValueId(0)));
        let r3 = bp.emit_prim(pr, PrimOp::Pow, &[base, exp], int_f.clone(), sp);
        assert!(r3.is_ok());
        let (_, pw) = r3.unwrap_or((NodeId(0), ValueId(0)));
        assert!(bp.set_region_results(pr, &[pw]).is_ok());
        let mp = bp.finish();
        assert_eq!(
            eval_zir_func_metered(&mp, FuncId(99), &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );
        let w0 = StageLimits {
            work_limit: 0,
            mem_limit_bytes: 1024,
        };
        assert_eq!(
            eval_zir_func_metered(&mp, pf, &[], &mut interner, w0),
            Err(ZirEvalStop::WorkLimitExceeded)
        );
        let m_low = StageLimits {
            work_limit: 1000,
            mem_limit_bytes: 256,
        };
        assert_eq!(
            eval_zir_func_metered(&mp, pf, &[], &mut interner, m_low),
            Err(ZirEvalStop::MemoryLimitExceeded)
        );

        let mut bm = ModuleBuilder::new();
        let rm = bm.begin_function(fn_n, &[], true, sp);
        assert!(rm.is_ok());
        let (mf, mr, _) = rm.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let ra = bm.emit_apply(mr, ApplyTarget::Direct(FuncId(99)), &[], &[int_f], sp);
        assert!(ra.is_ok());
        let (_, ao) = ra.unwrap_or((NodeId(0), Vec::new()));
        assert!(bm.set_region_results(mr, &ao).is_ok());
        let mm = bm.finish();
        assert_eq!(
            eval_zir_func_metered(&mm, mf, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );
        let mut bu = mp;
        if let Some(reg) = bu.regions.get_mut(pr) {
            reg.nodes.clear();
            reg.results = vec![ValueId(999)];
        }
        assert_eq!(
            eval_zir_func_metered(&bu, pf, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );
    }

    #[test]
    fn eval_zir_bad_gamma_and_theta_cond_fail_closed() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let fn_n = interner.intern("ev2");
        let def = StageLimits::default();

        for (bad_scrut, sf) in [
            (ConstVal::Int(Int::from(-1)), int_f.clone()),
            (ConstVal::Unit, EdgeFact::typed(ZirType::Unit)),
        ] {
            let mut bg = ModuleBuilder::new();
            let r = bg.begin_function(fn_n, &[], true, sp);
            assert!(r.is_ok());
            let (gf, gr, _) = r.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
            let rsc = bg.emit_const(gr, bad_scrut, sf, sp);
            let rbr = bg.create_region(RegionKind::GammaBranch, &[]);
            assert!(rsc.is_ok() && rbr.is_ok());
            let (_, sc) = rsc.unwrap_or((NodeId(0), ValueId(0)));
            let (br0, _) = rbr.unwrap_or((RegionId(0), Vec::new()));
            let rk = bg.emit_const(br0, ConstVal::Int(Int::from(0)), int_f.clone(), sp);
            assert!(rk.is_ok());
            let (_, k0) = rk.unwrap_or((NodeId(0), ValueId(0)));
            assert!(bg.set_region_results(br0, &[k0]).is_ok());
            let rg = bg.emit_gamma(gr, sc, &[], &[br0], std::slice::from_ref(&int_f), sp);
            assert!(rg.is_ok());
            let (_, go) = rg.unwrap_or((NodeId(0), Vec::new()));
            assert!(bg.set_region_results(gr, &go).is_ok());
            let mg = bg.finish();
            assert_eq!(
                eval_zir_func_metered(&mg, gf, &[], &mut interner, def),
                Err(ZirEvalStop::UnsupportedOp)
            );
        }

        let mut bt = ModuleBuilder::new();
        let rt = bt.begin_function(fn_n, &[], true, sp);
        let rtb = bt.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())]);
        assert!(rt.is_ok() && rtb.is_ok());
        let (tf, tr, _) = rt.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (tb, _) = rtb.unwrap_or((RegionId(0), Vec::new()));
        let rtp = bt.emit_load_param(tb, 0, int_f.clone(), sp);
        assert!(rtp.is_ok());
        let (_, tp) = rtp.unwrap_or((NodeId(0), ValueId(0)));
        assert!(bt.set_region_results(tb, &[tp, tp]).is_ok());
        let rz = bt.emit_const(tr, ConstVal::Int(Int::from(0)), int_f.clone(), sp);
        assert!(rz.is_ok());
        let (_, z0) = rz.unwrap_or((NodeId(0), ValueId(0)));
        let rth = bt.emit_theta(tr, tb, &[z0], &[int_f], sp);
        assert!(rth.is_ok());
        let (_, to) = rth.unwrap_or((NodeId(0), Vec::new()));
        assert!(bt.set_region_results(tr, &to).is_ok());
        let mt = bt.finish();
        assert_eq!(
            eval_zir_func_metered(&mt, tf, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );
    }

    #[test]
    fn eval_zir_corrupt_nodes_ancestor_lookup_and_local_hash_edges() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let fn_n = interner.intern("ev3");
        let def = StageLimits::default();

        // 1. Nested Gamma referencing outer frame local -> hits lookup_val ancestor stack loop (L355).
        let mut bn = ModuleBuilder::new();
        let r0 = bn.begin_function(fn_n, &[], true, sp);
        let rbr0 = bn.create_region(RegionKind::GammaBranch, &[]);
        let rbr1 = bn.create_region(RegionKind::GammaBranch, &[]);
        assert!(r0.is_ok() && rbr0.is_ok() && rbr1.is_ok());
        let (nf, nr, _) = r0.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (b0, _) = rbr0.unwrap_or((RegionId(0), Vec::new()));
        let (b1, _) = rbr1.unwrap_or((RegionId(0), Vec::new()));
        let rout = bn.emit_const(nr, ConstVal::Int(Int::from(77)), int_f.clone(), sp);
        let rpred = bn.emit_const(nr, ConstVal::Bool(true), bool_f, sp);
        assert!(rout.is_ok() && rpred.is_ok());
        let (_, outer_v) = rout.unwrap_or((NodeId(0), ValueId(0)));
        let (_, pred_v) = rpred.unwrap_or((NodeId(0), ValueId(0)));
        assert!(bn.set_region_results(b0, &[outer_v]).is_ok());
        assert!(bn.set_region_results(b1, &[outer_v]).is_ok());
        let rg = bn.emit_gamma(nr, pred_v, &[], &[b0, b1], std::slice::from_ref(&int_f), sp);
        assert!(rg.is_ok());
        let (gnid, go) = rg.unwrap_or((NodeId(0), Vec::new()));
        assert!(bn.set_region_results(nr, &go).is_ok());
        let mn = bn.finish();
        assert_eq!(
            eval_zir_func_metered(&mn, nf, &[], &mut interner, def),
            Ok(ConstVal::Int(Int::from(77)))
        );

        // 2. Corrupt eval_zir paths: missing node, missing const, bad LoadParam, unbound Prim & Gamma inputs.
        let mut m_node = mn.clone();
        if let Some(reg) = m_node.regions.get_mut(nr) {
            reg.nodes.insert(0, NodeId(999));
        }
        assert_eq!(
            eval_zir_func_metered(&m_node, nf, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );
        let mut m_cid = mn.clone();
        if let Some(nd) = m_cid.nodes.get_mut(NodeId(0)) {
            nd.kind = NodeKind::Const(ConstId(999));
        }
        assert_eq!(
            eval_zir_func_metered(&m_cid, nf, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );
        let _ = hash_specialized_body(&m_cid, nf, nr, zed_hash::Digest::ZERO, &[], &interner);

        let mut m_lp = mn.clone();
        if let Some(nd) = m_lp.nodes.get_mut(NodeId(0)) {
            nd.kind = NodeKind::LoadParam { index: 99 };
        }
        assert_eq!(
            eval_zir_func_metered(&m_lp, nf, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );

        let mut m_gin = mn;
        if let Some(nd) = m_gin.nodes.get(gnid) {
            let s = nd.inputs.start as usize;
            if s < m_gin.value_pool.len() {
                m_gin.value_pool[s] = ValueId(999);
            }
        }
        assert_eq!(
            eval_zir_func_metered(&m_gin, nf, &[], &mut interner, def),
            Err(ZirEvalStop::UnsupportedOp)
        );
        let _ = hash_specialized_body(&m_gin, nf, nr, zed_hash::Digest::ZERO, &[], &interner);
    }

    #[test]
    fn eval_zir_unbound_prim_and_local_hash_extract_const_rejections() {
        let (mut interner, sp) = (Interner::new(), Span::synthetic());
        let (int_f, fn_n) = (EdgeFact::typed(ZirType::Int), interner.intern("ev4"));

        // Unbound Prim input -> eval_zir step_prim collect_vals None.
        let mut bp = ModuleBuilder::new();
        let (pf, pr, _) =
            bp.begin_function(fn_n, &[], true, sp)
                .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (_, c1) = bp
            .emit_const(pr, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
            .unwrap_or((NodeId(0), ValueId(0)));
        let (pnid, po) = bp
            .emit_prim(pr, PrimOp::Add, &[c1, c1], int_f.clone(), sp)
            .unwrap_or((NodeId(0), ValueId(0)));
        assert!(bp.set_region_results(pr, &[po]).is_ok());
        let mut mp = bp.finish();
        if let Some(nd) = mp.nodes.get(pnid)
            && (nd.inputs.start as usize) < mp.value_pool.len()
        {
            mp.value_pool[nd.inputs.start as usize] = ValueId(999);
        }
        assert_eq!(
            eval_zir_func_metered(&mp, pf, &[], &mut interner, StageLimits::default()),
            Err(ZirEvalStop::UnsupportedOp)
        );

        // extract_pure_const_body rejections: missing result, missing node, impure node.
        let mut mc = ModuleBuilder::new();
        let (_, cr, _) =
            mc.begin_function(fn_n, &[], true, sp)
                .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let mut imp_f = int_f.clone();
        imp_f.purity = Purity::Impure;
        assert!(
            mc.emit_const(cr, ConstVal::Int(Int::from(9)), imp_f, sp)
                .is_ok()
        );
        let (_, ck) = mc
            .emit_const(cr, ConstVal::Int(Int::from(1)), int_f, sp)
            .unwrap_or((NodeId(0), ValueId(0)));
        assert!(mc.set_region_results(cr, &[ck]).is_ok());
        let mut m_imp = mc.finish();
        assert!(extract_pure_const_body(&m_imp, cr).is_none());
        if let Some(vdef) = m_imp.values.get_mut(ck) {
            vdef.origin = ValueOrigin::NodeOutput {
                node: NodeId(999),
                index: 0,
            };
        }
        assert!(extract_pure_const_body(&m_imp, cr).is_none());
        if let Some(reg) = m_imp.regions.get_mut(cr) {
            reg.results = vec![ValueId(999)];
        }
        assert!(extract_pure_const_body(&m_imp, cr).is_none());
    }

    #[test]
    fn eval_kernel_prim_maps_and_folds_all_str_ops() {
        use PrimOp as P;
        for o in [
            P::StrFromCodepoint,
            P::StrCharAt,
            P::StrSlice,
            P::StrByteAt,
            P::StrLen,
            P::StrByteLen,
            P::StrBytes,
            P::StrFromBytes,
        ] {
            assert!(super::map_zir_prim_to_kernel(o, &[]).is_some());
        }
    }
}
