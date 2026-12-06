//! Strictly iterative AST expression pattern matcher for `$A..$Z` metavariable
//! structural rewrites ([`crate::mix::rewrite`]).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};

pub(crate) fn match_expr_pattern(
    target_ast: &AstArena,
    target_root: ExprId,
    pat_ast: &AstArena,
    pat_root: ExprId,
    metavars: &FastHashMap<SymId, String>,
    interner: &Interner,
) -> Option<FastHashMap<String, ExprId>> {
    let mut bindings: FastHashMap<String, ExprId> = FastHashMap::default();
    let mut stack = vec![(target_root, pat_root)];

    while let Some((tid, pid)) = stack.pop() {
        let p_expr = pat_ast.expr(pid)?;
        if let Expr::Name(psym) = p_expr
            && let Some(raw_mv) = metavars.get(psym)
        {
            if let Some(&prev) = bindings.get(raw_mv) {
                if !exprs_structurally_equal(target_ast, prev, tid, interner) {
                    return None;
                }
            } else {
                bindings.insert(raw_mv.clone(), tid);
            }
            continue;
        }
        let t_expr = target_ast.expr(tid)?;
        if !step_match_pair(t_expr, p_expr, interner, &mut stack) {
            return None;
        }
    }
    Some(bindings)
}

fn step_match_pair(
    t_expr: &Expr,
    p_expr: &Expr,
    interner: &Interner,
    stack: &mut Vec<(ExprId, ExprId)>,
) -> bool {
    match (t_expr, p_expr) {
        (Expr::Int(a), Expr::Int(b))
        | (Expr::Rat(a), Expr::Rat(b))
        | (Expr::Float(a), Expr::Float(b))
        | (Expr::String(a), Expr::String(b))
        | (Expr::Name(a), Expr::Name(b))
        | (Expr::Atom(a), Expr::Atom(b)) => interner.resolve(*a) == interner.resolve(*b),
        (Expr::Bool(a), Expr::Bool(b)) => a == b,
        (Expr::This, Expr::This) => true,
        (Expr::OpFunc(a), Expr::OpFunc(b)) => a == b,
        (
            Expr::Unary {
                op: oa,
                operand: ea,
            },
            Expr::Unary {
                op: ob,
                operand: eb,
            },
        ) if oa == ob => {
            stack.push((*ea, *eb));
            true
        }
        (
            Expr::Binary {
                op: oa,
                lhs: la,
                rhs: ra,
            },
            Expr::Binary {
                op: ob,
                lhs: lb,
                rhs: rb,
            },
        ) if oa == ob => {
            stack.push((*ra, *rb));
            stack.push((*la, *lb));
            true
        }
        (
            Expr::Call {
                callee: ca,
                args: aa,
            },
            Expr::Call {
                callee: cb,
                args: ab,
            },
        ) => {
            match_call_args(aa, ab, stack) && {
                stack.push((*ca, *cb));
                true
            }
        }
        (
            Expr::MethodCall {
                receiver: ra,
                method: ma,
                args: aa,
            },
            Expr::MethodCall {
                receiver: rb,
                method: mb,
                args: ab,
            },
        ) if ma == mb => {
            match_call_args(aa, ab, stack) && {
                stack.push((*ra, *rb));
                true
            }
        }
        _ => match_compound_pair(t_expr, p_expr, stack),
    }
}

fn match_call_args(aa: &[CallArg], ab: &[CallArg], stack: &mut Vec<(ExprId, ExprId)>) -> bool {
    if aa.len() != ab.len() {
        return false;
    }
    for (x, y) in aa.iter().zip(ab.iter()).rev() {
        if x.label != y.label {
            return false;
        }
        match (x.value, y.value) {
            (Some(vx), Some(vy)) => stack.push((vx, vy)),
            (None, None) => {}
            _ => return false,
        }
    }
    true
}

fn match_compound_pair(t_expr: &Expr, p_expr: &Expr, stack: &mut Vec<(ExprId, ExprId)>) -> bool {
    match (t_expr, p_expr) {
        (
            Expr::Field {
                receiver: ra,
                field: fa,
            },
            Expr::Field {
                receiver: rb,
                field: fb,
            },
        ) if fa == fb => {
            stack.push((*ra, *rb));
            true
        }
        (
            Expr::Index {
                receiver: ra,
                index: ia,
            },
            Expr::Index {
                receiver: rb,
                index: ib,
            },
        ) => {
            stack.push((*ia, *ib));
            stack.push((*ra, *rb));
            true
        }
        (Expr::Tuple(aa), Expr::Tuple(ab)) | (Expr::Array(aa), Expr::Array(ab))
            if aa.len() == ab.len() =>
        {
            for (&x, &y) in aa.iter().zip(ab.iter()).rev() {
                stack.push((x, y));
            }
            true
        }
        (
            Expr::If {
                cond: ca,
                then_branch: ta,
                else_branch: ea,
            },
            Expr::If {
                cond: cb,
                then_branch: tb,
                else_branch: eb,
            },
        ) => {
            match_opt_expr(*ea, *eb, stack) && {
                stack.push((*ta, *tb));
                stack.push((*ca, *cb));
                true
            }
        }
        (
            Expr::Block {
                stmts: sa,
                tail: ta,
            },
            Expr::Block {
                stmts: sb,
                tail: tb,
            },
        ) if sa.is_empty() && sb.is_empty() => match_opt_expr(*ta, *tb, stack),
        _ => false,
    }
}

fn match_opt_expr(a: Option<ExprId>, b: Option<ExprId>, stack: &mut Vec<(ExprId, ExprId)>) -> bool {
    match (a, b) {
        (Some(xa), Some(xb)) => {
            stack.push((xa, xb));
            true
        }
        (None, None) => true,
        _ => false,
    }
}

fn exprs_structurally_equal(arena: &AstArena, a: ExprId, b: ExprId, interner: &Interner) -> bool {
    let empty: FastHashMap<SymId, String> = FastHashMap::default();
    match_expr_pattern(arena, a, arena, b, &empty, interner).is_some()
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, ParamSpec, PortOp,
        PrimOp, RegionId, RegionKind, ValueId, ZirType,
    };

    use crate::StageLimits;
    use crate::mix::eval_zir::eval_zir_func_metered;
    use crate::mix::local_hash::hash_specialized_body;

    fn mk_reg(b: &mut ModuleBuilder, kind: RegionKind, ps: &[ParamSpec]) -> RegionId {
        let r = b.create_region(kind, ps);
        assert!(r.is_ok());
        r.unwrap_or((RegionId(0), Vec::new())).0
    }

    #[test]
    fn local_hash_covers_all_node_kinds_in_lib_instantiation() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let ps = [ParamSpec::new(int_f.clone())];
        let (err_s, port_s) = (interner.intern("err"), interner.intern("p"));

        let mut b = ModuleBuilder::new();
        let ro = b.begin_function(interner.intern("other"), &ps, false, sp);
        let rf = b.begin_function(interner.intern("all_kinds"), &ps, true, sp);
        assert!(ro.is_ok() && rf.is_ok());
        let (ofid, orid, _) = ro.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (fid, rid, _) = rf.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let rop = b.emit_load_param(orid, 0, int_f.clone(), sp);
        let rp = b.emit_load_param(rid, 0, int_f.clone(), sp);
        let rc = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp);
        let rpb = b.emit_const(
            rid,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        );
        assert!(rop.is_ok() && rp.is_ok() && rc.is_ok() && rpb.is_ok());
        let ov = rop.unwrap_or((NodeId(0), ValueId(0))).1;
        assert!(b.set_region_results(orid, &[ov]).is_ok());
        let pv = rp.unwrap_or((NodeId(0), ValueId(0))).1;
        let cv = rc.unwrap_or((NodeId(0), ValueId(0))).1;
        let bv = rpb.unwrap_or((NodeId(0), ValueId(0))).1;
        let radd = b.emit_prim(rid, PrimOp::Add, &[pv, cv], int_f.clone(), sp);
        assert!(radd.is_ok());
        let av = radd.unwrap_or((NodeId(0), ValueId(0))).1;
        for target in [
            ApplyTarget::Direct(fid),
            ApplyTarget::Direct(ofid),
            ApplyTarget::Indirect,
        ] {
            let r = b.emit_apply(rid, target, &[av], std::slice::from_ref(&int_f), sp);
            assert!(r.is_ok());
        }
        let br = mk_reg(&mut b, RegionKind::GammaBranch, &[]);
        let tb = mk_reg(&mut b, RegionKind::ThetaBody, &ps);
        let lb = mk_reg(&mut b, RegionKind::Lambda, &ps);
        let eb = mk_reg(&mut b, RegionKind::ElseBody, &[]);
        let eh = mk_reg(&mut b, RegionKind::ElseHandler, &ps);
        let arm = ElseArm {
            atom: err_s,
            handler: eh,
        };
        let outs = [int_f];
        assert!(b.emit_gamma(rid, bv, &[], &[br, br], &outs, sp).is_ok());
        assert!(b.emit_theta(rid, tb, &[av], &outs, sp).is_ok());
        assert!(
            b.emit_lambda(rid, lb, 1, 1, &[], outs[0].clone(), sp)
                .is_ok()
        );
        assert!(
            b.emit_else_handle(rid, eb, &[arm], Some(eh), &[], &outs, sp)
                .is_ok()
        );
        assert!(
            b.emit_else_handle(rid, eb, &[arm], None, &[], &outs, sp)
                .is_ok()
        );
        assert!(
            b.emit_port_call(rid, port_s, PortOp::Read, &[av], &outs, sp)
                .is_ok()
        );
        assert!(b.emit_return(rid, &[av], sp).is_ok());
        assert!(b.set_region_results(rid, &[av]).is_ok());
        let m = b.finish();
        let h = hash_specialized_body(&m, fid, rid, zed_hash::Digest::ZERO, &[0], &interner);
        assert_ne!(h.0, zed_hash::Digest::ZERO);
    }

    #[test]
    fn eval_zir_covers_theta_apply_return_in_lib_instantiation() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);

        let mut b = ModuleBuilder::new();
        let rh = b.begin_function(
            interner.intern("inc"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        );
        assert!(rh.is_ok());
        let (hfid, hrid, _) = rh.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let rhp = b.emit_load_param(hrid, 0, int_f.clone(), sp);
        let rh1 = b.emit_const(hrid, ConstVal::Int(Int::from(1)), int_f.clone(), sp);
        assert!(rhp.is_ok() && rh1.is_ok());
        let (_, hp) = rhp.unwrap_or((NodeId(0), ValueId(0)));
        let (_, h1) = rh1.unwrap_or((NodeId(0), ValueId(0)));
        let rhs = b.emit_prim(hrid, PrimOp::Add, &[hp, h1], int_f.clone(), sp);
        assert!(rhs.is_ok());
        let (_, hs) = rhs.unwrap_or((NodeId(0), ValueId(0)));
        assert!(b.emit_return(hrid, &[hs], sp).is_ok());
        assert!(b.set_region_results(hrid, &[hs]).is_ok());

        let rm = b.begin_function(interner.intern("main"), &[], true, sp);
        let rtb = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())]);
        assert!(rm.is_ok() && rtb.is_ok());
        let (mfid, mrid, _) = rm.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (tb, _) = rtb.unwrap_or((RegionId(0), Vec::new()));
        let rti = b.emit_load_param(tb, 0, int_f.clone(), sp);
        let rtl = b.emit_const(tb, ConstVal::Int(Int::from(2)), int_f.clone(), sp);
        assert!(rti.is_ok() && rtl.is_ok());
        let (_, ti) = rti.unwrap_or((NodeId(0), ValueId(0)));
        let (_, tl) = rtl.unwrap_or((NodeId(0), ValueId(0)));
        let rtn = b.emit_apply(
            tb,
            ApplyTarget::Direct(hfid),
            &[ti],
            std::slice::from_ref(&int_f),
            sp,
        );
        assert!(rtn.is_ok());
        let (_, tn) = rtn.unwrap_or((NodeId(0), Vec::new()));
        let rtc = b.emit_prim(tb, PrimOp::Lt, &[tn[0], tl], bool_f, sp);
        assert!(rtc.is_ok());
        let (_, tc) = rtc.unwrap_or((NodeId(0), ValueId(0)));
        assert!(b.set_region_results(tb, &[tc, tn[0]]).is_ok());

        let rz0 = b.emit_const(mrid, ConstVal::Int(Int::from(0)), int_f.clone(), sp);
        assert!(rz0.is_ok());
        let (_, z0) = rz0.unwrap_or((NodeId(0), ValueId(0)));
        let rto = b.emit_theta(mrid, tb, &[z0], &[int_f], sp);
        assert!(rto.is_ok());
        let (_, to) = rto.unwrap_or((NodeId(0), Vec::new()));
        assert!(b.set_region_results(mrid, &to).is_ok());
        let m = b.finish();
        assert_eq!(
            eval_zir_func_metered(&m, mfid, &[], &mut interner, StageLimits::default()),
            Ok(ConstVal::Int(Int::from(2)))
        );
    }

    #[test]
    fn eval_zir_covers_else_caught_and_normal_in_lib_instantiation() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let err_s = interner.intern("boom");
        let atom_f = EdgeFact::typed(ZirType::Atom(Some(err_s)));

        let mut b = ModuleBuilder::new();
        let rm = b.begin_function(interner.intern("el"), &[], true, sp);
        let reb1 = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())]);
        let reh1 = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(atom_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
        );
        let reb2 = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())]);
        assert!(rm.is_ok() && reb1.is_ok() && reh1.is_ok() && reb2.is_ok());
        let (mfid, mrid, _) = rm.unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (eb1, _) = reb1.unwrap_or((RegionId(0), Vec::new()));
        let (eh1, _) = reh1.unwrap_or((RegionId(0), Vec::new()));
        let (eb2, _) = reb2.unwrap_or((RegionId(0), Vec::new()));
        let rz = b.emit_const(mrid, ConstVal::Int(Int::from(9)), int_f.clone(), sp);
        let ra = b.emit_const(eb1, ConstVal::Atom(err_s), atom_f, sp);
        let rhf = b.emit_load_param(eh1, 1, int_f.clone(), sp);
        let rb2 = b.emit_load_param(eb2, 0, int_f.clone(), sp);
        assert!(rz.is_ok() && ra.is_ok() && rhf.is_ok() && rb2.is_ok());
        let (_, z9) = rz.unwrap_or((NodeId(0), ValueId(0)));
        assert!(
            b.set_region_results(eb1, &[ra.unwrap_or((NodeId(0), ValueId(0))).1])
                .is_ok()
        );
        assert!(
            b.set_region_results(eh1, &[rhf.unwrap_or((NodeId(0), ValueId(0))).1])
                .is_ok()
        );
        assert!(
            b.set_region_results(eb2, &[rb2.unwrap_or((NodeId(0), ValueId(0))).1])
                .is_ok()
        );
        let arm = ElseArm {
            atom: err_s,
            handler: eh1,
        };
        let re1 = b.emit_else_handle(
            mrid,
            eb1,
            &[arm],
            None,
            &[z9],
            std::slice::from_ref(&int_f),
            sp,
        );
        assert!(re1.is_ok());
        let (_, e1) = re1.unwrap_or((NodeId(0), Vec::new()));
        let re2 = b.emit_else_handle(mrid, eb2, &[arm], None, &e1, &[int_f], sp);
        assert!(re2.is_ok());
        let (_, e2) = re2.unwrap_or((NodeId(0), Vec::new()));
        assert!(b.set_region_results(mrid, &e2).is_ok());
        let m = b.finish();
        assert_eq!(
            eval_zir_func_metered(&m, mfid, &[], &mut interner, StageLimits::default()),
            Ok(ConstVal::Int(Int::from(9)))
        );
    }
}
