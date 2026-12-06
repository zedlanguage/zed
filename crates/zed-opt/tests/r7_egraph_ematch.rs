//! Unit and adversarial verification suite for `zed_opt::egraph` bytecode
//! e-matching, algebraic/proof-enabled rewrite rules, static weak
//! term-acyclicity admission, `@cryptosafe` protection, and backoff saturation
//! (`R7-02a/ematch-rules`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::egraph::{
    BackoffScheduler, ConstPat, EAcOp, EBinOp, EGraph, EGraphLimits, EGraphRewriteRule, ENode,
    EPat, EPatBuilder, EPatNode, EUnaryOp, EmatchConfig, EmatchError, EmatchInst, EmatchProgram,
    MergeReason, PatId, PatVar, ProofLawFlag, ProofLawSet, RewriteSafety, RuleAdmissionError,
    RuleGuard, SaturationError, SaturationStopReason, SchedulerConfig, check_weak_term_acyclicity,
    distributive_rule, run_ematch, standard_algebraic_rules,
};

type TestRes = Result<(), Box<dyn Error>>;

fn make_safe(id: u32, lhs: EPat, rhs: EPat) -> Result<EGraphRewriteRule, EmatchError> {
    make_rule(
        id,
        "r",
        lhs,
        rhs,
        RewriteSafety::SecretSafe,
        RuleGuard::Always,
    )
}

fn pat_op_var(tag: u32, var: u32) -> Result<EPat, EmatchError> {
    pat_op_chain(&[tag], var)
}

fn pat_unary_chain(ops: &[EUnaryOp], var: u32) -> Result<EPat, EmatchError> {
    let mut b = EPatBuilder::new();
    let mut cur = b.var(var);
    for &op in ops.iter().rev() {
        cur = b.unary(op, cur);
    }
    b.finish(cur)
}

fn pat_op_chain(tags: &[u32], var: u32) -> Result<EPat, EmatchError> {
    let mut b = EPatBuilder::new();
    let mut cur = b.var(var);
    for &tag in tags.iter().rev() {
        cur = b.op(tag, vec![cur]);
    }
    b.finish(cur)
}

fn pat_op_zero(tag: u32) -> Result<EPat, EmatchError> {
    let mut b = EPatBuilder::new();
    let z = b.const_int(Int::zero());
    let r = b.op(tag, vec![z]);
    b.finish(r)
}

fn pat_var(var: u32) -> Result<EPat, EmatchError> {
    let mut b = EPatBuilder::new();
    let v = b.var(var);
    b.finish(v)
}

fn make_rule(
    id: u32,
    name: &str,
    lhs: EPat,
    rhs: EPat,
    safety: RewriteSafety,
    guard: RuleGuard,
) -> Result<EGraphRewriteRule, EmatchError> {
    EGraphRewriteRule::new(id, name, lhs, rhs, safety, guard, None)
}

#[test]
fn pattern_validation_compilation_and_all_vm_instructions() -> TestRes {
    // Handle Id + Display coverage.
    assert_eq!(PatId::from_u32(4).to_u32(), 4);
    assert_eq!(PatVar::from_u32(2).to_u32(), 2);
    assert_eq!(format!("{}", PatId(4)), "pat4");
    assert_eq!(format!("{}", PatVar(2)), "?v2");

    // Validation refusals: empty, too large, invalid root/child, self/mutual cycles, unbound RHS var.
    assert_eq!(
        EPat::from_nodes(vec![], PatId(0)),
        Err(EmatchError::EmptyPattern)
    );
    let oversized = vec![EPatNode::Var(PatVar(0)); 130];
    assert!(matches!(
        EPat::from_nodes(oversized, PatId(0)),
        Err(EmatchError::PatternTooLarge { len: 130, .. })
    ));
    assert!(matches!(
        EPat::from_nodes(vec![EPatNode::Var(PatVar(0))], PatId(3)),
        Err(EmatchError::InvalidPatId { id, .. }) if id == PatId(3)
    ));
    assert!(matches!(
        EPat::from_nodes(vec![EPatNode::Unary(EUnaryOp::Neg, PatId(5))], PatId(0)),
        Err(EmatchError::InvalidPatId { id, .. }) if id == PatId(5)
    ));
    assert!(matches!(
        EPat::from_nodes(vec![EPatNode::Unary(EUnaryOp::Neg, PatId(0))], PatId(0)),
        Err(EmatchError::CyclicPattern { id }) if id == PatId(0)
    ));
    assert!(matches!(
        EPat::from_nodes(
            vec![
                EPatNode::Unary(EUnaryOp::Neg, PatId(1)),
                EPatNode::Unary(EUnaryOp::Abs, PatId(0)),
            ],
            PatId(0)
        ),
        Err(EmatchError::CyclicPattern { .. })
    ));
    // Diamond-DAG DoS refusal: 11 arena nodes with unfolded tree size 2047 > 128.
    let mut diamond = vec![EPatNode::Var(PatVar(0))];
    for i in 0..10u32 {
        diamond.push(EPatNode::Binary(EBinOp::Sub, PatId(i), PatId(i)));
    }
    assert!(matches!(
        EPat::from_nodes(diamond, PatId(10)),
        Err(EmatchError::PatternTooLarge { .. })
    ));

    let mut b_lhs = EPatBuilder::new();
    let lv0 = b_lhs.var(0);
    let (p_lhs, p_rhs) = (b_lhs.finish(lv0)?, pat_var(1)?);
    assert_eq!(
        p_rhs.validate_rhs_vars(&p_lhs),
        Err(EmatchError::UnboundRhsVar { var: PatVar(1) })
    );

    // Config validation refusals.
    let bad_em = |f: fn(&mut EmatchConfig), field: &'static str| {
        let mut c = EmatchConfig::default();
        f(&mut c);
        assert_eq!(c.validate(), Err(EmatchError::InvalidLimit { field }));
    };
    bad_em(|c| c.max_matches_per_rule = 0, "max_matches_per_rule");
    bad_em(|c| c.max_vm_steps = 0, "max_vm_steps");
    let bad_sc = |f: fn(&mut SchedulerConfig), field: &'static str| {
        let mut c = SchedulerConfig::default();
        f(&mut c);
        assert_eq!(
            BackoffScheduler::new(c).err(),
            Some(EmatchError::InvalidLimit { field })
        );
    };
    bad_sc(|c| c.max_iterations = 0, "max_iterations");
    bad_sc(|c| c.max_total_merges = 0, "max_total_merges");
    bad_sc(|c| c.default_match_limit = 0, "default_match_limit");
    bad_sc(|c| c.default_ban_length = 0, "default_ban_length");
    bad_sc(|c| c.max_ban_length = 0, "max_ban_length");
    bad_sc(|c| c.max_vm_steps = 0, "max_vm_steps");

    // Build an e-graph exercising every ENode & EPatNode variant.
    let mut eg = EGraph::new();
    let (v0, v1) = (eg.add(ENode::Var(0))?, eg.add(ENode::Var(1))?);
    let c_int = eg.add(ENode::ConstInt(Int::from(7)))?;
    let c_rat = eg.add(ENode::ConstRat(Rat::new(Int::from(3), Int::from(4))?))?;
    let c_f64 = eg.add(ENode::ConstF64(CanonF64::new(1.5)))?;
    let c_f32 = eg.add(ENode::ConstF32(CanonF32::new(0.25)))?;
    let c_bool = eg.add(ENode::ConstBool(true))?;
    let sub_same = eg.add(ENode::Binary(EBinOp::Sub, v0, v0))?;
    let _sub_diff = eg.add(ENode::Binary(EBinOp::Sub, v0, v1))?;
    let sel_same = eg.add(ENode::CtSelect {
        cond: c_bool,
        then_val: v0,
        else_val: v0,
    })?;
    let op_node = eg.add(ENode::Op {
        tag: 42,
        args: vec![c_rat, c_f64, c_f32],
    })?;
    let ac0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![]))?;
    let ac5 = eg.add(ENode::AcMulti(EAcOp::Add, vec![v0, v0, v1, c_int, v1]))?;

    // Wildcard root pattern `?v0` matches all classes and obeys `max_matches_per_rule` & `max_vm_steps`.
    let (dc, prog_any) = (EmatchConfig::default(), EmatchProgram::compile(&p_lhs)?);
    assert_eq!(
        (prog_any.num_regs(), prog_any.vars()),
        (1, &[PatVar(0)][..])
    );
    assert_eq!(prog_any.instructions(), &[EmatchInst::BindRoot]);
    assert_eq!(run_ematch(&eg, &prog_any, dc)?.len(), eg.num_classes());
    let c2 = EmatchConfig {
        max_matches_per_rule: 2,
        max_vm_steps: 100,
    };
    assert_eq!(run_ematch(&eg, &prog_any, c2)?.len(), 2);
    let c1 = EmatchConfig {
        max_matches_per_rule: 100,
        max_vm_steps: 1,
    };
    assert!(run_ematch(&eg, &prog_any, c1)?.len() <= 1);

    // Non-linear repeated variable `?v0 - ?v0` matches `sub_same` ONLY.
    let mut pb = EPatBuilder::new();
    let x = pb.var(0);
    let r = pb.binary(EBinOp::Sub, x, x);
    let prog_sub = EmatchProgram::compile(&pb.finish(r)?)?;
    assert!(
        prog_sub
            .instructions()
            .iter()
            .any(|i| matches!(i, EmatchInst::CheckEq { .. }))
    );
    let sub_hits = run_ematch(&eg, &prog_sub, dc)?;
    assert_eq!(
        (
            sub_hits.len(),
            sub_hits[0].root,
            sub_hits[0].subst.as_slice()
        ),
        (1, sub_same, &[v0][..])
    );

    // Match Op with ConstRat, ConstF64, ConstF32 children + MatchCtSelect + ConstBool.
    let mut ob = EPatBuilder::new();
    let pr = ob.const_rat(Rat::new(Int::from(3), Int::from(4))?);
    let (pf64, pf32) = (
        ob.const_f64(CanonF64::new(1.5)),
        ob.const_f32(CanonF32::new(0.25)),
    );
    let oroot = ob.op(42, vec![pr, pf64, pf32]);
    let prog_op = EmatchProgram::compile(&ob.finish(oroot)?)?;
    assert!(prog_op.instructions().iter().any(|i| {
        matches!(
            i,
            EmatchInst::MatchConst {
                expected: ConstPat::Rat(_),
                ..
            }
        )
    }));
    let op_hits = run_ematch(&eg, &prog_op, dc)?;
    assert_eq!((op_hits.len(), op_hits[0].root), (1, op_node));

    let mut sb = EPatBuilder::new();
    let (sc, sx) = (sb.const_bool(true), sb.var(0));
    let sroot = sb.ct_select(sc, sx, sx);
    let sel_hits = run_ematch(&eg, &EmatchProgram::compile(&sb.finish(sroot)?)?, dc)?;
    assert_eq!((sel_hits.len(), sel_hits[0].root), (1, sel_same));

    // Match 0-ary and 5-ary (> MAX_AC_PERM_ARITY) AcMulti nodes linearly without factorial blowup.
    let mut a0b = EPatBuilder::new();
    let a0r = a0b.ac_multi(EAcOp::Add, vec![]);
    assert_eq!(
        run_ematch(&eg, &EmatchProgram::compile(&a0b.finish(a0r)?)?, dc)?[0].root,
        ac0
    );

    let mut a5b = EPatBuilder::new();
    let p_vars: Vec<PatId> = (0..5).map(|i| a5b.var(i)).collect();
    let a5r = a5b.ac_multi(EAcOp::Add, p_vars);
    let a5_hits = run_ematch(&eg, &EmatchProgram::compile(&a5b.finish(a5r)?)?, dc)?;
    assert_eq!((a5_hits.len(), a5_hits[0].root), (1, ac5));

    // ConstInt root pattern also exercises RootFilter::ConstInt and non-matching consts.
    let (mut cb, mut cb_miss) = (EPatBuilder::new(), EPatBuilder::new());
    let (ci, ci_m) = (
        cb.const_int(Int::from(7)),
        cb_miss.const_int(Int::from(999)),
    );
    assert_eq!(
        run_ematch(&eg, &EmatchProgram::compile(&cb.finish(ci)?)?, dc)?[0].root,
        c_int
    );
    assert!(run_ematch(&eg, &EmatchProgram::compile(&cb_miss.finish(ci_m)?)?, dc)?.is_empty());
    Ok(())
}

#[test]
fn algebraic_saturation_converges_spellings_and_records_proof_paths() -> TestRes {
    let rules = standard_algebraic_rules();
    let acyc = check_weak_term_acyclicity(&rules)?;
    assert_eq!(acyc.special_edges, 0);

    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let y = eg.add(ENode::Var(1))?;
    let z = eg.add(ENode::Var(2))?;
    let c = eg.add(ENode::Var(3))?;
    let b = eg.add(ENode::Var(4))?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let one = eg.add(ENode::ConstInt(Int::one()))?;
    let two = eg.add(ENode::ConstInt(Int::from(2)))?;
    let five = eg.add(ENode::ConstInt(Int::from(5)))?;
    let three = eg.add(ENode::ConstInt(Int::from(3)))?;
    let t_lit = eg.add(ENode::ConstBool(true))?;
    let f_lit = eg.add(ENode::ConstBool(false))?;

    // Multiple spellings of `x`:
    let neg1 = eg.add(ENode::Unary(EUnaryOp::Neg, x))?;
    let neg2 = eg.add(ENode::Unary(EUnaryOp::Neg, neg1))?;
    let spell_add0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![neg2, zero]))?;
    let spell_mul1 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, one]))?;
    let spell_sel = eg.add(ENode::CtSelect {
        cond: c,
        then_val: x,
        else_val: x,
    })?;
    let and_xx = eg.add(ENode::AcMulti(EAcOp::BitAnd, vec![x, x]))?;
    let spell_bit = eg.add(ENode::AcMulti(EAcOp::BitOr, vec![and_xx, and_xx]))?;
    let sub_yy = eg.add(ENode::Binary(EBinOp::Sub, y, y))?;
    let spell_sub = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, sub_yy]))?;

    // Factoring & doubling & unary/bitwise/select identities:
    let xy = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, y]))?;
    let xz = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, z]))?;
    let expanded = eg.add(ENode::AcMulti(EAcOp::Add, vec![xy, xz]))?;
    let yz = eg.add(ENode::AcMulti(EAcOp::Add, vec![z, y]))?;
    let factored = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, yz]))?;

    let abs1 = eg.add(ENode::Unary(EUnaryOp::Abs, x))?;
    let abs2 = eg.add(ENode::Unary(EUnaryOp::Abs, abs1))?;
    let not1 = eg.add(ENode::Unary(EUnaryOp::Not, b))?;
    let not2 = eg.add(ENode::Unary(EUnaryOp::Not, not1))?;
    let xor_xx = eg.add(ENode::AcMulti(EAcOp::BitXor, vec![x, x]))?;
    let add_xx = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, x]))?;
    let mul_2x = eg.add(ENode::AcMulti(EAcOp::Mul, vec![two, x]))?;
    let sel_t = eg.add(ENode::CtSelect {
        cond: t_lit,
        then_val: x,
        else_val: y,
    })?;
    let sel_f = eg.add(ENode::CtSelect {
        cond: f_lit,
        then_val: x,
        else_val: y,
    })?;
    let and_f = eg.add(ENode::AcMulti(EAcOp::And, vec![b, f_lit]))?;
    let mul_0 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, zero]))?;

    // Exact constant folding & n-ary AC reduction (arity >= 3):
    let cf_neg = eg.add(ENode::Unary(EUnaryOp::Neg, five))?;
    let cf_abs = eg.add(ENode::Unary(EUnaryOp::Abs, cf_neg))?;
    let cf_not = eg.add(ENode::Unary(EUnaryOp::Not, t_lit))?;
    let cf_sub = eg.add(ENode::Binary(EBinOp::Sub, five, three))?;
    let cf_add = eg.add(ENode::AcMulti(EAcOp::Add, vec![two, three, five]))?;
    let cf_mul = eg.add(ENode::AcMulti(EAcOp::Mul, vec![two, three, five]))?;
    let cf_and = eg.add(ENode::AcMulti(EAcOp::And, vec![t_lit, f_lit]))?;
    let cf_or = eg.add(ENode::AcMulti(EAcOp::Or, vec![f_lit, t_lit]))?;
    let nary_add0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, y, zero]))?;
    let nary_add_one = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, zero, zero]))?;
    let nary_mul1 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, y, one]))?;
    let nary_mul_one = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, one, one]))?;
    let nary_mul0 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![x, y, zero]))?;
    let nary_and = eg.add(ENode::AcMulti(EAcOp::BitAnd, vec![x, x, y]))?;
    let nary_and_one = eg.add(ENode::AcMulti(EAcOp::BitAnd, vec![x, x, x]))?;
    let nary_bool_and = eg.add(ENode::AcMulti(EAcOp::And, vec![b, c, f_lit]))?;
    let nary_bool_and_t = eg.add(ENode::AcMulti(EAcOp::And, vec![b, c, t_lit]))?;
    let nary_bool_or = eg.add(ENode::AcMulti(EAcOp::Or, vec![b, c, t_lit]))?;
    let nary_bool_or_f = eg.add(ENode::AcMulti(EAcOp::Or, vec![b, c, f_lit]))?;
    let nary_or_dedup = eg.add(ENode::AcMulti(EAcOp::Or, vec![b, b, c]))?;
    let nary_xor = eg.add(ENode::AcMulti(EAcOp::BitXor, vec![x, y, z]))?;

    let sched = BackoffScheduler::new(SchedulerConfig {
        check_acyclicity: true,
        ..SchedulerConfig::default()
    })?;
    let report = sched.saturate(&mut eg, &rules)?;
    assert_eq!(report.stop_reason, Some(SaturationStopReason::Saturated));
    assert!(report.rule_merges > 0 && eg.is_clean());

    let exp_add_xy = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, y]))?;
    let exp_and_xy = eg.add(ENode::AcMulti(EAcOp::BitAnd, vec![x, y]))?;
    let exp_and_bc = eg.add(ENode::AcMulti(EAcOp::And, vec![b, c]))?;
    let exp_or_bc = eg.add(ENode::AcMulti(EAcOp::Or, vec![b, c]))?;
    assert!(eg.equiv(spell_add0, x)? && eg.equiv(spell_mul1, x)? && eg.equiv(spell_sel, x)?);
    assert!(eg.equiv(spell_bit, x)? && eg.equiv(spell_sub, x)? && eg.equiv(sel_t, x)?);
    assert!(eg.equiv(nary_add_one, x)? && eg.equiv(nary_mul_one, x)? && eg.equiv(nary_and_one, x)?);
    assert!(eg.equiv(expanded, factored)? && eg.equiv(abs2, abs1)? && eg.equiv(not2, b)?);
    assert!(eg.equiv(xor_xx, zero)? && eg.equiv(add_xx, mul_2x)? && eg.equiv(sel_f, y)?);
    assert!(eg.equiv(and_f, f_lit)? && eg.equiv(mul_0, zero)? && eg.equiv(cf_abs, five)?);
    assert!(eg.equiv(cf_not, f_lit)? && eg.equiv(cf_sub, two)? && eg.equiv(cf_and, f_lit)?);
    assert!(
        eg.equiv(cf_or, t_lit)? && eg.equiv(nary_add0, exp_add_xy)? && eg.equiv(nary_mul1, xy)?
    );
    assert!(eg.equiv(nary_mul0, zero)? && eg.equiv(nary_and, exp_and_xy)?);
    assert!(eg.equiv(nary_bool_and, f_lit)? && eg.equiv(nary_bool_and_t, exp_and_bc)?);
    assert!(eg.equiv(nary_bool_or, t_lit)? && eg.equiv(nary_bool_or_f, exp_or_bc)?);
    assert!(eg.equiv(nary_or_dedup, exp_or_bc)? && !eg.equiv(nary_xor, zero)?);
    assert_eq!(
        eg.class_const(cf_add)?,
        zed_opt::egraph::ConstLattice::Int(Int::from(10))
    );
    assert_eq!(
        eg.class_const(cf_mul)?,
        zed_opt::egraph::ConstLattice::Int(Int::from(30))
    );

    // Proof forest records explicit rule provenance along multi-step explanation paths.
    let path = eg
        .explain_classes(spell_add0, x)?
        .ok_or("expected proof path from neg(neg(x)) + 0 to x")?;
    assert!(!path.is_empty());
    assert!(path.iter().any(|s| {
        eg.proof_edge(s.edge_id)
            .is_some_and(|e| matches!(e.reason, MergeReason::Explicit { .. }))
    }));

    // P1-1 regression: n-ary AC reductions obey config.active_flags (disabled under EMPTY).
    let mut gated = EGraph::new();
    let (gx, gy, gz, g0, gf, gt) = (
        gated.add(ENode::Var(0))?,
        gated.add(ENode::Var(1))?,
        gated.add(ENode::Var(2))?,
        gated.add(ENode::ConstInt(Int::zero()))?,
        gated.add(ENode::ConstBool(false))?,
        gated.add(ENode::ConstBool(true))?,
    );
    let _ = gated.add(ENode::AcMulti(EAcOp::Add, vec![gx, gy, g0]))?;
    let _ = gated.add(ENode::AcMulti(EAcOp::Mul, vec![gx, gy, g0]))?;
    let _ = gated.add(ENode::AcMulti(EAcOp::And, vec![gx, gz, gf]))?;
    let _ = gated.add(ENode::AcMulti(EAcOp::Or, vec![gx, gz, gt]))?;
    let _ = gated.add(ENode::AcMulti(EAcOp::BitAnd, vec![gx, gx, gy]))?;
    let gated_rep = BackoffScheduler::new(SchedulerConfig {
        active_flags: ProofLawSet::EMPTY,
        enable_const_fold: false,
        ..SchedulerConfig::default()
    })?
    .saturate(&mut gated, &rules)?;
    assert_eq!(gated_rep.total_merges, 0);
    Ok(())
}

#[test]
fn strict_ieee_float_isolation_vs_explicit_approx_or_reals() -> TestRes {
    assert!(!ProofLawSet::EMPTY.contains(ProofLawFlag::ApproxOrReals));
    assert!(ProofLawSet::ALL.contains(ProofLawFlag::ApproxOrReals));
    assert!(
        !ProofLawSet::ALL
            .without(ProofLawFlag::ApproxOrReals)
            .contains(ProofLawFlag::ApproxOrReals)
    );

    let rules = standard_algebraic_rules();
    let build_float_graph =
        || -> Result<(EGraph, [zed_opt::egraph::EClassId; 7]), Box<dyn Error>> {
            let mut eg = EGraph::new();
            let f0 = eg.add(ENode::ConstF64(CanonF64::new(0.0)))?;
            let f1 = eg.add(ENode::ConstF64(CanonF64::new(1.0)))?;
            let fx = eg.add(ENode::ConstF64(CanonF64::new(2.5)))?;
            let f_add = eg.add(ENode::AcMulti(EAcOp::Add, vec![fx, f0]))?;
            let f_mul = eg.add(ENode::AcMulti(EAcOp::Mul, vec![fx, f1]))?;
            let f_sub = eg.add(ENode::Binary(EBinOp::Sub, fx, fx))?;
            let ix = eg.add(ENode::Var(0))?;
            let i_sub = eg.add(ENode::Binary(EBinOp::Sub, ix, ix))?;
            Ok((eg, [f0, fx, f_add, f_mul, f_sub, i_sub, ix]))
        };

    // Strict default (no ApproxOrReals): float rewrites suppressed, exact integer sub_self active.
    let (mut eg_strict, [f0, fx, f_add, f_mul, f_sub, i_sub, _]) = build_float_graph()?;
    let strict_sched = BackoffScheduler::default();
    let rep_strict = strict_sched.saturate(&mut eg_strict, &rules)?;
    assert_eq!(
        rep_strict.stop_reason,
        Some(SaturationStopReason::Saturated)
    );
    assert!(!eg_strict.equiv(f_add, fx)?);
    assert!(!eg_strict.equiv(f_mul, fx)?);
    assert!(!eg_strict.equiv(f_sub, f0)?);
    let zero_i = eg_strict.add(ENode::ConstInt(Int::zero()))?;
    assert!(eg_strict.equiv(i_sub, zero_i)?);

    // Explicit ApproxOrReals opt-in: float identities fire cleanly without merging Int and F64.
    let (mut eg_approx, [f0a, fxa, f_adda, f_mula, f_suba, i_suba, _]) = build_float_graph()?;
    let approx_sched = BackoffScheduler::new(SchedulerConfig {
        active_flags: ProofLawSet::EXACT_DEFAULT.with(ProofLawFlag::ApproxOrReals),
        ..SchedulerConfig::default()
    })?;
    let rep_approx = approx_sched.saturate(&mut eg_approx, &rules)?;
    assert_eq!(
        rep_approx.stop_reason,
        Some(SaturationStopReason::Saturated)
    );
    assert!(eg_approx.equiv(f_adda, fxa)?);
    assert!(eg_approx.equiv(f_mula, fxa)?);
    assert!(eg_approx.equiv(f_suba, f0a)?);
    let zero_ia = eg_approx.add(ENode::ConstInt(Int::zero()))?;
    assert!(eg_approx.equiv(i_suba, zero_ia)? && !eg_approx.equiv(i_suba, f0a)?);

    // ConstLattice::Conflict with ConstF64 members still taints parents & blocks NonFloatClass rules.
    let mut eg_conf = EGraph::new();
    let (fa, fb) = (
        eg_conf.add(ENode::ConstF64(CanonF64::new(1.0)))?,
        eg_conf.add(ENode::ConstF64(CanonF64::new(2.0)))?,
    );
    let iz = eg_conf.add(ENode::ConstInt(Int::zero()))?;
    let _ = eg_conf.union(fa, fb, MergeReason::Congruence)?;
    eg_conf.rebuild()?;
    let conf_add = eg_conf.add(ENode::AcMulti(EAcOp::Add, vec![fa, iz]))?;
    let _ = BackoffScheduler::default().saturate(&mut eg_conf, &rules)?;
    assert!(!eg_conf.equiv(conf_add, fa)?);

    // P0-3a regression: mid-iteration compound float RHS propagates taint upward immediately.
    let mut r_flt_b = EPatBuilder::new();
    let rf1 = r_flt_b.const_f64(CanonF64::new(1.0));
    let rf_neg = r_flt_b.unary(EUnaryOp::Neg, rf1);
    let mut mid_rules = vec![make_safe(0, pat_op_var(20, 0)?, r_flt_b.finish(rf_neg)?)?];
    mid_rules.extend(rules);
    let mut eg_mid = EGraph::new();
    let u = eg_mid.add(ENode::Var(0))?;
    let op20_u = eg_mid.add(ENode::Op {
        tag: 20,
        args: vec![u],
    })?;
    let n1 = eg_mid.add(ENode::Unary(EUnaryOp::Neg, op20_u))?;
    let nn = eg_mid.add(ENode::Unary(EUnaryOp::Neg, n1))?;
    let _ = BackoffScheduler::default().saturate(&mut eg_mid, &mid_rules)?;
    assert!(!eg_mid.equiv(nn, op20_u)?);
    Ok(())
}

#[test]
fn cryptosafe_secret_and_wipe_protection_during_saturation() -> TestRes {
    let mut rules = standard_algebraic_rules();
    // Add adversarial wipe-deleting & public-to-secret rules.
    let (w_lhs, w_rhs) = (pat_unary_chain(&[EUnaryOp::Wipe], 0)?, pat_var(0)?);
    let mut prb = EPatBuilder::new();
    let p_sec_lit = prb.const_int(Int::from(777));
    let (p_lhs, p_rhs) = (pat_op_var(99, 0)?, prb.finish(p_sec_lit)?);
    let (ss, po, ew) = (
        RewriteSafety::SecretSafe,
        RewriteSafety::PublicOnly,
        RewriteSafety::EliminatesWipe,
    );
    let (al, nw) = (RuleGuard::Always, RuleGuard::NoWipeInMatched);
    let r_ew = make_rule(200, "r0", w_lhs.clone(), w_rhs.clone(), ew, al)?;
    let r_nw = make_rule(201, "r1", w_lhs.clone(), w_rhs.clone(), ss, nw)?;
    assert!(!r_ew.is_permitted(ProofLawSet::ALL, false, false, true, false));
    assert!(r_ew.is_permitted(ProofLawSet::ALL, false, false, false, false));
    assert!(!r_nw.is_permitted(ProofLawSet::ALL, false, false, true, false));
    assert!(r_nw.is_permitted(ProofLawSet::ALL, false, false, false, false));
    rules.push(r_ew);
    rules.push(r_nw);
    rules.push(make_rule(202, "r2", p_lhs, p_rhs, po, al)?);
    rules.push(make_rule(203, "r3", w_lhs, w_rhs, ss, al)?);

    let mut eg = EGraph::new();
    let sec_x = eg.add_secret(ENode::Var(0))?;
    let pub_x = eg.add(ENode::Var(1))?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let f_lit = eg.add(ENode::ConstBool(false))?;
    let t_lit = eg.add(ENode::ConstBool(true))?;
    let _sec_777 = eg.add_secret(ENode::ConstInt(Int::from(777)))?;
    let op99_pub = eg.add(ENode::Op {
        tag: 99,
        args: vec![pub_x],
    })?;

    let sec_mul_zero = eg.add(ENode::AcMulti(EAcOp::Mul, vec![sec_x, zero]))?;
    let sec_mul_nary = eg.add(ENode::AcMulti(EAcOp::Mul, vec![sec_x, pub_x, zero]))?;
    let pub_mul_zero = eg.add(ENode::AcMulti(EAcOp::Mul, vec![pub_x, zero]))?;
    let sec_and_false = eg.add(ENode::AcMulti(EAcOp::And, vec![sec_x, f_lit]))?;
    let sec_and_nary = eg.add(ENode::AcMulti(EAcOp::And, vec![sec_x, pub_x, f_lit]))?;
    let sec_or_nary = eg.add(ENode::AcMulti(EAcOp::Or, vec![sec_x, pub_x, t_lit]))?;
    let sec_sel_true = eg.add(ENode::CtSelect {
        cond: t_lit,
        then_val: sec_x,
        else_val: pub_x,
    })?;
    let sec_add_zero = eg.add(ENode::AcMulti(EAcOp::Add, vec![sec_x, zero]))?;
    let wipe_sec = eg.add(ENode::Unary(EUnaryOp::Wipe, sec_x))?;
    let wipe_pub = eg.add(ENode::Unary(EUnaryOp::Wipe, pub_x))?;
    let neg_wipe_pub = eg.add(ENode::Unary(EUnaryOp::Neg, wipe_pub))?;
    let nested_wipe_mul0 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![neg_wipe_pub, zero]))?;
    let nary_wipe_mul0 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![wipe_pub, pub_x, zero]))?;
    let sel_wipe_cond = eg.add(ENode::CtSelect {
        cond: wipe_pub,
        then_val: pub_x,
        else_val: pub_x,
    })?;
    let wipe_add0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![wipe_pub, zero]))?;
    let abs_w1 = eg.add(ENode::Unary(EUnaryOp::Abs, wipe_pub))?;
    let abs_w2 = eg.add(ENode::Unary(EUnaryOp::Abs, abs_w1))?;
    // P0-4b regression: intermediate Wipe on neg(pub_x) blocks neg(neg(pub_x)) -> pub_x.
    let v_mid = eg.add(ENode::Var(2))?;
    let wipe_mid = eg.add(ENode::Unary(EUnaryOp::Wipe, v_mid))?;
    let neg_pub = eg.add(ENode::Unary(EUnaryOp::Neg, pub_x))?;
    let _ = eg.union(neg_pub, wipe_mid, MergeReason::Congruence)?;
    eg.rebuild()?;
    let nn_mid = eg.add(ENode::Unary(EUnaryOp::Neg, neg_pub))?;

    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let report = sched.saturate(&mut eg, &rules)?;
    assert_eq!(report.stop_reason, Some(SaturationStopReason::Saturated));
    assert!(report.skipped_by_guard > 0);

    // Every secret-unsafe fold & direct/nested/intermediate wipe deletion was refused.
    assert!(!eg.equiv(sec_mul_zero, zero)? && !eg.equiv(sec_mul_nary, zero)?);
    assert!(!eg.equiv(sec_and_false, f_lit)? && !eg.equiv(sec_and_nary, f_lit)?);
    assert!(!eg.equiv(sec_or_nary, t_lit)? && !eg.equiv(sec_sel_true, sec_x)?);
    assert!(!eg.equiv(wipe_sec, sec_x)? && !eg.equiv(wipe_pub, pub_x)?);
    assert!(!eg.equiv(op99_pub, _sec_777)? && !eg.equiv(nested_wipe_mul0, zero)?);
    assert!(!eg.equiv(nary_wipe_mul0, zero)? && !eg.equiv(sel_wipe_cond, pub_x)?);
    assert!(!eg.equiv(nn_mid, pub_x)?);

    // Public folds and wipe-preserving SecretSafe rules still succeeded with monotone secret preservation.
    assert!(eg.equiv(pub_mul_zero, zero)? && eg.equiv(abs_w2, abs_w1)?);
    assert!(eg.equiv(sec_add_zero, sec_x)? && eg.is_secret(sec_add_zero)?);
    assert!(eg.equiv(wipe_add0, wipe_pub)?);

    // P0-4c & P0-3b regressions: Wipe on constant-0 blocks x+0 -> x; mid-iter compound Wipe blocks const-fold.
    let mut eg_w = EGraph::new();
    let (wx, wz, wk) = (
        eg_w.add(ENode::Var(0))?,
        eg_w.add(ENode::ConstInt(Int::zero()))?,
        eg_w.add(ENode::ConstInt(Int::from(5)))?,
    );
    let ww = eg_w.add(ENode::Unary(EUnaryOp::Wipe, wx))?;
    let _ = eg_w.union(wz, ww, MergeReason::Congruence)?;
    let o30 = eg_w.add(ENode::Op {
        tag: 30,
        args: vec![wx],
    })?;
    let _ = eg_w.union(wk, o30, MergeReason::Congruence)?;
    eg_w.rebuild()?;
    let x_plus_w0 = eg_w.add(ENode::AcMulti(EAcOp::Add, vec![wx, wz]))?;
    let neg_k = eg_w.add(ENode::Unary(EUnaryOp::Neg, wk))?;
    let rw_rhs = pat_unary_chain(&[EUnaryOp::Neg, EUnaryOp::Wipe], 0)?;
    let mut w_rules = vec![make_safe(0, pat_op_var(30, 0)?, rw_rhs)?];
    w_rules.extend(standard_algebraic_rules());
    let _ = BackoffScheduler::default().saturate(&mut eg_w, &w_rules)?;
    let neg5 = eg_w.add(ENode::ConstInt(Int::from(-5)))?;
    assert!(!eg_w.equiv(x_plus_w0, wx)? && !eg_w.equiv(neg_k, neg5)?);
    Ok(())
}

#[test]
fn weak_term_acyclicity_admits_dag_and_rejects_growing_cycles() -> TestRes {
    // One-way expanding DAG + ground non-growing + bare identity: ADMITTED.
    let mut dag_rules = Vec::new();
    for k in 0..4u32 {
        dag_rules.push(make_safe(
            k + 1,
            pat_op_var(k, 0)?,
            pat_op_chain(&[k + 1, k + 1], 0)?,
        )?);
    }
    dag_rules.push(make_safe(50, pat_var(0)?, pat_var(0)?)?);
    dag_rules.push(make_safe(51, pat_op_zero(10)?, pat_op_zero(11)?)?);
    let ok_rep = check_weak_term_acyclicity(&dag_rules)?;
    assert!(ok_rep.special_edges > 0 && ok_rep.scc_count > 0);

    // P0-1 regression: same-depth op1(op2(?x)) -> op3(op4(?x)) + op3(?y) -> op1(op2(?y)) rejected.
    let same_depth_cycle = vec![
        make_safe(60, pat_op_chain(&[1, 2], 0)?, pat_op_chain(&[3, 4], 0)?)?,
        make_safe(61, pat_op_var(3, 0)?, pat_op_chain(&[1, 2], 0)?)?,
    ];
    assert!(matches!(
        check_weak_term_acyclicity(&same_depth_cycle),
        Err(RuleAdmissionError::GrowingCycle { .. })
    ));

    // 1. Direct bare-variable expansion: ?x -> neg(?x) & self-expanding neg(?x) -> abs(neg(?x))
    let direct = make_safe(1, pat_var(0)?, pat_unary_chain(&[EUnaryOp::Neg], 0)?)?;
    assert_eq!(
        check_weak_term_acyclicity(std::slice::from_ref(&direct)),
        Err(RuleAdmissionError::DirectExpansion { rule_id: 1 })
    );
    let self_exp = make_safe(
        2,
        pat_unary_chain(&[EUnaryOp::Neg], 0)?,
        pat_unary_chain(&[EUnaryOp::Abs, EUnaryOp::Neg], 0)?,
    )?;
    assert!(matches!(
        check_weak_term_acyclicity(&[self_exp]),
        Err(RuleAdmissionError::GrowingCycle { rule_id: 2, .. })
    ));

    // 3. Multi-arg & ground mutual expanding cycles:
    let (mut m1l, mut m2rb) = (EPatBuilder::new(), EPatBuilder::new());
    let (m1a, m1x) = (m1l.var(0), m1l.var(1));
    let m1r = m1l.op(1, vec![m1a, m1x]);
    let (m2z, m2ry) = (m2rb.const_int(Int::zero()), m2rb.var(0));
    let m2r1 = m2rb.op(1, vec![m2z, m2ry]);
    let mut_rules = vec![
        make_safe(3, m1l.finish(m1r)?, pat_op_chain(&[2, 3], 1)?)?,
        make_safe(4, pat_op_var(2, 0)?, m2rb.finish(m2r1)?)?,
    ];
    let mut gm2r = EPatBuilder::new();
    let z3 = gm2r.const_int(Int::zero());
    let inner22 = gm2r.op(22, vec![z3]);
    let gm2rr = gm2r.op(20, vec![inner22]);
    let ground_cycle = vec![
        make_safe(5, pat_op_zero(20)?, pat_op_zero(21)?)?,
        make_safe(6, pat_op_zero(21)?, gm2r.finish(gm2rr)?)?,
    ];
    for bad in [&same_depth_cycle, &mut_rules, &ground_cycle] {
        assert!(matches!(
            check_weak_term_acyclicity(bad),
            Err(RuleAdmissionError::GrowingCycle { .. })
        ));
    }

    // 5. Distributivity fails static weak term-acyclicity; scheduler with check_acyclicity rejects it.
    let dist = distributive_rule();
    assert!(matches!(
        check_weak_term_acyclicity(&[dist]),
        Err(RuleAdmissionError::GrowingCycle { rule_id: 100, .. })
    ));
    let (mut bl, mut br) = (EPatBuilder::new(), EPatBuilder::new());
    let (blv, brv) = (bl.var(0), br.var(9));
    let (bad_lhs, bad_rhs) = (bl.finish(blv)?, br.finish(brv)?);
    assert_eq!(
        make_rule(
            99,
            "u",
            bad_lhs,
            bad_rhs.clone(),
            RewriteSafety::SecretSafe,
            RuleGuard::Always
        ),
        Err(EmatchError::UnboundRhsVar { var: PatVar(9) })
    );
    let mut mutated = direct.clone();
    mutated.rhs = bad_rhs;
    assert!(matches!(
        check_weak_term_acyclicity(std::slice::from_ref(&mutated)),
        Err(RuleAdmissionError::InvalidPattern {
            rule_id: 1,
            source: EmatchError::UnboundRhsVar { .. }
        })
    ));
    let mut eg = EGraph::new();
    let _ = eg.add(ENode::Var(0))?;
    let strict_sched = BackoffScheduler::new(SchedulerConfig {
        check_acyclicity: true,
        ..SchedulerConfig::default()
    })?;
    assert!(matches!(
        strict_sched.saturate(&mut eg, &[direct]),
        Err(SaturationError::Admission(
            RuleAdmissionError::DirectExpansion { rule_id: 1 }
        ))
    ));
    assert!(matches!(
        BackoffScheduler::default().saturate(&mut eg, &[mutated]),
        Err(SaturationError::Ematch(EmatchError::UnboundRhsVar { .. }))
    ));
    Ok(())
}

#[test]
fn backoff_scheduler_distributivity_and_all_stop_reasons() -> TestRes {
    // 1. Exponential backoff + fast-forward unbanning still saturates cleanly.
    let rules = standard_algebraic_rules();
    let mut eg = EGraph::new();
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let mut exprs = Vec::new();
    for i in 0..8u32 {
        let v = eg.add(ENode::Var(i))?;
        let s = eg.add(ENode::AcMulti(EAcOp::Add, vec![v, zero]))?;
        exprs.push((v, s));
    }
    let backoff_sched = BackoffScheduler::new(SchedulerConfig {
        default_match_limit: 2,
        default_ban_length: 2,
        max_iterations: 20,
        ..SchedulerConfig::default()
    })?;
    let rep = backoff_sched.saturate(&mut eg, &rules)?;
    assert!(rep.backoff_bans >= 1);
    assert_eq!(rep.stop_reason, Some(SaturationStopReason::Saturated));
    for (v, s) in exprs {
        assert!(eg.equiv(v, s)?);
    }

    // 2. Distributivity under explicit ProofLawFlag::Distributive converges a*(b+c) == a*b + a*c.
    let mut deg = EGraph::new();
    let a = deg.add(ENode::Var(0))?;
    let b = deg.add(ENode::Var(1))?;
    let c = deg.add(ENode::Var(2))?;
    let bc = deg.add(ENode::AcMulti(EAcOp::Add, vec![b, c]))?;
    let lhs_d = deg.add(ENode::AcMulti(EAcOp::Mul, vec![a, bc]))?;
    let ab = deg.add(ENode::AcMulti(EAcOp::Mul, vec![a, b]))?;
    let ac = deg.add(ENode::AcMulti(EAcOp::Mul, vec![a, c]))?;
    let rhs_d = deg.add(ENode::AcMulti(EAcOp::Add, vec![ab, ac]))?;
    let dist_sched = BackoffScheduler::new(SchedulerConfig {
        active_flags: ProofLawSet::ALL,
        max_iterations: 4,
        ..SchedulerConfig::default()
    })?;
    let dist_rep = dist_sched.saturate(&mut deg, &[distributive_rule()])?;
    assert!(deg.equiv(lhs_d, rhs_d)?);
    assert!(dist_rep.rule_merges >= 1);

    // 3. IterLimit, MergeLimit, NodeLimit, ClassLimit, RebuildLimit, VmStepLimit, AcArityLimit.
    let grow_rule = make_safe(
        300,
        pat_unary_chain(&[EUnaryOp::Neg], 0)?,
        pat_unary_chain(&[EUnaryOp::Neg, EUnaryOp::Abs], 0)?,
    )?;
    use SaturationStopReason as S;
    let check_grow =
        |fl: fn(&mut EGraphLimits), fc: fn(&mut SchedulerConfig), par: bool, want: S| -> TestRes {
            let (mut lim, mut cfg) = (EGraphLimits::default(), SchedulerConfig::default());
            fl(&mut lim);
            fc(&mut cfg);
            let mut g = EGraph::with_limits(lim)?;
            let vx = g.add(ENode::Var(0))?;
            let n = g.add(ENode::Unary(EUnaryOp::Neg, vx))?;
            if par {
                let _ = g.add(ENode::Unary(EUnaryOp::Abs, n))?;
            }
            let r =
                BackoffScheduler::new(cfg)?.saturate(&mut g, std::slice::from_ref(&grow_rule))?;
            assert_eq!(r.stop_reason, Some(want));
            Ok(())
        };
    fn no_aux(c: &mut SchedulerConfig) {
        c.enable_const_fold = false;
        c.enable_ac_reduce = false;
    }
    check_grow(
        |_| {},
        |c| {
            no_aux(c);
            c.max_iterations = 2;
        },
        false,
        S::IterLimit,
    )?;
    check_grow(|_| {}, |c| c.max_total_merges = 1, false, S::MergeLimit)?;
    check_grow(|l| l.max_nodes = 2, |_| {}, false, S::NodeLimit)?;
    check_grow(|l| l.max_classes = 2, |_| {}, false, S::ClassLimit)?;
    check_grow(|l| l.max_rebuild_steps = 1, |_| {}, true, S::RebuildLimit)?;
    check_grow(
        |_| {},
        |c| {
            no_aux(c);
            c.max_vm_steps = 1;
        },
        false,
        S::VmStepLimit,
    )?;
    let d_lim = EGraphLimits::default();

    let (mut ac_l, mut ac_r) = (EPatBuilder::new(), EPatBuilder::new());
    let (ax, arx) = (ac_l.var(0), ac_r.var(0));
    let (ac_lr, ac_rr) = (
        ac_l.unary(EUnaryOp::Abs, ax),
        ac_r.ac_multi(EAcOp::Add, vec![arx, arx, arx]),
    );
    let ac_grow = make_safe(301, ac_l.finish(ac_lr)?, ac_r.finish(ac_rr)?)?;
    let mut g_ac = EGraph::with_limits(EGraphLimits {
        max_ac_arity: 2,
        ..d_lim
    })?;
    let acx = g_ac.add(ENode::Var(0))?;
    let _ = g_ac.add(ENode::Unary(EUnaryOp::Abs, acx))?;
    assert_eq!(
        BackoffScheduler::default()
            .saturate(&mut g_ac, &[ac_grow])?
            .stop_reason,
        Some(SaturationStopReason::AcArityLimit)
    );

    // 4. All-banned single-rule fast-forward + full RHS instantiation + fold/AC limit stops.
    let mut solo = EGraph::new();
    let z = solo.add(ENode::ConstInt(Int::zero()))?;
    for i in 0..4u32 {
        let v = solo.add(ENode::Var(i))?;
        let _ = solo.add(ENode::AcMulti(EAcOp::Add, vec![v, z]))?;
    }
    let solo_rep = BackoffScheduler::new(SchedulerConfig {
        default_match_limit: 1,
        default_ban_length: 2,
        enable_const_fold: false,
        enable_ac_reduce: false,
        ..SchedulerConfig::default()
    })?
    .saturate(&mut solo, std::slice::from_ref(&rules[0]))?;
    assert!(
        solo_rep.backoff_bans >= 1 && solo_rep.stop_reason == Some(SaturationStopReason::Saturated)
    );

    let mut inst_eg = EGraph::new();
    let ix = inst_eg.add(ENode::Var(0))?;
    let i_src = inst_eg.add(ENode::Op {
        tag: 500,
        args: vec![ix],
    })?;
    let mut ir = EPatBuilder::new();
    let (irv, ir_rat, ir_f32, ir_b) = (
        ir.var(0),
        ir.const_rat(Rat::new(Int::from(1), Int::from(2))?),
        ir.const_f32(CanonF32::new(0.5)),
        ir.const_bool(true),
    );
    let ir_sub = ir.binary(EBinOp::Sub, irv, irv);
    let ir_sel = ir.ct_select(ir_b, ir_sub, irv);
    let irr = ir.op(501, vec![ir_rat, ir_f32, ir_sel]);
    let inst_rule = make_safe(501, pat_op_var(500, 0)?, ir.finish(irr)?)?;
    assert_eq!(
        BackoffScheduler::new(SchedulerConfig {
            enable_const_fold: false,
            enable_ac_reduce: false,
            ..SchedulerConfig::default()
        })?
        .saturate(&mut inst_eg, &[inst_rule])?
        .rule_merges,
        1
    );
    assert!(inst_eg.class_nodes(i_src)?.len() >= 2);

    let check_fold =
        |fl: fn(&mut EGraphLimits), fc: fn(&mut SchedulerConfig), ac: bool, want: S| -> TestRes {
            let (mut lim, mut cfg) = (EGraphLimits::default(), SchedulerConfig::default());
            fl(&mut lim);
            fc(&mut cfg);
            let mut g = EGraph::with_limits(lim)?;
            if ac {
                let (a0, a1, az) = (
                    g.add(ENode::Var(0))?,
                    g.add(ENode::Var(1))?,
                    g.add(ENode::ConstInt(Int::zero()))?,
                );
                let _ = g.add(ENode::AcMulti(EAcOp::Add, vec![a0, a1, az]))?;
            } else {
                let (c2, c3) = (
                    g.add(ENode::ConstInt(Int::from(2)))?,
                    g.add(ENode::ConstInt(Int::from(3)))?,
                );
                let _ = g.add(ENode::AcMulti(EAcOp::Add, vec![c2, c3]))?;
                if lim.max_nodes > 3 {
                    let _ = g.add(ENode::AcMulti(EAcOp::Mul, vec![c2, c3]))?;
                }
            }
            assert_eq!(
                BackoffScheduler::new(cfg)?
                    .saturate(&mut g, &[])?
                    .stop_reason,
                Some(want)
            );
            Ok(())
        };
    check_fold(
        |_| {},
        |c| {
            c.max_total_merges = 1;
            c.enable_ac_reduce = false;
        },
        false,
        S::MergeLimit,
    )?;
    check_fold(|l| l.max_nodes = 3, |_| {}, false, S::NodeLimit)?;
    check_fold(|l| l.max_nodes = 4, |_| {}, true, S::NodeLimit)?;
    check_fold(
        |_| {},
        |c| {
            c.max_total_merges = 1;
            c.enable_const_fold = false;
        },
        true,
        S::MergeLimit,
    )?;

    // P0-2 regression: dirty input e-graph rebuilds before saturation (and respects entry RebuildLimit).
    let mut dirty = EGraph::new();
    let (da, db) = (dirty.add(ENode::Var(0))?, dirty.add(ENode::Var(1))?);
    let (dna, dnb) = (
        dirty.add(ENode::Unary(EUnaryOp::Neg, da))?,
        dirty.add(ENode::Unary(EUnaryOp::Neg, db))?,
    );
    let dsub = dirty.add(ENode::Binary(EBinOp::Sub, dna, dnb))?;
    let _ = dirty.union(da, db, MergeReason::Congruence)?;
    let drep = BackoffScheduler::default().saturate(&mut dirty, &rules)?;
    let dz = dirty.add(ENode::ConstInt(Int::zero()))?;
    assert_eq!(drep.stop_reason, Some(SaturationStopReason::Saturated));
    assert!(dirty.equiv(dsub, dz)?);

    let mut dlim_g = EGraph::with_limits(EGraphLimits {
        max_rebuild_steps: 1,
        ..d_lim
    })?;
    let (la, lb) = (dlim_g.add(ENode::Var(0))?, dlim_g.add(ENode::Var(1))?);
    let _ = dlim_g.add(ENode::Unary(EUnaryOp::Neg, la))?;
    let _ = dlim_g.add(ENode::Unary(EUnaryOp::Neg, lb))?;
    let _ = dlim_g.union(la, lb, MergeReason::Congruence)?;
    assert_eq!(
        BackoffScheduler::default()
            .saturate(&mut dlim_g, &[])?
            .stop_reason,
        Some(SaturationStopReason::RebuildLimit)
    );
    Ok(())
}
