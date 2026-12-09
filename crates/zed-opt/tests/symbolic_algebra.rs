//! Comprehensive correctness, soundness, domain-assumption, float-`#reals`,
//! Boolean anti-blowup, stack-safety, and live ZIR-execution parity tests for
//! `zed_opt::symbolic` (`R6-02b/sym-expr`, `design/04-05 §9.1–§9.2`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_ds::Id;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_opt::symbolic::{
    AlgebraLaws, BinderAssumptions, BinderSpec, Monomial, Poly, SemanticChange, SymArena,
    SymCarrier, SymId, SymNode, SymRefusal, SymRewriteRule, WorkBudget, anf, cnf, collect,
    derivative, dnf, domain_excludes_zero, domain_proves_nonzero, domain_proves_positive, expand,
    from_zir_region, nnf, simplify, to_zir_region,
};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    Purity, RegionId, ZirModule, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;
const B_DEF: WorkBudget = WorkBudget::DEFAULT;

fn sp() -> Span {
    Span::synthetic()
}

fn eval_bool_sym(arena: &SymArena, root: SymId, env: &[bool]) -> bool {
    let mut stack = vec![(root, false)];
    let mut vals: zed_hash::FastHashMap<SymId, bool> = zed_hash::FastHashMap::default();
    while let Some((id, ready)) = stack.pop() {
        if ready {
            let v = match arena.get(id) {
                Some(SymNode::ConstBool(b)) => *b,
                Some(SymNode::Var { index, .. }) => env[*index as usize],
                Some(SymNode::Not(a)) => !vals[a],
                Some(SymNode::And(a, b)) => vals[a] && vals[b],
                Some(SymNode::Or(a, b)) => vals[a] || vals[b],
                Some(SymNode::Xor(a, b)) => vals[a] ^ vals[b],
                other => {
                    assert!(
                        matches!(other, Some(SymNode::ConstBool(_))),
                        "unexpected bool node: {other:?}"
                    );
                    false
                }
            };
            vals.insert(id, v);
            continue;
        }
        if vals.contains_key(&id) {
            continue;
        }
        stack.push((id, true));
        if let Some(node) = arena.get(id) {
            let mut ch = Vec::new();
            node.push_children(&mut ch);
            for c in ch.into_iter().rev() {
                stack.push((c, false));
            }
        }
    }
    vals[&root]
}

fn eval_jit(module: &ZirModule, args: &[OwnedWord]) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let jit = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms: AtomTable::default(),
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("missing entry")?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in symbolic JIT parity");
    Ok(text)
}

#[test]
fn arena_hash_consing_alpha_invariance_formatting_and_deep_dag_safety() {
    let mut a1 = SymArena::with_capacity(16);
    assert!(a1.is_empty());
    let (x, one) = (a1.var(0, SymCarrier::Rat), a1.rat(Rat::one()));
    let (sum1, sum2) = (a1.add(x, one), a1.add(x, one));
    assert_eq!(sum1, sum2);
    assert_eq!(a1.lookup(&SymNode::Add(x, one)), Some(sum1));
    assert_eq!(SymId::from_u32(sum1.to_u32()), sum1);
    assert_eq!(format!("{sum1}"), format!("s{}", sum1.0));
    assert!(!a1.is_empty() && a1.len() == 3 && a1.node_count(sum1) == 3);
    assert!(!a1.contains_float(sum1));

    let mut a2 = SymArena::new();
    let (y, one2) = (a2.var(0, SymCarrier::Rat), a2.rat(Rat::one()));
    let sum_other = a2.add(y, one2);
    assert_eq!(a1.digest(sum1), a2.digest(sum_other));
    let z = a2.var(1, SymCarrier::Rat);
    let sum_z = a2.add(z, one2);
    assert_ne!(a1.digest(sum1), a2.digest(sum_z));
    let x_int = a2.var(0, SymCarrier::Int);
    assert_ne!(a1.digest(x), a2.digest(x_int));

    let big_id = a1.int(Int::from(i64::MAX).mul(&Int::from(i64::MAX)));
    let (f64_id, f32_id, b_id) = (
        a1.f64(CanonF64::new(1.5)),
        a1.f32(CanonF32::new(2.5)),
        a1.bool(true),
    );
    let e = a1.exp(x);
    let l = a1.log(e);
    let s = a1.sin(l);
    let c = a1.cos(s);
    let nc = a1.neg(c);
    let sub_e = a1.sub(nc, one);
    let mul_e = a1.mul(sub_e, one);
    let div_e = a1.div(mul_e, one);
    let pow_e = a1.pow(div_e, one);
    let seven = a1.i64(7);
    let mod_e = a1.rem(big_id, seven);
    let bv = a1.var(2, SymCarrier::Bool);
    let nb = a1.not(bv);
    let ab = a1.and(nb, b_id);
    let ob = a1.or(ab, bv);
    let xb = a1.xor(ob, bv);
    assert!(a1.contains_float(f64_id) && a1.contains_float(f32_id));
    assert!(a1.format_expr(pow_e).contains("cos(sin(log(exp(v0))))"));
    assert!(a1.format_expr(mod_e).contains(" mod 7"));
    assert!(a1.format_expr(xb).contains(" xor "));
    assert!(a1.format_expr(f64_id).contains("1.5f64"));
    assert!(a1.format_expr(f32_id).contains("2.5f32"));
    assert_eq!(a1.format_expr(SymId(99_999)), "?");

    let mut deep = SymArena::new();
    let (mut cur, c1) = (deep.var(0, SymCarrier::Int), deep.i64(1));
    for _ in 0..4_000 {
        cur = deep.add(cur, c1);
    }
    assert_eq!(deep.node_count(cur), 4_002);
    assert!(!deep.may_fail_expr(cur, &BinderAssumptions::new()));
}

#[test]
fn polynomial_grlex_ordering_expand_and_anti_blowup_refusal() -> TestRes {
    let mut a = SymArena::new();
    let (x, y) = (a.var(0, SymCarrier::Rat), a.var(1, SymCarrier::Rat));
    let (one, two) = (a.rat(Rat::one()), a.rat(Rat::from_int(Int::from(2))));
    let x1 = a.add(x, one);
    let sq = a.pow(x1, two);
    let (poly, res) = expand(&mut a, sq, AlgebraLaws::StrictIeee, B_DEF)?;
    assert_eq!(poly.format_canonical(), "v0^2 + 2r*v0 + 1r");
    assert_eq!(res.trace.semantic_change, SemanticChange::Exact);
    assert_eq!(res.trace.steps[0].rule, SymRewriteRule::CommRingExpand);

    // Graded lexicographic order: v0^2 > v0*v1 > v1^2 > v0 > v1 > 1.
    let yx = a.add(y, x);
    let sq2 = a.pow(yx, two);
    let e1 = a.add(sq2, y);
    let e2 = a.add(e1, x);
    let e3 = a.add(e2, one);
    let (p2, _) = expand(&mut a, e3, AlgebraLaws::StrictIeee, B_DEF)?;
    assert_eq!(
        p2.format_canonical(),
        "v0^2 + 2r*v0*v1 + v1^2 + v0 + v1 + 1r"
    );
    let degs: Vec<u64> = p2.terms().iter().map(|(m, _)| m.total_degree()).collect();
    assert_eq!(degs, vec![2, 2, 2, 1, 1, 0]);
    assert!(p2.terms()[0].0 < p2.terms()[1].0 && p2.terms()[1].0 < p2.terms()[2].0);

    let (xi, yi, c2) = (
        a.var(0, SymCarrier::Int),
        a.var(1, SymCarrier::Int),
        a.i64(2),
    );
    let (m1, m2) = (a.mul(c2, xi), a.mul(c2, yi));
    let diff = a.sub(m1, m2);
    let divided = a.div(diff, c2);
    let (pi, _) = expand(&mut a, divided, AlgebraLaws::StrictIeee, B_DEF)?;
    assert_eq!(pi.format_canonical(), "v0 - v1");
    assert_eq!(pi.carrier(), SymCarrier::Int);

    // Direct Poly ops: add/sub/mul/pow/neg/derivative/canonical.
    let (px, py) = (Poly::var(SymCarrier::Int, 0), Poly::var(SymCarrier::Int, 1));
    let p_cube = px.poly_add(&py, B_DEF)?.poly_pow(3, B_DEF)?;
    assert_eq!(
        p_cube.format_canonical(),
        "v0^3 + 3*v0^2*v1 + 3*v0*v1^2 + v1^3"
    );
    assert_eq!(
        p_cube.derivative(0).format_canonical(),
        "3*v0^2 + 6*v0*v1 + 3*v1^2"
    );
    let p_zero = px.poly_sub(&px, B_DEF)?;
    assert!(p_zero.is_zero() && p_zero.as_constant() == Some(Rat::zero()));
    assert_eq!(p_zero.format_canonical(), "0");
    assert_eq!(p_zero.to_sym_expr(&mut a)?, a.i64(0));
    assert_eq!(
        Poly::constant(SymCarrier::Int, Rat::from_int(Int::from(-3))).format_canonical(),
        "-3"
    );
    assert_eq!(Monomial::one().mul(&Monomial::var(0)), Monomial::var(0));
    assert_eq!(Monomial::var(0).mul(&Monomial::one()), Monomial::var(0));
    assert_eq!(Monomial::var(0).factors(), &[(0, 1)]);

    // Anti-blowup structural refusal W BEFORE allocating: (v0+..+v4)^20 -> C(24,4) = 10,626.
    let mut sum5 = a.var(0, SymCarrier::Int);
    for idx in 1..5u32 {
        let v = a.var(idx, SymCarrier::Int);
        sum5 = a.add(sum5, v);
    }
    let exp20 = a.i64(20);
    let big_pow = a.pow(sum5, exp20);
    assert!(matches!(
        expand(
            &mut a,
            big_pow,
            AlgebraLaws::StrictIeee,
            WorkBudget::new(128)
        ),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_pow",
            predicted: 10_626,
            limit: 128
        })
    ));

    let mut p_wide = Poly::zero(SymCarrier::Int);
    for i in 0..20u32 {
        p_wide = p_wide.poly_add(&Poly::var(SymCarrier::Int, i), WorkBudget::new(64))?;
    }
    assert!(matches!(
        p_wide.poly_mul(&p_wide, WorkBudget::new(10)),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_mul",
            ..
        })
    ));
    assert!(matches!(
        p_wide.poly_add(&Poly::var(SymCarrier::Int, 99), WorkBudget::new(20)),
        Err(SymRefusal::BudgetExceeded {
            operation: "poly_add",
            ..
        })
    ));

    // Error & refusal paths.
    assert!(matches!(
        px.poly_add(&Poly::var(SymCarrier::Rat, 0), B_DEF),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    let zero_i = a.i64(0);
    let bad_div0 = a.div(xi, zero_i);
    let bad_int_div = a.div(xi, c2);
    let bad_sin = a.sin(x);
    let neg1_r = a.rat(Rat::from_int(Int::from(-1)));
    let bad_neg_pow = a.pow(x, neg1_r);
    let bad_var_pow = a.pow(x, y);
    assert!(matches!(
        expand(&mut a, bad_div0, AlgebraLaws::StrictIeee, B_DEF),
        Err(SymRefusal::DivisionByZero)
    ));
    for bad in [bad_int_div, bad_sin, bad_neg_pow, bad_var_pow] {
        assert!(matches!(
            expand(&mut a, bad, AlgebraLaws::StrictIeee, B_DEF),
            Err(SymRefusal::NonPolynomialExpr { .. })
        ));
    }

    // Float expand: StrictIeee refuses, Reals succeeds + flags FloatRealLaws.
    let (xf, f1, f2) = (
        a.var(0, SymCarrier::F64),
        a.f64(CanonF64::new(1.0)),
        a.f64(CanonF64::new(2.0)),
    );
    let xf1 = a.add(xf, f1);
    let f_sq = a.pow(xf1, f2);
    assert!(matches!(
        expand(&mut a, f_sq, AlgebraLaws::StrictIeee, B_DEF),
        Err(SymRefusal::FloatRealLawsRequired { op: "expand" })
    ));
    let (fp, fres) = expand(&mut a, f_sq, AlgebraLaws::Reals, B_DEF)?;
    assert_eq!(fres.trace.semantic_change, SemanticChange::FloatRealLaws);
    assert_eq!(fp.terms().len(), 3);

    let (xf32, big_f32, tiny_f32) = (
        a.var(0, SymCarrier::F32),
        a.f32(CanonF32::new(1e20)),
        a.f32(CanonF32::new(1e-20)),
    );
    let fm32 = a.mul(xf32, big_f32);
    let f32_e = a.add(fm32, tiny_f32);
    let (_, fres32) = expand(&mut a, f32_e, AlgebraLaws::Reals, B_DEF)?;
    assert_eq!(fres32.trace.semantic_change, SemanticChange::FloatRealLaws);
    Ok(())
}

#[test]
fn symbolic_derivative_covers_all_rules_and_matches_poly_derivative() -> TestRes {
    let mut a = SymArena::new();
    let (x, y) = (a.var(0, SymCarrier::Rat), a.var(1, SymCarrier::Rat));
    let (c0, c1, c2, c3) = (
        a.rat(Rat::zero()),
        a.rat(Rat::one()),
        a.rat(Rat::from_int(Int::from(2))),
        a.rat(Rat::from_int(Int::from(3))),
    );

    let x1 = a.add(x, c1);
    let p = a.pow(x1, c2);
    let dp = derivative(&mut a, p, 0, AlgebraLaws::StrictIeee, B_DEF)?;
    let (dp_poly, _) = expand(&mut a, dp.expr, AlgebraLaws::StrictIeee, B_DEF)?;
    let (p_poly, _) = expand(&mut a, p, AlgebraLaws::StrictIeee, B_DEF)?;
    assert_eq!(dp_poly, p_poly.derivative(0));
    assert_eq!(dp_poly.format_canonical(), "2r*v0 + 2r");

    let (x3, y2, y3) = (a.pow(x, c3), a.pow(y, c2), a.pow(y, c3));
    let t1 = a.mul(x3, y);
    let two_x = a.mul(c2, x);
    let t2 = a.mul(two_x, y2);
    let t12 = a.sub(t1, t2);
    let multi = a.add(t12, y3);
    let dm = derivative(&mut a, multi, 0, AlgebraLaws::StrictIeee, B_DEF)?;
    let (dm_poly, _) = expand(&mut a, dm.expr, AlgebraLaws::StrictIeee, B_DEF)?;
    let (m_poly, _) = expand(&mut a, multi, AlgebraLaws::StrictIeee, B_DEF)?;
    assert_eq!(dm_poly, m_poly.derivative(0));

    let neg_x = a.neg(x);
    let q = a.div(neg_x, x1);
    let dq = derivative(&mut a, q, 0, AlgebraLaws::StrictIeee, B_DEF)?;
    assert!(
        dq.trace
            .steps
            .iter()
            .any(|s| s.rule == SymRewriteRule::DerivQuotient)
    );
    assert!(
        dq.trace
            .steps
            .iter()
            .any(|s| s.rule == SymRewriteRule::DerivNeg)
    );

    let p0 = a.pow(x, c0);
    assert_eq!(
        derivative(&mut a, p0, 0, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        c0
    );
    let p_y = a.pow(x, y);
    let dp_y = derivative(&mut a, p_y, 0, AlgebraLaws::StrictIeee, B_DEF)?;
    assert!(a.format_expr(dp_y.expr).contains("(v1 - 1r)"));
    let p_xx = a.pow(x, x);
    let dp_xx = derivative(&mut a, p_xx, 0, AlgebraLaws::StrictIeee, B_DEF)?;
    assert!(a.format_expr(dp_xx.expr).contains("log(v0)"));

    let lx = a.log(x);
    let ex = a.exp(lx);
    let sx = a.sin(ex);
    let chain = a.cos(sx);
    let dchain = derivative(&mut a, chain, 0, AlgebraLaws::StrictIeee, B_DEF)?;
    let rules: Vec<SymRewriteRule> = dchain.trace.steps.iter().map(|s| s.rule).collect();
    for want in [
        SymRewriteRule::DerivCos,
        SymRewriteRule::DerivSin,
        SymRewriteRule::DerivExp,
        SymRewriteRule::DerivLog,
    ] {
        assert!(rules.contains(&want));
    }

    // Shared DAG memoization (30 squarings -> O(30) not 2^30).
    let mut cur = x;
    for _ in 0..30 {
        cur = a.mul(cur, cur);
    }
    let d_shared = derivative(&mut a, cur, 0, AlgebraLaws::StrictIeee, B_DEF)?;
    assert!(a.node_count(d_shared.expr) < 300);

    // Float StrictIeee vs Reals in derivative.
    let (xf, yf, f1) = (
        a.var(0, SymCarrier::F64),
        a.var(1, SymCarrier::F64),
        a.f64(CanonF64::new(1.0)),
    );
    let f_sum = a.add(xf, yf);
    let d_strict = derivative(&mut a, f_sum, 0, AlgebraLaws::StrictIeee, B_DEF)?;
    assert_eq!(d_strict.trace.semantic_change, SemanticChange::Exact);
    assert_eq!(a.format_expr(d_strict.expr), "(1f64 + 0f64)");
    let d_reals = derivative(&mut a, f_sum, 0, AlgebraLaws::Reals, B_DEF)?;
    assert_eq!(d_reals.trace.semantic_change, SemanticChange::FloatRealLaws);
    assert_eq!(d_reals.expr, f1);

    let bv = a.var(0, SymCarrier::Bool);
    assert!(matches!(
        derivative(&mut a, bv, 0, AlgebraLaws::StrictIeee, B_DEF),
        Err(SymRefusal::CarrierMismatch { .. })
    ));
    let (xi, three) = (a.var(0, SymCarrier::Int), a.i64(3));
    let m_op = a.rem(xi, three);
    assert!(matches!(
        derivative(&mut a, m_op, 0, AlgebraLaws::StrictIeee, B_DEF),
        Err(SymRefusal::NonPolynomialExpr { .. })
    ));
    assert!(matches!(
        derivative(&mut a, SymId(99_999), 0, AlgebraLaws::StrictIeee, B_DEF),
        Err(SymRefusal::InvalidSymId { .. })
    ));
    Ok(())
}

#[test]
fn simplify_enforces_rule2_binder_domains_and_rule3_float_reals_opt_in() -> TestRes {
    let mut a = SymArena::new();
    let (x, y, z0, z1, c3, c4) = (
        a.var(0, SymCarrier::Int),
        a.var(1, SymCarrier::Int),
        a.i64(0),
        a.i64(1),
        a.i64(3),
        a.i64(4),
    );
    let (xy, yx) = (a.mul(x, y), a.mul(y, x));
    let (xy_div_y, yx_div_y) = (a.div(xy, y), a.div(yx, y));
    let (y_div_y, zero_div_y, xy_mod_y) = (a.div(y, y), a.div(z0, y), a.rem(xy, y));

    let unrefined = BinderAssumptions::from_specs(vec![
        BinderSpec::new(SymCarrier::Int),
        BinderSpec::new(SymCarrier::Int),
    ]);
    for e in [xy_div_y, yx_div_y, y_div_y, zero_div_y, xy_mod_y] {
        let r = simplify(&mut a, e, &unrefined, AlgebraLaws::StrictIeee, B_DEF)?;
        assert_eq!(r.expr, e, "must refuse cancellation when 0 is in scope");
    }
    for bad_dom in [
        DomainSummary::from_interval(IntInterval::closed(Int::from(-1), Int::from(1))),
        DomainSummary::bottom(),
        DomainSummary {
            congruence: Congruence::new(Int::zero(), Int::from(2)),
            ..DomainSummary::default()
        },
        DomainSummary {
            finite_set: Some(vec![Int::zero(), Int::from(5)]),
            ..DomainSummary::default()
        },
    ] {
        assert!(!domain_excludes_zero(&bad_dom));
        let assum = BinderAssumptions::from_specs(vec![
            BinderSpec::new(SymCarrier::Int),
            BinderSpec::new(SymCarrier::Int).with_domain(bad_dom),
        ]);
        assert_eq!(
            simplify(&mut a, xy_div_y, &assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
            xy_div_y
        );
    }

    for good_dom in [
        DomainSummary::from_interval(IntInterval::at_least(Int::one())),
        DomainSummary::from_interval(IntInterval::at_most(Int::from(-1))),
        DomainSummary {
            congruence: Congruence::new(Int::one(), Int::from(2)),
            ..DomainSummary::default()
        },
        DomainSummary {
            finite_set: Some(vec![Int::from(2), Int::from(3), Int::from(5)]),
            ..DomainSummary::default()
        },
    ] {
        assert!(domain_excludes_zero(&good_dom));
        let is_pos = domain_proves_positive(&good_dom);
        let assum = BinderAssumptions::from_specs(vec![
            BinderSpec::new(SymCarrier::Int),
            BinderSpec::new(SymCarrier::Int).with_domain(good_dom),
        ]);
        assert!(domain_proves_nonzero(&a, y, &assum));
        let r1 = simplify(&mut a, xy_div_y, &assum, AlgebraLaws::StrictIeee, B_DEF)?;
        assert_eq!(r1.expr, x);
        assert_eq!(r1.trace.steps[0].rule, SymRewriteRule::DomainNonZeroCancel);
        assert_eq!(
            simplify(&mut a, yx_div_y, &assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
            x
        );
        assert_eq!(
            simplify(&mut a, y_div_y, &assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
            z1
        );
        assert_eq!(
            simplify(&mut a, zero_div_y, &assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
            z0
        );
        assert_eq!(
            simplify(&mut a, xy_mod_y, &assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
            if is_pos { z0 } else { xy_mod_y }
        );

        let (ny, my, c2, xf) = (a.neg(y), a.mul(y, c3), a.i64(2), a.var(0, SymCarrier::F64));
        let (py, ex) = (a.pow(y, c2), a.exp(xf));
        assert!(!domain_proves_nonzero(&a, ex, &assum));
        for nz in [ny, my, py] {
            assert!(domain_proves_nonzero(&a, nz, &assum));
        }
    }

    // Rule 3: Float StrictIeee vs Reals opt-in.
    let (xf, yf) = (a.var(0, SymCarrier::F64), a.var(1, SymCarrier::F64));
    let (f0, f1, f2, f3) = (
        a.f64(CanonF64::new(0.0)),
        a.f64(CanonF64::new(1.0)),
        a.f64(CanonF64::new(2.0)),
        a.f64(CanonF64::new(3.0)),
    );
    let f_assum = BinderAssumptions::from_specs(vec![
        BinderSpec::new(SymCarrier::F64),
        BinderSpec::new(SymCarrier::F64).with_domain(DomainSummary::from_interval(
            IntInterval::at_least(Int::one()),
        )),
    ]);
    let (f_add0, f_sub_self, f_mul0) = (a.add(xf, f0), a.sub(xf, xf), a.mul(xf, f0));
    let (xf1, xfyf) = (a.add(xf, f1), a.mul(xf, yf));
    let (f_assoc, f_cancel, f_pow0) = (a.add(xf1, f2), a.div(xfyf, yf), a.pow(xf, f0));
    for e in [f_add0, f_sub_self, f_mul0, f_assoc, f_cancel, f_pow0] {
        let r = simplify(&mut a, e, &f_assum, AlgebraLaws::StrictIeee, B_DEF)?;
        assert_eq!(r.expr, e);
        assert_eq!(r.trace.semantic_change, SemanticChange::Exact);
    }
    let nxf = a.neg(xf);
    let (f_dneg, f_mul1, f_div1, f_cfold) =
        (a.neg(nxf), a.mul(xf, f1), a.div(xf, f1), a.add(f1, f2));
    assert_eq!(
        simplify(&mut a, f_dneg, &f_assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        xf
    );
    assert_eq!(
        simplify(&mut a, f_mul1, &f_assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        xf
    );
    assert_eq!(
        simplify(&mut a, f_div1, &f_assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        xf
    );
    assert_eq!(
        simplify(&mut a, f_cfold, &f_assum, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        f3
    );

    let xf3 = a.add(xf, f3);
    for (e, want) in [
        (f_add0, xf),
        (f_sub_self, f0),
        (f_mul0, f0),
        (f_assoc, xf3),
        (f_cancel, xf),
        (f_pow0, f1),
    ] {
        let r = simplify(&mut a, e, &f_assum, AlgebraLaws::Reals, B_DEF)?;
        assert_eq!(r.expr, want);
        assert_eq!(r.trace.semantic_change, SemanticChange::FloatRealLaws);
        assert!(
            r.trace
                .steps
                .iter()
                .any(|s| s.rule == SymRewriteRule::FloatRealLaw)
        );
    }

    // Exact Int identities + failure-safe Bool identities.
    let (x_c3, c7, x_m3, c12) = (a.add(x, c3), a.i64(7), a.mul(x, c3), a.i64(12));
    let (e_chain, want_chain) = (a.add(x_c3, c4), a.add(x, c7));
    let (e_mchain, want_mchain) = (a.mul(x_m3, c4), a.mul(x, c12));
    let (nx, neg1) = (a.neg(x), a.i64(-1));
    let (e_neg_cancel, e_sub0, e_mul_neg1) = (a.add(nx, x), a.sub(z0, x), a.mul(x, neg1));
    assert_eq!(
        simplify(&mut a, e_chain, &unrefined, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        want_chain
    );
    assert_eq!(
        simplify(&mut a, e_mchain, &unrefined, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        want_mchain
    );
    assert_eq!(
        simplify(
            &mut a,
            e_neg_cancel,
            &unrefined,
            AlgebraLaws::StrictIeee,
            B_DEF
        )?
        .expr,
        z0
    );
    assert_eq!(
        simplify(&mut a, e_sub0, &unrefined, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        nx
    );
    assert_eq!(
        simplify(
            &mut a,
            e_mul_neg1,
            &unrefined,
            AlgebraLaws::StrictIeee,
            B_DEF
        )?
        .expr,
        nx
    );

    let (b0, bf) = (a.var(0, SymCarrier::Bool), a.bool(false));
    let (b_and_f, b_xor_self) = (a.and(b0, bf), a.xor(b0, b0));
    let risky_b =
        BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Bool).with_may_fail(true)]);
    let safe_b = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Bool)]);
    assert_eq!(
        simplify(&mut a, b_and_f, &risky_b, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        b_and_f
    );
    assert_eq!(
        simplify(&mut a, b_and_f, &safe_b, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        bf
    );
    assert_eq!(
        simplify(&mut a, b_xor_self, &safe_b, AlgebraLaws::StrictIeee, B_DEF)?.expr,
        bf
    );
    Ok(())
}

#[test]
fn bool_normal_forms_truth_table_parity_may_fail_guard_and_anti_blowup_budget() -> TestRes {
    let mut a = SymArena::new();
    let v: Vec<SymId> = (0..4).map(|i| a.var(i, SymCarrier::Bool)).collect();
    let safe = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Bool); 4]);

    let nv1 = a.not(v[1]);
    let o01 = a.or(v[0], nv1);
    let x23 = a.xor(v[2], v[3]);
    let a_all = a.and(o01, x23);
    let f1 = a.not(a_all);
    let (a01, a02) = (a.and(v[0], v[1]), a.and(v[0], v[2]));
    let f2 = a.or(a01, a02);
    let (or01, or02) = (a.or(v[0], v[1]), a.or(v[0], v[2]));
    let f3 = a.and(or01, or02);
    let nv0 = a.not(v[0]);
    let (f4, f5) = (a.or(v[0], nv0), a.and(v[0], nv0));

    for expr in [f1, f2, f3, f4, f5] {
        let r_nnf = nnf(&mut a, expr, B_DEF)?;
        let r_anf = anf(&mut a, expr, &safe, B_DEF)?;
        let r_dnf = dnf(&mut a, expr, &safe, B_DEF)?;
        let r_cnf = cnf(&mut a, expr, &safe, B_DEF)?;
        let r_col = collect(&mut a, expr, &safe, B_DEF)?;
        for mask in 0..16u8 {
            let env = [
                (mask & 1) != 0,
                (mask & 2) != 0,
                (mask & 4) != 0,
                (mask & 8) != 0,
            ];
            let want = eval_bool_sym(&a, expr, &env);
            assert_eq!(eval_bool_sym(&a, r_nnf.expr, &env), want);
            assert_eq!(eval_bool_sym(&a, r_anf.expr, &env), want);
            assert_eq!(eval_bool_sym(&a, r_dnf.expr, &env), want);
            assert_eq!(eval_bool_sym(&a, r_cnf.expr, &env), want);
            assert_eq!(eval_bool_sym(&a, r_col.expr, &env), want);
        }
    }

    let (o12, a12) = (a.or(v[1], v[2]), a.and(v[1], v[2]));
    let (want_f2, want_f3) = (a.and(v[0], o12), a.or(v[0], a12));
    assert_eq!(collect(&mut a, f2, &safe, B_DEF)?.expr, want_f2);
    assert_eq!(collect(&mut a, f3, &safe, B_DEF)?.expr, want_f3);

    // Order-preserving NNF works with `may_fail`; dnf/cnf/anf/collect refuse.
    let risky = BinderAssumptions::from_specs(vec![
        BinderSpec::new(SymCarrier::Bool).with_may_fail(true),
        BinderSpec::new(SymCarrier::Bool),
    ]);
    let dm = a.not(a01);
    let want_dm = a.or(nv0, nv1);
    assert_eq!(nnf(&mut a, dm, B_DEF)?.expr, want_dm);
    assert!(matches!(
        dnf(&mut a, dm, &risky, B_DEF),
        Err(SymRefusal::MayFailOperand {
            operation: "dnf",
            ..
        })
    ));
    assert!(matches!(
        cnf(&mut a, dm, &risky, B_DEF),
        Err(SymRefusal::MayFailOperand {
            operation: "cnf",
            ..
        })
    ));
    assert!(matches!(
        anf(&mut a, dm, &risky, B_DEF),
        Err(SymRefusal::MayFailOperand {
            operation: "anf",
            ..
        })
    ));
    assert!(matches!(
        collect(&mut a, dm, &risky, B_DEF),
        Err(SymRefusal::MayFailOperand {
            operation: "collect",
            ..
        })
    ));

    // Anti-blowup structural refusal W BEFORE allocating.
    let mut cnf_bomb = a01;
    let mut dnf_bomb = or01;
    for i in 1..10u32 {
        let (p, q) = (
            a.var(2 * i, SymCarrier::Bool),
            a.var(2 * i + 1, SymCarrier::Bool),
        );
        let (apq, opq) = (a.and(p, q), a.or(p, q));
        cnf_bomb = a.or(cnf_bomb, apq);
        dnf_bomb = a.and(dnf_bomb, opq);
    }
    let safe20 = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Bool); 20]);
    assert!(matches!(
        cnf(&mut a, cnf_bomb, &safe20, WorkBudget::new(32)),
        Err(SymRefusal::BudgetExceeded { operation: "cnf", predicted, limit: 32 }) if predicted > 32
    ));
    assert!(matches!(
        dnf(&mut a, dnf_bomb, &safe20, WorkBudget::new(32)),
        Err(SymRefusal::BudgetExceeded { operation: "dnf", predicted, limit: 32 }) if predicted > 32
    ));
    assert!(matches!(
        anf(&mut a, dnf_bomb, &safe20, WorkBudget::new(32)),
        Err(SymRefusal::BudgetExceeded { operation: "anf", predicted, limit: 32 }) if predicted > 32
    ));

    // Bit-word (`SymCarrier::Int`) normal forms.
    let (w0, w1) = (a.var(0, SymCarrier::Int), a.var(1, SymCarrier::Int));
    let (wand, nw0, nw1) = (a.and(w0, w1), a.not(w0), a.not(w1));
    let (w_expr, w_want) = (a.not(wand), a.or(nw0, nw1));
    assert_eq!(nnf(&mut a, w_expr, B_DEF)?.expr, w_want);
    let w_safe = BinderAssumptions::from_specs(vec![BinderSpec::new(SymCarrier::Int); 2]);
    let w_anf = anf(&mut a, w_expr, &w_safe, B_DEF)?;
    assert_eq!(a.carrier(w_anf.expr), Some(SymCarrier::Int));
    Ok(())
}

#[test]
fn zir_bidirectional_roundtrip_and_live_jit_execution_parity() -> TestRes {
    let mut interner = Interner::new();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_pos_int = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::one()),
    ));

    // 1. `((x: int, y: int[1..]) -> (x * y) div y)` -> `x` with live JIT parity.
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("dom_cancel"),
        &[
            ParamSpec::named(interner.intern("x"), f_int.clone()),
            ParamSpec::named(interner.intern("y"), f_pos_int),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, prod) = b.emit_prim(rid, PrimOp::Mul, &[ps[0], ps[1]], f_int.clone(), sp())?;
    let (_, quot) = b.emit_prim(rid, PrimOp::Div, &[prod, ps[1]], f_int.clone(), sp())?;
    b.set_region_results(rid, &[quot])?;
    let before_mod = b.finish();

    let mut arena = SymArena::new();
    let bundle = from_zir_region(&before_mod, rid, &mut arena)?;
    assert!(bundle.assumptions.is_nonzero(1));
    let simp = simplify(
        &mut arena,
        bundle.expr,
        &bundle.assumptions,
        AlgebraLaws::StrictIeee,
        B_DEF,
    )?;
    assert_eq!(simp.expr, arena.var(0, SymCarrier::Int));
    let after_mod = to_zir_region(
        &arena,
        simp.expr,
        &bundle.assumptions,
        interner.intern("dom_cancel_opt"),
        sp(),
    )?;
    let args1 = [OwnedWord::int(42), OwnedWord::int(7)];
    assert_eq!(eval_jit(&before_mod, &args1)?, "int:42");
    assert_eq!(eval_jit(&after_mod, &args1)?, "int:42");

    // 2. `((x: int) -> (x + 1)^2)` -> `x^2 + 2*x + 1` with live JIT parity.
    let mut b2 = ModuleBuilder::new();
    let (fid2, rid2, ps2) = b2.begin_function(
        interner.intern("poly_sq"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp(),
    )?;
    b2.set_entry(fid2);
    let (_, c1) = b2.emit_const(rid2, ConstVal::Int(Int::one()), f_int.clone(), sp())?;
    let (_, c2) = b2.emit_const(rid2, ConstVal::Int(Int::from(2)), f_int.clone(), sp())?;
    let (_, s) = b2.emit_prim(rid2, PrimOp::Add, &[ps2[0], c1], f_int.clone(), sp())?;
    let (_, p) = b2.emit_prim(rid2, PrimOp::Pow, &[s, c2], f_int.clone(), sp())?;
    b2.set_region_results(rid2, &[p])?;
    let before_sq = b2.finish();

    let b_sq = from_zir_region(&before_sq, rid2, &mut arena)?;
    let (poly_sq, exp_sq) = expand(&mut arena, b_sq.expr, AlgebraLaws::StrictIeee, B_DEF)?;
    assert_eq!(poly_sq.format_canonical(), "v0^2 + 2*v0 + 1");
    let after_sq = to_zir_region(
        &arena,
        exp_sq.expr,
        &b_sq.assumptions,
        interner.intern("poly_sq_exp"),
        sp(),
    )?;
    for x_val in [-5i64, 0, 5, 13] {
        let args = [OwnedWord::int(x_val)];
        assert_eq!(eval_jit(&before_sq, &args)?, eval_jit(&after_sq, &args)?);
    }

    // 3. Bit-word ZIR round-trip + Bool ZIR round-trip + ZIR refusal paths.
    let mut b3 = ModuleBuilder::new();
    let (fid3, rid3, ps3) = b3.begin_function(
        interner.intern("bit_dm"),
        &[ParamSpec::new(f_int.clone()), ParamSpec::new(f_int.clone())],
        true,
        sp(),
    )?;
    b3.set_entry(fid3);
    let (_, band) = b3.emit_prim(rid3, PrimOp::BitAnd, &[ps3[0], ps3[1]], f_int.clone(), sp())?;
    let (_, bnot) = b3.emit_prim(rid3, PrimOp::BitNot, &[band], f_int.clone(), sp())?;
    b3.set_region_results(rid3, &[bnot])?;
    let bit_mod = b3.finish();
    let bit_bundle = from_zir_region(&bit_mod, rid3, &mut arena)?;
    let bit_nnf = nnf(&mut arena, bit_bundle.expr, B_DEF)?;
    let bit_after = to_zir_region(
        &arena,
        bit_nnf.expr,
        &bit_bundle.assumptions,
        interner.intern("bit_dm_nnf"),
        sp(),
    )?;
    let bargs = [OwnedWord::int(0b1100), OwnedWord::int(0b1010)];
    assert_eq!(eval_jit(&bit_mod, &bargs)?, eval_jit(&bit_after, &bargs)?);

    assert!(matches!(
        from_zir_region(&bit_mod, RegionId(99), &mut arena),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));
    let mut b_imp = ModuleBuilder::new();
    let (_, rid_imp, ps_imp) = b_imp.begin_function(
        interner.intern("impure"),
        &[ParamSpec::new(f_int.clone().with_purity(Purity::Impure))],
        true,
        sp(),
    )?;
    b_imp.set_region_results(rid_imp, &[ps_imp[0]])?;
    assert!(matches!(
        from_zir_region(&b_imp.finish(), rid_imp, &mut arena),
        Err(SymRefusal::UnsupportedZirRegion { .. })
    ));
    let xf = arena.var(0, SymCarrier::F64);
    let exp_node = arena.exp(xf);
    assert!(matches!(
        to_zir_region(
            &arena,
            exp_node,
            &BinderAssumptions::new(),
            interner.intern("bad_exp"),
            sp()
        ),
        Err(SymRefusal::UnsupportedZirNode { .. })
    ));

    // 4. Euclidean `Int` `div` (`div_euclid`) & `mod` (`rem_positive`) live Cranelift JIT parity.
    for &(lhs, rhs, op, want_q) in &[
        (7i64, -3i64, PrimOp::Div, -2i64),
        (-7i64, -3i64, PrimOp::Div, 3i64),
        (-7i64, 3i64, PrimOp::Div, -3i64),
        (-7i64, 3i64, PrimOp::Mod, 2i64),
        (7i64, 3i64, PrimOp::Mod, 1i64),
    ] {
        let mut be = ModuleBuilder::new();
        let (fe, re, _) = be.begin_function(interner.intern("euc"), &[], true, sp())?;
        be.set_entry(fe);
        let (_, cl) = be.emit_const(re, ConstVal::Int(Int::from(lhs)), f_int.clone(), sp())?;
        let (_, cr) = be.emit_const(re, ConstVal::Int(Int::from(rhs)), f_int.clone(), sp())?;
        let (_, res) = be.emit_prim(re, op, &[cl, cr], f_int.clone(), sp())?;
        be.set_region_results(re, &[res])?;
        let before_euc = be.finish();
        let lifted = from_zir_region(&before_euc, re, &mut arena)?;
        let simp = simplify(
            &mut arena,
            lifted.expr,
            &lifted.assumptions,
            AlgebraLaws::StrictIeee,
            B_DEF,
        )?;
        assert_eq!(simp.expr, arena.i64(want_q));
        let after_euc = to_zir_region(
            &arena,
            simp.expr,
            &lifted.assumptions,
            interner.intern("euc_simp"),
            sp(),
        )?;
        validate_module(&after_euc)?;
        let want_str = format!("int:{want_q}");
        assert_eq!(eval_jit(&before_euc, &[])?, want_str);
        assert_eq!(eval_jit(&after_euc, &[])?, want_str);
    }
    // Negative-modulus `mod` (`rem_positive`) fails with `#divByZero` in JIT and refuses folding.
    let mut bn = ModuleBuilder::new();
    let (fn_id, rn, _) = bn.begin_function(interner.intern("neg_mod"), &[], true, sp())?;
    bn.set_entry(fn_id);
    let (_, c7) = bn.emit_const(rn, ConstVal::Int(Int::from(7)), f_int.clone(), sp())?;
    let (_, cm3) = bn.emit_const(rn, ConstVal::Int(Int::from(-3)), f_int.clone(), sp())?;
    let (_, rmod) = bn.emit_prim(rn, PrimOp::Mod, &[c7, cm3], f_int.clone(), sp())?;
    bn.set_region_results(rn, &[rmod])?;
    let neg_mod_mod = bn.finish();
    let jit_neg_mod = eval_jit(&neg_mod_mod, &[])?;
    assert!(
        jit_neg_mod.starts_with("atom:"),
        "expected failure atom, got {jit_neg_mod}"
    );
    let lifted_nm = from_zir_region(&neg_mod_mod, rn, &mut arena)?;
    assert!(matches!(
        simplify(
            &mut arena,
            lifted_nm.expr,
            &lifted_nm.assumptions,
            AlgebraLaws::StrictIeee,
            B_DEF,
        ),
        Err(SymRefusal::DivisionByZero)
    ));
    // Non-positive modulus `(-3)` must NEVER cancel `(x * (-3)) mod (-3) -> 0`!
    let (xi0, im3) = (arena.var(0, SymCarrier::Int), arena.i64(-3));
    let x_m3 = arena.mul(xi0, im3);
    let xm3_mod_m3 = arena.rem(x_m3, im3);
    assert_eq!(
        simplify(
            &mut arena,
            xm3_mod_m3,
            &BinderAssumptions::new(),
            AlgebraLaws::StrictIeee,
            B_DEF,
        )?
        .expr,
        xm3_mod_m3
    );
    Ok(())
}
