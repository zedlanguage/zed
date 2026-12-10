//! Exact 34-limb superaccumulator (`ExactSum`) and `FoldPolicy::Exact`
//! verification suite (`R3-04/par-fold`).
//!
//! Validates `ExactSum` bit-for-bit against an exact rational reference oracle
//! (`zed_num::Rat` + single nearest-even rounding via `rat_to_f64_round`) across
//! catastrophic cancellation, extreme exponent ranges (`2^-1074..=2^1023`),
//! subnormals, ties-to-even, mantissa carry, overflow to `±Inf`, zero sign rules,
//! `NaN` canonicalization, permutation invariance, `fold_values_prim`, and
//! `Term::Fold` closure evaluation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, ExactSum, FoldOp, FoldPolicy, KernelError, MemoryPorts, Prim, Term,
    TermArena, Value, eval_with_ports, fold_values_prim,
};
use zed_num::{CANON_F64_NAN_BITS, CanonF64, Int, Rat, rat_to_f64_round};

/// Exact mathematical reference oracle: converts each finite `f64` to an exact
/// dyadic [`Rat`], sums exactly, and rounds once to nearest-even `f64`.
fn exact_rat_sum_bits(xs: &[f64]) -> u64 {
    if xs.is_empty() {
        return (-0.0f64).to_bits();
    }
    let mut sum = Rat::zero();
    let mut all_neg_zero = true;
    for &x in xs {
        assert!(x.is_finite(), "oracle expects finite f64 inputs");
        let bits = x.to_bits();
        if bits != (-0.0f64).to_bits() {
            all_neg_zero = false;
        }
        let neg = (bits >> 63) != 0;
        let exp_bits = ((bits >> 52) & 0x7ff) as u32;
        let frac = bits & ((1u64 << 52) - 1);
        if exp_bits == 0 && frac == 0 {
            continue;
        }
        let (mant, exp2): (u64, i32) = if exp_bits == 0 {
            (frac, -1074)
        } else {
            ((1u64 << 52) | frac, (exp_bits as i32) - 1023 - 52)
        };
        let mut num = Int::from(mant);
        if neg {
            num = num.neg();
        }
        let term = if exp2 >= 0 {
            let scale = Int::pow2(exp2 as u16);
            Rat::from_int(num.mul(&scale))
        } else {
            let den = Int::pow2((-exp2) as u16);
            let Ok(r) = Rat::new(num, den) else {
                unreachable!("zero denominator");
            };
            r
        };
        sum = sum.add(&term);
    }
    if sum.is_zero() {
        return if all_neg_zero {
            (-0.0f64).to_bits()
        } else {
            0.0f64.to_bits()
        };
    }
    rat_to_f64_round(&sum).to_bits()
}

fn run_exact_sum(xs: &[f64]) -> u64 {
    let mut acc = ExactSum::new();
    for &x in xs {
        acc.push(x);
    }
    acc.finish().to_bits()
}

#[test]
fn exact_sum_matches_rational_oracle_across_extreme_exponents_and_ties() {
    assert_eq!(ExactSum::default(), ExactSum::new());
    assert_eq!(ExactSum::new().finish().to_bits(), (-0.0f64).to_bits());
    assert_eq!(FoldPolicy::Exact.to_tag(), 4);

    let min_sub = f64::from_bits(1);
    let max_sub = f64::from_bits((1u64 << 52) - 1);
    let min_norm = f64::MIN_POSITIVE;
    let ulp1 = f64::EPSILON; // 2^-52
    let half_ulp1 = ulp1 * 0.5; // 2^-53
    let qtr_ulp1 = ulp1 * 0.25; // 2^-54

    let vectors: &[(&str, Vec<f64>)] = &[
        ("empty", vec![]),
        ("neg_zeros", vec![-0.0, -0.0, -0.0]),
        ("mixed_zeros", vec![-0.0, 0.0, -0.0]),
        ("cancel_to_pos_zero", vec![1.0, -1.0, -0.0]),
        ("catastrophic_1e16", vec![1e16, 1.0, -1e16, 1.0]),
        ("extreme_1e308_1e_308", vec![1e308, 1e-308, -1e308, 1e-308]),
        (
            "extreme_subnormal",
            vec![f64::MAX, min_sub, -f64::MAX, min_sub],
        ),
        ("neg_subnormal_sum", vec![-min_sub, -min_sub, -min_sub]),
        ("subnormal_to_normal", vec![max_sub, min_sub]),
        ("subnormal_carry_neg", vec![-max_sub, -min_sub]),
        ("normal_down_to_sub", vec![min_norm, -min_sub]),
        // Ties-to-even: even lsb (1.0 + 0.5 ulp -> 1.0), odd lsb (1.0 + ulp + 0.5 ulp -> 1.0 + 2 ulp).
        ("tie_to_even_down", vec![1.0, half_ulp1]),
        ("tie_to_even_up", vec![1.0 + ulp1, half_ulp1]),
        ("tie_broken_by_sticky", vec![1.0, half_ulp1, min_sub]),
        ("tie_negative_down", vec![-1.0, -half_ulp1]),
        ("tie_negative_up", vec![-(1.0 + ulp1), -half_ulp1]),
        // Mantissa carry bumping biased exponent: (2 - 0.5 ulp) + 0.25 ulp + 0.25 ulp = 2.0.
        (
            "mantissa_carry_exp_bump",
            vec![2.0 - ulp1, half_ulp1, qtr_ulp1, min_sub],
        ),
        ("overflow_pos_inf", vec![f64::MAX, f64::MAX]),
        ("overflow_neg_inf", vec![-f64::MAX, -f64::MAX]),
        (
            "multi_scale_mixed",
            vec![
                1e200, 1e100, 1.0, 1e-100, -1e200, 1e-200, -1e100, min_sub, -1e-100,
            ],
        ),
    ];

    for (name, xs) in vectors {
        let want = exact_rat_sum_bits(xs);
        let fwd = run_exact_sum(xs);
        assert_eq!(fwd, want, "[{name}] forward ExactSum mismatch");

        // Permutation invariance: reversed and interleaved orders must be bit-identical.
        let rev: Vec<f64> = xs.iter().rev().copied().collect();
        assert_eq!(
            run_exact_sum(&rev),
            want,
            "[{name}] reversed ExactSum drift"
        );

        let mut alt = Vec::with_capacity(xs.len());
        let (mut l, mut r) = (0usize, xs.len());
        while l < r {
            alt.push(xs[l]);
            l += 1;
            if l < r {
                r -= 1;
                alt.push(xs[r]);
            }
        }
        assert_eq!(
            run_exact_sum(&alt),
            want,
            "[{name}] interleaved ExactSum drift"
        );
    }
}

#[test]
fn exact_sum_handles_infinities_and_canonical_nan() {
    let payload_nan = f64::from_bits(0x7ff8_0000_0000_cafe);
    assert_eq!(
        run_exact_sum(&[f64::INFINITY, 1.0, -1e300]),
        f64::INFINITY.to_bits()
    );
    assert_eq!(
        run_exact_sum(&[1.0, f64::INFINITY, f64::INFINITY]),
        f64::INFINITY.to_bits()
    );
    assert_eq!(
        run_exact_sum(&[f64::NEG_INFINITY, 1.0]),
        f64::NEG_INFINITY.to_bits()
    );
    assert_eq!(
        run_exact_sum(&[1.0, f64::NEG_INFINITY, f64::NEG_INFINITY]),
        f64::NEG_INFINITY.to_bits()
    );
    assert_eq!(
        run_exact_sum(&[f64::INFINITY, f64::NEG_INFINITY]),
        CANON_F64_NAN_BITS
    );
    assert_eq!(
        run_exact_sum(&[f64::NEG_INFINITY, f64::INFINITY]),
        CANON_F64_NAN_BITS
    );
    assert_eq!(run_exact_sum(&[1.0, payload_nan, 2.0]), CANON_F64_NAN_BITS);
    assert_eq!(
        run_exact_sum(&[payload_nan, f64::INFINITY]),
        CANON_F64_NAN_BITS
    );
    assert_eq!(
        run_exact_sum(&[f64::INFINITY, payload_nan]),
        CANON_F64_NAN_BITS
    );
}

#[test]
fn fold_values_prim_exact_accepts_f64_add_and_rejects_invalid_combinations() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    let vals = vec![
        Value::F64(CanonF64::new(1e308)),
        Value::F64(CanonF64::new(1e-308)),
        Value::F64(CanonF64::new(-1e308)),
        Value::F64(CanonF64::new(1e-308)),
    ];
    let res = fold_values_prim(Prim::Add, vals, None, FoldPolicy::Exact, atoms);
    assert_eq!(res, Ok(Value::F64(CanonF64::new(2e-308))));

    // Empty with None identity -> -0.0; empty with explicit f64 identity -> identity.
    let empty_none = fold_values_prim(Prim::Add, vec![], None, FoldPolicy::Exact, atoms);
    assert_eq!(empty_none, Ok(Value::F64(CanonF64::new(-0.0))));
    if let Ok(Value::F64(v)) = empty_none {
        assert_eq!(v.to_bits(), (-0.0f64).to_bits());
    }
    let id_v = Value::F64(CanonF64::new(3.5));
    assert_eq!(
        fold_values_prim(
            Prim::Add,
            vec![],
            Some(id_v.clone()),
            FoldPolicy::Exact,
            atoms
        ),
        Ok(id_v)
    );

    // Fail-closed rejections: non-Add prim, Int carrier, Int identity.
    assert_eq!(
        fold_values_prim(
            Prim::Mul,
            vec![Value::F64(CanonF64::new(2.0))],
            None,
            FoldPolicy::Exact,
            atoms,
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Mul })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Add,
            vec![Value::Int(Int::from(1))],
            None,
            FoldPolicy::Exact,
            atoms,
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Add,
            vec![],
            Some(Value::Int(Int::zero())),
            FoldPolicy::Exact,
            atoms,
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
}

#[test]
fn term_fold_closure_exact_evaluates_and_rejects_non_add_or_non_f64() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let (sa, sb) = (interner.intern("a"), interner.intern("b"));
    let mut arena = TermArena::new();

    let va = arena.alloc(Term::Var(sa));
    let vb = arena.alloc(Term::Var(sb));
    let add_ab = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![va, vb],
    });
    let lam_add = arena.alloc(Term::Lambda {
        params: vec![sa, sb],
        body: add_ab,
    });
    let add_ba = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vb, va],
    });
    let lam_add_rev = arena.alloc(Term::Lambda {
        params: vec![sa, sb],
        body: add_ba,
    });
    let mul_ab = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![va, vb],
    });
    let lam_mul = arena.alloc(Term::Lambda {
        params: vec![sa, sb],
        body: mul_ab,
    });

    let fam_f64 = Value::Family(BTreeMap::from([
        (Value::Int(Int::from(0)), Value::F64(CanonF64::new(1e16))),
        (Value::Int(Int::from(1)), Value::F64(CanonF64::new(1.0))),
        (Value::Int(Int::from(2)), Value::F64(CanonF64::new(-1e16))),
        (Value::Int(Int::from(3)), Value::F64(CanonF64::new(1.0))),
    ]));
    let src_f64 = arena.alloc(Term::Lit(fam_f64));
    let src_empty = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let src_int = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::Int(Int::from(7)),
    )]))));

    let eval_term = |arena: &TermArena, tid| {
        let mut env = BTreeMap::new();
        let mut ports = MemoryPorts::new();
        eval_with_ports(
            arena,
            tid,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default(),
        )
    };

    for func in [lam_add, lam_add_rev] {
        let f_ok = arena.alloc(Term::Fold {
            source: src_f64,
            op: FoldOp::Func {
                func,
                consumes_atoms: false,
            },
            identity: None,
            depth: 1,
            policy: FoldPolicy::Exact,
        });
        assert_eq!(eval_term(&arena, f_ok), Ok(Value::F64(CanonF64::new(2.0))));
    }

    let f_empty = arena.alloc(Term::Fold {
        source: src_empty,
        op: FoldOp::Func {
            func: lam_add,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Exact,
    });
    assert_eq!(
        eval_term(&arena, f_empty),
        Ok(Value::F64(CanonF64::new(-0.0)))
    );

    // Fail-closed: non-Add closure and Int elements rejected under FoldPolicy::Exact.
    let f_bad_op = arena.alloc(Term::Fold {
        source: src_f64,
        op: FoldOp::Func {
            func: lam_mul,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Exact,
    });
    assert_eq!(
        eval_term(&arena, f_bad_op),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    let f_bad_elem = arena.alloc(Term::Fold {
        source: src_int,
        op: FoldOp::Func {
            func: lam_add,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Exact,
    });
    assert_eq!(
        eval_term(&arena, f_bad_elem),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
}
