//! Exhaustive tests for `fold_plan` classification, policy selection/validation,
//! deterministic plan digests, and generic `fold_plan_exec` drivers.

use std::collections::BTreeSet;

use zed_opt::{
    AccumulatorSide, CanonicalTreeReducer, Determinism, FoldCarrier, FoldExecError, FoldIdentity,
    FoldPlan, FoldPlanError, FoldPolicy, MonoidOp, PolicyRequest, auto_policy, classify_monoid,
    execute_plan, fold_f64, reduce_canonical_tree, reduce_left_to_right, validate_policy,
};

const ALL_OPS: [MonoidOp; 10] = [
    MonoidOp::Add,
    MonoidOp::Mul,
    MonoidOp::And,
    MonoidOp::Or,
    MonoidOp::BitAnd,
    MonoidOp::BitOr,
    MonoidOp::BitXor,
    MonoidOp::Concat,
    MonoidOp::Min,
    MonoidOp::Max,
];

const ALL_CARRIERS: [FoldCarrier; 8] = [
    FoldCarrier::Int,
    FoldCarrier::Rat,
    FoldCarrier::Bool,
    FoldCarrier::F64,
    FoldCarrier::F32,
    FoldCarrier::Str,
    FoldCarrier::Bytes,
    FoldCarrier::Array,
];

const ALL_POLICIES: [FoldPolicy; 5] = [
    FoldPolicy::CanonicalTree,
    FoldPolicy::CompensatedFloat,
    FoldPolicy::ExactAccumulator,
    FoldPolicy::LeftToRight,
    FoldPolicy::UnorderedAssociative,
];

#[test]
fn classify_monoid_covers_full_op_carrier_matrix() {
    let mut supported = 0usize;
    let mut unsupported = 0usize;
    for op in ALL_OPS {
        for carrier in ALL_CARRIERS {
            match classify_monoid(op, carrier) {
                Ok(spec) => {
                    supported += 1;
                    assert_eq!(spec.op, op);
                    assert_eq!(spec.carrier, carrier);
                    let expect_exact =
                        carrier.is_exact() || matches!(op, MonoidOp::Min | MonoidOp::Max);
                    assert_eq!(spec.props.exact, expect_exact, "{op:?}/{carrier:?}");
                    match op {
                        MonoidOp::Add => assert_eq!(
                            spec.identity,
                            match carrier {
                                FoldCarrier::Int => FoldIdentity::IntZero,
                                FoldCarrier::Rat => FoldIdentity::RatZero,
                                FoldCarrier::F64 | FoldCarrier::F32 => FoldIdentity::FloatNegZero,
                                _ => FoldIdentity::NoIdentity,
                            }
                        ),
                        MonoidOp::Mul => assert_eq!(
                            spec.identity,
                            match carrier {
                                FoldCarrier::Int => FoldIdentity::IntOne,
                                FoldCarrier::Rat => FoldIdentity::RatOne,
                                FoldCarrier::F64 | FoldCarrier::F32 => FoldIdentity::FloatOne,
                                _ => FoldIdentity::NoIdentity,
                            }
                        ),
                        MonoidOp::BitAnd => assert_eq!(spec.identity, FoldIdentity::IntMinusOne),
                        MonoidOp::BitOr | MonoidOp::BitXor => {
                            assert_eq!(spec.identity, FoldIdentity::IntZero);
                        }
                        MonoidOp::And => assert_eq!(spec.identity, FoldIdentity::BoolTrue),
                        MonoidOp::Or => assert_eq!(spec.identity, FoldIdentity::BoolFalse),
                        MonoidOp::Concat => {
                            assert!(!spec.props.commutative);
                            assert!(spec.props.associative);
                        }
                        MonoidOp::Min | MonoidOp::Max => {
                            assert_eq!(spec.identity, FoldIdentity::NoIdentity);
                            assert!(
                                spec.props.idempotent
                                    && spec.props.commutative
                                    && spec.props.associative
                            );
                        }
                    }
                }
                Err(err) => {
                    unsupported += 1;
                    assert_eq!(err, FoldPlanError::UnsupportedCombiner { op, carrier });
                }
            }
        }
    }
    // 4 Add + 4 Mul + 2 Bool + 3 Bitwise + 3 Concat + 6 Min + 6 Max = 28 supported pairs.
    assert_eq!(supported, 28);
    assert_eq!(supported + unsupported, ALL_OPS.len() * ALL_CARRIERS.len());
}

#[test]
fn policy_auto_selection_and_validation_enforces_determinism_contract() {
    for op in ALL_OPS {
        for carrier in ALL_CARRIERS {
            let Ok(spec) = classify_monoid(op, carrier) else {
                continue;
            };
            for det in [Determinism::BitIdentical, Determinism::Nondeterministic] {
                let auto = auto_policy(&spec, det);
                assert!(
                    validate_policy(&spec, auto, det).is_ok(),
                    "{op:?}/{carrier:?}/{det:?}"
                );
                let plan = FoldPlan::new(op, carrier, PolicyRequest::Auto, det);
                assert!(plan.is_ok_and(|p| p.policy == auto));
            }
            // Compensated and ExactAccumulator allowed ONLY on F64 + Add.
            let is_f64_add = op == MonoidOp::Add && carrier == FoldCarrier::F64;
            for p in [FoldPolicy::CompensatedFloat, FoldPolicy::ExactAccumulator] {
                assert_eq!(
                    validate_policy(&spec, p, Determinism::BitIdentical).is_ok(),
                    is_f64_add,
                    "{op:?}/{carrier:?}/{p:?}"
                );
            }
        }
    }

    // IEEE Add/Mul reject UnorderedAssociative under BitIdentical, accept under Nondeterministic.
    for (op, c) in [
        (MonoidOp::Add, FoldCarrier::F64),
        (MonoidOp::Mul, FoldCarrier::F64),
        (MonoidOp::Add, FoldCarrier::F32),
        (MonoidOp::Mul, FoldCarrier::F32),
    ] {
        assert_eq!(
            FoldPlan::new(op, c, PolicyRequest::Auto, Determinism::BitIdentical).map(|p| p.policy),
            Ok(FoldPolicy::CanonicalTree)
        );
        assert_eq!(
            FoldPlan::new(op, c, PolicyRequest::Auto, Determinism::Nondeterministic)
                .map(|p| p.policy),
            Ok(FoldPolicy::UnorderedAssociative)
        );
        assert!(matches!(
            FoldPlan::new(
                op,
                c,
                PolicyRequest::Explicit(FoldPolicy::UnorderedAssociative),
                Determinism::BitIdentical
            ),
            Err(FoldPlanError::PolicyRejected { .. })
        ));
    }

    // Non-commutative Concat rejects UnorderedAssociative even under Nondeterministic.
    for c in [FoldCarrier::Str, FoldCarrier::Bytes, FoldCarrier::Array] {
        assert_eq!(
            FoldPlan::new(
                MonoidOp::Concat,
                c,
                PolicyRequest::Auto,
                Determinism::Nondeterministic
            )
            .map(|p| p.policy),
            Ok(FoldPolicy::CanonicalTree)
        );
        assert!(matches!(
            FoldPlan::new(
                MonoidOp::Concat,
                c,
                PolicyRequest::Explicit(FoldPolicy::UnorderedAssociative),
                Determinism::Nondeterministic
            ),
            Err(FoldPlanError::PolicyRejected { .. })
        ));
    }

    // IEEE Min/Max select an operand (never round) -> UnorderedAssociative even under BitIdentical.
    for (op, c) in [
        (MonoidOp::Min, FoldCarrier::F64),
        (MonoidOp::Max, FoldCarrier::F32),
    ] {
        assert_eq!(
            FoldPlan::new(op, c, PolicyRequest::Auto, Determinism::BitIdentical).map(|p| p.policy),
            Ok(FoldPolicy::UnorderedAssociative)
        );
    }
}

#[test]
fn plan_digests_are_collision_free_across_every_distinct_plan() {
    let mut seen = BTreeSet::new();
    let mut count = 0usize;
    for op in ALL_OPS {
        for carrier in ALL_CARRIERS {
            let Ok(spec) = classify_monoid(op, carrier) else {
                continue;
            };
            for policy in ALL_POLICIES {
                if validate_policy(&spec, policy, Determinism::Nondeterministic).is_err() {
                    continue;
                }
                for side in [AccumulatorSide::Left, AccumulatorSide::Right] {
                    for init_is_identity in [false, true] {
                        let plan = FoldPlan::from_spec(
                            spec,
                            PolicyRequest::Explicit(policy),
                            Determinism::Nondeterministic,
                        )
                        .expect("validated policy")
                        .with_shape(side, init_is_identity);
                        assert!(seen.insert(plan.digest()), "digest collision for {plan:?}");
                        count += 1;
                    }
                }
            }
        }
    }
    assert!(count > 300);
}

#[test]
fn generic_executors_preserve_canonical_parenthesization_sides_and_errors() {
    fn join_expr(a: String, b: String) -> Result<String, &'static str> {
        if a == "ERR" || b == "ERR" {
            return Err("boom");
        }
        Ok(format!("({a}+{b})"))
    }
    fn concat_str(mut a: String, b: String) -> Result<String, &'static str> {
        if a == "ERR" || b == "ERR" {
            return Err("boom");
        }
        a.push_str(&b);
        Ok(a)
    }

    let empty = CanonicalTreeReducer::<String>::default();
    assert!(empty.is_empty());
    assert_eq!(empty.current_prefix(&mut join_expr), Ok(None));
    assert_eq!(empty.finish(&mut join_expr), Ok(None));

    // Verify exact `design/03-03 §3.4` binary-decomposition parenthesization for n = 1..=7.
    let tree_expr = |n: usize| -> String {
        let items: Vec<String> = (0..n).map(|i| format!("x{i}")).collect();
        reduce_canonical_tree(items, join_expr)
            .expect("infallible")
            .expect("non-empty")
    };
    assert_eq!(tree_expr(1), "x0");
    assert_eq!(tree_expr(2), "(x0+x1)");
    assert_eq!(tree_expr(3), "((x0+x1)+x2)");
    assert_eq!(tree_expr(4), "((x0+x1)+(x2+x3))");
    assert_eq!(tree_expr(5), "(((x0+x1)+(x2+x3))+x4)");
    assert_eq!(tree_expr(6), "(((x0+x1)+(x2+x3))+(x4+x5))");
    assert_eq!(tree_expr(7), "(((x0+x1)+(x2+x3))+((x4+x5)+x6))");
    assert_eq!(
        reduce_canonical_tree(Vec::<String>::new(), join_expr),
        Ok(None)
    );
    assert_eq!(
        reduce_canonical_tree(vec!["x0".to_owned(), "ERR".to_owned()], join_expr),
        Err("boom")
    );

    // Prefix scan checks intermediate states without consuming the reducer.
    let mut scan = CanonicalTreeReducer::new();
    for (idx, expect) in [
        "x0",
        "(x0+x1)",
        "((x0+x1)+x2)",
        "((x0+x1)+(x2+x3))",
        "(((x0+x1)+(x2+x3))+x4)",
    ]
    .into_iter()
    .enumerate()
    {
        scan.push(format!("x{idx}"), &mut join_expr).expect("push");
        assert!(!scan.is_empty());
        assert_eq!(
            scan.current_prefix(&mut join_expr)
                .expect("prefix")
                .as_deref(),
            Some(expect)
        );
    }
    let mut uneven = CanonicalTreeReducer::new();
    uneven.push("a".to_owned(), &mut join_expr).expect("a");
    uneven.push("b".to_owned(), &mut join_expr).expect("b");
    uneven.push("ERR".to_owned(), &mut join_expr).expect("err");
    assert_eq!(uneven.current_prefix(&mut join_expr), Err("boom"));
    assert_eq!(uneven.clone().finish(&mut join_expr), Err("boom"));
    assert_eq!(uneven.push("d".to_owned(), &mut join_expr), Err("boom"));

    // Left-to-right reducer (empty, success, and error through the same monomorphization).
    assert_eq!(
        reduce_left_to_right(Vec::<String>::new(), concat_str),
        Ok(None)
    );
    assert_eq!(
        reduce_left_to_right(
            vec!["a".to_owned(), "b".to_owned(), "c".to_owned()],
            concat_str
        ),
        Ok(Some("abc".to_owned()))
    );
    assert_eq!(
        reduce_left_to_right(vec!["a".to_owned(), "ERR".to_owned()], concat_str),
        Err("boom")
    );

    // Non-commutative string concat under Left vs Right side and LeftToRight vs CanonicalTree.
    let concat_tree = FoldPlan::new(
        MonoidOp::Concat,
        FoldCarrier::Str,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )
    .expect("concat tree");
    let concat_ltr = FoldPlan::new(
        MonoidOp::Concat,
        FoldCarrier::Str,
        PolicyRequest::Explicit(FoldPolicy::LeftToRight),
        Determinism::BitIdentical,
    )
    .expect("concat ltr");

    for side in [AccumulatorSide::Left, AccumulatorSide::Right] {
        for init in [None, Some("Z".to_owned())] {
            for items in [vec![], vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]] {
                let p_ltr = concat_ltr.with_shape(side, init.is_none());
                let p_tree = concat_tree.with_shape(side, init.is_none());
                let r_ltr = execute_plan(&p_ltr, items.clone(), init.clone(), concat_str);
                let r_tree = execute_plan(&p_tree, items, init.clone(), concat_str);
                assert_eq!(r_ltr, r_tree, "side={side:?} init={init:?}");
            }
        }
    }

    // Combiner errors and f64-only policy rejection through the exact same `concat_str` fn.
    let err_items = vec!["a".to_owned(), "ERR".to_owned()];
    assert_eq!(
        execute_plan(
            &concat_ltr,
            err_items.clone(),
            Some("Z".to_owned()),
            concat_str
        ),
        Err(FoldExecError::Combine("boom"))
    );
    let right_ltr = concat_ltr.with_shape(AccumulatorSide::Right, false);
    assert_eq!(
        execute_plan(
            &right_ltr,
            err_items.clone(),
            Some("Z".to_owned()),
            concat_str
        ),
        Err(FoldExecError::Combine("boom"))
    );
    assert_eq!(
        execute_plan(&concat_tree, err_items, None, concat_str),
        Err(FoldExecError::Combine("boom"))
    );
    let f64_comp = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::F64,
        PolicyRequest::Explicit(FoldPolicy::CompensatedFloat),
        Determinism::BitIdentical,
    )
    .expect("comp");
    assert_eq!(
        execute_plan(&f64_comp, vec!["1".to_owned()], None, concat_str),
        Err(FoldExecError::RequiresF64Executor(
            FoldPolicy::CompensatedFloat
        ))
    );

    let mut comp_tree = zed_opt::NeumaierF64Tree::new();
    for x in [1e16, 1.0, -1e16] {
        comp_tree.push(x);
    }
    assert_eq!(
        comp_tree.finish().expect("compensated").to_bits(),
        1.0f64.to_bits()
    );

    // Exercise Clone/Debug/Display derives on public executor types and error variants.
    fn clone_generic<T: Clone>(x: &T) -> T {
        x.clone()
    }
    let cloned_reducer = clone_generic(&uneven);
    assert!(!format!("{cloned_reducer:?}").is_empty());
    let mut f64_tree = zed_opt::CanonicalF64Tree::new(|a, b| a + b);
    f64_tree.push(1.0);
    let f64_tree_copy = clone_generic(&f64_tree);
    assert!(!format!("{f64_tree_copy:?}").is_empty());
    let comp_copy = clone_generic(&comp_tree);
    assert!(!format!("{comp_copy:?}").is_empty());
    let combine_err: FoldExecError<&str> = FoldExecError::Combine("boom");
    let req_err: FoldExecError<&str> =
        FoldExecError::RequiresF64Executor(FoldPolicy::CompensatedFloat);
    assert_eq!(combine_err.clone(), combine_err);
    assert!(!format!("{combine_err} {combine_err:?} {req_err} {req_err:?}").is_empty());

    // `fold_f64` rejects non-F64 plans and hand-crafted invalid policies.
    assert!(matches!(
        fold_f64(&concat_tree, &[1.0], None),
        Err(FoldPlanError::CarrierMismatch {
            expected: FoldCarrier::F64,
            found: FoldCarrier::Str
        })
    ));
    let mut bad_mul_plan = FoldPlan::new(
        MonoidOp::Mul,
        FoldCarrier::F64,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )
    .expect("mul");
    bad_mul_plan.policy = FoldPolicy::CompensatedFloat;
    assert!(matches!(
        fold_f64(&bad_mul_plan, &[1.0, 2.0], None),
        Err(FoldPlanError::PolicyRejected { .. })
    ));
    bad_mul_plan.spec.op = MonoidOp::Concat;
    assert!(matches!(
        fold_f64(&bad_mul_plan, &[1.0], None),
        Err(FoldPlanError::UnsupportedCombiner { .. })
    ));
}
