#![forbid(unsafe_code)]
//! Integration tests, Perceus RC balance verification, α-invariance checks,
//! 100,000-deep constant-stack proof, functor/fusion laws, and negative controls
//! for constant-stack Euler-tour ZIR lowering (`R4-02a/fold-map-rec`).

use std::error::Error;

use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, ConstVal, EulerFieldVal, EulerMemberSpec, EulerNodeId, EulerOpKind, EulerScalar,
    EulerSlotKind, EulerTourPlan, EulerTreeArena, EulerVariantSpec, NodeKind, PrimOp, RecZirError,
    ZirError, ZirRecFoldOp, ZirRecMapOp, ZirType, alpha_hash_module, eval_euler_fold,
    eval_euler_fold_with_stats, eval_euler_map, eval_fused_map_fold, lower_rec_fold_to_zir,
    lower_rec_map_to_zir, plan_module_rc, validate_euler_plan, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn expect_err<T>(res: Result<T, RecZirError>) -> Result<RecZirError, Box<dyn Error>> {
    match res {
        Ok(_) => Err("expected Err(RecZirError), got Ok".into()),
        Err(e) => Ok(e),
    }
}

fn build_expr_fold_op(interner: &mut Interner) -> ZirRecFoldOp {
    let expr = interner.intern("Expr");
    let lit = interner.intern("lit");
    let add = interner.intern("add");
    ZirRecFoldOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: expr,
            variants: vec![
                EulerVariantSpec {
                    tag: lit,
                    slots: vec![EulerSlotKind::ScalarPayload(ZirType::Int)],
                },
                EulerVariantSpec {
                    tag: add,
                    slots: vec![
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                    ],
                },
            ],
            result_ty: ZirType::Int,
        }],
        parallel_independent_children: true,
        fused_map_params: Vec::new(),
    }
}

fn build_tree_map_op(interner: &mut Interner) -> ZirRecMapOp {
    let tree = interner.intern("Tree");
    let leaf = interner.intern("leaf");
    let branch = interner.intern("branch");
    let param_a = interner.intern("A");
    ZirRecMapOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: tree,
            variants: vec![
                EulerVariantSpec {
                    tag: leaf,
                    slots: vec![EulerSlotKind::MappedParam {
                        param: param_a,
                        src_ty: ZirType::Int,
                        dst_ty: ZirType::Int,
                    }],
                },
                EulerVariantSpec {
                    tag: branch,
                    slots: vec![
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                    ],
                },
            ],
            result_ty: ZirType::Unknown,
        }],
        mapped_params: vec![param_a],
        parallel_independent_children: true,
    }
}

#[test]
fn lower_single_fold_passes_validate_alpha_hash_and_perceus_rc_balance() -> TestRes {
    let mut interner = Interner::new();
    let op = build_expr_fold_op(&mut interner);
    let ir = lower_rec_fold_to_zir(&op, &mut interner)?;

    assert_eq!(ir.plan.op_kind, EulerOpKind::Fold);
    assert!(ir.plan.stack_bound.is_constant_stack());
    assert!(ir.has_zero_recursive_calls());
    assert!(ir.verify_digest(&interner));
    assert!(validate_module(&ir.module).is_ok());

    let rc_plan = plan_module_rc(&ir.module)?;
    assert!(verify_rc_balance(&ir.module, &rc_plan).is_ok());

    // Alpha-invariance: renaming function names preserves module α-hash and digest.
    let h1 = alpha_hash_module(&ir.module, &interner)?;
    let mut renamed = ir.clone();
    let alt_name = interner.intern("renamed_driver");
    if let Some(f) = renamed.module.funcs.get_mut(renamed.driver_fn) {
        f.name = alt_name;
    }
    let h2 = alpha_hash_module(&renamed.module, &interner)?;
    assert_eq!(h1, h2);
    assert!(renamed.verify_digest(&interner));

    // Tampering with plan metadata invalidates digest.
    let mut tampered = ir;
    tampered.plan.parallel_independent_children = false;
    assert!(!tampered.plan.verify_digest(&interner));
    assert!(!tampered.verify_digest(&interner));
    Ok(())
}

#[test]
fn lower_mutual_fold_and_fused_map_fold_pass_rc_balance() -> TestRes {
    let mut interner = Interner::new();
    let expr = interner.intern("Expr");
    let stmt = interner.intern("Stmt");
    let lit = interner.intern("lit");
    let blk = interner.intern("blk");
    let eval = interner.intern("eval");
    let seq = interner.intern("seq");
    let param_a = interner.intern("A");

    let mutual_op = ZirRecFoldOp {
        root_member: 0,
        members: vec![
            EulerMemberSpec {
                name: expr,
                variants: vec![
                    EulerVariantSpec {
                        tag: lit,
                        slots: vec![EulerSlotKind::MappedParam {
                            param: param_a,
                            src_ty: ZirType::Int,
                            dst_ty: ZirType::Int,
                        }],
                    },
                    EulerVariantSpec {
                        tag: blk,
                        slots: vec![EulerSlotKind::RecursiveChild { member_idx: 1 }],
                    },
                ],
                result_ty: ZirType::Int,
            },
            EulerMemberSpec {
                name: stmt,
                variants: vec![
                    EulerVariantSpec {
                        tag: eval,
                        slots: vec![EulerSlotKind::RecursiveChild { member_idx: 0 }],
                    },
                    EulerVariantSpec {
                        tag: seq,
                        slots: vec![
                            EulerSlotKind::RecursiveChild { member_idx: 1 },
                            EulerSlotKind::RecursiveChild { member_idx: 1 },
                        ],
                    },
                ],
                result_ty: ZirType::Bool,
            },
        ],
        parallel_independent_children: true,
        fused_map_params: vec![param_a],
    };

    let ir = lower_rec_fold_to_zir(&mutual_op, &mut interner)?;
    assert_eq!(ir.plan.op_kind, EulerOpKind::FusedMapFold);
    assert!(ir.has_zero_recursive_calls());
    assert!(ir.verify_digest(&interner));
    let rc_plan = plan_module_rc(&ir.module)?;
    assert!(verify_rc_balance(&ir.module, &rc_plan).is_ok());
    Ok(())
}

#[test]
fn lower_regular_map_passes_validate_and_perceus_rc_balance() -> TestRes {
    let mut interner = Interner::new();
    let map_op = build_tree_map_op(&mut interner);
    let ir = lower_rec_map_to_zir(&map_op, &mut interner)?;
    assert_eq!(ir.plan.op_kind, EulerOpKind::Map);
    assert!(ir.has_zero_recursive_calls());
    assert!(ir.verify_digest(&interner));
    let rc_plan = plan_module_rc(&ir.module)?;
    assert!(verify_rc_balance(&ir.module, &rc_plan).is_ok());
    Ok(())
}

#[test]
fn constant_stack_100k_deep_list_fold_map_and_fusion_never_overflow() -> TestRes {
    let mut interner = Interner::new();
    let list_name = interner.intern("List");
    let nil_tag = interner.intern("nil");
    let cons_tag = interner.intern("cons");
    let param_a = interner.intern("A");

    let map_op = ZirRecMapOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: list_name,
            variants: vec![
                EulerVariantSpec {
                    tag: nil_tag,
                    slots: Vec::new(),
                },
                EulerVariantSpec {
                    tag: cons_tag,
                    slots: vec![
                        EulerSlotKind::MappedParam {
                            param: param_a,
                            src_ty: ZirType::Int,
                            dst_ty: ZirType::Int,
                        },
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                    ],
                },
            ],
            result_ty: ZirType::Int,
        }],
        mapped_params: vec![param_a],
        parallel_independent_children: true,
    };
    let plan = EulerTourPlan::new_map(map_op, &interner)?;

    let depth: i64 = 100_000;
    let mut arena = EulerTreeArena::with_capacity((depth as usize) + 1);
    let mut cur = arena.alloc(0, nil_tag, Vec::new());
    for i in (1..=depth).rev() {
        cur = arena.alloc(
            0,
            cons_tag,
            vec![
                EulerFieldVal::Scalar(EulerScalar::Int(i)),
                EulerFieldVal::Child(cur),
            ],
        );
    }
    assert_eq!(arena.len(), (depth as usize) + 1);
    assert!(!arena.is_empty());

    let (sum, stats) = eval_euler_fold_with_stats(&plan, &arena, cur, |_m, tag, scalars, kids| {
        if tag == nil_tag {
            0i64
        } else {
            let EulerScalar::Int(v) = scalars[0] else {
                return 0;
            };
            v + kids[0]
        }
    })?;
    assert_eq!(sum, depth * (depth + 1) / 2);
    assert_eq!(stats.nodes_visited, (depth as usize) + 1);
    assert!(stats.max_work_stack >= depth as usize);

    let sub_depth: i64 = 20_000;
    let mut sub_arena = EulerTreeArena::with_capacity((sub_depth as usize) + 1);
    let mut sub_root = sub_arena.alloc(0, nil_tag, Vec::new());
    for i in (1..=sub_depth).rev() {
        sub_root = sub_arena.alloc(
            0,
            cons_tag,
            vec![
                EulerFieldVal::Scalar(EulerScalar::Int(i)),
                EulerFieldVal::Child(sub_root),
            ],
        );
    }
    let f = |_p, s: &EulerScalar| match s {
        EulerScalar::Int(v) => EulerScalar::Int(v * 2 + 1),
        other => other.clone(),
    };
    let g = |_p, s: &EulerScalar| match s {
        EulerScalar::Int(v) => EulerScalar::Int(v + 3),
        other => other.clone(),
    };
    let alg = |_m: u32, tag, scalars: &[EulerScalar], kids: &[i64]| {
        if tag == nil_tag {
            0i64
        } else {
            let EulerScalar::Int(v) = scalars[0] else {
                return 0;
            };
            v + kids[0]
        }
    };

    let (id_arena, id_root) = eval_euler_map(&plan, &sub_arena, sub_root, |_p, s| s.clone())?;
    assert_eq!(
        eval_euler_fold(&plan, &id_arena, id_root, alg)?,
        eval_euler_fold(&plan, &sub_arena, sub_root, alg)?
    );

    let (m1, r1) = eval_euler_map(&plan, &sub_arena, sub_root, f)?;
    let (m2, r2) = eval_euler_map(&plan, &m1, r1, g)?;
    let (mc, rc) = eval_euler_map(&plan, &sub_arena, sub_root, |p, s| g(p, &f(p, s)))?;
    assert_eq!(
        eval_euler_fold(&plan, &m2, r2, alg)?,
        eval_euler_fold(&plan, &mc, rc, alg)?
    );

    let two_pass = eval_euler_fold(&plan, &m1, r1, alg)?;
    let fused = eval_fused_map_fold(&plan, &sub_arena, sub_root, f, alg)?;
    assert_eq!(two_pass, fused);
    Ok(())
}

#[test]
fn rec_zir_validation_and_eval_negative_controls_and_hash_coverage() -> TestRes {
    let mut interner = Interner::new();
    let m0 = interner.intern("M0");
    let v0 = interner.intern("v0");
    let p0 = interner.intern("P0");
    let p1 = interner.intern("P1");

    let err = expect_err(EulerTourPlan::new_fold(
        ZirRecFoldOp {
            root_member: 0,
            members: Vec::new(),
            parallel_independent_children: true,
            fused_map_params: Vec::new(),
        },
        &interner,
    ))?;
    assert_eq!(err, RecZirError::EmptyMembers);
    assert!(!err.to_string().is_empty());

    let valid_member = EulerMemberSpec {
        name: m0,
        variants: vec![EulerVariantSpec {
            tag: v0,
            slots: Vec::new(),
        }],
        result_ty: ZirType::Int,
    };
    let err = expect_err(EulerTourPlan::new_fold(
        ZirRecFoldOp {
            root_member: 3,
            members: vec![valid_member.clone()],
            parallel_independent_children: true,
            fused_map_params: Vec::new(),
        },
        &interner,
    ))?;
    assert!(matches!(
        err,
        RecZirError::InvalidRootMember { root: 3, .. }
    ));
    assert!(!err.to_string().is_empty());

    let err = expect_err(EulerTourPlan::new_fold(
        ZirRecFoldOp {
            root_member: 0,
            members: vec![valid_member.clone(), valid_member.clone()],
            parallel_independent_children: true,
            fused_map_params: Vec::new(),
        },
        &interner,
    ))?;
    assert_eq!(err, RecZirError::DuplicateMember(m0));
    assert!(!err.to_string().is_empty());

    let err = expect_err(EulerTourPlan::new_fold(
        ZirRecFoldOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: m0,
                variants: Vec::new(),
                result_ty: ZirType::Int,
            }],
            parallel_independent_children: true,
            fused_map_params: Vec::new(),
        },
        &interner,
    ))?;
    assert_eq!(err, RecZirError::EmptyVariants(m0));
    assert!(!err.to_string().is_empty());

    let err = expect_err(EulerTourPlan::new_fold(
        ZirRecFoldOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: m0,
                variants: vec![
                    EulerVariantSpec {
                        tag: v0,
                        slots: Vec::new(),
                    },
                    EulerVariantSpec {
                        tag: v0,
                        slots: Vec::new(),
                    },
                ],
                result_ty: ZirType::Int,
            }],
            parallel_independent_children: true,
            fused_map_params: Vec::new(),
        },
        &interner,
    ))?;
    assert_eq!(
        err,
        RecZirError::DuplicateVariant {
            member: m0,
            variant: v0
        }
    );
    assert!(!err.to_string().is_empty());

    let err = expect_err(EulerTourPlan::new_fold(
        ZirRecFoldOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: m0,
                variants: vec![EulerVariantSpec {
                    tag: v0,
                    slots: vec![EulerSlotKind::RecursiveChild { member_idx: 9 }],
                }],
                result_ty: ZirType::Int,
            }],
            parallel_independent_children: true,
            fused_map_params: Vec::new(),
        },
        &interner,
    ))?;
    assert!(matches!(
        err,
        RecZirError::UnknownMemberTarget { target: 9, .. }
    ));
    assert!(!err.to_string().is_empty());

    let err = expect_err(EulerTourPlan::new_map(
        ZirRecMapOp {
            root_member: 0,
            members: vec![valid_member.clone()],
            mapped_params: Vec::new(),
            parallel_independent_children: true,
        },
        &interner,
    ))?;
    assert_eq!(err, RecZirError::EmptyMapParams);
    assert!(!err.to_string().is_empty());

    let err = expect_err(EulerTourPlan::new_map(
        ZirRecMapOp {
            root_member: 0,
            members: vec![valid_member],
            mapped_params: vec![p0, p0],
            parallel_independent_children: true,
        },
        &interner,
    ))?;
    assert_eq!(err, RecZirError::DuplicateMapParam(p0));
    assert!(!err.to_string().is_empty());

    let err = expect_err(EulerTourPlan::new_map(
        ZirRecMapOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: m0,
                variants: vec![EulerVariantSpec {
                    tag: v0,
                    slots: vec![EulerSlotKind::MappedParam {
                        param: p1,
                        src_ty: ZirType::Int,
                        dst_ty: ZirType::Int,
                    }],
                }],
                result_ty: ZirType::Int,
            }],
            mapped_params: vec![p0],
            parallel_independent_children: true,
        },
        &interner,
    ))?;
    assert_eq!(
        err,
        RecZirError::UnknownMappedSlotParam {
            member: m0,
            variant: v0,
            param: p1
        }
    );
    assert!(!err.to_string().is_empty());

    let rich_ty = ZirType::Function {
        params: vec![
            ZirType::Unit,
            ZirType::Bool,
            ZirType::Rat,
            ZirType::F64,
            ZirType::F32,
            ZirType::Str,
            ZirType::Bytes,
            ZirType::Atom(Some(v0)),
            ZirType::Atom(None),
            ZirType::State(m0),
            ZirType::Tuple(vec![ZirType::Int]),
            ZirType::Record(vec![(v0, ZirType::Int)]),
            ZirType::Union(vec![ZirType::Int, ZirType::Bool]),
            ZirType::Array(Box::new(ZirType::Int)),
            ZirType::Set(Box::new(ZirType::Int)),
            ZirType::Range(Box::new(ZirType::Int)),
            ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Unknown)),
        ],
        results: vec![ZirType::Int],
    };
    let rich_plan = EulerTourPlan::new_fold(
        ZirRecFoldOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: m0,
                variants: vec![EulerVariantSpec {
                    tag: v0,
                    slots: vec![EulerSlotKind::ScalarPayload(rich_ty)],
                }],
                result_ty: ZirType::Int,
            }],
            parallel_independent_children: true,
            fused_map_params: Vec::new(),
        },
        &interner,
    )?;
    assert!(validate_euler_plan(&rich_plan).is_ok());
    assert!(rich_plan.verify_digest(&interner));

    let empty_arena = EulerTreeArena::new();
    assert!(empty_arena.is_empty());
    let eval_err = expect_err(eval_euler_fold(
        &rich_plan,
        &empty_arena,
        EulerNodeId(0),
        |_, _, _, _| 0i64,
    ))?;
    assert!(matches!(eval_err, RecZirError::EvalMismatch(_)));
    assert!(!eval_err.to_string().is_empty());

    let zir_err: RecZirError = ZirError::EdgeFactTableMismatch {
        values: 1,
        facts: 0,
    }
    .into();
    assert!(!zir_err.to_string().is_empty());

    let rc_err: RecZirError = zed_zir::RcPlanError::MissingRegionPlan {
        region: zed_zir::RegionId(0),
    }
    .into();
    assert!(!rc_err.to_string().is_empty());

    let mut bad_ir = lower_rec_fold_to_zir(&build_expr_fold_op(&mut interner), &mut interner)?;
    for (_, node) in bad_ir.module.nodes.iter_enumerated_mut() {
        if let zed_zir::NodeKind::Apply { target } = &mut node.kind {
            *target = zed_zir::ApplyTarget::Direct(bad_ir.driver_fn);
            break;
        }
    }
    assert!(!bad_ir.has_zero_recursive_calls());

    let mixed_tag = interner.intern("mixed");
    let mixed_plan = EulerTourPlan::new_map(
        ZirRecMapOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: m0,
                variants: vec![
                    EulerVariantSpec {
                        tag: v0,
                        slots: vec![EulerSlotKind::ScalarPayload(ZirType::Int)],
                    },
                    EulerVariantSpec {
                        tag: mixed_tag,
                        slots: vec![
                            EulerSlotKind::ScalarPayload(ZirType::Int),
                            EulerSlotKind::MappedParam {
                                param: p0,
                                src_ty: ZirType::Int,
                                dst_ty: ZirType::Int,
                            },
                            EulerSlotKind::RecursiveChild { member_idx: 0 },
                        ],
                    },
                ],
                result_ty: ZirType::Int,
            }],
            mapped_params: vec![p0],
            parallel_independent_children: true,
        },
        &interner,
    )?;

    let mut arena = EulerTreeArena::new();
    let leaf = arena.alloc(0, v0, vec![EulerFieldVal::Scalar(EulerScalar::Int(5))]);
    let root = arena.alloc(
        0,
        mixed_tag,
        vec![
            EulerFieldVal::Scalar(EulerScalar::Int(10)),
            EulerFieldVal::Scalar(EulerScalar::Int(2)),
            EulerFieldVal::Child(leaf),
        ],
    );
    let (mapped_arena, mapped_root) = eval_euler_map(&mixed_plan, &arena, root, |_, s| match s {
        EulerScalar::Int(x) => EulerScalar::Int(x * 3),
        other => other.clone(),
    })?;
    let fused = eval_fused_map_fold(
        &mixed_plan,
        &arena,
        root,
        |_, s| match s {
            EulerScalar::Int(x) => EulerScalar::Int(x * 3),
            other => other.clone(),
        },
        |_, tag, scalars, kids| {
            if tag == v0 {
                let EulerScalar::Int(x) = scalars[0] else {
                    return 0;
                };
                x
            } else {
                let (EulerScalar::Int(a), EulerScalar::Int(b)) = (&scalars[0], &scalars[1]) else {
                    return 0;
                };
                a + b + kids[0]
            }
        },
    )?;
    assert_eq!(fused, 10 + 6 + 5);
    assert_eq!(mapped_arena.len(), 2);
    assert!(mapped_arena.get(mapped_root).is_some());

    let mut bad_arity = EulerTreeArena::new();
    let ba_root = bad_arity.alloc(0, v0, Vec::new());
    let bm_root = bad_arity.alloc(9, v0, Vec::new());
    let bt_root = bad_arity.alloc(0, p1, Vec::new());
    assert!(matches!(
        eval_euler_fold(&mixed_plan, &bad_arity, ba_root, |_, _, _, _| 0i64),
        Err(RecZirError::EvalMismatch(_))
    ));
    assert!(matches!(
        eval_euler_fold(&mixed_plan, &bad_arity, bm_root, |_, _, _, _| 0i64),
        Err(RecZirError::EvalMismatch(_))
    ));
    assert!(matches!(
        eval_euler_fold(&mixed_plan, &bad_arity, bt_root, |_, _, _, _| 0i64),
        Err(RecZirError::EvalMismatch(_))
    ));
    let mut bad_child = EulerTreeArena::new();
    let bc_root = bad_child.alloc(
        0,
        mixed_tag,
        vec![
            EulerFieldVal::Scalar(EulerScalar::Int(1)),
            EulerFieldVal::Scalar(EulerScalar::Int(2)),
            EulerFieldVal::Scalar(EulerScalar::Int(3)),
        ],
    );
    assert!(matches!(
        eval_euler_fold(&mixed_plan, &bad_child, bc_root, |_, _, _, _| 0i64),
        Err(RecZirError::EvalMismatch(_))
    ));
    let mut bad_scalar_slot = EulerTreeArena::new();
    bad_scalar_slot.alloc(0, v0, vec![EulerFieldVal::Scalar(EulerScalar::Unit)]);
    let bs_leaf = bad_scalar_slot.alloc(0, v0, vec![EulerFieldVal::Child(EulerNodeId(0))]);
    assert!(matches!(
        eval_euler_map(&mixed_plan, &bad_scalar_slot, bs_leaf, |_, s| s.clone()),
        Err(RecZirError::EvalMismatch(_))
    ));
    assert!(matches!(
        eval_fused_map_fold(
            &mixed_plan,
            &bad_scalar_slot,
            bs_leaf,
            |_, s| s.clone(),
            |_, _, _, _| 0i64,
        ),
        Err(RecZirError::EvalMismatch(_))
    ));
    let mut empty_plan = mixed_plan.clone();
    empty_plan.members.clear();
    assert!(matches!(
        eval_euler_fold(&empty_plan, &arena, root, |_, _, _, _| 0i64),
        Err(RecZirError::EmptyMembers)
    ));
    assert!(matches!(
        eval_euler_map(&empty_plan, &arena, root, |_, s| s.clone()),
        Err(RecZirError::EmptyMembers)
    ));
    assert!(matches!(
        eval_fused_map_fold(
            &empty_plan,
            &arena,
            root,
            |_, s| s.clone(),
            |_, _, _, _| 0i64
        ),
        Err(RecZirError::EmptyMembers)
    ));
    assert!(matches!(
        eval_euler_map(&mixed_plan, &empty_arena, EulerNodeId(0), |_, s| s.clone()),
        Err(RecZirError::EvalMismatch(_))
    ));
    assert!(matches!(
        eval_fused_map_fold(
            &mixed_plan,
            &empty_arena,
            EulerNodeId(0),
            |_, s| s.clone(),
            |_, _, _, _| 0i64,
        ),
        Err(RecZirError::EvalMismatch(_))
    ));
    Ok(())
}

#[test]
fn lower_op_kinds_emit_callable_dispatch_atom_is_and_exact_atom_types() -> TestRes {
    let mut interner = Interner::new();
    let list_sym = interner.intern("List");
    let nil_tag = interner.intern("nil");
    let single_tag = interner.intern("single");
    let cons_tag = interner.intern("cons");
    let param_a = interner.intern("A");

    let fold_op = build_expr_fold_op(&mut interner);
    let fold_ir = lower_rec_fold_to_zir(&fold_op, &mut interner)?;
    let map_op = build_tree_map_op(&mut interner);
    let map_ir = lower_rec_map_to_zir(&map_op, &mut interner)?;
    let fused_op = ZirRecFoldOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: list_sym,
            variants: vec![
                EulerVariantSpec {
                    tag: nil_tag,
                    slots: Vec::new(),
                },
                EulerVariantSpec {
                    tag: single_tag,
                    slots: vec![EulerSlotKind::ScalarPayload(ZirType::Int)],
                },
                EulerVariantSpec {
                    tag: cons_tag,
                    slots: vec![
                        EulerSlotKind::MappedParam {
                            param: param_a,
                            src_ty: ZirType::Int,
                            dst_ty: ZirType::Bool,
                        },
                        EulerSlotKind::ScalarPayload(ZirType::Int),
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                    ],
                },
            ],
            result_ty: ZirType::Int,
        }],
        parallel_independent_children: true,
        fused_map_params: vec![param_a],
    };
    let fused_ir = lower_rec_fold_to_zir(&fused_op, &mut interner)?;

    let check_module = |ir: &zed_zir::EulerLoweredIr,
                        expected_driver_params: usize,
                        min_indirect: usize|
     -> TestRes {
        let driver = ir.module.funcs.get(ir.driver_fn).ok_or("missing driver")?;
        let driver_body = ir.module.regions.get(driver.body).ok_or("missing body")?;
        assert_eq!(driver_body.params.len(), expected_driver_params);

        let mut atom_is_count = 0usize;
        let mut atom_tag_count = 0usize;
        let mut map_get_count = 0usize;
        let mut indirect_count = 0usize;
        let mut atom_typed_count = 0usize;
        for (nid, node) in ir.module.nodes.iter_enumerated() {
            match node.kind {
                NodeKind::Prim(PrimOp::AtomIs(_)) => atom_is_count += 1,
                NodeKind::Prim(PrimOp::AtomTag) => atom_tag_count += 1,
                NodeKind::Prim(PrimOp::MapGet) => map_get_count += 1,
                NodeKind::Gamma { .. } => {
                    let ins = ir.module.node_inputs(nid).ok_or("missing gamma inputs")?;
                    let pred_f = ir.module.edge_fact(ins[0]).ok_or("missing pred fact")?;
                    assert!(
                        matches!(pred_f.ty, ZirType::Bool | ZirType::Int),
                        "Gamma selector must be Bool or Int, never raw AtomTag: {:?}",
                        pred_f.ty
                    );
                }
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } => indirect_count += 1,
                NodeKind::Prim(PrimOp::AtomWrap(tag)) => {
                    let outs = ir.module.node_outputs(nid).ok_or("missing outs")?;
                    let fact = ir.module.edge_fact(outs[0]).ok_or("missing fact")?;
                    assert_eq!(fact.ty, ZirType::Atom(Some(tag)));
                    atom_typed_count += 1;
                }
                NodeKind::Const(cid) => {
                    if let Some(ConstVal::Atom(tag)) = ir.module.consts.get(cid) {
                        let outs = ir.module.node_outputs(nid).ok_or("missing outs")?;
                        let fact = ir.module.edge_fact(outs[0]).ok_or("missing fact")?;
                        assert_eq!(fact.ty, ZirType::Atom(Some(*tag)));
                        atom_typed_count += 1;
                    }
                }
                _ => {}
            }
        }
        assert!(
            atom_is_count >= 1 || (atom_tag_count >= 1 && map_get_count >= 1),
            "must dispatch tags via O(1) AtomIs (V<=2) or O(log V) AtomTag+MapGet (V>=3)"
        );
        assert!(indirect_count >= min_indirect);
        assert!(atom_typed_count >= 2);
        let rc = plan_module_rc(&ir.module)?;
        verify_rc_balance(&ir.module, &rc)?;
        Ok(())
    };

    check_module(&fold_ir, 2, 2)?;
    check_module(&map_ir, 2, 1)?;
    check_module(&fused_ir, 3, 4)?;
    Ok(())
}

#[test]
fn has_zero_recursive_calls_detects_enter_self_loop_and_mutual_cycles() -> TestRes {
    let mut interner = Interner::new();
    let base_ir = lower_rec_fold_to_zir(&build_expr_fold_op(&mut interner), &mut interner)?;
    assert!(base_ir.has_zero_recursive_calls());

    // Helper: rewrite the first node in `src`'s body region into a direct Apply targeting `dst`.
    let inject_call =
        |ir: &mut zed_zir::EulerLoweredIr, src: zed_zir::FuncId, dst: zed_zir::FuncId| {
            if let Some(body) = ir.module.funcs.get(src).map(|f| f.body)
                && let Some(nid) = ir
                    .module
                    .regions
                    .get(body)
                    .and_then(|r| r.nodes.first().copied())
                && let Some(node) = ir.module.nodes.get_mut(nid)
            {
                node.kind = NodeKind::Apply {
                    target: ApplyTarget::Direct(dst),
                };
            }
        };

    let (enter_fn, exit_fn) = (base_ir.enter_fn, base_ir.exit_fn);

    // 1. enter_fn -> enter_fn self-loop
    let mut self_loop = base_ir.clone();
    inject_call(&mut self_loop, enter_fn, enter_fn);
    assert!(!self_loop.has_zero_recursive_calls());

    // 2. enter_fn <-> exit_fn mutual recursion cycle
    let mut mutual = base_ir;
    inject_call(&mut mutual, enter_fn, exit_fn);
    inject_call(&mut mutual, exit_fn, enter_fn);
    assert!(!mutual.has_zero_recursive_calls());
    Ok(())
}

#[test]
fn dual_interner_shifted_symids_and_permuted_records_are_alpha_invariant() -> TestRes {
    let make_op = |interner: &mut Interner, flip_record: bool| -> ZirRecFoldOp {
        let tree = interner.intern("Tree");
        let leaf = interner.intern("leaf");
        let node = interner.intern("node");
        let param_a = interner.intern("A");
        let fx = interner.intern("x");
        let fy = interner.intern("y");
        let rec_fields = if flip_record {
            vec![(fy, ZirType::Bool), (fx, ZirType::Int)]
        } else {
            vec![(fx, ZirType::Int), (fy, ZirType::Bool)]
        };
        ZirRecFoldOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: tree,
                variants: vec![
                    EulerVariantSpec {
                        tag: leaf,
                        slots: vec![
                            EulerSlotKind::MappedParam {
                                param: param_a,
                                src_ty: ZirType::Record(rec_fields.clone()),
                                dst_ty: ZirType::Int,
                            },
                            EulerSlotKind::ScalarPayload(ZirType::Record(rec_fields)),
                        ],
                    },
                    EulerVariantSpec {
                        tag: node,
                        slots: vec![
                            EulerSlotKind::RecursiveChild { member_idx: 0 },
                            EulerSlotKind::RecursiveChild { member_idx: 0 },
                        ],
                    },
                ],
                result_ty: ZirType::Int,
            }],
            parallel_independent_children: true,
            fused_map_params: vec![param_a],
        }
    };

    let mut ia = Interner::new();
    let op_a = make_op(&mut ia, false);
    let plan_a = EulerTourPlan::new_fold(op_a.clone(), &ia)?;
    let ir_a = lower_rec_fold_to_zir(&op_a, &mut ia)?;

    let mut ib = Interner::new();
    for i in 0..17 {
        let _ = ib.intern(&format!("noise_shift_{i}"));
    }
    let op_b = make_op(&mut ib, true);
    let plan_b = EulerTourPlan::new_fold(op_b.clone(), &ib)?;
    let ir_b = lower_rec_fold_to_zir(&op_b, &mut ib)?;

    assert_ne!(op_a.members[0].name, op_b.members[0].name);
    assert_eq!(plan_a.digest, plan_b.digest);
    assert_eq!(ir_a.digest, ir_b.digest);
    assert!(ir_a.verify_digest(&ia));
    assert!(ir_b.verify_digest(&ib));
    Ok(())
}

#[test]
fn euler_arena_rejects_self_and_forward_children() {
    let mut arena = EulerTreeArena::new();
    let tag = Interner::new().intern("node");
    for child in [EulerNodeId(0), EulerNodeId(1)] {
        let invalid = arena.alloc(0, tag, vec![EulerFieldVal::Child(child)]);
        assert!(arena.get(invalid).is_none());
        assert!(arena.is_empty());
    }
}

#[test]
fn euler_tour_rejects_shared_subtrees() -> TestRes {
    let mut interner = Interner::new();
    let op = build_expr_fold_op(&mut interner);
    let ir = lower_rec_fold_to_zir(&op, &mut interner)?;
    let leaf_tag = op.members[0].variants[0].tag;
    let pair_tag = op.members[0].variants[1].tag;
    let mut arena = EulerTreeArena::new();
    let leaf = arena.alloc(
        0,
        leaf_tag,
        vec![EulerFieldVal::Scalar(EulerScalar::Int(2))],
    );
    let parent = arena.alloc(
        0,
        pair_tag,
        vec![EulerFieldVal::Child(leaf), EulerFieldVal::Child(leaf)],
    );
    assert!(matches!(
        eval_euler_fold(&ir.plan, &arena, parent, |_, _, _, _| 0),
        Err(RecZirError::EvalMismatch("tree contains a shared child"))
    ));
    Ok(())
}
