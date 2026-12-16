//! Final targeted branch coverage for the last 5 Slice B1 production files:
//! `inexact/eval_expr.rs`, `tensor/{ast_bridge,ops}.rs`,
//! `unit_check/{ast_bridge_walk,user_facet}.rs`.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    reason = "integration test assertions"
)]

use zed_check::facet::{CheckerStageProfile, FiniteFacetSpec, ProofGrade};
use zed_check::inexact::analyze_unit_precision;
use zed_check::tensor::{
    EntrywiseOp, ScalarScaleOp, ShapeAxis, ShapeUnifier, SizeExpr, TensorCarrier, TensorShape,
    TensorType, check_ast_tensor_shapes, check_tensor_cross, check_tensor_dot,
    check_tensor_entrywise, check_tensor_inv, check_tensor_matmul, check_tensor_neg,
    check_tensor_norm, check_tensor_scalar_scale, check_tensor_solve,
};
use zed_check::unit_check::{
    E_UNIT_USER_FACET_LAW, Unit, UnitCheckEnv, UserFacetChecker, check_ast_unit_annotations,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_domains::shapes::AffineSize;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::ast::{
    AstArena, BoundaryItem, Decl, DisplayExpr, ElseArm, Expr, FieldUpdate, IndexKey, InitTarget,
    InterfaceMember, MatchArm, Param, Pat, PushTarget, Stmt, Type, TypeArg,
};
use zed_types::{
    FacetDef, FacetDefInput, FacetKind, FacetOpBinary, FacetOpUnary, FacetRegistry, FacetTarget,
    FiniteLattice, PrintedForm, ReductionDef, ReductionDefInput, TransferClass, TypeChangeKind,
};

fn sp() -> Span {
    Span::synthetic()
}

fn shape_static(extents: &[usize]) -> TensorShape {
    TensorShape {
        axes: extents
            .iter()
            .map(|&n| ShapeAxis {
                name: None,
                extent: SizeExpr::from_usize(n),
            })
            .collect(),
    }
}

#[test]
fn close_inexact_eval_expr_and_user_facet_final_branches() {
    // 1. inexact/eval_expr.rs: ReadFacet ("exact" + non-exact facet)
    let mut interner = Interner::new();
    let src = "f(x: f64) -> f64 {\n\
                 a = x::exact;\n\
                 b = x::units;\n\
                 return b;\n\
               }\n";
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    let _ = analyze_unit_precision(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );

    // 2. unit_check/user_facet.rs: reg.register_reduction error path (unregistered facet ID)
    let mut reg = FacetRegistry::with_prelude();
    let checker = UserFacetChecker::with_prelude(&reg);
    let mk_spec = |name: &str| {
        let def = FacetDef::new(FacetDefInput {
            name: name.into(),
            kind: FacetKind::Evidence,
            transfer_class: TransferClass::EvidenceHint,
            lattice: FiniteLattice::chain(vec!["bot".into(), "top".into()]).expect("chain"),
            has_holds: true,
            printed_form: PrintedForm::With,
            targets: FacetTarget::VALUE,
            type_change: TypeChangeKind::Identity,
            removable: false,
            repeatable: false,
        })
        .expect("facet def");
        FiniteFacetSpec {
            def,
            values: vec![false, true],
            domain_complete: true,
            holds: Some(Box::new(|e, &b| if e == 0 { !b } else { true })),
            eval_unary: Box::new(|op, &b| if op == FacetOpUnary::Not { !b } else { b }),
            eval_binary: Box::new(|op, &a, &b| match op {
                FacetOpBinary::And => a && b,
                FacetOpBinary::Or => a || b,
                _ => a,
            }),
            transfer_unary: Box::new(|op, a| if op == FacetOpUnary::Not { 1 } else { a }),
            transfer_binary: Box::new(|op, a, b| match op {
                FacetOpBinary::And if a == 0 || b == 0 => 0,
                FacetOpBinary::Or if a == 0 && b == 0 => 0,
                _ => 1,
            }),
            project1: None,
            project2: None,
            shares: None,
        }
    };
    let unreg_a = mk_spec("b1_unreg_a");
    let unreg_b = mk_spec("b1_unreg_b");
    let red = ReductionDef::new(ReductionDefInput {
        name: "b1_unreg_red".into(),
        of: unreg_a.def.id,
        from: unreg_b.def.id,
        of_len: 2,
        from_len: 2,
        table: vec![0, 0, 0, 1],
    })
    .expect("red");
    let stage = CheckerStageProfile {
        name: "b1_unreg_stage".into(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Proved,
        span: sp(),
    };
    let err = checker
        .register_user_reduction(&mut reg, red, &unreg_a, &unreg_b, &stage)
        .unwrap_err();
    assert_eq!(err[0].code, E_UNIT_USER_FACET_LAW);
}

#[test]
fn close_tensor_ops_validation_and_unit_error_regions() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let s = sp();
    let mut u = ShapeUnifier::new();
    let m = env.resolve_unit_text("m", &mut interner, s).expect("m");
    let deg_c = env
        .resolve_unit_text("degC", &mut interner, s)
        .expect("degC");

    let ok_v2 = TensorType::plain(TensorCarrier::F64, shape_static(&[2]));
    let ok_v3 = TensorType::plain(TensorCarrier::F64, shape_static(&[3]));
    let ok_m22 = TensorType::plain(TensorCarrier::F64, shape_static(&[2, 2]));
    let bad_lum_v2 = TensorType {
        carrier: TensorCarrier::F64,
        shape: shape_static(&[2]),
        leaf_unit: Unit::one(),
        level_units: vec![],
    };
    let bad_lum_v3 = TensorType {
        carrier: TensorCarrier::F64,
        shape: shape_static(&[3]),
        leaf_unit: Unit::one(),
        level_units: vec![],
    };
    let bad_lum_m22 = TensorType {
        carrier: TensorCarrier::F64,
        shape: shape_static(&[2, 2]),
        leaf_unit: Unit::one(),
        level_units: vec![],
    };
    let neg_shape = TensorShape {
        axes: vec![ShapeAxis {
            name: None,
            extent: SizeExpr::Affine(AffineSize::constant(Int::from(-1_i64))),
        }],
    };
    let neg_t = TensorType {
        carrier: TensorCarrier::F64,
        shape: neg_shape,
        leaf_unit: Unit::one(),
        level_units: vec![None],
    };

    assert!(
        check_tensor_entrywise(
            &mut u,
            &env,
            EntrywiseOp::Add,
            &bad_lum_v2,
            &ok_v2,
            &interner,
            s
        )
        .is_err()
    );
    assert!(
        check_tensor_entrywise(
            &mut u,
            &env,
            EntrywiseOp::Add,
            &ok_v2,
            &bad_lum_v2,
            &interner,
            s
        )
        .is_err()
    );
    assert!(check_tensor_neg(&neg_t, s).is_err());
    assert!(check_tensor_neg(&bad_lum_v2, s).is_err());
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &neg_t,
            TensorCarrier::F64,
            &m,
            s
        )
        .is_err()
    );
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::LeftMul,
            &bad_lum_v2,
            TensorCarrier::F64,
            &m,
            s
        )
        .is_err()
    );
    assert!(
        check_tensor_scalar_scale(
            &env,
            ScalarScaleOp::RightMul,
            &ok_v2,
            TensorCarrier::F64,
            &deg_c,
            s
        )
        .is_err()
    );
    assert!(check_tensor_matmul(&mut u, &env, &bad_lum_m22, &ok_m22, &interner, s).is_err());
    assert!(check_tensor_matmul(&mut u, &env, &ok_m22, &bad_lum_m22, &interner, s).is_err());
    assert!(check_tensor_dot(&mut u, &env, &bad_lum_v2, &ok_v2, &interner, s).is_err());
    assert!(check_tensor_dot(&mut u, &env, &ok_v2, &bad_lum_v2, &interner, s).is_err());
    assert!(check_tensor_norm(&env, &bad_lum_v2, &interner, s).is_err());
    assert!(check_tensor_cross(&mut u, &env, &bad_lum_v3, &ok_v3, &interner, s).is_err());
    assert!(check_tensor_cross(&mut u, &env, &ok_v3, &bad_lum_v3, &interner, s).is_err());
    assert!(check_tensor_inv(&mut u, &env, &bad_lum_m22, s).is_err());
    assert!(check_tensor_solve(&mut u, &env, &bad_lum_m22, &ok_v2, &interner, s).is_err());
    assert!(check_tensor_solve(&mut u, &env, &ok_m22, &bad_lum_v2, &interner, s).is_err());
}

#[test]
fn close_tensor_and_unit_ast_bridge_walk_variants() {
    let mut interner = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut interner).expect("prelude");
    let mut ast = AstArena::new();
    let x = interner.intern("x");
    let f64_sym = interner.intern("f64");
    let one_e = ast.alloc_expr(Expr::Float(interner.intern("1.0")), sp());
    let ty_f64 = ast.alloc_type(Type::Name(vec![f64_sym]), sp());
    let pat_w = ast.alloc_pat(Pat::Wild, sp());

    let else_e = ast.alloc_expr(
        Expr::Else {
            expr: one_e,
            arms: vec![ElseArm {
                pat: Some(pat_w),
                body: one_e,
                span: sp(),
            }],
        },
        sp(),
    );
    let match_e = ast.alloc_expr(
        Expr::Match {
            scrutinee: one_e,
            arms: vec![MatchArm {
                pat: pat_w,
                guard: Some(one_e),
                body: one_e,
                span: sp(),
            }],
        },
        sp(),
    );
    let with_e = ast.alloc_expr(
        Expr::With {
            base: one_e,
            updates: vec![FieldUpdate {
                path: vec![x],
                value: one_e,
                span: sp(),
            }],
        },
        sp(),
    );
    let disp_empty = ast.alloc_expr(Expr::Display(DisplayExpr::Empty), sp());
    let disp_set = ast.alloc_expr(Expr::Display(DisplayExpr::Set(vec![one_e])), sp());
    let keys = vec![
        IndexKey::Bound {
            name: x,
            iter: one_e,
            span: sp(),
        },
        IndexKey::Expr {
            expr: one_e,
            span: sp(),
        },
    ];
    let bnd = vec![BoundaryItem {
        name: x,
        keys: vec![IndexKey::Expr {
            expr: one_e,
            span: sp(),
        }],
        value: one_e,
        span: sp(),
    }];
    let pt = PushTarget {
        path: vec![x],
        port: None,
        keys: vec![one_e],
    };

    let stmts = vec![
        ast.alloc_stmt(Stmt::Expr(else_e), sp()),
        ast.alloc_stmt(Stmt::Expr(match_e), sp()),
        ast.alloc_stmt(Stmt::Expr(with_e), sp()),
        ast.alloc_stmt(Stmt::Expr(disp_empty), sp()),
        ast.alloc_stmt(Stmt::Expr(disp_set), sp()),
        ast.alloc_stmt(
            Stmt::Push {
                target: pt.clone(),
                value: one_e,
            },
            sp(),
        ),
        ast.alloc_stmt(
            Stmt::IndexedDef {
                name: x,
                keys: keys.clone(),
                value: one_e,
                boundaries: bnd.clone(),
            },
            sp(),
        ),
        ast.alloc_stmt(
            Stmt::Initial {
                target: InitTarget::Indexed {
                    name: x,
                    keys: keys.clone(),
                },
                value: one_e,
                carry_forward: false,
            },
            sp(),
        ),
    ];
    let blk = ast.alloc_expr(
        Expr::Block {
            stmts,
            tail: Some(one_e),
        },
        sp(),
    );

    let p = Param {
        name: x,
        ty: Some(ty_f64),
        default: Some(one_e),
        span: sp(),
    };
    let d_fn = ast.alloc_decl(
        Decl::Function {
            local: false,
            name: x,
            params: vec![p],
            ret_ty: Some(ty_f64),
            body: blk,
            tests: vec![],
        },
        sp(),
    );
    let d_sig = ast.alloc_decl(
        Decl::Signature {
            local: false,
            name: x,
            ty: ty_f64,
        },
        sp(),
    );
    let d_iface = ast.alloc_decl(
        Decl::Interface {
            local: false,
            name: x,
            type_params: vec![],
            members: vec![
                InterfaceMember::Field {
                    name: x,
                    ty: ty_f64,
                    span: sp(),
                },
                InterfaceMember::Import {
                    path: vec![x],
                    args: vec![TypeArg {
                        name: None,
                        ty: ty_f64,
                    }],
                    span: sp(),
                },
                InterfaceMember::Law {
                    name: x,
                    params: vec![p],
                    body: one_e,
                    span: sp(),
                },
            ],
        },
        sp(),
    );
    let d_law = ast.alloc_decl(
        Decl::Law {
            local: false,
            name: x,
            params: vec![p],
            body: one_e,
            proof: Some(one_e),
        },
        sp(),
    );
    let d_proof = ast.alloc_decl(
        Decl::Proof {
            local: false,
            name: Some(x),
            params: vec![p],
            body: one_e,
        },
        sp(),
    );
    let d_idx = ast.alloc_decl(
        Decl::IndexedDef {
            local: false,
            name: x,
            keys,
            value: one_e,
            boundaries: bnd,
        },
        sp(),
    );
    let d_push = ast.alloc_decl(
        Decl::Push {
            target: pt,
            value: one_e,
        },
        sp(),
    );

    let decls = vec![d_fn, d_sig, d_iface, d_law, d_proof, d_idx, d_push];
    let _ = check_ast_tensor_shapes(&mut env, &ast, &decls, &mut interner);
    let _ = check_ast_unit_annotations(&mut env, &ast, &decls, &mut interner);
}
