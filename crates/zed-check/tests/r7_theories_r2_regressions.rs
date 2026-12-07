//! Round-2 regression suite for `zed_check::theories` (`R7-03b/theories`):
//! - P0-2: Semantic soundness of theory morphisms (alpha-equiv law transport,
//!   nested `Let` scoping, arrow/guard compatibility, `@erased` predicates).
//! - P0-3: Ambient law grade enforcement in `LawRewrite`/`LawUse`, `ReflectHint`
//!   non-`Proved` (`Obligated`) Layer-2 grade, and duplicate binder rejection.
//! - P0-4: Multi-import renaming (`op_renames` + `law_renames`, arrow guards,
//!   law kinds/premises/conclusions) and canonical `zed_types::format_type`
//!   interface-digest hashing across independent `TypeArena` instances.
//! - Complete standard ring axioms in `non_comm_ring_theory` / `field_theory`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::theories::{
    ArrowRequirement, ChainDerivation, ChainLinkKind, ChainRelation, ChainStep,
    E_CHAIN_INVALID_STEP, E_THEORY_DUPLICATE_MEMBER, E_THEORY_MORPHISM_INVALID, TheoryBinOp,
    TheoryDecl, TheoryEvidenceGrade, TheoryExpr, TheoryImport, TheoryLaw, TheoryLawKind,
    TheoryMorphismSpec, TheoryOpSpec, TheoryParamBinding, TheoryPath, TheoryPredicateSpec,
    TheoryRegistry, TheoryRewriteDir, TheorySurfaceOp, TheoryUnOp, check_theory_morphism,
    comm_ring_theory, elaborate_theory_op, expr_digest, field_theory, monoid_theory,
    non_comm_ring_theory, semigroup_theory, verify_chain_derivation,
};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_dig(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn plain_op(name: SymId, arity: u16, p_ty: TypeId, r_ty: TypeId, sp: Span) -> TheoryOpSpec {
    TheoryOpSpec {
        name,
        arity,
        arrows: vec![ArrowRequirement {
            param_types: vec![p_ty; usize::from(arity)],
            guard: None,
            ret_type: r_ty,
            is_failure_arrow: false,
        }],
        referenced_ops: Vec::new(),
        span: sp,
    }
}

#[test]
fn p0_2_morphism_semantic_soundness_and_alpha_equivalence() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let int_ty = arena.int_ty;
    let t_sym = interner.intern("T");

    let mut reg = TheoryRegistry::new();
    let sg = reg
        .register_theory(
            semigroup_theory(int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let ncr = reg
        .register_theory(
            non_comm_ring_theory(int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let cr = reg
        .register_theory(comm_ring_theory(ncr, &mut interner, sp), &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;

    // 1. Forged morphism mapping `Commutative` target law to `Associative` source law MUST fail!
    let combine = interner.intern("combine");
    let comm_sg_decl = TheoryDecl {
        name: interner.intern("CommSemigroup"),
        type_params: vec![t_sym],
        imports: vec![TheoryImport::plain(sg, sp)],
        ops: Vec::new(),
        erased_predicates: Vec::new(),
        laws: vec![TheoryLaw {
            name: interner.intern("combine_comm"),
            kind: TheoryLawKind::Commutative(combine),
            binders: vec![interner.intern("x"), interner.intern("y")],
            premises: Vec::new(),
            conclusion: TheoryExpr::eq(
                TheoryExpr::call(
                    combine,
                    vec![
                        TheoryExpr::var(interner.intern("x")),
                        TheoryExpr::var(interner.intern("y")),
                    ],
                ),
                TheoryExpr::call(
                    combine,
                    vec![
                        TheoryExpr::var(interner.intern("y")),
                        TheoryExpr::var(interner.intern("x")),
                    ],
                ),
            ),
            span: sp,
        }],
        span: sp,
    };
    let comm_sg = reg
        .register_theory(comm_sg_decl, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;

    let forged = TheoryMorphismSpec {
        name: interner.intern("forged_sg_to_comm"),
        source: sg,
        target: comm_sg,
        op_map: vec![(combine, combine)],
        law_transport: vec![
            (
                interner.intern("combine_assoc"),
                interner.intern("combine_assoc"),
            ),
            (
                interner.intern("combine_comm"),
                interner.intern("combine_assoc"),
            ),
        ],
        span: sp,
    };
    assert!(matches!(
        check_theory_morphism(&reg, &forged, &interner),
        Err(ref v) if v[0].code() == E_THEORY_MORPHISM_INVALID
    ));

    // Valid morphism CommRing -> CommSemigroup via `mul` (binders `[a, b]` vs `[x, y]` alpha-match!)
    let valid_mul = TheoryMorphismSpec {
        name: interner.intern("mult_comm_sg"),
        source: cr,
        target: comm_sg,
        op_map: vec![(combine, interner.intern("mul"))],
        law_transport: vec![
            (
                interner.intern("combine_assoc"),
                interner.intern("mul_assoc"),
            ),
            (interner.intern("combine_comm"), interner.intern("mul_comm")),
        ],
        span: sp,
    };
    assert!(check_theory_morphism(&reg, &valid_mul, &interner).is_ok());

    // 2. Rich alpha-equiv check covering Val, Var (bound + free), Unary, Binary, If, Tuple, Call, Let,
    //    premises, arrow guards, and `@erased` predicates.
    let (op_s, op_d, z_s, z_d, p_ok, p_bad) = (
        interner.intern("src_op"),
        interner.intern("dst_op"),
        interner.intern("src_z"),
        interner.intern("dst_z"),
        interner.intern("pred_ok"),
        interner.intern("pred_bad"),
    );
    let (a, b, u, v, tmp1, tmp2, free_k) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("u"),
        interner.intern("v"),
        interner.intern("tmp1"),
        interner.intern("tmp2"),
        interner.intern("free_k"),
    );
    let mk_rich_expr = |op: SymId, z: SymId, p1: SymId, p2: SymId, let_v: SymId| TheoryExpr::Let {
        name: let_v,
        value: Box::new(TheoryExpr::If {
            cond: Box::new(TheoryExpr::ne(
                TheoryExpr::var(p1),
                TheoryExpr::call(z, Vec::new()),
            )),
            then_branch: Box::new(TheoryExpr::Tuple(vec![
                TheoryExpr::unary(TheoryUnOp::Neg, TheoryExpr::var(p2)),
                TheoryExpr::var(free_k),
                TheoryExpr::int_lit(7),
            ])),
            else_branch: Box::new(TheoryExpr::Tuple(vec![
                TheoryExpr::var(p1),
                TheoryExpr::var(free_k),
                TheoryExpr::int_lit(0),
            ])),
        }),
        body: Box::new(TheoryExpr::call(
            op,
            vec![TheoryExpr::var(let_v), TheoryExpr::var(p1)],
        )),
    };
    let mk_guarded_op = |op: SymId, z: SymId, param: SymId, fail_arrow: bool| TheoryOpSpec {
        name: op,
        arity: 2,
        arrows: vec![ArrowRequirement {
            param_types: vec![int_ty, int_ty],
            guard: Some(TheoryExpr::ne(
                TheoryExpr::var(param),
                TheoryExpr::call(z, Vec::new()),
            )),
            ret_type: int_ty,
            is_failure_arrow: fail_arrow,
        }],
        referenced_ops: vec![z],
        span: sp,
    };

    let src_rich = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("RichSrc"),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: vec![
                    plain_op(z_s, 0, int_ty, int_ty, sp),
                    mk_guarded_op(op_s, z_s, a, false),
                ],
                erased_predicates: vec![TheoryPredicateSpec {
                    name: p_ok,
                    arity: 1,
                    signature_digest: mk_dig("pred.ok"),
                    span: sp,
                }],
                laws: vec![TheoryLaw {
                    name: interner.intern("rich_law_s"),
                    kind: TheoryLawKind::Custom,
                    binders: vec![a, b],
                    premises: vec![TheoryExpr::ne(
                        TheoryExpr::var(a),
                        TheoryExpr::call(z_s, Vec::new()),
                    )],
                    conclusion: TheoryExpr::eq(
                        mk_rich_expr(op_s, z_s, a, b, tmp1),
                        TheoryExpr::var(a),
                    ),
                    span: sp,
                }],
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let dst_rich = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("RichDst"),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: vec![
                    plain_op(z_d, 0, int_ty, int_ty, sp),
                    mk_guarded_op(op_d, z_d, a, false),
                ],
                erased_predicates: vec![TheoryPredicateSpec {
                    name: p_ok,
                    arity: 1,
                    signature_digest: mk_dig("pred.ok"),
                    span: sp,
                }],
                laws: vec![TheoryLaw {
                    name: interner.intern("rich_law_d"),
                    kind: TheoryLawKind::Custom,
                    binders: vec![u, v],
                    premises: vec![TheoryExpr::ne(
                        TheoryExpr::var(u),
                        TheoryExpr::call(z_d, Vec::new()),
                    )],
                    conclusion: TheoryExpr::eq(
                        mk_rich_expr(op_d, z_d, u, v, tmp2),
                        TheoryExpr::var(u),
                    ),
                    span: sp,
                }],
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let rich_morph = TheoryMorphismSpec {
        name: interner.intern("rich_valid"),
        source: src_rich,
        target: dst_rich,
        op_map: vec![(op_d, op_s), (z_d, z_s)],
        law_transport: vec![(interner.intern("rich_law_d"), interner.intern("rich_law_s"))],
        span: sp,
    };
    assert!(check_theory_morphism(&reg, &rich_morph, &interner).is_ok());

    // 3. Reject arrow count/param/failure/guard mismatches, missing/mismatched `@erased` pred,
    //    premise count/body mismatch, and bound/free Var mismatch!
    let d_law_name = interner.intern("rich_law_d");
    let base_prem = TheoryExpr::ne(TheoryExpr::var(u), TheoryExpr::call(z_d, Vec::new()));
    let mk_bad = |name: SymId,
                  op_spec: TheoryOpSpec,
                  preds: Vec<TheoryPredicateSpec>,
                  premises: Vec<TheoryExpr>,
                  rhs: TheoryExpr| TheoryDecl {
        name,
        type_params: vec![t_sym],
        imports: Vec::new(),
        ops: vec![plain_op(z_d, 0, int_ty, int_ty, sp), op_spec],
        erased_predicates: preds,
        laws: vec![TheoryLaw {
            name: d_law_name,
            kind: TheoryLawKind::Custom,
            binders: vec![u, v],
            premises,
            conclusion: TheoryExpr::eq(mk_rich_expr(op_d, z_d, u, v, tmp2), rhs),
            span: sp,
        }],
        span: sp,
    };
    let ok_op = mk_guarded_op(op_d, z_d, a, false);
    let bad_dst_cases = vec![
        mk_bad(
            interner.intern("BadDstNoGuard"),
            plain_op(op_d, 2, int_ty, int_ty, sp),
            Vec::new(),
            vec![base_prem.clone()],
            TheoryExpr::var(u),
        ),
        mk_bad(
            interner.intern("BadDstFailArrow"),
            mk_guarded_op(op_d, z_d, a, true),
            Vec::new(),
            vec![base_prem.clone()],
            TheoryExpr::var(u),
        ),
        mk_bad(
            interner.intern("BadDstArrowCount"),
            TheoryOpSpec {
                name: op_d,
                arity: 2,
                arrows: Vec::new(),
                referenced_ops: Vec::new(),
                span: sp,
            },
            Vec::new(),
            vec![base_prem.clone()],
            TheoryExpr::var(u),
        ),
        mk_bad(
            interner.intern("BadDstParamCount"),
            TheoryOpSpec {
                name: op_d,
                arity: 2,
                arrows: vec![ArrowRequirement {
                    param_types: vec![int_ty],
                    guard: Some(TheoryExpr::ne(
                        TheoryExpr::var(a),
                        TheoryExpr::call(z_d, Vec::new()),
                    )),
                    ret_type: int_ty,
                    is_failure_arrow: false,
                }],
                referenced_ops: vec![z_d],
                span: sp,
            },
            Vec::new(),
            vec![base_prem.clone()],
            TheoryExpr::var(u),
        ),
        mk_bad(
            interner.intern("BadDstMissingPred"),
            ok_op.clone(),
            vec![TheoryPredicateSpec {
                name: p_bad,
                arity: 1,
                signature_digest: mk_dig("pred.bad"),
                span: sp,
            }],
            vec![base_prem.clone()],
            TheoryExpr::var(u),
        ),
        mk_bad(
            interner.intern("BadDstPredSig"),
            ok_op.clone(),
            vec![TheoryPredicateSpec {
                name: p_ok,
                arity: 1,
                signature_digest: mk_dig("pred.other_sig"),
                span: sp,
            }],
            vec![base_prem.clone()],
            TheoryExpr::var(u),
        ),
        mk_bad(
            interner.intern("BadDstNoPremise"),
            ok_op.clone(),
            Vec::new(),
            Vec::new(),
            TheoryExpr::var(u),
        ),
        mk_bad(
            interner.intern("BadDstPremise"),
            ok_op.clone(),
            Vec::new(),
            vec![TheoryExpr::eq(
                TheoryExpr::var(u),
                TheoryExpr::call(z_d, Vec::new()),
            )],
            TheoryExpr::var(u),
        ),
        mk_bad(
            interner.intern("BadDstBoundFree"),
            ok_op,
            Vec::new(),
            vec![base_prem],
            TheoryExpr::var(free_k),
        ),
    ];
    for decl in bad_dst_cases {
        let tid = reg
            .register_theory(decl, &arena, &interner)
            .map_err(|e| format!("{e:?}"))?;
        let mut m = rich_morph.clone();
        m.target = tid;
        assert!(matches!(
            check_theory_morphism(&reg, &m, &interner),
            Err(ref v) if v[0].code() == E_THEORY_MORPHISM_INVALID
        ));
    }
    Ok(())
}

#[test]
fn p0_3_chain_law_grade_enforcement_reflect_hint_and_dup_binders() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let reg = TheoryRegistry::new();
    let f = interner.intern("f");
    let a = interner.intern("a");
    let va = TheoryExpr::var(a);
    let fa = TheoryExpr::call(f, vec![va.clone()]);
    let law_sym = interner.intern("f_id");
    let law = TheoryLaw {
        name: law_sym,
        kind: TheoryLawKind::Custom,
        binders: vec![a],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(fa.clone(), va.clone()),
        span: sp,
    };

    let rw_deriv = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![fa.clone(), va.clone()],
        steps: vec![ChainStep {
            relation: ChainRelation::Eq,
            justification: ChainLinkKind::LawRewrite {
                law_name: law_sym,
                direction: TheoryRewriteDir::LeftToRight,
                at: TheoryPath::default(),
                rewrite_rhs: false,
                bindings: vec![(a, va.clone())],
            },
            span: sp,
        }],
        span: sp,
    };
    let use_deriv = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![fa.clone(), va.clone()],
        steps: vec![ChainStep {
            relation: ChainRelation::Eq,
            justification: ChainLinkKind::LawUse {
                law_name: law_sym,
                args: vec![va.clone()],
            },
            span: sp,
        }],
        span: sp,
    };

    // 1. Unknown, Obligated, and Bounded ambient laws MUST ALWAYS fail closed (even with allow_assumed=true)!
    for weak in [
        TheoryEvidenceGrade::Unknown,
        TheoryEvidenceGrade::Obligated,
        TheoryEvidenceGrade::Bounded,
    ] {
        let mut amb = FastHashMap::default();
        amb.insert(law_sym, (law.clone(), weak));
        for allow_assumed in [false, true] {
            for d in [&rw_deriv, &use_deriv] {
                let res = verify_chain_derivation(&reg, &amb, d, allow_assumed, &interner);
                assert!(matches!(res, Err(ref e) if e.code() == E_CHAIN_INVALID_STEP));
            }
        }
    }

    // 2. Assumed ambient law fails when allow_assumed=false, succeeds with grade=Assumed when true.
    let mut amb_assumed = FastHashMap::default();
    amb_assumed.insert(law_sym, (law.clone(), TheoryEvidenceGrade::Assumed));
    for d in [&rw_deriv, &use_deriv] {
        assert!(matches!(
            verify_chain_derivation(&reg, &amb_assumed, d, false, &interner),
            Err(ref e) if e.code() == E_CHAIN_INVALID_STEP
        ));
        let ok = verify_chain_derivation(&reg, &amb_assumed, d, true, &interner)?;
        assert_eq!(ok.grade, TheoryEvidenceGrade::Assumed);
    }

    // 3. CheckedExhaustive ambient law passes under allow_assumed=false and sets grade=CheckedExhaustive.
    let mut amb_exh = FastHashMap::default();
    amb_exh.insert(law_sym, (law, TheoryEvidenceGrade::CheckedExhaustive));
    for d in [&rw_deriv, &use_deriv] {
        let ok = verify_chain_derivation(&reg, &amb_exh, d, false, &interner)?;
        assert_eq!(ok.grade, TheoryEvidenceGrade::CheckedExhaustive);
    }

    // 4. ReflectHint claiming `0 == 1` in Layer 2 MUST NOT report `Proved` (must be `Obligated`)!
    let zero_eq_one = TheoryExpr::eq(TheoryExpr::int_lit(0), TheoryExpr::int_lit(1));
    let reflect_deriv = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![TheoryExpr::int_lit(0), TheoryExpr::int_lit(1)],
        steps: vec![ChainStep {
            relation: ChainRelation::Eq,
            justification: ChainLinkKind::ReflectHint {
                normalizer: interner.intern("bogus_decider"),
                formula_digest: expr_digest(&zero_eq_one, &interner),
            },
            span: sp,
        }],
        span: sp,
    };
    let rv = verify_chain_derivation(
        &reg,
        &FastHashMap::default(),
        &reflect_deriv,
        false,
        &interner,
    )?;
    assert_eq!(rv.grade, TheoryEvidenceGrade::Obligated);
    assert_eq!(rv.pending_reflect_steps, vec![0]);

    // 5. Duplicate binder in `LawUse` fails closed with `E_CHAIN_INVALID_STEP`!
    let dup_law_sym = interner.intern("dup_bind_law");
    let dup_law = TheoryLaw {
        name: dup_law_sym,
        kind: TheoryLawKind::Custom,
        binders: vec![a, a],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(fa.clone(), va.clone()),
        span: sp,
    };
    let mut amb_dup = FastHashMap::default();
    amb_dup.insert(dup_law_sym, (dup_law, TheoryEvidenceGrade::Proved));
    let dup_use = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![fa, va.clone()],
        steps: vec![ChainStep {
            relation: ChainRelation::Eq,
            justification: ChainLinkKind::LawUse {
                law_name: dup_law_sym,
                args: vec![va.clone(), va],
            },
            span: sp,
        }],
        span: sp,
    };
    assert!(matches!(
        verify_chain_derivation(&reg, &amb_dup, &dup_use, false, &interner),
        Err(ref e) if e.code() == E_CHAIN_INVALID_STEP
    ));
    Ok(())
}

#[test]
fn p0_4_multi_import_renaming_all_law_kinds_and_canonical_type_hashing() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let str_ty = arena.str_ty;
    let t_sym = interner.intern("T");

    let mut reg = TheoryRegistry::new();
    let sg = reg
        .register_theory(
            semigroup_theory(int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let mon = reg
        .register_theory(
            monoid_theory(sg, int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let (combine, empty, add, zero, mul, one) = (
        interner.intern("combine"),
        interner.intern("empty"),
        interner.intern("add"),
        interner.intern("zero"),
        interner.intern("mul"),
        interner.intern("one"),
    );
    let (c_assoc, l_id, r_id) = (
        interner.intern("combine_assoc"),
        interner.intern("left_identity"),
        interner.intern("right_identity"),
    );

    // 1. Dual import of Monoid into one theory under distinct `(op_renames, law_renames)`!
    let dbl_mon = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("DoubleMonoid"),
                type_params: vec![t_sym],
                imports: vec![
                    TheoryImport {
                        base: mon,
                        op_renames: vec![(combine, add), (empty, zero)],
                        law_renames: vec![
                            (c_assoc, interner.intern("add_assoc")),
                            (l_id, interner.intern("add_zero_l")),
                            (r_id, interner.intern("add_zero_r")),
                        ],
                        span: sp,
                    },
                    TheoryImport {
                        base: mon,
                        op_renames: vec![(combine, mul), (empty, one)],
                        law_renames: vec![
                            (c_assoc, interner.intern("mul_assoc")),
                            (l_id, interner.intern("mul_one_l")),
                            (r_id, interner.intern("mul_one_r")),
                        ],
                        span: sp,
                    },
                ],
                ops: Vec::new(),
                erased_predicates: Vec::new(),
                laws: Vec::new(),
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let exp_dbl = reg.expanded(dbl_mon).ok_or("missing DoubleMonoid")?;
    assert_eq!(exp_dbl.ops.len(), 4);
    assert_eq!(exp_dbl.laws.len(), 6);
    assert!(
        exp_dbl
            .laws
            .iter()
            .any(|l| l.kind == TheoryLawKind::Associative(add))
    );
    assert!(
        exp_dbl
            .laws
            .iter()
            .any(|l| l.kind == TheoryLawKind::Associative(mul))
    );
    assert!(exp_dbl.laws.iter().any(|l| l.kind
        == TheoryLawKind::Identity {
            op: mul,
            identity: one
        }));

    // Dual import with distinct op_renames but missing law_renames fails closed with conflict!
    let bad_dbl = reg.register_theory(
        TheoryDecl {
            name: interner.intern("CollidingDoubleMonoid"),
            type_params: vec![t_sym],
            imports: vec![
                TheoryImport {
                    base: mon,
                    op_renames: vec![(combine, add), (empty, zero)],
                    law_renames: Vec::new(),
                    span: sp,
                },
                TheoryImport {
                    base: mon,
                    op_renames: vec![(combine, mul), (empty, one)],
                    law_renames: Vec::new(),
                    span: sp,
                },
            ],
            ops: Vec::new(),
            erased_predicates: Vec::new(),
            laws: Vec::new(),
            span: sp,
        },
        &arena,
        &interner,
    );
    assert!(matches!(bad_dbl, Err(ref v) if v[0].code() == E_THEORY_DUPLICATE_MEMBER));

    // 2. Importing commutative semigroup with `combine -> add` enables `+` operator elaboration!
    let (a, b, c, rel_op, inv_op) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
        interner.intern("rel"),
        interner.intern("inv_op"),
    );
    let mut mk_law = |n: &str, kind, binders, premises, conclusion| TheoryLaw {
        name: interner.intern(n),
        kind,
        binders,
        premises,
        conclusion,
        span: sp,
    };
    let v = TheoryExpr::var;
    let bin = |f, x, y| TheoryExpr::call(f, vec![x, y]);
    let mut all_laws = vec![
        mk_law(
            "k_comm",
            TheoryLawKind::Commutative(combine),
            vec![a, b],
            Vec::new(),
            TheoryExpr::eq(bin(combine, v(a), v(b)), bin(combine, v(b), v(a))),
        ),
        mk_law(
            "k_inv",
            TheoryLawKind::Inverse {
                op: combine,
                inv: inv_op,
                identity: empty,
            },
            vec![a],
            vec![TheoryExpr::ne(v(a), TheoryExpr::call(empty, Vec::new()))],
            TheoryExpr::eq(
                bin(combine, v(a), TheoryExpr::call(inv_op, vec![v(a)])),
                TheoryExpr::call(empty, Vec::new()),
            ),
        ),
        mk_law(
            "k_idem",
            TheoryLawKind::Idempotent(combine),
            vec![a],
            Vec::new(),
            TheoryExpr::eq(bin(combine, v(a), v(a)), v(a)),
        ),
        mk_law(
            "k_refl",
            TheoryLawKind::Reflexive(rel_op),
            vec![a],
            Vec::new(),
            bin(rel_op, v(a), v(a)),
        ),
        mk_law(
            "k_cust",
            TheoryLawKind::Custom,
            vec![a],
            Vec::new(),
            TheoryExpr::Let {
                name: b,
                value: Box::new(TheoryExpr::If {
                    cond: Box::new(TheoryExpr::bool_lit(true)),
                    then_branch: Box::new(TheoryExpr::Tuple(vec![TheoryExpr::unary(
                        TheoryUnOp::Not,
                        TheoryExpr::bool_lit(false),
                    )])),
                    else_branch: Box::new(TheoryExpr::Tuple(vec![TheoryExpr::bool_lit(true)])),
                }),
                body: Box::new(TheoryExpr::binary(
                    TheoryBinOp::And,
                    v(b),
                    TheoryExpr::bool_lit(true),
                )),
            },
        ),
    ];
    all_laws.extend([
        mk_law(
            "k_dist",
            TheoryLawKind::Distributive {
                outer: combine,
                inner: combine,
            },
            vec![a, b, c],
            Vec::new(),
            TheoryExpr::eq(
                bin(combine, v(a), bin(combine, v(b), v(c))),
                bin(combine, bin(combine, v(a), v(b)), bin(combine, v(a), v(c))),
            ),
        ),
        mk_law(
            "k_anti",
            TheoryLawKind::Antisymmetric(rel_op),
            vec![a, b],
            vec![bin(rel_op, v(a), v(b)), bin(rel_op, v(b), v(a))],
            TheoryExpr::eq(v(a), v(b)),
        ),
        mk_law(
            "k_trans",
            TheoryLawKind::Transitive(rel_op),
            vec![a, b, c],
            vec![bin(rel_op, v(a), v(b)), bin(rel_op, v(b), v(c))],
            bin(rel_op, v(a), v(c)),
        ),
        mk_law(
            "k_tot",
            TheoryLawKind::Total(rel_op),
            vec![a, b],
            Vec::new(),
            TheoryExpr::binary(
                TheoryBinOp::Or,
                bin(rel_op, v(a), v(b)),
                bin(rel_op, v(b), v(a)),
            ),
        ),
    ]);
    let all_kinds_base = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("AllKindsBase"),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: vec![
                    plain_op(empty, 0, int_ty, int_ty, sp),
                    plain_op(combine, 2, int_ty, int_ty, sp),
                    plain_op(rel_op, 2, int_ty, bool_ty, sp),
                    TheoryOpSpec {
                        name: inv_op,
                        arity: 1,
                        arrows: vec![ArrowRequirement {
                            param_types: vec![int_ty],
                            guard: Some(TheoryExpr::ne(
                                TheoryExpr::var(a),
                                TheoryExpr::call(empty, Vec::new()),
                            )),
                            ret_type: int_ty,
                            is_failure_arrow: false,
                        }],
                        referenced_ops: vec![empty],
                        span: sp,
                    },
                ],
                erased_predicates: Vec::new(),
                laws: all_laws,
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let rel2 = interner.intern("le_new");
    let recip = interner.intern("recip");
    let renamed_all = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("RenamedAllKinds"),
                type_params: vec![t_sym],
                imports: vec![TheoryImport {
                    base: all_kinds_base,
                    op_renames: vec![
                        (combine, add),
                        (empty, zero),
                        (rel_op, rel2),
                        (inv_op, recip),
                    ],
                    law_renames: Vec::new(),
                    span: sp,
                }],
                ops: Vec::new(),
                erased_predicates: Vec::new(),
                laws: Vec::new(),
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let exp_all = reg.expanded(renamed_all).ok_or("missing RenamedAllKinds")?;
    assert!(exp_all.has_commutative_add);
    let recip_spec = &exp_all.ops[exp_all.op_index[&recip]];
    assert_eq!(recip_spec.referenced_ops, vec![zero]);
    assert_eq!(
        recip_spec.arrows[0].guard,
        Some(TheoryExpr::ne(
            TheoryExpr::var(a),
            TheoryExpr::call(zero, Vec::new())
        ))
    );
    let bind = TheoryParamBinding {
        param_name: interner.intern("m"),
        theory: renamed_all,
        carrier: t_sym,
        carrier_has_refuted_axioms: false,
    };
    let elab = elaborate_theory_op(&reg, &[bind], t_sym, TheorySurfaceOp::Add, sp, &interner)?;
    assert_eq!(elab.target_fields, vec!["add"]);

    // 3. Canonical type hashing: `f(int)->int` vs `f(bool)->str` vs `f(int)->bool` MUST differ,
    //    while two independent `TypeArena`s with distinct raw `TypeId` indices MUST match!
    let mk_typed = |name: &str, p_ty: TypeId, r_ty: TypeId, int: &mut Interner| TheoryDecl {
        name: int.intern(name),
        type_params: vec![int.intern("T")],
        imports: Vec::new(),
        ops: vec![plain_op(int.intern("f"), 1, p_ty, r_ty, sp)],
        erased_predicates: Vec::new(),
        laws: vec![TheoryLaw {
            name: int.intern("l"),
            kind: TheoryLawKind::Custom,
            binders: Vec::new(),
            premises: Vec::new(),
            conclusion: TheoryExpr::bool_lit(true),
            span: sp,
        }],
        span: sp,
    };
    let reg_dig = |name: &str, p_ty: TypeId, r_ty: TypeId, a: &TypeArena, int: &mut Interner| {
        let mut r = TheoryRegistry::new();
        let tid = r
            .register_theory(mk_typed(name, p_ty, r_ty, int), a, int)
            .map_err(|e| format!("{e:?}"))?;
        Ok::<_, Box<dyn Error>>(r.interface_digest(tid))
    };
    let d_ii = reg_dig("Sig", int_ty, int_ty, &arena, &mut interner)?;
    let d_bs = reg_dig("Sig", bool_ty, str_ty, &arena, &mut interner)?;
    let d_ib = reg_dig("Sig", int_ty, bool_ty, &arena, &mut interner)?;
    assert_ne!(d_ii, d_bs);
    assert_ne!(d_ii, d_ib);

    // Different `TypeArena` allocation orders yielding different raw `TypeId`s for identical compound types!
    let (mut a1, mut int1) = (TypeArena::new(), Interner::new());
    let tup1 = a1.intern(TypeNode::Tuple(Box::new([a1.int_ty, a1.bool_ty])));
    let dig1 = reg_dig("CompSig", tup1, a1.str_ty, &a1, &mut int1)?;

    let (mut a2, mut int2) = (TypeArena::new(), Interner::new());
    let _ = a2.intern(TypeNode::Atom(int2.intern("filler_shift_type_id")));
    let _ = a2.intern(TypeNode::Tuple(Box::new([a2.str_ty, a2.str_ty])));
    let tup2 = a2.intern(TypeNode::Tuple(Box::new([a2.int_ty, a2.bool_ty])));
    assert_ne!(tup1, tup2);
    let dig2 = reg_dig("CompSig", tup2, a2.str_ty, &a2, &mut int2)?;
    assert_eq!(dig1, dig2);
    Ok(())
}

#[test]
fn catalog_ring_and_field_axioms_complete() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let rat_ty = arena.rat_ty;
    let div_zero = arena.intern(TypeNode::Atom(interner.intern("divByZero")));

    let mut reg = TheoryRegistry::new();
    let ncr = reg
        .register_theory(
            non_comm_ring_theory(rat_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let cr = reg
        .register_theory(comm_ring_theory(ncr, &mut interner, sp), &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let fld = reg
        .register_theory(
            field_theory(cr, rat_ty, div_zero, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let ncr_exp = reg.expanded(ncr).ok_or("missing NonCommRing")?;
    assert_eq!(ncr_exp.laws.len(), 10);
    for expected in [
        "add_assoc",
        "add_comm",
        "add_zero",
        "add_zero_right",
        "add_inv",
        "mul_assoc",
        "mul_one",
        "mul_one_right",
        "distrib_left",
        "distrib_right",
    ] {
        let sym = interner.intern(expected);
        assert!(ncr_exp.law_index.contains_key(&sym), "missing {expected}");
    }
    assert_eq!(reg.expanded(cr).ok_or("missing CommRing")?.laws.len(), 11);
    assert_eq!(reg.expanded(fld).ok_or("missing Field")?.laws.len(), 13);
    Ok(())
}
