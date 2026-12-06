//! Exhaustive edge-case and branch-coverage tests for `zed_check::theories`
//! (`R7-03b/theories`): exercises every relation, error branch, path step,
//! substitution arm, morphism error, statement-quality op, and batch import path.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::theories::{
    ArrowRequirement, CarrierAxiomStatus, ChainDerivation, ChainLinkKind, ChainRelation, ChainStep,
    E_CHAIN_INVALID_STEP, E_MODEL_MISSING_MEMBER, E_MODEL_TYPE_MISMATCH, E_MODEL_UNPROVED_LAW,
    E_THEORY_DUPLICATE_MEMBER, E_THEORY_MORPHISM_INVALID, E_THEORY_UNKNOWN_BASE, ModelDecl,
    ModelOpImpl, TheoryBinOp, TheoryDecl, TheoryEvidenceGrade, TheoryExpr, TheoryId, TheoryImport,
    TheoryLaw, TheoryLawKind, TheoryMorphismSpec, TheoryOpSpec, TheoryParamBinding, TheoryPath,
    TheoryPathStep, TheoryPredicateSpec, TheoryRegistry, TheoryRewriteDir, TheorySurfaceOp,
    TheoryUnOp, analyze_statement_quality, check_theory_morphism, elaborate_theory_op, expr_digest,
    expr_node_count, leading_symbol, monoid_theory, ordered_set_theory, rewrite_at_path,
    semigroup_theory, subst_expr, verify_chain_derivation,
};
use zed_ds::Id as _;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_span::Span;
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_dig(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn mk_step(relation: ChainRelation, justification: ChainLinkKind) -> ChainStep {
    ChainStep {
        relation,
        justification,
        span: Span::synthetic(),
    }
}

#[test]
fn expr_subst_paths_node_count_and_leading_symbol_edges() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let (x, y, z, f, a_sym) = (
        interner.intern("x"),
        interner.intern("y"),
        interner.intern("z"),
        interner.intern("f"),
        interner.intern("ok"),
    );
    assert_eq!(TheoryId::from_u32(7), TheoryId(7));

    // atom_lit + expr_node_count across every variant
    let atom = TheoryExpr::atom_lit(a_sym);
    let e_all = TheoryExpr::If {
        cond: Box::new(TheoryExpr::binary(
            TheoryBinOp::Eq,
            TheoryExpr::unary(TheoryUnOp::Neg, TheoryExpr::var(x)),
            atom,
        )),
        then_branch: Box::new(TheoryExpr::Tuple(vec![
            TheoryExpr::var(x),
            TheoryExpr::var(z),
        ])),
        else_branch: Box::new(TheoryExpr::Let {
            name: y,
            value: Box::new(TheoryExpr::call(f, vec![TheoryExpr::var(x)])),
            body: Box::new(TheoryExpr::binary(
                TheoryBinOp::Add,
                TheoryExpr::var(y),
                TheoryExpr::var(x),
            )),
        }),
    };
    assert!(expr_node_count(&e_all) >= 12);

    // leading_symbol: RHS call, Unary wrapping call, non-call default
    let rhs_call = TheoryExpr::eq(
        TheoryExpr::var(x),
        TheoryExpr::call(f, vec![TheoryExpr::var(x)]),
    );
    assert_eq!(leading_symbol(&rhs_call), Some(f));
    let no_call = TheoryExpr::eq(TheoryExpr::var(x), TheoryExpr::var(y));
    assert_eq!(leading_symbol(&no_call), None);
    let un_call = TheoryExpr::unary(
        TheoryUnOp::Not,
        TheoryExpr::call(f, vec![TheoryExpr::var(x)]),
    );
    assert_eq!(leading_symbol(&un_call), Some(f));
    assert_eq!(leading_symbol(&TheoryExpr::var(x)), None);

    // Non-empty capture-avoiding subst covering every AST node + shadowing!
    let mut binds = FastHashMap::default();
    binds.insert(x, TheoryExpr::int_lit(99));
    let subbed = subst_expr(&e_all, &binds, sp)?;
    assert_ne!(subbed, e_all);
    let shadowed_let = TheoryExpr::Let {
        name: x,
        value: Box::new(TheoryExpr::var(x)),
        body: Box::new(TheoryExpr::var(x)),
    };
    let sub_shadow = subst_expr(&shadowed_let, &binds, sp)?;
    assert_eq!(
        sub_shadow,
        TheoryExpr::Let {
            name: x,
            value: Box::new(TheoryExpr::int_lit(99)),
            body: Box::new(TheoryExpr::var(x)),
        }
    );

    // rewrite_at_path across EVERY TheoryPathStep variant + invalid path + pattern mismatch!
    let repl = TheoryExpr::int_lit(7);
    let vx = TheoryExpr::var(x);
    let paths = [
        vec![
            TheoryPathStep::IfCond,
            TheoryPathStep::BinaryLhs,
            TheoryPathStep::UnaryArg,
        ],
        vec![TheoryPathStep::IfThen, TheoryPathStep::TupleElem(0)],
        vec![
            TheoryPathStep::IfElse,
            TheoryPathStep::LetValue,
            TheoryPathStep::CallArg(0),
        ],
        vec![
            TheoryPathStep::IfElse,
            TheoryPathStep::LetBody,
            TheoryPathStep::BinaryRhs,
        ],
    ];
    for p in paths {
        let out = rewrite_at_path(&e_all, &TheoryPath(p), &vx, &repl, 0, sp)?;
        assert_ne!(out, e_all);
    }
    // Invalid path step & pattern mismatch fail closed
    assert!(
        rewrite_at_path(
            &vx,
            &TheoryPath(vec![TheoryPathStep::UnaryArg]),
            &vx,
            &repl,
            0,
            sp
        )
        .is_err()
    );
    assert!(
        rewrite_at_path(
            &e_all,
            &TheoryPath(vec![TheoryPathStep::IfThen, TheoryPathStep::TupleElem(99)]),
            &vx,
            &repl,
            0,
            sp,
        )
        .is_err()
    );
    assert!(
        rewrite_at_path(
            &vx,
            &TheoryPath::default(),
            &TheoryExpr::var(y),
            &repl,
            0,
            sp
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn chain_relations_all_link_kinds_and_error_edges() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let reg = TheoryRegistry::new();
    let (a, b, c, f) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
        interner.intern("f"),
    );
    let (va, vb, vc) = (TheoryExpr::var(a), TheoryExpr::var(b), TheoryExpr::var(c));

    // All ChainRelation compositions: Le+Le, Ge+Ge, Gt+Ge, Ge+Gt, Implies+Implies
    assert_eq!(
        ChainRelation::Le.compose(ChainRelation::Le),
        Some(ChainRelation::Le)
    );
    assert_eq!(
        ChainRelation::Ge.compose(ChainRelation::Ge),
        Some(ChainRelation::Ge)
    );
    assert_eq!(
        ChainRelation::Gt.compose(ChainRelation::Ge),
        Some(ChainRelation::Gt)
    );
    assert_eq!(
        ChainRelation::Ge.compose(ChainRelation::Gt),
        Some(ChainRelation::Gt)
    );
    assert_eq!(
        ChainRelation::Implies.compose(ChainRelation::Implies),
        Some(ChainRelation::Implies)
    );
    let empty_amb = FastHashMap::default();
    for (r1, r2, exp_rel) in [
        (ChainRelation::Le, ChainRelation::Le, ChainRelation::Le),
        (ChainRelation::Ge, ChainRelation::Ge, ChainRelation::Ge),
        (ChainRelation::Gt, ChainRelation::Ge, ChainRelation::Gt),
        (
            ChainRelation::Implies,
            ChainRelation::Implies,
            ChainRelation::Implies,
        ),
    ] {
        let d = ChainDerivation {
            theory: None,
            hypotheses: vec![
                TheoryExpr::binary(r1.to_bin_op(), va.clone(), vb.clone()),
                TheoryExpr::binary(r2.to_bin_op(), vb.clone(), vc.clone()),
            ],
            claims: vec![va.clone(), vb.clone(), vc.clone()],
            steps: vec![
                mk_step(r1, ChainLinkKind::Hypothesis),
                mk_step(r2, ChainLinkKind::Hypothesis),
            ],
            span: sp,
        };
        let v = verify_chain_derivation(&reg, &empty_amb, &d, false, &interner)?;
        assert_eq!(v.summary_relation, exp_rel);
    }

    // Empty steps & unknown theory ID errors
    let empty_d = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![va.clone()],
        steps: Vec::new(),
        span: sp,
    };
    assert!(matches!(
        verify_chain_derivation(&reg, &empty_amb, &empty_d, false, &interner),
        Err(ref e) if e.code() == E_CHAIN_INVALID_STEP
    ));
    let unk_th = ChainDerivation {
        theory: Some(TheoryId(99)),
        hypotheses: Vec::new(),
        claims: vec![va.clone(), va.clone()],
        steps: vec![mk_step(ChainRelation::Eq, ChainLinkKind::Reflexivity)],
        span: sp,
    };
    assert!(verify_chain_derivation(&reg, &empty_amb, &unk_th, false, &interner).is_err());

    // Ambient laws: equality law (with premise), non-eq law, LawUse, RightToLeft LawRewrite,
    // SymmetryHyp, ReflectHint, and every error edge!
    let eq_law_sym = interner.intern("eq_law");
    let ord_law_sym = interner.intern("ord_law");
    let prem = TheoryExpr::ne(va.clone(), TheoryExpr::int_lit(0));
    let eq_law = TheoryLaw {
        name: eq_law_sym,
        kind: TheoryLawKind::Custom,
        binders: vec![a],
        premises: vec![prem.clone()],
        conclusion: TheoryExpr::eq(TheoryExpr::call(f, vec![va.clone()]), va.clone()),
        span: sp,
    };
    let ord_law = TheoryLaw {
        name: ord_law_sym,
        kind: TheoryLawKind::Custom,
        binders: vec![a],
        premises: Vec::new(),
        conclusion: TheoryExpr::binary(TheoryBinOp::Le, va.clone(), va.clone()),
        span: sp,
    };
    let mut amb = FastHashMap::default();
    amb.insert(eq_law_sym, (eq_law, TheoryEvidenceGrade::Proved));
    amb.insert(ord_law_sym, (ord_law, TheoryEvidenceGrade::Proved));

    let fa = TheoryExpr::call(f, vec![va.clone()]);
    let link_eq = TheoryExpr::eq(vb.clone(), vb.clone());
    let link_dig = expr_digest(&link_eq, &interner);

    // Valid chain combining SymmetryHyp, LawRewrite (RightToLeft), LawUse, ReflectHint!
    let rich_d = ChainDerivation {
        theory: None,
        hypotheses: vec![TheoryExpr::eq(va.clone(), vb.clone()), prem.clone()],
        claims: vec![vb.clone(), va.clone(), fa.clone(), va.clone(), vb.clone()],
        steps: vec![
            mk_step(ChainRelation::Eq, ChainLinkKind::SymmetryHyp),
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: eq_law_sym,
                    direction: TheoryRewriteDir::RightToLeft,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone())],
                },
            ),
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawUse {
                    law_name: eq_law_sym,
                    args: vec![va.clone()],
                },
            ),
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::ReflectHint {
                    normalizer: interner.intern("norm"),
                    formula_digest: expr_digest(&TheoryExpr::eq(va.clone(), vb.clone()), &interner),
                },
            ),
        ],
        span: sp,
    };
    let rv = verify_chain_derivation(&reg, &amb, &rich_d, false, &interner)?;
    assert_eq!(rv.pending_reflect_steps, vec![3]);
    assert_eq!(rv.grade, TheoryEvidenceGrade::Obligated);

    // Every single error branch in chain_step.rs:
    let bad_cases: Vec<(Vec<TheoryExpr>, Vec<TheoryExpr>, ChainStep)> = vec![
        // Reflexivity mismatch
        (
            vec![],
            vec![va.clone(), vb.clone()],
            mk_step(ChainRelation::Eq, ChainLinkKind::Reflexivity),
        ),
        // Missing hypothesis
        (
            vec![],
            vec![va.clone(), vb.clone()],
            mk_step(ChainRelation::Eq, ChainLinkKind::Hypothesis),
        ),
        // SymmetryHyp on non-Eq & missing flipped hyp
        (
            vec![],
            vec![va.clone(), vb.clone()],
            mk_step(ChainRelation::Le, ChainLinkKind::SymmetryHyp),
        ),
        (
            vec![],
            vec![va.clone(), vb.clone()],
            mk_step(ChainRelation::Eq, ChainLinkKind::SymmetryHyp),
        ),
        // ReflectHint mismatched digest
        (
            vec![],
            vec![va.clone(), vb.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::ReflectHint {
                    normalizer: f,
                    formula_digest: link_dig,
                },
            ),
        ),
        // Assume empty why
        (
            vec![],
            vec![va.clone(), vb.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::Assume { why: "  ".into() },
            ),
        ),
        // LawRewrite: non-Eq, unknown law, non-eq conclusion, mismatched endpoint, dup binder, wrong binders, missing premise
        (
            vec![prem.clone()],
            vec![fa.clone(), va.clone()],
            mk_step(
                ChainRelation::Le,
                ChainLinkKind::LawRewrite {
                    law_name: eq_law_sym,
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone())],
                },
            ),
        ),
        (
            vec![],
            vec![fa.clone(), va.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: interner.intern("no_such_law"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![],
                },
            ),
        ),
        (
            vec![],
            vec![va.clone(), va.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: ord_law_sym,
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone())],
                },
            ),
        ),
        (
            vec![prem.clone()],
            vec![fa.clone(), vb.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: eq_law_sym,
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone())],
                },
            ),
        ),
        (
            vec![prem.clone()],
            vec![fa.clone(), va.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: eq_law_sym,
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone()), (a, va.clone())],
                },
            ),
        ),
        (
            vec![prem.clone()],
            vec![fa.clone(), va.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: eq_law_sym,
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![],
                },
            ),
        ),
        (
            vec![],
            vec![fa.clone(), va.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: eq_law_sym,
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath::default(),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone())],
                },
            ),
        ),
        // LawUse: unknown law, wrong arg count, unsatisfied premise, conclusion mismatch
        (
            vec![],
            vec![fa.clone(), va.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawUse {
                    law_name: interner.intern("missing"),
                    args: vec![],
                },
            ),
        ),
        (
            vec![],
            vec![fa.clone(), va.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawUse {
                    law_name: eq_law_sym,
                    args: vec![],
                },
            ),
        ),
        (
            vec![],
            vec![fa.clone(), va.clone()],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawUse {
                    law_name: eq_law_sym,
                    args: vec![va.clone()],
                },
            ),
        ),
        (
            vec![prem],
            vec![fa, vb],
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawUse {
                    law_name: eq_law_sym,
                    args: vec![va],
                },
            ),
        ),
    ];
    for (hyps, claims, st) in bad_cases {
        let bd = ChainDerivation {
            theory: None,
            hypotheses: hyps,
            claims,
            steps: vec![st],
            span: sp,
        };
        assert!(verify_chain_derivation(&reg, &amb, &bd, true, &interner).is_err());
    }

    // R2-P0-1 regression: LawRewrite MUST reject duplicate `law.binders = [a, a]` so
    // an unbound free variable `c` cannot be substituted to forge `0 == 1`!
    let free_c = interner.intern("free_c");
    let dup_rw_sym = interner.intern("dup_binder_rw");
    amb.insert(
        dup_rw_sym,
        (
            TheoryLaw {
                name: dup_rw_sym,
                kind: TheoryLawKind::Custom,
                binders: vec![a, a],
                premises: Vec::new(),
                conclusion: TheoryExpr::eq(TheoryExpr::var(a), TheoryExpr::var(free_c)),
                span: sp,
            },
            TheoryEvidenceGrade::Proved,
        ),
    );
    let forge_rw = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![TheoryExpr::int_lit(0), TheoryExpr::int_lit(1)],
        steps: vec![mk_step(
            ChainRelation::Eq,
            ChainLinkKind::LawRewrite {
                law_name: dup_rw_sym,
                direction: TheoryRewriteDir::LeftToRight,
                at: TheoryPath::default(),
                rewrite_rhs: false,
                bindings: vec![
                    (a, TheoryExpr::int_lit(0)),
                    (free_c, TheoryExpr::int_lit(1)),
                ],
            },
        )],
        span: sp,
    };
    assert!(verify_chain_derivation(&reg, &amb, &forge_rw, true, &interner).is_err());
    Ok(())
}

#[test]
fn registry_conform_ops_morph_and_quality_edges() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let t_sym = interner.intern("T");
    let a = interner.intern("a");

    // 1. Valid out-of-order batch registration + unknown external base batch error
    let base_sym = interner.intern("BatchBase");
    let child_sym = interner.intern("BatchChild");
    let base_op = interner.intern("bop");
    let child_op = interner.intern("cop");
    let arrow1 = ArrowRequirement {
        param_types: vec![int_ty],
        guard: None,
        ret_type: int_ty,
        is_failure_arrow: false,
    };
    let mk_simple_decl = |name, op, law_name| TheoryDecl {
        name,
        type_params: vec![t_sym],
        imports: Vec::new(),
        ops: vec![TheoryOpSpec {
            name: op,
            arity: 1,
            arrows: vec![arrow1.clone()],
            referenced_ops: Vec::new(),
            span: sp,
        }],
        erased_predicates: Vec::new(),
        laws: vec![TheoryLaw {
            name: law_name,
            kind: TheoryLawKind::Custom,
            binders: vec![a],
            premises: Vec::new(),
            conclusion: TheoryExpr::eq(TheoryExpr::var(a), TheoryExpr::var(a)),
            span: sp,
        }],
        span: sp,
    };
    let mut reg = TheoryRegistry::new();
    let l1 = interner.intern("l1");
    let l2 = interner.intern("l2");
    let ids = reg
        .register_batch_with_imports(
            vec![
                (mk_simple_decl(child_sym, child_op, l2), vec![base_sym]),
                (mk_simple_decl(base_sym, base_op, l1), vec![]),
            ],
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(ids.len(), 2);
    // Batch referencing unknown base fails closed with E_THEORY_UNKNOWN_BASE
    let bad_batch = reg.register_batch_with_imports(
        vec![(
            mk_simple_decl(
                interner.intern("Orphan"),
                interner.intern("oop"),
                interner.intern("ol"),
            ),
            vec![interner.intern("NonExistentBase")],
        )],
        &arena,
        &interner,
    );
    assert!(matches!(bad_batch, Err(ref v) if v[0].code() == E_THEORY_UNKNOWN_BASE));

    // 2. Diamond import deduplication + op_renames + duplicate op + conflicting @erased pred
    let renamed_sym = interner.intern("bop_renamed");
    let dup_imp_decl = TheoryDecl {
        name: interner.intern("RenamedChild"),
        type_params: vec![t_sym],
        imports: vec![
            TheoryImport {
                base: ids[1],
                op_renames: vec![(base_op, renamed_sym)],
                law_renames: Vec::new(),
                span: sp,
            },
            TheoryImport::plain(ids[1], sp),
            TheoryImport::plain(ids[1], sp),
        ],
        ops: Vec::new(),
        erased_predicates: Vec::new(),
        laws: Vec::new(),
        span: sp,
    };
    let rid = reg
        .register_theory(dup_imp_decl, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert!(reg.expanded(rid).is_some_and(
        |e| e.op_index.contains_key(&renamed_sym) && e.op_index.contains_key(&base_op)
    ));

    // Duplicate op inside same TheoryDecl
    let mut dup_op = mk_simple_decl(interner.intern("DupOpTh"), base_op, interner.intern("dl"));
    dup_op.ops.push(dup_op.ops[0].clone());
    assert!(matches!(
        reg.register_theory(dup_op, &arena, &interner),
        Err(ref v) if v[0].code() == E_THEORY_DUPLICATE_MEMBER
    ));

    // Conflicting @erased predicate signature
    let p_sym = interner.intern("p");
    let mut conf_pred = mk_simple_decl(interner.intern("ConfPred"), base_op, interner.intern("pl"));
    conf_pred.erased_predicates = vec![
        TheoryPredicateSpec {
            name: p_sym,
            arity: 1,
            signature_digest: mk_dig("sig1"),
            span: sp,
        },
        TheoryPredicateSpec {
            name: p_sym,
            arity: 1,
            signature_digest: mk_dig("sig2"),
            span: sp,
        },
    ];
    assert!(matches!(
        reg.register_theory(conf_pred, &arena, &interner),
        Err(ref v) if v[0].code() == E_THEORY_DUPLICATE_MEMBER
    ));

    // 3. Conformance edges: unknown theory id, param type mismatch, missing law proof
    let int_sym = interner.intern("int");
    let bad_model = ModelDecl {
        name: interner.intern("BadModel"),
        carrier_ty: int_ty,
        carrier_name: int_sym,
        carrier_axioms: vec![CarrierAxiomStatus::Valid],
        impl_digest: mk_dig("badm"),
        ops: vec![ModelOpImpl {
            name: base_op,
            arrows: vec![ArrowRequirement {
                param_types: vec![bool_ty],
                guard: None,
                ret_type: int_ty,
                is_failure_arrow: false,
            }],
            via_ufcs: false,
            impl_digest: mk_dig("badop"),
            span: sp,
        }],
        erased_preds: Vec::new(),
        law_proofs: Vec::new(),
        span: sp,
    };
    assert!(matches!(
        reg.check_model_conformance(TheoryId(999), &bad_model, &arena, &interner),
        Err(ref v) if v[0].code() == E_THEORY_UNKNOWN_BASE
    ));
    let conf_errs = reg
        .check_model_conformance(ids[1], &bad_model, &arena, &interner)
        .err()
        .ok_or("expected conformance errors")?;
    assert!(conf_errs.iter().any(|e| e.code() == E_MODEL_TYPE_MISMATCH));
    assert!(conf_errs.iter().any(|e| e.code() == E_MODEL_UNPROVED_LAW));

    // 4. Operator elaboration across ALL TheorySurfaceOp variants + missing member + carrier skip
    let ord = reg
        .register_theory(
            ordered_set_theory(int_ty, bool_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let all_ops_th = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("AllSurfaceOps"),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: ["sub", "neg", "lt", "zero", "one", "ofNat"]
                    .into_iter()
                    .map(|n| TheoryOpSpec {
                        name: interner.intern(n),
                        arity: 1,
                        arrows: vec![arrow1.clone()],
                        referenced_ops: Vec::new(),
                        span: sp,
                    })
                    .collect(),
                erased_predicates: Vec::new(),
                laws: vec![TheoryLaw {
                    name: interner.intern("t_ok"),
                    kind: TheoryLawKind::Custom,
                    binders: Vec::new(),
                    premises: Vec::new(),
                    conclusion: TheoryExpr::bool_lit(true),
                    span: sp,
                }],
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let other_car = interner.intern("Other");
    let binds = [
        TheoryParamBinding {
            param_name: interner.intern("skip_car"),
            theory: all_ops_th,
            carrier: other_car,
            carrier_has_refuted_axioms: false,
        },
        TheoryParamBinding {
            param_name: interner.intern("skip_unk"),
            theory: TheoryId(999),
            carrier: t_sym,
            carrier_has_refuted_axioms: false,
        },
        TheoryParamBinding {
            param_name: interner.intern("ord"),
            theory: ord,
            carrier: t_sym,
            carrier_has_refuted_axioms: false,
        },
        TheoryParamBinding {
            param_name: interner.intern("all"),
            theory: all_ops_th,
            carrier: t_sym,
            carrier_has_refuted_axioms: false,
        },
    ];
    for sop in [
        TheorySurfaceOp::Sub,
        TheorySurfaceOp::Neg,
        TheorySurfaceOp::Le,
        TheorySurfaceOp::Lt,
        TheorySurfaceOp::LitZero,
        TheorySurfaceOp::LitOne,
        TheorySurfaceOp::LitNat(5),
    ] {
        assert!(!sop.as_str().is_empty());
        let _ = elaborate_theory_op(&reg, &binds, t_sym, sop, sp, &interner)?;
    }
    assert_eq!(TheorySurfaceOp::Mul.as_str(), "*");
    assert_eq!(TheorySurfaceOp::Div.as_str(), "/");
    let miss_op = elaborate_theory_op(&reg, &binds, t_sym, TheorySurfaceOp::Add, sp, &interner);
    assert!(matches!(miss_op, Err(ref e) if e.code() == E_MODEL_MISSING_MEMBER));

    // 5. Morphism error edges: unknown theory, missing op map, unknown src op, arity mismatch, unknown src law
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
    let bad_morphs = [
        TheoryMorphismSpec {
            name: interner.intern("m_unk"),
            source: TheoryId(999),
            target: mon,
            op_map: vec![],
            law_transport: vec![],
            span: sp,
        },
        TheoryMorphismSpec {
            name: interner.intern("m_miss_op"),
            source: ids[1],
            target: mon,
            op_map: vec![],
            law_transport: vec![],
            span: sp,
        },
        TheoryMorphismSpec {
            name: interner.intern("m_bad_src_op"),
            source: ids[1],
            target: mon,
            op_map: vec![
                (interner.intern("combine"), interner.intern("no_op")),
                (interner.intern("empty"), base_op),
            ],
            law_transport: vec![(interner.intern("combine_assoc"), interner.intern("no_law"))],
            span: sp,
        },
    ];
    for bm in &bad_morphs {
        assert!(matches!(
            check_theory_morphism(&reg, bm, &interner),
            Err(ref v) if v[0].code() == E_THEORY_MORPHISM_INVALID
        ));
    }

    // 6. Statement quality edges: reverse `!P, P`, Atom, Tuple (`None`), all Unary/Binary ops, 1-arg & 3-arg Call
    let mut e = TheoryExpr::binary(
        TheoryBinOp::Add,
        TheoryExpr::unary(TheoryUnOp::Neg, TheoryExpr::var(a)),
        TheoryExpr::unary(TheoryUnOp::Abs, TheoryExpr::atom_lit(a)),
    );
    for op in [
        TheoryBinOp::Sub,
        TheoryBinOp::Mul,
        TheoryBinOp::DivEuclid,
        TheoryBinOp::ModEuclid,
        TheoryBinOp::Lt,
        TheoryBinOp::Le,
        TheoryBinOp::Gt,
        TheoryBinOp::Ge,
        TheoryBinOp::And,
        TheoryBinOp::Or,
        TheoryBinOp::Implies,
    ] {
        e = TheoryExpr::binary(op, e, TheoryExpr::call(base_op, vec![TheoryExpr::var(a)]));
    }
    let e_calls = TheoryExpr::eq(
        e,
        TheoryExpr::call(
            base_op,
            vec![TheoryExpr::var(a), TheoryExpr::var(a), TheoryExpr::var(a)],
        ),
    );
    let q_laws = vec![
        TheoryLaw {
            name: interner.intern("rev_vac"),
            kind: TheoryLawKind::Custom,
            binders: vec![a],
            premises: vec![
                TheoryExpr::unary(TheoryUnOp::Not, TheoryExpr::var(a)),
                TheoryExpr::var(a),
            ],
            conclusion: TheoryExpr::bool_lit(false),
            span: sp,
        },
        TheoryLaw {
            name: interner.intern("all_ops_eval"),
            kind: TheoryLawKind::Custom,
            binders: vec![a],
            premises: vec![],
            conclusion: e_calls,
            span: sp,
        },
        TheoryLaw {
            name: interner.intern("tup_law"),
            kind: TheoryLawKind::Custom,
            binders: vec![a],
            premises: vec![],
            conclusion: TheoryExpr::Tuple(vec![TheoryExpr::var(a)]),
            span: sp,
        },
    ];
    let q_rep = analyze_statement_quality(&q_laws, &reg.expanded(ids[1]).ok_or("missing")?.ops);
    assert_eq!(q_rep.vacuous_laws.len(), 1);
    assert!(!q_rep.admits_trivial_1_model);
    Ok(())
}
