//! Round-3 regression suite for `zed_check::theories`:
//! - Reject duplicate `ModelLawProof.law_name` and fail closed on any
//!   `is_refuted: true` entry (including duplicate proofs overwriting refutation
//!   and duplicate `@erased` predicate implementations).
//! - Validate `TheoryLaw` AST shape and premises against every non-`Custom`
//!   `TheoryLawKind` variant (blocking forged tags and vacuous `false` premises).
//! - Enforce substituted parameter and return `TypeId` equality across theory
//!   morphism arrows.
//! - Verify `O(N log N)` iterative bottom-up `normalize_comm_monoid_expr`,
//!   canonical arbitrary-precision `BigInt` hashing, and iterative total
//!   structural ordering [`cmp_theory_expr_total`].

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;

use zed_check::theories::{
    ArrowRequirement, E_MODEL_TYPE_MISMATCH, E_MODEL_UNPROVED_LAW, E_THEORY_DUPLICATE_MEMBER,
    E_THEORY_MORPHISM_INVALID, ModelDecl, ModelLawProof, ModelOpImpl, TheoryBinOp, TheoryDecl,
    TheoryEvidenceGrade, TheoryExpr, TheoryLaw, TheoryLawKind, TheoryMorphismSpec, TheoryOpSpec,
    TheoryPredicateSpec, TheoryRegistry, TheoryUnOp, TheoryVal, check_theory_morphism,
    cmp_theory_expr_total, normalize_comm_monoid_expr, semigroup_theory,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_types::{TypeArena, TypeId};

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

fn mk_law(
    interner: &mut Interner,
    name: &str,
    kind: TheoryLawKind,
    binders: Vec<SymId>,
    premises: Vec<TheoryExpr>,
    conclusion: TheoryExpr,
) -> TheoryLaw {
    TheoryLaw {
        name: interner.intern(name),
        kind,
        binders,
        premises,
        conclusion,
        span: Span::synthetic(),
    }
}

#[test]
fn duplicate_law_proof_cannot_overwrite_refutation_and_dup_preds_rejected() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let sp = Span::synthetic();
    let mut reg = TheoryRegistry::new();

    let sg = reg
        .register_theory(
            semigroup_theory(int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let assoc_sym = interner.intern("combine_assoc");
    let combine = interner.intern("combine");

    // 1. Refuted proof followed by duplicate Proved proof for the same law MUST fail closed!
    let forged_model = ModelDecl {
        name: interner.intern("ForgedRefuteOverwrite"),
        carrier_name: interner.intern("Int"),
        carrier_ty: int_ty,
        impl_digest: mk_dig("forged.refute.1"),
        ops: vec![ModelOpImpl {
            name: combine,
            arrows: vec![ArrowRequirement {
                param_types: vec![int_ty, int_ty],
                guard: None,
                ret_type: int_ty,
                is_failure_arrow: false,
            }],
            impl_digest: mk_dig("op.combine"),
            via_ufcs: false,
            span: sp,
        }],
        erased_preds: Vec::new(),
        law_proofs: vec![
            ModelLawProof {
                law_name: assoc_sym,
                grade: TheoryEvidenceGrade::Proved,
                witness_digest: mk_dig("wit.1"),
                is_refuted: true,
                counterexample: Some("x=1, y=2, z=3".to_owned()),
                waiver_reason: None,
                span: sp,
            },
            ModelLawProof {
                law_name: assoc_sym,
                grade: TheoryEvidenceGrade::Proved,
                witness_digest: mk_dig("wit.2"),
                is_refuted: false,
                counterexample: None,
                waiver_reason: None,
                span: sp,
            },
        ],
        carrier_axioms: Vec::new(),
        span: sp,
    };
    let Err(err_overwrite) = reg.check_model_conformance(sg, &forged_model, &arena, &interner)
    else {
        return Err("duplicate Proved entry must never overwrite earlier is_refuted entry".into());
    };
    assert!(
        err_overwrite
            .iter()
            .any(|e| e.code() == E_MODEL_UNPROVED_LAW)
    );
    assert!(
        err_overwrite
            .iter()
            .any(|e| e.code() == E_THEORY_DUPLICATE_MEMBER)
    );

    // 2. Duplicate non-refuted law proofs are also rejected.
    let mut dup_ok_model = forged_model.clone();
    dup_ok_model.impl_digest = mk_dig("forged.dup.2");
    dup_ok_model.law_proofs[0].is_refuted = false;
    dup_ok_model.law_proofs[0].counterexample = None;
    let Err(err_dup) = reg.check_model_conformance(sg, &dup_ok_model, &arena, &interner) else {
        return Err("duplicate law proof names must fail closed".into());
    };
    assert!(
        err_dup
            .iter()
            .any(|e| e.code() == E_THEORY_DUPLICATE_MEMBER)
    );

    // 3. Duplicate @erased predicates in a model are rejected.
    let pred_sym = interner.intern("non_zero");
    let t_sym = interner.intern("T");
    let a = interner.intern("a");
    let pred_theory = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("PredTheory"),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: vec![plain_op(combine, 2, int_ty, int_ty, sp)],
                erased_predicates: vec![TheoryPredicateSpec {
                    name: pred_sym,
                    arity: 1,
                    signature_digest: mk_dig("pred.sig"),
                    span: sp,
                }],
                laws: vec![mk_law(
                    &mut interner,
                    "idem",
                    TheoryLawKind::Idempotent(combine),
                    vec![a],
                    Vec::new(),
                    TheoryExpr::eq(
                        TheoryExpr::call(combine, vec![TheoryExpr::var(a), TheoryExpr::var(a)]),
                        TheoryExpr::var(a),
                    ),
                )],
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let dup_pred_model = ModelDecl {
        name: interner.intern("DupPredModel"),
        carrier_name: interner.intern("Int"),
        carrier_ty: int_ty,
        impl_digest: mk_dig("dup.pred.3"),
        ops: vec![ModelOpImpl {
            name: combine,
            arrows: vec![ArrowRequirement {
                param_types: vec![int_ty, int_ty],
                guard: None,
                ret_type: int_ty,
                is_failure_arrow: false,
            }],
            impl_digest: mk_dig("op.combine2"),
            via_ufcs: false,
            span: sp,
        }],
        erased_preds: vec![(pred_sym, false, sp), (pred_sym, true, sp)],
        law_proofs: vec![ModelLawProof {
            law_name: interner.intern("idem"),
            grade: TheoryEvidenceGrade::Proved,
            witness_digest: mk_dig("wit.idem"),
            is_refuted: false,
            counterexample: None,
            waiver_reason: None,
            span: sp,
        }],
        carrier_axioms: Vec::new(),
        span: sp,
    };
    let Err(err_pred) =
        reg.check_model_conformance(pred_theory, &dup_pred_model, &arena, &interner)
    else {
        return Err("duplicate @erased predicate must fail closed".into());
    };
    assert!(
        err_pred
            .iter()
            .any(|e| e.code() == E_THEORY_DUPLICATE_MEMBER)
    );
    Ok(())
}

#[test]
fn forged_law_kind_tags_rejected_and_all_valid_variants_accepted() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let sp = Span::synthetic();

    let (t_sym, op, op2, inv, id, rel) = (
        interner.intern("T"),
        interner.intern("op"),
        interner.intern("op2"),
        interner.intern("inv"),
        interner.intern("id"),
        interner.intern("rel"),
    );
    let (a, b, c) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let v = TheoryExpr::var;
    let bin = |f, x, y| TheoryExpr::call(f, vec![x, y]);
    let zero = TheoryExpr::Val(TheoryVal::Int(Int::from(0i64)));
    let triv_eq = TheoryExpr::eq(zero.clone(), zero.clone());
    let id_c = TheoryExpr::call(id, Vec::new());

    let register_single = |interner: &mut Interner, tname: &str, law: TheoryLaw| {
        let mut reg = TheoryRegistry::new();
        reg.register_theory(
            TheoryDecl {
                name: interner.intern(tname),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: vec![
                    plain_op(id, 0, int_ty, int_ty, sp),
                    plain_op(inv, 1, int_ty, int_ty, sp),
                    plain_op(op, 2, int_ty, int_ty, sp),
                    plain_op(op2, 2, int_ty, int_ty, sp),
                    plain_op(rel, 2, int_ty, bool_ty, sp),
                ],
                erased_predicates: Vec::new(),
                laws: vec![law],
                span: sp,
            },
            &arena,
            interner,
        )
    };

    // Forged cases across ALL 10 non-Custom variants (including vacuous premises)
    // MUST fail closed with E_MODEL_TYPE_MISMATCH.
    use TheoryLawKind as K;
    let l_sym = interner.intern("l");
    let eq = TheoryExpr::eq;
    let f_lit = TheoryExpr::bool_lit(false);
    let t_lit = TheoryExpr::bool_lit(true);
    let anti_p = vec![bin(rel, v(a), v(b)), bin(rel, v(b), v(a))];
    let trans_p = vec![bin(rel, v(a), v(b)), bin(rel, v(b), v(c))];
    let inv_k = K::Inverse {
        op,
        inv,
        identity: id,
    };
    let id_k = K::Identity { op, identity: id };
    let dist_k = K::Distributive {
        outer: op,
        inner: op2,
    };
    let inv_c = eq(
        bin(op, v(a), TheoryExpr::call(inv, vec![v(a)])),
        id_c.clone(),
    );
    let assoc_c = eq(
        bin(op, bin(op, v(a), v(b)), v(c)),
        bin(op, v(a), bin(op, v(b), v(c))),
    );
    let dist_c = eq(
        bin(op, v(a), bin(op2, v(b), v(c))),
        bin(op2, bin(op, v(a), v(b)), bin(op, v(a), v(c))),
    );
    let tot_c = TheoryExpr::binary(TheoryBinOp::Or, bin(rel, v(a), v(b)), bin(rel, v(b), v(a)));
    let (b1, b2, b3) = (vec![a], vec![a, b], vec![a, b, c]);

    let (assoc_k, comm_k, idem_k, refl_k, anti_k, tr_k) = (
        K::Associative(op),
        K::Commutative(op),
        K::Idempotent(op),
        K::Reflexive(rel),
        K::Antisymmetric(rel),
        K::Transitive(rel),
    );
    let p0: &[TheoryExpr] = &[];
    let pf = [f_lit.clone()];
    let mut chk_bad = |nm: &str, k: K, bs: &[SymId], ps: &[TheoryExpr], c: TheoryExpr| -> TestRes {
        let law = TheoryLaw {
            name: l_sym,
            kind: k,
            binders: bs.to_vec(),
            premises: ps.to_vec(),
            conclusion: c,
            span: sp,
        };
        let Err(errs) = register_single(&mut interner, nm, law) else {
            return Err(format!("forged law `{nm}` must fail closed").into());
        };
        assert_eq!(errs[0].code(), E_MODEL_TYPE_MISMATCH, "case `{nm}`");
        Ok(())
    };
    chk_bad("ForgeAssocNonEq", assoc_k, &b3, p0, v(a))?;
    chk_bad("ForgeAssocBadShape", assoc_k, &b3, p0, triv_eq.clone())?;
    chk_bad(
        "ForgeAssocNoInner",
        assoc_k,
        &b3,
        p0,
        eq(bin(op, v(a), v(b)), bin(op, v(a), bin(op, v(b), v(c)))),
    )?;
    chk_bad(
        "ForgeAssocBadRhs",
        assoc_k,
        &b3,
        p0,
        eq(bin(op, bin(op, v(a), v(b)), v(c)), v(a)),
    )?;
    chk_bad(
        "ForgeAssocRhsFlat",
        assoc_k,
        &b3,
        p0,
        eq(bin(op, bin(op, v(a), v(b)), v(c)), bin(op, v(a), v(b))),
    )?;
    chk_bad(
        "ForgeAssocConstArg",
        assoc_k,
        &b3,
        p0,
        eq(
            bin(op, bin(op, zero.clone(), v(b)), v(c)),
            bin(op, v(a), bin(op, v(b), v(c))),
        ),
    )?;
    chk_bad(
        "ForgeAssocDupVar",
        assoc_k,
        &b2,
        p0,
        eq(
            bin(op, bin(op, v(a), v(a)), v(b)),
            bin(op, v(a), bin(op, v(a), v(b))),
        ),
    )?;
    chk_bad("ForgeAssocVacPrem", assoc_k, &b3, &pf, assoc_c)?;
    chk_bad(
        "ForgeCommConstArg",
        comm_k,
        &b2,
        p0,
        eq(bin(op, zero.clone(), v(b)), bin(op, v(b), v(a))),
    )?;
    chk_bad("ForgeCommTriv", comm_k, &b2, p0, triv_eq.clone())?;
    chk_bad("ForgeCommNonEq", comm_k, &b2, p0, v(a))?;
    chk_bad(
        "ForgeCommSameVar",
        comm_k,
        &b1,
        p0,
        eq(bin(op, v(a), v(a)), bin(op, v(a), v(a))),
    )?;
    chk_bad(
        "ForgeCommVacPrem",
        comm_k,
        &b2,
        &pf,
        eq(bin(op, v(a), v(b)), bin(op, v(b), v(a))),
    )?;
    chk_bad("ForgeIdBadTarget", id_k, &b1, p0, triv_eq.clone())?;
    chk_bad("ForgeIdNonBin", id_k, &b1, p0, eq(v(a), v(a)))?;
    chk_bad("ForgeIdNonEq", id_k, &b1, p0, v(a))?;
    chk_bad("ForgeIdBad", id_k, &b1, p0, eq(bin(op, v(a), v(a)), v(a)))?;
    chk_bad(
        "ForgeIdVacPrem",
        id_k,
        &b1,
        &pf,
        eq(bin(op, id_c.clone(), v(a)), v(a)),
    )?;
    chk_bad("ForgeInvNonBin", inv_k, &b1, p0, eq(v(a), id_c.clone()))?;
    chk_bad("ForgeInvNonEq", inv_k, &b1, p0, v(a))?;
    chk_bad(
        "ForgeInvBad",
        inv_k,
        &b1,
        p0,
        eq(bin(op, v(a), v(a)), id_c.clone()),
    )?;
    chk_bad("ForgeInvVacPrem", inv_k, &b1, &pf, inv_c.clone())?;
    chk_bad(
        "ForgeInvTwoPrems",
        inv_k,
        &b1,
        &[TheoryExpr::ne(v(a), id_c.clone()), f_lit.clone()],
        inv_c.clone(),
    )?;
    chk_bad(
        "ForgeInvWrongVar",
        inv_k,
        &b2,
        &[TheoryExpr::ne(v(b), id_c.clone())],
        inv_c.clone(),
    )?;
    chk_bad(
        "ForgeInvSelfNe",
        inv_k,
        &b1,
        &[TheoryExpr::ne(v(a), v(a))],
        inv_c,
    )?;
    chk_bad("ForgeIdemNonBin", idem_k, &b1, p0, eq(v(a), v(a)))?;
    chk_bad("ForgeIdemNonEq", idem_k, &b1, p0, v(a))?;
    chk_bad("ForgeIdemBad", idem_k, &b1, p0, triv_eq.clone())?;
    chk_bad(
        "ForgeIdemVacPrem",
        idem_k,
        &b1,
        &pf,
        eq(bin(op, v(a), v(a)), v(a)),
    )?;
    chk_bad(
        "ForgeDistBadExp",
        dist_k,
        &b3,
        p0,
        eq(bin(op, v(a), bin(op2, v(b), v(c))), bin(op2, v(a), v(b))),
    )?;
    chk_bad(
        "ForgeDistBadIn",
        dist_k,
        &b3,
        p0,
        eq(
            bin(op, v(a), v(b)),
            bin(op2, bin(op, v(a), v(b)), bin(op, v(a), v(c))),
        ),
    )?;
    chk_bad("ForgeDistNonEq", dist_k, &b3, p0, v(a))?;
    chk_bad("ForgeDistBad", dist_k, &b3, p0, triv_eq.clone())?;
    chk_bad("ForgeDistVacPrem", dist_k, &b3, &pf, dist_c)?;
    chk_bad(
        "ForgeReflConst",
        refl_k,
        &b1,
        p0,
        bin(rel, zero.clone(), v(a)),
    )?;
    chk_bad("ForgeReflBad", refl_k, &b2, p0, bin(rel, v(a), v(b)))?;
    chk_bad("ForgeReflNonRel", refl_k, &b1, p0, v(a))?;
    chk_bad("ForgeReflVacPrem", refl_k, &b1, &pf, bin(rel, v(a), v(a)))?;
    chk_bad("ForgeAntiNoPrem", anti_k, &b2, p0, eq(v(a), v(b)))?;
    chk_bad(
        "ForgeAntiExtraF",
        anti_k,
        &b2,
        &[bin(rel, v(a), v(b)), bin(rel, v(b), v(a)), f_lit.clone()],
        eq(v(a), v(b)),
    )?;
    chk_bad(
        "ForgeAntiMissBa",
        anti_k,
        &b2,
        &[bin(rel, v(a), v(b)), f_lit.clone()],
        eq(v(a), v(b)),
    )?;
    chk_bad(
        "ForgeAntiNonVar",
        anti_k,
        &b2,
        &anti_p,
        eq(zero.clone(), v(b)),
    )?;
    chk_bad("ForgeAntiSameV", anti_k, &b1, &anti_p, eq(v(a), v(a)))?;
    chk_bad("ForgeAntiNonEq", anti_k, &b2, &anti_p, v(a))?;
    chk_bad("ForgeTransNoPrem", tr_k, &b3, &[v(a)], bin(rel, v(a), v(c)))?;
    chk_bad(
        "ForgeTransExtraF",
        tr_k,
        &b3,
        &[bin(rel, v(a), v(b)), bin(rel, v(b), v(c)), f_lit.clone()],
        bin(rel, v(a), v(c)),
    )?;
    chk_bad(
        "ForgeTransNonVar",
        tr_k,
        &b3,
        &trans_p,
        bin(rel, zero.clone(), v(c)),
    )?;
    chk_bad("ForgeTransSameV", tr_k, &b1, &trans_p, bin(rel, v(a), v(a)))?;
    chk_bad("ForgeTransNonRel", tr_k, &b3, &trans_p, v(a))?;
    chk_bad(
        "ForgeTransBadP1",
        tr_k,
        &b3,
        &[t_lit, bin(rel, v(b), v(c))],
        bin(rel, v(a), v(c)),
    )?;
    chk_bad(
        "ForgeTransBadP2",
        tr_k,
        &b3,
        &[bin(rel, v(a), zero.clone()), bin(rel, v(b), v(c))],
        bin(rel, v(a), v(c)),
    )?;
    chk_bad(
        "ForgeTransBadP3",
        tr_k,
        &b3,
        &[bin(rel, v(a), v(a)), bin(rel, v(b), v(c))],
        bin(rel, v(a), v(c)),
    )?;
    chk_bad(
        "ForgeTransMissBc",
        tr_k,
        &b3,
        &[bin(rel, v(a), v(b)), bin(rel, v(a), v(b))],
        bin(rel, v(a), v(c)),
    )?;
    chk_bad(
        "ForgeTotalNonVar",
        K::Total(rel),
        &b2,
        p0,
        TheoryExpr::binary(TheoryBinOp::Or, bin(rel, zero, v(b)), bin(rel, v(b), v(a))),
    )?;
    chk_bad("ForgeTotalBad", K::Total(rel), &b2, p0, triv_eq)?;
    chk_bad(
        "ForgeTotalBadArg",
        K::Total(rel),
        &b2,
        p0,
        TheoryExpr::binary(TheoryBinOp::Or, v(a), v(b)),
    )?;
    chk_bad("ForgeTotalVacPrm", K::Total(rel), &b2, &pf, tot_c)?;

    // Valid reversed-direction, guarded inverse, antisymmetric, & transitive shapes MUST pass.
    let mut chk_ok =
        |nm: &str, k: K, bs: &[SymId], ps: Vec<TheoryExpr>, c: TheoryExpr| -> TestRes {
            let law = TheoryLaw {
                name: l_sym,
                kind: k,
                binders: bs.to_vec(),
                premises: ps,
                conclusion: c,
                span: sp,
            };
            register_single(&mut interner, nm, law).map_err(|e| format!("{nm}: {e:?}"))?;
            Ok(())
        };
    chk_ok(
        "ValidAssocRev",
        K::Associative(op),
        &b3,
        vec![],
        eq(
            bin(op, v(a), bin(op, v(b), v(c))),
            bin(op, bin(op, v(a), v(b)), v(c)),
        ),
    )?;
    chk_ok(
        "ValidIdRevRight",
        id_k,
        &b1,
        vec![],
        eq(v(a), bin(op, v(a), id_c.clone())),
    )?;
    chk_ok(
        "ValidInvRevLeft",
        inv_k,
        &b1,
        vec![],
        eq(
            id_c.clone(),
            bin(op, TheoryExpr::call(inv, vec![v(a)]), v(a)),
        ),
    )?;
    chk_ok(
        "ValidInvRevGuard",
        inv_k,
        &b1,
        vec![TheoryExpr::ne(id_c.clone(), v(a))],
        eq(bin(op, v(a), TheoryExpr::call(inv, vec![v(a)])), id_c),
    )?;
    chk_ok(
        "ValidIdemRev",
        K::Idempotent(op),
        &b1,
        vec![],
        eq(v(a), bin(op, v(a), v(a))),
    )?;
    chk_ok(
        "ValidRightDist",
        dist_k,
        &b3,
        vec![],
        eq(
            bin(op2, bin(op, v(a), v(c)), bin(op, v(b), v(c))),
            bin(op, bin(op2, v(a), v(b)), v(c)),
        ),
    )?;
    chk_ok(
        "ValidAnti",
        K::Antisymmetric(rel),
        &b2,
        anti_p,
        eq(v(a), v(b)),
    )?;
    chk_ok(
        "ValidTransRevOrd",
        K::Transitive(rel),
        &b3,
        vec![bin(rel, v(b), v(c)), bin(rel, v(a), v(b))],
        bin(rel, v(a), v(c)),
    )?;
    Ok(())
}

#[test]
fn morphism_rejects_mismatched_arrow_param_and_return_types() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let int_ty = arena.int_ty;
    let bool_ty = arena.bool_ty;
    let sp = Span::synthetic();
    let mut reg = TheoryRegistry::new();

    let (t_sym, op_int, op_bool, op_ret, idem_sym) = (
        interner.intern("T"),
        interner.intern("op_int"),
        interner.intern("op_bool"),
        interner.intern("op_ret"),
        interner.intern("idem"),
    );
    let a = interner.intern("a");
    let idem_law = |interner: &mut Interner, f| {
        mk_law(
            interner,
            "idem",
            TheoryLawKind::Idempotent(f),
            vec![a],
            Vec::new(),
            TheoryExpr::eq(
                TheoryExpr::call(f, vec![TheoryExpr::var(a), TheoryExpr::var(a)]),
                TheoryExpr::var(a),
            ),
        )
    };
    let src = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("SrcInt"),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: vec![plain_op(op_int, 2, int_ty, int_ty, sp)],
                erased_predicates: Vec::new(),
                laws: vec![idem_law(&mut interner, op_int)],
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let dst_param = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("DstBoolParam"),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: vec![plain_op(op_bool, 2, bool_ty, int_ty, sp)],
                erased_predicates: Vec::new(),
                laws: vec![idem_law(&mut interner, op_bool)],
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let dst_ret = reg
        .register_theory(
            TheoryDecl {
                name: interner.intern("DstBoolRet"),
                type_params: vec![t_sym],
                imports: Vec::new(),
                ops: vec![plain_op(op_ret, 2, int_ty, bool_ty, sp)],
                erased_predicates: Vec::new(),
                laws: vec![idem_law(&mut interner, op_ret)],
                span: sp,
            },
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let Err(err_p) = check_theory_morphism(
        &reg,
        &TheoryMorphismSpec {
            name: interner.intern("BadParamMorph"),
            source: src,
            target: dst_param,
            op_map: vec![(op_bool, op_int)],
            law_transport: vec![(idem_sym, idem_sym)],
            span: sp,
        },
        &interner,
    ) else {
        return Err("morphism mapping (Int, Int) -> Int to (Bool, Bool) -> Int must fail".into());
    };
    assert_eq!(err_p[0].code(), E_THEORY_MORPHISM_INVALID);

    let Err(err_r) = check_theory_morphism(
        &reg,
        &TheoryMorphismSpec {
            name: interner.intern("BadRetMorph"),
            source: src,
            target: dst_ret,
            op_map: vec![(op_ret, op_int)],
            law_transport: vec![(idem_sym, idem_sym)],
            span: sp,
        },
        &interner,
    ) else {
        return Err("morphism mapping (Int, Int) -> Int to (Int, Int) -> Bool must fail".into());
    };
    assert_eq!(err_r[0].code(), E_THEORY_MORPHISM_INVALID);
    Ok(())
}

#[test]
fn norm_sort_all_expr_variants_nested_ac_and_identity() {
    let mut interner = Interner::new();
    let (add, zero, f, x, y, z, tag) = (
        interner.intern("add"),
        interner.intern("zero"),
        interner.intern("f"),
        interner.intern("x"),
        interner.intern("y"),
        interner.intern("z"),
        interner.intern("ok"),
    );
    let id_c = TheoryExpr::call(zero, Vec::new());
    let bin = |l, r| TheoryExpr::call(add, vec![l, r]);

    // 1. All-identity spine collapses to identity constant.
    assert_eq!(
        normalize_comm_monoid_expr(&bin(id_c.clone(), id_c.clone()), add, Some(zero)),
        id_c
    );

    // 2. Left-nested vs right-nested with reversed leaves + identity normalize identically.
    let left_nested = bin(
        bin(bin(TheoryExpr::var(z), id_c.clone()), TheoryExpr::var(y)),
        TheoryExpr::var(x),
    );
    let right_nested = bin(
        TheoryExpr::var(x),
        bin(TheoryExpr::var(y), bin(TheoryExpr::var(z), id_c)),
    );
    let nf_l = normalize_comm_monoid_expr(&left_nested, add, Some(zero));
    let nf_r = normalize_comm_monoid_expr(&right_nested, add, Some(zero));
    assert_eq!(nf_l, nf_r);
    assert_eq!(normalize_comm_monoid_expr(&nf_l, add, Some(zero)), nf_l);

    // 3. Nested AC expressions inside every TheoryExpr/TheoryVal variant + duplicate leaves
    //    exercising cmp_expr_shallow and all expr_rank arms.
    let v = TheoryExpr::var;
    let val_tup = TheoryExpr::Val(TheoryVal::Tuple(vec![
        TheoryVal::Bool(true),
        TheoryVal::Int(Int::from(7i64)),
        TheoryVal::Atom(tag),
    ]));
    let un = TheoryExpr::unary(TheoryUnOp::Neg, bin(v(y), v(x)));
    let bi = TheoryExpr::binary(TheoryBinOp::Eq, bin(v(y), v(x)), bin(v(x), v(y)));
    let ife = TheoryExpr::If {
        cond: Box::new(TheoryExpr::bool_lit(true)),
        then_branch: Box::new(bin(v(y), v(x))),
        else_branch: Box::new(v(z)),
    };
    let tup = TheoryExpr::Tuple(vec![bin(v(y), v(x))]);
    let call_f = TheoryExpr::call(f, vec![bin(v(y), v(x))]);
    let let_e = TheoryExpr::Let {
        name: x,
        value: Box::new(bin(v(y), v(z))),
        body: Box::new(bin(v(x), v(y))),
    };
    for leaf in [val_tup, v(x), un, bi, ife, tup, call_f, let_e] {
        let dup = bin(leaf.clone(), leaf);
        let nf = normalize_comm_monoid_expr(&dup, add, None);
        assert_eq!(normalize_comm_monoid_expr(&nf, add, None), nf);
    }

    // 4. Right-heavier merge branch (`right.len() > leaves.len()`).
    let right_heavy = bin(v(x), bin(v(y), v(z)));
    let left_heavy = bin(bin(v(z), v(y)), v(x));
    assert_eq!(
        normalize_comm_monoid_expr(&right_heavy, add, Some(zero)),
        normalize_comm_monoid_expr(&left_heavy, add, Some(zero))
    );

    // 5. Large (>= 64 leaves) spine with duplicate leaves exercises linear radix sort + tie-break.
    let (mut big_l, mut big_r) = (v(x), v(x));
    for i in 0..80usize {
        let sym = interner.intern(&format!("k_{}", i % 40));
        let rev_sym = interner.intern(&format!("k_{}", (79 - i) % 40));
        big_l = bin(big_l, v(sym));
        big_r = bin(v(rev_sym), big_r);
    }
    assert_eq!(
        normalize_comm_monoid_expr(&big_l, add, Some(zero)),
        normalize_comm_monoid_expr(&big_r, add, Some(zero))
    );
}

#[test]
fn norm_sort_bigint_and_total_structural_ordering() {
    let mut interner = Interner::new();
    let (add, f, g, x, y, z) = (
        interner.intern("add"),
        interner.intern("f"),
        interner.intern("g"),
        interner.intern("x"),
        interner.intern("y"),
        interner.intern("z"),
    );
    let v = TheoryExpr::var;
    let bin = |l, r| TheoryExpr::call(add, vec![l, r]);

    // 1. Distinct BigInts > i64::MAX must hash & order canonically in AC normalization.
    let p15 = Int::from(1_000_000_000_000_000i64);
    let b1 = p15.mul(&p15); // 10^30
    let b2 = b1.add(&Int::from(1i64)); // 10^30 + 1
    assert_ne!(b1, b2);
    let e1 = TheoryExpr::Val(TheoryVal::Int(b1.clone()));
    let e2 = TheoryExpr::Val(TheoryVal::Int(b2.clone()));
    assert_eq!(cmp_theory_expr_total(&e1, &e2), Ordering::Less);
    assert_eq!(cmp_theory_expr_total(&e2, &e1), Ordering::Greater);
    assert_eq!(
        normalize_comm_monoid_expr(&bin(e1.clone(), e2.clone()), add, None),
        normalize_comm_monoid_expr(&bin(e2.clone(), e1.clone()), add, None)
    );

    // 2. Total structural order across all 4 TheoryVal & 8 TheoryExpr ranks + same-variant ties.
    let val_rank_chain = [
        TheoryExpr::Val(TheoryVal::Bool(false)),
        TheoryExpr::Val(TheoryVal::Bool(true)),
        e1,
        e2,
        TheoryExpr::Val(TheoryVal::Atom(x)),
        TheoryExpr::Val(TheoryVal::Atom(y)),
        TheoryExpr::Val(TheoryVal::Tuple(vec![TheoryVal::Bool(false)])),
        TheoryExpr::Val(TheoryVal::Tuple(vec![TheoryVal::Bool(true)])),
        TheoryExpr::Val(TheoryVal::Tuple(vec![
            TheoryVal::Bool(false),
            TheoryVal::Int(b1),
        ])),
    ];
    for w in val_rank_chain.windows(2) {
        assert_eq!(cmp_theory_expr_total(&w[0], &w[1]), Ordering::Less);
        assert_eq!(cmp_theory_expr_total(&w[1], &w[0]), Ordering::Greater);
        assert_eq!(cmp_theory_expr_total(&w[0], &w[0]), Ordering::Equal);
    }

    let expr_chain = [
        TheoryExpr::Val(TheoryVal::Bool(false)),
        v(x),
        v(y),
        TheoryExpr::unary(TheoryUnOp::Neg, v(x)),
        TheoryExpr::unary(TheoryUnOp::Neg, v(y)),
        TheoryExpr::unary(TheoryUnOp::Not, v(x)),
        TheoryExpr::binary(TheoryBinOp::Eq, v(x), v(x)),
        TheoryExpr::binary(TheoryBinOp::Eq, v(x), v(y)),
        TheoryExpr::binary(TheoryBinOp::Ne, v(x), v(x)),
        TheoryExpr::If {
            cond: Box::new(TheoryExpr::bool_lit(false)),
            then_branch: Box::new(v(x)),
            else_branch: Box::new(v(y)),
        },
        TheoryExpr::If {
            cond: Box::new(TheoryExpr::bool_lit(true)),
            then_branch: Box::new(v(x)),
            else_branch: Box::new(v(z)),
        },
        TheoryExpr::Tuple(vec![v(x)]),
        TheoryExpr::Tuple(vec![v(y)]),
        TheoryExpr::Tuple(vec![v(x), v(y)]),
        TheoryExpr::call(f, vec![v(x)]),
        TheoryExpr::call(f, vec![v(y)]),
        TheoryExpr::call(f, vec![v(x), v(y)]),
        TheoryExpr::call(g, vec![v(x)]),
        TheoryExpr::Let {
            name: x,
            value: Box::new(v(x)),
            body: Box::new(v(x)),
        },
        TheoryExpr::Let {
            name: x,
            value: Box::new(v(x)),
            body: Box::new(v(y)),
        },
        TheoryExpr::Let {
            name: y,
            value: Box::new(v(x)),
            body: Box::new(v(x)),
        },
    ];
    for (i, lhs) in expr_chain.iter().enumerate() {
        assert_eq!(cmp_theory_expr_total(lhs, lhs), Ordering::Equal);
        for rhs in &expr_chain[(i + 1)..] {
            let ord = cmp_theory_expr_total(lhs, rhs);
            assert_ne!(ord, Ordering::Equal);
            assert_eq!(cmp_theory_expr_total(rhs, lhs), ord.reverse());
        }
    }
}
