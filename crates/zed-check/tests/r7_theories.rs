//! Unit and integration tests for `zed_check::theories` (`R7-03b/theories`):
//! algebraic `theory`/`model` registry, diamond import expansion, partial
//! intersection operations, proof-grade model conformance, interface-pinned
//! BLAKE3 theory digests, operator elaboration, theory morphisms, `#chain`
//! equational/ordered derivations, statement quality, and deep iterative safety.

#![forbid(unsafe_code)]

use std::collections::hash_map::DefaultHasher;
use std::error::Error;
use std::hash::{Hash, Hasher as _};

use zed_check::theories::{
    ArrowRequirement, CarrierAxiomStatus, ChainDerivation, ChainLinkKind, ChainRelation, ChainStep,
    E_CHAIN_INVALID_STEP, E_MODEL_MISSING_MEMBER, E_MODEL_TYPE_MISMATCH, E_MODEL_UNPROVED_LAW,
    E_THEORY_DUPLICATE_MEMBER, E_THEORY_FORWARD_REF, E_THEORY_IMPORT_CYCLE,
    E_THEORY_MORPHISM_INVALID, E_THEORY_NO_LAWS, E_THEORY_OP_AMBIGUOUS,
    E_THEORY_OP_REFUTED_CARRIER, E_THEORY_OP_REQUIRES_COMM, E_THEORY_UNKNOWN_BASE, LawHeadIndex,
    ModelDecl, ModelLawProof, ModelOpImpl, TheoryBinOp, TheoryDecl, TheoryError,
    TheoryEvidenceGrade, TheoryExpr, TheoryId, TheoryImport, TheoryLaw, TheoryLawKind,
    TheoryMorphismSpec, TheoryOpSpec, TheoryParamBinding, TheoryPath, TheoryPathStep,
    TheoryPredicateSpec, TheoryRegistry, TheoryRewriteDir, TheorySurfaceOp, TheoryUnOp, TheoryVal,
    analyze_statement_quality, check_theory_morphism, collect_free_vars, comm_ring_theory,
    elaborate_theory_op, expr_digest, expr_node_count, field_theory, group_theory, monoid_theory,
    non_comm_ring_theory, ordered_set_theory, rewrite_at_path, semigroup_theory, subst_expr,
    verify_chain_derivation,
};
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode};

type TestRes = Result<(), Box<dyn Error>>;

fn fake_digest(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn make_conforming_model(
    reg: &TheoryRegistry,
    tid: TheoryId,
    name: SymId,
    carrier_ty: TypeId,
    carrier_name: SymId,
    impl_tag: &str,
    grade: TheoryEvidenceGrade,
) -> Result<ModelDecl, Box<dyn Error>> {
    let exp = reg.expanded(tid).ok_or("missing theory")?;
    let sp = Span::synthetic();
    let ops = exp
        .ops
        .iter()
        .map(|o| ModelOpImpl {
            name: o.name,
            arrows: o.arrows.clone(),
            via_ufcs: false,
            impl_digest: fake_digest(&format!("{impl_tag}.op.{:?}", o.name)),
            span: sp,
        })
        .collect();
    let erased_preds = exp
        .erased_predicates
        .iter()
        .map(|p| (p.name, true, sp))
        .collect();
    let law_proofs = exp
        .laws
        .iter()
        .map(|l| ModelLawProof {
            law_name: l.name,
            grade,
            waiver_reason: None,
            is_refuted: false,
            counterexample: None,
            witness_digest: fake_digest(&format!("{impl_tag}.law.{:?}", l.name)),
            span: sp,
        })
        .collect();
    Ok(ModelDecl {
        name,
        carrier_ty,
        carrier_name,
        carrier_axioms: vec![CarrierAxiomStatus::Valid],
        impl_digest: fake_digest(impl_tag),
        ops,
        erased_preds,
        law_proofs,
        span: sp,
    })
}

#[test]
fn register_standard_hierarchy_diamond_imports_and_interface_digest_invariance() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let rat_ty = arena.rat_ty;
    let div_zero = arena.intern(TypeNode::Atom(interner.intern("divByZero")));

    let mut reg = TheoryRegistry::new();
    assert!(reg.is_empty());
    let mut add_th = |d, int: &Interner| {
        reg.register_theory(d, &arena, int)
            .map_err(|e| format!("{e:?}"))
    };
    let sg = add_th(semigroup_theory(rat_ty, &mut interner, sp), &interner)?;
    let mon = add_th(monoid_theory(sg, rat_ty, &mut interner, sp), &interner)?;
    let grp = add_th(group_theory(mon, rat_ty, &mut interner, sp), &interner)?;
    let ncr = add_th(non_comm_ring_theory(rat_ty, &mut interner, sp), &interner)?;
    let cr = add_th(comm_ring_theory(ncr, &mut interner, sp), &interner)?;
    let fld = add_th(
        field_theory(cr, rat_ty, div_zero, &mut interner, sp),
        &interner,
    )?;
    let ord = add_th(
        ordered_set_theory(rat_ty, arena.bool_ty, &mut interner, sp),
        &interner,
    )?;
    assert_eq!(reg.len(), 7);

    // Diamond import: OrderedField imports both Field and OrderedSet (and re-imports CommRing).
    let pred_pos = TheoryPredicateSpec {
        name: interner.intern("is_positive"),
        arity: 1,
        signature_digest: fake_digest("pred.is_positive"),
        span: sp,
    };
    let ord_field_decl = TheoryDecl {
        name: interner.intern("OrderedField"),
        type_params: vec![interner.intern("T")],
        imports: vec![
            TheoryImport::plain(fld, sp),
            TheoryImport::plain(cr, sp),
            TheoryImport::plain(ord, sp),
        ],
        ops: Vec::new(),
        erased_predicates: vec![pred_pos],
        laws: Vec::new(),
        span: sp,
    };
    let ofld = reg
        .register_theory(ord_field_decl, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let exp = reg.expanded(ofld).ok_or("missing OrderedField")?;
    assert!(exp.has_commutative_add);
    assert!(exp.has_commutative_mul);
    assert!(exp.has_inv_op);
    assert_eq!(exp.erased_predicates.len(), 1);
    assert_eq!(reg.lookup_by_name(exp.name), Some(ofld));
    assert_eq!(reg.interface_digest(ofld), Some(exp.interface_digest));

    // Swap two models with completely different impl_digests: caller boundary MUST match!
    let m_a_name = interner.intern("RatModelA");
    let m_b_name = interner.intern("RatModelB");
    let carrier_sym = interner.intern("rat");
    let mut model_a = make_conforming_model(
        &reg,
        ofld,
        m_a_name,
        rat_ty,
        carrier_sym,
        "impl.provider.A",
        TheoryEvidenceGrade::Proved,
    )?;
    model_a.ops[0].via_ufcs = true;
    let model_b = make_conforming_model(
        &reg,
        ofld,
        m_b_name,
        rat_ty,
        carrier_sym,
        "impl.provider.B",
        TheoryEvidenceGrade::CheckedExhaustive,
    )?;

    let rep_a1 = reg
        .check_model_conformance(ofld, &model_a, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert!(!rep_a1.cache_hit);
    let rep_a2 = reg
        .check_model_conformance(ofld, &model_a, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert!(rep_a2.cache_hit);
    assert_eq!(
        reg.lookup_cached_conformance(rep_a1.model_cache_key_digest)
            .map(|r| r.caller_boundary),
        Some(rep_a1.caller_boundary)
    );

    let rep_b = reg
        .check_model_conformance(ofld, &model_b, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(rep_a1.caller_boundary, rep_b.caller_boundary);
    assert_ne!(rep_a1.model_cache_key_digest, rep_b.model_cache_key_digest);
    assert_eq!(rep_b.min_law_grade, TheoryEvidenceGrade::CheckedExhaustive);
    assert_eq!(grp, TheoryId(2));

    // Interning-order invariance: reverse symbol interning order yields identical interface_digest!
    let mut int2 = Interner::new();
    let arena2 = TypeArena::new();
    let _ = int2.intern("filler_z");
    let _ = int2.intern("filler_y");
    let _ = int2.intern("combine_assoc");
    let _ = int2.intern("combine");
    let mut reg2 = TheoryRegistry::new();
    let sg2 = reg2
        .register_theory(
            semigroup_theory(arena2.rat_ty, &mut int2, sp),
            &arena2,
            &int2,
        )
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(reg.interface_digest(sg), reg2.interface_digest(sg2));
    Ok(())
}

#[test]
fn theory_registration_rejects_no_laws_cycles_forward_refs_and_conflicts() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let mut reg = TheoryRegistry::new();

    // 1. No laws -> E_THEORY_NO_LAWS
    let no_laws = TheoryDecl {
        name: interner.intern("EmptyIface"),
        type_params: vec![interner.intern("T")],
        imports: Vec::new(),
        ops: Vec::new(),
        erased_predicates: Vec::new(),
        laws: Vec::new(),
        span: sp,
    };
    let err = reg.register_theory(no_laws, &arena, &interner);
    assert!(matches!(err, Err(ref v) if v[0].code() == E_THEORY_NO_LAWS));

    // 2. Forward reference inside partial op -> E_THEORY_FORWARD_REF
    let inv = interner.intern("inv");
    let zero = interner.intern("zero");
    let fwd_decl = TheoryDecl {
        name: interner.intern("BadField"),
        type_params: vec![interner.intern("T")],
        imports: Vec::new(),
        ops: vec![
            TheoryOpSpec {
                name: inv,
                arity: 1,
                arrows: vec![],
                referenced_ops: vec![zero],
                span: sp,
            },
            TheoryOpSpec {
                name: zero,
                arity: 0,
                arrows: vec![],
                referenced_ops: Vec::new(),
                span: sp,
            },
        ],
        erased_predicates: Vec::new(),
        laws: vec![TheoryLaw {
            name: interner.intern("triv"),
            kind: TheoryLawKind::Custom,
            binders: Vec::new(),
            premises: Vec::new(),
            conclusion: TheoryExpr::bool_lit(true),
            span: sp,
        }],
        span: sp,
    };
    let err_fwd = reg.register_theory(fwd_decl, &arena, &interner);
    assert!(matches!(err_fwd, Err(ref v) if v[0].code() == E_THEORY_FORWARD_REF));

    // 3. Unknown base & self cycle
    let bad_base = TheoryDecl {
        name: interner.intern("UnknownBase"),
        type_params: Vec::new(),
        imports: vec![TheoryImport::plain(TheoryId(99), sp)],
        ops: Vec::new(),
        erased_predicates: Vec::new(),
        laws: Vec::new(),
        span: sp,
    };
    let err_base = reg.register_theory(bad_base, &arena, &interner);
    assert!(matches!(err_base, Err(ref v) if v[0].code() == E_THEORY_UNKNOWN_BASE));

    let self_cyc = TheoryDecl {
        name: interner.intern("SelfCyc"),
        type_params: Vec::new(),
        imports: vec![TheoryImport::plain(TheoryId(0), sp)],
        ops: Vec::new(),
        erased_predicates: Vec::new(),
        laws: Vec::new(),
        span: sp,
    };
    let err_self = reg.register_theory(self_cyc, &arena, &interner);
    assert!(matches!(err_self, Err(ref v) if v[0].code() == E_THEORY_IMPORT_CYCLE));

    // 4. Mutual batch cycle A <-> B rejected iteratively
    let a_sym = interner.intern("CycA");
    let b_sym = interner.intern("CycB");
    let trivial_law = TheoryLaw {
        name: interner.intern("l"),
        kind: TheoryLawKind::Custom,
        binders: Vec::new(),
        premises: Vec::new(),
        conclusion: TheoryExpr::bool_lit(true),
        span: sp,
    };
    let decl_a = TheoryDecl {
        name: a_sym,
        type_params: Vec::new(),
        imports: Vec::new(),
        ops: Vec::new(),
        erased_predicates: Vec::new(),
        laws: vec![trivial_law.clone()],
        span: sp,
    };
    let decl_b = TheoryDecl {
        name: b_sym,
        type_params: Vec::new(),
        imports: Vec::new(),
        ops: Vec::new(),
        erased_predicates: Vec::new(),
        laws: vec![trivial_law],
        span: sp,
    };
    let batch_err = reg.register_batch_with_imports(
        vec![(decl_a, vec![b_sym]), (decl_b, vec![a_sym])],
        &arena,
        &interner,
    );
    assert!(matches!(batch_err, Err(ref v) if v[0].code() == E_THEORY_IMPORT_CYCLE));

    // 5. Duplicate theory, duplicate op, and conflicting imported op/law
    let sg = reg
        .register_theory(
            semigroup_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let dup_th = reg.register_theory(
        semigroup_theory(arena.int_ty, &mut interner, sp),
        &arena,
        &interner,
    );
    assert!(matches!(dup_th, Err(ref v) if v[0].code() == E_THEORY_DUPLICATE_MEMBER));

    let conflict_decl = TheoryDecl {
        name: interner.intern("ConflictChild"),
        type_params: Vec::new(),
        imports: vec![TheoryImport::plain(sg, sp)],
        ops: vec![TheoryOpSpec {
            name: interner.intern("combine"),
            arity: 1,
            arrows: Vec::new(),
            referenced_ops: Vec::new(),
            span: sp,
        }],
        erased_predicates: Vec::new(),
        laws: vec![TheoryLaw {
            name: interner.intern("combine_assoc"),
            kind: TheoryLawKind::Custom,
            binders: Vec::new(),
            premises: Vec::new(),
            conclusion: TheoryExpr::bool_lit(false),
            span: sp,
        }],
        span: sp,
    };
    let err_conf = reg.register_theory(conflict_decl, &arena, &interner);
    assert!(
        matches!(err_conf, Err(ref v) if v.len() == 2 && v[0].code() == E_THEORY_DUPLICATE_MEMBER)
    );
    Ok(())
}

#[test]
fn model_conformance_rejects_junk_totalizations_weak_grades_impure_erased_and_f64_field() -> TestRes
{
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
    let mut fld_decl = field_theory(cr, rat_ty, div_zero, &mut interner, sp);
    fld_decl.erased_predicates.push(TheoryPredicateSpec {
        name: interner.intern("canonical"),
        arity: 1,
        signature_digest: fake_digest("pred.canonical"),
        span: sp,
    });
    let fld = reg
        .register_theory(fld_decl, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;

    let base_model = make_conforming_model(
        &reg,
        fld,
        interner.intern("BadFieldModel"),
        rat_ty,
        interner.intern("rat"),
        "bad.base",
        TheoryEvidenceGrade::Proved,
    )?;

    // 1. Junk totalization: `inv(0) = 0` drops the `#divByZero` failure arrow!
    let mut junk = base_model.clone();
    junk.impl_digest = fake_digest("bad.junk");
    let inv_sym = interner.intern("inv");
    for op in &mut junk.ops {
        if op.name == inv_sym {
            op.arrows.retain(|a| !a.is_failure_arrow);
        }
    }
    let e_junk = reg.check_model_conformance(fld, &junk, &arena, &interner);
    assert!(matches!(e_junk, Err(ref v) if v[0].code() == E_MODEL_TYPE_MISMATCH));

    // 2. Missing op & missing @erased predicate
    let mut missing = base_model.clone();
    missing.impl_digest = fake_digest("bad.missing");
    missing.ops.pop();
    missing.erased_preds.clear();
    let e_miss = reg.check_model_conformance(fld, &missing, &arena, &interner);
    assert!(matches!(e_miss, Err(ref v) if v.len() == 2 && v[0].code() == E_MODEL_MISSING_MEMBER));

    // 3. Impure @erased predicate rejected
    let mut impure = base_model.clone();
    impure.impl_digest = fake_digest("bad.impure");
    impure.erased_preds[0].1 = false;
    let e_impure = reg.check_model_conformance(fld, &impure, &arena, &interner);
    assert!(matches!(e_impure, Err(ref v) if v[0].code() == E_MODEL_TYPE_MISMATCH));

    // 4. Below-proof-grade law (`Assumed`, `Bounded`, `Obligated`, `Unknown`) rejected
    for weak in [
        TheoryEvidenceGrade::Assumed,
        TheoryEvidenceGrade::Bounded,
        TheoryEvidenceGrade::Obligated,
        TheoryEvidenceGrade::Unknown,
    ] {
        let mut m = base_model.clone();
        m.impl_digest = fake_digest(&format!("bad.grade.{weak:?}"));
        m.law_proofs[0].grade = weak;
        let e = reg.check_model_conformance(fld, &m, &arena, &interner);
        assert!(matches!(e, Err(ref v) if v[0].code() == E_MODEL_UNPROVED_LAW));
    }

    // 5. Refuted law overrides waiver; refuted f64 carrier rejected for Field!
    let mut f64_model = base_model;
    f64_model.impl_digest = fake_digest("bad.f64");
    f64_model.carrier_axioms = vec![CarrierAxiomStatus::Refuted {
        property: "add_assoc".to_owned(),
        witness: "(1e16 + -1e16) + 1.0 != 1e16 + (-1e16 + 1.0)".to_owned(),
    }];
    f64_model.law_proofs[0].is_refuted = true;
    f64_model.law_proofs[0].waiver_reason = Some("please trust".to_owned());
    let e_f64 = reg.check_model_conformance(fld, &f64_model, &arena, &interner);
    assert!(matches!(e_f64, Err(ref v) if v.len() == 2 && v[0].code() == E_MODEL_UNPROVED_LAW));
    Ok(())
}

#[test]
fn operator_elaboration_morphisms_and_statement_quality() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let t_ty = arena.rat_ty;
    let div_zero = arena.intern(TypeNode::Atom(interner.intern("divByZero")));
    let t_sym = interner.intern("T");

    let mut reg = TheoryRegistry::new();
    let mut add_th = |d, int: &Interner| {
        reg.register_theory(d, &arena, int)
            .map_err(|e| format!("{e:?}"))
    };
    let sg = add_th(semigroup_theory(t_ty, &mut interner, sp), &interner)?;
    let mon = add_th(monoid_theory(sg, t_ty, &mut interner, sp), &interner)?;
    let ncr = add_th(non_comm_ring_theory(t_ty, &mut interner, sp), &interner)?;
    let cr = add_th(comm_ring_theory(ncr, &mut interner, sp), &interner)?;
    let fld = add_th(
        field_theory(cr, t_ty, div_zero, &mut interner, sp),
        &interner,
    )?;

    // Non-commutative add theory rejects `+`!
    let add_sym = interner.intern("add");
    let non_comm_add = TheoryDecl {
        name: interner.intern("NonCommAdd"),
        type_params: vec![t_sym],
        imports: Vec::new(),
        ops: vec![TheoryOpSpec {
            name: add_sym,
            arity: 2,
            arrows: vec![ArrowRequirement {
                param_types: vec![t_ty, t_ty],
                guard: None,
                ret_type: t_ty,
                is_failure_arrow: false,
            }],
            referenced_ops: Vec::new(),
            span: sp,
        }],
        erased_predicates: Vec::new(),
        laws: vec![{
            let (a, b, c) = (
                interner.intern("a"),
                interner.intern("b"),
                interner.intern("c"),
            );
            let add_call = |x, y| TheoryExpr::call(add_sym, vec![x, y]);
            TheoryLaw {
                name: interner.intern("add_assoc"),
                kind: TheoryLawKind::Associative(add_sym),
                binders: vec![a, b, c],
                premises: Vec::new(),
                conclusion: TheoryExpr::eq(
                    add_call(
                        add_call(TheoryExpr::var(a), TheoryExpr::var(b)),
                        TheoryExpr::var(c),
                    ),
                    add_call(
                        TheoryExpr::var(a),
                        add_call(TheoryExpr::var(b), TheoryExpr::var(c)),
                    ),
                ),
                span: sp,
            }
        }],
        span: sp,
    };
    let nca = reg
        .register_theory(non_comm_add, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;

    let mk_bind = |param_name, theory, carrier_has_refuted_axioms| TheoryParamBinding {
        param_name,
        theory,
        carrier: t_sym,
        carrier_has_refuted_axioms,
    };
    let (s_f, s_nc, s_dr, s_r) = (
        interner.intern("f"),
        interner.intern("nc"),
        interner.intern("dr"),
        interner.intern("r"),
    );
    // Valid Field elaborates `+`, `*`, `-`, `/`, `0`, `1`
    let f_bind = mk_bind(s_f, fld, false);
    assert_eq!(
        elaborate_theory_op(&reg, &[f_bind], t_sym, TheorySurfaceOp::Add, sp, &interner)?
            .target_fields,
        vec!["add"]
    );
    assert_eq!(
        elaborate_theory_op(&reg, &[f_bind], t_sym, TheorySurfaceOp::Div, sp, &interner)?
            .target_fields,
        vec!["mul", "inv"]
    );
    // Rule 1: `+` rejected without commutativity on `add`
    let e_add = elaborate_theory_op(
        &reg,
        &[mk_bind(s_nc, nca, false)],
        t_sym,
        TheorySurfaceOp::Add,
        sp,
        &interner,
    );
    assert!(matches!(e_add, Err(ref e) if e.code() == E_THEORY_OP_REQUIRES_COMM));
    // Rule 2: `/` rejected on division ring without commutativity on `mul`
    let mut div_ring_decl = field_theory(ncr, t_ty, div_zero, &mut interner, sp);
    div_ring_decl.name = interner.intern("DivisionRing");
    let dr = reg
        .register_theory(div_ring_decl, &arena, &interner)
        .map_err(|e| format!("{e:?}"))?;
    let e_div = elaborate_theory_op(
        &reg,
        &[mk_bind(s_dr, dr, false)],
        t_sym,
        TheorySurfaceOp::Div,
        sp,
        &interner,
    );
    assert!(matches!(e_div, Err(ref e) if e.code() == E_THEORY_OP_REQUIRES_COMM));
    // Rule 3: Field on refuted carrier (`f64`) rejected
    let e_ref = elaborate_theory_op(
        &reg,
        &[mk_bind(s_f, fld, true)],
        t_sym,
        TheorySurfaceOp::Mul,
        sp,
        &interner,
    );
    assert!(matches!(e_ref, Err(ref e) if e.code() == E_THEORY_OP_REFUTED_CARRIER));
    // Rule 4: Two theory params on same carrier providing `add` -> Ambiguous with 2 repairs!
    let e_amb = elaborate_theory_op(
        &reg,
        &[f_bind, mk_bind(s_r, cr, false)],
        t_sym,
        TheorySurfaceOp::Add,
        sp,
        &interner,
    );
    match e_amb {
        Err(err) => {
            assert_eq!(err.code(), E_THEORY_OP_AMBIGUOUS);
            let diag = err.to_diag();
            assert_eq!(diag.repairs.len(), 2);
        }
        Ok(_) => return Err("expected ambiguity error".into()),
    }

    // Theory morphism: additive(CommRing) -> Monoid (add -> combine, zero -> empty)
    let morph = TheoryMorphismSpec {
        name: interner.intern("additive"),
        source: cr,
        target: mon,
        op_map: vec![
            (interner.intern("combine"), interner.intern("add")),
            (interner.intern("empty"), interner.intern("zero")),
        ],
        law_transport: vec![
            (
                interner.intern("combine_assoc"),
                interner.intern("add_assoc"),
            ),
            (
                interner.intern("left_identity"),
                interner.intern("add_zero"),
            ),
            (
                interner.intern("right_identity"),
                interner.intern("add_zero_right"),
            ),
        ],
        span: sp,
    };
    let vm = check_theory_morphism(&reg, &morph, &interner).map_err(|e| format!("{e:?}"))?;
    assert_eq!(Some(vm.source_interface_digest), reg.interface_digest(cr));
    assert_eq!(Some(vm.target_interface_digest), reg.interface_digest(mon));

    // Broken morphism missing a law transport is rejected
    let mut bad_morph = morph;
    bad_morph.law_transport.pop();
    let e_morph = check_theory_morphism(&reg, &bad_morph, &interner);
    assert!(matches!(e_morph, Err(ref v) if v[0].code() == E_THEORY_MORPHISM_INVALID));

    // Statement quality: vacuous premise + 1-/2-element trivial models
    let x = interner.intern("x");
    let mut mk_vac = |label: &str, premises: Vec<TheoryExpr>| TheoryLaw {
        name: interner.intern(label),
        kind: TheoryLawKind::Custom,
        binders: vec![x],
        premises,
        conclusion: TheoryExpr::bool_lit(false),
        span: sp,
    };
    let vac_laws = vec![
        mk_vac("vac_false", vec![TheoryExpr::bool_lit(false)]),
        mk_vac(
            "vac_contradict",
            vec![
                TheoryExpr::eq(TheoryExpr::var(x), TheoryExpr::int_lit(1)),
                TheoryExpr::eq(TheoryExpr::var(x), TheoryExpr::int_lit(2)),
            ],
        ),
        mk_vac(
            "vac_not_self",
            vec![TheoryExpr::ne(TheoryExpr::var(x), TheoryExpr::var(x))],
        ),
        mk_vac(
            "vac_p_not_p",
            vec![
                TheoryExpr::var(x),
                TheoryExpr::unary(TheoryUnOp::Not, TheoryExpr::var(x)),
            ],
        ),
    ];
    let sq = analyze_statement_quality(&vac_laws, &reg.expanded(mon).ok_or("missing mon")?.ops);
    assert_eq!(sq.vacuous_laws.len(), 4);
    assert!(sq.admits_trivial_1_model);
    assert!(sq.admits_trivial_2_model);
    let mon_exp = reg.expanded(mon).ok_or("missing mon")?;
    let mon_sq = analyze_statement_quality(&mon_exp.laws, &mon_exp.ops);
    assert!(mon_sq.vacuous_laws.is_empty());
    assert!(mon_sq.admits_trivial_1_model);
    assert!(mon_sq.admits_trivial_2_model);
    let fld_exp = reg.expanded(fld).ok_or("missing fld")?;
    let fld_sq = analyze_statement_quality(&fld_exp.laws, &fld_exp.ops);
    assert!(!fld_sq.admits_trivial_1_model);
    Ok(())
}

#[test]
fn chain_equational_and_ordered_derivations_and_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let mut reg = TheoryRegistry::new();
    let sg = reg
        .register_theory(
            semigroup_theory(arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;
    let mon = reg
        .register_theory(
            monoid_theory(sg, arena.int_ty, &mut interner, sp),
            &arena,
            &interner,
        )
        .map_err(|e| format!("{e:?}"))?;

    let combine = interner.intern("combine");
    let empty = interner.intern("empty");
    let (a, b, c) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let (va, vb, vc) = (TheoryExpr::var(a), TheoryExpr::var(b), TheoryExpr::var(c));
    let e0 = TheoryExpr::call(
        combine,
        vec![
            TheoryExpr::call(
                combine,
                vec![TheoryExpr::call(empty, Vec::new()), va.clone()],
            ),
            vb.clone(),
        ],
    );
    let e1 = TheoryExpr::call(combine, vec![va.clone(), vb.clone()]);
    let e2 = TheoryExpr::call(combine, vec![va.clone(), vb.clone()]);
    let e3 = TheoryExpr::call(
        combine,
        vec![
            va.clone(),
            TheoryExpr::call(
                combine,
                vec![vb.clone(), TheoryExpr::call(empty, Vec::new())],
            ),
        ],
    );

    let mk_step = |relation, justification| ChainStep {
        relation,
        justification,
        span: sp,
    };
    let deriv = ChainDerivation {
        theory: Some(mon),
        hypotheses: Vec::new(),
        claims: vec![e0, e1, e2, e3],
        steps: vec![
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: interner.intern("left_identity"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath(vec![TheoryPathStep::CallArg(0)]),
                    rewrite_rhs: false,
                    bindings: vec![(a, va.clone())],
                },
            ),
            mk_step(ChainRelation::Eq, ChainLinkKind::Reflexivity),
            mk_step(
                ChainRelation::Eq,
                ChainLinkKind::LawRewrite {
                    law_name: interner.intern("right_identity"),
                    direction: TheoryRewriteDir::LeftToRight,
                    at: TheoryPath(vec![TheoryPathStep::CallArg(1)]),
                    rewrite_rhs: true,
                    bindings: vec![(a, vb.clone())],
                },
            ),
        ],
        span: sp,
    };

    let empty_amb = FastHashMap::default();
    let vc_res = verify_chain_derivation(&reg, &empty_amb, &deriv, false, &interner)?;
    assert_eq!(vc_res.summary_relation, ChainRelation::Eq);
    assert_eq!(vc_res.grade, TheoryEvidenceGrade::Proved);
    assert_eq!(vc_res.cited_laws.len(), 2);

    // Ordered chain `a <= b < c` composes to `Lt`!
    let ord_deriv = ChainDerivation {
        theory: None,
        hypotheses: vec![
            TheoryExpr::binary(TheoryBinOp::Le, va.clone(), vb.clone()),
            TheoryExpr::binary(TheoryBinOp::Lt, vb.clone(), vc.clone()),
        ],
        claims: vec![va.clone(), vb.clone(), vc.clone()],
        steps: vec![
            mk_step(ChainRelation::Le, ChainLinkKind::Hypothesis),
            mk_step(ChainRelation::Lt, ChainLinkKind::Hypothesis),
        ],
        span: sp,
    };
    let ord_res = verify_chain_derivation(&reg, &empty_amb, &ord_deriv, false, &interner)?;
    assert_eq!(ord_res.summary_relation, ChainRelation::Lt);

    // Mixing `<` and `>` is rejected!
    let bad_mix = ChainDerivation {
        theory: None,
        hypotheses: vec![
            TheoryExpr::binary(TheoryBinOp::Lt, va.clone(), vb.clone()),
            TheoryExpr::binary(TheoryBinOp::Gt, vb.clone(), vc.clone()),
        ],
        claims: vec![va.clone(), vb.clone(), vc],
        steps: vec![
            mk_step(ChainRelation::Lt, ChainLinkKind::Hypothesis),
            mk_step(ChainRelation::Gt, ChainLinkKind::Hypothesis),
        ],
        span: sp,
    };
    let mix_err = verify_chain_derivation(&reg, &empty_amb, &bad_mix, false, &interner);
    assert!(matches!(mix_err, Err(ref e) if e.code() == E_CHAIN_INVALID_STEP));

    // `#assume` rejected when `allow_assumed == false`, lowers grade when `true`
    let assume_deriv = ChainDerivation {
        theory: None,
        hypotheses: Vec::new(),
        claims: vec![va.clone(), vb.clone()],
        steps: vec![mk_step(
            ChainRelation::Eq,
            ChainLinkKind::Assume {
                why: "external lemma".to_owned(),
            },
        )],
        span: sp,
    };
    assert!(verify_chain_derivation(&reg, &empty_amb, &assume_deriv, false, &interner).is_err());
    let assumed_ok = verify_chain_derivation(&reg, &empty_amb, &assume_deriv, true, &interner)?;
    assert_eq!(assumed_ok.grade, TheoryEvidenceGrade::Assumed);

    // Proof-hole leading-symbol candidate index
    let head_idx = LawHeadIndex::build(&reg.expanded(mon).ok_or("missing mon")?.laws);
    let probe = TheoryExpr::call(combine, vec![va, vb]);
    assert_eq!(head_idx.candidates_for(&probe).len(), 3);
    Ok(())
}

#[test]
fn deep_iterative_expr_val_and_capture_avoiding_subst_never_overflow() -> TestRes {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let sp = Span::synthetic();

    // 4,000-deep nested expression & value exercises iterative Clone/Eq/Hash/Digest/Drop.
    let mut deep = TheoryExpr::var(x);
    let mut deep_val = TheoryVal::Int(Int::from(7));
    for _ in 0..4_000 {
        deep = TheoryExpr::unary(TheoryUnOp::Neg, deep);
        deep_val = TheoryVal::Tuple(vec![deep_val]);
    }
    assert_eq!(expr_node_count(&deep), 4_001);
    let cloned = deep.clone();
    assert_eq!(deep, cloned);
    assert_eq!(
        expr_digest(&deep, &interner),
        expr_digest(&cloned, &interner)
    );
    let mut h1 = DefaultHasher::new();
    let mut h2 = DefaultHasher::new();
    deep.hash(&mut h1);
    cloned.hash(&mut h2);
    assert_eq!(h1.finish(), h2.finish());
    let cloned_val = deep_val.clone();
    assert_eq!(deep_val, cloned_val);

    let mut fvs = FastHashSet::default();
    collect_free_vars(&deep, &mut fvs);
    assert!(fvs.contains(&x));

    // Capture-avoiding substitution rejects capturing inner `Let` binder `y`.
    let let_expr = TheoryExpr::Let {
        name: y,
        value: Box::new(TheoryExpr::int_lit(1)),
        body: Box::new(TheoryExpr::binary(
            TheoryBinOp::Add,
            TheoryExpr::var(x),
            TheoryExpr::var(y),
        )),
    };
    let mut binds = FastHashMap::default();
    binds.insert(x, TheoryExpr::var(y));
    assert!(subst_expr(&let_expr, &binds, sp).is_err());

    // Rewrite capture detection inside `Let` body.
    assert!(
        rewrite_at_path(
            &let_expr,
            &TheoryPath(vec![TheoryPathStep::LetBody, TheoryPathStep::BinaryLhs]),
            &TheoryExpr::var(x),
            &TheoryExpr::var(y),
            0,
            sp,
        )
        .is_err()
    );

    // Exercise all TheoryExpr/TheoryVal/TheoryUnOp/TheoryBinOp/TheoryPathStep arms & diag renderers.
    let atom_v = TheoryVal::Atom(x);
    let tup_v = TheoryVal::Tuple(vec![
        TheoryVal::Bool(true),
        TheoryVal::Int(Int::from(3)),
        atom_v,
    ]);
    let all_bins = [
        TheoryBinOp::Add,
        TheoryBinOp::Sub,
        TheoryBinOp::Mul,
        TheoryBinOp::DivEuclid,
        TheoryBinOp::ModEuclid,
        TheoryBinOp::Eq,
        TheoryBinOp::Ne,
        TheoryBinOp::Lt,
        TheoryBinOp::Le,
        TheoryBinOp::Gt,
        TheoryBinOp::Ge,
        TheoryBinOp::And,
        TheoryBinOp::Or,
        TheoryBinOp::Implies,
    ];
    let mut rich = TheoryExpr::Val(tup_v.clone());
    for op in all_bins {
        rich = TheoryExpr::binary(
            op,
            rich,
            TheoryExpr::unary(TheoryUnOp::Abs, TheoryExpr::var(x)),
        );
    }
    let full = TheoryExpr::If {
        cond: Box::new(TheoryExpr::unary(
            TheoryUnOp::Not,
            TheoryExpr::bool_lit(false),
        )),
        then_branch: Box::new(TheoryExpr::Tuple(vec![rich, let_expr.clone()])),
        else_branch: Box::new(TheoryExpr::call(y, vec![TheoryExpr::var(x)])),
    };
    assert_eq!(full, full.clone());
    assert_ne!(full, TheoryExpr::bool_lit(true));
    let mut hf = DefaultHasher::new();
    full.hash(&mut hf);
    tup_v.hash(&mut hf);
    assert_ne!(expr_digest(&full, &interner), Digest::ZERO);
    collect_free_vars(&full, &mut fvs);
    assert!(subst_expr(&full, &FastHashMap::default(), sp).is_ok());
    let rw_ok = rewrite_at_path(
        &full,
        &TheoryPath(vec![TheoryPathStep::IfElse, TheoryPathStep::CallArg(0)]),
        &TheoryExpr::var(x),
        &TheoryExpr::int_lit(9),
        0,
        sp,
    )?;
    assert_ne!(rw_ok, full);
    for err in [
        TheoryError::RefutedCarrierForInv {
            theory: "Field".into(),
            carrier: "f64".into(),
            span: sp,
        },
        TheoryError::OpRequiresCommutativity {
            op: "+",
            theory: "T".into(),
            required_op: "add",
            span: sp,
        },
        TheoryError::AmbiguousTheoryOp {
            op: "+",
            field: "add".into(),
            first: "a".into(),
            second: "b".into(),
            span: sp,
        },
    ] {
        assert!(!err.to_diag().headline.is_empty());
    }
    Ok(())
}
