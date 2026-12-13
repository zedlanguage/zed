//! Adversarial hardening & edge-coverage regression suite for
//! `R7-02b/place-solver` Dual-Strategy Lowering & Safe Niche Unboxing
//! (`crates/zed-codegen/src/abi_dual`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::abi_dual::{
    AbiDualError, BuildProfile, DualLoweringConfig, DualNicheContext, DualNicheKind,
    LoweringStrategy, TaggedWord, classify_dual_niche, compute_layout_witness, decode_niche_word,
    emit_dual_strategy_stub_clif, emit_niche_boundary_clif, encode_niche_word, hash_dual_plan,
    hash_layout_witness, plan_module_dual_lowering, seal_result_row, verify_dual_lowering_plan,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::tag;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_atom(id: u32) -> ZirType {
    ZirType::Atom(Some(SymId(id)))
}

#[test]
fn unboxed_singleton_16byte_mixed_int_codec_and_clif_soundness() -> TestRes {
    let ctx = DualNicheContext {
        sole_singleton_wrapper: true,
        singleton_wrapper_tag: 77,
        ..DualNicheContext::default()
    };
    let p_big = classify_dual_niche(&ZirType::Int, None, ctx);
    assert_eq!(p_big.kind, DualNicheKind::UnboxedSingleton);
    assert_eq!(p_big.register_bytes, 16);
    assert!(!p_big.skips_rc_on_sentinels);

    // 16-byte UnboxedSingleton MUST fail closed on single-register 64-bit codec!
    assert!(matches!(
        encode_niche_word(&p_big, TaggedWord::int(42)),
        Err(AbiDualError::InvalidNicheValue(_))
    ));
    assert!(matches!(
        decode_niche_word(&p_big, 42),
        Err(AbiDualError::InvalidNicheRaw(_))
    ));

    // Boundary CLIF and MonomorphizedSpeed stub MUST pass 2 I64 regs `(tag, payload)`!
    let art = emit_niche_boundary_clif("unpack_single_big", &p_big)?;
    assert!(art.verified);
    assert_eq!(art.param_count, 2);
    assert_eq!(art.return_count, 2);

    let wit = compute_layout_witness(&ZirType::Int, None);
    let sr_big = seal_result_row(&ZirType::Int, None, ctx);
    assert_eq!(sr_big.niche_plan.register_bytes, 16);
    let stub = emit_dual_strategy_stub_clif(
        "mono_single_big",
        LoweringStrategy::MonomorphizedSpeed,
        &wit,
        &sr_big,
    )?;
    assert!(stub.verified);
    assert_eq!(stub.param_count, 2);
    assert_eq!(stub.return_count, 2);
    Ok(())
}

#[test]
fn unboxed_scalar_atom_union_validation_and_niche_witness_coverage() -> TestRes {
    // 1. Bare-atom union UnboxedScalar enforces atom-set membership on encode & decode!
    let u_atoms = ZirType::Union(vec![mk_atom(9), mk_atom(3)]);
    let p_atoms = classify_dual_niche(&u_atoms, None, DualNicheContext::default());
    assert_eq!(p_atoms.kind, DualNicheKind::UnboxedScalar);
    assert_eq!(p_atoms.atoms(), &[3, 9]);
    for id in [3u32, 9u32] {
        let w = TaggedWord::atom(id);
        let raw = encode_niche_word(&p_atoms, w)?;
        assert_eq!(decode_niche_word(&p_atoms, raw)?, w);
    }
    assert!(matches!(
        encode_niche_word(&p_atoms, TaggedWord::atom(42)),
        Err(AbiDualError::InvalidNicheValue(_))
    ));
    assert!(matches!(
        encode_niche_word(
            &p_atoms,
            TaggedWord {
                tag: tag::ATOM,
                payload: u64::MAX
            }
        ),
        Err(AbiDualError::InvalidNicheValue(_))
    ));
    assert!(matches!(
        decode_niche_word(&p_atoms, 42),
        Err(AbiDualError::InvalidNicheRaw(_))
    ));
    assert!(matches!(
        decode_niche_word(&p_atoms, u64::MAX),
        Err(AbiDualError::InvalidNicheRaw(_))
    ));

    // 2. Nested payloadless bare-atom union exceeding 32 atoms spills iteratively and stays UnboxedScalar (8 B).
    let nested_big = ZirType::Union(vec![
        ZirType::Union((0..20u32).map(mk_atom).collect()),
        ZirType::Union((20..36u32).map(mk_atom).collect()),
    ]);
    let big_plan = classify_dual_niche(&nested_big, None, DualNicheContext::default());
    assert_eq!(big_plan.kind, DualNicheKind::UnboxedScalar);
    assert_eq!(big_plan.register_bytes, 8);
    // 32 distinct atoms plus a 33rd nested arm stays UnboxedScalar (8 B) as well.
    let mut sub_atoms: Vec<ZirType> = (0..32u32).map(mk_atom).collect();
    sub_atoms.push(mk_atom(32));
    let nested_33 = ZirType::Union(vec![ZirType::Union(sub_atoms)]);
    let plan_33 = classify_dual_niche(&nested_33, None, DualNicheContext::default());
    assert_eq!(plan_33.kind, DualNicheKind::UnboxedScalar);
    assert_eq!(plan_33.register_bytes, 8);

    // 3. Direct scalar & bounded signed Int classification + seal_result_row coverage.
    let dom_signed =
        DomainSummary::from_interval(IntInterval::closed(Int::from(-100), Int::from(100)));
    assert_eq!(
        classify_dual_niche(
            &ZirType::Int,
            Some(&dom_signed),
            DualNicheContext::default()
        )
        .kind,
        DualNicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_dual_niche(&ZirType::F32, None, DualNicheContext::default()).kind,
        DualNicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_dual_niche(&ZirType::State(SymId(1)), None, DualNicheContext::default()).kind,
        DualNicheKind::UnboxedScalar
    );
    assert_eq!(
        classify_dual_niche(&mk_atom(5), None, DualNicheContext::default()).kind,
        DualNicheKind::UnboxedScalar
    );
    assert!(
        seal_result_row(&ZirType::F64, None, DualNicheContext::default()).is_sealed_monomorphic
    );
    assert!(
        !seal_result_row(&ZirType::Unknown, None, DualNicheContext::default())
            .is_sealed_monomorphic
    );
    assert!(
        !seal_result_row(
            &ZirType::Union(Vec::new()),
            None,
            DualNicheContext::default()
        )
        .is_sealed_monomorphic
    );

    // 4. Exhaustive compute_layout_witness & type_contains_function coverage (incl. Record/Array/Range/Tuple).
    for ty in [
        ZirType::State(SymId(2)),
        ZirType::F64,
        mk_atom(7),
        ZirType::Atom(None),
        ZirType::Unknown,
        ZirType::Union(vec![ZirType::Int, mk_atom(1)]),
        ZirType::Rat,
        ZirType::Bytes,
        ZirType::Array(Box::new(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        })),
        ZirType::Range(Box::new(ZirType::Int)),
        ZirType::Record(vec![(
            SymId(1),
            ZirType::Function {
                params: vec![],
                results: vec![ZirType::Unit],
            },
        )]),
        ZirType::Tuple(vec![ZirType::Function {
            params: vec![],
            results: vec![ZirType::Int],
        }]),
    ] {
        let w = compute_layout_witness(&ty, None);
        assert!(w.align >= 1);
    }
    Ok(())
}

#[test]
fn dual_plan_verifier_tamper_and_sealed_row_digest_integrity() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (reg, _) = b.create_region(RegionKind::Function, &[])?;
    let dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100)));
    let (_, v0) = b.emit_const(
        reg,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Union(vec![ZirType::Int, mk_atom(4)])).with_domain(dom),
        Span::synthetic(),
    )?;
    b.set_region_results(reg, &[v0])?;
    let fid = b.add_function(interner.intern("f0"), reg, true, Span::synthetic())?;
    b.set_entry(fid);
    let module = b.finish();

    let cfg = DualLoweringConfig::new(BuildProfile::Speed);
    let plan = plan_module_dual_lowering(&module, &cfg)?;
    verify_dual_lowering_plan(&module, &plan, &cfg)?;

    let rehash = |mut p: zed_codegen::abi_dual::DualLoweringPlan| {
        p.plan_digest = hash_dual_plan(&p);
        p
    };

    // Mutating sealed_results abi_boundary_materializes_word or atoms changes plan_digest!
    let mut m_sr = plan.clone();
    m_sr.func_plans[0].sealed_results[0]
        .niche_plan
        .abi_boundary_materializes_word = false;
    assert_ne!(hash_dual_plan(&m_sr), plan.plan_digest);

    // Strategy disagreeing with BuildProfile rejected.
    let mut bad_strat = plan.clone();
    bad_strat.strategy = LoweringStrategy::LayoutPolymorphicWitness;
    assert!(matches!(
        verify_dual_lowering_plan(&module, &rehash(bad_strat), &cfg),
        Err(AbiDualError::InvariantViolation(_))
    ));

    // Missing func_plans entry rejected.
    let mut bad_flen = plan.clone();
    bad_flen.func_plans.pop();
    assert!(matches!(
        verify_dual_lowering_plan(&module, &rehash(bad_flen), &cfg),
        Err(AbiDualError::InvariantViolation(_))
    ));

    // Out-of-order ValueId in value_entries rejected.
    let mut bad_vid = plan.clone();
    bad_vid.value_entries[0].value = zed_zir::ValueId(99);
    assert!(matches!(
        verify_dual_lowering_plan(&module, &rehash(bad_vid), &cfg),
        Err(AbiDualError::InvariantViolation(_))
    ));

    // Tampered witness layout_digest rejected even after plan_digest rehash!
    let mut bad_wit_dig = plan.clone();
    bad_wit_dig.value_entries[0].witness.layout_digest[0] ^= 0xFF;
    assert!(matches!(
        verify_dual_lowering_plan(&module, &rehash(bad_wit_dig), &cfg),
        Err(AbiDualError::InvariantViolation(_))
    ));
    Ok(())
}

#[test]
fn p0_3_dual_verifier_export_params_ownership_slots_and_atom_clif_guards() -> TestRes {
    // 1. Tuple/Record 8-byte HeapRc handle aligns ownership_slots == 1.
    for ty in [
        ZirType::Tuple(vec![ZirType::Bool, ZirType::F64]),
        ZirType::Tuple(vec![ZirType::Str, ZirType::Str, ZirType::Str]),
        ZirType::Record(vec![(SymId(1), ZirType::Bool), (SymId(2), ZirType::F64)]),
    ] {
        let w = compute_layout_witness(&ty, None);
        assert_eq!(
            (
                w.size,
                w.align,
                w.needs_drop,
                w.needs_dup,
                w.ownership_slots
            ),
            (8, 8, true, true, 1)
        );
    }

    // 2. Concrete ZirType::Atom(Some(sym)) populates inline_atoms and rejects foreign atom IDs.
    let atom_plan = classify_dual_niche(&mk_atom(42), None, DualNicheContext::default());
    assert_eq!(atom_plan.kind, DualNicheKind::UnboxedScalar);
    assert_eq!(atom_plan.atoms(), &[42]);
    assert_eq!(encode_niche_word(&atom_plan, TaggedWord::atom(42))?, 42);
    assert_eq!(decode_niche_word(&atom_plan, 42)?, TaggedWord::atom(42));
    assert!(matches!(
        encode_niche_word(&atom_plan, TaggedWord::atom(99)),
        Err(AbiDualError::InvalidNicheValue(_))
    ));
    assert!(matches!(
        decode_niche_word(&atom_plan, 99),
        Err(AbiDualError::InvalidNicheRaw(_))
    ));

    // 3. Forged register_bytes in CLIF emitters fail closed without OOB panic.
    let sr_ok = seal_result_row(&ZirType::Bool, None, DualNicheContext::default());
    let w_ok = compute_layout_witness(&ZirType::Bool, None);
    for (kind, bad_bytes) in [
        (DualNicheKind::UnboxedScalar, 16u8),
        (DualNicheKind::UnboxedSingleton, 24u8),
        (DualNicheKind::StandardWord, 8u8),
        (DualNicheKind::NichedF64, 16u8),
    ] {
        let mut bad_p = sr_ok.niche_plan;
        bad_p.kind = kind;
        bad_p.register_bytes = bad_bytes;
        assert!(matches!(
            emit_niche_boundary_clif("bad_niche", &bad_p),
            Err(AbiDualError::ClifVerification(_))
        ));
        let mut bad_sr = sr_ok;
        bad_sr.niche_plan = bad_p;
        assert!(matches!(
            emit_dual_strategy_stub_clif(
                "bad_stub",
                LoweringStrategy::MonomorphizedSpeed,
                &w_ok,
                &bad_sr
            ),
            Err(AbiDualError::ClifVerification(_))
        ));
    }

    // 4. Module with @export("c") params+results, polymorphic func, signed int, f64|atom, and Str.
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let dom_nn = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100)));
    let dom_signed =
        DomainSummary::from_interval(IntInterval::closed(Int::from(-10), Int::from(10)));
    let u_int = ZirType::Union(vec![ZirType::Int, mk_atom(4)]);
    let u_f64 = ZirType::Union(vec![ZirType::F64, mk_atom(5)]);

    let (r_exp, exp_ps) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(u_int.clone()).with_domain(dom_nn.clone()),
            name: None,
        }],
    )?;
    b.set_region_results(r_exp, &[exp_ps[0]])?;
    let f_exp = b.add_function(interner.intern("c_export"), r_exp, true, Span::synthetic())?;

    let (r_int, int_ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec {
                fact: EdgeFact::typed(u_int).with_domain(dom_signed),
                name: None,
            },
            ParamSpec {
                fact: EdgeFact::typed(u_f64),
                name: None,
            },
            ParamSpec {
                fact: EdgeFact::typed(ZirType::Str),
                name: None,
            },
        ],
    )?;
    b.set_region_results(r_int, &[int_ps[0]])?;
    let f_int = b.add_function(
        interner.intern("internal_poly"),
        r_int,
        true,
        Span::synthetic(),
    )?;
    b.set_entry(f_int);
    let module = b.finish();

    let mut cfg_fast = DualLoweringConfig::new(BuildProfile::Fast);
    cfg_fast.abi_export_funcs.insert(f_exp);
    cfg_fast.polymorphic_funcs.insert(f_int);
    let plan_fast = plan_module_dual_lowering(&module, &cfg_fast)?;
    verify_dual_lowering_plan(&module, &plan_fast, &cfg_fast)?;

    // Exported function param AND result materialize StandardWord in value_entries & sealed_results!
    assert_eq!(
        plan_fast.value_entries[exp_ps[0].0 as usize].niche.kind,
        DualNicheKind::StandardWord
    );
    assert_eq!(
        plan_fast.func_plans[f_exp.0 as usize].sealed_results[0]
            .niche_plan
            .kind,
        DualNicheKind::StandardWord
    );

    // BuildProfile::Fast plan rejected under BuildProfile::Lsp config (same strategy, diff profile)!
    let mut cfg_lsp = cfg_fast.clone();
    cfg_lsp.profile = BuildProfile::Lsp;
    assert!(matches!(
        verify_dual_lowering_plan(&module, &plan_fast, &cfg_lsp),
        Err(AbiDualError::InvariantViolation(_))
    ));

    let rehash = |mut p: zed_codegen::abi_dual::DualLoweringPlan| {
        p.plan_digest = hash_dual_plan(&p);
        p
    };

    // Forged NichedI64 on signed int[-10..10] | #none rejected!
    let mut bad_signed = plan_fast.clone();
    bad_signed.value_entries[int_ps[0].0 as usize].niche.kind =
        DualNicheKind::NichedI64 { bare_atom_count: 1 };
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_signed), &cfg_fast).is_err());

    // Forged NichedF64 without non_nan_proved rejected!
    let mut bad_f64 = plan_fast.clone();
    bad_f64.value_entries[int_ps[1].0 as usize].niche.kind = DualNicheKind::NichedF64;
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_f64), &cfg_fast).is_err());

    // Forged witness.size = 0 on Str (with valid recomputed layout_digest!) rejected!
    let mut bad_str_w = plan_fast.clone();
    bad_str_w.value_entries[int_ps[2].0 as usize].witness.size = 0;
    bad_str_w.value_entries[int_ps[2].0 as usize]
        .witness
        .layout_digest =
        hash_layout_witness(&bad_str_w.value_entries[int_ps[2].0 as usize].witness);
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_str_w), &cfg_fast).is_err());

    // Swapped func_plans (out-of-order FuncId), tampered flags, param_witnesses, sealed_results, & counts!
    let mut bad_forder = plan_fast.clone();
    bad_forder.func_plans.swap(0, 1);
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_forder), &cfg_fast).is_err());

    let mut bad_fflag = plan_fast.clone();
    bad_fflag.func_plans[f_int.0 as usize].uses_witness_table_params = false;
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_fflag), &cfg_fast).is_err());

    let mut bad_pw = plan_fast.clone();
    bad_pw.func_plans[f_int.0 as usize].param_witnesses.pop();
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_pw), &cfg_fast).is_err());

    let mut bad_sr_empty = plan_fast.clone();
    bad_sr_empty.func_plans[f_exp.0 as usize]
        .sealed_results
        .clear();
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_sr_empty), &cfg_fast).is_err());

    let mut bad_sr_mono = plan_fast.clone();
    bad_sr_mono.func_plans[f_int.0 as usize].sealed_results[0].is_sealed_monomorphic = false;
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_sr_mono), &cfg_fast).is_err());

    let mut bad_vcnt = plan_fast.clone();
    bad_vcnt.niched_i64_count += 1;
    assert_ne!(hash_dual_plan(&bad_vcnt), plan_fast.plan_digest);
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_vcnt), &cfg_fast).is_err());

    let mut bad_fcnt = plan_fast.clone();
    bad_fcnt.witness_table_func_count += 1;
    assert!(verify_dual_lowering_plan(&module, &rehash(bad_fcnt), &cfg_fast).is_err());
    Ok(())
}

#[test]
fn clif_niche_boundary_f32_f64_and_singleton_atom_coverage() -> TestRes {
    let f32_plan = classify_dual_niche(&ZirType::F32, None, DualNicheContext::default());
    let f32_art = emit_niche_boundary_clif("bnd_f32_cov", &f32_plan)?;
    assert!(f32_art.verified && f32_art.clif_ir.contains("uno"));

    let f32_wit = compute_layout_witness(&ZirType::F32, None);
    let f32_row = seal_result_row(&ZirType::F32, None, DualNicheContext::default());
    let f32_stub = emit_dual_strategy_stub_clif(
        "stub_f32_cov",
        LoweringStrategy::MonomorphizedSpeed,
        &f32_wit,
        &f32_row,
    )?;
    assert!(f32_stub.verified && f32_stub.clif_ir.contains("f32"));

    let f64_plan = classify_dual_niche(&ZirType::F64, None, DualNicheContext::default());
    let f64_art = emit_niche_boundary_clif("bnd_f64_cov", &f64_plan)?;
    assert!(f64_art.verified && f64_art.clif_ir.contains("uno"));

    let mut atom_singleton = f64_plan;
    atom_singleton.kind = DualNicheKind::UnboxedSingleton;
    atom_singleton.register_bytes = 8;
    atom_singleton.scalar_word_tag = zed_rt::tag::ATOM;
    atom_singleton.scalar_is_f32 = false;
    atom_singleton.singleton_wrapper_tag = 77;
    let atom_art = emit_niche_boundary_clif("bnd_atom_single_cov", &atom_singleton)?;
    assert!(atom_art.verified && atom_art.clif_ir.contains("77"));
    Ok(())
}
