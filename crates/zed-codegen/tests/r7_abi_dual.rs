//! Exhaustive unit, differential codec, One-Representation-Per-Type,
//! Sealed Result Row, and verified Cranelift CLIF tests for
//! `R7-02b/place-solver` (`crates/zed-codegen/src/abi_dual`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::abi_dual::{
    ABI_DUAL_PLAN_DOMAIN, AbiBoundaryKind, AbiDualError, BuildProfile, DualLoweringConfig,
    DualNicheContext, DualNicheKind, LAYOUT_WITNESS_DOMAIN, LoweringStrategy,
    MAX_INLINE_NICHE_ATOMS, MAX_NICHED_PTR_ATOMS, TaggedWord, classify_dual_niche,
    compute_layout_witness, decode_niche_word, emit_dual_strategy_stub_clif,
    emit_niche_boundary_clif, encode_niche_word, hash_dual_plan, niche_raw_skips_rc,
    plan_module_dual_lowering, seal_result_row, verify_dual_lowering_plan,
    verify_one_repr_per_type,
};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_rt::{CANON_NAN_BITS, Word, tag};
use zed_span::Span;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec,
    RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_atom(id: u32) -> ZirType {
    ZirType::Atom(Some(SymId(id)))
}

#[test]
fn dual_profiles_boundaries_and_safe_niche_classification() -> TestRes {
    assert!(!LAYOUT_WITNESS_DOMAIN.is_empty());
    assert!(!ABI_DUAL_PLAN_DOMAIN.is_empty());
    assert_eq!(MAX_NICHED_PTR_ATOMS, 7);
    assert_eq!(MAX_INLINE_NICHE_ATOMS, 32);

    let profiles = [
        (BuildProfile::Speed, LoweringStrategy::MonomorphizedSpeed),
        (
            BuildProfile::Fast,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
        (
            BuildProfile::Size,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
        (
            BuildProfile::Check,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
        (
            BuildProfile::Test,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
        (
            BuildProfile::Lsp,
            LoweringStrategy::LayoutPolymorphicWitness,
        ),
    ];
    let mut p_tags = FastHashSet::default();
    for (p, expected) in profiles {
        assert_eq!(p.lowering_strategy(), expected);
        assert!(p_tags.insert(p.tag()));
    }

    let boundaries = [
        (AbiBoundaryKind::InternalSsa, true),
        (AbiBoundaryKind::ExternalCAbi, false),
        (AbiBoundaryKind::ForeignCall, false),
        (AbiBoundaryKind::GenericWordAbi, false),
    ];
    let mut b_tags = FastHashSet::default();
    for (b, ok) in boundaries {
        assert_eq!(b.allows_internal_niche(), ok);
        assert!(b_tags.insert(b.tag()));
    }

    // 1. NichedI64: non-negative interval, singleton congruence, finite_set vs negative/unbounded.
    let u_int = ZirType::Union(vec![
        ZirType::Int,
        ZirType::Union(vec![mk_atom(20), mk_atom(10)]),
    ]);
    let dom_nonneg =
        DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(1000)));
    let p_i64 = classify_dual_niche(&u_int, Some(&dom_nonneg), DualNicheContext::default());
    assert_eq!(p_i64.kind, DualNicheKind::NichedI64 { bare_atom_count: 2 });
    assert_eq!(p_i64.register_bytes, 8);
    assert!(p_i64.tag_bits_eliminated && p_i64.skips_rc_on_sentinels);
    assert!(p_i64.abi_boundary_materializes_word);
    assert_eq!(p_i64.atoms(), &[10, 20]);

    let dom_cong = DomainSummary {
        congruence: Congruence::new(Int::from(42), Int::from(0)),
        ..DomainSummary::default()
    };
    assert_eq!(
        classify_dual_niche(&u_int, Some(&dom_cong), DualNicheContext::default()).kind,
        DualNicheKind::NichedI64 { bare_atom_count: 2 }
    );
    let dom_fin = DomainSummary {
        finite_set: Some(vec![Int::from(0), Int::from(7)]),
        ..DomainSummary::default()
    };
    assert_eq!(
        classify_dual_niche(&u_int, Some(&dom_fin), DualNicheContext::default()).kind,
        DualNicheKind::NichedI64 { bare_atom_count: 2 }
    );
    // Negative interval / unbounded / bottom / inverted -> fail closed to StandardWord.
    let dom_neg = DomainSummary::from_interval(IntInterval::closed(Int::from(-1), Int::from(10)));
    assert_eq!(
        classify_dual_niche(&u_int, Some(&dom_neg), DualNicheContext::default()).kind,
        DualNicheKind::StandardWord
    );
    assert_eq!(
        classify_dual_niche(&u_int, None, DualNicheContext::default()).kind,
        DualNicheKind::StandardWord
    );
    assert_eq!(
        classify_dual_niche(
            &u_int,
            Some(&DomainSummary::bottom()),
            DualNicheContext::default()
        )
        .kind,
        DualNicheKind::StandardWord
    );
    let dom_inv = DomainSummary::from_interval(IntInterval::closed(Int::from(10), Int::from(1)));
    assert_eq!(
        classify_dual_niche(&u_int, Some(&dom_inv), DualNicheContext::default()).kind,
        DualNicheKind::StandardWord
    );
    let dom_empty_set = DomainSummary {
        finite_set: Some(Vec::new()),
        ..DomainSummary::default()
    };
    assert_eq!(
        classify_dual_niche(&u_int, Some(&dom_empty_set), DualNicheContext::default()).kind,
        DualNicheKind::StandardWord
    );

    // 2. NichedPtr: <= 7 bare atoms succeeds; 8 bare atoms fails closed to StandardWord.
    let mut ptr_arms = vec![ZirType::Str];
    for id in 1..=7u32 {
        ptr_arms.push(mk_atom(id));
    }
    let p_ptr = classify_dual_niche(
        &ZirType::Union(ptr_arms.clone()),
        None,
        DualNicheContext::default(),
    );
    assert_eq!(p_ptr.kind, DualNicheKind::NichedPtr { bare_atom_count: 7 });
    assert_eq!(p_ptr.atoms(), &[1, 2, 3, 4, 5, 6, 7]);
    ptr_arms.push(mk_atom(8));
    let p_ptr8 = classify_dual_niche(&ZirType::Union(ptr_arms), None, DualNicheContext::default());
    assert_eq!(p_ptr8.kind, DualNicheKind::StandardWord);

    // 3. NichedF64: requires non_nan_proved == true and exactly 1 bare atom.
    let u_f64 = ZirType::Union(vec![ZirType::F64, mk_atom(4)]);
    assert_eq!(
        classify_dual_niche(&u_f64, None, DualNicheContext::default()).kind,
        DualNicheKind::StandardWord
    );
    let p_f64 = classify_dual_niche(
        &u_f64,
        None,
        DualNicheContext {
            non_nan_proved: true,
            ..DualNicheContext::default()
        },
    );
    assert_eq!(p_f64.kind, DualNicheKind::NichedF64);
    assert_eq!(p_f64.atoms(), &[4]);

    // 4. UnboxedSingleton: `#userId(int[0..=1000])`, `#big(int)`, `#label(Str)`, `#bad(Unknown)`.
    let s_ctx = DualNicheContext {
        sole_singleton_wrapper: true,
        singleton_wrapper_tag: 77,
        ..DualNicheContext::default()
    };
    let s_int = classify_dual_niche(&ZirType::Int, Some(&dom_nonneg), s_ctx);
    assert_eq!(s_int.kind, DualNicheKind::UnboxedSingleton);
    assert_eq!(s_int.register_bytes, 8);
    assert!(s_int.skips_rc_on_sentinels);
    let s_big = classify_dual_niche(&ZirType::Int, None, s_ctx);
    assert_eq!(s_big.kind, DualNicheKind::UnboxedSingleton);
    assert_eq!(s_big.register_bytes, 16);
    assert!(!s_big.skips_rc_on_sentinels);
    let s_str = classify_dual_niche(&ZirType::Str, None, s_ctx);
    assert_eq!(s_str.kind, DualNicheKind::UnboxedSingleton);
    assert!(!s_str.skips_rc_on_sentinels);
    assert_eq!(
        classify_dual_niche(&ZirType::Unknown, None, s_ctx).kind,
        DualNicheKind::StandardWord
    );

    // 5. External ABI boundary ALWAYS materializes StandardWord.
    let ext_ctx = DualNicheContext {
        boundary: AbiBoundaryKind::ExternalCAbi,
        ..DualNicheContext::default()
    };
    let ext_p = classify_dual_niche(&u_int, Some(&dom_nonneg), ext_ctx);
    assert_eq!(ext_p.kind, DualNicheKind::StandardWord);
    assert!(ext_p.abi_boundary_materializes_word);

    // 6. Bare-atom union, single-payload union, empty union, > 32 arms, two payloads, Unknown.
    let bare_only = classify_dual_niche(
        &ZirType::Union(vec![mk_atom(9), mk_atom(3), mk_atom(9)]),
        None,
        DualNicheContext::default(),
    );
    assert_eq!(bare_only.kind, DualNicheKind::UnboxedScalar);
    assert_eq!(bare_only.atoms(), &[3, 9]);
    let single_u = classify_dual_niche(
        &ZirType::Union(vec![ZirType::Bool]),
        None,
        DualNicheContext::default(),
    );
    assert_eq!(single_u.kind, DualNicheKind::UnboxedScalar);
    assert_eq!(
        classify_dual_niche(
            &ZirType::Union(Vec::new()),
            None,
            DualNicheContext::default()
        )
        .kind,
        DualNicheKind::StandardWord
    );
    let many_atoms: Vec<ZirType> = (0..35u32).map(mk_atom).collect();
    let many_plan = classify_dual_niche(
        &ZirType::Union(many_atoms),
        None,
        DualNicheContext::default(),
    );
    assert_eq!(many_plan.kind, DualNicheKind::UnboxedScalar);
    assert_eq!(many_plan.register_bytes, 8);
    assert_eq!(many_plan.scalar_word_tag, tag::ATOM);
    assert_eq!(
        classify_dual_niche(
            &ZirType::Union(vec![ZirType::Int, ZirType::Str]),
            Some(&dom_nonneg),
            DualNicheContext::default()
        )
        .kind,
        DualNicheKind::StandardWord
    );
    assert_eq!(
        classify_dual_niche(
            &ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]),
            Some(&dom_nonneg),
            DualNicheContext::default()
        )
        .kind,
        DualNicheKind::StandardWord
    );
    Ok(())
}

#[test]
fn niche_word_codecs_round_trip_and_fail_closed_boundaries() -> TestRes {
    // 1. NichedI64 round-trip & failure checks.
    let dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(i64::MAX)));
    let p_i64 = classify_dual_niche(
        &ZirType::Union(vec![ZirType::Int, mk_atom(11), mk_atom(22)]),
        Some(&dom),
        DualNicheContext::default(),
    );
    for w in [
        TaggedWord::from_word(Word::int(0)),
        TaggedWord::int(42),
        TaggedWord::int(i64::MAX),
        TaggedWord::atom(11),
        TaggedWord::from_word(Word::atom(22)),
    ] {
        let raw = encode_niche_word(&p_i64, w)?;
        assert!(niche_raw_skips_rc(&p_i64, raw));
        assert_eq!(decode_niche_word(&p_i64, raw)?, w);
    }
    assert!(matches!(
        encode_niche_word(&p_i64, TaggedWord::int(-1)),
        Err(AbiDualError::InvalidNicheValue(_))
    ));
    assert!(matches!(
        encode_niche_word(&p_i64, TaggedWord::atom(99)),
        Err(AbiDualError::InvalidNicheValue(_))
    ));
    assert!(matches!(
        encode_niche_word(
            &p_i64,
            TaggedWord {
                tag: tag::BOOL,
                payload: 1,
            }
        ),
        Err(AbiDualError::InvalidNicheValue(_))
    ));
    assert!(matches!(
        decode_niche_word(&p_i64, (-5i64) as u64),
        Err(AbiDualError::InvalidNicheRaw(_))
    ));
    assert!(
        encode_niche_word(
            &p_i64,
            TaggedWord {
                tag: tag::ATOM,
                payload: u64::MAX
            }
        )
        .is_err()
    );
    assert!(decode_niche_word(&p_i64, i64::MIN as u64).is_err());

    // 2. NichedPtr round-trip, RC-skip guard, and unaligned/null rejection.
    let p_ptr = classify_dual_niche(
        &ZirType::Union(vec![ZirType::Str, mk_atom(4), mk_atom(7)]),
        None,
        DualNicheContext::default(),
    );
    let ptr_word = TaggedWord::heap_ptr(0x1000);
    let raw_ptr = encode_niche_word(&p_ptr, ptr_word)?;
    assert!(!niche_raw_skips_rc(&p_ptr, raw_ptr));
    assert_eq!(decode_niche_word(&p_ptr, raw_ptr)?, ptr_word);
    for a in [4u32, 7u32] {
        let aw = TaggedWord::atom(a);
        let raw_a = encode_niche_word(&p_ptr, aw)?;
        assert!(niche_raw_skips_rc(&p_ptr, raw_a));
        assert_eq!(decode_niche_word(&p_ptr, raw_a)?, aw);
    }
    assert!(encode_niche_word(&p_ptr, TaggedWord::heap_ptr(0)).is_err());
    assert!(encode_niche_word(&p_ptr, TaggedWord::heap_ptr(0x1003)).is_err());
    assert!(encode_niche_word(&p_ptr, TaggedWord::atom(99)).is_err());
    assert!(encode_niche_word(&p_ptr, TaggedWord::int(1)).is_err());
    assert!(
        encode_niche_word(
            &p_ptr,
            TaggedWord {
                tag: tag::ATOM,
                payload: u64::MAX
            }
        )
        .is_err()
    );
    assert!(decode_niche_word(&p_ptr, 6).is_err());

    // 3. NichedF64 round-trip & NaN rejection.
    let p_f64 = classify_dual_niche(
        &ZirType::Union(vec![ZirType::F64, mk_atom(4)]),
        None,
        DualNicheContext {
            non_nan_proved: true,
            ..DualNicheContext::default()
        },
    );
    for f in [-0.0f64, 0.0, 3.25, -1.0e200, f64::INFINITY] {
        let fw = TaggedWord::f64_bits(f.to_bits());
        let raw = encode_niche_word(&p_f64, fw)?;
        assert!(niche_raw_skips_rc(&p_f64, raw));
        assert_eq!(decode_niche_word(&p_f64, raw)?, fw);
    }
    let f_atom = TaggedWord::atom(4);
    assert_eq!(encode_niche_word(&p_f64, f_atom)?, CANON_NAN_BITS);
    assert_eq!(decode_niche_word(&p_f64, CANON_NAN_BITS)?, f_atom);
    assert!(encode_niche_word(&p_f64, TaggedWord::f64_bits(CANON_NAN_BITS)).is_err());
    assert!(encode_niche_word(&p_f64, TaggedWord::atom(9)).is_err());
    assert!(
        encode_niche_word(
            &p_f64,
            TaggedWord {
                tag: tag::ATOM,
                payload: u64::MAX
            }
        )
        .is_err()
    );
    assert!(encode_niche_word(&p_f64, TaggedWord::int(0)).is_err());

    // 4. UnboxedSingleton & StandardWord codec checks.
    let p_single = classify_dual_niche(
        &ZirType::Int,
        Some(&dom),
        DualNicheContext {
            sole_singleton_wrapper: true,
            singleton_wrapper_tag: 55,
            ..DualNicheContext::default()
        },
    );
    let sw = TaggedWord::int(999);
    let rs = encode_niche_word(&p_single, sw)?;
    assert!(niche_raw_skips_rc(&p_single, rs));
    assert_eq!(decode_niche_word(&p_single, rs)?, sw);
    assert!(
        encode_niche_word(
            &p_single,
            TaggedWord {
                tag: tag::BOOL,
                payload: 1,
            }
        )
        .is_err()
    );

    let p_word = classify_dual_niche(&ZirType::Unknown, None, DualNicheContext::default());
    assert!(!niche_raw_skips_rc(&p_word, 0));
    assert!(encode_niche_word(&p_word, sw).is_err());
    assert!(decode_niche_word(&p_word, 0).is_err());
    Ok(())
}

#[test]
fn dual_strategy_module_plan_one_repr_per_type_and_verified_clif() -> TestRes {
    // Witness layout checks across types including Record/Tuple ownership_slots & Function.
    let dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100)));
    assert_eq!(compute_layout_witness(&ZirType::Unit, None).size, 0);
    assert_eq!(compute_layout_witness(&ZirType::Bool, None).size, 1);
    assert_eq!(compute_layout_witness(&ZirType::F32, None).size, 4);
    assert_eq!(compute_layout_witness(&ZirType::Int, Some(&dom)).size, 8);
    assert_eq!(compute_layout_witness(&ZirType::Int, None).size, 16);
    let tup_w = compute_layout_witness(&ZirType::Tuple(vec![ZirType::Bool, ZirType::Str]), None);
    assert_eq!(tup_w.size, 8);
    assert_eq!(tup_w.ownership_slots, 1);
    let rec_w = compute_layout_witness(
        &ZirType::Record(vec![
            (SymId(1), ZirType::Str),
            (SymId(2), ZirType::F64),
            (SymId(3), ZirType::Array(Box::new(ZirType::Int))),
        ]),
        None,
    );
    assert_eq!(rec_w.size, 8);
    assert_eq!(rec_w.ownership_slots, 1);
    assert!(rec_w.needs_drop && rec_w.needs_dup && rec_w.pass_by_address);
    let fn_w = compute_layout_witness(
        &ZirType::Map(
            Box::new(ZirType::Set(Box::new(ZirType::Int))),
            Box::new(ZirType::Union(vec![ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }])),
        ),
        None,
    );
    assert!(!fn_w.has_eq && !fn_w.has_cmp);
    // Verify invalid congruence fails closed in classify_dual_niche.
    let bad_cong = DomainSummary {
        congruence: Some(Congruence {
            rem: Int::from(-1),
            modulus: Int::from(3),
        }),
        ..DomainSummary::default()
    };
    assert_eq!(
        classify_dual_niche(
            &ZirType::Union(vec![ZirType::Int, mk_atom(4)]),
            Some(&bad_cong),
            DualNicheContext::default()
        )
        .kind,
        DualNicheKind::StandardWord
    );

    // Build a 2-function ZIR module: polymorphic `f_poly` + C-exported `f_export`.
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let res_union = ZirType::Union(vec![ZirType::Int, mk_atom(4)]);
    let (r_poly, p_poly) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Str),
            name: None,
        }],
    )?;
    let (_, v_res_i64) = b.emit_const(
        r_poly,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(res_union.clone()).with_domain(dom.clone()),
        Span::synthetic(),
    )?;
    let (_, v_ptr_niche) = b.emit_const(
        r_poly,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Union(vec![ZirType::Str, mk_atom(4)])),
        Span::synthetic(),
    )?;
    let (_, v_f64_niche) = b.emit_const(
        r_poly,
        ConstVal::F64(CanonF64::new(1.5)),
        EdgeFact::typed(ZirType::Union(vec![ZirType::F64, mk_atom(4)])),
        Span::synthetic(),
    )?;
    let (_, v_single) = b.emit_const(
        r_poly,
        ConstVal::Int(Int::from(9)),
        EdgeFact::typed(ZirType::Int).with_domain(dom.clone()),
        Span::synthetic(),
    )?;
    let _ = (p_poly, v_ptr_niche);
    b.set_region_results(r_poly, &[v_res_i64])?;
    let f_poly = b.add_function(
        interner.intern("poly_lookup"),
        r_poly,
        true,
        Span::synthetic(),
    )?;

    let (r_exp, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, v_exp_res) = b.emit_const(
        r_exp,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(res_union).with_domain(dom.clone()),
        Span::synthetic(),
    )?;
    b.set_region_results(r_exp, &[v_exp_res])?;
    let f_exp = b.add_function(
        interner.intern("c_export_fn"),
        r_exp,
        true,
        Span::synthetic(),
    )?;
    b.set_entry(f_poly);
    let module = b.finish();

    let mut cfg_speed = DualLoweringConfig::new(BuildProfile::Speed);
    cfg_speed.polymorphic_funcs.insert(f_poly);
    cfg_speed.abi_export_funcs.insert(f_exp);
    cfg_speed.value_contexts.insert(
        v_f64_niche,
        DualNicheContext {
            non_nan_proved: true,
            ..DualNicheContext::default()
        },
    );
    cfg_speed.value_contexts.insert(
        v_single,
        DualNicheContext {
            sole_singleton_wrapper: true,
            singleton_wrapper_tag: 88,
            ..DualNicheContext::default()
        },
    );
    let mut cfg_fast = cfg_speed.clone();
    cfg_fast.profile = BuildProfile::Fast;

    let speed_plan = plan_module_dual_lowering(&module, &cfg_speed)?;
    let fast_plan = plan_module_dual_lowering(&module, &cfg_fast)?;
    verify_dual_lowering_plan(&module, &speed_plan, &cfg_speed)?;
    verify_dual_lowering_plan(&module, &fast_plan, &cfg_fast)?;
    verify_one_repr_per_type(&speed_plan, &fast_plan)?;

    assert_eq!(speed_plan.monomorphized_func_count, 2);
    assert_eq!(speed_plan.witness_table_func_count, 0);
    assert_eq!(fast_plan.witness_table_func_count, 1);
    assert_eq!(fast_plan.monomorphized_func_count, 1);
    assert!(speed_plan.niched_i64_count >= 1);
    assert_eq!(speed_plan.niched_ptr_count, 1);
    assert_eq!(speed_plan.niched_f64_count, 1);
    assert_eq!(speed_plan.unboxed_singleton_count, 1);

    // Exported function seals to StandardWord at external ABI boundary!
    assert_eq!(
        fast_plan.func_plans[f_exp.0 as usize].sealed_results[0]
            .niche_plan
            .kind,
        DualNicheKind::StandardWord
    );
    assert!(!fast_plan.func_plans[f_poly.0 as usize].sealed_results[0].requires_witness_table);

    // Verify One-Representation-Per-Type catches tampered witness & length divergence!
    let mut bad_w = fast_plan.clone();
    bad_w.value_entries[0].witness.size += 8;
    assert!(verify_one_repr_per_type(&speed_plan, &bad_w).is_err());
    let mut bad_w_len = fast_plan.clone();
    bad_w_len.value_entries.pop();
    assert!(verify_one_repr_per_type(&speed_plan, &bad_w_len).is_err());

    // Verify independent plan audit catches digest & every invariant tamper!
    let mut bad_d = speed_plan.clone();
    bad_d.plan_digest[0] ^= 0xFF;
    assert!(verify_dual_lowering_plan(&module, &bad_d, &cfg_speed).is_err());
    let rehash_dual = |mut p: zed_codegen::abi_dual::DualLoweringPlan| {
        p.plan_digest = hash_dual_plan(&p);
        p
    };
    let mut bad_vlen = speed_plan.clone();
    bad_vlen.value_entries.pop();
    assert!(verify_dual_lowering_plan(&module, &rehash_dual(bad_vlen), &cfg_speed).is_err());
    let mut bad_mat = speed_plan.clone();
    bad_mat.value_entries[0]
        .niche
        .abi_boundary_materializes_word = false;
    assert!(verify_dual_lowering_plan(&module, &rehash_dual(bad_mat), &cfg_speed).is_err());
    let mut bad_sr_wit = speed_plan.clone();
    bad_sr_wit.func_plans[0].sealed_results[0].requires_witness_table = true;
    assert!(verify_dual_lowering_plan(&module, &rehash_dual(bad_sr_wit), &cfg_speed).is_err());
    let mut bad_sr_mat = speed_plan.clone();
    bad_sr_mat.func_plans[0].sealed_results[0]
        .niche_plan
        .abi_boundary_materializes_word = false;
    assert!(verify_dual_lowering_plan(&module, &rehash_dual(bad_sr_mat), &cfg_speed).is_err());
    let mut bad_exp = speed_plan.clone();
    bad_exp.func_plans[f_exp.0 as usize].sealed_results[0]
        .niche_plan
        .kind = DualNicheKind::NichedI64 { bare_atom_count: 1 };
    assert!(verify_dual_lowering_plan(&module, &rehash_dual(bad_exp), &cfg_speed).is_err());
    let mut cfg_ext_val = cfg_speed.clone();
    cfg_ext_val.value_contexts.insert(
        v_res_i64,
        DualNicheContext {
            boundary: AbiBoundaryKind::ExternalCAbi,
            ..DualNicheContext::default()
        },
    );
    assert!(verify_dual_lowering_plan(&module, &speed_plan, &cfg_ext_val).is_err());

    // Emit and Cranelift-verify CLIF for ALL niche boundary adapters + Dual-Strategy stubs!
    let p_i64 = speed_plan.func_plans[f_poly.0 as usize].sealed_results[0].niche_plan;
    let p_ptr = classify_dual_niche(
        &ZirType::Union(vec![ZirType::Str, mk_atom(4), mk_atom(9)]),
        None,
        DualNicheContext::default(),
    );
    let p_f64 = classify_dual_niche(
        &ZirType::Union(vec![ZirType::F64, mk_atom(4)]),
        None,
        DualNicheContext {
            non_nan_proved: true,
            ..DualNicheContext::default()
        },
    );
    let p_single = classify_dual_niche(
        &ZirType::Int,
        Some(&dom),
        DualNicheContext {
            sole_singleton_wrapper: true,
            singleton_wrapper_tag: 88,
            ..DualNicheContext::default()
        },
    );
    let p_std = classify_dual_niche(&ZirType::Unknown, None, DualNicheContext::default());

    for (name, plan, exp_params) in [
        ("unpack_i64", p_i64, 1usize),
        ("unpack_ptr", p_ptr, 1),
        ("unpack_f64", p_f64, 1),
        ("unpack_single", p_single, 1),
        ("unpack_std", p_std, 2),
    ] {
        let art = emit_niche_boundary_clif(name, &plan)?;
        assert!(art.verified);
        assert_eq!(art.param_count, exp_params);
        assert_eq!(art.return_count, 2);
        assert!(art.clif_ir.contains("return"));
    }

    let witness = compute_layout_witness(&ZirType::Str, None);
    let sr_i64 = seal_result_row(
        &ZirType::Union(vec![ZirType::Int, mk_atom(4)]),
        Some(&dom),
        DualNicheContext::default(),
    );
    let sr_f64 = seal_result_row(
        &ZirType::Union(vec![ZirType::F64, mk_atom(4)]),
        None,
        DualNicheContext {
            non_nan_proved: true,
            ..DualNicheContext::default()
        },
    );
    let sr_std = seal_result_row(&ZirType::Unknown, None, DualNicheContext::default());
    let stub_wit = emit_dual_strategy_stub_clif(
        "poly_witness",
        LoweringStrategy::LayoutPolymorphicWitness,
        &witness,
        &sr_i64,
    )?;
    assert!(
        stub_wit.verified && stub_wit.param_count == 2 && stub_wit.clif_ir.contains("load.i32")
    );
    let stub_mono_i64 = emit_dual_strategy_stub_clif(
        "mono_i64",
        LoweringStrategy::MonomorphizedSpeed,
        &witness,
        &sr_i64,
    )?;
    assert!(
        stub_mono_i64.verified && stub_mono_i64.param_count == 1 && stub_mono_i64.return_count == 1
    );
    let stub_mono_f64 = emit_dual_strategy_stub_clif(
        "mono_f64",
        LoweringStrategy::MonomorphizedSpeed,
        &witness,
        &sr_f64,
    )?;
    assert!(
        stub_mono_f64.verified
            && stub_mono_f64.param_count == 1
            && stub_mono_f64.clif_ir.contains("f64")
    );
    let stub_mono_std = emit_dual_strategy_stub_clif(
        "mono_std",
        LoweringStrategy::MonomorphizedSpeed,
        &witness,
        &sr_std,
    )?;
    assert!(
        stub_mono_std.verified && stub_mono_std.param_count == 2 && stub_mono_std.return_count == 2
    );
    Ok(())
}
