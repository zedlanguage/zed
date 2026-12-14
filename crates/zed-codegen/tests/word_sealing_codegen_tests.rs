//! 100% safe tests (zero `unsafe`) for `zed_codegen::rt_owned` and
//! `JitModule::{call_entry_owned, call_by_name_owned, call_func_owned}`,
//! covering full container/arithmetic round-trips, OOM paths, >8-arg heap
//! fallback, and cross-heap isolation.

use std::cmp::Ordering;
use std::error::Error;

use zed_codegen::{CodegenError, JitConfig, JitModule, rt_owned};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::{OwnedWord, RtContext, RtError, builtin_atom};
use zed_span::Span;
use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn rt_owned_covers_arith_atoms_compare_format_oom_and_cross_heap_guards() -> TestRes {
    let mut rt_a = RtContext::default();
    let mut rt_b = RtContext::default();

    // 1. Int & BigInt (positive, negative, OOM fallback).
    let small = rt_owned::int_to_owned_word(&mut rt_a, &Int::from(42));
    assert_eq!(
        rt_owned::word_ref_to_int(&rt_a, small.as_ref(&rt_a.heap)?),
        Some(Int::from(42))
    );
    let pos_big = Int::from(i128::MAX).mul(&Int::from(3));
    let neg_big = pos_big.neg();
    let w_pos = rt_owned::int_to_owned_word(&mut rt_a, &pos_big);
    let w_neg = rt_owned::int_to_owned_word(&mut rt_a, &neg_big);
    assert_eq!(
        rt_owned::word_ref_to_int(&rt_a, w_pos.as_ref(&rt_a.heap)?),
        Some(pos_big.clone())
    );
    assert_eq!(
        rt_owned::word_ref_to_int(&rt_a, w_neg.as_ref(&rt_a.heap)?),
        Some(neg_big)
    );
    assert_eq!(
        rt_owned::word_ref_to_int(&rt_a, OwnedWord::unit().as_ref(&rt_a.heap)?),
        None
    );
    let z_big = rt_a.heap.alloc_bigint_owned(0, &[])?;
    assert_eq!(
        rt_owned::word_ref_to_int(&rt_a, z_big.as_ref(&rt_a.heap)?),
        Some(Int::zero())
    );
    rt_a.heap.release(z_big)?;

    // 2. Rat roundtrip + malformed Rat bailouts + OOM short-circuit on num/den/tuple/atom.
    let big_r = Rat::new(
        pos_big.clone(),
        Int::from(i128::MAX).mul(&Int::from(5)).add(&Int::from(1)),
    )?;
    let w_rat = rt_owned::rat_to_owned_word(&mut rt_a, &big_r);
    assert_eq!(
        rt_owned::word_ref_to_rat(&rt_a, w_rat.as_ref(&rt_a.heap)?),
        Some(big_r.clone())
    );
    assert_eq!(
        rt_owned::user_atom_id_of_ref(&rt_a, w_rat.as_ref(&rt_a.heap)?),
        None
    );
    assert!(rt_owned::decode_atom_payload_ref(&rt_a, w_rat.as_ref(&rt_a.heap)?).is_none());

    // Malformed INTERNAL_RAT_TAG objects.
    let i1 = OwnedWord::int(1);
    let b_true = OwnedWord::bool(true);
    let bad_tag = rt_a.heap.alloc_atom_payload_owned(99, &i1)?;
    assert_eq!(
        rt_owned::word_ref_to_rat(&rt_a, bad_tag.as_ref(&rt_a.heap)?),
        None
    );
    let bad_nontup = rt_a.heap.alloc_atom_payload_owned(u32::MAX - 1, &i1)?;
    assert_eq!(
        rt_owned::word_ref_to_rat(&rt_a, bad_nontup.as_ref(&rt_a.heap)?),
        None
    );
    let t1 = rt_a.heap.alloc_tuple_owned(&[&i1])?;
    let bad_arity = rt_a.heap.alloc_atom_payload_owned(u32::MAX - 1, &t1)?;
    assert_eq!(
        rt_owned::word_ref_to_rat(&rt_a, bad_arity.as_ref(&rt_a.heap)?),
        None
    );
    let t_bad = rt_a.heap.alloc_tuple_owned(&[&b_true, &i1])?;
    let bad_num = rt_a.heap.alloc_atom_payload_owned(u32::MAX - 1, &t_bad)?;
    assert_eq!(
        rt_owned::word_ref_to_rat(&rt_a, bad_num.as_ref(&rt_a.heap)?),
        None
    );
    for w in [bad_tag, bad_nontup, bad_arity, t1, bad_num, t_bad] {
        rt_a.heap.release(w)?;
    }

    // OOM short-circuit on Rat num, den, tuple, and outer AtomPayload.
    let mut probe = RtContext::default();
    let pn = rt_owned::int_to_owned_word(&mut probe, &big_r.num());
    let num_b = probe.heap.stats().live_bytes;
    let pd = rt_owned::int_to_owned_word(&mut probe, &big_r.den());
    let num_den_b = probe.heap.stats().live_bytes;
    let pt = probe.heap.alloc_tuple_owned(&[&pn, &pd])?;
    let tup_b = probe.heap.stats().live_bytes;
    for w in [pt, pd, pn] {
        probe.heap.release(w)?;
    }
    for limit in [0, num_b, num_den_b, tup_b] {
        let mut rt_oom = RtContext::with_limits(64, limit);
        let out = rt_owned::rat_to_owned_word(&mut rt_oom, &big_r);
        assert_eq!(out.as_atom(), Some(builtin_atom::ALLOC_FAILED));
        assert_eq!(rt_oom.heap.live_objects(), 0);
    }

    // 3. encode_atom_payload_owned & decode_atom_payload_ref (0, 1, >=2, + OOM mid-multi).
    let a0 = rt_owned::encode_atom_payload_owned(&mut rt_a, 10, &[])?;
    assert_eq!(
        rt_owned::user_atom_id_of_ref(&rt_a, a0.as_ref(&rt_a.heap)?),
        Some(10)
    );
    assert_eq!(
        rt_owned::decode_atom_payload_ref(&rt_a, a0.as_ref(&rt_a.heap)?)
            .map(|(id, p)| (id, p.len())),
        Some((10, 0))
    );
    let a1 = rt_owned::encode_atom_payload_owned(&mut rt_a, 11, &[&w_pos])?;
    assert_eq!(
        rt_owned::user_atom_id_of_ref(&rt_a, a1.as_ref(&rt_a.heap)?),
        Some(11)
    );
    assert_eq!(
        rt_owned::decode_atom_payload_ref(&rt_a, a1.as_ref(&rt_a.heap)?)
            .map(|(id, p)| (id, p.len())),
        Some((11, 1))
    );
    let a2 = rt_owned::encode_atom_payload_owned(&mut rt_a, 12, &[&i1, &w_pos])?;
    assert_eq!(
        rt_owned::decode_atom_payload_ref(&rt_a, a2.as_ref(&rt_a.heap)?)
            .map(|(id, p)| (id, p.len())),
        Some((12, 2))
    );
    // OOM on marker allocation inside `encode_atom_payload_owned` cleans up `tup` cleanly.
    let mut rt_m = RtContext::with_limits(64, 56);
    assert!(matches!(
        rt_owned::encode_atom_payload_owned(&mut rt_m, 12, &[&i1, &i1]),
        Err(RtError::OutOfMemory { .. })
    ));
    assert_eq!(rt_m.heap.live_objects(), 0);

    // 4. Safe surface_eq, ieee_order, format_word_ref_canonical + cross-heap rejection!
    let sb = rt_b
        .heap
        .alloc_rope_str_owned("foreign_heap_string_payload")?;
    let sa = rt_a.heap.alloc_rope_str_owned("alpha")?;
    let sa2 = rt_a.heap.alloc_rope_str_owned("beta")?;
    {
        let ra = sa.as_ref(&rt_a.heap)?;
        let ra2 = sa2.as_ref(&rt_a.heap)?;
        let rb = sb.as_ref(&rt_b.heap)?;
        assert!(rt_owned::word_ref_surface_eq(&rt_a, ra, ra)?);
        assert!(!rt_owned::word_ref_surface_eq(&rt_a, ra, ra2)?);
        assert_eq!(
            rt_owned::word_ref_ieee_order(&rt_a, ra, ra2)?,
            Some(Some(Ordering::Less))
        );
        assert_eq!(
            rt_owned::format_word_ref_canonical(&rt_a, ra)?,
            "str:\"alpha\""
        );

        // Cross-heap `WordRef` rejected cleanly without touching foreign memory.
        assert!(matches!(
            rt_owned::word_ref_surface_eq(&rt_a, rb, ra),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            rt_owned::word_ref_surface_eq(&rt_a, ra, rb),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            rt_owned::word_ref_ieee_order(&rt_a, rb, ra),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            rt_owned::word_ref_ieee_order(&rt_a, ra, rb),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            rt_owned::format_word_ref_canonical(&rt_a, rb),
            Err(RtError::RefCount { .. })
        ));
    }

    for w in [sa2, sa, a2, a1, a0, w_rat, w_neg, w_pos, small] {
        rt_a.heap.release(w)?;
    }
    rt_b.heap.release(sb)?;
    assert_eq!(rt_a.heap.live_objects(), 0);
    assert_eq!(rt_b.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn jit_owned_calls_cover_zero_alloc_stack_buf_heap_buf_and_cross_heap_rejection() -> TestRes {
    let mut interner = Interner::new();
    let f_sum9 = interner.intern("sum9");
    let f_id_str = interner.intern("id_str");
    let f_missing = interner.intern("missing");
    let sp = Span::synthetic();

    let mut b = ModuleBuilder::new();
    // 9-arg function exercises the `> 8` heap_buf path in `call_func_owned`.
    let params9 = vec![ParamSpec::new(EdgeFact::typed(ZirType::Int)); 9];
    let (fid9, rid9, ps9) = b.begin_function(f_sum9, &params9, true, sp)?;
    let mut acc = ps9[0];
    for &p in &ps9[1..] {
        let (_, next) = b.emit_prim(
            rid9,
            PrimOp::Add,
            &[acc, p],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        acc = next;
    }
    b.set_region_results(rid9, &[acc])?;

    // Boxed string identity function exercises heap-object OwnedWord args + cross-heap rejection.
    let (_fid_s, rid_s, ps_s) = b.begin_function(
        f_id_str,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
        true,
        sp,
    )?;
    b.set_region_results(rid_s, &[ps_s[0]])?;

    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(&module, &rc, JitConfig::default())?;

    let mut rt_a = RtContext::default();
    let mut rt_b = RtContext::default();

    // Missing entry -> MissingEntry; missing name -> MissingFunction.
    assert!(matches!(
        jit.call_entry_owned(&mut rt_a),
        Err(CodegenError::MissingEntry)
    ));
    assert!(matches!(
        jit.call_by_name_owned(f_missing, &mut rt_a, &[]),
        Err(CodegenError::MissingFunction { .. })
    ));

    // 9-argument call (`args.len() > 8` heap_buf branch).
    let nums: Vec<OwnedWord> = (1..=9).map(OwnedWord::int).collect();
    let refs: Vec<&OwnedWord> = nums.iter().collect();
    let sum = jit.call_func_owned(fid9, &mut rt_a, &refs)?;
    assert_eq!(sum.as_int(), Some(45));

    // Valid heap string call on `rt_a`, and cross-heap string from `rt_b` rejected before native call!
    let s_a = rt_a.heap.alloc_rope_str_owned("mine")?;
    let s_b = rt_b
        .heap
        .alloc_rope_str_owned("foreign_heap_string_payload")?;
    let echoed = jit.call_by_name_owned(f_id_str, &mut rt_a, &[&s_a])?;
    assert_eq!(
        rt_a.heap
            .inspect_rope_to_string(echoed.as_ref(&rt_a.heap)?)?,
        "mine"
    );
    assert!(matches!(
        jit.call_by_name_owned(f_id_str, &mut rt_a, &[&s_b]),
        Err(CodegenError::Runtime(_))
    ));
    // >8 args path also rejects cross-heap handles cleanly.
    let mut bad9 = refs.clone();
    bad9[8] = &s_b;
    assert!(matches!(
        jit.call_func_owned(fid9, &mut rt_a, &bad9),
        Err(CodegenError::Runtime(_))
    ));

    // Entry-point module exercises `call_entry_owned` Ok path directly in `zed-codegen`.
    let mut bm = ModuleBuilder::new();
    let (fid_m, rid_m, _) = bm.begin_function(interner.intern("main"), &[], true, sp)?;
    bm.set_entry(fid_m);
    let (_, c42) = bm.emit_const(
        rid_m,
        zed_zir::ConstVal::Int(Int::from(42)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    bm.set_region_results(rid_m, &[c42])?;
    let mm = bm.finish();
    let rcm = plan_module_rc(&mm)?;
    let jitm = JitModule::compile(&mm, &rcm, JitConfig::default())?;
    assert_eq!(jitm.call_entry_owned(&mut rt_a)?.as_int(), Some(42));

    rt_a.heap.release(echoed)?;
    rt_a.heap.release(s_a)?;
    rt_b.heap.release(s_b)?;
    assert_eq!(rt_a.heap.live_objects(), 0);
    assert_eq!(rt_b.heap.live_objects(), 0);
    Ok(())
}
