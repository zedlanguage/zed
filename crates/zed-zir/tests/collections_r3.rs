//! R3-01 ZIR collection types (`Map`, `Set`, `Range`), 27 collection `PrimOp`s,
//! per-slot Perceus RC borrow/consume/reuse verification, validation, α-invariant
//! BLAKE3 hashing, and lossless binary + text codec round-trips.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    CodecError, ConstVal, EdgeFact, ModuleBuilder, OwnershipMode, ParamSpec, PrimOp, RcOp,
    RcPlanError, RegionKind, ReuseLayout, ValueRepr, ZirError, ZirModule, ZirType,
    alpha_hash_module, apply_alias_facts, decode_binary, decode_text, encode_binary, encode_text,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_all_collection_ops_module(interner: &mut Interner) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_map = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Str)));
    let f_set = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
    let f_bytes = EdgeFact::typed(ZirType::Bytes);
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let f_str = EdgeFact::typed(ZirType::Str);

    let (rid, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(f_map.clone()),
            ParamSpec::new(f_set.clone()),
            ParamSpec::new(f_bytes.clone()),
            ParamSpec::new(f_str.clone()),
        ],
    )?;
    let (p_arr, p_map, p_set, p_bytes, p_str) = (ps[0], ps[1], ps[2], ps[3], ps[4]);

    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int.clone(), sp)?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int.clone(), sp)?;

    // Persistent Array ops: push, pop, set, concat, slice, len, get.
    let (_, a1) = b.emit_prim(rid, PrimOp::ArrayPush, &[p_arr, c1], f_arr.clone(), sp)?;
    let (_, a2) = b.emit_prim(rid, PrimOp::ArraySet, &[a1, c0, c5], f_arr.clone(), sp)?;
    let (_, a3) = b.emit_prim(rid, PrimOp::ArrayConcat, &[a2, p_arr], f_arr.clone(), sp)?;
    let (_, a4) = b.emit_prim(rid, PrimOp::ArraySlice, &[a3, c0, c1], f_arr.clone(), sp)?;
    let (_, _apop) = b.emit_prim(rid, PrimOp::ArrayPop, &[a4], f_arr.clone(), sp)?;

    // Persistent Map ops: make, set, remove, get, len, contains, keys, values.
    let (_, m0) = b.emit_prim(
        rid,
        PrimOp::MapMake,
        &[c0, p_str, c1, p_str],
        f_map.clone(),
        sp,
    )?;
    let (_, m1) = b.emit_prim(rid, PrimOp::MapSet, &[m0, c5, p_str], f_map.clone(), sp)?;
    let (_, m2) = b.emit_prim(rid, PrimOp::MapRemove, &[m1, c0], f_map.clone(), sp)?;
    let (_, _mg) = b.emit_prim(rid, PrimOp::MapGet, &[m2, c1], f_str.clone(), sp)?;
    let (_, _ml) = b.emit_prim(rid, PrimOp::MapLen, &[m2], f_int.clone(), sp)?;
    let (_, _mc) = b.emit_prim(rid, PrimOp::MapContains, &[m2, c1], f_bool.clone(), sp)?;
    let (_, _mk) = b.emit_prim(rid, PrimOp::MapKeys, &[m2], f_arr.clone(), sp)?;
    let (_, _mv) = b.emit_prim(rid, PrimOp::MapValues, &[m2], f_arr.clone(), sp)?;
    let (_, _mp) = b.emit_prim(rid, PrimOp::MapLen, &[p_map], f_int.clone(), sp)?;

    // Persistent Set ops: make, insert, remove, contains, len, union, inter, diff.
    let (_, s0) = b.emit_prim(rid, PrimOp::SetMake, &[c0, c1], f_set.clone(), sp)?;
    let (_, s1) = b.emit_prim(rid, PrimOp::SetInsert, &[s0, c5], f_set.clone(), sp)?;
    let (_, s2) = b.emit_prim(rid, PrimOp::SetRemove, &[s1, c0], f_set.clone(), sp)?;
    let (_, _sc) = b.emit_prim(rid, PrimOp::SetContains, &[s2, c1], f_bool.clone(), sp)?;
    let (_, _sl) = b.emit_prim(rid, PrimOp::SetLen, &[s2], f_int.clone(), sp)?;
    let (_, su) = b.emit_prim(rid, PrimOp::SetUnion, &[s2, p_set], f_set.clone(), sp)?;
    let (_, si) = b.emit_prim(rid, PrimOp::SetInter, &[su, p_set], f_set.clone(), sp)?;
    let (_, _sd) = b.emit_prim(rid, PrimOp::SetDiff, &[si, p_set], f_set.clone(), sp)?;

    // Bytes ops: make, len, get, slice, concat.
    let (_, b0) = b.emit_prim(rid, PrimOp::BytesMake, &[c0, c1, c5], f_bytes.clone(), sp)?;
    let (_, b1) = b.emit_prim(rid, PrimOp::BytesSlice, &[b0, c0, c1], f_bytes.clone(), sp)?;
    let (_, b2) = b.emit_prim(
        rid,
        PrimOp::BytesConcat,
        &[b1, p_bytes],
        f_bytes.clone(),
        sp,
    )?;
    let (_, _bg) = b.emit_prim(rid, PrimOp::BytesGet, &[b2, c0], f_int.clone(), sp)?;
    let (_, _bl) = b.emit_prim(rid, PrimOp::BytesLen, &[b2], f_int.clone(), sp)?;

    // Range ops: make inclusive/exclusive/open, len, get, contains, slice.
    let (_, r0) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c5],
        f_rng.clone(),
        sp,
    )?;
    let (_, r1) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        f_rng.clone(),
        sp,
    )?;
    let (_, r2) = b.emit_prim(rid, PrimOp::RangeMakeOpen, &[c0], f_rng.clone(), sp)?;
    let (_, _rl) = b.emit_prim(rid, PrimOp::RangeLen, &[r0], f_int.clone(), sp)?;
    let (_, _rg) = b.emit_prim(rid, PrimOp::RangeGet, &[r1, c1], f_int.clone(), sp)?;
    let (_, _rc) = b.emit_prim(rid, PrimOp::RangeContains, &[r2, c5], f_bool, sp)?;
    let (_, r3) = b.emit_prim(rid, PrimOp::RangeSlice, &[r1, c0, c1], f_rng, sp)?;
    let (_, res) = b.emit_prim(rid, PrimOp::RangeLen, &[r3], f_int, sp)?;

    b.set_region_results(rid, &[res])?;
    let name = interner.intern("coll_all");
    let fid = b.add_function(name, rid, true, sp)?;
    b.set_entry(fid);
    Ok(b.finish())
}

#[test]
fn collection_types_prims_rc_hash_and_codecs_roundtrip() -> TestRes {
    let mut interner = Interner::new();
    assert_eq!(
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Str)).value_repr(None),
        ValueRepr::HeapRc
    );
    assert_eq!(
        ZirType::Set(Box::new(ZirType::Int)).value_repr(None),
        ValueRepr::HeapRc
    );
    assert_eq!(
        ZirType::Range(Box::new(ZirType::Int)).value_repr(None),
        ValueRepr::HeapRc
    );

    let mut module = build_all_collection_ops_module(&mut interner)?;
    validate_module(&module)?;
    let plan = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &plan);
    verify_rc_balance(&module, &plan)?;

    let h_orig = alpha_hash_module(&module, &interner)?;

    // Text codec round-trip preserves exact module & α-hash.
    let text = encode_text(&module, &interner)?;
    assert!(text.contains("(map int str)"));
    assert!(text.contains("(set int)"));
    assert!(text.contains("(range int)"));
    let mut int_text = Interner::new();
    let dec_text = decode_text(&text, &mut int_text)?;
    assert_eq!(alpha_hash_module(&dec_text, &int_text)?, h_orig);

    // Binary codec round-trip preserves exact module & α-hash.
    let bin = encode_binary(&module, &interner)?;
    let mut int_bin = Interner::new();
    let dec_bin = decode_binary(&bin, &mut int_bin)?;
    assert_eq!(alpha_hash_module(&dec_bin, &int_bin)?, h_orig);

    // Truncated binary rejects cleanly without panicking.
    for cut in [bin.len() / 2, bin.len().saturating_sub(5), bin.len() - 1] {
        let mut int_bad = Interner::new();
        assert!(matches!(
            decode_binary(&bin[..cut], &mut int_bad),
            Err(CodecError::Truncated { .. } | CodecError::Validation(_))
        ));
    }
    Ok(())
}

#[test]
fn per_slot_rc_ownership_range_reuse_and_odd_map_make_validation() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_map = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Str), Box::new(ZirType::Str)));
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));

    // 1. Per-slot ownership: MapRemove(map: Owned, key: Borrowed) and ArraySet(arr: Owned, idx: Borrowed, val: Owned).
    let mut b = ModuleBuilder::new();
    let (rid, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(f_map.clone()),
            ParamSpec::new(f_str.clone()),
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(f_int.clone()),
        ],
    )?;
    let (n_rm, m_out) = b.emit_prim(rid, PrimOp::MapRemove, &[ps[0], ps[1]], f_map.clone(), sp)?;
    let (n_set, a_out) = b.emit_prim(
        rid,
        PrimOp::ArraySet,
        &[ps[2], ps[3], ps[1]],
        f_arr.clone(),
        sp,
    )?;
    // Range reuse: dying range r0 offered to r1 via `TryReuse`.
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int.clone(), sp)?;
    let (_, r0) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c5],
        f_rng.clone(),
        sp,
    )?;
    let (_, _rl) = b.emit_prim(rid, PrimOp::RangeLen, &[r0], f_int.clone(), sp)?;
    let (n_r1, r1) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        f_rng,
        sp,
    )?;
    let (_, tup) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[m_out, a_out, r1],
        EdgeFact::typed(ZirType::Tuple(vec![
            f_map.ty,
            f_arr.ty,
            ZirType::Range(Box::new(ZirType::Int)),
        ])),
        sp,
    )?;
    b.set_region_results(rid, &[tup])?;
    let fname = interner.intern("slot_modes");
    b.add_function(fname, rid, true, sp)?;
    let module = b.finish();
    validate_module(&module)?;

    let mut plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &plan)?;
    assert_eq!(
        zed_zir::alloc_layout(&module, zed_zir::NodeId(999_999)),
        None
    );

    // Check exact inferred per-slot modes on MapRemove and ArraySet.
    let rm_plan = plan.node(n_rm).ok_or("missing n_rm plan")?;
    assert_eq!(
        rm_plan.input_modes,
        vec![OwnershipMode::Owned, OwnershipMode::Borrowed]
    );
    let set_plan = plan.node(n_set).ok_or("missing n_set plan")?;
    assert_eq!(
        set_plan.input_modes,
        vec![
            OwnershipMode::Owned,
            OwnershipMode::Borrowed,
            OwnershipMode::Owned,
        ]
    );
    // Check Range reuse pairing.
    assert!(ReuseLayout::Range.is_compatible(ReuseLayout::Range));
    assert!(!ReuseLayout::Range.is_compatible(ReuseLayout::Tuple(4)));
    let r1_plan = plan.node(n_r1).ok_or("missing n_r1 plan")?;
    assert!(r1_plan.pre.contains(&RcOp::TryReuse {
        from: r0,
        target_node: n_r1,
    }));

    // Corrupting slot 1 of MapRemove from Borrowed to Owned (even with a balancing Dup)
    // must fail per-slot mode verification with `ModeMismatch`.
    let rm_ops = plan.node_ops.get_mut(n_rm).ok_or("missing n_rm ops")?;
    rm_ops.pre.push(RcOp::Dup(ps[1]));
    rm_ops.input_modes[1] = OwnershipMode::Owned;
    assert!(matches!(
        verify_rc_balance(&module, &plan),
        Err(RcPlanError::ModeMismatch {
            slot: 1,
            expected: OwnershipMode::Borrowed,
            got: OwnershipMode::Owned,
            ..
        })
    ));

    // 2. Odd-arity `MapMake` must be rejected by `validate_module`.
    let mut b_bad = ModuleBuilder::new();
    let (rid_b, _) = b_bad.create_region(RegionKind::Function, &[])?;
    let (_, k0) = b_bad.emit_const(rid_b, ConstVal::Int(Int::one()), f_int, sp)?;
    let (_, out_b) = b_bad.emit_prim(
        rid_b,
        PrimOp::MapMake,
        &[k0],
        EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
        sp,
    )?;
    b_bad.set_region_results(rid_b, &[out_b])?;
    let bad_name = interner.intern("bad_map");
    b_bad.add_function(bad_name, rid_b, true, sp)?;
    let bad_mod = b_bad.finish();
    assert!(matches!(
        validate_module(&bad_mod),
        Err(ZirError::ArityMismatch {
            expected: 2,
            got: 1,
            ..
        })
    ));
    Ok(())
}

#[test]
fn range_layout_in_gamma_and_theta_and_theta_mode_mismatch() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));

    let mut b = ModuleBuilder::new();
    let (rid, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(f_bool.clone()),
            ParamSpec::new(f_int.clone()),
            ParamSpec::new(f_rng.clone()),
        ],
    )?;
    // Unused Range param `ps[2]` triggers entry_ops Drop -> TryReuse pairing on `r_init`.
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int.clone(), sp)?;
    let (_, r_init) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c0, ps[1]],
        f_rng.clone(),
        sp,
    )?;

    // Gamma forwarding a Range layout into both branches.
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_rng.clone())])?;
    b.set_region_results(b0, &[bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_rng.clone())])?;
    let (_, r_alt) = b.emit_prim(
        b1,
        PrimOp::RangeMake { inclusive: false },
        &[c0, ps[1]],
        f_rng.clone(),
        sp,
    )?;
    let (_, _len1) = b.emit_prim(b1, PrimOp::RangeLen, &[bp1[0]], f_int.clone(), sp)?;
    b.set_region_results(b1, &[r_alt])?;
    let (_, g_outs) = b.emit_gamma(
        rid,
        ps[0],
        &[r_init],
        &[b0, b1],
        std::slice::from_ref(&f_rng),
        sp,
    )?;

    // Theta looping over a Range value.
    let (tbody, tps) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_rng.clone())])?;
    let (_, c_false) = b.emit_const(tbody, ConstVal::Bool(false), f_bool, sp)?;
    let (_, r_next) = b.emit_prim(
        tbody,
        PrimOp::RangeMake { inclusive: true },
        &[c0, ps[1]],
        f_rng.clone(),
        sp,
    )?;
    let (_, _tl) = b.emit_prim(tbody, PrimOp::RangeLen, &[tps[0]], f_int, sp)?;
    b.set_region_results(tbody, &[c_false, r_next])?;
    let (n_theta, t_outs) = b.emit_theta(rid, tbody, &[g_outs[0]], &[f_rng], sp)?;
    b.set_region_results(rid, &[t_outs[0]])?;
    let fname = interner.intern("range_ctrl");
    b.add_function(fname, rid, true, sp)?;
    let module = b.finish();
    validate_module(&module)?;

    let mut plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &plan)?;
    assert_eq!(
        zed_zir::alloc_layout(&module, zed_zir::NodeId(999_999)),
        None
    );

    // Corrupting Theta input mode from Owned to Borrowed (with Drop to balance) fires ModeMismatch.
    let theta_ops = plan.node_ops.get_mut(n_theta).ok_or("missing theta ops")?;
    theta_ops.input_modes[0] = OwnershipMode::Borrowed;
    theta_ops.post.push(RcOp::Drop(g_outs[0]));
    assert!(matches!(
        verify_rc_balance(&module, &plan),
        Err(RcPlanError::ModeMismatch {
            expected: OwnershipMode::Owned,
            got: OwnershipMode::Borrowed,
            ..
        })
    ));
    Ok(())
}
