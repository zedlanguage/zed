//! Unit tests for `ValueRepr` classification, iterative liveness, Perceus borrow
//! inference, minimal free-variable closure captures, and straight-line RC ops.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval,
    LastUseSite, ModuleBuilder, OwnershipMode, ParamSpec, PrimOp, RcOp, RegionKind, ValueRepr,
    ZirType, analyze_liveness, infer_borrows, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int_fact(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn value_repr_matches_scalar_heap_and_mixed_classifications() {
    let mut interner = Interner::new();
    let sym_div = interner.intern("divByZero");
    let sym_io = interner.intern("io");

    // Guaranteed unboxed scalars.
    for ty in [
        ZirType::Unit,
        ZirType::Bool,
        ZirType::F64,
        ZirType::F32,
        ZirType::State(sym_io),
        ZirType::Atom(Some(sym_div)),
        ZirType::Union(vec![]),
    ] {
        let f = EdgeFact::typed(ty);
        assert_eq!(f.value_repr(), ValueRepr::UnboxedScalar);
        assert!(!f.needs_rc());
    }

    // Machine-word bounded Int (interval, singleton congruence, finite set, bottom) = scalar.
    assert_eq!(
        bounded_int_fact(i64::MIN, i64::MAX).value_repr(),
        ValueRepr::UnboxedScalar
    );
    // Unsigned `[0, u64::MAX]` exceeds the inline signed word: `[2^63, u64::MAX]`
    // values are heap big integers at runtime and must stay reference-counted.
    let u64_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0u64), Int::from(u64::MAX)),
    ));
    assert_eq!(u64_fact.value_repr(), ValueRepr::Mixed);
    assert!(u64_fact.needs_rc());
    let above_i64 = Int::from(i64::MAX).add(&Int::one());
    for dom in [
        DomainSummary::from_interval(IntInterval::closed(above_i64.clone(), above_i64.clone())),
        DomainSummary {
            congruence: Congruence::new(above_i64.clone(), Int::from(0)),
            ..DomainSummary::default()
        },
        DomainSummary {
            finite_set: Some(vec![Int::from(1), above_i64.clone()]),
            ..DomainSummary::default()
        },
    ] {
        let fact = EdgeFact::typed(ZirType::Int).with_domain(dom);
        assert_eq!(fact.value_repr(), ValueRepr::Mixed);
        assert!(fact.needs_rc());
    }
    let neg_finite = DomainSummary {
        finite_set: Some(vec![
            Int::from(i64::MIN),
            Int::from(-1),
            Int::from(i64::MAX),
        ]),
        ..DomainSummary::default()
    };
    assert_eq!(
        EdgeFact::typed(ZirType::Int)
            .with_domain(neg_finite)
            .value_repr(),
        ValueRepr::UnboxedScalar
    );

    let sing_dom = DomainSummary {
        congruence: Congruence::new(Int::from(42), Int::from(0)),
        ..DomainSummary::default()
    };
    assert_eq!(
        EdgeFact::typed(ZirType::Int)
            .with_domain(sing_dom)
            .value_repr(),
        ValueRepr::UnboxedScalar
    );
    let finite_dom = DomainSummary {
        finite_set: Some(vec![Int::from(1), Int::from(2), Int::from(3)]),
        ..DomainSummary::default()
    };
    assert_eq!(
        EdgeFact::typed(ZirType::Int)
            .with_domain(finite_dom)
            .value_repr(),
        ValueRepr::UnboxedScalar
    );
    assert_eq!(
        EdgeFact::typed(ZirType::Int)
            .with_domain(DomainSummary::bottom())
            .value_repr(),
        ValueRepr::UnboxedScalar
    );

    // Bounded Int | bare #divByZero stays unboxed scalar.
    let scalar_union = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(sym_div)),
    ]))
    .with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(255),
    )));
    assert_eq!(scalar_union.value_repr(), ValueRepr::UnboxedScalar);

    // Unbounded Int, Unknown, Atom(None), and mixed unions require RC.
    assert_eq!(EdgeFact::typed(ZirType::Int).value_repr(), ValueRepr::Mixed);
    assert_eq!(EdgeFact::unknown().value_repr(), ValueRepr::Mixed);
    assert_eq!(
        EdgeFact::typed(ZirType::Atom(None)).value_repr(),
        ValueRepr::Mixed
    );
    assert_eq!(
        EdgeFact::typed(ZirType::Union(vec![ZirType::Bool, ZirType::Str])).value_repr(),
        ValueRepr::Mixed
    );

    // Always-heap types.
    for ty in [
        ZirType::Rat,
        ZirType::Str,
        ZirType::Bytes,
        ZirType::Tuple(vec![ZirType::Bool]),
        ZirType::Array(Box::new(ZirType::Bool)),
        ZirType::Function {
            params: vec![ZirType::Bool],
            results: vec![ZirType::Bool],
        },
        ZirType::Union(vec![ZirType::Str, ZirType::Bytes]),
    ] {
        let f = EdgeFact::typed(ty);
        assert_eq!(f.value_repr(), ValueRepr::HeapRc);
        assert!(f.needs_rc());
    }

    // Deeply nested union (2,000 levels) must stay iterative with zero stack overflow.
    let mut deep = ZirType::Bool;
    for _ in 0..2_000 {
        deep = ZirType::Union(vec![deep]);
    }
    assert_eq!(deep.value_repr(None), ValueRepr::UnboxedScalar);
}

#[test]
fn scalar_only_function_emits_zero_rc_ops() -> TestRes {
    let mut interner = Interner::new();
    let f_add = interner.intern("add_u8");
    let syn = Span::synthetic();
    let u8_f = bounded_int_fact(0, 255);
    let u16_f = bounded_int_fact(0, 510);

    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(
        f_add,
        &[ParamSpec::new(u8_f.clone()), ParamSpec::new(u8_f.clone())],
        true,
        syn,
    )?;
    let (_, c) = b.emit_const(r0, ConstVal::Int(Int::from(7)), u8_f.clone(), syn)?;
    let (_, s1) = b.emit_prim(r0, PrimOp::Add, &[p[0], p[1]], u16_f.clone(), syn)?;
    let (_, _dead) = b.emit_prim(r0, PrimOp::Add, &[s1, c], u16_f.clone(), syn)?;
    b.set_region_results(r0, &[s1])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(plan.op_counts(), (0, 0, 0));
    assert_eq!(
        plan.func_params(fid),
        &[OwnershipMode::Borrowed, OwnershipMode::Borrowed]
    );
    Ok(())
}

#[test]
fn straight_line_moves_multi_use_dups_drops_and_load_param() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("straight");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));

    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(str_f.clone()), // p[0]: duplicated into TupleMake(p0, p0)
            ParamSpec::new(str_f.clone()), // p[1]: moved into LoadParam (Owned, 0 Dup!)
        ],
        true,
        syn,
    )?;
    let (n_unused, v_unused) =
        b.emit_const(r0, ConstVal::Str("temp".to_owned()), str_f.clone(), syn)?;
    let (n_lp, v_lp) = b.emit_load_param(r0, 1, str_f.clone(), syn)?;
    let (n_pair, v_pair) = b.emit_prim(r0, PrimOp::TupleMake, &[p[0], p[0]], tup_f.clone(), syn)?;
    b.set_region_results(r0, &[v_pair, v_pair, v_lp])?;
    b.emit_return(r0, &[v_pair, v_pair, v_lp], syn)?;

    let m = b.finish();
    let live = analyze_liveness(&m)?;
    assert_eq!(live.last_use(v_unused), LastUseSite::Unused);
    assert_eq!(
        live.last_use(p[1]),
        LastUseSite::Node { node: n_lp, pos: 1 }
    );
    assert_eq!(live.last_use(v_pair), LastUseSite::RegionExit);

    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(
        plan.func_params(fid),
        &[OwnershipMode::Owned, OwnershipMode::Owned]
    );
    assert!(plan.node(n_lp).is_some_and(|n| n.pre.is_empty()));
    assert_eq!(
        plan.node(n_unused).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(v_unused)][..])
    );
    assert_eq!(
        plan.node(n_pair).map(|n| &n.pre[..]),
        Some(&[RcOp::Dup(p[0])][..])
    );
    assert_eq!(
        plan.region(r0).map(|r| &r.exit_ops[..]),
        Some(&[RcOp::Dup(v_pair)][..])
    );
    assert_eq!(plan.alias(v_pair), AliasClass::Shared);
    Ok(())
}

#[test]
fn interprocedural_borrow_inference_mutual_recursion_and_alias_safe_call() -> TestRes {
    let mut interner = Interner::new();
    let f_len = interner.intern("len_of");
    let f_store = interner.intern("store");
    let f_fwd = interner.intern("fwd");
    let f_alias = interner.intern("read_and_store");
    let f_caller = interner.intern("caller");
    let syn = Span::synthetic();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let str_f = EdgeFact::typed(ZirType::Str);
    let u64_f = bounded_int_fact(0, i64::MAX);
    let tup1_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str]));

    let mut b = ModuleBuilder::new();

    // len_of(arr) -> ArrayLen(arr): read-only Borrowed!
    let (fid_len, r_len, p_len) =
        b.begin_function(f_len, &[ParamSpec::new(arr_f.clone())], false, syn)?;
    let (_, len_v) = b.emit_prim(r_len, PrimOp::ArrayLen, &[p_len[0]], u64_f.clone(), syn)?;
    b.set_region_results(r_len, &[len_v])?;

    // store(s) -> TupleMake(s): Owned!
    let (fid_store, r_store, p_store) =
        b.begin_function(f_store, &[ParamSpec::new(str_f.clone())], false, syn)?;
    let (_, st_t) = b.emit_prim(
        r_store,
        PrimOp::TupleMake,
        &[p_store[0]],
        tup1_f.clone(),
        syn,
    )?;
    b.set_region_results(r_store, &[st_t])?;

    // fwd(s) -> store(s): transitive interprocedural Owned propagation!
    let (fid_fwd, r_fwd, p_fwd) =
        b.begin_function(f_fwd, &[ParamSpec::new(str_f.clone())], false, syn)?;
    let (_, fw_o) = b.emit_apply(
        r_fwd,
        ApplyTarget::Direct(fid_store),
        &[p_fwd[0]],
        std::slice::from_ref(&tup1_f),
        syn,
    )?;
    b.set_region_results(r_fwd, &[fw_o[0]])?;

    // read_and_store(borrowed_ro, owned_consumed) -> TupleMake(owned_consumed) + Eq(ro, ro)
    let (fid_alias, r_alias, p_alias) = b.begin_function(
        f_alias,
        &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
        false,
        syn,
    )?;
    let (_, _eq) = b.emit_prim(
        r_alias,
        PrimOp::Eq,
        &[p_alias[0], p_alias[0]],
        EdgeFact::typed(ZirType::Bool),
        syn,
    )?;
    let (_, al_t) = b.emit_prim(
        r_alias,
        PrimOp::TupleMake,
        &[p_alias[1]],
        tup1_f.clone(),
        syn,
    )?;
    b.set_region_results(r_alias, &[al_t])?;

    // caller: calls len_of(arr) twice (0 Dup!), calls fwd(s1), and calls read_and_store(s2, s2)!
    let (fid_caller, r_c, p_c) =
        b.begin_function(f_caller, &[ParamSpec::new(arr_f.clone())], true, syn)?;
    let (n_l1, o_l1) = b.emit_apply(
        r_c,
        ApplyTarget::Direct(fid_len),
        &[p_c[0]],
        std::slice::from_ref(&u64_f),
        syn,
    )?;
    let (n_l2, o_l2) = b.emit_apply(
        r_c,
        ApplyTarget::Direct(fid_len),
        &[p_c[0]],
        std::slice::from_ref(&u64_f),
        syn,
    )?;
    let (_, _sum) = b.emit_prim(r_c, PrimOp::Add, &[o_l1[0], o_l2[0]], u64_f.clone(), syn)?;
    let (_, s1) = b.emit_const(r_c, ConstVal::Str("one".to_owned()), str_f.clone(), syn)?;
    let (n_fwd_call, o_fwd) = b.emit_apply(
        r_c,
        ApplyTarget::Direct(fid_fwd),
        &[s1],
        std::slice::from_ref(&tup1_f),
        syn,
    )?;
    let (_, s2) = b.emit_const(r_c, ConstVal::Str("two".to_owned()), str_f.clone(), syn)?;
    let (n_alias_call, o_al) = b.emit_apply(
        r_c,
        ApplyTarget::Direct(fid_alias),
        &[s2, s2],
        std::slice::from_ref(&tup1_f),
        syn,
    )?;
    b.set_region_results(r_c, &[o_fwd[0], o_al[0]])?;

    let m = b.finish();
    let borrows = infer_borrows(&m)?;
    assert_eq!(borrows.func_params(fid_len), &[OwnershipMode::Borrowed]);
    assert_eq!(borrows.func_params(fid_store), &[OwnershipMode::Owned]);
    assert_eq!(borrows.func_params(fid_fwd), &[OwnershipMode::Owned]);
    assert_eq!(
        borrows.func_params(fid_alias),
        &[OwnershipMode::Borrowed, OwnershipMode::Owned]
    );
    assert_eq!(borrows.func_params(fid_caller), &[OwnershipMode::Borrowed]);

    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    // Borrowed-param zero-RC fast path: calling len_of twice emits ZERO Dup and ZERO Drop.
    assert!(
        plan.node(n_l1)
            .is_some_and(|n| n.pre.is_empty() && n.post.is_empty())
    );
    assert!(
        plan.node(n_l2)
            .is_some_and(|n| n.pre.is_empty() && n.post.is_empty())
    );
    // Last-use move into fwd: ZERO Dup on s1.
    assert!(plan.node(n_fwd_call).is_some_and(|n| n.pre.is_empty()));
    // Perceus Sec. 2.4 alias safety: read_and_store(s2, s2) MUST Dup(s2) before and Drop(s2) after!
    assert_eq!(
        plan.node(n_alias_call).map(|n| &n.pre[..]),
        Some(&[RcOp::Dup(s2)][..])
    );
    assert_eq!(
        plan.node(n_alias_call).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(s2)][..])
    );
    Ok(())
}

#[test]
fn handles_out_of_order_region_nodes_and_direct_outer_capture() -> TestRes {
    let mut interner = Interner::new();
    let f_topo = interner.intern("topo_reorder");
    let f_outer = interner.intern("outer_capture");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));

    let mut b = ModuleBuilder::new();
    let (_, r_topo, _) = b.begin_function(f_topo, &[], false, syn)?;
    let (n_s, s_val) = b.emit_const(r_topo, ConstVal::Str("hi".to_owned()), str_f.clone(), syn)?;
    let (n_t, t_val) = b.emit_prim(r_topo, PrimOp::TupleMake, &[s_val, s_val], tup_f, syn)?;
    b.set_region_results(r_topo, &[t_val])?;

    let (_, r0, p0) = b.begin_function(
        f_outer,
        &[ParamSpec::new(bool_f), ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (_, s_local) = b.emit_const(r0, ConstVal::Str("outer".to_owned()), str_f.clone(), syn)?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br0, &[s_local])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_alt) = b.emit_const(br1, ConstVal::Str("alt".to_owned()), str_f.clone(), syn)?;
    b.set_region_results(br1, &[s_alt])?;
    let (n_gam, g_out) = b.emit_gamma(
        r0,
        p0[0],
        &[],
        &[br0, br1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(r0, &[g_out[0], p0[1]])?;

    let mut m = b.finish();
    m.regions.get_mut(r_topo).expect("r_topo").nodes.reverse();

    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(
        plan.region(r_topo).map(|r| &r.node_order[..]),
        Some(&[n_s, n_t][..])
    );
    // Wave 7c moves dying outer-captured `s_local` owned into the Gamma node,
    // eliminating the `Dup(s_local)` on `br0`'s hot path; `PB10 P0-3` classifies
    // static `NodeKind::Const` values as `AliasClass::Shared` (never in-place reused).
    assert_eq!(plan.moved_outer_values(n_gam), &[s_local]);
    assert_eq!(plan.region(br0).map(|r| &r.exit_ops[..]), Some(&[][..]));
    assert_eq!(
        plan.region(br1).map(|r| &r.entry_ops[..]),
        Some(&[RcOp::Drop(s_local)][..])
    );
    assert_eq!(plan.node(n_gam).map(|n| &n.post[..]), Some(&[][..]));
    assert_eq!(plan.alias(s_local), AliasClass::Shared);
    Ok(())
}

#[test]
fn reuse_pool_exact_size_class_fallback_lazy_delete_and_retain() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("reuse_pool_edges");
    let tag_err = interner.intern("err");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let tup1_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str]));
    let atom_f = EdgeFact::typed(ZirType::Atom(None));

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(f_main, &[ParamSpec::new(str_f.clone())], true, syn)?;
    b.set_entry(fid);

    // Allocate all three Unique Tuple(1)s first while all are still live, then drop
    // all three via TupleGet(0) so all three accumulate simultaneously in WordSeq(1).
    let (_, s0) = b.emit_const(r0, ConstVal::Str("s0".to_owned()), str_f.clone(), syn)?;
    let (_, s1) = b.emit_const(r0, ConstVal::Str("s1".to_owned()), str_f.clone(), syn)?;
    let (_, s2) = b.emit_const(r0, ConstVal::Str("s2".to_owned()), str_f.clone(), syn)?;
    let (_, s_b) = b.emit_const(r0, ConstVal::Str("sb".to_owned()), str_f.clone(), syn)?;
    let (_, t0) = b.emit_prim(r0, PrimOp::TupleMake, &[s0], tup1_f.clone(), syn)?;
    let (_, t1) = b.emit_prim(r0, PrimOp::TupleMake, &[s1], tup1_f.clone(), syn)?;
    let (_, t2) = b.emit_prim(r0, PrimOp::TupleMake, &[s2], tup1_f.clone(), syn)?;
    let (_, _g0) = b.emit_prim(r0, PrimOp::TupleGet(0), &[t0], str_f.clone(), syn)?;
    let (_, _g1) = b.emit_prim(r0, PrimOp::TupleGet(0), &[t1], str_f.clone(), syn)?;
    let (_, _g2) = b.emit_prim(r0, PrimOp::TupleGet(0), &[t2], str_f, syn)?;

    // Two AtomWrap(1)s miss by_exact[AtomPayload] and fall back to by_class[WordSeq(1)],
    // reusing t2 then t1 (LIFO) and marking both lazily deleted in by_exact[Tuple(1)].
    let (n_wrap1, w1) = b.emit_prim(r0, PrimOp::AtomWrap(tag_err), &[s_b], atom_f.clone(), syn)?;
    let (n_wrap2, w2) = b.emit_prim(r0, PrimOp::AtomWrap(tag_err), &[w1], atom_f, syn)?;
    // TupleMake(1) hits by_exact[Tuple(1)], skips lazily-deleted t2 & t1 in O(1) amortized,
    // and reuses t0!
    let (n_tup_out, t_out) = b.emit_prim(r0, PrimOp::TupleMake, &[ps[0]], tup1_f, syn)?;
    let (_, pair_out) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[w2, t_out],
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Atom(None), ZirType::Unknown])),
        syn,
    )?;
    b.set_region_results(r0, &[pair_out])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(
        plan.node(n_wrap1).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: t2,
                target_node: n_wrap1,
            }][..]
        )
    );
    assert_eq!(
        plan.node(n_wrap2).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: t1,
                target_node: n_wrap2,
            }][..]
        )
    );
    assert_eq!(
        plan.node(n_tup_out).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: t0,
                target_node: n_tup_out,
            }][..]
        )
    );
    Ok(())
}
