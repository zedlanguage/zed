//! Ring-R3 Round-5 convergence (`R3-R5-CONV` / `R5-U2`) `#1077` regressions for
//! `zed-zir` (`prim_meta`, `rc_reuse`, `reuse_loop_pair_wire`, `reuse_loop_verify`):
//! - `(a)` `RangeMake` / `RangeMakeOpen` / `RangeSlice` atom pass-through: never
//!   assigned `ReuseLayout::Range`, never `AliasClass::Unique`, never certified
//!   `StaticUnconditionalInPlace`, and forged `Range` reuse over atom-admitting
//!   sources rejected by `verify_reuse_loop_plan`;
//! - `(b)` `PrimOp::Add` on `Str` (`rope_concat`) excluded from unconditional
//!   `prim_is_non_retaining_read` and `prim_produces_unique`, while numeric `Add`
//!   still allows non-retaining reads;
//! - `(c)` Identity-passthrough ops (`Add`, `BytesConcat`, `ArrayConcat`,
//!   `MapRemove`, `SetRemove`, `RangeMake`, `RangeMakeOpen`, `RangeSlice`) never
//!   certified `AliasClass::Unique`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::reuse_loop::prim_is_non_retaining_read;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ReuseDispatchKind,
    ReuseLayout, ReuseLoopError, ZirType, alloc_layout, plan_reuse_loop, verify_reuse_loop_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn f_bytes() -> EdgeFact {
    EdgeFact::typed(ZirType::Bytes)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}

#[test]
fn r5_u2a_range_atom_passthrough_blocked_in_alloc_planner_and_verifier() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("e");
    let f_rng_or_atom = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Range(Box::new(ZirType::Int)),
        ZirType::Atom(Some(tag)),
    ]));

    // 1. `[REPRO-2A-LEN]` & `[REPRO-2A-LIVEA]`: `a = AtomWrap(#e)(p0); r = RangeMake(a, p1); ...`
    for live_a in [false, true] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            interner.intern("range_atom_repro"),
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, a) = b.emit_prim(rid, PrimOp::AtomWrap(tag), &[ps[0]], f_unk(), sp())?;
        let (rn, r) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[a, ps[1]],
            f_rng_or_atom.clone(),
            sp(),
        )?;
        let first_out = if live_a {
            a
        } else {
            b.emit_prim(rid, PrimOp::RangeLen, &[r], f_int(), sp())?.1
        };
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, r2) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            f_rng_int(),
            sp(),
        )?;
        let (_, out) = b.emit_prim(rid, PrimOp::TupleMake, &[first_out, r2], f_unk(), sp())?;
        b.set_region_results(rid, &[out])?;
        let m = b.finish();
        assert_eq!(
            alloc_layout(&m, rn),
            None,
            "atom-input RangeMake must have no Range layout"
        );
        let (plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
        assert_ne!(rc_plan.alias(r), AliasClass::Unique);
        assert!(
            plan.reuse_sites.iter().all(|s| s.from != r),
            "atom-input RangeMake must never be paired as a Range reuse source"
        );
        verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;
    }

    // 2. `RangeMakeOpen(a)` and `RangeSlice(r, a, p1)` also lack `ReuseLayout::Range` & `Unique`,
    //    while clean `Int`-only `RangeMake(0, 5)` keeps `Some(ReuseLayout::Range)` and valid reuse!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            interner.intern("range_open_slice_and_clean"),
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_rng_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, a) = b.emit_prim(rid, PrimOp::AtomWrap(tag), &[ps[0]], f_unk(), sp())?;
        let (n_open, r_open) = b.emit_prim(
            rid,
            PrimOp::RangeMakeOpen,
            &[a],
            f_rng_or_atom.clone(),
            sp(),
        )?;
        let (n_sl, r_sl) = b.emit_prim(
            rid,
            PrimOp::RangeSlice,
            &[ps[2], a, ps[1]],
            f_rng_or_atom,
            sp(),
        )?;
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (n_ok0, r_ok0) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            f_rng_int(),
            sp(),
        )?;
        let (_, rl) = b.emit_prim(rid, PrimOp::RangeLen, &[r_ok0], f_int(), sp())?;
        let (_, r_ok1) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            f_rng_int(),
            sp(),
        )?;
        let (_, out) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[r_open, r_sl, rl, r_ok1],
            f_unk(),
            sp(),
        )?;
        b.set_region_results(rid, &[out])?;
        let m = b.finish();
        assert_eq!(alloc_layout(&m, n_open), None);
        assert_eq!(alloc_layout(&m, n_sl), None);
        assert_eq!(alloc_layout(&m, n_ok0), Some(ReuseLayout::Range));
        let (plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
        assert_ne!(rc_plan.alias(r_open), AliasClass::Unique);
        assert_ne!(rc_plan.alias(r_sl), AliasClass::Unique);
        assert!(
            plan.reuse_sites
                .iter()
                .any(|s| s.from == r_ok0 && s.dispatch == ReuseDispatchKind::DynamicCheckRcOne)
        );
        verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;
    }

    // 3. Verifier defense-in-depth: if `site.from` is a `Range` layout whose `EdgeFact` is mutated
    //    to `Union([Range(Int), Atom(#e)])`, `verify_reuse_loop_plan` MUST reject it fail-closed!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(interner.intern("rng_forge_atom"), &[], true, sp())?;
        b.set_entry(fid);
        let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, r0) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            f_rng_int(),
            sp(),
        )?;
        let (_, rl) = b.emit_prim(rid, PrimOp::RangeLen, &[r0], f_int(), sp())?;
        let (_, r1) = b.emit_prim(
            rid,
            PrimOp::RangeMake { inclusive: false },
            &[c0, c5],
            f_rng_int(),
            sp(),
        )?;
        let (_, out) = b.emit_prim(rid, PrimOp::TupleMake, &[rl, r1], f_unk(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        let (mut plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
        assert!(plan.reuse_sites.iter().any(|s| s.from == r0));
        // 3a. Forging `StaticUnconditionalInPlace` on `RangeMake` MUST fail with `ForgedUniqueReuse`.
        for site in &mut plan.reuse_sites {
            if site.from == r0 {
                site.dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
            }
        }
        assert!(matches!(
            verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner),
            Err(ReuseLoopError::ForgedUniqueReuse { .. })
        ));
        // Restore valid dispatch, then forge `r0`'s EdgeFact to admit an atom: verifier MUST reject!
        let (plan_ok, rc_plan_ok) = plan_reuse_loop(&m, &interner)?;
        if let Some(ef) = m.edge_facts.get_mut(r0.0 as usize) {
            ef.ty = ZirType::Union(vec![
                ZirType::Range(Box::new(ZirType::Int)),
                ZirType::Atom(Some(tag)),
            ]);
        }
        let vres = verify_reuse_loop_plan(&m, &rc_plan_ok, &plan_ok, &interner);
        assert!(
            matches!(
                vres,
                Err(ReuseLoopError::RcBalance(_) | ReuseLoopError::InvalidReuseSite { .. })
            ),
            "expected RcBalance/InvalidReuseSite on atom-admitting Range reuse source, got {vres:?}"
        );
    }
    Ok(())
}

#[test]
fn r5_u2b_and_c_str_add_and_identity_passthrough_ops_never_unique() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("k");

    // `PrimOp::Add` MUST NOT be in the type-oblivious non-retaining read allowlist.
    assert!(!prim_is_non_retaining_read(PrimOp::Add, 0));
    assert!(!prim_is_non_retaining_read(PrimOp::Add, 1));

    // `[REPRO-2B-II]`: On exported functions taking shared `p` and returning `(p, op(p, ...))`,
    // NONE of the 5 identity-passthrough ops may classify as `AliasClass::Unique`.
    // (a) `Add("", p)` on `Str`
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("str_add"),
            &[ParamSpec::new(f_str())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, emp) = b.emit_const(r, ConstVal::Str(String::new()), f_str(), sp())?;
        let (_, res) = b.emit_prim(r, PrimOp::Add, &[emp, ps[0]], f_str(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], res], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        let (_, rc_plan) = plan_reuse_loop(&b.finish(), &interner)?;
        assert_ne!(rc_plan.alias(res), AliasClass::Unique);
    }
    // (b) `BytesConcat(b"", p)` on `Bytes`
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("bytes_cat"),
            &[ParamSpec::new(f_bytes())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, emp) = b.emit_const(r, ConstVal::Bytes(Vec::new()), f_bytes(), sp())?;
        let (_, res) = b.emit_prim(r, PrimOp::BytesConcat, &[emp, ps[0]], f_bytes(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], res], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        let (_, rc_plan) = plan_reuse_loop(&b.finish(), &interner)?;
        assert_ne!(rc_plan.alias(res), AliasClass::Unique);
    }
    // (c) `ArrayConcat(p, [])` on `Array(Int)`
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("arr_cat"),
            &[ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, emp) = b.emit_prim(r, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, res) = b.emit_prim(r, PrimOp::ArrayConcat, &[ps[0], emp], f_arr_int(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], res], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        let (_, rc_plan) = plan_reuse_loop(&b.finish(), &interner)?;
        assert_ne!(rc_plan.alias(res), AliasClass::Unique);
    }
    // (d) `MapRemove(p, k)` on `Map(Int, Int)`
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("map_rm"),
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, res) = b.emit_prim(r, PrimOp::MapRemove, &[ps[0], ps[1]], f_map_int(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], res], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        let (_, rc_plan) = plan_reuse_loop(&b.finish(), &interner)?;
        assert_ne!(rc_plan.alias(res), AliasClass::Unique);
    }
    // (e) `SetRemove(p, k)` on `Set(Int)`
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("set_rm"),
            &[ParamSpec::new(f_set_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, res) = b.emit_prim(r, PrimOp::SetRemove, &[ps[0], ps[1]], f_set_int(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], res], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        let (_, rc_plan) = plan_reuse_loop(&b.finish(), &interner)?;
        assert_ne!(rc_plan.alias(res), AliasClass::Unique);
    }
    // (f) Positive controls: fresh constructors (`TupleMake`, `ArrayMake`, `AtomWrap`, `MapMake`, `SetMake`, `RecordMake`)
    //     plus numeric `Add(int, int)` non-retaining read and `Const(Atom)` in `value_may_be_atom`.
    {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("fresh_ctors_and_num_add"),
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, sum) = b.emit_prim(r, PrimOp::Add, &[ps[0], ps[1]], f_int(), sp())?;
        let (_, ca) = b.emit_const(
            r,
            ConstVal::Atom(tag),
            EdgeFact::typed(ZirType::Atom(Some(tag))),
            sp(),
        )?;
        let (_, rec) = b.emit_prim(r, PrimOp::RecordMake, &[ca, sum], f_unk(), sp())?;
        let (_, mp) = b.emit_prim(r, PrimOp::MapMake, &[sum, sum], f_map_int(), sp())?;
        let (_, st) = b.emit_prim(r, PrimOp::SetMake, &[sum], f_set_int(), sp())?;
        let (_, aw) = b.emit_prim(r, PrimOp::AtomWrap(tag), &[sum], f_unk(), sp())?;
        let (_, arr) = b.emit_prim(r, PrimOp::ArrayMake, &[sum], f_arr_int(), sp())?;
        let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[rec, mp, st, aw, arr], f_unk(), sp())?;
        b.set_region_results(r, &[out])?;
        let m = b.finish();
        let (plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
        assert_eq!(rc_plan.alias(rec), AliasClass::Unique);
        assert_eq!(rc_plan.alias(mp), AliasClass::Unique);
        assert_eq!(rc_plan.alias(st), AliasClass::Unique);
        assert_eq!(rc_plan.alias(aw), AliasClass::Unique);
        assert_eq!(rc_plan.alias(arr), AliasClass::Unique);
        assert_eq!(rc_plan.alias(out), AliasClass::Unique);
        verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner)?;
    }
    Ok(())
}
