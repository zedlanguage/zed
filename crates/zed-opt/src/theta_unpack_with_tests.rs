//! Unit tests covering edge branches in [`super::with_chain`]: malformed arity,
//! non-record / empty / duplicate / unknown-field `init_val` types, base-chain
//! bailouts, and exclusivity violations (result escape and external node use).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

use super::unpack_theta_aggregate_state;
use super::with_chain::{classify_record_with_chain, record_with_chain_is_exclusive};

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::unknown()
}
fn ps(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn atom_c(b: &mut ModuleBuilder, r: RegionId, s: SymId) -> ValueId {
    b.emit_const(
        r,
        ConstVal::Atom(s),
        EdgeFact::typed(ZirType::Atom(Some(s))),
        sp(),
    )
    .unwrap()
    .1
}
fn int_c(b: &mut ModuleBuilder, r: RegionId, v: i64) -> ValueId {
    b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())
        .unwrap()
        .1
}
fn prim(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId], f: EdgeFact) -> ValueId {
    b.emit_prim(r, op, ins, f, sp()).unwrap().1
}

fn build_param_with_chain_module(
    init_fact: EdgeFact,
    update_unknown_field: bool,
    bad_arity: bool,
) -> (ZirModule, RegionId, ValueId, ValueId, ValueId) {
    let mut interner = Interner::new();
    let (f_sym, a_sym, b_sym) = (
        interner.intern("f"),
        interner.intern("a"),
        interner.intern("b"),
    );
    let mut b = ModuleBuilder::new();
    let (_, entry, params) = b
        .begin_function(f_sym, &[ps(init_fact.clone())], false, sp())
        .unwrap();
    let init_val = params[0];
    let z = int_c(&mut b, entry, 0);
    let (body, bp) = b
        .create_region(RegionKind::ThetaBody, &[ps(f_int()), ps(init_fact.clone())])
        .unwrap();
    let (p_i, p_st) = (bp[0], bp[1]);
    let c1 = int_c(&mut b, body, 1);
    let ni = prim(&mut b, body, PrimOp::Add, &[p_i, c1], f_int());
    let cond = prim(&mut b, body, PrimOp::Lt, &[ni, c1], f_bool());
    let upd_sym = if update_unknown_field { b_sym } else { a_sym };
    let ins: &[ValueId] = if bad_arity { &[p_st] } else { &[p_st, ni] };
    let next_val = prim(
        &mut b,
        body,
        PrimOp::RecordWith(upd_sym),
        ins,
        init_fact.clone(),
    );
    b.set_region_results(body, &[cond, ni, next_val]).unwrap();
    let (_, outs) = b
        .emit_theta(entry, body, &[z, init_val], &[f_int(), init_fact], sp())
        .unwrap();
    b.emit_return(entry, &[outs[0]], sp()).unwrap();
    b.set_region_results(entry, &[outs[0]]).unwrap();
    (b.finish(), body, p_st, init_val, next_val)
}

#[test]
fn classify_param_chain_rejects_bad_arity_non_record_empty_dup_and_unknown_field() {
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let cases = [
        (f_unk(), false, false),
        (EdgeFact::typed(ZirType::Record(vec![])), false, false),
        (
            EdgeFact::typed(ZirType::Record(vec![(a, ZirType::Int), (a, ZirType::Int)])),
            false,
            false,
        ),
        (
            EdgeFact::typed(ZirType::Record(vec![(a, ZirType::Int)])),
            true,
            false,
        ),
        (
            EdgeFact::typed(ZirType::Record(vec![(a, ZirType::Int)])),
            false,
            true,
        ),
    ];
    for (fact, unknown_field, bad_arity) in cases {
        let (m, body, p_st, init_val, next_val) =
            build_param_with_chain_module(fact, unknown_field, bad_arity);
        assert!(classify_record_with_chain(&m, body, p_st, init_val, next_val).is_none());
    }
}

#[test]
fn classify_non_param_base_bailouts_and_exclusivity_rejections() {
    let mut interner = Interner::new();
    let (f_sym, a_sym, b_sym) = (
        interner.intern("f"),
        interner.intern("a"),
        interner.intern("b"),
    );
    let rec_fact = EdgeFact::typed(ZirType::Record(vec![(a_sym, ZirType::Int)]));

    // 1. Base defined outside body_rid, base is another RegionParam, base is non-RecordMake,
    //    and base RecordMake missing updated field `b_sym`.
    let mut b = ModuleBuilder::new();
    let (_, entry, params) = b
        .begin_function(f_sym, &[ps(rec_fact.clone())], false, sp())
        .unwrap();
    let ext_rec = params[0];
    let z = int_c(&mut b, entry, 0);
    let (body, bp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ps(f_int()), ps(rec_fact.clone()), ps(rec_fact.clone())],
        )
        .unwrap();
    let (p_i, p_st, p_other) = (bp[0], bp[1], bp[2]);
    let c1 = int_c(&mut b, body, 1);
    let cond = prim(&mut b, body, PrimOp::Lt, &[p_i, c1], f_bool());
    let w_ext = prim(
        &mut b,
        body,
        PrimOp::RecordWith(a_sym),
        &[ext_rec, p_i],
        rec_fact.clone(),
    );
    let w_other = prim(
        &mut b,
        body,
        PrimOp::RecordWith(a_sym),
        &[p_other, p_i],
        rec_fact.clone(),
    );
    let non_rec = prim(&mut b, body, PrimOp::TupleMake, &[p_i], f_unk());
    let w_non_rec = prim(
        &mut b,
        body,
        PrimOp::RecordWith(a_sym),
        &[non_rec, p_i],
        rec_fact.clone(),
    );
    let ka = atom_c(&mut b, body, a_sym);
    let base_rm = prim(
        &mut b,
        body,
        PrimOp::RecordMake,
        &[ka, p_i],
        rec_fact.clone(),
    );
    let w_bad_field = prim(
        &mut b,
        body,
        PrimOp::RecordWith(b_sym),
        &[base_rm, p_i],
        rec_fact.clone(),
    );
    b.set_region_results(body, &[cond, p_i, p_st, p_other])
        .unwrap();
    let (_, outs) = b
        .emit_theta(
            entry,
            body,
            &[z, ext_rec, ext_rec],
            &[f_int(), rec_fact.clone(), rec_fact.clone()],
            sp(),
        )
        .unwrap();
    b.emit_return(entry, &[outs[0]], sp()).unwrap();
    b.set_region_results(entry, &[outs[0]]).unwrap();
    let m = b.finish();
    for cand in [w_ext, w_other, w_non_rec, w_bad_field] {
        assert!(classify_record_with_chain(&m, body, p_st, ext_rec, cand).is_none());
    }

    // 2. Exclusivity violation via second result slot & via external non-chain node consumer.
    for leak_via_result in [true, false] {
        let mut b2 = ModuleBuilder::new();
        let (_, entry2, params2) = b2
            .begin_function(f_sym, &[ps(rec_fact.clone())], false, sp())
            .unwrap();
        let init2 = params2[0];
        let z2 = int_c(&mut b2, entry2, 0);
        let (body2, bp2) = b2
            .create_region(
                RegionKind::ThetaBody,
                &[ps(f_int()), ps(rec_fact.clone()), ps(rec_fact.clone())],
            )
            .unwrap();
        let (pi, pst, p2) = (bp2[0], bp2[1], bp2[2]);
        let one = int_c(&mut b2, body2, 1);
        let ni = prim(&mut b2, body2, PrimOp::Add, &[pi, one], f_int());
        let cond2 = prim(&mut b2, body2, PrimOp::Lt, &[ni, one], f_bool());
        let (w_nid, w_val) = b2
            .emit_prim(
                body2,
                PrimOp::RecordWith(a_sym),
                &[pst, ni],
                rec_fact.clone(),
                sp(),
            )
            .unwrap();
        let second_res = if leak_via_result {
            w_val
        } else {
            let _read_mid = prim(&mut b2, body2, PrimOp::RecordGet(a_sym), &[w_val], f_int());
            p2
        };
        b2.set_region_results(body2, &[cond2, ni, w_val, second_res])
            .unwrap();
        let (_, outs2) = b2
            .emit_theta(
                entry2,
                body2,
                &[z2, init2, init2],
                &[f_int(), rec_fact.clone(), rec_fact.clone()],
                sp(),
            )
            .unwrap();
        b2.emit_return(entry2, &[outs2[0]], sp()).unwrap();
        b2.set_region_results(entry2, &[outs2[0]]).unwrap();
        let mut m2 = b2.finish();
        assert!(!record_with_chain_is_exclusive(
            &m2,
            body2,
            &[(w_nid, w_val)],
            1
        ));
        assert_eq!(
            unpack_theta_aggregate_state(&mut m2)
                .unwrap()
                .slots_unpacked,
            0
        );
    }
}
