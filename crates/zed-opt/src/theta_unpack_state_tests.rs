//! Unit tests for [`crate::theta_unpack_state`] and [`crate::theta_unpack_rewrite`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

use crate::theta_unpack_state::unpack_theta_aggregate_state;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]))
}

fn ps(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn build_tuple_theta_module(alias_init: bool, escape_param: bool) -> ZirModule {
    let mut interner = Interner::new();
    let fn_sym = interner.intern("f");
    let p0_sym = interner.intern("x");
    let mut b = ModuleBuilder::new();
    let (_, entry, _) = b
        .begin_function(
            fn_sym,
            &[ParamSpec {
                name: Some(p0_sym),
                fact: f_int(),
            }],
            false,
            sp(),
        )
        .unwrap();
    let (_, n_val) = b
        .emit_const(entry, ConstVal::Int(Int::from(10_i64)), f_int(), sp())
        .unwrap();
    let (_, z_val) = b
        .emit_const(entry, ConstVal::Int(Int::from(0_i64)), f_int(), sp())
        .unwrap();
    let (_, tup_init) = b
        .emit_prim(entry, PrimOp::TupleMake, &[z_val, n_val], f_tup2(), sp())
        .unwrap();
    let (body_id, bparams) = b
        .create_region(RegionKind::ThetaBody, &[ps(f_int()), ps(f_tup2())])
        .unwrap();
    let (p_i, p_st) = (bparams[0], bparams[1]);
    let (_, c1) = b
        .emit_const(body_id, ConstVal::Int(Int::from(1_i64)), f_int(), sp())
        .unwrap();
    let (_, ni) = b
        .emit_prim(body_id, PrimOp::Add, &[p_i, c1], f_int(), sp())
        .unwrap();
    let (_, cond) = b
        .emit_prim(body_id, PrimOp::Lt, &[ni, n_val], f_bool(), sp())
        .unwrap();
    let (_, a) = b
        .emit_prim(body_id, PrimOp::TupleGet(0), &[p_st], f_int(), sp())
        .unwrap();
    let (_, b_v) = b
        .emit_prim(body_id, PrimOp::TupleGet(1), &[p_st], f_int(), sp())
        .unwrap();
    let (_, na) = b
        .emit_prim(body_id, PrimOp::Add, &[a, p_i], f_int(), sp())
        .unwrap();
    let (_, nb) = b
        .emit_prim(body_id, PrimOp::Add, &[b_v, c1], f_int(), sp())
        .unwrap();
    let (_, nst) = b
        .emit_prim(body_id, PrimOp::TupleMake, &[na, nb], f_tup2(), sp())
        .unwrap();
    let res_st = if escape_param { p_st } else { nst };
    b.set_region_results(body_id, &[cond, ni, res_st]).unwrap();
    let (_, outs) = b
        .emit_theta(
            entry,
            body_id,
            &[z_val, tup_init],
            &[f_int(), f_tup2()],
            sp(),
        )
        .unwrap();
    let (_, out0) = b
        .emit_prim(entry, PrimOp::TupleGet(0), &[outs[1]], f_int(), sp())
        .unwrap();
    let ret = if alias_init {
        let (_, orig0) = b
            .emit_prim(entry, PrimOp::TupleGet(0), &[tup_init], f_int(), sp())
            .unwrap();
        b.emit_prim(entry, PrimOp::Add, &[out0, orig0], f_int(), sp())
            .unwrap()
            .1
    } else {
        out0
    };
    b.emit_return(entry, &[ret], sp()).unwrap();
    b.set_region_results(entry, &[ret]).unwrap();
    b.finish()
}

fn build_record_theta_module(alias_init: bool, dup_key: bool, with_load_param: bool) -> ZirModule {
    let mut interner = Interner::new();
    let fn_sym = interner.intern("g");
    let p0_sym = interner.intern("x");
    let ka = interner.intern("a");
    let kb = interner.intern("b");
    let f_rec = EdgeFact::typed(ZirType::Record(vec![
        (ka, ZirType::Array(Box::new(ZirType::Int))),
        (kb, ZirType::Int),
    ]));
    let mut b = ModuleBuilder::new();
    let (_, entry, _) = b
        .begin_function(
            fn_sym,
            &[ParamSpec {
                name: Some(p0_sym),
                fact: f_int(),
            }],
            false,
            sp(),
        )
        .unwrap();
    let (_, z_val) = b
        .emit_const(entry, ConstVal::Int(Int::from(0_i64)), f_int(), sp())
        .unwrap();
    let (_, ka_v) = b
        .emit_const(
            entry,
            ConstVal::Atom(ka),
            EdgeFact::typed(ZirType::Atom(Some(ka))),
            sp(),
        )
        .unwrap();
    let (_, kb_v) = b
        .emit_const(
            entry,
            ConstVal::Atom(kb),
            EdgeFact::typed(ZirType::Atom(Some(kb))),
            sp(),
        )
        .unwrap();
    let (_, rec_init) = b
        .emit_prim(
            entry,
            PrimOp::RecordMake,
            &[ka_v, z_val, kb_v, z_val],
            f_rec.clone(),
            sp(),
        )
        .unwrap();
    let (body_id, bparams) = b
        .create_region(RegionKind::ThetaBody, &[ps(f_int()), ps(f_rec.clone())])
        .unwrap();
    let (p_i, p_st) = (bparams[0], bparams[1]);
    if with_load_param {
        let _ = b.emit_load_param(body_id, 0, f_int(), sp()).unwrap();
    }
    let (_, c1) = b
        .emit_const(body_id, ConstVal::Int(Int::from(1_i64)), f_int(), sp())
        .unwrap();
    let (_, ni) = b
        .emit_prim(body_id, PrimOp::Add, &[p_i, c1], f_int(), sp())
        .unwrap();
    let (_, cond) = b
        .emit_prim(body_id, PrimOp::Lt, &[ni, c1], f_bool(), sp())
        .unwrap();
    let (_, va) = b
        .emit_prim(body_id, PrimOp::RecordGet(ka), &[p_st], f_int(), sp())
        .unwrap();
    let (_, vb) = b
        .emit_prim(body_id, PrimOp::RecordGet(kb), &[p_st], f_int(), sp())
        .unwrap();
    let (_, na) = b
        .emit_prim(body_id, PrimOp::Add, &[va, p_i], f_int(), sp())
        .unwrap();
    let (_, nb) = b
        .emit_prim(body_id, PrimOp::Add, &[vb, c1], f_int(), sp())
        .unwrap();
    let (_, bka) = b
        .emit_const(
            body_id,
            ConstVal::Atom(ka),
            EdgeFact::typed(ZirType::Atom(Some(ka))),
            sp(),
        )
        .unwrap();
    let second_key = if dup_key { ka } else { kb };
    let (_, bkb) = b
        .emit_const(
            body_id,
            ConstVal::Atom(second_key),
            EdgeFact::typed(ZirType::Atom(Some(second_key))),
            sp(),
        )
        .unwrap();
    let (_, nst) = b
        .emit_prim(
            body_id,
            PrimOp::RecordMake,
            &[bka, na, bkb, nb],
            f_rec.clone(),
            sp(),
        )
        .unwrap();
    b.set_region_results(body_id, &[cond, ni, nst]).unwrap();
    let (_, outs) = b
        .emit_theta(entry, body_id, &[z_val, rec_init], &[f_int(), f_rec], sp())
        .unwrap();
    let (_, out_a) = b
        .emit_prim(entry, PrimOp::RecordGet(ka), &[outs[1]], f_int(), sp())
        .unwrap();
    let ret = if alias_init {
        let (_, orig_a) = b
            .emit_prim(entry, PrimOp::RecordGet(ka), &[rec_init], f_int(), sp())
            .unwrap();
        b.emit_prim(entry, PrimOp::Add, &[out_a, orig_a], f_int(), sp())
            .unwrap()
            .1
    } else {
        out_a
    };
    b.emit_return(entry, &[ret], sp()).unwrap();
    b.set_region_results(entry, &[ret]).unwrap();
    b.finish()
}

#[test]
fn unpacks_local_and_aliased_tuple_and_record_thetas() {
    let mut m_local_tup = build_tuple_theta_module(false, false);
    let r1 = unpack_theta_aggregate_state(&mut m_local_tup).unwrap();
    assert_eq!(r1.thetas_inspected, 1);
    assert_eq!(r1.slots_unpacked, 1);
    assert_eq!(r1.fields_unpacked, 2);
    assert_eq!(r1.projections_folded, 2);
    assert_eq!(r1.aggregates_eliminated, 1);

    let mut m_alias_tup = build_tuple_theta_module(true, false);
    let r2 = unpack_theta_aggregate_state(&mut m_alias_tup).unwrap();
    assert_eq!(r2.slots_unpacked, 1);
    assert_eq!(r2.fields_unpacked, 2);

    let mut m_local_rec = build_record_theta_module(false, false, false);
    let r3 = unpack_theta_aggregate_state(&mut m_local_rec).unwrap();
    assert_eq!(r3.slots_unpacked, 1);
    assert_eq!(r3.fields_unpacked, 2);
    assert_eq!(r3.aggregates_eliminated, 1);

    let mut m_alias_rec = build_record_theta_module(true, false, false);
    let r4 = unpack_theta_aggregate_state(&mut m_alias_rec).unwrap();
    assert_eq!(r4.slots_unpacked, 1);
    assert_eq!(r4.fields_unpacked, 2);
}

#[test]
fn skips_escaping_duplicate_key_and_load_param_thetas() {
    let mut m_esc = build_tuple_theta_module(false, true);
    let r_esc = unpack_theta_aggregate_state(&mut m_esc).unwrap();
    assert_eq!(r_esc.slots_unpacked, 0);

    let mut m_dup = build_record_theta_module(false, true, false);
    let r_dup = unpack_theta_aggregate_state(&mut m_dup).unwrap();
    assert_eq!(r_dup.slots_unpacked, 0);

    let mut m_lp = build_record_theta_module(false, false, true);
    let r_lp = unpack_theta_aggregate_state(&mut m_lp).unwrap();
    assert_eq!(r_lp.slots_unpacked, 0);
}

#[test]
fn rejects_invalid_module_and_skips_non_projection_param_use() {
    let mut bad = build_tuple_theta_module(false, false);
    bad.regions
        .get_mut(RegionId(0))
        .unwrap()
        .results
        .push(ValueId(9999));
    assert!(unpack_theta_aggregate_state(&mut bad).is_err());

    let mut m = build_tuple_theta_module(false, false);
    let target = m
        .nodes
        .iter_enumerated()
        .find(|(_, n)| n.kind == NodeKind::Prim(PrimOp::TupleGet(0)) && n.region == RegionId(1))
        .map(|(nid, _)| nid)
        .unwrap();
    m.nodes.get_mut(target).unwrap().kind = NodeKind::Prim(PrimOp::Neg);
    let r = unpack_theta_aggregate_state(&mut m).unwrap();
    assert_eq!(r.slots_unpacked, 0);
}

#[test]
fn covers_edge_guards_for_keys_outer_next_mismatched_init_and_multi_use() {
    // 1. next_val defined outside body_rid (loop-invariant tuple from entry) -> skipped.
    let mut m_outer = build_tuple_theta_module(false, false);
    let init_tup = m_outer
        .node_inputs(
            m_outer
                .nodes
                .iter_enumerated()
                .find(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
                .unwrap()
                .0,
        )
        .unwrap()[1];
    m_outer.regions.get_mut(RegionId(1)).unwrap().results[2] = init_tup;
    assert_eq!(
        unpack_theta_aggregate_state(&mut m_outer)
            .unwrap()
            .slots_unpacked,
        0
    );

    // 2. init_val has non-aggregate EdgeFact (ZirType::Unknown) -> field_facts_for_init returns None.
    let mut m_unk = build_tuple_theta_module(false, false);
    let init_vid = m_unk
        .node_inputs(
            m_unk
                .nodes
                .iter_enumerated()
                .find(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
                .unwrap()
                .0,
        )
        .unwrap()[1];
    m_unk.edge_facts[init_vid.index()] = EdgeFact::unknown();
    assert_eq!(
        unpack_theta_aggregate_state(&mut m_unk)
            .unwrap()
            .slots_unpacked,
        0
    );

    // 3. p_st used in a 2-operand node (ins.len() != 1) -> collect_param_projections returns None.
    let mut m_two = build_tuple_theta_module(false, false);
    let p_st = m_two.regions.get(RegionId(1)).unwrap().params[1];
    let add_nid = m_two
        .nodes
        .iter_enumerated()
        .find(|(_, n)| n.kind == NodeKind::Prim(PrimOp::Add) && n.region == RegionId(1))
        .unwrap()
        .0;
    let in_span = m_two.nodes.get(add_nid).unwrap().inputs;
    m_two.value_pool[in_span.start as usize] = p_st;
    assert_eq!(
        unpack_theta_aggregate_state(&mut m_two)
            .unwrap()
            .slots_unpacked,
        0
    );

    // 4. p_st appears in body region results (slot 1 result = p_st while slot 2 is TupleMake).
    let mut m_res = build_tuple_theta_module(false, false);
    let p_st_r = m_res.regions.get(RegionId(1)).unwrap().params[1];
    m_res.regions.get_mut(RegionId(1)).unwrap().results[1] = p_st_r;
    assert_eq!(
        unpack_theta_aggregate_state(&mut m_res)
            .unwrap()
            .slots_unpacked,
        0
    );

    // 5. RecordMake with non-atom keys: ConstVal::Int, non-Const node, and RegionParam.
    for mode in 0..3_u8 {
        let mut m_bad_key = build_record_theta_module(false, false, false);
        let rec_nid = m_bad_key
            .nodes
            .iter_enumerated()
            .find(|(_, n)| n.kind == NodeKind::Prim(PrimOp::RecordMake) && n.region == RegionId(1))
            .unwrap()
            .0;
        let in_span = m_bad_key.nodes.get(rec_nid).unwrap().inputs;
        let replacement = match mode {
            0 => {
                // ConstVal::Int node in body_rid
                let c_nid = m_bad_key
                    .nodes
                    .iter_enumerated()
                    .find(|(_, n)| {
                        n.region == RegionId(1)
                            && matches!(n.kind, NodeKind::Const(cid) if matches!(m_bad_key.consts.get(cid), Some(ConstVal::Int(_))))
                    })
                    .unwrap()
                    .0;
                m_bad_key.node_outputs(c_nid).unwrap()[0]
            }
            1 => {
                // Non-Const Prim node in body_rid
                let p_nid = m_bad_key
                    .nodes
                    .iter_enumerated()
                    .find(|(_, n)| n.kind == NodeKind::Prim(PrimOp::Add) && n.region == RegionId(1))
                    .unwrap()
                    .0;
                m_bad_key.node_outputs(p_nid).unwrap()[0]
            }
            _ => m_bad_key.regions.get(RegionId(1)).unwrap().params[0],
        };
        m_bad_key.value_pool[in_span.start as usize] = replacement;
        assert_eq!(
            unpack_theta_aggregate_state(&mut m_bad_key)
                .unwrap()
                .slots_unpacked,
            0
        );
    }

    // Pure-scalar `(int, int)` tuple is skipped so Perceus reuse remains intact.
    let mut m_scalar = build_tuple_theta_module(true, false);
    let scalar_ty = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    for f in &mut m_scalar.edge_facts {
        if matches!(f.ty, ZirType::Tuple(_)) {
            *f = scalar_ty.clone();
        }
    }
    assert_eq!(
        unpack_theta_aggregate_state(&mut m_scalar)
            .unwrap()
            .slots_unpacked,
        0
    );
}

#[test]
fn unchanged_projected_field_backedge_rewrites_to_unpacked_param() {
    let mut m = build_tuple_theta_module(true, false);
    // Replace field 1's back-edge input to TupleMake with its own TupleGet projection
    // output (unchanged loop-carried HeapRc field across iterations).
    let get1_out = m
        .nodes
        .iter_enumerated()
        .find(|(_, n)| n.region == RegionId(1) && n.kind == NodeKind::Prim(PrimOp::TupleGet(1)))
        .map(|(nid, _)| m.node_outputs(nid).unwrap()[0])
        .unwrap();
    let make_nid = m
        .nodes
        .iter_enumerated()
        .find(|(_, n)| n.region == RegionId(1) && n.kind == NodeKind::Prim(PrimOp::TupleMake))
        .unwrap()
        .0;
    let in_span = m.nodes.get(make_nid).unwrap().inputs;
    m.value_pool[(in_span.start + 1) as usize] = get1_out;

    let rep = unpack_theta_aggregate_state(&mut m).expect("valid ZIR after unpack");
    assert_eq!(rep.slots_unpacked, 1);
    assert_eq!(rep.fields_unpacked, 2);
    let body = m.regions.get(RegionId(1)).unwrap();
    // Unchanged field 1 back-edge must refer to its unpacked RegionParam, not neutralized Unit!
    assert_eq!(body.results[3], body.params[2]);
    assert_ne!(body.results[3], get1_out);
}
