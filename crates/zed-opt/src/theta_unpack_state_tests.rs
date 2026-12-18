//! Unit tests for [`crate::theta_unpack_state`], [`crate::theta_unpack_rewrite`],
//! and [`crate::theta_licm`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, Node, NodeId, NodeKind,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use crate::theta_licm::hoist_pure_theta_invariants;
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
fn atom_c(b: &mut ModuleBuilder, r: RegionId, s: SymId) -> ValueId {
    let f = EdgeFact::typed(ZirType::Atom(Some(s)));
    b.emit_const(r, ConstVal::Atom(s), f, sp()).unwrap().1
}
fn int_c(b: &mut ModuleBuilder, r: RegionId, v: i64) -> ValueId {
    b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())
        .unwrap()
        .1
}
fn prim(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId], f: EdgeFact) -> ValueId {
    b.emit_prim(r, op, ins, f, sp()).unwrap().1
}
fn unpack_slots(m: &mut ZirModule) -> usize {
    unpack_theta_aggregate_state(m).unwrap().slots_unpacked
}
fn find_node(m: &ZirModule, pred: impl Fn(&Node) -> bool) -> NodeId {
    m.nodes.iter_enumerated().find(|(_, n)| pred(n)).unwrap().0
}

fn build_tuple_theta_module(alias_init: bool, escape_param: bool, escape_exit: bool) -> ZirModule {
    let mut interner = Interner::new();
    let (fn_sym, p0_sym) = (interner.intern("f"), interner.intern("x"));
    let mut b = ModuleBuilder::new();
    let p0 = ParamSpec {
        name: Some(p0_sym),
        fact: f_int(),
    };
    let (_, entry, _) = b.begin_function(fn_sym, &[p0], false, sp()).unwrap();
    let (n_val, z_val) = (int_c(&mut b, entry, 10), int_c(&mut b, entry, 0));
    let tup_init = prim(&mut b, entry, PrimOp::TupleMake, &[z_val, n_val], f_tup2());
    let (body, bp) = b
        .create_region(RegionKind::ThetaBody, &[ps(f_int()), ps(f_tup2())])
        .unwrap();
    let (p_i, p_st) = (bp[0], bp[1]);
    let c1 = int_c(&mut b, body, 1);
    let ni = prim(&mut b, body, PrimOp::Add, &[p_i, c1], f_int());
    let cond = prim(&mut b, body, PrimOp::Lt, &[ni, n_val], f_bool());
    let a = prim(&mut b, body, PrimOp::TupleGet(0), &[p_st], f_int());
    let b_v = prim(&mut b, body, PrimOp::TupleGet(1), &[p_st], f_int());
    let na = prim(&mut b, body, PrimOp::Add, &[a, p_i], f_int());
    let nb = prim(&mut b, body, PrimOp::Add, &[b_v, c1], f_int());
    let nst = prim(&mut b, body, PrimOp::TupleMake, &[na, nb], f_tup2());
    let res_st = if escape_param { p_st } else { nst };
    b.set_region_results(body, &[cond, ni, res_st]).unwrap();
    let (_, outs) = b
        .emit_theta(entry, body, &[z_val, tup_init], &[f_int(), f_tup2()], sp())
        .unwrap();
    let ret = if escape_exit {
        outs[1]
    } else {
        let out0 = prim(&mut b, entry, PrimOp::TupleGet(0), &[outs[1]], f_int());
        if alias_init {
            let orig0 = prim(&mut b, entry, PrimOp::TupleGet(0), &[tup_init], f_int());
            prim(&mut b, entry, PrimOp::Add, &[out0, orig0], f_int())
        } else {
            out0
        }
    };
    b.emit_return(entry, &[ret], sp()).unwrap();
    b.set_region_results(entry, &[ret]).unwrap();
    b.finish()
}

fn build_record_theta_module(
    alias_init: bool,
    dup_key: bool,
    with_load_param: bool,
    escape_exit: bool,
) -> ZirModule {
    let mut interner = Interner::new();
    let (fn_sym, p0_sym) = (interner.intern("g"), interner.intern("x"));
    let (ka, kb) = (interner.intern("a"), interner.intern("b"));
    let f_rec = EdgeFact::typed(ZirType::Record(vec![
        (ka, ZirType::Array(Box::new(ZirType::Int))),
        (kb, ZirType::Int),
    ]));
    let mut b = ModuleBuilder::new();
    let p0 = ParamSpec {
        name: Some(p0_sym),
        fact: f_int(),
    };
    let (_, entry, _) = b.begin_function(fn_sym, &[p0], false, sp()).unwrap();
    let z = int_c(&mut b, entry, 0);
    let (ka_v, kb_v) = (atom_c(&mut b, entry, ka), atom_c(&mut b, entry, kb));
    let rec_init = prim(
        &mut b,
        entry,
        PrimOp::RecordMake,
        &[ka_v, z, kb_v, z],
        f_rec.clone(),
    );
    let (body, bp) = b
        .create_region(RegionKind::ThetaBody, &[ps(f_int()), ps(f_rec.clone())])
        .unwrap();
    let (p_i, p_st) = (bp[0], bp[1]);
    if with_load_param {
        let _ = b.emit_load_param(body, 0, f_int(), sp()).unwrap();
    }
    let c1 = int_c(&mut b, body, 1);
    let ni = prim(&mut b, body, PrimOp::Add, &[p_i, c1], f_int());
    let cond = prim(&mut b, body, PrimOp::Lt, &[ni, c1], f_bool());
    let va = prim(&mut b, body, PrimOp::RecordGet(ka), &[p_st], f_int());
    let vb = prim(&mut b, body, PrimOp::RecordGet(kb), &[p_st], f_int());
    let na = prim(&mut b, body, PrimOp::Add, &[va, p_i], f_int());
    let nb = prim(&mut b, body, PrimOp::Add, &[vb, c1], f_int());
    let bka = atom_c(&mut b, body, ka);
    let bkb = atom_c(&mut b, body, if dup_key { ka } else { kb });
    let nst = prim(
        &mut b,
        body,
        PrimOp::RecordMake,
        &[bka, na, bkb, nb],
        f_rec.clone(),
    );
    b.set_region_results(body, &[cond, ni, nst]).unwrap();
    let (_, outs) = b
        .emit_theta(entry, body, &[z, rec_init], &[f_int(), f_rec], sp())
        .unwrap();
    let ret = if escape_exit {
        outs[1]
    } else {
        let out_a = prim(&mut b, entry, PrimOp::RecordGet(ka), &[outs[1]], f_int());
        if alias_init {
            let orig_a = prim(&mut b, entry, PrimOp::RecordGet(ka), &[rec_init], f_int());
            prim(&mut b, entry, PrimOp::Add, &[out_a, orig_a], f_int())
        } else {
            out_a
        }
    };
    b.emit_return(entry, &[ret], sp()).unwrap();
    b.set_region_results(entry, &[ret]).unwrap();
    b.finish()
}

#[test]
fn unpacks_local_aliased_and_escaping_tuple_and_record_thetas() {
    let mut m1 = build_tuple_theta_module(false, false, false);
    let r1 = unpack_theta_aggregate_state(&mut m1).unwrap();
    assert_eq!(
        (r1.thetas_inspected, r1.slots_unpacked, r1.fields_unpacked),
        (1, 1, 2)
    );
    assert_eq!((r1.projections_folded, r1.aggregates_eliminated), (3, 1));
    let has_tup = |m: &ZirModule| {
        m.nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::TupleMake)))
    };
    assert!(!has_tup(&m1));
    let mut m1e = build_tuple_theta_module(false, false, true);
    let r1e = unpack_theta_aggregate_state(&mut m1e).unwrap();
    assert_eq!((r1e.slots_unpacked, r1e.projections_folded), (1, 2));
    assert_eq!(
        unpack_slots(&mut build_tuple_theta_module(true, false, false)),
        1
    );

    let mut m3 = build_record_theta_module(false, false, false, false);
    let r3 = unpack_theta_aggregate_state(&mut m3).unwrap();
    assert_eq!(
        (
            r3.slots_unpacked,
            r3.fields_unpacked,
            r3.aggregates_eliminated
        ),
        (1, 2, 1)
    );
    assert!(
        !m3.nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::RecordMake)))
    );
    assert_eq!(
        unpack_slots(&mut build_record_theta_module(false, false, false, true)),
        1
    );
    assert_eq!(
        unpack_slots(&mut build_record_theta_module(true, false, false, false)),
        1
    );
}

#[test]
fn unpacks_record_with_chains_on_param_and_record_make_and_syncs_return() {
    let mut interner = Interner::new();
    let (fn_sym, ka, kb, kc) = (
        interner.intern("rw"),
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );
    let f_rec = EdgeFact::typed(ZirType::Record(vec![
        (ka, ZirType::Int),
        (kb, ZirType::Int),
    ]));
    for mode in 0..7_u8 {
        let bad_key = mode == 2 || mode == 3;
        let mut b = ModuleBuilder::new();
        let (_, entry, _) = b.begin_function(fn_sym, &[], false, sp()).unwrap();
        let z = int_c(&mut b, entry, 0);
        let (ka_v, kb_v) = (atom_c(&mut b, entry, ka), atom_c(&mut b, entry, kb));
        let init_r = prim(
            &mut b,
            entry,
            PrimOp::RecordMake,
            &[ka_v, z, kb_v, z],
            f_rec.clone(),
        );
        let (body, bp) = b
            .create_region(RegionKind::ThetaBody, &[ps(f_int()), ps(f_rec.clone())])
            .unwrap();
        let c1 = int_c(&mut b, body, 1);
        let ni = prim(&mut b, body, PrimOp::Add, &[bp[0], c1], f_int());
        let cond = prim(&mut b, body, PrimOp::Lt, &[ni, c1], f_bool());
        let va = prim(&mut b, body, PrimOp::RecordGet(ka), &[bp[1]], f_int());
        let na = prim(&mut b, body, PrimOp::Add, &[va, c1], f_int());
        let base = match mode {
            1 | 3 => {
                let (bka, bkb) = (atom_c(&mut b, body, ka), atom_c(&mut b, body, kb));
                prim(
                    &mut b,
                    body,
                    PrimOp::RecordMake,
                    &[bka, va, bkb, c1],
                    f_rec.clone(),
                )
            }
            4 => init_r,
            5 => bp[0],
            6 => na,
            _ => bp[1],
        };
        let key = if bad_key { kc } else { ka };
        let next_r = prim(
            &mut b,
            body,
            PrimOp::RecordWith(key),
            &[base, na],
            f_rec.clone(),
        );
        b.set_region_results(body, &[cond, ni, next_r]).unwrap();
        b.emit_return(body, &[cond, ni, next_r], sp()).unwrap();
        let (_, outs) = b
            .emit_theta(entry, body, &[z, init_r], &[f_int(), f_rec.clone()], sp())
            .unwrap();
        let out_a = prim(&mut b, entry, PrimOp::RecordGet(ka), &[outs[1]], f_int());
        b.set_region_results(entry, &[out_a]).unwrap();
        assert_eq!(unpack_slots(&mut b.finish()), usize::from(mode <= 1));
    }
}

#[test]
fn skips_escaping_duplicate_key_state_and_load_param_thetas() {
    assert_eq!(
        unpack_slots(&mut build_tuple_theta_module(false, true, false)),
        0
    );
    assert_eq!(
        unpack_slots(&mut build_record_theta_module(false, true, false, false)),
        0
    );
    assert_eq!(
        unpack_slots(&mut build_record_theta_module(false, false, true, false)),
        0
    );

    let mut m_state = build_tuple_theta_module(false, false, false);
    let st_ty = EdgeFact::typed(ZirType::Tuple(vec![ZirType::State(SymId(0)), ZirType::Int]));
    for f in &mut m_state.edge_facts {
        if matches!(f.ty, ZirType::Tuple(_)) {
            *f = st_ty.clone();
        }
    }
    assert_eq!(unpack_slots(&mut m_state), 0);
}

#[test]
fn rejects_invalid_module_and_skips_non_projection_param_use() {
    let mut bad = build_tuple_theta_module(false, false, false);
    bad.regions
        .get_mut(RegionId(0))
        .unwrap()
        .results
        .push(ValueId(9999));
    assert!(unpack_theta_aggregate_state(&mut bad).is_err());

    let mut m = build_tuple_theta_module(false, false, false);
    let target = find_node(&m, |n| {
        n.kind == NodeKind::Prim(PrimOp::TupleGet(0)) && n.region == RegionId(1)
    });
    m.nodes.get_mut(target).unwrap().kind = NodeKind::Prim(PrimOp::Neg);
    assert_eq!(unpack_slots(&mut m), 0);
}

#[test]
fn covers_edge_guards_and_unpacks_pure_scalar_tuples() {
    let mut m_outer = build_tuple_theta_module(false, false, false);
    let theta_nid = find_node(&m_outer, |n| matches!(n.kind, NodeKind::Theta { .. }));
    let init_tup = m_outer.node_inputs(theta_nid).unwrap()[1];
    m_outer.regions.get_mut(RegionId(1)).unwrap().results[2] = init_tup;
    assert_eq!(unpack_slots(&mut m_outer), 0);

    let mut m_unk = build_tuple_theta_module(false, false, false);
    let init_vid = m_unk.node_inputs(theta_nid).unwrap()[1];
    m_unk.edge_facts[init_vid.index()] = EdgeFact::unknown();
    assert_eq!(unpack_slots(&mut m_unk), 0);

    let mut m_two = build_tuple_theta_module(false, false, false);
    let p_st = m_two.regions.get(RegionId(1)).unwrap().params[1];
    let add_nid = find_node(&m_two, |n| {
        n.kind == NodeKind::Prim(PrimOp::Add) && n.region == RegionId(1)
    });
    m_two.value_pool[m_two.nodes.get(add_nid).unwrap().inputs.start as usize] = p_st;
    assert_eq!(unpack_slots(&mut m_two), 0);

    let mut m_res = build_tuple_theta_module(false, false, false);
    let p_st_r = m_res.regions.get(RegionId(1)).unwrap().params[1];
    m_res.regions.get_mut(RegionId(1)).unwrap().results[1] = p_st_r;
    assert_eq!(unpack_slots(&mut m_res), 0);

    for mode in 0..3_u8 {
        let mut m = build_record_theta_module(false, false, false, false);
        let rec_nid = find_node(&m, |n| {
            n.kind == NodeKind::Prim(PrimOp::RecordMake) && n.region == RegionId(1)
        });
        let repl = match mode {
            0 => {
                let c_nid = find_node(&m, |n| {
                    n.region == RegionId(1)
                        && matches!(n.kind, NodeKind::Const(c) if matches!(
                            m.consts.get(c),
                            Some(ConstVal::Int(_))
                        ))
                });
                m.node_outputs(c_nid).unwrap()[0]
            }
            1 => {
                let p_nid = find_node(&m, |n| {
                    n.kind == NodeKind::Prim(PrimOp::Add) && n.region == RegionId(1)
                });
                m.node_outputs(p_nid).unwrap()[0]
            }
            _ => m.regions.get(RegionId(1)).unwrap().params[0],
        };
        m.value_pool[m.nodes.get(rec_nid).unwrap().inputs.start as usize] = repl;
        assert_eq!(unpack_slots(&mut m), 0);
    }

    let mut m_scalar = build_tuple_theta_module(false, false, false);
    let scalar_ty = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    for f in &mut m_scalar.edge_facts {
        if matches!(f.ty, ZirType::Tuple(_)) {
            *f = scalar_ty.clone();
        }
    }
    let rep_s = unpack_theta_aggregate_state(&mut m_scalar).unwrap();
    assert_eq!(
        (
            rep_s.slots_unpacked,
            rep_s.fields_unpacked,
            rep_s.aggregates_eliminated
        ),
        (1, 2, 1)
    );
}

#[test]
fn unchanged_projected_field_backedge_rewrites_to_unpacked_param() {
    let mut m = build_tuple_theta_module(true, false, false);
    let get1_nid = find_node(&m, |n| {
        n.region == RegionId(1) && n.kind == NodeKind::Prim(PrimOp::TupleGet(1))
    });
    let get1_out = m.node_outputs(get1_nid).unwrap()[0];
    let make_nid = find_node(&m, |n| {
        n.region == RegionId(1) && n.kind == NodeKind::Prim(PrimOp::TupleMake)
    });
    m.value_pool[(m.nodes.get(make_nid).unwrap().inputs.start + 1) as usize] = get1_out;
    let rep = unpack_theta_aggregate_state(&mut m).expect("valid ZIR after unpack");
    assert_eq!((rep.slots_unpacked, rep.fields_unpacked), (1, 2));
    let body = m.regions.get(RegionId(1)).unwrap();
    assert_eq!(body.results[3], body.params[2]);
    assert_ne!(body.results[3], get1_out);
}

#[test]
fn theta_licm_guards_oob_proj_shifts_and_hoists_proved_total_ops() {
    let mut interner = Interner::new();
    let (ka, kb) = (interner.intern("a"), interner.intern("b"));
    let dom = |lo, hi| {
        f_int().with_domain(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        )))
    };
    let p_facts = [
        f_int(),
        dom(0, 8),
        dom(-1, 70),
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int])),
        EdgeFact::typed(ZirType::Record(vec![(ka, ZirType::Int)])),
        EdgeFact::typed(ZirType::F64),
    ];
    let specs: Vec<ParamSpec> = p_facts.iter().cloned().map(ps).collect();
    let mut b = ModuleBuilder::new();
    let (_, entry, pv) = b
        .begin_function(interner.intern("licm_ext"), &specs, false, sp())
        .unwrap();
    let (body, bp) = b.create_region(RegionKind::ThetaBody, &specs).unwrap();
    let s_ok = prim(&mut b, body, PrimOp::Shl, &[bp[1], bp[1]], f_int());
    let s_bad = prim(&mut b, body, PrimOp::Shr, &[bp[1], bp[2]], f_int());
    let rc = prim(
        &mut b,
        body,
        PrimOp::RangeContains,
        &[bp[3], bp[1]],
        f_bool(),
    );
    let ci_ok = prim(&mut b, body, PrimOp::CastToInt, &[rc], f_int());
    let ci_bad = prim(&mut b, body, PrimOp::CastToInt, &[bp[6]], f_int());
    let tg_oob = prim(&mut b, body, PrimOp::TupleGet(2), &[bp[4]], f_int());
    let rg_miss = prim(&mut b, body, PrimOp::RecordGet(kb), &[bp[5]], f_int());
    let s1 = prim(&mut b, body, PrimOp::Add, &[s_ok, s_bad], f_int());
    let s2 = prim(&mut b, body, PrimOp::Add, &[ci_ok, ci_bad], f_int());
    let s3 = prim(&mut b, body, PrimOp::Add, &[tg_oob, rg_miss], f_int());
    let s4 = prim(&mut b, body, PrimOp::Add, &[s1, s2], f_int());
    let next0 = prim(&mut b, body, PrimOp::Add, &[s3, s4], f_int());
    let (_, cond) = b
        .emit_const(body, ConstVal::Bool(false), f_bool(), sp())
        .unwrap();
    let res = [cond, next0, bp[1], bp[2], bp[3], bp[4], bp[5], bp[6]];
    b.set_region_results(body, &res).unwrap();
    let (_, outs) = b.emit_theta(entry, body, &pv, &p_facts, sp()).unwrap();
    b.set_region_results(entry, &[outs[0]]).unwrap();
    let mut m = b.finish();
    assert_eq!(
        hoist_pure_theta_invariants(&mut m).unwrap().nodes_hoisted,
        3
    );
}
