use std::error::Error;

use zed_codegen::AtomTable;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, plan_module_rc, verify_rc_balance,
};

use super::{BenchModule, RecordBenchModule, bounded};

pub(super) fn build_pvec_restitute_loop() -> Result<BenchModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("loop_vec"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, k16) = b.emit_const(root, ConstVal::Int(Int::from(16)), bounded(16, 16), sp)?;
    let (_, done) = b.emit_prim(root, PrimOp::Le, &[ps[0], z], bool_f, sp)?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[ps[1]])?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, idx) = b.emit_prim(br_rec, PrimOp::Mod, &[ps[0], k16], bounded(0, 15), sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, set_r) = b.emit_prim(eb, PrimOp::ArraySet, &[ps[1], idx, ps[0]], set_f, sp)?;
    b.set_region_results(eb, &[set_r])?;
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
    b.set_region_results(ha, &[ps[1]])?;
    let (_, xs2) = b.emit_else_handle(
        br_rec,
        eb,
        &[ElseArm {
            atom: oob,
            handler: ha,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, n1) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], o], int_f.clone(), sp)?;
    let (_, tr) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[n1, xs2[0]],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tr[0]])?;

    let (_, g) = b.emit_gamma(
        root,
        done,
        &[],
        &[br_rec, br_base],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(root, &[g[0]])?;

    // Unique-input entry harness: builds 8-element PVec at rc == 1 and runs loop_vec(n, xs).
    let (fid_run, r_run, p_run) = b.begin_function(
        interner.intern("run_vec"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    b.set_entry(fid_run);
    let mut elems = Vec::with_capacity(8);
    for i in 0..8_i64 {
        elems.push(
            b.emit_const(r_run, ConstVal::Int(Int::from(i)), bounded(i, i), sp)?
                .1,
        );
    }
    let (_, init_v) = b.emit_prim(r_run, PrimOp::ArrayMake, &elems, arr_f.clone(), sp)?;
    let (_, out) = b.emit_apply(
        r_run,
        ApplyTarget::Direct(fid),
        &[p_run[0], init_v],
        &[arr_f],
        sp,
    )?;
    b.set_region_results(r_run, &[out[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    assert_eq!(rc.restitute_count(), 1);
    assert_eq!(rc.rc_stats().dups, 0);
    Ok((m, rc, atoms, fid_run, fid))
}

pub(super) fn build_pmap_checked_loop() -> Result<BenchModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let nf = interner.intern("notFound");
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let map_f = EdgeFact::typed(map_t.clone());
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![map_t, ZirType::Atom(Some(nf))]));

    let mut b = ModuleBuilder::new();
    let (fid_u, ru, pu) = b.begin_function(
        interner.intern("update_checked"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, has) = b.emit_prim(ru, PrimOp::MapContains, &[pu[0], pu[1]], bool_f.clone(), sp)?;
    let (br_miss, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_nf) = b.emit_const(br_miss, ConstVal::Atom(nf), nf_f.clone(), sp)?;
    b.set_region_results(br_miss, &[c_nf])?;
    let (br_hit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, m2) = b.emit_prim(
        br_hit,
        PrimOp::MapSet,
        &[pu[0], pu[1], pu[2]],
        map_f.clone(),
        sp,
    )?;
    b.set_region_results(br_hit, &[m2])?;
    let (_, gu) = b.emit_gamma(
        ru,
        has,
        &[],
        &[br_miss, br_hit],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(ru, &[gu[0]])?;

    let (fid, root, ps) = b.begin_function(
        interner.intern("loop_map"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(map_f.clone())],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, k16) = b.emit_const(root, ConstVal::Int(Int::from(16)), bounded(16, 16), sp)?;
    let (_, done) = b.emit_prim(root, PrimOp::Le, &[ps[0], z], bool_f, sp)?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[ps[1]])?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, key) = b.emit_prim(br_rec, PrimOp::Mod, &[ps[0], k16], bounded(0, 15), sp)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, cu) = b.emit_apply(
        eb,
        ApplyTarget::Direct(fid_u),
        &[ps[1], key, ps[0]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(eb, &[cu[0]])?;
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f)])?;
    b.set_region_results(ha, &[ps[1]])?;
    let (_, m_next) = b.emit_else_handle(
        br_rec,
        eb,
        &[ElseArm {
            atom: nf,
            handler: ha,
        }],
        None,
        &[],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    let (_, n1) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], o], int_f.clone(), sp)?;
    let (_, tr) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[n1, m_next[0]],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tr[0]])?;

    let (_, g) = b.emit_gamma(
        root,
        done,
        &[],
        &[br_rec, br_base],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    b.set_region_results(root, &[g[0]])?;

    // Unique-input entry harness: builds 8-entry PMap at rc == 1 and runs loop_map(n, m).
    let (fid_run, r_run, p_run) = b.begin_function(
        interner.intern("run_map"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    b.set_entry(fid_run);
    let mut kvs = Vec::with_capacity(16);
    for i in 0..8_i64 {
        let (_, kv) = b.emit_const(r_run, ConstVal::Int(Int::from(i)), bounded(i, i), sp)?;
        kvs.push(kv);
        kvs.push(kv);
    }
    let (_, init_m) = b.emit_prim(r_run, PrimOp::MapMake, &kvs, map_f.clone(), sp)?;
    let (_, out) = b.emit_apply(
        r_run,
        ApplyTarget::Direct(fid),
        &[p_run[0], init_m],
        &[map_f],
        sp,
    )?;
    b.set_region_results(r_run, &[out[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    assert_eq!(rc.restitute_count(), 1);
    assert_eq!(rc.rc_stats().dups, 0);
    Ok((m, rc, atoms, fid_run, fid))
}

pub(super) fn build_record_nested_loop(
    version2: bool,
) -> Result<RecordBenchModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f_xs = interner.intern("xs");
    let f_cnt = interner.intern("count");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let int_f = bounded(0, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let rec_t = ZirType::Record(vec![(f_cnt, ZirType::Int), (f_xs, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let set_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern(if version2 {
            "loop_rec_v2"
        } else {
            "loop_rec_v1"
        }),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(rec_f.clone())],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, k16) = b.emit_const(root, ConstVal::Int(Int::from(16)), bounded(16, 16), sp)?;
    let (_, done) = b.emit_prim(root, PrimOp::Le, &[ps[0], z], bool_f, sp)?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[ps[1]])?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, idx) = b.emit_prim(br_rec, PrimOp::Mod, &[ps[0], k16], bounded(0, 15), sp)?;
    let (_, cur_c) = b.emit_prim(
        br_rec,
        PrimOp::RecordGet(f_cnt),
        &[ps[1]],
        int_f.clone(),
        sp,
    )?;
    let (_, next_c) = b.emit_prim(br_rec, PrimOp::Add, &[cur_c, o], int_f.clone(), sp)?;

    let xs2 = if version2 {
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, b_xs) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[ps[1]], arr_f.clone(), sp)?;
        let (_, set_r) = b.emit_prim(eb, PrimOp::ArraySet, &[b_xs, idx, ps[0]], set_f, sp)?;
        b.set_region_results(eb, &[set_r])?;
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
        let (_, h_xs) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[ps[1]], arr_f.clone(), sp)?;
        b.set_region_results(ha, &[h_xs])?;
        b.emit_else_handle(
            br_rec,
            eb,
            &[ElseArm {
                atom: oob,
                handler: ha,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?
        .1[0]
    } else {
        let (_, xs) = b.emit_prim(br_rec, PrimOp::RecordGet(f_xs), &[ps[1]], arr_f.clone(), sp)?;
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, set_r) = b.emit_prim(eb, PrimOp::ArraySet, &[xs, idx, ps[0]], set_f, sp)?;
        b.set_region_results(eb, &[set_r])?;
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
        b.set_region_results(ha, &[xs])?;
        b.emit_else_handle(
            br_rec,
            eb,
            &[ElseArm {
                atom: oob,
                handler: ha,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?
        .1[0]
    };

    let (_, s1) = b.emit_prim(
        br_rec,
        PrimOp::RecordWith(f_xs),
        &[ps[1], xs2],
        rec_f.clone(),
        sp,
    )?;
    let (_, s2) = b.emit_prim(
        br_rec,
        PrimOp::RecordWith(f_cnt),
        &[s1, next_c],
        rec_f.clone(),
        sp,
    )?;
    let (_, n1) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], o], int_f.clone(), sp)?;
    let (_, tr) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[n1, s2],
        std::slice::from_ref(&rec_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tr[0]])?;

    let (_, g) = b.emit_gamma(
        root,
        done,
        &[],
        &[br_rec, br_base],
        std::slice::from_ref(&rec_f),
        sp,
    )?;
    b.set_region_results(root, &[g[0]])?;

    // Unique-input entry harness: builds { count: 0, xs: [0..8] } at rc == 1 and runs loop.
    let (fid_run, r_run, p_run) = b.begin_function(
        interner.intern("run_rec"),
        &[ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    b.set_entry(fid_run);
    let mut elems = Vec::with_capacity(8);
    for i in 0..8_i64 {
        elems.push(
            b.emit_const(r_run, ConstVal::Int(Int::from(i)), bounded(i, i), sp)?
                .1,
        );
    }
    let (_, init_xs) = b.emit_prim(r_run, PrimOp::ArrayMake, &elems, arr_f, sp)?;
    let (_, k_c) = b.emit_const(
        r_run,
        ConstVal::Atom(f_cnt),
        EdgeFact::typed(ZirType::Atom(Some(f_cnt))),
        sp,
    )?;
    let (_, k_x) = b.emit_const(
        r_run,
        ConstVal::Atom(f_xs),
        EdgeFact::typed(ZirType::Atom(Some(f_xs))),
        sp,
    )?;
    let (_, z0) = b.emit_const(r_run, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, init_r) = b.emit_prim(
        r_run,
        PrimOp::RecordMake,
        &[k_c, z0, k_x, init_xs],
        rec_f.clone(),
        sp,
    )?;
    let (_, out) = b.emit_apply(
        r_run,
        ApplyTarget::Direct(fid),
        &[p_run[0], init_r],
        &[rec_f],
        sp,
    )?;
    b.set_region_results(r_run, &[out[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    assert_eq!(rc.restitute_count(), 1);
    assert!(rc.dismantle_take_count() >= 1);
    assert_eq!(rc.rc_stats().dups, 0);
    Ok((m, rc, atoms, fid_run, fid, f_xs, f_cnt))
}
