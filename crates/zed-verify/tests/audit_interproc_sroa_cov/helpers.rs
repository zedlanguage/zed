//! Shared ZIR builders for interproc SROA coverage tests.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{InterprocSroaEntry, InterprocSroaEntryKind, SroaAggShape, SroaMapKey};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

pub(crate) fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
pub(crate) fn unk_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
pub(crate) fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
pub(crate) fn atom_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(None))
}
pub(crate) fn str_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}

pub(crate) fn emit_map_key(
    mb: &mut ModuleBuilder,
    rid: RegionId,
    k: &SroaMapKey,
    sp: Span,
) -> ValueId {
    match k {
        SroaMapKey::Int(v) => mb.emit_const(rid, ConstVal::Int(Int::from(*v)), int_f(), sp),
        SroaMapKey::Bool(b) => mb.emit_const(rid, ConstVal::Bool(*b), bool_f(), sp),
        SroaMapKey::Atom(s) => mb.emit_const(rid, ConstVal::Atom(*s), atom_f(), sp),
        SroaMapKey::Str(s) => mb.emit_const(rid, ConstVal::Str(s.clone()), str_f(), sp),
    }
    .expect("const")
    .1
}

pub(crate) fn emit_shape_make(
    mb: &mut ModuleBuilder,
    rid: RegionId,
    shape: &SroaAggShape,
    sp: Span,
) -> ValueId {
    match shape {
        SroaAggShape::Record(fields) => {
            let mut ins = Vec::with_capacity(fields.len() * 2);
            for (i, &sym) in fields.iter().enumerate() {
                ins.push(
                    mb.emit_const(rid, ConstVal::Atom(sym), atom_f(), sp)
                        .unwrap()
                        .1,
                );
                ins.push(
                    mb.emit_const(rid, ConstVal::Int(Int::from(i as i64)), int_f(), sp)
                        .unwrap()
                        .1,
                );
            }
            mb.emit_prim(rid, PrimOp::RecordMake, &ins, unk_f(), sp)
                .unwrap()
                .1
        }
        SroaAggShape::Tuple(arity) => {
            let ins: Vec<ValueId> = (0..*arity)
                .map(|i| {
                    mb.emit_const(rid, ConstVal::Int(Int::from(i as i64)), int_f(), sp)
                        .unwrap()
                        .1
                })
                .collect();
            mb.emit_prim(rid, PrimOp::TupleMake, &ins, unk_f(), sp)
                .unwrap()
                .1
        }
        SroaAggShape::Map(keys) => {
            let mut ins = Vec::with_capacity(keys.len() * 2);
            for (i, k) in keys.iter().enumerate() {
                ins.push(emit_map_key(mb, rid, k, sp));
                ins.push(
                    mb.emit_const(rid, ConstVal::Int(Int::from(i as i64)), int_f(), sp)
                        .unwrap()
                        .1,
                );
            }
            mb.emit_prim(rid, PrimOp::MapMake, &ins, unk_f(), sp)
                .unwrap()
                .1
        }
    }
}

pub(crate) fn emit_shape_get(
    mb: &mut ModuleBuilder,
    rid: RegionId,
    agg: ValueId,
    shape: &SroaAggShape,
    sp: Span,
) -> ValueId {
    match shape {
        SroaAggShape::Record(fs) => {
            mb.emit_prim(rid, PrimOp::RecordGet(fs[0]), &[agg], int_f(), sp)
                .unwrap()
                .1
        }
        SroaAggShape::Tuple(_) => {
            mb.emit_prim(rid, PrimOp::TupleGet(0), &[agg], int_f(), sp)
                .unwrap()
                .1
        }
        SroaAggShape::Map(ks) => {
            let kv = emit_map_key(mb, rid, &ks[0], sp);
            mb.emit_prim(rid, PrimOp::MapGet, &[agg, kv], int_f(), sp)
                .unwrap()
                .1
        }
    }
}

pub(crate) fn build_param_sroa_pair(
    it: &mut Interner,
    shape: &SroaAggShape,
    wrap_in_gamma_load_param: bool,
) -> (ZirModule, ZirModule, Vec<InterprocSroaEntry>, FuncId) {
    let sp = Span::synthetic();
    let (f_callee, f_main) = (it.intern("callee"), it.intern("main"));

    let mut mb = ModuleBuilder::new();
    let (r_cal, ps_cal) = mb
        .create_region(RegionKind::Function, &[ParamSpec::new(unk_f())])
        .unwrap();
    let proj = emit_shape_get(&mut mb, r_cal, ps_cal[0], shape, sp);
    let cal_res = if wrap_in_gamma_load_param {
        let _ = proj;
        mb.emit_load_param(r_cal, 0, unk_f(), sp).unwrap().1
    } else {
        proj
    };
    mb.set_region_results(r_cal, &[cal_res]).unwrap();
    let callee_fid = mb.add_function(f_callee, r_cal, false, sp).unwrap();

    let (r_main, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let agg_v = emit_shape_make(&mut mb, r_main, shape, sp);
    let call_out = mb
        .emit_apply(
            r_main,
            ApplyTarget::Direct(callee_fid),
            &[agg_v],
            &[int_f()],
            sp,
        )
        .unwrap()
        .1[0];
    mb.set_region_results(r_main, &[call_out]).unwrap();
    let main_fid = mb.add_function(f_main, r_main, true, sp).unwrap();
    mb.set_entry(main_fid);
    let before = mb.finish();

    let k = shape.field_count();
    let mut ma = ModuleBuilder::new();
    let pspecs = vec![ParamSpec::new(int_f()); k];
    let (r_cal_a, ps_a) = ma.create_region(RegionKind::Function, &pspecs).unwrap();
    ma.set_region_results(r_cal_a, &[ps_a[0]]).unwrap();
    let callee_a = ma.add_function(f_callee, r_cal_a, false, sp).unwrap();

    let (r_main_a, _) = ma.create_region(RegionKind::Function, &[]).unwrap();
    let args: Vec<ValueId> = (0..k)
        .map(|i| {
            ma.emit_const(r_main_a, ConstVal::Int(Int::from(i as i64)), int_f(), sp)
                .unwrap()
                .1
        })
        .collect();
    let out_a = ma
        .emit_apply(
            r_main_a,
            ApplyTarget::Direct(callee_a),
            &args,
            &[int_f()],
            sp,
        )
        .unwrap()
        .1[0];
    ma.set_region_results(r_main_a, &[out_a]).unwrap();
    let main_a = ma.add_function(f_main, r_main_a, true, sp).unwrap();
    ma.set_entry(main_a);
    let after = ma.finish();

    let entries = vec![InterprocSroaEntry {
        func: callee_fid,
        kind: InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: shape.clone(),
        },
    }];
    (before, after, entries, callee_fid)
}

pub(crate) fn build_return_to_param_pair(
    it: &mut Interner,
    shape: &SroaAggShape,
) -> (
    ZirModule,
    ZirModule,
    Vec<InterprocSroaEntry>,
    FuncId,
    FuncId,
) {
    let sp = Span::synthetic();
    let (n_prod, n_cons, n_main) = (it.intern("prod"), it.intern("cons"), it.intern("main"));

    let mut mb = ModuleBuilder::new();
    let (r_prod, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let mk = emit_shape_make(&mut mb, r_prod, shape, sp);
    mb.set_region_results(r_prod, &[mk]).unwrap();
    let prod_id = mb.add_function(n_prod, r_prod, false, sp).unwrap();

    let (r_cons, c_ps) = mb
        .create_region(RegionKind::Function, &[ParamSpec::new(unk_f())])
        .unwrap();
    let g0 = emit_shape_get(&mut mb, r_cons, c_ps[0], shape, sp);
    mb.set_region_results(r_cons, &[g0]).unwrap();
    let cons_id = mb.add_function(n_cons, r_cons, false, sp).unwrap();

    let (r_main, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let p_out = mb
        .emit_apply(r_main, ApplyTarget::Direct(prod_id), &[], &[unk_f()], sp)
        .unwrap()
        .1[0];
    let c_out = mb
        .emit_apply(
            r_main,
            ApplyTarget::Direct(cons_id),
            &[p_out],
            &[int_f()],
            sp,
        )
        .unwrap()
        .1[0];
    mb.set_region_results(r_main, &[c_out]).unwrap();
    let main_id = mb.add_function(n_main, r_main, true, sp).unwrap();
    mb.set_entry(main_id);
    let before = mb.finish();

    let k = shape.field_count();
    let mut ma = ModuleBuilder::new();
    let (r_pa, _) = ma.create_region(RegionKind::Function, &[]).unwrap();
    let p_res: Vec<ValueId> = (0..k)
        .map(|i| {
            ma.emit_const(r_pa, ConstVal::Int(Int::from(i as i64)), int_f(), sp)
                .unwrap()
                .1
        })
        .collect();
    ma.set_region_results(r_pa, &p_res).unwrap();
    let prod_a = ma.add_function(n_prod, r_pa, false, sp).unwrap();

    let (r_ca, ca_ps) = ma
        .create_region(RegionKind::Function, &vec![ParamSpec::new(int_f()); k])
        .unwrap();
    ma.set_region_results(r_ca, &[ca_ps[0]]).unwrap();
    let cons_a = ma.add_function(n_cons, r_ca, false, sp).unwrap();

    let (r_ma, _) = ma.create_region(RegionKind::Function, &[]).unwrap();
    let pa_outs = ma
        .emit_apply(
            r_ma,
            ApplyTarget::Direct(prod_a),
            &[],
            &vec![int_f(); k],
            sp,
        )
        .unwrap()
        .1;
    let ca_out = ma
        .emit_apply(r_ma, ApplyTarget::Direct(cons_a), &pa_outs, &[int_f()], sp)
        .unwrap()
        .1[0];
    ma.set_region_results(r_ma, &[ca_out]).unwrap();
    let main_a = ma.add_function(n_main, r_ma, true, sp).unwrap();
    ma.set_entry(main_a);
    let after = ma.finish();

    let entries = vec![
        InterprocSroaEntry {
            func: prod_id,
            kind: InterprocSroaEntryKind::Return {
                result_index: 0,
                shape: shape.clone(),
            },
        },
        InterprocSroaEntry {
            func: cons_id,
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: shape.clone(),
            },
        },
    ];
    (before, after, entries, prod_id, cons_id)
}
