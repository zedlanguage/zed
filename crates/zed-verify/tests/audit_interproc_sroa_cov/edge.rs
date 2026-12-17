use crate::helpers::*;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    InterprocSroaCertError, InterprocSroaEntry, InterprocSroaEntryKind, SroaAggShape,
    build_interproc_sroa_cert, extract_const_scalar_key, extract_shape_from_make,
    verify_interproc_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirModule,
};

#[test]
fn sroa_rejects_invalid_zir_zero_calls_bad_call_args_and_non_proj_escape() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let shape = SroaAggShape::Tuple(2);
    let (before, after, entries, callee) = build_param_sroa_pair(&mut it, &shape, false);
    let good = build_interproc_sroa_cert(&before, &after, &it, entries.clone()).unwrap();

    // Invalid ZIR + OOB ValueId/NodeId cover error-propagation branches in interproc_sroa_check.
    assert_eq!(extract_const_scalar_key(&before, ValueId(999)), None);
    assert_eq!(extract_shape_from_make(&before, zed_zir::NodeId(999)), None);
    let bad_m = ZirModule {
        entry: Some(FuncId(99)),
        ..Default::default()
    };
    assert!(build_interproc_sroa_cert(&bad_m, &after, &it, vec![]).is_err());
    assert!(build_interproc_sroa_cert(&before, &bad_m, &it, vec![]).is_err());
    assert!(verify_interproc_sroa_cert(&bad_m, &after, &it, &good).is_err());
    assert!(verify_interproc_sroa_cert(&before, &bad_m, &it, &good).is_err());

    // Zero call sites for Param and Return entries.
    let mut mb = ModuleBuilder::new();
    let (r_dead, ps_d) = mb
        .create_region(RegionKind::Function, &[ParamSpec::new(unk_f())])
        .unwrap();
    let g_d = mb
        .emit_prim(r_dead, PrimOp::TupleGet(0), &[ps_d[0]], int_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(r_dead, &[g_d]).unwrap();
    let dead_p = mb
        .add_function(it.intern("dead_p"), r_dead, false, sp)
        .unwrap();
    let (r_dr, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let mk_d = emit_shape_make(&mut mb, r_dr, &shape, sp);
    mb.set_region_results(r_dr, &[mk_d]).unwrap();
    let dead_r = mb
        .add_function(it.intern("dead_r"), r_dr, false, sp)
        .unwrap();
    let (r_m, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let c0 = mb
        .emit_const(r_m, ConstVal::Int(Int::from(0)), int_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(r_m, &[c0]).unwrap();
    let mid = mb.add_function(it.intern("main"), r_m, true, sp).unwrap();
    mb.set_entry(mid);
    let m_zero = mb.finish();

    let mut ma = ModuleBuilder::new();
    let (ra_p, psa) = ma
        .create_region(
            RegionKind::Function,
            &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        )
        .unwrap();
    ma.set_region_results(ra_p, &[psa[0]]).unwrap();
    ma.add_function(it.intern("dead_p"), ra_p, false, sp)
        .unwrap();
    let (ra_r, _) = ma.create_region(RegionKind::Function, &[]).unwrap();
    let c1 = ma
        .emit_const(ra_r, ConstVal::Int(Int::from(1)), int_f(), sp)
        .unwrap()
        .1;
    ma.set_region_results(ra_r, &[c1, c1]).unwrap();
    ma.add_function(it.intern("dead_r"), ra_r, false, sp)
        .unwrap();
    let (ra_m, _) = ma.create_region(RegionKind::Function, &[]).unwrap();
    let c2 = ma
        .emit_const(ra_m, ConstVal::Int(Int::from(0)), int_f(), sp)
        .unwrap()
        .1;
    ma.set_region_results(ra_m, &[c2]).unwrap();
    let ma_id = ma.add_function(it.intern("main"), ra_m, true, sp).unwrap();
    ma.set_entry(ma_id);
    let a_zero = ma.finish();

    // Pass BOTH entries together so verify_arities succeeds and verify_param_entries hits calls.is_empty()!
    let e_both = vec![
        InterprocSroaEntry {
            func: dead_p,
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: shape.clone(),
            },
        },
        InterprocSroaEntry {
            func: dead_r,
            kind: InterprocSroaEntryKind::Return {
                result_index: 0,
                shape: shape.clone(),
            },
        },
    ];
    let cb = build_interproc_sroa_cert(&m_zero, &a_zero, &it, e_both).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&m_zero, &a_zero, &it, &cb),
        Err(InterprocSroaCertError::InvalidEntry { .. })
    ));

    // Single uncalled Return-only module hits verify_return_entries calls.is_empty() + bad-return CallSiteMismatch!
    for bad_ret in [false, true] {
        let mut mr = ModuleBuilder::new();
        let (rr, _) = mr.create_region(RegionKind::Function, &[]).unwrap();
        let rv = if bad_ret {
            mr.emit_const(rr, ConstVal::Int(Int::from(5)), int_f(), sp)
                .unwrap()
                .1
        } else {
            emit_shape_make(&mut mr, rr, &shape, sp)
        };
        mr.set_region_results(rr, &[rv]).unwrap();
        let dr = mr.add_function(it.intern("dr"), rr, false, sp).unwrap();
        let (rm, _) = mr.create_region(RegionKind::Function, &[]).unwrap();
        let z = mr
            .emit_const(rm, ConstVal::Int(Int::from(0)), int_f(), sp)
            .unwrap()
            .1;
        mr.set_region_results(rm, &[z]).unwrap();
        let mm = mr.add_function(it.intern("main"), rm, true, sp).unwrap();
        mr.set_entry(mm);
        let mb_r = mr.finish();

        let mut mar = ModuleBuilder::new();
        let (rra, _) = mar.create_region(RegionKind::Function, &[]).unwrap();
        let z1 = mar
            .emit_const(rra, ConstVal::Int(Int::from(1)), int_f(), sp)
            .unwrap()
            .1;
        mar.set_region_results(rra, &[z1, z1]).unwrap();
        mar.add_function(it.intern("dr"), rra, false, sp).unwrap();
        let (rma, _) = mar.create_region(RegionKind::Function, &[]).unwrap();
        let z2 = mar
            .emit_const(rma, ConstVal::Int(Int::from(0)), int_f(), sp)
            .unwrap()
            .1;
        mar.set_region_results(rma, &[z2]).unwrap();
        let mma = mar.add_function(it.intern("main"), rma, true, sp).unwrap();
        mar.set_entry(mma);
        let ma_r = mar.finish();

        let er = vec![InterprocSroaEntry {
            func: dr,
            kind: InterprocSroaEntryKind::Return {
                result_index: 0,
                shape: shape.clone(),
            },
        }];
        let cr = build_interproc_sroa_cert(&mb_r, &ma_r, &it, er).unwrap();
        let res = verify_interproc_sroa_cert(&mb_r, &ma_r, &it, &cr);
        if bad_ret {
            assert!(matches!(
                res,
                Err(InterprocSroaCertError::CallSiteMismatch { .. })
            ));
        } else {
            assert!(matches!(
                res,
                Err(InterprocSroaCertError::InvalidEntry { .. })
            ));
        }
    }

    // Non-matching call arg & non-projection escape & non-matching return value.
    let mut mb2 = ModuleBuilder::new();
    let (rc2, psc2) = mb2
        .create_region(RegionKind::Function, &[ParamSpec::new(unk_f())])
        .unwrap();
    let esc = mb2
        .emit_prim(rc2, PrimOp::ArrayMake, &[psc2[0]], unk_f(), sp)
        .unwrap()
        .1;
    let esc_len = mb2
        .emit_prim(rc2, PrimOp::ArrayLen, &[esc], int_f(), sp)
        .unwrap()
        .1;
    mb2.set_region_results(rc2, &[esc_len]).unwrap();
    let c2_id = mb2
        .add_function(it.intern("callee"), rc2, false, sp)
        .unwrap();
    let (rm2, _) = mb2.create_region(RegionKind::Function, &[]).unwrap();
    let bad_arg = mb2
        .emit_const(rm2, ConstVal::Int(Int::from(7)), int_f(), sp)
        .unwrap()
        .1;
    let o2 = mb2
        .emit_apply(rm2, ApplyTarget::Direct(c2_id), &[bad_arg], &[int_f()], sp)
        .unwrap()
        .1[0];
    mb2.set_region_results(rm2, &[o2]).unwrap();
    let m2_id = mb2.add_function(it.intern("main"), rm2, true, sp).unwrap();
    mb2.set_entry(m2_id);
    let m_bad_esc = mb2.finish();
    let ce = build_interproc_sroa_cert(&m_bad_esc, &after, &it, entries.clone()).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&m_bad_esc, &after, &it, &ce),
        Err(InterprocSroaCertError::LeakedAggregateHandle { .. })
    ));

    // Valid projection in callee but bad call arg in main -> CallSiteMismatch.
    let mut mb3 = ModuleBuilder::new();
    let (rc3, psc3) = mb3
        .create_region(RegionKind::Function, &[ParamSpec::new(unk_f())])
        .unwrap();
    let g3 = mb3
        .emit_prim(rc3, PrimOp::TupleGet(0), &[psc3[0]], int_f(), sp)
        .unwrap()
        .1;
    mb3.set_region_results(rc3, &[g3]).unwrap();
    let c3_id = mb3
        .add_function(it.intern("callee"), rc3, false, sp)
        .unwrap();
    let (rm3, _) = mb3.create_region(RegionKind::Function, &[]).unwrap();
    let bad_arg3 = mb3
        .emit_const(rm3, ConstVal::Int(Int::from(7)), int_f(), sp)
        .unwrap()
        .1;
    let o3 = mb3
        .emit_apply(rm3, ApplyTarget::Direct(c3_id), &[bad_arg3], &[int_f()], sp)
        .unwrap()
        .1[0];
    mb3.set_region_results(rm3, &[o3]).unwrap();
    let m3_id = mb3.add_function(it.intern("main"), rm3, true, sp).unwrap();
    mb3.set_entry(m3_id);
    let m_bad_arg = mb3.finish();
    let ca = build_interproc_sroa_cert(&m_bad_arg, &after, &it, entries).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&m_bad_arg, &after, &it, &ca),
        Err(InterprocSroaCertError::CallSiteMismatch { .. })
    ));
    let _ = callee;
}
