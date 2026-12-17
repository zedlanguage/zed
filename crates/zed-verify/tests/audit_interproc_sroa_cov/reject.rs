use crate::helpers::*;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    InterprocSroaCertError, InterprocSroaEntry, InterprocSroaEntryKind, SroaAggShape,
    build_interproc_sroa_cert, compute_interproc_sroa_cert_digest, verify_interproc_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, ElseArm, FuncId, IntrinsicTag, ModuleBuilder, ParamSpec, RegionKind,
    TierVariantEntry, ZirCExport,
};

#[test]
fn sroa_rejects_all_fail_closed_forgeries_and_isolations() {
    let mut it = Interner::new();
    let shape = SroaAggShape::Tuple(2);
    let (before, after, entries, callee) = build_param_sroa_pair(&mut it, &shape, false);
    let good = build_interproc_sroa_cert(&before, &after, &it, entries.clone()).expect("build");

    let mut bad_b = good.clone();
    bad_b.before_digest = Digest::from_bytes([1u8; 32]);
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &it, &bad_b),
        Err(InterprocSroaCertError::CertMismatch { .. })
    ));
    let mut bad_a = good.clone();
    bad_a.after_digest = Digest::from_bytes([2u8; 32]);
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &it, &bad_a),
        Err(InterprocSroaCertError::CertMismatch { .. })
    ));
    let mut bad_c = good.clone();
    bad_c.cert_digest = Digest::from_bytes([3u8; 32]);
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &it, &bad_c),
        Err(InterprocSroaCertError::CertMismatch { .. })
    ));

    let mut after_ent = after.clone();
    after_ent.entry = None;
    let c_ent = build_interproc_sroa_cert(&before, &after_ent, &it, entries.clone()).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after_ent, &it, &c_ent),
        Err(InterprocSroaCertError::CertMismatch { .. })
    ));

    for bad_entries in [
        vec![InterprocSroaEntry {
            func: FuncId(99),
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: shape.clone(),
            },
        }],
        vec![entries[0].clone(), entries[0].clone()],
        vec![InterprocSroaEntry {
            func: callee,
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: SroaAggShape::Tuple(0),
            },
        }],
        vec![InterprocSroaEntry {
            func: callee,
            kind: InterprocSroaEntryKind::Param {
                param_index: 5,
                shape: shape.clone(),
            },
        }],
        vec![InterprocSroaEntry {
            func: callee,
            kind: InterprocSroaEntryKind::Return {
                result_index: 5,
                shape: shape.clone(),
            },
        }],
    ] {
        let cert = build_interproc_sroa_cert(&before, &after, &it, bad_entries).unwrap();
        assert!(matches!(
            verify_interproc_sroa_cert(&before, &after, &it, &cert),
            Err(InterprocSroaCertError::InvalidEntry { .. })
        ));
    }

    let mut b_cry = before.clone();
    b_cry.cryptosafe_funcs.push(callee);
    let c_cry = build_interproc_sroa_cert(&b_cry, &after, &it, entries.clone()).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&b_cry, &after, &it, &c_cry),
        Err(InterprocSroaCertError::IsolationViolation { .. })
    ));

    let mut b_tier = before.clone();
    b_tier.cpu_tiers.push(zed_zir::CpuTierSpec {
        name: "baseline".to_owned(),
        arch: zed_zir::TargetArch::X86_64,
        req_mask: 0,
        vector_width_bits: 128,
        ct_dit_active: false,
    });
    b_tier.tier_variants.push(TierVariantEntry {
        base_func: callee,
        variant_func: FuncId(1),
        tier_idx: 0,
    });
    let c_tier = build_interproc_sroa_cert(&b_tier, &after, &it, entries.clone()).unwrap();
    let r_tier = verify_interproc_sroa_cert(&b_tier, &after, &it, &c_tier);
    assert!(
        matches!(
            r_tier,
            Err(InterprocSroaCertError::IsolationViolation { .. })
        ),
        "got {r_tier:?}"
    );

    let mut b_intr = before.clone();
    b_intr.intrinsics.push(IntrinsicTag {
        func: callee,
        id: zed_zir::IntrinsicId::BitPopcount,
    });
    b_intr.c_exports.push(ZirCExport {
        func: callee,
        c_symbol: "c_sym".to_owned(),
        zed_name: "callee".to_owned(),
        arena_mode: false,
    });
    let c_intr = build_interproc_sroa_cert(&b_intr, &after, &it, entries.clone()).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&b_intr, &after, &it, &c_intr),
        Err(InterprocSroaCertError::IsolationViolation { .. })
    ));

    let c_ar = build_interproc_sroa_cert(&before, &before, &it, entries.clone()).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &before, &it, &c_ar),
        Err(InterprocSroaCertError::ArityMismatch {
            context: "params",
            ..
        })
    ));

    assert_eq!(
        compute_interproc_sroa_cert_digest(good.before_digest, good.after_digest, &entries, &it),
        good.cert_digest
    );
}

#[test]
fn sroa_rejects_escapes_mismatched_call_sites_and_walks_all_child_regions() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let (n_cal, n_main) = (it.intern("callee"), it.intern("main"));
    let shape = SroaAggShape::Tuple(2);

    let mut mb = ModuleBuilder::new();
    let (r_cal, ps_cal) = mb
        .create_region(RegionKind::Function, &[ParamSpec::new(unk_f())])
        .unwrap();
    let c0 = mb
        .emit_const(r_cal, ConstVal::Int(Int::from(0)), int_f(), sp)
        .unwrap()
        .1;

    let (th_body, th_ps) = mb
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f())])
        .unwrap();
    let th_cond = mb
        .emit_const(th_body, ConstVal::Bool(false), bool_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(th_body, &[th_cond, th_ps[0]])
        .unwrap();
    let _ = mb
        .emit_theta(r_cal, th_body, &[c0], &[int_f()], sp)
        .unwrap();

    let (lam_body, _) = mb.create_region(RegionKind::Lambda, &[]).unwrap();
    let lam_c = mb
        .emit_const(lam_body, ConstVal::Int(Int::from(1)), int_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(lam_body, &[lam_c]).unwrap();
    let _ = mb
        .emit_lambda(r_cal, lam_body, 0, 1, &[], unk_f(), sp)
        .unwrap();

    let (eh_body, _) = mb.create_region(RegionKind::ElseBody, &[]).unwrap();
    let eh_c = mb
        .emit_const(eh_body, ConstVal::Int(Int::from(2)), int_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(eh_body, &[eh_c]).unwrap();
    let (eh_arm, _) = mb
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(unk_f())])
        .unwrap();
    let eh_ac = mb
        .emit_const(eh_arm, ConstVal::Int(Int::from(3)), int_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(eh_arm, &[eh_ac]).unwrap();
    let (eh_def, _) = mb
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(unk_f())])
        .unwrap();
    let eh_dc = mb
        .emit_const(eh_def, ConstVal::Int(Int::from(4)), int_f(), sp)
        .unwrap()
        .1;
    mb.set_region_results(eh_def, &[eh_dc]).unwrap();
    let _ = mb
        .emit_else_handle(
            r_cal,
            eh_body,
            &[ElseArm {
                atom: it.intern("err"),
                handler: eh_arm,
            }],
            Some(eh_def),
            &[],
            &[int_f()],
            sp,
        )
        .unwrap();

    mb.set_region_results(r_cal, &[ps_cal[0]]).unwrap();
    let cal_id = mb.add_function(n_cal, r_cal, false, sp).unwrap();

    let (r_main, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
    let mk = emit_shape_make(&mut mb, r_main, &shape, sp);
    let call_o = mb
        .emit_apply(r_main, ApplyTarget::Direct(cal_id), &[mk], &[unk_f()], sp)
        .unwrap()
        .1[0];
    mb.set_region_results(r_main, &[call_o]).unwrap();
    let main_id = mb.add_function(n_main, r_main, true, sp).unwrap();
    mb.set_entry(main_id);
    let before = mb.finish();

    let (_, after, _, _) = build_param_sroa_pair(&mut it, &shape, false);
    let entries = vec![InterprocSroaEntry {
        func: cal_id,
        kind: InterprocSroaEntryKind::Param {
            param_index: 0,
            shape: shape.clone(),
        },
    }];
    let cert = build_interproc_sroa_cert(&before, &after, &it, entries).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&before, &after, &it, &cert),
        Err(InterprocSroaCertError::LeakedAggregateHandle { .. })
    ));

    let (b_ret, a_ret, r_entries, prod_id, _) = build_return_to_param_pair(&mut it, &shape);
    let c_ret_ar =
        build_interproc_sroa_cert(&b_ret, &b_ret, &it, vec![r_entries[0].clone()]).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&b_ret, &b_ret, &it, &c_ret_ar),
        Err(InterprocSroaCertError::ArityMismatch {
            context: "results",
            ..
        })
    ));

    let bad_shape_entry = vec![InterprocSroaEntry {
        func: prod_id,
        kind: InterprocSroaEntryKind::Return {
            result_index: 0,
            shape: SroaAggShape::Tuple(3),
        },
    }];
    let c_bs = build_interproc_sroa_cert(&b_ret, &a_ret, &it, bad_shape_entry).unwrap();
    assert!(matches!(
        verify_interproc_sroa_cert(&b_ret, &a_ret, &it, &c_bs),
        Err(InterprocSroaCertError::ArityMismatch { .. })
    ));
}
