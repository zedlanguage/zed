//! Exhaustive soundness, fail-closed rejection, and coverage tests for
//! `rc_spec_check.rs` and remaining uncovered control-flow branches of
//! `memory_plan_arena_graph.rs`.

#![forbid(unsafe_code)]
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::similar_names,
    clippy::too_many_lines,
    reason = "integration test fixture builders and assertions"
)]

mod arena;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, RcSpecCertError, RcSpecCloneEntry, build_rc_spec_cert, compute_rc_spec_cert_digest,
    verify_rc_spec_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, IntrinsicTag, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, StaticCard, TierVariantEntry, ZirCExport, ZirModule, ZirType,
};

pub(crate) fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
pub(crate) fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
pub(crate) fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
pub(crate) fn unk_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

fn build_rc_spec_pair(
    it: &mut Interner,
    alias_arg_in_main: bool,
) -> (ZirModule, ZirModule, Vec<RcSpecCloneEntry>, FuncId, FuncId) {
    let sp = Span::synthetic();
    let (n_help, n_spec, n_main) = (
        it.intern("helper"),
        it.intern("helper_spec"),
        it.intern("main"),
    );

    let build_one = |with_spec: bool| -> (ZirModule, FuncId, Option<FuncId>) {
        let mut mb = ModuleBuilder::new();
        let (r_h, ps_h) = mb
            .create_region(RegionKind::Function, &[ParamSpec::new(arr_f())])
            .unwrap();
        let hc = mb
            .emit_const(r_h, ConstVal::Int(Int::from(9)), int_f(), sp)
            .unwrap()
            .1;
        let hp = mb
            .emit_prim(r_h, PrimOp::ArrayPush, &[ps_h[0], hc], arr_f(), sp)
            .unwrap()
            .1;
        mb.set_region_results(r_h, &[hp]).unwrap();
        let h_id = mb.add_function(n_help, r_h, false, sp).unwrap();

        let (r_m, _) = mb.create_region(RegionKind::Function, &[]).unwrap();
        let c1 = mb
            .emit_const(r_m, ConstVal::Int(Int::from(1)), int_f(), sp)
            .unwrap()
            .1;
        let c2 = mb
            .emit_const(r_m, ConstVal::Int(Int::from(2)), int_f(), sp)
            .unwrap()
            .1;
        let arr = mb
            .emit_prim(r_m, PrimOp::ArrayMake, &[c1, c2], arr_f(), sp)
            .unwrap()
            .1;
        let target_id = if with_spec { FuncId(2) } else { h_id };
        let res = if alias_arg_in_main {
            let a1 = mb
                .emit_apply(r_m, ApplyTarget::Direct(target_id), &[arr], &[arr_f()], sp)
                .unwrap()
                .1[0];
            let l1 = mb
                .emit_prim(r_m, PrimOp::ArrayLen, &[a1], int_f(), sp)
                .unwrap()
                .1;
            let l2 = mb
                .emit_prim(r_m, PrimOp::ArrayLen, &[arr], int_f(), sp)
                .unwrap()
                .1;
            mb.emit_prim(r_m, PrimOp::Add, &[l1, l2], int_f(), sp)
                .unwrap()
                .1
        } else {
            let a1 = mb
                .emit_apply(r_m, ApplyTarget::Direct(target_id), &[arr], &[arr_f()], sp)
                .unwrap()
                .1[0];
            mb.emit_prim(r_m, PrimOp::ArrayLen, &[a1], int_f(), sp)
                .unwrap()
                .1
        };
        mb.set_region_results(r_m, &[res]).unwrap();
        let m_id = mb.add_function(n_main, r_m, true, sp).unwrap();
        mb.set_entry(m_id);

        let spec_id = if with_spec {
            let (r_s, ps_s) = mb
                .create_region(RegionKind::Function, &[ParamSpec::new(arr_f())])
                .unwrap();
            let sc = mb
                .emit_const(r_s, ConstVal::Int(Int::from(9)), int_f(), sp)
                .unwrap()
                .1;
            let spush = mb
                .emit_prim(r_s, PrimOp::ArrayPush, &[ps_s[0], sc], arr_f(), sp)
                .unwrap()
                .1;
            mb.set_region_results(r_s, &[spush]).unwrap();
            Some(mb.add_function(n_spec, r_s, false, sp).unwrap())
        } else {
            None
        };
        (mb.finish(), h_id, spec_id)
    };

    let (before, h_id, _) = build_one(false);
    let (after, _, spec_opt) = build_one(true);
    let spec_id = spec_opt.expect("spec");
    let clones = vec![RcSpecCloneEntry {
        base_func: h_id,
        spec_func: spec_id,
        param_sig: vec![StaticCard::Unique],
        self_recursive_remapped: false,
    }];
    (before, after, clones, h_id, spec_id)
}

#[test]
fn rc_spec_valid_clone_and_digest_verify() {
    let mut it = Interner::new();
    let (before, after, clones, _, _) = build_rc_spec_pair(&mut it, false);
    let cert = build_rc_spec_cert(&before, &after, &it, clones.clone()).expect("build");
    assert_eq!(
        compute_rc_spec_cert_digest(cert.before_digest, cert.after_digest, &clones),
        cert.cert_digest
    );
    let rep = verify_rc_spec_cert(&before, &after, &it, &cert).expect("verify");
    assert_eq!(rep.clones_verified, 1);
    assert_eq!(rep.grade, Grade::Proved);
}

#[test]
fn rc_spec_rejects_digests_meta_isolations_and_unproved_unique() {
    let mut it = Interner::new();
    let (before, after, clones, base_id, spec_id) = build_rc_spec_pair(&mut it, false);
    let good = build_rc_spec_cert(&before, &after, &it, clones.clone()).expect("build");

    // 1. Digest tampering.
    let mut bad_b = good.clone();
    bad_b.before_digest = Digest::from_bytes([1u8; 32]);
    assert!(matches!(
        verify_rc_spec_cert(&before, &after, &it, &bad_b),
        Err(RcSpecCertError::CertMismatch { .. })
    ));
    let mut bad_a = good.clone();
    bad_a.after_digest = Digest::from_bytes([2u8; 32]);
    assert!(matches!(
        verify_rc_spec_cert(&before, &after, &it, &bad_a),
        Err(RcSpecCertError::CertMismatch { .. })
    ));
    let mut bad_c = good.clone();
    bad_c.cert_digest = Digest::from_bytes([3u8; 32]);
    assert!(matches!(
        verify_rc_spec_cert(&before, &after, &it, &bad_c),
        Err(RcSpecCertError::CertMismatch { .. })
    ));

    // 2. Entry / func-count mismatch.
    let mut after_ent = after.clone();
    after_ent.entry = None;
    let c_ent = build_rc_spec_cert(&before, &after_ent, &it, clones.clone()).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&before, &after_ent, &it, &c_ent),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    // 3. Invalid clone metadata (base OOB, spec OOB, spec < before.len, duplicate spec, exported spec).
    let mut c_base_oob = clones.clone();
    c_base_oob[0].base_func = FuncId(99);
    let cert_bo = build_rc_spec_cert(&before, &after, &it, c_base_oob).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&before, &after, &it, &cert_bo),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    let mut c_spec_oob = clones.clone();
    c_spec_oob[0].spec_func = FuncId(99);
    let cert_so = build_rc_spec_cert(&before, &after, &it, c_spec_oob).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&before, &after, &it, &cert_so),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    let mut c_spec_low = clones.clone();
    c_spec_low[0].spec_func = FuncId(1);
    let cert_sl = build_rc_spec_cert(&before, &after, &it, c_spec_low).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&before, &after, &it, &cert_sl),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    // Forge duplicate spec_func entries on a valid 4-func `after_2` (before has 2 funcs + 2 clones).
    let mut mb2 = ModuleBuilder::new();
    let sp = Span::synthetic();
    for nm in ["helper", "helper_spec", "helper_spec2"] {
        let (r, ps) = mb2
            .create_region(RegionKind::Function, &[ParamSpec::new(arr_f())])
            .unwrap();
        let c = mb2
            .emit_const(r, ConstVal::Int(Int::from(9)), int_f(), sp)
            .unwrap()
            .1;
        let p = mb2
            .emit_prim(r, PrimOp::ArrayPush, &[ps[0], c], arr_f(), sp)
            .unwrap()
            .1;
        mb2.set_region_results(r, &[p]).unwrap();
        mb2.add_function(it.intern(nm), r, false, sp).unwrap();
    }
    let (rm2, _) = mb2.create_region(RegionKind::Function, &[]).unwrap();
    let c0 = mb2
        .emit_const(rm2, ConstVal::Int(Int::from(0)), int_f(), sp)
        .unwrap()
        .1;
    mb2.set_region_results(rm2, &[c0]).unwrap();
    let m2 = mb2.add_function(it.intern("main"), rm2, true, sp).unwrap();
    mb2.set_entry(m2);
    let after_2 = mb2.finish();
    let dup_clones = vec![clones[0].clone(), clones[0].clone()];
    let cert_dup = build_rc_spec_cert(&before, &after_2, &it, dup_clones).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&before, &after_2, &it, &cert_dup),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    let mut after_exp = after.clone();
    after_exp.funcs.get_mut(spec_id).expect("s").exported = true;
    let cert_exp = build_rc_spec_cert(&before, &after_exp, &it, clones.clone()).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&before, &after_exp, &it, &cert_exp),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    // 4. Isolation violations: cryptosafe, memoized, tier_variants, intrinsics, c_exports.
    let mut b_cry = before.clone();
    b_cry.cryptosafe_funcs.push(base_id);
    let c_cry = build_rc_spec_cert(&b_cry, &after, &it, clones.clone()).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&b_cry, &after, &it, &c_cry),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    let mut b_mem = before.clone();
    b_mem.memoized_funcs.push(base_id);
    let c_mem = build_rc_spec_cert(&b_mem, &after, &it, clones.clone()).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&b_mem, &after, &it, &c_mem),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    let mut b_tv = before.clone();
    b_tv.cpu_tiers.push(zed_zir::CpuTierSpec {
        name: "baseline".to_owned(),
        arch: zed_zir::TargetArch::X86_64,
        req_mask: 0,
        vector_width_bits: 128,
        ct_dit_active: false,
    });
    b_tv.tier_variants.push(TierVariantEntry {
        base_func: base_id,
        variant_func: FuncId(1),
        tier_idx: 0,
    });
    let c_tv = build_rc_spec_cert(&b_tv, &after, &it, clones.clone()).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&b_tv, &after, &it, &c_tv),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    let mut b_in = before.clone();
    b_in.intrinsics.push(IntrinsicTag {
        func: base_id,
        id: zed_zir::IntrinsicId::BitPopcount,
    });
    let c_in = build_rc_spec_cert(&b_in, &after, &it, clones.clone()).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&b_in, &after, &it, &c_in),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    // Regression for Soundness Bug #2: c_exports isolation.
    let mut a_cexp = after.clone();
    a_cexp.c_exports.push(ZirCExport {
        func: spec_id,
        c_symbol: "c_spec".to_owned(),
        zed_name: "helper_spec".to_owned(),
        arena_mode: false,
    });
    let c_cexp = build_rc_spec_cert(&before, &a_cexp, &it, clones.clone()).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&before, &a_cexp, &it, &c_cexp),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    // 5. Mutated original function signature metadata rejected.
    let mut a_mut = after.clone();
    a_mut.funcs.get_mut(base_id).expect("b").exported = true;
    let c_mut = build_rc_spec_cert(&before, &a_mut, &it, clones.clone()).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&before, &a_mut, &it, &c_mut),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    // 6. Unproved StaticCard::Unique parameter when caller aliases argument.
    let (b_al, a_al, cl_al, _, _) = build_rc_spec_pair(&mut it, true);
    let c_al = build_rc_spec_cert(&b_al, &a_al, &it, cl_al).expect("b");
    assert!(matches!(
        verify_rc_spec_cert(&b_al, &a_al, &it, &c_al),
        Err(RcSpecCertError::UnprovedUniqueParam { .. })
    ));

    // 7. Invalid ZIR + mismatched param_sig length fail closed.
    let bad_m = ZirModule {
        entry: Some(FuncId(99)),
        ..Default::default()
    };
    assert!(build_rc_spec_cert(&bad_m, &after, &it, vec![]).is_err());
    assert!(build_rc_spec_cert(&before, &bad_m, &it, vec![]).is_err());
    assert!(verify_rc_spec_cert(&bad_m, &after, &it, &good).is_err());
    assert!(verify_rc_spec_cert(&before, &bad_m, &it, &good).is_err());
    let mut c_psig = clones.clone();
    c_psig[0].param_sig.push(StaticCard::Unique);
    let cert_psig = build_rc_spec_cert(&before, &after, &it, c_psig).expect("b");
    assert!(verify_rc_spec_cert(&before, &after, &it, &cert_psig).is_err());
}
