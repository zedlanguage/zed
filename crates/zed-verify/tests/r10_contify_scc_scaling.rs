//! Hardware-PMU `1x -> 8x` scaling benchmark for `verify_contify_scc_cert`
//! including `verify_module_preservation` across `N` non-SCC helper functions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::contify_scc_check::{
    ContifySccCert, ContifySccGroupCert, ContifySccKind, compute_contify_scc_cert_digest,
    verify_contify_scc_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirModule, ZirType,
    alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;
type Fixture = (ZirModule, ZirModule, ContifySccCert, Interner);

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

/// Builds a valid `(before, after, cert, interner)` with 1 mutual-SCC pair plus `n` non-SCC helpers.
fn build_fixture(n: usize) -> Result<Fixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f0_s = interner.intern("even");
    let f1_s = interner.intern("odd");
    let x_s = interner.intern("x");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];

    let mut helper_syms = Vec::with_capacity(n);
    for i in 0..n {
        helper_syms.push(interner.intern(&format!("h_{i}")));
    }

    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(f0_s, &ps, true, sp())?;
    let (f1, r1, p1) = b.begin_function(f1_s, &ps, true, sp())?;
    for &hs in &helper_syms {
        let (_, rh, ph) = b.begin_function(hs, &ps, true, sp())?;
        b.set_region_results(rh, &[ph[0]])?;
    }
    b.set_entry(f0);
    let (_, cond) = b.emit_const(r0, ConstVal::Bool(true), f_bool(), sp())?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(br0, &[c0])?;
    let (br1, br1_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, call1) = b.emit_apply(br1, ApplyTarget::Direct(f1), &[br1_ps[0]], &[f_int()], sp())?;
    b.set_region_results(br1, &call1)?;
    let (_, g_out) = b.emit_gamma(r0, cond, &[p0[0]], &[br0, br1], &[f_int()], sp())?;
    b.set_region_results(r0, &g_out)?;
    let (_, call0) = b.emit_apply(r1, ApplyTarget::Direct(f0), &[p1[0]], &[f_int()], sp())?;
    b.set_region_results(r1, &call0)?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(f0_s, &ps, true, sp())?;
    let (af1, ar1, ap1) = a.begin_function(f1_s, &ps, true, sp())?;
    for &hs in &helper_syms {
        let (_, rh, ph) = a.begin_function(hs, &ps, true, sp())?;
        a.set_region_results(rh, &[ph[0]])?;
    }
    a.set_entry(af0);
    let (tb, tb_ps) = a.create_region(RegionKind::ThetaBody, &p_anon)?;
    let (_, stop) = a.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    a.set_region_results(tb, &[stop, tb_ps[0]])?;
    let (_, th_out) = a.emit_theta(ar0, tb, &[ap0[0]], &[f_int()], sp())?;
    a.set_region_results(ar0, &th_out)?;
    a.set_region_results(ar1, &[ap1[0]])?;
    let after = a.finish();

    let grp = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: af0,
        fused_func: af0,
        members: vec![af0, af1],
        shared_slot_count: 1,
        result_count: 1,
    };
    let bd = alpha_hash_module(&before, &interner)?;
    let ad = alpha_hash_module(&after, &interner)?;
    let cd = compute_contify_scc_cert_digest(bd, ad, std::slice::from_ref(&grp));
    let cert = ContifySccCert {
        before_digest: bd,
        after_digest: ad,
        groups: vec![grp],
        cert_digest: cd,
    };
    Ok((before, after, cert, interner))
}

#[test]
fn contify_scc_verify_scales_linearly_1x_to_8x() -> Res {
    let rep = check_scaling(
        "verify_contify_scc_cert_with_preservation",
        64,
        512,
        |n| build_fixture(n).ok(),
        |opt| {
            if let Some(f) = opt {
                let r = verify_contify_scc_cert(&f.0, &f.1, &f.2, &f.3);
                black_box(r.is_ok())
            } else {
                false
            }
        },
    )?;

    eprintln!(
        "[r10_contify_scc_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes_ratio {br:.2}x > {PREFERRED_RATIO:.2}x"
        );
    }

    // Negative control: tampered `entry` fails cleanly.
    let small = build_fixture(32)?;
    let mut bad = small.1.clone();
    bad.entry = None;
    let ad = alpha_hash_module(&bad, &small.3)?;
    let cd = compute_contify_scc_cert_digest(small.2.before_digest, ad, &small.2.groups);
    let bad_cert = ContifySccCert {
        after_digest: ad,
        cert_digest: cd,
        ..small.2
    };
    assert!(verify_contify_scc_cert(&small.0, &bad, &bad_cert, &small.3).is_err());
    Ok(())
}
