//! End-to-end UMP-1B + UMP-2 4-way differential parity, `< 1 MB` stripped AOT ELF,
//! poisoned-heap `rc == 1` oracle, and fail-closed middle-end tamper tests.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::middle_end::MiddleEndReport;
use zed_driver::middle_end::ump_rc_spec_pass::{
    certify_ump_memory_plan, finalize_rc_spec_candidate, run_ump_rc_spec_pass_with,
    verify_ump_memory_plan_cert,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, RcSpecError, RcSpecResult, specialize_rc_ownership};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_ump_e2e_{label}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const UMP_E2E_SOURCE: &str = r#"
/// Mixed-caller helper: called with BOTH unique fresh arrays and shared arrays.
push_twice(xs: [int], v: int) -> [int] {
  a = xs.push(v);
  a.push(v + 1)
}

/// Unique-only mutation loop + shared snapshot CoW verification + map/record updates.
main() -> int {
  u0 = [10, 20, 30];
  u1 = push_twice(u0, 40);
  u2 = u1.set(0, 99) else #outOfBounds -> u1;

  shared = [1, 2, 3];
  s1 = push_twice(shared, 7);
  s2 = push_twice(shared, 9);
  snap_sum = shared[0] + shared[1] + shared[2];

  m0 = { 1 -> 10, 2 -> 20 };
  m1 = m0.set(3, 30);
  m2 = m1.set(2, 25);
  mv = m2[2];

  r0 = { .x = 5; .y = 12; };
  r1 = r0 with { x = 15 };

  u2_0 = u2[0] else #outOfBounds -> 0;
  u2_0 + s1.len + s2.len + snap_sum + mv + r1.x + r1.y
}
"#;

#[test]
fn ump_end_to_end_four_way_parity_stripped_elf_under_1mb_and_zero_leaks() -> TestRes {
    let rep = verify_differential_with_mode(
        "ump_e2e_4way",
        UMP_E2E_SOURCE,
        &OracleConfig::default(),
        DotAssign,
    )?;
    // u2_0(99) + s1.len(5) + s2.len(5) + snap_sum(6) + mv(25) + r1.x(15) + r1.y(12) = 167
    let expected = "int:167";
    assert_eq!(rep.kernel_canonical, expected, "kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "pre-PE JIT mismatch");
    assert_eq!(rep.jit_post_pe_canonical, expected, "post-PE JIT mismatch");
    assert_eq!(rep.aot_canonical, expected, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        "ump_e2e_elf",
        UMP_E2E_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let guard = TempDirGuard::new("elf")?;
    let elf_path = guard.0.join("ump_e2e_bin");
    let mut bcfg = BuildConfig::new(elf_path.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0);
    eprintln!(
        "[ump_e2e] canonical={} stripped_elf={} B ump_clones={:?} live_objects=0",
        rep.aot_canonical,
        audit.total_bytes,
        unit.middle_end.as_ref().map(|m| m.ump_rc_clones_emitted)
    );
    Ok(())
}

fn build_mixed_caller_zir() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_h = it.intern("h");
    let f_m = it.intern("m");
    let i64_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(1000)),
    ));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut mb = ModuleBuilder::new();
    let (hf, hr, hps) = mb.begin_function(
        f_h,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(i64_f.clone())],
        false,
        sp,
    )?;
    let (_, hp) = mb.emit_prim(hr, PrimOp::ArrayPush, &[hps[0], hps[1]], arr_f.clone(), sp)?;
    mb.set_region_results(hr, &[hp])?;

    let (mf, mr, mps) = mb.begin_function(f_m, &[ParamSpec::new(arr_f.clone())], true, sp)?;
    mb.set_entry(mf);
    let (_, k) = mb.emit_const(mr, ConstVal::Int(Int::from(9)), i64_f.clone(), sp)?;
    let (_, fresh) = mb.emit_prim(mr, PrimOp::ArrayMake, &[k], arr_f.clone(), sp)?;
    let (_, o1) = mb.emit_apply(
        mr,
        ApplyTarget::Direct(hf),
        &[fresh, k],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, o2) = mb.emit_apply(
        mr,
        ApplyTarget::Direct(hf),
        &[mps[0], k],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, l1) = mb.emit_prim(mr, PrimOp::ArrayLen, &[o1[0]], i64_f.clone(), sp)?;
    let (_, l2) = mb.emit_prim(mr, PrimOp::ArrayLen, &[o2[0]], i64_f.clone(), sp)?;
    let (_, sum) = mb.emit_prim(mr, PrimOp::Add, &[l1, l2], i64_f, sp)?;
    mb.set_region_results(mr, &[sum])?;
    Ok((mb.finish(), it))
}

fn tampered_rc_spec(
    m: &ZirModule,
    it: &Interner,
    cfg: &RcSpecConfig,
) -> Result<RcSpecResult, RcSpecError> {
    let mut res = specialize_rc_ownership(m, it, cfg)?;
    // Tamper the certificate digest -> tiny-TCB verifier MUST fail closed!
    let mut b = *res.cert.cert_digest.as_bytes();
    b[0] ^= 0xFF;
    res.cert.cert_digest = zed_hash::Digest::from_bytes(b);
    Ok(res)
}

fn failing_rc_spec(
    _m: &ZirModule,
    _it: &Interner,
    _cfg: &RcSpecConfig,
) -> Result<RcSpecResult, RcSpecError> {
    Err(RcSpecError::InvalidZir(zed_zir::ZirError::EmptyGraph))
}

#[test]
fn ump_rc_spec_pass_certifies_and_rejects_tampered_clones_and_respects_isolation() -> TestRes {
    let (mut m, it) = build_mixed_caller_zir()?;
    let mut rc = plan_module_rc(&m)?;
    let mut rep = MiddleEndReport::default();

    // 1. Isolation: @fuel (!allow_rec_transform) skips cleanly.
    assert!(!run_ump_rc_spec_pass_with(
        &mut m,
        &mut rc,
        &it,
        false,
        &mut rep,
        specialize_rc_ownership
    )?);
    assert_eq!(rep.ump_rc_clones_emitted, 0);

    // 2. Isolation: @cryptosafe skips cleanly.
    let mut m_ct = m.clone();
    let entry_f = m_ct.entry.ok_or("missing entry")?;
    m_ct.cryptosafe_funcs.push(entry_f);
    let mut rc_ct = plan_module_rc(&m_ct)?;
    assert!(!run_ump_rc_spec_pass_with(
        &mut m_ct,
        &mut rc_ct,
        &it,
        true,
        &mut rep,
        specialize_rc_ownership
    )?);

    // 3. Fail-closed error propagation and tamper rejection.
    let mut m_err = m.clone();
    let mut rc_err = rc.clone();
    assert!(
        run_ump_rc_spec_pass_with(
            &mut m_err,
            &mut rc_err,
            &it,
            true,
            &mut rep,
            failing_rc_spec
        )
        .is_err()
    );
    let mut m_tamp = m.clone();
    let mut rc_tamp = rc.clone();
    let err = run_ump_rc_spec_pass_with(
        &mut m_tamp,
        &mut rc_tamp,
        &it,
        true,
        &mut rep,
        tampered_rc_spec,
    );
    assert!(err.is_err(), "tampered RcSpecCert must fail closed");

    // 4a. Genuine certified specialization without DDG ranks (`had_ddg == false`).
    let mut m_no_ddg = m.clone();
    let mut rc_no_ddg = rc.clone();
    assert!(run_ump_rc_spec_pass_with(
        &mut m_no_ddg,
        &mut rc_no_ddg,
        &it,
        true,
        &mut rep,
        specialize_rc_ownership,
    )?);

    // 4b. Fail-closed memory-plan, tampered cert, and invalid candidate rejection.
    let bad_rc = zed_zir::ModuleRcPlan::default();
    assert!(
        certify_ump_memory_plan(&m_no_ddg, &it, &bad_rc).is_err(),
        "mismatched ModuleRcPlan must fail closed"
    );
    let mem_plan = zed_zir::plan_static_memory(&m_no_ddg, &rc_no_ddg)?;
    let mut bad_cert = zed_verify::build_memory_plan_cert(&m_no_ddg, &it, &mem_plan)?;
    let mut cb = *bad_cert.cert_digest.as_bytes();
    cb[0] ^= 0x5A;
    bad_cert.cert_digest = zed_hash::Digest::from_bytes(cb);
    assert!(
        verify_ump_memory_plan_cert(&m_no_ddg, &it, &rc_no_ddg, &mem_plan, &bad_cert).is_err(),
        "tampered MemoryPlanCert must fail closed"
    );
    let mut bad_mod = m_no_ddg.clone();
    bad_mod.entry = Some(zed_zir::FuncId(999));
    assert!(
        finalize_rc_spec_candidate(bad_mod.clone(), &it, false).is_err(),
        "malformed ZIR candidate must fail closed"
    );
    assert!(
        finalize_rc_spec_candidate(bad_mod, &it, true).is_err(),
        "malformed ZIR candidate with DDG re-emit must fail closed"
    );

    // 4b-bis. Pre-existing conflicting AliasClass::Unique edge is downgraded to Shared
    // before specialization while remaining sound and certified.
    for ef in &mut m.edge_facts {
        if ef.alias != zed_zir::AliasClass::Unique {
            ef.alias = zed_zir::AliasClass::Unique;
        }
    }
    // 4c. Genuine certified specialization with DDG rank re-emission and counter bump.
    zed_driver::ddg_emit::emit_module_ddg_ranks(&mut m, &it)?;
    let applied = run_ump_rc_spec_pass_with(
        &mut m,
        &mut rc,
        &it,
        true,
        &mut rep,
        specialize_rc_ownership,
    )?;
    assert!(applied);
    assert!(rep.ump_rc_clones_emitted >= 1);

    // 5. Idempotence: second run emits 0 clones and returns Ok(false).
    let second = run_ump_rc_spec_pass_with(
        &mut m,
        &mut rc,
        &it,
        true,
        &mut rep,
        specialize_rc_ownership,
    )?;
    assert!(!second);
    Ok(())
}
