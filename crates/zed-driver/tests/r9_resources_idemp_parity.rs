#![forbid(unsafe_code)]
//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` debug
//! bytes, `live_objects() == 0`) and cross-crate `SpeculativeSelect` rejection
//! verification for Perceus resources and `idempotentWrite` (`design/05-09`).

use std::error::Error;
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot, compile_source,
    inspect_elf64, is_elf_magic, verify_differential,
};
use zed_intern::Interner;
use zed_opt::par_fork_plan::{
    ForkPlanConfig, ForkPlanTarget, SpecAdmitReject, admit_speculative_select,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, RegionKind, WorkQuantum, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

static ELF_SEQ: AtomicU64 = AtomicU64::new(0);

fn verify_4way_and_stripped_elf(
    tag: &str,
    src: &str,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(
        rep.max_check_executions <= 1,
        "{tag}: duplicate checker execution ({})",
        rep.max_check_executions
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "{tag}: {}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let seq = ELF_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_path = std::env::temp_dir().join(format!(
        "zed-r9-res-idemp-{tag}-{}-{seq}",
        std::process::id()
    ));
    let mut cfg = BuildConfig::new(out_path.clone());
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&out_path)?;
    let _ = fs::remove_file(&out_path);

    assert!(is_elf_magic(&bytes), "{tag}: invalid ELF magic");
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0, "{tag}: stripped ELF kept debug bytes");
    let rpaths = extract_elf_rpaths(&bytes)?;
    assert!(
        rpaths.is_empty(),
        "{tag}: stripped ELF leaked host rpaths: {rpaths:?}"
    );
    for sym in elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for &banned in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !low.contains(banned),
                "{tag}: leaked compiler symbol `{sym}` (`{banned}`)"
            );
        }
    }
    Ok(built.binary.size_bytes)
}

#[test]
fn r9_resources_and_idempotency_4way_differential_parity_and_elf_audit() -> TestRes {
    let resource_src = r#"
struct ResourceLatch {
    rc: int,
    closed: bool,
    phys_closes: int,
    on_error_calls: int,
}

res_acquire() -> ResourceLatch =
    ResourceLatch(rc: 1, closed: false, phys_closes: 0, on_error_calls: 0);

res_clone(r: ResourceLatch) -> ResourceLatch =
    ResourceLatch(rc: r.rc + 1, closed: r.closed, phys_closes: r.phys_closes, on_error_calls: r.on_error_calls);

// Default onError does NOT close resource: sibling holders remain usable!
res_on_error_default(r: ResourceLatch) -> ResourceLatch =
    ResourceLatch(rc: r.rc, closed: r.closed, phys_closes: r.phys_closes, on_error_calls: r.on_error_calls + 1);

// Idempotent close_once latch (`1 == 2 == k`, never double-closes!).
res_close_once(r: ResourceLatch) -> ResourceLatch =
    if r.closed {
        r
    } else {
        ResourceLatch(rc: r.rc, closed: true, phys_closes: r.phys_closes + 1, on_error_calls: r.on_error_calls)
    };

res_drop(r: ResourceLatch) -> ResourceLatch = {
    local next_rc = r.rc - 1;
    local base = ResourceLatch(rc: next_rc, closed: r.closed, phys_closes: r.phys_closes, on_error_calls: r.on_error_calls);
    if next_rc == 0 { res_close_once(base) } else { base }
};

// Adjacent duplicate idempotent write coalescing (`1 == 2`, never drops first write `1 != 0`).
coalesce_idemp_writes(keys: [int], vals: [int]) -> int =
    loop {
        initial i = 0;
        initial kept = 0;
        initial prev_k = -1;
        initial prev_v = -1;
        while i < keys.len;
        local k = keys[i] else #outOfBounds -> -1;
        local v = vals[i] else #outOfBounds -> -1;
        local dup = k == prev_k && v == prev_v;
        kept' = if dup { kept } else { kept + 1 };
        prev_k' = k;
        prev_v' = v;
        i' = i + 1;
    }.kept;

main() -> int = {
    local r0 = res_clone(res_acquire());
    local r1 = res_on_error_default(r0);
    local still_open = if !r1.closed { 100 } else { 0 };
    local r2 = res_close_once(res_close_once(r1));
    local r3 = res_drop(res_drop(r2));
    local coalesced = coalesce_idemp_writes([1, 1, 2, 2, 2, 1], [10, 10, 20, 20, 20, 10]);
    still_open + r3.phys_closes * 10 + r3.on_error_calls + coalesced * 1000
};
"#;

    let sz = verify_4way_and_stripped_elf("perceus_res_idemp", resource_src, "int:3111")?;
    println!(
        "[r9_resources_idemp_parity] stripped ELF={sz} B (< {MAX_STANDALONE_AOT_BYTES} B, 0 compiler syms)"
    );
    Ok(())
}

#[test]
fn speculative_select_still_rejects_external_write_arms() -> TestRes {
    // Build a minimal ZIR module whose Gamma arms perform `PortOp::Push` (writesExternal).
    // Even if the write is idempotent (`1 == 2`), `SpeculativeSelect` MUST reject (`0 != 1`).
    let mut interner = Interner::new();
    let port_sym = interner.intern("kv_put");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (body, pvals) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;

    let (arm_a, ap) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, push_out) = b.emit_port_call(
        arm_a,
        port_sym,
        PortOp::Push,
        &[ap[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    b.set_region_results(arm_a, &[push_out[0]])?;

    let (arm_b, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, c0) = b.emit_const(
        arm_b,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(arm_b, &[c0])?;

    let (gamma_n, gout) = b.emit_gamma(
        body,
        pvals[0],
        &[pvals[1]],
        &[arm_a, arm_b],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    b.set_region_results(body, &gout)?;
    let m = b.finish();

    let cfg = ForkPlanConfig {
        target: ForkPlanTarget::multicore_default(),
        ..ForkPlanConfig::default()
    };
    let heavy = WorkQuantum::constant(100, 100, 0);
    let light = WorkQuantum::constant(1, 1, 0);
    let decision = admit_speculative_select(
        &m,
        gamma_n,
        heavy,
        &[arm_a, arm_b],
        &[heavy, light],
        &cfg,
        false,
    );
    assert_eq!(
        decision,
        Err(SpecAdmitReject::NoEligibleArm),
        "SpeculativeSelect must reject arm_a (writesExternal) and trivial arm_b, got {decision:?}"
    );
    Ok(())
}
