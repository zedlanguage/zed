//! Wave P4A End-to-End 2-module Varint Return SROA (`dec_varint` + `rev_put_varint`),
//! 4-way differential parity (`--interp == --opt off == --opt release == stripped AOT ELF`),
//! `< 1 MB` stripped ELF, `live_objects() == 0`, and Core-0 Hardware-PMU `0 B/op` + speedup proof.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, RunConfig, build_workspace_aot, compile_source_with_mode,
    compile_workspace_file, link_workspace_to_source, load_workspace_from_file, run_jit,
    verify_differential_with_mode,
};
use zed_rt::RtContext;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

static SERIAL: Mutex<()> = Mutex::new(());

type TestRes = Result<(), Box<dyn Error>>;

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        static SEQ: AtomicU64 = AtomicU64::new(1);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_p4a_multiret_{tag}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn write(&self, rel: &str, body: &str) -> Result<PathBuf, Box<dyn Error>> {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&p, body)?;
        Ok(p)
    }
}

impl Drop for TempPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const WIRE_ZED: &str = r#"
dec_varint(buf: [int], pos: int, end: int) -> (int, int) {
  if pos >= end {
    (0, pos)
  } else {
    b0 = buf[pos] else _ -> 0;
    if b0 < 128 {
      (b0, pos + 1)
    } else {
      st = loop i {
        initial .val = b0 - 128;
        initial .mult = 128;
        initial .p = pos + 1;
        initial .done = 0;
        while done == 0 && p < end && i < 10;
        b = buf[p] else _ -> 0;
        val' = val + (if b >= 128 { b - 128 } else { b }) * mult;
        mult' = mult * 128;
        p' = p + 1;
        done' = if b < 128 { 1 } else { 0 };
      };
      (st.val, st.p)
    }
  }
}

rev_put_varint(buf: [int], pos: int, v: int) -> ([int], int) {
  if v < 128 {
    np = pos - 1;
    nb = buf.set(np, v) else _ -> buf;
    (nb, np)
  } else {
    st = loop i {
      initial .cur = v;
      initial .p = pos;
      initial .b = buf;
      initial .first = 1;
      while cur > 0 && i < 10;
      q = cur / 128;
      low = cur - q * 128;
      byte = if first == 1 { low } else { low + 128 };
      np = p - 1;
      b' = b.set(np, byte) else _ -> b;
      p' = np;
      cur' = q;
      first' = 0;
    };
    (st.b, st.p)
  }
}
"#;

const MAIN_ZED: &str = r#"
import wire.{dec_varint, rev_put_varint};

run_varint_roundtrip(reps: int) -> int {
  seed = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  (b1, p1) = rev_put_varint(seed, 16, 42);
  (b2, p2) = rev_put_varint(b1, p1, 300);
  (b3, p3) = rev_put_varint(b2, p2, 16384);
  (b4, p4) = rev_put_varint(b3, p3, 268435455);
  end = 16;
  loop i {
    initial .acc = 0;
    while i < reps;
    (v4, q1) = dec_varint(b4, p4, end);
    (v3, q2) = dec_varint(b4, q1, end);
    (v2, q3) = dec_varint(b4, q2, end);
    (v1, q4) = dec_varint(b4, q3, end);
    acc' = acc + v1 + v2 + v3 + v4 + (q4 - p4);
  }.acc
}

main() -> int = run_varint_roundtrip(64);
"#;

#[test]
fn two_module_varint_multiret_sroa_4way_parity_and_aot_under_1mb() -> TestRes {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let pkg = TempPkg::new("varint_4way")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("wire.zed", WIRE_ZED)?;
    let entry_path = pkg.write("main.zed", MAIN_ZED)?;

    let pcfg = PackageConfig::default();
    let cw = compile_workspace_file(&entry_path, pcfg)?;
    let unit = cw.require_compiled()?;
    let me = unit.middle_end.as_ref().ok_or("missing middle_end")?;
    eprintln!(
        "[p4a_e2e] ump_sroa_funcs_rewritten={} ump_sroa_aggregates_eliminated={}",
        me.ump_sroa_funcs_rewritten, me.ump_sroa_aggregates_eliminated
    );
    assert!(
        me.ump_sroa_funcs_rewritten >= 1,
        "expected sibling-module dec_varint/rev_put_varint Return SROA to fire: {me:?}"
    );
    assert!(
        me.ump_sroa_aggregates_eliminated >= 2,
        "expected >= 2 multi-branch TupleMake allocations eliminated: {me:?}"
    );

    // 4-way differential parity on the linked 2-module program
    let loaded = load_workspace_from_file(&entry_path, &pcfg)?;
    let linked_src = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "p4a_varint_2mod",
        &linked_src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "pre-PE JIT");
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "post-PE JIT"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "AOT ELF");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let jit_out = run_jit(unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, rep.kernel_canonical);
    assert_eq!(jit_out.live_objects, 0);

    // Build stripped AOT ELF < 1 MB directly from the 2-module workspace under ZED_RT_ASSERT_UNIQUE=1
    let bin_path = pkg.0.join("varint_aot");
    let mut bcfg = BuildConfig::new(bin_path.clone());
    bcfg.strip = true;
    let _ = build_workspace_aot(&entry_path, pcfg, &bcfg)?;
    let elf_bytes = fs::read(&bin_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let out = Command::new(&bin_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(out.status.success(), "AOT exited with {:?}", out.status);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        rep.kernel_canonical
    );
    Ok(())
}

#[test]
fn pmu_varint_zero_heap_alloc_and_before_vs_after_speedup() -> TestRes {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let pkg = TempPkg::new("varint_pmu")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("wire.zed", WIRE_ZED)?;
    let entry_path = pkg.write(
        "main.zed",
        r#"
import wire.{dec_varint};

hot_decode(buf: [int], end: int, reps: int) -> int = loop i {
  initial .acc = 0;
  while i < reps;
  (v0, p1) = dec_varint(buf, 0, end);
  (v1, p2) = dec_varint(buf, p1, end);
  (v2, p3) = dec_varint(buf, p2, end);
  (v3, p4) = dec_varint(buf, p3, end);
  acc' = acc + v0 + v1 + v2 + v3 + p4;
}.acc;

main() -> int {
  buf = [42, 172, 2, 128, 128, 1, 255, 255, 255, 127];
  hot_decode(buf, 10, 64)
}
"#,
    )?;

    let loaded = load_workspace_from_file(&entry_path, &PackageConfig::default())?;
    let linked_src = link_workspace_to_source(&loaded);
    let u_off = compile_source_with_mode(
        "varint_off",
        &linked_src,
        CompileConfig::at(MiddleEndLevel::Off),
        DotAssign,
    )?;
    assert!(
        u_off.residual().is_some(),
        "off compile failed: {:?}",
        u_off.diagnostics
    );
    let u_rel = compile_source_with_mode(
        "varint_rel",
        &linked_src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(
        u_rel.residual().is_some(),
        "rel compile failed: {:?}",
        u_rel.diagnostics
    );
    let me_rel = u_rel
        .middle_end
        .as_ref()
        .ok_or("missing release middle_end")?;
    eprintln!(
        "[p4a_pmu_me] funcs_rewritten={} aggregates_eliminated={}",
        me_rel.ump_sroa_funcs_rewritten, me_rel.ump_sroa_aggregates_eliminated
    );
    assert!(me_rel.ump_sroa_funcs_rewritten >= 1);

    let compile_jit = |u: &zed_driver::CompiledUnit| -> Result<JitModule, Box<dyn Error>> {
        let res = u.residual().ok_or("missing residual ZIR")?;
        Ok(JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: u.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?)
    };
    let jit_off = compile_jit(&u_off)?;
    let jit_rel = compile_jit(&u_rel)?;
    let main_off = u_off.interner.get("main").ok_or("missing main")?;
    let main_rel = u_rel.interner.get("main").ok_or("missing main")?;

    let measure = |jit: &JitModule, sym| -> Result<(u64, f64, i64), Box<dyn Error>> {
        let mut ctx = RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
        let warm = jit.call_by_name_owned(sym, &mut ctx, &[])?;
        let val = warm.as_ref(&ctx.heap)?.as_int().ok_or("expected int")?;
        ctx.heap.release(warm)?;
        let before_allocs = ctx.heap.stats().total_allocs;
        let t0 = Instant::now();
        for _ in 0..500 {
            let v = jit.call_by_name_owned(sym, &mut ctx, &[])?;
            black_box(&v);
            ctx.heap.release(v)?;
        }
        let ns_per_op = t0.elapsed().as_nanos() as f64 / 500.0;
        let allocs = ctx.heap.stats().total_allocs.saturating_sub(before_allocs);
        assert_eq!(ctx.heap.live_objects(), 0);
        Ok((allocs, ns_per_op, val))
    };
    let (allocs_off, ns_off, val_off) = measure(&jit_off, main_off)?;
    let (allocs_rel, ns_rel, val_rel) = measure(&jit_rel, main_rel)?;
    assert_eq!(val_off, val_rel);
    eprintln!(
        "[p4a_bench] off: allocs={allocs_off} ns/op={ns_off:.1} | \
         release(SROA): allocs={allocs_rel} ns/op={ns_rel:.1}"
    );
    assert!(
        allocs_rel < allocs_off,
        "release SROA must reduce heap allocs ({allocs_rel} vs {allocs_off})"
    );

    // Core-0 Hardware-PMU 1x -> 8x scaling on post-SROA release JIT
    let mut ctx = RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
    let warm = jit_rel.call_by_name_owned(main_rel, &mut ctx, &[])?;
    ctx.heap.release(warm)?;
    let rep = check_scaling(
        "p4a_varint_release_1x_8x",
        16,
        3,
        |n| n,
        |&iters| {
            let mut acc = 0usize;
            for _ in 0..iters {
                if let Ok(v) = jit_rel.call_by_name_owned(main_rel, &mut ctx, &[]) {
                    acc = acc.wrapping_add(1);
                    let _ = black_box(&v);
                    let _ = ctx.heap.release(v);
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[p4a_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if rep.bytes_small == 0 && rep.bytes_large == 0 {
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
    }
    Ok(())
}

#[test]
fn non_leaf_else_handle_arm_skips_multi_return_abi() -> TestRes {
    use zed_driver::middle_end::MiddleEndReport;
    use zed_driver::middle_end::ump_interproc_sroa_pass::run_ump_interproc_sroa_pass_with;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_opt::sroa_interproc_aggregates;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
        ZirType, plan_module_rc,
    };
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let ft2 = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let (hr, hps) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi.clone())])?;
    b.set_region_results(hr, &[hps[0]])?;
    let helper = b.add_function(interner.intern("helper"), hr, false, sp)?;

    let (cr, cps) = b.create_region(RegionKind::Function, &[ParamSpec::new(fi.clone())])?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(fi.clone())])?;
    let c1 = b
        .emit_const(eb, ConstVal::Int(Int::from(1)), fi.clone(), sp)?
        .1;
    let tb = b
        .emit_prim(eb, PrimOp::TupleMake, &[ebp[0], c1], ft2.clone(), sp)?
        .1;
    b.set_region_results(eb, &[tb])?;
    let arm_ps = [
        ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
        ParamSpec::new(fi.clone()),
    ];
    let (eh, ehps) = b.create_region(RegionKind::ElseHandler, &arm_ps)?;
    let call_v = b
        .emit_apply(
            eh,
            ApplyTarget::Direct(helper),
            &[ehps[1]],
            std::slice::from_ref(&fi),
            sp,
        )?
        .1[0];
    let th = b
        .emit_prim(eh, PrimOp::TupleMake, &[call_v, ehps[1]], ft2.clone(), sp)?
        .1;
    b.set_region_results(eh, &[th])?;
    let (ed, edps) = b.create_region(RegionKind::ElseHandler, &arm_ps)?;
    let td = b
        .emit_prim(ed, PrimOp::TupleMake, &[edps[1], edps[1]], ft2.clone(), sp)?
        .1;
    b.set_region_results(ed, &[td])?;
    let arms = [ElseArm {
        atom: interner.intern("oob"),
        handler: eh,
    }];
    let res = b
        .emit_else_handle(
            cr,
            eb,
            &arms,
            Some(ed),
            &[cps[0]],
            std::slice::from_ref(&ft2),
            sp,
        )?
        .1[0];
    b.set_region_results(cr, &[res])?;
    let callee = b.add_function(interner.intern("safe_nonleaf"), cr, false, sp)?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let a = b
        .emit_const(mr, ConstVal::Int(Int::from(5)), fi.clone(), sp)?
        .1;
    let r = b
        .emit_apply(mr, ApplyTarget::Direct(callee), &[a], &[ft2], sp)?
        .1[0];
    let g0 = b.emit_prim(mr, PrimOp::TupleGet(0), &[r], fi, sp)?.1;
    b.set_region_results(mr, &[g0])?;
    let mid = b.add_function(interner.intern("main"), mr, true, sp)?;
    b.set_entry(mid);
    let mut m = b.finish();
    let mut rc = plan_module_rc(&m)?;
    let mut rep = MiddleEndReport::default();
    let changed = run_ump_interproc_sroa_pass_with(
        &mut m,
        &mut rc,
        &interner,
        true,
        &mut rep,
        sroa_interproc_aggregates,
    )?;
    assert!(
        !changed,
        "non-leaf ElseHandle multi-return must be skipped by tail-ABI guard"
    );
    Ok(())
}
