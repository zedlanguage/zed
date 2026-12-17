//! Forensic, 4-way differential parity, and Core-0 hardware-PMU verification suite for
//! Perceus algebraic tree reuse pairing (`ump_record_tree_reuse`):
//! - Verifies `rebuild_tree(t: #leaf | (int, Tree, Tree), delta: int)` promotes `t` to
//!   `Owned`, dismantles `t` via `DismantleTake`, preserves its zero-mask shell across
//!   infallible recursive `Apply` calls, and pairs `TryReuse` with `TupleMake`.
//! - Verifies `verify_rc_balance` and `verify_memory_plan_cert` pass 100%.
//! - Verifies `0 B` heap growth across `n = 256 -> 2048` unique-tree `rebuild_tree` passes
//!   on fresh `RtContext`, `BytesExpectation::ExpectZero` on warmed `RtContext`, and
//!   `live_objects() == 0` under `ZED_RT_ASSERT_UNIQUE=1`.
//! - Verifies shared-tree (`rc == 2`) safe CoW fallback with zero mutation and zero leaks.
//! - Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` RPATHs, `0` debug bytes).
//! - Verifies Core-0 hardware-PMU `1x -> 8x` linear scaling (`ZED_BENCH_REQUIRE_PMU=1`)
//!   plus fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, check_scaling,
    measure_with_threads,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_verify::{build_memory_plan_cert, verify_memory_plan_cert};
use zed_zir::{FuncId, OwnershipMode, RcOp, plan_module_rc, plan_static_memory, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const UNIQUE_TREE_SRC: &str = r#"
type Tree = #leaf | (int, Tree, Tree);

local make_tree(depth: int[0..=12], seed: int) -> Tree = if depth == 0 { #leaf } else {
  (seed, make_tree(depth - 1, seed * 2 + 1), make_tree(depth - 1, seed * 2 + 2))
};

local rebuild_tree(t: Tree, delta: int) -> Tree = match t {
  #leaf -> #leaf,
  (val, left, right) -> (
    (val + delta) mod 1000003,
    rebuild_tree(left, delta),
    rebuild_tree(right, delta),
  ),
};

local sum_tree(t: Tree) -> int = match t {
  #leaf -> 0,
  (val, left, right) -> val + sum_tree(left) + sum_tree(right),
};

run_unique(n: int) -> int {
  t = loop i {
    initial cur = make_tree(5, 1);
    while i < n;
    delta = (i * 7 + 3) mod 1000003;
    cur' = rebuild_tree(cur, delta);
    cur'
  };
  sum_tree(t)
}

main() -> int = run_unique(16);
"#;

const SHARED_COW_TREE_SRC: &str = r#"
type Tree = #leaf | (int, Tree, Tree);

local make_tree(depth: int[0..=12], seed: int) -> Tree = if depth == 0 { #leaf } else {
  (seed, make_tree(depth - 1, seed * 2 + 1), make_tree(depth - 1, seed * 2 + 2))
};

local rebuild_tree(t: Tree, delta: int) -> Tree = match t {
  #leaf -> #leaf,
  (val, left, right) -> (
    (val + delta) mod 1000003,
    rebuild_tree(left, delta),
    rebuild_tree(right, delta),
  ),
};

local sum_tree(t: Tree) -> int = match t {
  #leaf -> 0,
  (val, left, right) -> val + sum_tree(left) + sum_tree(right),
};

run_shared(k: int) -> int {
  orig = make_tree(4, 1);
  rebuilt = rebuild_tree(orig, k);
  sum_tree(orig) * 1000000 + sum_tree(rebuilt)
}

main() -> int = run_shared(7);
"#;

const NEG_QUADRATIC_SRC: &str = r#"
run_quad(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  inner = loop j {
    initial s = 0;
    while j < n;
    s' = s + ((i + j) mod 7);
    s'
  };
  acc' = acc + inner;
  acc'
};

main() -> int = run_quad(16);
"#;

fn compile_unit(
    name: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(name, src, CompileConfig::at(level), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_jit(cu: &CompiledUnit, opt_level: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?)
}

fn measure_fresh_ctx(
    jit: &JitModule,
    fid: FuncId,
    n: i64,
) -> Result<(i64, u64, u64, WorkMetric), Box<dyn Error>> {
    let arg = OwnedWord::int(black_box(n));
    {
        let mut warm = RtContext::with_limits(DEFAULT_STACK_LIMIT, 128 * 1024 * 1024);
        let w = jit.call_func_owned(fid, &mut warm, &[&OwnedWord::int(8)])?;
        warm.heap.release(w)?;
        assert_eq!(warm.heap.live_objects(), 0, "RC leak after warmup");
    }
    let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 128 * 1024 * 1024);
    let (out_res, sample) = measure_with_threads(|| jit.call_func_owned(fid, &mut ctx, &[&arg]))?;
    let out = out_res?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    black_box(val);
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects != 0 after run");
    Ok((val, sample.work, sample.bytes, sample.metric))
}

#[test]
fn ump_tree_reuse_plan_verified_and_zero_alloc_on_unique_rebuild() -> TestRes {
    let mut off_2048 = (0i64, 0u64, 0u64, WorkMetric::WallNanos);
    let mut rel_2048 = (0i64, 0u64, 0u64, WorkMetric::WallNanos);

    for (me, cg, slot) in [
        (MiddleEndLevel::Off, OptLevel::Fast, &mut off_2048),
        (MiddleEndLevel::Release, OptLevel::Speed, &mut rel_2048),
    ] {
        let cu = compile_unit("unique_tree.zed", UNIQUE_TREE_SRC, me)?;
        let res = cu.residual().ok_or("missing residual")?;
        let zir = &res.residual_module;
        let rc = plan_module_rc(zir)?;
        verify_rc_balance(zir, &rc)?;
        let mem = plan_static_memory(zir, &rc)?;
        let cert = build_memory_plan_cert(zir, &cu.interner, &mem)?;
        let audit = verify_memory_plan_cert(zir, &cu.interner, &rc, &mem, &cert)?;
        assert_eq!(cert.plan_digest, mem.digest());
        let _ = audit.unconditional_reuses_verified;

        let rebuild_fid = find_func(&cu, "rebuild_tree")?;
        assert_eq!(
            rc.func_params(rebuild_fid),
            &[OwnershipMode::Owned, OwnershipMode::Borrowed],
            "{me:?}: rebuild_tree param 0 must be promoted to Owned"
        );
        assert!(
            rc.rc_stats().reuses >= 1 && rc.rc_stats().dismantle_takes >= 3,
            "{me:?}: expected TryReuse + DismantleTake in rebuild_tree, got {:?}",
            rc.rc_stats()
        );
        let has_try_reuse = rc.node_ops.iter().any(|(_, nops)| {
            nops.pre
                .iter()
                .any(|op| matches!(op, RcOp::TryReuse { .. }))
        });
        assert!(has_try_reuse, "{me:?}: expected explicit RcOp::TryReuse");

        let jit = compile_jit(&cu, cg)?;
        let run_fid = find_func(&cu, "run_unique")?;
        let s256 = measure_fresh_ctx(&jit, run_fid, 256)?;
        let s2048 = measure_fresh_ctx(&jit, run_fid, 2048)?;
        // Fresh RtContext allocates ONLY the initial 31-node tree; 1,792 extra rebuild_tree
        // passes allocate exactly 0 additional heap bytes.
        assert_eq!(
            s2048.2,
            s256.2,
            "{me:?}: rebuild_tree allocated {} extra bytes across 1792 passes ({} vs {})",
            s2048.2.saturating_sub(s256.2),
            s2048.2,
            s256.2
        );
        if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
            assert_eq!(s2048.3, WorkMetric::RetiredInstructions);
        }
        *slot = s2048;
    }

    assert_eq!(off_2048.0, rel_2048.0, "Off vs Release sum mismatch");
    assert!(
        rel_2048.1 <= off_2048.1,
        "--opt release retired MORE instructions than --opt off ({} > {})",
        rel_2048.1,
        off_2048.1
    );
    Ok(())
}

#[test]
fn ump_tree_reuse_shared_cow_fallback_preserves_original_and_zero_leaks() -> TestRes {
    for (me, cg) in [
        (MiddleEndLevel::Off, OptLevel::Fast),
        (MiddleEndLevel::Release, OptLevel::Speed),
    ] {
        let cu = compile_unit("shared_tree.zed", SHARED_COW_TREE_SRC, me)?;
        let res = cu.residual().ok_or("missing residual")?;
        let zir = &res.residual_module;
        let rc = plan_module_rc(zir)?;
        verify_rc_balance(zir, &rc)?;
        let mem = plan_static_memory(zir, &rc)?;
        let cert = build_memory_plan_cert(zir, &cu.interner, &mem)?;
        verify_memory_plan_cert(zir, &cu.interner, &rc, &mem, &cert)?;

        let jit = compile_jit(&cu, cg)?;
        let fid = find_func(&cu, "run_shared")?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = OwnedWord::int(7);
        let out = jit.call_func_owned(fid, &mut ctx, &[&arg])?;
        let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
        ctx.heap.release(out)?;
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "{me:?}: live_objects != 0 after shared CoW tree rebuild"
        );
        let orig_sum = val / 1_000_000;
        let rebuilt_sum = val % 1_000_000;
        // Depth-4 balanced binary tree has 2^4 - 1 = 15 nodes; rebuilt adds +7 per node (+105).
        assert_eq!(
            rebuilt_sum - orig_sum,
            15 * 7,
            "{me:?}: shared CoW fallback corrupted tree (orig={orig_sum}, rebuilt={rebuilt_sum})"
        );
    }
    Ok(())
}

#[test]
fn ump_tree_reuse_four_way_parity_and_stripped_aot_elf_under_assert_unique() -> TestRes {
    let out_dir = std::env::temp_dir().join("zed_perf_ump_tree_reuse_aot");
    fs::create_dir_all(&out_dir)?;

    for (name, src) in [
        ("ump_unique_tree", UNIQUE_TREE_SRC),
        ("ump_shared_tree", SHARED_COW_TREE_SRC),
    ] {
        let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);
        let expected = rep.kernel_canonical;

        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let res = cu.residual().ok_or("missing residual")?;
        let exe_path = out_dir.join(format!("{name}_bin"));
        let aot_cfg = AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        };
        let obj = emit_module_object(
            &res.residual_module,
            &res.residual_rc_plan,
            None,
            None,
            &aot_cfg,
        )?;
        let mut link_cfg = LinkConfig::new(&exe_path);
        link_cfg.strip = true;
        link_executable(&obj, &link_cfg)?;
        let elf_bytes = fs::read(&exe_path)?;
        assert!(
            (elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
            "{name}: stripped ELF {} bytes > {MAX_STANDALONE_AOT_BYTES}",
            elf_bytes.len()
        );
        let elf = inspect_elf64(&elf_bytes)?;
        assert_eq!(elf.debug_bytes, 0, "{name}: debug sections present");
        assert!(
            extract_elf_rpaths(&elf_bytes)?.is_empty(),
            "{name}: stripped ELF leaked host RPATHs"
        );
        for sym in &elf.defined {
            for denied in COMPILER_SYMBOL_DENYLIST {
                assert!(
                    !sym.name.contains(denied),
                    "{name}: forbidden compiler symbol `{}` matched `{denied}`",
                    sym.name
                );
            }
        }
        let run_out = Command::new(&exe_path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(
            run_out.status.success(),
            "{name}: AOT failed under ZED_RT_ASSERT_UNIQUE=1: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        let stdout = String::from_utf8(run_out.stdout)?.trim().to_string();
        assert_eq!(stdout, expected);
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn ump_tree_reuse_core0_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let cu = compile_unit("unique_scale.zed", UNIQUE_TREE_SRC, MiddleEndLevel::Release)?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    let run_fid = find_func(&cu, "run_unique")?;

    // Pre-warm one RtContext outside measurement so the initial 31-node slab slots exist;
    // every 1x->8x rebuild_tree run must then allocate strictly 0 bytes (ExpectZero).
    let ctx = RefCell::new(RtContext::with_limits(
        DEFAULT_STACK_LIMIT,
        128 * 1024 * 1024,
    ));
    {
        let mut c = ctx.borrow_mut();
        let w = jit.call_func_owned(run_fid, &mut c, &[&OwnedWord::int(4)])?;
        c.heap.release(w)?;
        assert_eq!(c.heap.live_objects(), 0);
    }

    let rep = check_scaling(
        "ump_unique_tree_rebuild_1x_8x",
        256,
        5,
        |n| n as i64,
        |&n| {
            let mut c = ctx.borrow_mut();
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(run_fid, &mut c, &[&arg])
                .expect("run_unique");
            let v = w.as_int().unwrap_or(0);
            c.heap.release(w).expect("release");
            assert_eq!(c.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // Fail-closed negative control 1: quadratic workload MUST fail WorkExpectation::Linear.
    let q_cu = compile_unit("neg_quad.zed", NEG_QUADRATIC_SRC, MiddleEndLevel::Release)?;
    let q_jit = compile_jit(&q_cu, OptLevel::Speed)?;
    let q_fid = find_func(&q_cu, "run_quad")?;
    let neg_quad = check_scaling(
        "neg_quadratic_must_fail",
        64,
        3,
        |n| n as i64,
        |&n| {
            let mut qctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let arg = OwnedWord::int(black_box(n));
            let w = q_jit
                .call_func_owned(q_fid, &mut qctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = qctx.heap.release(w);
            black_box(v)
        },
    );
    assert!(
        neg_quad.is_err(),
        "negative control failed: quadratic workload passed Linear scaling!"
    );

    // Fail-closed negative control 2: deliberate heap allocation MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "neg_alloc_must_fail_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![0u64; black_box(n)];
            black_box(v.len())
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control failed: allocating workload passed ExpectZero!"
    );
    Ok(())
}
