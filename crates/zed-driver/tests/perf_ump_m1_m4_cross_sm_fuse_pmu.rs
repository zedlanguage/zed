//! End-to-end 4-way differential parity, fail-closed negative controls, and
//! Core-0 hardware-PMU `1x -> 8x` zero-allocation scaling suite for UMP Laws
//! M1–M4 (`cross_fn_fuse`, `sm_fuse`, `stream_bridge`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source, run_jit, verify_differential,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp, RegionId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_M1_INTRA_PARFOLD: &str = r#"
bench(n: int) -> int {
  m = loop i {
    initial acc: Map(int, int) = Map();
    while i < n;
    acc' = acc.set(i, i * 3 + 1);
    acc'
  };
  m.values >< (+) else #empty -> 0
}
main() -> int = bench(16);
"#;

const SRC_M1_CROSS_VALS: &str = r#"
build_map(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i, i * 3 + 1);
  m'
};
sum_vals(m: Map(int, int)) -> int {
  vs = m.values;
  loop j {
    initial acc = 0;
    while j < vs.len;
    v = vs[j] else #outOfBounds -> 0;
    acc' = acc + v;
    acc'
  }
}
bench(n: int) -> int = sum_vals(build_map(n));
main() -> int = bench(16);
"#;

const SRC_M1_CROSS_ENTRIES: &str = r#"
build_map(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i, i * 3 + 1);
  m'
};
sum_entries(m: Map(int, int)) -> int {
  ks = m.keys;
  loop j {
    initial acc = 0;
    while j < ks.len;
    k = ks[j] else #outOfBounds -> 0;
    v = m[k] else #notFound -> 0;
    acc' = acc + k + v;
    acc'
  }
}
bench(n: int) -> int = sum_entries(build_map(n));
main() -> int = bench(16);
"#;

const SRC_M2A_INTRA_GET: &str = r#"
bench(n: int) -> int {
  m = loop i {
    initial acc: Map(int, int) = Map();
    while i < n;
    acc' = acc.set(i mod 7, i * 5 + 2);
    acc'
  };
  m[3] else #notFound -> -1
}
main() -> int = bench(20);
"#;

const SRC_M2C_PIPELINE: &str = r#"
build_map(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i, i * 2 + 1);
  m'
};
double_map(m: Map(int, int)) -> Map(int, int) {
  ks = m.keys;
  loop j {
    initial out: Map(int, int) = Map();
    while j < ks.len;
    k = ks[j] else #outOfBounds -> 0;
    v = m[k] else #notFound -> 0;
    out' = out.set(k, v * 2);
    out'
  }
}
bench(n: int) -> int = double_map(build_map(n)).values >< (+) else #empty -> 0;
main() -> int = bench(16);
"#;

const SRC_M3_INTRA_SET_MAX: &str = r#"
bench(n: int) -> int {
  s = loop i {
    initial acc: Set(int) = Set();
    while i < n;
    acc' = acc.insert(i mod 13);
    acc'
  };
  s >< (max) else #empty -> -1
}
main() -> int = bench(25);
"#;

const SRC_M4_RLE_REVERSED_SC: &str = r#"
bench(n: int) -> int {
  xs = loop i {
    initial out: [int] = [];
    while i < n;
    a = out.push(i * 2);
    out' = a.push(i * 2 + 1);
    out'
  };
  loop j {
    initial found = false;
    initial acc = 0;
    while !found && j < xs.len;
    v = xs[j] else #outOfBounds -> 0;
    found' = v > 1000000;
    acc' = acc + v;
    acc'
  }
}
main() -> int = bench(16);
"#;

const SRC_STREAM_FILTER_FIND: &str = r#"
bench(n: int) -> int {
  xs = loop i {
    initial out: [int] = [];
    while i < n;
    v = i * 3 + 1;
    out' = if v mod 2 == 1 { out.push(v) } else { out };
    out'
  };
  loop j {
    initial found = false;
    initial ans = -1;
    while j < xs.len && !found;
    v = xs[j] else #outOfBounds -> 0;
    found' = v > 20;
    ans' = if v > 20 { v } else { ans };
    ans'
  }
}
main() -> int = bench(20);
"#;

const SRC_NEG_CRYPTOSAFE: &str = r#"
@cryptosafe
bench(n: int) -> int {
  m = loop i {
    initial acc: Map(int, int) = Map();
    while i < n;
    acc' = acc.set(i, i * 2);
    acc'
  };
  m[3] else #notFound -> -1
}
main() -> int = bench(10);
"#;

const SRC_NEG_NON_INJ_ENTRIES: &str = r#"
build_mod(n: int) -> Map(int, int) = loop i {
  initial m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i mod 5, i);
  m'
};
sum_entries(m: Map(int, int)) -> int {
  ks = m.keys;
  loop j {
    initial acc = 0;
    while j < ks.len;
    k = ks[j] else #outOfBounds -> 0;
    v = m[k] else #notFound -> 0;
    acc' = acc + k + v;
    acc'
  }
}
bench(n: int) -> int = sum_entries(build_mod(n));
main() -> int = bench(12);
"#;

const SRC_NEG_ESCAPE: &str = r#"
bench(n: int) -> Map(int, int) = loop i {
  initial acc: Map(int, int) = Map();
  while i < n;
  acc' = acc.set(i, i + 1);
  acc'
};
main() -> int = bench(8).len;
"#;

fn count_ops(module: &ZirModule, root: RegionId) -> (usize, usize, usize, usize) {
    let mut work = vec![root];
    let (mut maps, mut sets, mut arrs, mut pushes) = (0, 0, 0, 0);
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::MapMake) => maps += 1,
                NodeKind::Prim(PrimOp::SetMake) => sets += 1,
                NodeKind::Prim(PrimOp::ArrayMake) => arrs += 1,
                NodeKind::Prim(PrimOp::ArrayPush) => pushes += 1,
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => work.push(body),
                NodeKind::Gamma { branches } => {
                    work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    work.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        work.push(a.handler);
                    }
                    work.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    (maps, sets, arrs, pushes)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit.interner.get(name).ok_or("missing sym")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(id, f)| (f.name == sym).then_some(id))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_level(
    tag: &str,
    src: &str,
    lvl: MiddleEndLevel,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(lvl))?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

#[test]
fn ump_m1_m4_zero_collection_and_4way_parity() -> TestRes {
    let cases = [
        ("m1_intra_parfold", SRC_M1_INTRA_PARFOLD),
        ("m1_cross_vals", SRC_M1_CROSS_VALS),
        ("m1_cross_entries", SRC_M1_CROSS_ENTRIES),
        ("m2a_intra_get", SRC_M2A_INTRA_GET),
        ("m2c_pipeline", SRC_M2C_PIPELINE),
        ("m3_intra_set_max", SRC_M3_INTRA_SET_MAX),
        ("m4_rle_reversed_sc", SRC_M4_RLE_REVERSED_SC),
        ("stream_filter_find", SRC_STREAM_FILTER_FIND),
    ];
    for (tag, src) in cases {
        let rel = compile_level(tag, src, MiddleEndLevel::Release)?;
        let off = compile_level(tag, src, MiddleEndLevel::Off)?;
        let fid = find_func(&rel, "bench")?;
        let zir = &rel.residual().ok_or("no res")?.residual_module;
        let body = zir.funcs.get(fid).ok_or("no fn")?.body;
        let counts = count_ops(zir, body);
        assert_eq!(counts, (0, 0, 0, 0), "{tag}: expected 0 collections/arrays");

        let o_rel = run_jit(&rel, &RunConfig::default(), None)?;
        let o_off = run_jit(&off, &RunConfig::default(), None)?;
        assert_eq!(o_rel.canonical, o_off.canonical, "{tag}: Release != Off");
        assert_eq!((o_rel.live_objects, o_off.live_objects), (0, 0));

        let diff = verify_differential(tag, src, &OracleConfig::default())?;
        assert_eq!(
            [
                &diff.kernel_canonical,
                &diff.jit_pre_pe_canonical,
                &diff.jit_post_pe_canonical,
                &diff.aot_canonical,
            ],
            [&o_rel.canonical; 4],
            "{tag}: 4-way parity mismatch"
        );
        assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        eprintln!(
            "[ump_m1_m4_4way] {tag}: canonical={} aot={}B counts={counts:?}",
            diff.aot_canonical, diff.aot_size_bytes
        );
    }

    let elf_unit = compile_level("m1_m4_elf", SRC_M1_CROSS_ENTRIES, MiddleEndLevel::Release)?;
    let elf_p = std::env::temp_dir().join(format!("zed_m1_m4_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let mut bcfg = BuildConfig::new(elf_p.clone());
    bcfg.strip = true;
    let _ = build_aot(&elf_unit, &bcfg)?;
    let bytes = fs::read(&elf_p)?;
    let _ = fs::remove_file(&elf_p);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    Ok(())
}

#[test]
fn ump_m1_m4_fail_closed_negative_controls() -> TestRes {
    for (tag, src) in [
        ("neg_cryptosafe", SRC_NEG_CRYPTOSAFE),
        ("neg_non_inj_entries", SRC_NEG_NON_INJ_ENTRIES),
        ("neg_escape", SRC_NEG_ESCAPE),
    ] {
        let rel = compile_level(tag, src, MiddleEndLevel::Release)?;
        let off = compile_level(tag, src, MiddleEndLevel::Off)?;
        let fid = find_func(&rel, "bench")?;
        let zir = &rel.residual().ok_or("no res")?.residual_module;
        let body = zir.funcs.get(fid).ok_or("no fn")?.body;
        let (maps, _, _, _) = count_ops(zir, body);
        assert!(maps >= 1, "{tag}: fail-closed control unexpectedly fused");
        let o_rel = run_jit(&rel, &RunConfig::default(), None)?;
        let o_off = run_jit(&off, &RunConfig::default(), None)?;
        assert_eq!(o_rel.canonical, o_off.canonical, "{tag}: parity mismatch");
        assert_eq!((o_rel.live_objects, o_off.live_objects), (0, 0));
    }
    Ok(())
}

fn compile_jit_bench(
    tag: &str,
    src: &str,
    lvl: MiddleEndLevel,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let unit = compile_level(tag, src, lvl)?;
    let fid = find_func(&unit, "bench")?;
    let res = unit.residual().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok((
        JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?,
        fid,
    ))
}

#[test]
fn ump_m1_m4_core0_pmu_1x_to_8x_zero_alloc_and_before_after() -> TestRes {
    let pmu_cases = [
        ("m1_cross_entries", SRC_M1_CROSS_ENTRIES),
        ("m2a_intra_get", SRC_M2A_INTRA_GET),
        ("m2c_pipeline", SRC_M2C_PIPELINE),
        ("m3_intra_set_max", SRC_M3_INTRA_SET_MAX),
        ("m4_rle_reversed_sc", SRC_M4_RLE_REVERSED_SC),
    ];
    for (tag, src) in pmu_cases {
        let (jit_rel, fid_rel) = compile_jit_bench(tag, src, MiddleEndLevel::Release)?;
        let (jit_off, fid_off) = compile_jit_bench(tag, src, MiddleEndLevel::Off)?;
        let mut ctx = RtContext::default();
        let rep = check_scaling(
            tag,
            128,
            16,
            |n| n,
            |&n| {
                let arg = OwnedWord::int(i64::try_from(n).unwrap_or(64));
                if let Ok(out) = jit_rel.call_func_owned(fid_rel, &mut ctx, &[&arg]) {
                    let _ = (
                        black_box(out.as_ref(&ctx.heap).is_ok()),
                        ctx.heap.release(out),
                    );
                }
                let _ = ctx.heap.release(arg);
            },
        )?;
        assert_eq!(ctx.heap.live_objects(), 0);
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{tag}: {:.2}x",
            rep.work_ratio
        );

        let before = check_scaling_allocating(
            &format!("{tag}_off"),
            128,
            16,
            |n| n,
            |&n| {
                let arg = OwnedWord::int(i64::try_from(n).unwrap_or(64));
                if let Ok(out) = jit_off.call_func_owned(fid_off, &mut ctx, &[&arg]) {
                    let _ = (
                        black_box(out.as_ref(&ctx.heap).is_ok()),
                        ctx.heap.release(out),
                    );
                }
                let _ = ctx.heap.release(arg);
            },
        )?;
        assert_eq!(ctx.heap.live_objects(), 0);
        assert!(
            before.bytes_large > 0 && rep.bytes_large == 0 && rep.work_large < before.work_large,
            "{tag}: expected Off({}B, {} insn) > Release({}B, {} insn)",
            before.bytes_large,
            before.work_large,
            rep.bytes_large,
            rep.work_large
        );
        eprintln!(
            concat!(
                "[ump_m1_m4_pmu] {}: {:?} {:.2}x ({}->{}) heap={}->{}B | ",
                "BEFORE(Off)={} insn, {}B -> AFTER(Rel)={} insn, {}B ({:.1}x speedup)",
            ),
            tag,
            rep.metric,
            rep.work_ratio,
            rep.work_small,
            rep.work_large,
            rep.bytes_small,
            rep.bytes_large,
            before.work_large,
            before.bytes_large,
            rep.work_large,
            rep.bytes_large,
            before.work_large as f64 / rep.work_large.max(1) as f64,
        );
    }

    let quad = check_scaling(
        "m1_m4_neg_quad",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc_rep = check_scaling(
        "m1_m4_neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
