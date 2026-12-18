//! Deterministic Wasm/WASI binary emission, compact size audit, `wasm-validate`
//! verification, dead-import pruning, and Core-0 Hardware-PMU `1x -> 8x` scaling.
//!
//! Run PMU scaling with:
//! `ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test \
//!  -p zed-codegen --all-features --test audit_wasm_codegen_size_pmu -- --test-threads=1`

#![forbid(unsafe_code)]

use std::error::Error;
use std::io::Write as _;
use std::process::{Command, Stdio};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::AtomTable;
use zed_codegen::wasm::{WasmHost, WasmLowerError, compile_wasm, lower_wat};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
const O1_MAX_RATIO: f64 = 1.5;
const WASM_MAGIC_VERSION: [u8; 8] = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
const MAX_KERNEL_WASM_BYTES: usize = 64 * 1024;

fn build_linear_add_zir(n: usize) -> (ZirModule, Interner, AtomTable) {
    let sp = Span::synthetic();
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let atoms = AtomTable::from_interner(&mut names);
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let Ok((rid, _)) = b.create_region(RegionKind::Function, &[]) else {
        return (ZirModule::new(), names, atoms);
    };
    let Ok((_, mut acc)) = b.emit_const(rid, ConstVal::Int(1.into()), int_f.clone(), sp) else {
        return (ZirModule::new(), names, atoms);
    };
    let Ok((_, one)) = b.emit_const(rid, ConstVal::Int(1.into()), int_f.clone(), sp) else {
        return (ZirModule::new(), names, atoms);
    };
    for _ in 0..n {
        let Ok((_, next)) = b.emit_prim(rid, PrimOp::Add, &[acc, one], int_f.clone(), sp) else {
            return (ZirModule::new(), names, atoms);
        };
        acc = next;
    }
    let _ = b.set_region_results(rid, &[acc]);
    if let Ok(fid) = b.add_function(main_sym, rid, true, sp) {
        b.set_entry(fid);
    }
    (b.finish(), names, atoms)
}

fn build_str_kernel_zir() -> Result<(ZirModule, Interner, AtomTable), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let atoms = AtomTable::from_interner(&mut names);
    let str_f = EdgeFact::typed(ZirType::Str);

    let mut b = ModuleBuilder::new();
    let (rid, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, s0) = b.emit_const(rid, ConstVal::Str("zed-wasm-ok".into()), str_f, sp)?;
    b.set_region_results(rid, &[s0])?;
    let fid = b.add_function(main_sym, rid, true, sp)?;
    b.set_entry(fid);
    Ok((b.finish(), names, atoms))
}

fn build_cli_wasi_zir() -> Result<(ZirModule, Interner, AtomTable), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let _ = names.intern("args");
    let _ = names.intern("env");
    let atoms = AtomTable::from_interner(&mut names);
    let rec_f = EdgeFact::typed(ZirType::Unknown);
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (rid, _) = b.create_region(RegionKind::Function, &[ParamSpec::new(rec_f)])?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(0.into()), int_f, sp)?;
    b.set_region_results(rid, &[z0])?;
    let fid = b.add_function(main_sym, rid, true, sp)?;
    b.set_entry(fid);
    Ok((b.finish(), names, atoms))
}

fn validate_wasm_binary(bytes: &[u8]) -> TestRes {
    if bytes.len() < WASM_MAGIC_VERSION.len() || bytes[..8] != WASM_MAGIC_VERSION {
        return Err("invalid Wasm magic/version header".into());
    }
    // Check monotonic Wasm MVP section ordering (non-custom section IDs 1..=12).
    let mut pos = 8usize;
    let mut prev_sec = 0u8;
    while pos < bytes.len() {
        let sec_id = bytes[pos];
        pos += 1;
        let (sec_len, used) = decode_uleb128(&bytes[pos..])?;
        pos += used;
        if pos + sec_len > bytes.len() {
            return Err("truncated Wasm section".into());
        }
        if sec_id != 0 {
            if sec_id > 12 {
                return Err(format!("unknown Wasm section id {sec_id}").into());
            }
            if sec_id <= prev_sec {
                return Err(format!("out-of-order Wasm section {sec_id} <= {prev_sec}").into());
            }
            prev_sec = sec_id;
        }
        pos += sec_len;
    }
    if pos != bytes.len() {
        return Err("trailing bytes after Wasm sections".into());
    }
    // Also validate with host `wasm-validate` if installed.
    if let Ok(mut child) = Command::new("wasm-validate")
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(bytes)?;
        }
        let out = child.wait_with_output()?;
        if !out.status.success() {
            return Err(format!(
                "wasm-validate rejected binary: {}",
                String::from_utf8_lossy(&out.stderr)
            )
            .into());
        }
    }
    Ok(())
}

fn decode_uleb128(slice: &[u8]) -> Result<(usize, usize), Box<dyn Error>> {
    let mut val = 0usize;
    let mut shift = 0u32;
    for (idx, &b) in slice.iter().enumerate() {
        if shift >= 35 {
            return Err("overlong ULEB128".into());
        }
        val |= usize::from(b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            return Ok((val, idx + 1));
        }
        shift += 7;
    }
    Err("unterminated ULEB128".into())
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work_ratio {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!(
            "{label}: bytes_ratio {br:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x"
        )
        .into());
    }
    Ok(())
}

#[test]
fn wasm_deterministic_compact_validated_binaries_and_pruning() -> TestRes {
    let (z, names, atoms) = build_linear_add_zir(64);
    for host in [WasmHost::Standalone, WasmHost::Wasi] {
        let w1 = compile_wasm(&z, &names, atoms, host)?;
        let w2 = compile_wasm(&z, &names, atoms, host)?;
        assert_eq!(w1, w2, "non-deterministic Wasm output for {host:?}");
        assert!(
            w1.len() < MAX_KERNEL_WASM_BYTES,
            "kernel Wasm binary too large for {host:?}: {} bytes",
            w1.len()
        );
        validate_wasm_binary(&w1)?;
        eprintln!("[wasm-size] kernel(64) {host:?}: {} bytes", w1.len());
    }

    // Dead WASI import & helper pruning checks.
    let wat_wasi_int = lower_wat(&z, &names, atoms, WasmHost::Wasi)?;
    assert!(!wat_wasi_int.contains("proc_exit"));
    assert!(!wat_wasi_int.contains("(func $write_str"));
    assert!(wat_wasi_int.contains("fd_write"));

    let (z_str, n_str, a_str) = build_str_kernel_zir()?;
    let wat_str = lower_wat(&z_str, &n_str, a_str, WasmHost::Wasi)?;
    assert!(wat_str.contains("(func $write_str"));
    assert!(!wat_str.contains("proc_exit"));
    let bin_str = compile_wasm(&z_str, &n_str, a_str, WasmHost::Wasi)?;
    assert!(bin_str.len() < MAX_KERNEL_WASM_BYTES);
    validate_wasm_binary(&bin_str)?;

    // CLI WASI module without ports prunes unused `fd_write` and `$write_str` while keeping `proc_exit`.
    let (z_cli, n_cli, a_cli) = build_cli_wasi_zir()?;
    let wat_cli = lower_wat(&z_cli, &n_cli, a_cli, WasmHost::Wasi)?;
    assert!(wat_cli.contains("proc_exit"));
    assert!(!wat_cli.contains("fd_write"));
    assert!(!wat_cli.contains("(func $write_str"));
    let bin_cli = compile_wasm(&z_cli, &n_cli, a_cli, WasmHost::Wasi)?;
    assert!(bin_cli.len() < MAX_KERNEL_WASM_BYTES);
    validate_wasm_binary(&bin_cli)?;

    // `@cryptosafe` isolation must fail closed in Wasm lowering.
    let mut z_cs = z;
    z_cs.cryptosafe_funcs.push(FuncId(0));
    assert!(matches!(
        lower_wat(&z_cs, &names, atoms, WasmHost::Standalone),
        Err(WasmLowerError::Invalid("cryptosafe lowering unavailable"))
    ));
    Ok(())
}

#[test]
fn pmu_linear_wasm_wat_emission_scaling() -> TestRes {
    let rep = check_scaling_allocating(
        "wasm_linear_wat_emission",
        64,
        RUNS,
        build_linear_add_zir,
        |(z, names, atoms)| {
            let wat = match lower_wat(z, names, *atoms, WasmHost::Wasi) {
                Ok(w) => w,
                Err(_) => return 0usize,
            };
            black_box(wat.len())
        },
    )?;
    assert_bytes_ratio(&rep, BytesExpectation::MustAllocate)?;
    assert_linear_report("wasm_linear_wat_emission", &rep)
}

#[test]
fn pmu_o1_expect_zero_wasm_header_probe() -> TestRes {
    let (z, names, atoms) = build_linear_add_zir(16);
    let bin = compile_wasm(&z, &names, atoms, WasmHost::Standalone)?;
    let rep = check_scaling(
        "wasm_o1_header_probe",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..1024usize {
                let hdr_ok = usize::from(bin.len() >= 8 && bin[..8] == WASM_MAGIC_VERSION);
                let (sec_len, _) = decode_uleb128(&bin[9..]).unwrap_or((0, 0));
                acc = acc.wrapping_add(hdr_ok ^ sec_len ^ (i & 1) ^ (n & 1));
            }
            black_box(acc)
        },
    )?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    assert_work_expectation(
        &rep,
        WorkExpectation::Sublinear {
            max_ratio: O1_MAX_RATIO,
        },
    )?;
    eprintln!(
        "[bench] wasm_o1_header_probe: {:?} work={:.2}x ({} -> {}) bytes={} -> {}",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_err = check_scaling(
        "wasm_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 1);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed with WorkLimitExceeded, got {quad_err:?}"
    );

    let rep = check_scaling(
        "wasm_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_err = assert_bytes_ratio(&rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}

#[test]
fn wasm_entry_type_abi_matrix_standalone_and_wasi() -> TestRes {
    let sp = Span::synthetic();
    let mut names = Interner::new();
    let main_sym = names.intern("main");
    let atoms = AtomTable::from_interner(&mut names);
    let f64_1 = ConstVal::F64(zed_num::CanonF64::new(1.0));
    let map_ty = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    for (ty, cv, browser_ok, wasi_ok) in [
        (ZirType::F32, f64_1, true, false),
        (ZirType::Unit, ConstVal::Unit, true, true),
        (ZirType::Bool, ConstVal::Bool(true), true, true),
        (ZirType::Str, ConstVal::Str("hi".into()), true, true),
        (ZirType::Unknown, ConstVal::Int(1.into()), true, true),
        (
            ZirType::Atom(Some(main_sym)),
            ConstVal::Atom(main_sym),
            true,
            false,
        ),
        (
            ZirType::Tuple(vec![ZirType::Int]),
            ConstVal::Unit,
            true,
            false,
        ),
        (map_ty, ConstVal::Unit, false, false),
    ] {
        let mut b2 = ModuleBuilder::new();
        let (r, _) = b2.create_region(RegionKind::Function, &[])?;
        let (_, v) = b2.emit_const(r, cv, EdgeFact::typed(ty), sp)?;
        b2.set_region_results(r, &[v])?;
        let f = b2.add_function(main_sym, r, true, sp)?;
        let mut z2 = b2.finish();
        z2.entry = Some(f);
        assert_eq!(
            lower_wat(&z2, &names, atoms, WasmHost::Standalone).is_ok(),
            browser_ok
        );
        assert_eq!(
            lower_wat(&z2, &names, atoms, WasmHost::Wasi).is_ok(),
            wasi_ok
        );
    }
    Ok(())
}

#[test]
fn root_i64_jit_and_aot_object_lowering_parity() -> Result<(), Box<dyn std::error::Error>> {
    use zed_codegen::{CodegenError, OptLevel, emit_object, eval_i64_jit};
    use zed_zir::{ZirGraph, ZirNode, ZirOp, ZirRegion};

    let g = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(10),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstBool(true),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![zed_zir::NodeId(0), zed_zir::NodeId(1)],
                },
                ZirNode {
                    op: ZirOp::ConstI64(3),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::SubI64,
                    inputs: vec![zed_zir::NodeId(2), zed_zir::NodeId(3)],
                },
                ZirNode {
                    op: ZirOp::MulI64,
                    inputs: vec![zed_zir::NodeId(4), zed_zir::NodeId(3)],
                },
            ],
            result: Some(zed_zir::NodeId(5)),
        }],
    };
    assert_eq!(eval_i64_jit(&g, OptLevel::Fast)?, 24);
    assert!(!emit_object(&g, OptLevel::Fast)?.is_empty());

    let ovf_g = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(i64::MAX),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(1),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![zed_zir::NodeId(0), zed_zir::NodeId(1)],
                },
            ],
            result: Some(zed_zir::NodeId(2)),
        }],
    };
    assert!(eval_i64_jit(&ovf_g, OptLevel::Fast).is_err());

    let bad_g = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::ConstI64(1),
                inputs: vec![],
            }],
            result: None,
        }],
    };
    assert!(matches!(
        eval_i64_jit(&bad_g, OptLevel::Fast),
        Err(CodegenError::MissingResult)
    ));
    Ok(())
}
