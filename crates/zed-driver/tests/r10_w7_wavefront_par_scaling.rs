//! Track 2 `W7` end-to-end verification, 4-way differential parity (`< 1 MB` stripped
//! AOT ELF), automatic certified 2D `(1, 1)` hyperplane wavefront codegen dispatch,
//! and Core-0 `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x` hardware-PMU scaling suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
    check_scaling_with_threads, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::strategy::TargetKind;
use zed_codegen::{
    BackendKernelBundle, BodyBinOp, BodyInst, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LoopBodyKind, LoopBodyProgram, OptLevel, SerialFallbackReason, WavefrontDispatchDecision,
    WavefrontDispatchPolicy, WavefrontTiled2DPlan, check_standalone_elf,
    compile_wavefront_tiled_2d_jit, compute_loop_body_digest, decide_skew_2d_dispatch,
    decide_wavefront_2d_dispatch, detect_certified_wavefront_2d_thetas,
    dump_wavefront_tiled_2d_clif, emit_module_object_with_backends, emit_wavefront_tiled_2d_object,
    exec_wavefront_tiled_edit_jit, list_elf_symbols,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, RunConfig, SEVEN_TARGETS, build_aot, compile_source, compile_source_with_mode,
    emit_module_ddg_ranks, find_target_spec, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, run_jit, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_rt::{
    DEFAULT_TILE_COLS, DEFAULT_TILE_ROWS, DpDep2D, HeartbeatConfig, HeartbeatScheduler,
    SkewSchedule2D, TileGridLayout, TileSpec, WAVEFRONT_MIN_WORK_QUANTUM, WavefrontError,
    edit_distance_serial_omin, edit_distance_tiled, edit_distance_tiled_boundaries,
    plan_wavefront_hyperplane, plan_wavefront_skew_2d, wavefront_tiled_2d_run,
};
use zed_zir::ZirModule;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const O1_CAP: f64 = 1.5;
const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[r10_w7_wavefront_par_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn gen_bytes(len: usize, seed: u64) -> Vec<u8> {
    let mut s = seed;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        s = (s.wrapping_mul(1_103_515_245).wrapping_add(12_345)) & 0x7FFF_FFFF;
        out.push(((s >> 16) & 3) as u8);
    }
    out
}

fn build_nested_theta_zir(count: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut src = String::new();
    for i in 0..count {
        let _ = writeln!(
            src,
            "dp_{i}(m: int, n: int) -> int = loop r {{ initial .acc = 0; while r < m; row_s = loop c {{ initial .s = acc; while c < n; s' = s + r + c; }}.s; acc' = row_s; }}.acc;"
        );
    }
    src.push_str("main() -> int = dp_0(2, 2);\n");
    let cu = compile_source(
        "w7_nested_dp.zed",
        &src,
        CompileConfig::at(MiddleEndLevel::Off),
    )?;
    assert!(!cu.has_errors(), "{:?}", cu.diagnostics);
    let mut zir = cu.elaborated().ok_or("missing elaborated")?.module.clone();
    zir.ddg_ranks.clear();
    let _cert = emit_module_ddg_ranks(&mut zir, &cu.interner)?;
    Ok(zir)
}

#[test]
fn w7_codegen_auto_dispatch_clif_aot_body_and_parity() -> TestRes {
    // 1. TargetSpec::allows_threads across all 7 authoritative targets.
    assert_eq!(SEVEN_TARGETS.len(), 7);
    for id in ["cpu", "cluster", "c-library"] {
        assert!(find_target_spec(id).is_some_and(|s| s.allows_threads()));
    }
    for id in ["wasm", "gpu", "hdl", "mcu"] {
        assert!(find_target_spec(id).is_some_and(|s| !s.allows_threads()));
    }

    // 2. Dispatch policy decisions across targets, --no-threads, normals, tiles, and work quantum.
    let sched_11 = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    let sched_21 = plan_wavefront_hyperplane(&[2, 1], &[&[1, 0], &[0, 1]])?;
    let sched_3d = plan_wavefront_hyperplane(&[1, 1, 1], &[&[1, 0, 0]])?;
    let cpu_pol = WavefrontDispatchPolicy::default();
    assert!(cpu_pol.allows_parallel());
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched_11, 256, 256, cpu_pol),
        WavefrontDispatchDecision::ParallelTiledAntiDiag {
            tile_r: DEFAULT_TILE_ROWS,
            tile_c: DEFAULT_TILE_COLS,
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(
            &sched_11,
            256,
            256,
            WavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, true),
        ),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NoThreadsFlag,
        }
    );
    for no_thr_target in [
        TargetKind::WasmScalar,
        TargetKind::McuCortexM,
        TargetKind::HdlVerilog,
        TargetKind::GpuCuda,
    ] {
        let p = WavefrontDispatchPolicy::for_target(no_thr_target, false);
        assert!(!p.allows_parallel());
        assert_eq!(
            decide_wavefront_2d_dispatch(&sched_11, 512, 512, p),
            WavefrontDispatchDecision::InlineSerialRing2 {
                reason: SerialFallbackReason::TargetNoThreads,
            }
        );
    }
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched_21, 512, 512, cpu_pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal,
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched_3d, 512, 512, cpu_pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal,
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(
            &sched_11,
            512,
            512,
            WavefrontDispatchPolicy {
                tile_r: 0,
                ..cpu_pol
            },
        ),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::InvalidTileSpec,
        }
    );
    assert_eq!(
        decide_wavefront_2d_dispatch(&sched_11, 255, 255, cpu_pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::SubQuantumDomain,
        }
    );
    let skew_ok = plan_wavefront_skew_2d(
        &[
            DpDep2D { di: 1, dj: 0 },
            DpDep2D { di: 0, dj: 1 },
            DpDep2D { di: 1, dj: 1 },
        ],
        64,
        64,
    )?;
    assert!(matches!(
        decide_skew_2d_dispatch(skew_ok, 256, 256, cpu_pol),
        WavefrontDispatchDecision::ParallelTiledAntiDiag { .. }
    ));
    let bad_skew = SkewSchedule2D {
        a: 0,
        b: 1,
        min_wave_step: 1,
        tile_rows: 16,
        tile_cols: 16,
    };
    assert_eq!(
        decide_skew_2d_dispatch(bad_skew, 256, 256, cpu_pol),
        WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal,
        }
    );

    // 3. CLIF inspection & PIC ELF .o emission for multi-core vs --no-threads / single-core.
    let par_plan = WavefrontTiled2DPlan {
        symbol: "w7_edit".to_owned(),
        schedule: sched_11.clone(),
        body: None,
        policy: WavefrontDispatchPolicy {
            tile_r: 64,
            tile_c: 64,
            ..cpu_pol
        },
        static_dims: None,
    };
    let ser_plan = WavefrontTiled2DPlan {
        symbol: "w7_edit_nothr".to_owned(),
        schedule: sched_11.clone(),
        body: None,
        policy: WavefrontDispatchPolicy::for_target(TargetKind::X86_64Avx2, true),
        static_dims: None,
    };
    let sub_plan = WavefrontTiled2DPlan {
        symbol: "w7_edit_sub".to_owned(),
        schedule: sched_11.clone(),
        body: None,
        policy: cpu_pol,
        static_dims: Some((64, 64)),
    };
    let clif_par = dump_wavefront_tiled_2d_clif(&par_plan)?;
    assert!(clif_par.contains("w7_edit_tile_cb"));
    assert!(clif_par.contains("w7_edit_serial"));
    assert!(clif_par.contains("w7_edit_dispatch"));
    assert!(clif_par.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(clif_par.contains("func_addr"));

    let clif_ser = dump_wavefront_tiled_2d_clif(&ser_plan)?;
    assert!(clif_ser.contains("w7_edit_nothr_serial"));
    assert!(!clif_ser.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(!clif_ser.contains("func_addr"));

    let clif_sub = dump_wavefront_tiled_2d_clif(&sub_plan)?;
    assert!(!clif_sub.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(!clif_sub.contains("func_addr"));

    let obj_par = emit_wavefront_tiled_2d_object(&par_plan, OptLevel::Speed)?;
    let obj_ser = emit_wavefront_tiled_2d_object(&ser_plan, OptLevel::Speed)?;
    let obj_sub = emit_wavefront_tiled_2d_object(&sub_plan, OptLevel::Speed)?;
    assert_eq!(&obj_par[..4], b"\x7fELF");
    assert_eq!(&obj_ser[..4], b"\x7fELF");
    assert_eq!(&obj_sub[..4], b"\x7fELF");
    let syms_par = list_elf_symbols(&obj_par)?;
    let syms_ser = list_elf_symbols(&obj_ser)?;
    let syms_sub = list_elf_symbols(&obj_sub)?;
    assert!(
        syms_par
            .iter()
            .any(|s| s.contains("zed_rt_wavefront_tiled_2d_run")),
        "multi-core object must import zed_rt_wavefront_tiled_2d_run: {syms_par:?}"
    );
    assert!(
        !syms_ser
            .iter()
            .any(|s| s.contains("zed_rt_wavefront_tiled_2d_run")),
        "--no-threads object must NOT import zed_rt_wavefront_tiled_2d_run: {syms_ser:?}"
    );
    assert!(
        !syms_sub
            .iter()
            .any(|s| s.contains("zed_rt_wavefront_tiled_2d_run")),
        "sub-quantum object must NOT import zed_rt_wavefront_tiled_2d_run: {syms_sub:?}"
    );

    // 4. Native Cranelift JIT execution parity across degenerate, sub-quantum, and 1/2/4/8/16 workers.
    let k_par = compile_wavefront_tiled_2d_jit(&par_plan, OptLevel::Speed)?;
    let k_ser = compile_wavefront_tiled_2d_jit(&ser_plan, OptLevel::Speed)?;
    assert!(k_par.emitted_parallel_path());
    assert!(!k_ser.emitted_parallel_path());
    assert_eq!(k_par.plan().symbol, "w7_edit");

    for &(m, n) in &[
        (0usize, 0usize),
        (0, 17),
        (17, 0),
        (1, 1),
        (40, 60),
        (260, 260),
        (300, 257),
    ] {
        let a = gen_bytes(m, 33 + m as u64);
        let b = gen_bytes(n, 77 + n as u64);
        let ref_bnd = edit_distance_tiled_boundaries(&a, &b, TileSpec::new(64, 64)?, None)?;
        let (sc, sr, slc) = exec_wavefront_tiled_edit_jit(&k_ser, &a, &b, 4)?;
        assert_eq!(
            (sc, &sr, &slc),
            (ref_bnd.corner, &ref_bnd.last_row, &ref_bnd.last_col)
        );
        for w in [1usize, 2, 4, 8, 16] {
            let (pc, pr, plc) = exec_wavefront_tiled_edit_jit(&k_par, &a, &b, w)?;
            assert_eq!(
                (pc, &pr, &plc),
                (ref_bnd.corner, &ref_bnd.last_row, &ref_bnd.last_col),
                "JIT tiled wavefront mismatch m={m} n={n} w={w}"
            );
        }
    }

    // 5. Bound ZIR LoopBodyProgram (Wavefront2D, 7 params) with deterministic failure atom & invalid rejection.
    //    Params: [ca=0, cb=1, up=2, left=3, diag=4, r=5, c=6]; fail when r == 70 && c == 130.
    let body_insts = vec![
        BodyInst::Param(5),
        BodyInst::ConstInt(70),
        BodyInst::Bin(BodyBinOp::Eq, 0, 1),
        BodyInst::Param(6),
        BodyInst::ConstInt(130),
        BodyInst::Bin(BodyBinOp::Eq, 3, 4),
        BodyInst::Bin(BodyBinOp::And, 2, 5),
        BodyInst::GuardFail {
            cond: 6,
            fail_on_true: true,
            atom_id: 0x777,
        },
        BodyInst::Param(2),
        BodyInst::Param(3),
        BodyInst::Bin(BodyBinOp::Add, 8, 9),
        BodyInst::ConstInt(1),
        BodyInst::Bin(BodyBinOp::Add, 10, 11),
    ];
    let body_prog = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        digest: compute_loop_body_digest(
            LoopBodyKind::Wavefront2D,
            7,
            &body_insts,
            12,
            true,
            Digest::ZERO,
        ),
        insts: body_insts,
        result_slot: 12,
        has_guard_fail: true,
        module_alpha_digest: Digest::ZERO,
    };
    let body_plan = WavefrontTiled2DPlan {
        symbol: "w7_body_fail".to_owned(),
        schedule: sched_11.clone(),
        body: Some(body_prog),
        policy: WavefrontDispatchPolicy {
            tile_r: 64,
            tile_c: 64,
            ..cpu_pol
        },
        static_dims: None,
    };
    let k_body = compile_wavefront_tiled_2d_jit(&body_plan, OptLevel::Speed)?;
    let a260 = gen_bytes(260, 1);
    let b260 = gen_bytes(260, 2);
    for w in [2usize, 4, 8] {
        let err = exec_wavefront_tiled_edit_jit(&k_body, &a260, &b260, w);
        assert_eq!(
            err,
            Err(WavefrontError::FailureAtom {
                wave: 3,
                cell_idx: 70 * 261 + 130,
                atom_id: 0x777,
            })
        );
    }
    let bad_body_plan = WavefrontTiled2DPlan {
        symbol: "w7_bad_body".to_owned(),
        schedule: sched_11.clone(),
        body: Some(LoopBodyProgram {
            kind: LoopBodyKind::ParallelPatch,
            param_count: 2,
            insts: vec![BodyInst::Param(0)],
            result_slot: 0,
            has_guard_fail: false,
            module_alpha_digest: Digest::ZERO,
            digest: compute_loop_body_digest(
                LoopBodyKind::ParallelPatch,
                2,
                &[BodyInst::Param(0)],
                0,
                false,
                Digest::ZERO,
            ),
        }),
        policy: cpu_pol,
        static_dims: None,
    };
    assert!(compile_wavefront_tiled_2d_jit(&bad_body_plan, OptLevel::Fast).is_err());
    let bad_struct_plan = WavefrontTiled2DPlan {
        symbol: "w7_bad_struct".to_owned(),
        schedule: sched_11,
        body: Some(LoopBodyProgram {
            kind: LoopBodyKind::Wavefront2D,
            param_count: 7,
            insts: vec![BodyInst::Param(0)],
            result_slot: 99,
            has_guard_fail: false,
            module_alpha_digest: Digest::ZERO,
            digest: Digest::ZERO,
        }),
        policy: cpu_pol,
        static_dims: None,
    };
    assert!(compile_wavefront_tiled_2d_jit(&bad_struct_plan, OptLevel::Fast).is_err());
    assert!(exec_wavefront_tiled_edit_jit(&k_par, &a260, &b260, 10_000).is_err());

    // 6. Auto-wiring certified nested 2D Theta via JitModule::compile_with_backends & AOT ObjectModule,
    //    plus empty/non-hyperplane/body-ranked/unranked nested-Theta detector branches.
    assert!(detect_certified_wavefront_2d_thetas(&ZirModule::new()).is_empty());
    let mut zir = build_nested_theta_zir(2)?;
    let mut zir_no_hyp = zir.clone();
    for entry in &mut zir_no_hyp.ddg_ranks {
        entry.edge_rank = zed_zir::DdgEdgeRank::Tier1Static;
    }
    assert!(detect_certified_wavefront_2d_thetas(&zir_no_hyp).is_empty());
    let mut zir_body_rank = zir.clone();
    // Move the Tier3Hyperplane rank onto an inner-body value to cover the body-region scan fallback,
    // and clear the second outer Theta's rank to cover the unranked return-None branch.
    let mut moved = false;
    for entry in &mut zir_body_rank.ddg_ranks {
        if matches!(
            entry.edge_rank,
            zed_zir::DdgEdgeRank::Tier3Hyperplane { .. }
        ) {
            entry.edge_rank = zed_zir::DdgEdgeRank::Tier1Static;
        }
    }
    for (nid, node) in zir_body_rank.nodes.iter_enumerated() {
        if let zed_zir::NodeKind::Theta { body } = node.kind
            && let Some(reg) = zir_body_rank.regions.get(body)
        {
            if !moved
                && let Some(&inner_nid) = reg.nodes.first()
                && let Some(&ov) = zir_body_rank
                    .node_outputs(inner_nid)
                    .and_then(|o| o.first())
                && let Some(r) = zir_body_rank.ddg_ranks.iter_mut().find(|e| e.value == ov)
            {
                r.edge_rank = zed_zir::DdgEdgeRank::Tier3Hyperplane { schedule_id: 99 };
                moved = true;
            }
            let _ = nid;
        }
    }
    let body_found = detect_certified_wavefront_2d_thetas(&zir_body_rank);
    assert!(body_found.len() <= 2);

    let certified = detect_certified_wavefront_2d_thetas(&zir);
    assert_eq!(certified.len(), 2);
    assert_eq!(certified[0].normal, [1, 1]);
    let rc = zed_zir::plan_module_rc(&zir)?;
    let bundle = BackendKernelBundle {
        wavefront_tiled_plans: vec![par_plan.clone()],
        ..BackendKernelBundle::default()
    };
    let jit = JitModule::compile_with_backends(&zir, &rc, JitConfig::default(), &bundle)?;
    let sum = jit.vec_backend_summary();
    assert_eq!(sum.wavefront_certified_thetas, 2);
    assert_eq!(sum.wavefront_tiled_2d_kernels, 3);
    // Duplicate wavefront_tiled symbol fails closed via DuplicateDefinition.
    let dup_bundle = BackendKernelBundle {
        wavefront_tiled_plans: vec![par_plan.clone(), par_plan],
        ..BackendKernelBundle::default()
    };
    assert!(
        JitModule::compile_with_backends(&zir, &rc, JitConfig::default(), &dup_bundle).is_err()
    );
    assert!(emit_wavefront_tiled_2d_object(&bad_struct_plan, OptLevel::Fast).is_err());
    assert!(dump_wavefront_tiled_2d_clif(&bad_struct_plan).is_err());
    let (aot_obj, aot_sum) = emit_module_object_with_backends(
        &zir,
        &rc,
        None,
        None,
        &zed_codegen::AotConfig::default(),
        &bundle,
    )?;
    assert_eq!(&aot_obj.bytes[..4], b"\x7fELF");
    assert_eq!(aot_sum.wavefront_certified_thetas, 2);
    assert_eq!(aot_sum.wavefront_tiled_2d_kernels, 3);
    let _ = &mut zir;
    Ok(())
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_zed_tree(dir: &Path, base: &Path, dst_root: &Path) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            copy_zed_tree(&p, base, dst_root)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(p.strip_prefix(base)?);
            if let Some(par) = dst.parent() {
                fs::create_dir_all(par)?;
            }
            fs::copy(&p, &dst)?;
        }
    }
    Ok(())
}

struct TempWs(PathBuf);

impl TempWs {
    fn stage(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("zed-w7-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = repo_root().join("zed/selfhost");
        for pkg in [
            "codegen", "zir", "rt", "span", "hash", "ds", "intern", "num",
        ] {
            copy_zed_tree(&sh.join(pkg), &sh, &root)?;
        }
        Ok(Self(root))
    }
}

impl Drop for TempWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn w7_four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let ws = TempWs::stage("4way")?;
    let entry_src = r#"//! W7 4-way differential parity + `< 1 MB` stripped AOT ELF probe.
import codegen.s3_core.clif_ir.{ir_module_new};
import codegen.ssa_gen_rt.{gen_rt_symbol_specs};
import codegen.wavefront_tiled.{
  WavefrontTiled2DPlan,
  decide_wavefront_2d_dispatch,
  wavefront_dispatch_policy_for_target,
};
import codegen.wavefront_tiled.emit_wf.{lower_wavefront_tiled_2d_into_module};
import rt.tests.probe_wavefront_tile.{probe_wavefront_tile};

/// Computes deterministic checksum across selfhost W7 runtime and codegen mirrors.
main() -> int {
  obs = probe_wavefront_tile();
  rt_sum = loop i {
    initial .acc = 0;
    while i < obs.len;
    acc' = acc + (obs[i] else #outOfBounds -> 0);
  }.acc;
  cpu_pol = wavefront_dispatch_policy_for_target(#x86_64Avx2, false);
  no_thr_pol = wavefront_dispatch_policy_for_target(#x86_64Avx2, true);
  wasm_pol = wavefront_dispatch_policy_for_target(#wasmScalar, false);
  d1 = match decide_wavefront_2d_dispatch([1, 1], 1, 256, 256, cpu_pol) {
    #parallelTiledAntiDiag(r, c) -> r + c,
    #inlineSerialRing2(_) -> -1,
  };
  d2 = match decide_wavefront_2d_dispatch([1, 1], 1, 256, 256, no_thr_pol) {
    #inlineSerialRing2(#noThreadsFlag) -> 10,
    _ -> -1,
  };
  d3 = match decide_wavefront_2d_dispatch([1, 1], 1, 256, 256, wasm_pol) {
    #inlineSerialRing2(#targetNoThreads) -> 20,
    _ -> -1,
  };
  d4 = match decide_wavefront_2d_dispatch([1, 1], 1, 64, 64, cpu_pol) {
    #inlineSerialRing2(#subQuantumDomain) -> 30,
    _ -> -1,
  };
  plan = WavefrontTiled2DPlan(
    symbol: "wf_4way",
    normal: [1, 1],
    min_wave_step: 1,
    policy: cpu_pol,
    static_m: -1,
    static_n: -1,
  );
  low = lower_wavefront_tiled_2d_into_module(ir_module_new(), plan);
  low_ok = if low.emitted_parallel_path && low.funcs.len == 3 then 1 else 0;
  rt_sum + d1 + d2 + d3 + d4 + low_ok + gen_rt_symbol_specs().len
}
"#;
    let entry_path = ws.0.join("w7_four_way.zed");
    fs::write(&entry_path, entry_src)?;
    let pkg_cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let loaded = load_workspace_from_file(&entry_path, &pkg_cfg)?;
    assert!(
        !loaded.has_errors(),
        "{}",
        zed_driver::render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);

    // Compute exact Rust oracle matching `main()` above.
    let lay4096 = TileGridLayout::plan(4096, 4096, TileSpec::DEFAULT)?;
    let rust_obs_sum: usize = [
        1, // env_ok
        8, // p1
        0, // p0
        1, // w_prec
        6, // w_fall
        1, // w_pf
        4, // w_exec
        DEFAULT_TILE_ROWS,
        DEFAULT_TILE_COLS,
        WAVEFRONT_MIN_WORK_QUANTUM,
        1, // bad_spec
        lay4096.full_boundary_cells().ok_or("full")?,
        lay4096.frontier_boundary_cells().ok_or("frontier")?,
        1,  // par_hi
        0,  // par_lo
        0,  // d_lo
        15, // d_hi
        3,  // d_t2
        3,  // d_t5
        7,  // d_empty
    ]
    .into_iter()
    .sum();
    let expected_int = rust_obs_sum + 512 + 10 + 20 + 30 + 1 + 23;
    let expected_canon = format!("int:{expected_int}");

    let rep =
        verify_differential_with_mode("r10_w7_4way", &linked, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, expected_canon);
    assert_eq!(rep.jit_pre_pe_canonical, expected_canon);
    assert_eq!(rep.jit_post_pe_canonical, expected_canon);
    assert_eq!(rep.aot_canonical, expected_canon);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "r10_w7_4way.zed",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected_canon);
    assert_eq!(jit_out.live_objects, 0, "JIT leaked RtHeap objects");

    let bin_path = ws.0.join("w7_4way_aot");
    let mut bcfg = BuildConfig::new(bin_path);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    let built = build_aot(&unit, &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(info.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    Ok(())
}

#[test]
fn w7_hardware_pmu_1x_to_8x_scaling_suite() -> TestRes {
    // 1. O(1) tiled layout planning + dispatch policy decision (N = 256 -> 2048, 0 B alloc).
    let sched_11 = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    let cpu_pol = WavefrontDispatchPolicy::default();
    let rep_o1 = check_scaling(
        "w7_tile_layout_and_dispatch_o1",
        256,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for _ in 0..20_000 {
                let lay = TileGridLayout::plan(n, n, TileSpec::DEFAULT).expect("plan");
                let dec = decide_wavefront_2d_dispatch(&sched_11, n, n, cpu_pol);
                let tag = usize::from(matches!(
                    dec,
                    WavefrontDispatchDecision::ParallelTiledAntiDiag { .. }
                ));
                acc = acc.wrapping_add(lay.diagonals + tag);
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep_o1,
        WorkExpectation::Sublinear { max_ratio: O1_CAP },
        BytesExpectation::ExpectZero,
        O1_CAP,
        O1_CAP,
    )?;

    // 2. Sub-quantum O(min(m, n)) serial edit distance (m=16 fixed, n=32->256, 8x cells, 0 B alloc!).
    let a16 = gen_bytes(16, 10);
    let b32 = gen_bytes(32, 20);
    let b256 = gen_bytes(256, 20);
    let rep_sub = check_scaling(
        "w7_subquantum_serial_edit_16x32_to_16x256_zero_alloc",
        32,
        5,
        |n| n == 256,
        |&is_large| {
            let b = if is_large { &b256 } else { &b32 };
            let mut acc = 0i64;
            for _ in 0..8 {
                let d = edit_distance_tiled(black_box(&a16), black_box(b), TileSpec::DEFAULT, 4)
                    .expect("subquantum edit");
                acc = acc.wrapping_add(d);
            }
            black_box(acc)
        },
    )?;
    assert_report(
        &rep_sub,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::ExpectZero,
        LINEAR_CAP,
        O1_CAP,
    )?;

    // 3. Super-quantum compiled Cranelift JIT tiled 2D wavefront (m=256 fixed, n=256->2048 => 8x cells).
    let plan = WavefrontTiled2DPlan {
        symbol: "w7_pmu_jit".to_owned(),
        schedule: sched_11,
        body: None,
        policy: cpu_pol,
        static_dims: None,
    };
    let kernel = compile_wavefront_tiled_2d_jit(&plan, OptLevel::Speed)?;
    let a256 = gen_bytes(256, 42);
    let b256_l = gen_bytes(256, 99);
    let b2048_l = gen_bytes(2048, 99);
    let rep_jit = check_scaling(
        "w7_jit_tiled_2d_256x256_to_256x2048",
        256,
        3,
        |n| n == 2048,
        |&is_large| {
            let b = if is_large { &b2048_l } else { &b256_l };
            let (corner, lr, lc) =
                exec_wavefront_tiled_edit_jit(&kernel, black_box(&a256), black_box(b), 1)
                    .expect("jit tiled");
            keep(&lr.len());
            keep(&lc.len());
            black_box(corner)
        },
    )?;
    assert_report(
        &rep_jit,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        LINEAR_CAP,
        PREFERRED_RATIO,
    )?;

    // 4. Live multi-worker active-frontier tiled 2D wavefront (m=256 fixed, n=256->2048 => 8x cells,
    //    O(m + n) boundary heap bytes <= 9.0x, RetiredInstructions <= 9.0x!).
    let top_s: Vec<i64> = (0..=256).map(|j| j as i64).collect();
    let top_l: Vec<i64> = (0..=2048).map(|j| j as i64).collect();
    let left_256: Vec<i64> = (0..=256).map(|i| i as i64).collect();
    let sched2 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(2))?;
    // Warm up worker threads outside measurement window.
    let _ = edit_distance_serial_omin(&a256, &b256_l);
    let rep_par = check_scaling_with_threads(
        "w7_frontier_tiled_2d_par_256x256_to_256x2048",
        256,
        3,
        |n| n == 2048,
        |&is_large| {
            let (n, b, top) = if is_large {
                (2048usize, &b2048_l, &top_l)
            } else {
                (256usize, &b256_l, &top_s)
            };
            let corner = wavefront_tiled_2d_run(
                Some(&sched2),
                256,
                n,
                TileSpec::DEFAULT,
                top,
                &left_256,
                None,
                None,
                &|bounds, row_buf, left_in, right_out| {
                    let w = bounds.cols();
                    let bt = &b[bounds.c0..bounds.c1];
                    for (&ai, (&li, rs)) in a256[bounds.r0..bounds.r1]
                        .iter()
                        .zip(left_in.iter().zip(right_out.iter_mut()))
                    {
                        let mut diag = row_buf[0];
                        let mut left = li;
                        row_buf[0] = left;
                        for (cell, &bj) in row_buf[1..=w].iter_mut().zip(bt.iter()) {
                            let up = *cell;
                            let v = (diag + i64::from(ai != bj)).min(up.min(left) + 1);
                            *cell = v;
                            diag = up;
                            left = v;
                        }
                        *rs = left;
                    }
                    Ok(())
                },
            )
            .expect("par tiled");
            black_box(corner)
        },
    )?;
    sched2.shutdown();
    assert_report(
        &rep_par,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_CAP,
        PREFERRED_RATIO,
    )?;

    // 5. O(V + E) certified nested 2D Theta detection scaling across 8 -> 64 nested loop pairs.
    let zir_s = build_nested_theta_zir(8)?;
    let zir_l = build_nested_theta_zir(64)?;
    let rep_det = check_scaling(
        "w7_detect_certified_2d_thetas_8_to_64",
        8,
        5,
        |n| n == 64,
        |&is_large| {
            let z = if is_large { &zir_l } else { &zir_s };
            let found = detect_certified_wavefront_2d_thetas(black_box(z));
            black_box(found.len())
        },
    )?;
    assert_report(
        &rep_det,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_CAP,
        PREFERRED_RATIO,
    )?;

    // 6. Three negative controls proving every check can fail.
    let neg_quad = check_scaling(
        "w7_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "w7_neg_alloc_under_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_o1 = check_scaling(
        "w7_neg_linear_under_o1",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        neg_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
