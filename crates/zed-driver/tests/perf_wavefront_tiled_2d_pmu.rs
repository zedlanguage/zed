//! 2D Wavefront Tiled Dispatch (`256x256` Ring-2 Lowering, Zero `zed_wf_auto_t*` Stubs),
//! Boundary Unswitching, 4-Way Stripped-ELF Parity, and Core-0 Hardware-PMU Scaling.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkMetric, assert_bytes_ratio, check_scaling,
    check_scaling_allocating, measure_with_threads,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::wavefront_tiled::{
    WavefrontTileRegion, classify_tile_region, extract_wavefront_2d_families,
    unswitch_wavefront_2d_interior_body,
};
use zed_codegen::{
    AotConfig, AotOutputMode, BodyBinOp, BodyInst, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, LoopBodyKind, LoopBodyProgram, OptLevel, WavefrontDispatchPolicy,
    WavefrontTiled2DPlan, compile_wavefront_tiled_2d_jit, compute_loop_body_digest,
    emit_module_object, eval_wavefront_2d_body_ref, exec_wavefront_tiled_edit_jit, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_rt::{
    DEFAULT_STACK_LIMIT, OwnedWord, RtContext, WavefrontError, plan_wavefront_hyperplane,
};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const WF_LIB_SRC: &str = r#"
local type Sym = int[0..=3];
local type U31 = int[0..=2147483647];
local gen_seq(len: int[0..=100000], seed: U31) = loop i {
  initial .syms: [Sym] = []; initial .state: U31 = seed; while i < len;
  s = bitAnd(state * 1103515245 + 12345, 2147483647);
  state' = s; syms' = syms.push(bitAnd(shr(s, 16), 3));
};
lev_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(min(d[i - 1][j] + 1, d[i][j - 1] + 1), d[i - 1][j - 1]
    + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1))
    with d[0][j in 0..=n] = j, d[i in 1..=m][0] = i;
  d[m][n] else #notFound -> 0
}
lcs_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = if (a[i - 1] else #outOfBounds -> 0)
    == (b[j - 1] else #outOfBounds -> 0) then d[i - 1][j - 1] + 1
    else max(d[i - 1][j], d[i][j - 1])
    with d[0][j in 0..=n] = 0, d[i in 1..=m][0] = 0;
  d[m][n] else #notFound -> 0
}
nw_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000],
  ms: int[-10..=10], mm: int[-10..=10], gap: int[-10..=10]) -> int {
  d[i in 1..=m][j in 1..=n] = max(max(d[i - 1][j] + gap, d[i][j - 1] + gap), d[i - 1][j - 1]
    + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then ms else mm))
    with d[0][j in 0..=n] = gap * j, d[i in 1..=m][0] = gap * i;
  d[m][n] else #notFound -> 0
}
make_seq(len: int[0..=100000], seed: U31) -> [Sym] = gen_seq(len, seed).syms;
"#;

const WF_CRYPTOSAFE_SRC: &str = "local type Sym = int[0..=3]; @cryptosafe \
local secret_lev(a: [Sym], b: [Sym], m: int[0..=64], n: int[0..=64]) -> int { \
  d[i in 1..=m][j in 1..=n] = min(min(d[i - 1][j] + 1, d[i][j - 1] + 1), d[i - 1][j - 1] \
    + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1)) \
    with d[0][j in 0..=n] = j, d[i in 1..=m][0] = i; d[m][n] else #notFound -> 0 } \
main() -> int = secret_lev([0, 1, 2, 3], [0, 2, 2, 1], 4, 4);";

const WF_LAG2_NEG_SRC: &str = "local lag2_dp(m: int[0..=32], n: int[0..=32]) -> int { \
  d[i in 2..=m][j in 1..=n] = min(d[i - 2][j] + 1, d[i][j - 1] + 1) \
  with d[0][j in 0..=n] = j, d[1][j in 0..=n] = j + 1, d[i in 2..=m][0] = i; \
  d[m][n] else #notFound -> 0 } main() -> int = lag2_dp(10, 10);";

const NEG_QUADRATIC_SRC: &str = "run_quad(n: int) -> int = loop i { initial acc = 0; while i < n; \
  inner = loop j { initial s = 0; while j < n; s' = s + ((i + j) mod 7); s' }; \
  acc' = acc + inner; acc' }; main() -> int = run_quad(16);";

const SUITE_MAIN: &str = "main() -> (int, int, int) { sa = gen_seq(24, 42); sb = gen_seq(20, sa.state); \
  (lev_2d(sa.syms, sb.syms, 24, 20), lcs_2d(sa.syms, sb.syms, 24, 20), \
  nw_2d(sa.syms, sb.syms, 24, 20, 2, -1, -2)) }";
const MULTI_MAIN: &str = "main() -> int { sa = gen_seq(300, 12345); sb = gen_seq(300, sa.state); \
  lev_2d(sa.syms, sb.syms, 300, 300) }";
fn with_main(body: &str) -> String {
    format!("{WF_LIB_SRC}\n{body}")
}

fn compile_unit(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(
        name,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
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

fn compile_jit(cu: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?)
}

fn emit_aot_obj(cu: &CompiledUnit) -> Result<zed_codegen::AotObject, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&cu.interner),
        &AotConfig {
            atoms: cu.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?)
}

fn assert_clean_aot_elf(
    cu: &CompiledUnit,
    tag: &str,
    threads: Option<&str>,
) -> Result<String, Box<dyn Error>> {
    let obj = emit_aot_obj(cu)?;
    assert!(
        !String::from_utf8_lossy(&obj.bytes).contains("zed_wf_auto_t"),
        "{tag}: stub emitted"
    );
    let tmp = std::env::temp_dir().join(format!("zed-wf2d-pmu-{tag}-{}", std::process::id()));
    let linked = link_executable(&obj, &LinkConfig::new(&tmp))?;
    let elf = fs::read(&linked.path)?;
    let report = inspect_elf64(&elf)?;
    assert!(linked.size_bytes <= MAX_STANDALONE_AOT_BYTES);
    assert_eq!(report.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    for sym in report.defined.iter().map(|s| s.name.as_str()) {
        let lower = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!lower.contains(bad), "{tag}: forbidden `{sym}`");
        }
    }
    let mut cmd = Command::new(&linked.path);
    if let Some(t) = threads {
        cmd.env("ZED_THREADS", t);
    }
    let out = cmd.output()?;
    let _ = fs::remove_file(&linked.path);
    assert!(
        out.status.success(),
        "{tag}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned())
}

#[test]
fn wf2d_zero_stubs_real_dispatch_and_cryptosafe_isolation() -> TestRes {
    let src = with_main(SUITE_MAIN);
    let cu = compile_unit("wf_suite.zed", &src)?;
    let res = cu.residual().ok_or("missing residual")?;
    let elab = cu.staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let pre_opt = analyze_module_opts(&elab.module, &elab.rc_plan, true);
    let post_opt = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, true);
    assert!(
        extract_wavefront_2d_families(&elab.module, &pre_opt).len() >= 3,
        "Pre-PE must extract >= 3 wavefront families"
    );
    assert!(
        extract_wavefront_2d_families(&res.residual_module, &post_opt).len() >= 3,
        "Post-PE must extract >= 3 wavefront families"
    );

    let obj = emit_aot_obj(&cu)?;
    let obj_text = String::from_utf8_lossy(&obj.bytes);
    assert!(obj_text.contains("zed_wf_fam_t"));
    assert!(obj_text.contains("zed_rt_wavefront_tiled_2d_family_run"));
    assert!(obj_text.contains("zed_rt_wavefront_tiled_2d_run"));
    assert!(!obj_text.contains("zed_wf_auto_t"), "dead stub leaked");

    for (name, nsrc) in [
        ("cryptosafe.zed", WF_CRYPTOSAFE_SRC),
        ("lag2.zed", WF_LAG2_NEG_SRC),
    ] {
        let neg = compile_unit(name, nsrc)?;
        let nres = neg.residual().ok_or("missing residual")?;
        let nopt = analyze_module_opts(&nres.residual_module, &nres.residual_rc_plan, true);
        assert!(extract_wavefront_2d_families(&nres.residual_module, &nopt).is_empty());
        let ntext = String::from_utf8_lossy(&emit_aot_obj(&neg)?.bytes).into_owned();
        assert!(!ntext.contains("zed_wf_fam_t"));
        assert!(!ntext.contains("zed_wf_auto_t"));
    }
    Ok(())
}

fn build_unswitch_guard_body() -> LoopBodyProgram {
    use BodyBinOp::{Add, Eq, Le, Lt, Ne, Or};
    use BodyInst::{Bin, ConstInt, GuardFail, Param, Select};
    let sel = |cond, then_val, else_val| Select {
        cond,
        then_val,
        else_val,
    };
    let mut insts: Vec<BodyInst> = (0..7).map(Param).collect();
    insts.extend([
        ConstInt(1),
        ConstInt(255),
        Bin(Eq, 0, 8),
        GuardFail {
            cond: 9,
            fail_on_true: true,
            atom_id: 7,
        },
        Bin(Le, 5, 7),
        Bin(Le, 6, 7),
        Bin(Or, 11, 12),
        Bin(Ne, 0, 1),
        Bin(Add, 4, 14),
        Bin(Lt, 2, 3),
        sel(16, 2, 3),
        Bin(Add, 17, 7),
        Bin(Lt, 15, 18),
        sel(19, 15, 18),
        ConstInt(3),
        Bin(Add, 20, 21),
        sel(13, 22, 20),
    ]);
    let digest =
        compute_loop_body_digest(LoopBodyKind::Wavefront2D, 7, &insts, 23, true, Digest::ZERO);
    LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        insts,
        result_slot: 23,
        has_guard_fail: true,
        module_alpha_digest: Digest::ZERO,
        digest,
    }
}

#[test]
fn wf2d_boundary_unswitching_preserves_live_guards_and_point_parity() -> TestRes {
    assert_eq!(classify_tile_region(0, 0), WavefrontTileRegion::Border);
    assert_eq!(classify_tile_region(0, 256), WavefrontTileRegion::Border);
    assert_eq!(classify_tile_region(256, 0), WavefrontTileRegion::Border);
    assert_eq!(
        classify_tile_region(256, 256),
        WavefrontTileRegion::Interior
    );

    let body = build_unswitch_guard_body();
    let uplan = unswitch_wavefront_2d_interior_body(&body);
    assert_eq!(
        (uplan.eliminated_boundary_cmps, uplan.eliminated_selects),
        (2, 1)
    );
    assert!(
        uplan
            .interior_body
            .as_ref()
            .ok_or("missing interior")?
            .has_guard_fail
    );

    let sched = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    let plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_unswitch_guard".to_owned(),
        schedule: sched,
        body: Some(body.clone()),
        policy: WavefrontDispatchPolicy {
            tile_r: 32,
            tile_c: 32,
            min_work_quantum: 64,
            ..WavefrontDispatchPolicy::default()
        },
        static_dims: None,
    };
    let jit = compile_wavefront_tiled_2d_jit(&plan, OptLevel::Speed)?;
    let a: Vec<u8> = (0..70usize).map(|i| ((i * 5 + 1) % 4) as u8).collect();
    let b: Vec<u8> = (0..70usize).map(|j| ((j * 3 + 2) % 4) as u8).collect();
    let (jit_corner, _, _) = exec_wavefront_tiled_edit_jit(&jit, &a, &b, 2)?;
    let ref_corner = eval_wavefront_2d_body_ref(&body, &a, &b)?;
    assert_eq!(jit_corner, ref_corner);

    let mut a_fail = a;
    a_fail[40] = 255;
    let err = exec_wavefront_tiled_edit_jit(&jit, &a_fail, &b, 2).unwrap_err();
    assert!(matches!(
        err,
        WavefrontError::FailureAtom { atom_id: 7, .. }
    ));
    Ok(())
}

#[test]
fn wf2d_four_way_parity_stripped_elf_and_thread_determinism() -> TestRes {
    let suite = with_main(SUITE_MAIN);
    for (name, src, tag) in [
        ("wf_suite.zed", suite.as_str(), "suite"),
        ("wf_crypto.zed", WF_CRYPTOSAFE_SRC, "crypto"),
    ] {
        let diff = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
        assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
        let cu = compile_unit(name, src)?;
        assert_eq!(
            diff.kernel_canonical,
            assert_clean_aot_elf(&cu, tag, Some("1"))?
        );
    }
    let mcu = compile_unit("wf_300.zed", &with_main(MULTI_MAIN))?;
    assert_eq!(
        assert_clean_aot_elf(&mcu, "300-t1", Some("1"))?,
        assert_clean_aot_elf(&mcu, "300-t4", Some("4"))?,
    );
    Ok(())
}

#[test]
fn wf2d_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let cu = compile_unit("wf_pmu.zed", &with_main(SUITE_MAIN))?;
    let jit = compile_jit(&cu)?;
    let (make_seq_fid, lev_fid) = (find_func(&cu, "make_seq")?, find_func(&cu, "lev_2d")?);
    let ctx = RefCell::new(RtContext::with_limits(
        DEFAULT_STACK_LIMIT,
        128 * 1024 * 1024,
    ));
    let n_word = OwnedWord::int(256);
    let seq_a = jit.call_func_owned(
        make_seq_fid,
        &mut ctx.borrow_mut(),
        &[&n_word, &OwnedWord::int(11)],
    )?;
    let seq_b = jit.call_func_owned(
        make_seq_fid,
        &mut ctx.borrow_mut(),
        &[&n_word, &OwnedWord::int(29)],
    )?;

    let run_once = |m: usize| {
        let mut c = ctx.borrow_mut();
        let m_w = OwnedWord::int(black_box(m as i64));
        let out = jit
            .call_func_owned(lev_fid, &mut c, &[&seq_a, &seq_b, &m_w, &n_word])
            .expect("lev");
        black_box(out.as_ref(&c.heap).expect("ref").as_word().as_int());
        c.heap.release(out).expect("rel");
    };
    run_once(16);

    let (_, s1) = measure_with_threads(|| run_once(32))?;
    let (_, s8) = measure_with_threads(|| run_once(256))?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(
            (s1.metric, s8.metric),
            (
                WorkMetric::RetiredInstructions,
                WorkMetric::RetiredInstructions
            )
        );
    }
    let w_ratio = s8.work as f64 / s1.work.max(1) as f64;
    let b_ratio = s8.bytes as f64 / s1.bytes.max(1) as f64;
    eprintln!(
        "wf2d_pmu_1x_to_8x: work={}->{} ({w_ratio:.2}x), bytes={}->{} ({b_ratio:.2}x), metric={:?}",
        s1.work, s8.work, s1.bytes, s8.bytes, s8.metric
    );
    assert!(
        w_ratio <= 10.5,
        "RetiredInstructions > 10.5x: {w_ratio:.2}x"
    );
    assert!(
        b_ratio <= 4.0,
        "Ring-2 O(m + n) heap bytes grew unexpectedly with m: {b_ratio:.2}x"
    );

    let rep = check_scaling_allocating("wf2d_lev_1x_to_8x", 32, 3, |m| m, |&m| run_once(m))?;
    assert!(rep.work_ratio <= 10.5, "work_ratio={:.2}x", rep.work_ratio);
    assert!(
        assert_bytes_ratio(&rep, BytesExpectation::ExpectZero).is_err(),
        "ExpectZero must fail when allocating"
    );
    {
        let mut c = ctx.borrow_mut();
        c.heap.release(seq_a)?;
        c.heap.release(seq_b)?;
        assert_eq!(c.heap.live_objects(), 0);
    }

    let qcu = compile_unit("neg_quad.zed", NEG_QUADRATIC_SRC)?;
    let qjit = compile_jit(&qcu)?;
    let qfid = find_func(&qcu, "run_quad")?;
    let qctx = RefCell::new(RtContext::with_limits(
        DEFAULT_STACK_LIMIT,
        64 * 1024 * 1024,
    ));
    let qres = check_scaling(
        "neg_quad_must_fail",
        32,
        3,
        |n| OwnedWord::int(n as i64),
        |n_w| {
            let mut c = qctx.borrow_mut();
            let out = qjit
                .call_func_owned(qfid, &mut c, &[black_box(n_w)])
                .expect("quad");
            black_box(out.as_ref(&c.heap).expect("ref").as_word().as_int());
            c.heap.release(out).expect("rel");
        },
    );
    assert!(qres.is_err(), "O(n^2) must fail linear cap: {qres:?}");
    assert_eq!(qctx.borrow().heap.live_objects(), 0);
    Ok(())
}
