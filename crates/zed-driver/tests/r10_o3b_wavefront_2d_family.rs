//! Wave O3-B (`P0-5`) & Audit #41 (`tile_middle_unswitch_boundaries`) end-to-end
//! verification suite:
//!
//! 1. Declarative 2D `Ring2` hyperplane families (Levenshtein, LCS, Needleman-Wunsch,
//!    edge dims `0x0`, `0xN`, `Mx0`, `1x1`, and multi-tile `300x300`) extract cleanly
//!    Pre-PE and Post-PE, dispatch directly to `W7` `256x256` `zed_rt_wavefront_tiled_2d_run`,
//!    and pass 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `live_objects() == 0`).
//! 2. Exact `ZED_THREADS=1 == ZED_THREADS=4` determinism on `300x300` multi-tile grids.
//! 3. Interior-tile boundary unswitching (`unswitch_wavefront_2d_interior_body` /
//!    `classify_tile_region`) eliminates `r`/`c` boundary checks on strictly interior
//!    tiles (`r0 > 0 && c0 > 0`) while preserving bit-exact results on border tiles.
//! 4. Fail-closed negative controls (`@cryptosafe`, lag-2 stencil, unproved exponential
//!    sum growth) return `0` extracted families and fall back cleanly to general `Theta`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::elab::ElaboratedUnit;
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::wavefront_tiled::{
    WavefrontTileRegion, classify_tile_region, extract_wavefront_2d_families,
    unswitch_wavefront_2d_interior_body,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, BodyBinOp, BodyInst, COMPILER_SYMBOL_DENYLIST, LinkConfig,
    LoopBodyKind, LoopBodyProgram, OptLevel, WavefrontDispatchPolicy, WavefrontTiled2DPlan,
    compile_wavefront_tiled_2d_jit, compute_loop_body_digest, dump_module_clif,
    dump_wavefront_tiled_2d_clif, emit_module_object, eval_wavefront_2d_body_ref,
    exec_wavefront_tiled_edit_jit, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext, plan_wavefront_hyperplane};
use zed_span::FileId;
use zed_stage::build_residual_zir;
use zed_zir::{ModuleRcPlan, ZirModule};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r10-o3b-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const SEQ_PREFIX: &str = r#"
local type Sym = int[0..=3];
local type U31 = int[0..=2147483647];

local gen_seq(len: int[0..=100000], seed: U31) = loop i {
  initial .syms: [Sym] = [];
  initial .state: U31 = seed;
  while i < len;
  s = bitAnd(state * 1103515245 + 12345, 2147483647);
  state' = s;
  syms' = syms.push(bitAnd(shr(s, 16), 3));
};
"#;

const LEV_LCS_NW_SRC: &str = r#"
local lev_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = min(
    min(d[i - 1][j] + 1, d[i][j - 1] + 1),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1),
  )
    with d[0][j in 0..=n] = j,
    d[i in 1..=m][0] = i;
  d[m][n] else #notFound -> 0
}

local lcs_2d(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) -> int {
  d[i in 1..=m][j in 1..=n] = if (a[i - 1] else #outOfBounds -> 0)
    == (b[j - 1] else #outOfBounds -> 0)
  then d[i - 1][j - 1] + 1
  else max(d[i - 1][j], d[i][j - 1])
    with d[0][j in 0..=n] = 0,
    d[i in 1..=m][0] = 0;
  d[m][n] else #notFound -> 0
}

local nw_2d(
  a: [Sym],
  b: [Sym],
  m: int[0..=100000],
  n: int[0..=100000],
  match_s: int[-10..=10],
  mismatch_s: int[-10..=10],
  gap_s: int[-10..=10],
) -> int {
  d[i in 1..=m][j in 1..=n] = max(
    max(d[i - 1][j] + gap_s, d[i][j - 1] + gap_s),
    d[i - 1][j - 1]
      + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then match_s else mismatch_s),
  )
    with d[0][j in 0..=n] = gap_s * j,
    d[i in 1..=m][0] = gap_s * i;
  d[m][n] else #notFound -> 0
}
"#;

fn elab_source(src: &str) -> Result<(ElaboratedUnit, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "parse failed: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "resolve failed: {:?}",
        resolved.errors
    );
    assert!(!typed.has_errors(), "typecheck failed: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    Ok((elab, interner))
}

fn eval_kernel_entry(
    elab: &ElaboratedUnit,
    interner: &mut Interner,
) -> Result<String, Box<dyn Error>> {
    let entry = elab.kernel.entry.ok_or("missing kernel entry")?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, interner);
    let atoms = BuiltinAtoms::from_interner(interner);
    let val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
        interner,
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let w = kernel_to_word(&mut ctx, &val)?;
    let s = format_word_canonical(&ctx, w.as_ref(&ctx.heap)?);
    ctx.heap.release(w)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "kernel conversion leaked objects"
    );
    Ok(s)
}

fn eval_jit_entry(
    zir: &ZirModule,
    rc_plan: &ModuleRcPlan,
    interner: &mut Interner,
) -> Result<String, Box<dyn Error>> {
    let atoms = AtomTable::from_interner(interner);
    let cfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let out = run_zir_jit(zir, rc_plan, atoms, interner, &cfg, None)?;
    assert_eq!(out.live_objects, 0, "JIT execution leaked RC objects");
    Ok(out.canonical)
}

fn build_and_run_aot(
    zir: &ZirModule,
    rc_plan: &ModuleRcPlan,
    interner: &mut Interner,
    tag: &str,
    threads: Option<&str>,
) -> Result<(String, u64), Box<dyn Error>> {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let atoms = AtomTable::from_interner(interner);
    let obj = emit_module_object(
        zir,
        rc_plan,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(
        linked.size_bytes <= MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF too large: {} > {}",
        linked.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let elf = fs::read(&linked.path)?;
    let report = inspect_elf64(&elf)?;
    for sym in report.defined.iter().map(|s| s.name.as_str()) {
        let lower = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "forbidden compiler symbol `{sym}` in stripped AOT ELF"
            );
        }
    }
    let mut cmd = Command::new(&linked.path);
    if let Some(t) = threads {
        cmd.env("ZED_THREADS", t);
    }
    let out = cmd.output()?;
    assert!(
        out.status.success(),
        "AOT executable failed: status={:?} stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    Ok((
        String::from_utf8(out.stdout)?
            .trim_end_matches('\n')
            .to_owned(),
        linked.size_bytes,
    ))
}

#[test]
fn t01_extract_and_clif_dispatch_lev_lcs_nw_pre_and_post_pe() -> TestRes {
    let src = format!(
        "{SEQ_PREFIX}{LEV_LCS_NW_SRC}\n\
main() -> int {{\n\
  sa = gen_seq(32, 42);\n\
  sb = gen_seq(28, sa.state);\n\
  lev_2d(sa.syms, sb.syms, 32, 28) + lcs_2d(sa.syms, sb.syms, 32, 28) + nw_2d(sa.syms, sb.syms, 32, 28, 2, -1, -2)\n\
}}\n"
    );
    let (elab, mut interner) = elab_source(&src)?;
    let pre_opt = analyze_module_opts(&elab.module, &elab.rc_plan, true);
    let pre_fams = extract_wavefront_2d_families(&elab.module, &pre_opt);
    assert_eq!(
        pre_fams.len(),
        3,
        "expected Levenshtein + LCS + Needleman-Wunsch to extract Pre-PE, got {}",
        pre_fams.len()
    );
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let post_opt = analyze_module_opts(&residual.residual_module, &residual.residual_rc_plan, true);
    let post_fams = extract_wavefront_2d_families(&residual.residual_module, &post_opt);
    assert_eq!(
        post_fams.len(),
        3,
        "expected all 3 families to extract Post-PE, got {}",
        post_fams.len()
    );
    let atoms = AtomTable::from_interner(&mut interner);
    let clif = dump_module_clif(
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif.contains("func_addr"),
        "expected CLIF to materialize wavefront 2D family callback addresses via func_addr"
    );
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let obj_text = String::from_utf8_lossy(&obj.bytes);
    assert!(
        obj_text.contains("zed_rt_wavefront_tiled_2d_family_run"),
        "expected AOT object to reference zed_rt_wavefront_tiled_2d_family_run"
    );
    assert!(
        obj_text.contains("zed_wf_fam_t"),
        "expected AOT object to define zed_wf_fam_t* compiled wavefront kernels"
    );
    assert!(
        obj_text.contains("zed_rt_wavefront_tiled_2d_run"),
        "expected AOT object to reference W7 zed_rt_wavefront_tiled_2d_run"
    );
    Ok(())
}

#[test]
fn t02_edge_dims_and_four_way_parity_lev_lcs_nw() -> TestRes {
    let src = format!(
        "{SEQ_PREFIX}{LEV_LCS_NW_SRC}\n\
main() -> (int, int, int, int, int, int, int) {{\n\
  sa = gen_seq(17, 7);\n\
  sb = gen_seq(13, sa.state);\n\
  e00 = lev_2d(sa.syms, sb.syms, 0, 0);\n\
  e0n = lev_2d(sa.syms, sb.syms, 0, 5);\n\
  em0 = lev_2d(sa.syms, sb.syms, 6, 0);\n\
  e11 = lev_2d(sa.syms, sb.syms, 1, 1);\n\
  l1 = lev_2d(sa.syms, sb.syms, 17, 13);\n\
  c1 = lcs_2d(sa.syms, sb.syms, 17, 13);\n\
  w1 = nw_2d(sa.syms, sb.syms, 17, 13, 2, -1, -2);\n\
  (e00, e0n, em0, e11, l1, c1, w1)\n\
}}\n"
    );
    let (elab, mut interner) = elab_source(&src)?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let k_out = eval_kernel_entry(&elab, &mut interner)?;
    let pre_jit = eval_jit_entry(&elab.module, &elab.rc_plan, &mut interner)?;
    let post_jit = eval_jit_entry(
        &residual.residual_module,
        &residual.residual_rc_plan,
        &mut interner,
    )?;
    let (aot_out, _) = build_and_run_aot(
        &residual.residual_module,
        &residual.residual_rc_plan,
        &mut interner,
        "edges",
        Some("1"),
    )?;
    assert_eq!(k_out, pre_jit, "kernel != Pre-PE JIT");
    assert_eq!(k_out, post_jit, "kernel != Post-PE JIT");
    assert_eq!(k_out, aot_out, "kernel != stripped AOT ELF");
    Ok(())
}

#[test]
fn t03_multi_tile_300x300_determinism_1_vs_4_threads_and_rc_zero() -> TestRes {
    let src = format!(
        "{SEQ_PREFIX}{LEV_LCS_NW_SRC}\n\
main() -> (int, int, int) {{\n\
  sa = gen_seq(300, 12345);\n\
  sb = gen_seq(300, sa.state);\n\
  (lev_2d(sa.syms, sb.syms, 300, 300), lcs_2d(sa.syms, sb.syms, 300, 300), nw_2d(sa.syms, sb.syms, 300, 300, 2, -1, -2))\n\
}}\n"
    );
    let (elab, mut interner) = elab_source(&src)?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let (out_t1, _) = build_and_run_aot(
        &residual.residual_module,
        &residual.residual_rc_plan,
        &mut interner,
        "300-t1",
        Some("1"),
    )?;
    let (out_t4, _) = build_and_run_aot(
        &residual.residual_module,
        &residual.residual_rc_plan,
        &mut interner,
        "300-t4",
        Some("4"),
    )?;
    let jit_out = eval_jit_entry(
        &residual.residual_module,
        &residual.residual_rc_plan,
        &mut interner,
    )?;
    assert_eq!(
        out_t1, out_t4,
        "1-thread != 4-thread on 300x300 multi-tile grid"
    );
    assert_eq!(out_t1, jit_out, "AOT != JIT on 300x300 multi-tile grid");

    // Verify zero Perceus RC leaks directly via run_zir_jit on Post-PE ZIR.
    let atoms = AtomTable::from_interner(&mut interner);
    let run_out = run_zir_jit(
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(run_out.canonical, out_t1);
    assert_eq!(
        run_out.live_objects, 0,
        "300x300 tiled 2D family leaked RC objects"
    );
    Ok(())
}

#[test]
fn t04_interior_tile_boundary_unswitching_audit_41() -> TestRes {
    assert_eq!(classify_tile_region(0, 0), WavefrontTileRegion::Border);
    assert_eq!(classify_tile_region(0, 256), WavefrontTileRegion::Border);
    assert_eq!(classify_tile_region(256, 0), WavefrontTileRegion::Border);
    assert_eq!(
        classify_tile_region(256, 256),
        WavefrontTileRegion::Interior
    );

    // Build a Wavefront2D body with explicit `if r <= 1 || c <= 1 then border_cost else interior_cost`.
    // Params: [0=ca, 1=cb, 2=up, 3=left, 4=diag, 5=r, 6=c]
    let insts = vec![
        BodyInst::Param(0),                   // 0: ca
        BodyInst::Param(1),                   // 1: cb
        BodyInst::Param(2),                   // 2: up
        BodyInst::Param(3),                   // 3: left
        BodyInst::Param(4),                   // 4: diag
        BodyInst::Param(5),                   // 5: r
        BodyInst::Param(6),                   // 6: c
        BodyInst::ConstInt(1),                // 7: 1
        BodyInst::Bin(BodyBinOp::Le, 5, 7),   // 8: r <= 1
        BodyInst::Bin(BodyBinOp::Le, 6, 7),   // 9: c <= 1
        BodyInst::Bin(BodyBinOp::Or, 8, 9),   // 10: r <= 1 || c <= 1
        BodyInst::Bin(BodyBinOp::Ne, 0, 1),   // 11: ca != cb
        BodyInst::Bin(BodyBinOp::Add, 4, 11), // 12: diag + cost
        BodyInst::Bin(BodyBinOp::Lt, 2, 3),   // 13: up < left
        BodyInst::Select {
            cond: 13,
            then_val: 2,
            else_val: 3,
        }, // 14: min(up, left)
        BodyInst::Bin(BodyBinOp::Add, 14, 7), // 15: min(up, left) + 1
        BodyInst::Bin(BodyBinOp::Lt, 12, 15), // 16: sub < ul_p1
        BodyInst::Select {
            cond: 16,
            then_val: 12,
            else_val: 15,
        }, // 17: interior lev
        BodyInst::ConstInt(2),                // 18: 2 (border extra penalty)
        BodyInst::Bin(BodyBinOp::Add, 17, 18), // 19: border = lev + 2
        BodyInst::Select {
            cond: 10,
            then_val: 19,
            else_val: 17,
        }, // 20: if border then lev+2 else lev
    ];
    let body = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 7,
        digest: compute_loop_body_digest(
            LoopBodyKind::Wavefront2D,
            7,
            &insts,
            20,
            false,
            Digest::ZERO,
        ),
        insts,
        result_slot: 20,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
    };
    let plan = unswitch_wavefront_2d_interior_body(&body);
    assert_eq!(
        plan.eliminated_boundary_cmps, 2,
        "both r<=1 and c<=1 must fold"
    );
    assert_eq!(plan.eliminated_selects, 1, "outer border Select must fold");
    let int_body = plan.interior_body.as_ref().ok_or("missing interior body")?;
    assert!(
        int_body.insts.len() < body.insts.len(),
        "interior body must shrink"
    );
    assert!(int_body.verify_digest(), "interior body digest must verify");

    let sched = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])?;
    let wf_plan = WavefrontTiled2DPlan {
        symbol: "zed_wf_unswitch_test".to_owned(),
        schedule: sched,
        body: Some(body.clone()),
        policy: WavefrontDispatchPolicy::default(),
        static_dims: None,
    };
    let clif = dump_wavefront_tiled_2d_clif(&wf_plan)?;
    assert!(
        clif.contains("icmp sgt"),
        "tile entry must emit r0 > 0 && c0 > 0 guard"
    );

    let kernel = compile_wavefront_tiled_2d_jit(&wf_plan, OptLevel::Speed)?;
    let a: Vec<u8> = (0..300usize).map(|i| b"ACGT"[i % 4]).collect();
    let b: Vec<u8> = (0..280usize).map(|j| b"CGTA"[(j * 3) % 4]).collect();
    let (got_1, _, _) = exec_wavefront_tiled_edit_jit(&kernel, &a, &b, 1)?;
    let (got_4, _, _) = exec_wavefront_tiled_edit_jit(&kernel, &a, &b, 4)?;
    let expected = eval_wavefront_2d_body_ref(&body, &a, &b)?;
    assert_eq!(got_1, expected, "unswitched 1-thread != pure ref");
    assert_eq!(got_4, expected, "unswitched 4-thread != pure ref");
    Ok(())
}

#[test]
fn t05_negative_controls_fail_closed_cryptosafe_lag2_and_mul() -> TestRes {
    // 1. @cryptosafe must NOT extract.
    let crypto_src = format!(
        "{SEQ_PREFIX}\n\
@cryptosafe\n\
local edit_cs(a: [Sym], b: [Sym], m: int[0..=100], n: int[0..=100]) -> int {{\n\
  d[i in 1..=m][j in 1..=n] = min(\n\
    min(d[i - 1][j] + 1, d[i][j - 1] + 1),\n\
    d[i - 1][j - 1] + (if (a[i - 1] else #outOfBounds -> 0) == (b[j - 1] else #outOfBounds -> 0) then 0 else 1),\n\
  )\n\
    with d[0][j in 0..=n] = j,\n\
    d[i in 1..=m][0] = i;\n\
  d[m][n] else #notFound -> 0\n\
}}\n\
main() -> int {{\n\
  sa = gen_seq(8, 3);\n\
  sb = gen_seq(8, sa.state);\n\
  edit_cs(sa.syms, sb.syms, 8, 8)\n\
}}\n"
    );
    let (cs_elab, mut cs_int) = elab_source(&crypto_src)?;
    let cs_opt = analyze_module_opts(&cs_elab.module, &cs_elab.rc_plan, true);
    assert!(
        extract_wavefront_2d_families(&cs_elab.module, &cs_opt).is_empty(),
        "@cryptosafe 2D family must fail closed"
    );
    assert_eq!(
        eval_kernel_entry(&cs_elab, &mut cs_int)?,
        eval_jit_entry(&cs_elab.module, &cs_elab.rc_plan, &mut cs_int)?
    );

    // 2. Lag-2 stencil (d[i - 2][j]) must NOT extract and must match kernel.
    let lag2_src = r#"
local lag2_dp(m: int[2..=20], n: int[1..=20]) -> int {
  d[i in 2..=m][j in 1..=n] = d[i - 2][j] + d[i][j - 1]
    with d[0][j in 0..=n] = 1,
    d[1][j in 0..=n] = 1,
    d[i in 2..=m][0] = 1;
  d[m][n] else #notFound -> 0
}
main() -> int = lag2_dp(8, 6);
"#;
    let (l2_elab, mut l2_int) = elab_source(lag2_src)?;
    let l2_opt = analyze_module_opts(&l2_elab.module, &l2_elab.rc_plan, true);
    assert!(
        extract_wavefront_2d_families(&l2_elab.module, &l2_opt).is_empty(),
        "lag-2 stencil must fail closed"
    );
    assert_eq!(
        eval_kernel_entry(&l2_elab, &mut l2_int)?,
        eval_jit_entry(&l2_elab.module, &l2_elab.rc_plan, &mut l2_int)?
    );

    // 3. Unproved exponential sum recurrence (BigInt growth) must fail closed.
    let mul_src = r#"
local exp_dp(m: int[1..=80], n: int[1..=80]) -> int {
  d[i in 1..=m][j in 1..=n] = d[i - 1][j] + d[i][j - 1]
    with d[0][j in 0..=n] = 1,
    d[i in 1..=m][0] = 1;
  d[m][n] else #notFound -> 0
}
main() -> int = exp_dp(40, 40);
"#;
    let (m_elab, mut m_int) = elab_source(mul_src)?;
    let m_opt = analyze_module_opts(&m_elab.module, &m_elab.rc_plan, true);
    assert!(
        extract_wavefront_2d_families(&m_elab.module, &m_opt).is_empty(),
        "unproved exponential sum DP must fail closed to BigInt-safe Theta"
    );
    assert_eq!(
        eval_kernel_entry(&m_elab, &mut m_int)?,
        eval_jit_entry(&m_elab.module, &m_elab.rc_plan, &mut m_int)?
    );
    Ok(())
}
