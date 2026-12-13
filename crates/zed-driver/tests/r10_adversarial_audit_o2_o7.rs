//! Adversarial soundness, security, and selfhost-parity audit tests for Waves O2-A, O4-A, O5-A,
//! O6, O7, and W4/W8 runtime representations.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode,
};
use zed_intern::StringInterner;
use zed_num::{CanonF64, Int};
use zed_opt::{
    ContifySccConfig, SimdTargetSpec, SlpConfig, contify_scc_module, plan_strict_ieee_slp,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_adv_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn stage_backend_driver(
    backend: &str,
    tag: &str,
    driver_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let src_dir = repo_root().join("zed/backend").join(backend);
    fs::copy(
        src_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for entry in fs::read_dir(&src_dir)? {
        let p = entry?.path();
        if p.extension().is_some_and(|e| e == "zed") {
            let name = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let driver = tmp.path().join("_adv_driver.zed");
    fs::write(&driver, driver_src)?;
    Ok((tmp, driver))
}

fn eval_backend_i64(backend: &str, tag: &str, driver_src: &str) -> Result<i64, Box<dyn Error>> {
    let (_tmp, driver) = stage_backend_driver(backend, tag, driver_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&driver, &cfg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(tag, &linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym = unit.interner.get("main").ok_or("missing main")?;
    let args: [&OwnedWord; 0] = [];
    let out = jit.call_by_name_owned(sym, &mut ctx, &args)?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int from driver main")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in {tag}");
    Ok(val)
}

/// Bug #1 regression: Wave O4-A `ssa_slp/plan.rs` child-region capture use-before-def
/// (Gamma + Lambda capture) and `slp_vec/analyze.rs` `#secret` taint propagation across Gamma.
#[test]
fn repro_bug1_slp_child_region_capture_use_before_def() -> TestRes {
    let src = r#"
work(x: f64, y: f64, flag: bool) -> f64 {
  a0 = x * 2.5 + 1.0;
  side = if flag then a0 + 100.0 else a0 - 50.0;
  f = (z: f64) -> z + a0;
  b0 = y * 3.5 + 2.0;
  a1 = a0 * 1.25;
  b1 = b0 * 1.75;
  a2 = a1 + 0.5;
  b2 = b1 + 0.25;
  side + f(1.0) + a2 + b2
}
main() -> f64 = work(4.0, 6.0, true) + work(4.0, 6.0, false);
"#;
    let res = verify_differential_with_mode("bug1_slp", src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        (&res.kernel_canonical, &res.kernel_canonical),
        (&res.jit_pre_pe_canonical, &res.jit_post_pe_canonical)
    );

    // Also verify `slp_vec` propagates secret taint through a Gamma branch capture!
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = StringInterner::new();
    let sym = interner.intern("sec_gamma");
    let mut b = ModuleBuilder::new();
    let (body, ps) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
    )?;
    let _fid = b.add_function(sym, body, false, sp)?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bt, &[ps[1]])?;
    let (be, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(be, &[ps[2]])?;
    let (_, g_out) = b.emit_gamma(
        body,
        ps[0],
        &[],
        &[bt, be],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, two) = b.emit_const(body, ConstVal::F64(CanonF64::new(2.0)), f64_f.clone(), sp)?;
    let (_, m0) = b.emit_prim(body, PrimOp::Mul, &[g_out[0], two], f64_f.clone(), sp)?;
    let (_, m1) = b.emit_prim(body, PrimOp::Mul, &[ps[2], two], f64_f.clone(), sp)?;
    let (_, s0) = b.emit_prim(body, PrimOp::Add, &[m0, two], f64_f.clone(), sp)?;
    let (_, s1) = b.emit_prim(body, PrimOp::Add, &[m1, two], f64_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(body, PrimOp::Add, &[s0, s1], f64_f, sp)?;
    b.set_region_results(body, &[sum])?;
    let module = b.finish();
    let mut cfg = SlpConfig::for_target(SimdTargetSpec::avx2());
    cfg.secret_values.insert(ps[1]);
    let plan = plan_strict_ieee_slp(&module, &cfg)?;
    assert!(
        plan.rejected_cryptosafe >= 1 && plan.packs.is_empty(),
        "slp_vec must propagate #secret through Gamma branch capture: {:?}",
        plan
    );
    Ok(())
}

/// Bug #2 regression: Wave O5-A `x64_full` `BMI_BZHI` rejects unconstrained `n`, accepts `n & 63`.
#[test]
fn repro_bug2_x64_bzhi_range_guard() -> TestRes {
    let driver = r#"
import decode.{decode_inst};
import ir.{IR_ADD, IR_AND, IR_CONST_I64, IR_PARAM, IR_RET, IR_SHL, IR_SUB, IrFunc, TY_I64};
import isa_tiers.{TIER_V3_PLUS_MASK};
import pipeline.{compile_ir_func};

local count_op(bytes: [int], target_op: int) -> int = loop {
  initial pos = 0;
  initial .cnt = 0;
  while pos < bytes.len;
  (op, nxt) = match decode_inst(bytes, pos) {
    #decodeError -> (-1, pos),
    d -> (d.inst.op, d.next_off),
  };
  if op < 0 || nxt <= pos { break; }; if op == target_op { cnt' = cnt + 1; }; pos' = nxt;
}.cnt;

main() -> int {
  // Negative control: unconstrained runtime n -> must NOT emit BZHI (75)
  fn_bad = IrFunc(
    num_blocks: 1, block_start: [0], block_len: [7],
    ops: [IR_PARAM, IR_PARAM, IR_CONST_I64, IR_SHL, IR_SUB, IR_AND, IR_RET],
    types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
    a0: [0, 1, 0, 2, 3, 0, 5],
    a1: [0, 0, 0, 1, 2, 4, 0],
    a2: [0, 0, 0, 0, 0, 0, 0],
    imm: [0, 1, 1, 0, 0, 0, 0],
    secret: [0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [], cryptosafe: false, host_features: TIER_V3_PLUS_MASK,
  );
  // Positive control: masked n = param1 & 63 kept live through v8 -> emits 1 BZHI
  fn_ok = IrFunc(
    num_blocks: 1, block_start: [0], block_len: [10],
    ops: [
      IR_PARAM, IR_PARAM, IR_CONST_I64, IR_AND, IR_CONST_I64,
      IR_SHL, IR_SUB, IR_AND, IR_ADD, IR_RET,
    ],
    types: [TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64],
    a0: [0, 1, 0, 1, 0, 4, 5, 0, 7, 8],
    a1: [0, 0, 0, 2, 0, 3, 4, 6, 3, 0],
    a2: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    imm: [0, 1, 63, 0, 1, 0, 0, 0, 0, 0],
    secret: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [], cryptosafe: false, host_features: TIER_V3_PLUS_MASK,
  );
  bad_cnt = match compile_ir_func(fn_bad, 5, 4, 13) {
    #invalidIr -> -1, #cryptoViolation -> -2,
    img -> count_op(img.code, 75),
  };
  ok_cnt = match compile_ir_func(fn_ok, 5, 4, 13) {
    #invalidIr -> -1, #cryptoViolation -> -2,
    img -> count_op(img.code, 75),
  };
  bad_cnt * 10 + ok_cnt
}
"#;
    let code = eval_backend_i64("x64_full", "bug2_bzhi", driver)?;
    assert_eq!(code, 1, "expected bad_cnt=0, ok_cnt=1 (code=1), got {code}");
    Ok(())
}

/// Bug #3a regression: Wave O5-A `x64_full` superopt regalloc use-after-clobber guard.
#[test]
fn repro_bug3_x64_superopt_regalloc_use_after_clobber() -> TestRes {
    let driver = r#"
import decode.{decode_inst};
import ir.{IR_ADD, IR_CONST_I64, IR_PARAM, IR_RET, IR_XOR, IrFunc, TY_I64};
import isa_tiers.{TIER_BASELINE_MASK};
import pipeline.{compile_ir_func};

local count_op(bytes: [int], target_op: int) -> int = loop {
  initial pos = 0;
  initial .cnt = 0;
  while pos < bytes.len;
  (op, nxt) = match decode_inst(bytes, pos) {
    #decodeError -> (-1, pos),
    d -> (d.inst.op, d.next_off),
  };
  if op < 0 || nxt <= pos { break; }; if op == target_op { cnt' = cnt + 1; }; pos' = nxt;
}.cnt;

main() -> int {
  // v0, v1 die at v2 = v0 + v1; v3..v11 clobber all 9 GPRs; v13 = v2 + 16 must NOT emit LEA (70)!
  fn = IrFunc(
    num_blocks: 1, block_start: [0], block_len: [24],
    ops: [
      IR_PARAM, IR_PARAM, IR_ADD,
      IR_CONST_I64, IR_CONST_I64, IR_CONST_I64, IR_CONST_I64, IR_CONST_I64,
      IR_CONST_I64, IR_CONST_I64, IR_CONST_I64, IR_CONST_I64,
      IR_CONST_I64, IR_ADD,
      IR_XOR, IR_XOR, IR_XOR, IR_XOR, IR_XOR, IR_XOR, IR_XOR, IR_XOR, IR_XOR,
      IR_RET,
    ],
    types: [
      TY_I64, TY_I64, TY_I64,
      TY_I64, TY_I64, TY_I64, TY_I64, TY_I64,
      TY_I64, TY_I64, TY_I64, TY_I64,
      TY_I64, TY_I64,
      TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64, TY_I64,
      TY_I64,
    ],
    a0: [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22],
    a1: [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0],
    a2: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    imm: [0, 1, 0, 10, 20, 30, 40, 50, 60, 70, 80, 90, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    secret: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    call_args: [], phi_dsts: [], phi_srcs: [], cryptosafe: false, host_features: TIER_BASELINE_MASK,
  );
  match compile_ir_func(fn, 5, 4, 13) {
    #invalidIr -> -1, #cryptoViolation -> -2,
    img -> count_op(img.code, 70),
  }
}
"#;
    let found_lea = eval_backend_i64("x64_full", "bug3_lea_clobber", driver)?;
    assert_eq!(
        found_lea, 0,
        "x64_full emitted LEA reading dead/clobbered vregs!"
    );
    Ok(())
}

/// Bug #3b regression: Wave O5-A `arm64_full` superopt regalloc use-after-clobber guard.
#[test]
fn repro_bug3_arm64_superopt_regalloc_use_after_clobber() -> TestRes {
    let driver = r#"
import decode.{decode_word};
import ir.{IrFunc, vty_void};
import isa_tiers.{gi, tier_armv8_4_dit};
import lower.{arm64_compile_cfg_fn};

local has_add_lsl(words: [int], sh: int) -> int = loop i {
  initial .hit = 0;
  while i < words.len && hit == 0;
  d = decode_word(gi(words, i, -1));
  if d.op == 5 && d.shift == sh { hit' = 1; };
}.hit;

main() -> int {
  ops = [2, 2, 0, 12, 0, 0, 0, 5, 5, 5, 5, 50];
  vty = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, vty_void()];
  blk = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]; a0 = [0, 0, 0, 1, 0, 0, 0, 0, 7, 8, 9, 10];
  a1 = [0, 0, 0, 2, 0, 0, 0, 3, 4, 5, 6, -1]; a2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  imm = [0, 1, 2, 0, 10, 20, 30, 0, 0, 0, 0, 0]; aux = [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1];
  sec = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  fn = IrFunc(
    num_blocks: 1, ops:, vty:, blk:, a0:, a1:, a2:, imm:, aux:, is_secret: sec,
    call_args: [], edge_start: [], edge_len: [], edge_dsts: [], edge_srcs: [],
    switch_targets: [], rodata_words: [], cryptosafe: false,
    host_feats: tier_armv8_4_dit(), max_gpr: 3, max_fp: 21,
  );
  img = arm64_compile_cfg_fn(fn);
  if img.status != 0 then -1 else has_add_lsl(img.words, 2)
}
"#;
    let found_add_lsl = eval_backend_i64("arm64_full", "bug3_arm64_clobber", driver)?;
    assert_eq!(
        found_add_lsl, 0,
        "arm64_full emitted ADD LSL reading dead/clobbered vreg!"
    );
    Ok(())
}

/// Bug #4 regression: Wave O2-A `contify_scc` `find_strict_tail_node` child-region capture guard.
#[test]
fn repro_bug4_contify_scc_child_region_capture() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = StringInterner::new();
    let (f_sym, g_sym) = (interner.intern("f"), interner.intern("g"));
    let mut b = ModuleBuilder::new();

    let (f_body, f_ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    let (g_body, g_ps) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    let f_id = b.add_function(f_sym, f_body, false, sp)?;
    let g_id = b.add_function(g_sym, g_body, false, sp)?;

    let (_, f_call_outs) = b.emit_apply(
        f_body,
        ApplyTarget::Direct(g_id),
        &[f_ps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let y = f_call_outs[0];
    let (_, zero_f) = b.emit_const(f_body, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, cond_f) = b.emit_prim(f_body, PrimOp::Gt, &[f_ps[0], zero_f], bool_f.clone(), sp)?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, one_t) = b.emit_const(br_t, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, y_plus_1) = b.emit_prim(br_t, PrimOp::Add, &[y, one_t], int_f.clone(), sp)?;
    b.set_region_results(br_t, &[y_plus_1])?;
    let (br_e, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, zero_e) = b.emit_const(br_e, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(br_e, &[zero_e])?;
    let (_, _) = b.emit_gamma(
        f_body,
        cond_f,
        &[],
        &[br_t, br_e],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(f_body, &[y])?;

    let (_, zero_g) = b.emit_const(g_body, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, cond_g) = b.emit_prim(g_body, PrimOp::Le, &[g_ps[0], zero_g], bool_f, sp)?;
    let (gb_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z_gb) = b.emit_const(gb_t, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(gb_t, &[z_gb])?;
    let (gb_e, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, one_g) = b.emit_const(gb_e, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, nm1) = b.emit_prim(gb_e, PrimOp::Sub, &[g_ps[0], one_g], int_f.clone(), sp)?;
    let (_, g_call_outs) = b.emit_apply(
        gb_e,
        ApplyTarget::Direct(f_id),
        &[nm1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(gb_e, &g_call_outs)?;
    let (_, g_res) = b.emit_gamma(g_body, cond_g, &[], &[gb_t, gb_e], &[int_f], sp)?;
    b.set_region_results(g_body, &g_res)?;

    let module = b.finish();
    validate_module(&module)?;
    let res = contify_scc_module(&module, &interner, &ContifySccConfig::default())?;
    validate_module(&res.module)?;
    assert_eq!(res.stats.sccs_contified, 0);
    Ok(())
}

/// Adversarial edge-case matrix for Waves O6/O7 & W4/W8: i64::MIN/MAX BigInt promotion,
/// SmallString (0..=14B) vs RopeLeaf (15B+) vs RopeConcat, FlatMap hash/eq parity,
/// FlatI64/FlatF64 RC=1 vs RC>1 mutation + LICM.
#[test]
fn adversarial_o6_o7_w4_w8_differential_parity() -> TestRes {
    let src = r#"
test_ints() -> int {
  imin = -9223372036854775807 - 1;
  imax = 9223372036854775807;
  a = imin * -1;
  b = imin - 1;
  c = imax + 1;
  ok1 = if a == c then 1 else 0;
  ok2 = if a + b == -1 then 1 else 0;
  ok3 = if (imin div -1) == c && (imax mod 7) == 0 then 1 else 0;
  ok1 + ok2 + ok3
}

test_strings_and_maps() -> int {
  s14 = "0123456789abcd";
  s15 = "0123456789abcde";
  cat14 = "0123456" ++ "789abcd";
  cat15 = "01234567" ++ "89abcde";
  m_init: Map(String, int) = Map();
  m0 = m_init.set(s14, 11).set(s15, 22).set("", 33);
  v1 = m0.get(cat14) else #notFound -> -1;
  v2 = m0.get(cat15) else #notFound -> -1;
  v3 = m0.get("") else #notFound -> -1;
  m1 = m0.set(cat14, 44);
  v4 = m0.get(s14) else #notFound -> -1;
  v5 = m1.get(s14) else #notFound -> -1;
  if v1 == 11 && v2 == 22 && v3 == 33 && v4 == 11 && v5 == 44 then 1 else 0
}

test_flat_vecs_and_licm() -> int {
  xs = [10, 20, 30, 40];
  ys = xs.push(50);
  zs = xs.set(1, 99);
  sum_x = loop i {
    initial .acc = 0;
    while i < xs.len;
    acc' = acc + (xs[i] else #outOfBounds -> 0);
  }.acc;
  sum_y = loop i {
    initial .acc = 0;
    while i < ys.len;
    acc' = acc + (ys[i] else #outOfBounds -> 0);
  }.acc;
  sum_z = loop i {
    initial .acc = 0;
    while i < zs.len;
    acc' = acc + (zs[i] else #outOfBounds -> 0);
  }.acc;
  if sum_x == 100 && sum_y == 150 && sum_z == 179 then 1 else 0
}
main() -> int = test_ints() + test_strings_and_maps() + test_flat_vecs_and_licm();
"#;
    let res =
        verify_differential_with_mode("adv_o6_o7_w4_w8", src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(res.kernel_canonical, "int:5");
    assert_eq!(
        (&res.kernel_canonical, &res.kernel_canonical),
        (&res.jit_pre_pe_canonical, &res.jit_post_pe_canonical)
    );
    Ok(())
}
