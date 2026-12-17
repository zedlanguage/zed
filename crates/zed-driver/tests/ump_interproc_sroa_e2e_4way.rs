//! End-to-end UMP-3A certified inter-procedural SROA 4-way differential parity,
//! `< 1 MB` stripped AOT ELF, poisoned-heap `rc == 1` oracle, and fail-closed
//! middle-end tamper/isolation tests.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::middle_end::MiddleEndReport;
use zed_driver::middle_end::ump_interproc_sroa_pass::run_ump_interproc_sroa_pass_with;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::interproc_sroa::{
    InterprocSroaConfig, InterprocSroaError, InterprocSroaResult, sroa_interproc_aggregates,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_ump3a_e2e_{label}_{}_{id}", std::process::id()));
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

// Non-tiny private helpers stay un-inlined past `inline_small` so `UMP-3A`
// scalarizes Parameter SROA (record + tuple), Return SROA (record), and
// chained Return -> Parameter SROA inside a loop.
const UMP3A_E2E_SOURCE: &str = r#"
local make_pair_rec(a: int, b: int) -> { x: int, y: int, z: int } {
  p0 = a * 3 + b;
  p1 = b * 5 + a;
  p2 = if p0 > p1 { p0 - p1 + 7 } else { p1 - p0 + 11 };
  p3 = p2 * 2 + (a + b);
  p4 = if p3 > 50 { p3 - 13 } else { p3 + 17 };
  p5 = p4 + p0 + p1;
  p6 = if p5 > 90 { p5 - 29 } else { p5 + 31 };
  p7 = p6 * 3 + p4 - p2;
  p8 = if p7 > 140 { p7 - 37 } else { p7 + 41 };
  p9 = p8 + p6 + p3;
  p10 = if p9 > 200 { p9 - 43 } else { p9 + 47 };
  p11 = p10 + p7 + p5;
  { .x = p11; .y = p10; .z = p8; }
}

local consume_rec(r: { x: int, y: int, z: int }, k: int) -> int {
  a0 = r.x + k;
  a1 = r.y * 2 + r.z;
  a2 = if a0 > a1 { a0 - a1 + 3 } else { a1 - a0 + 5 };
  a3 = a2 + r.x + r.y;
  a4 = if a3 > 100 { a3 - 19 } else { a3 + 23 };
  a5 = a4 * 2 + r.z + k;
  a6 = if a5 > 180 { a5 - 29 } else { a5 + 31 };
  a7 = a6 + a3 + r.x;
  a8 = if a7 > 260 { a7 - 37 } else { a7 + 41 };
  a9 = a8 + a5 + r.y * 2;
  a10 = if a9 > 340 { a9 - 43 } else { a9 + 47 };
  a10 + r.z * 3 + k
}

local consume_tuple(t: (int, int, int), k: int) -> int {
  (t0, t1, t2) = t;
  u0 = t0 + t1 + k;
  u1 = t1 * 3 + t2;
  u2 = if u0 > u1 { u0 - u1 + 4 } else { u1 - u0 + 6 };
  u3 = u2 + t0 * 2 + t2;
  u4 = if u3 > 80 { u3 - 9 } else { u3 + 13 };
  u5 = u4 * 2 + t1 + k;
  u6 = if u5 > 150 { u5 - 17 } else { u5 + 19 };
  u7 = u6 + u3 + t0;
  u8 = if u7 > 220 { u7 - 23 } else { u7 + 29 };
  u9 = u8 + u5 + t2 * 2;
  u10 = if u9 > 300 { u9 - 31 } else { u9 + 37 };
  u10 + u1
}

run_chain_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  rec = make_pair_rec(i + 1, i + 2);
  c1 = consume_rec(rec, i);
  r_direct = { .x = i + 3; .y = i + 4; .z = i + 5; };
  c2 = consume_rec(r_direct, i + 1);
  t = (i + 2, i + 5, i + 7);
  c3 = consume_tuple(t, i);
  acc' = acc + c1 + c2 + c3;
}.acc;

main() -> int {
  r0 = make_pair_rec(4, 9);
  p = r0.x + r0.y + r0.z;
  p + run_chain_loop(16)
}
"#;

#[test]
fn ump3a_e2e_four_way_parity_stripped_elf_under_1mb_and_telemetry() -> TestRes {
    let rep = verify_differential_with_mode(
        "ump3a_e2e_4way",
        UMP3A_E2E_SOURCE,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "pre-PE JIT");
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "post-PE JIT"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        "ump3a_e2e_elf",
        UMP3A_E2E_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let me = unit
        .middle_end
        .as_ref()
        .ok_or("missing middle_end report")?;
    assert!(
        me.ump_sroa_aggregates_eliminated >= 1,
        "expected UMP-3A to eliminate >= 1 aggregate in Release mode, got {me:?}"
    );
    assert!(
        me.ump_sroa_funcs_rewritten >= 1,
        "expected UMP-3A to rewrite >= 1 function in Release mode, got {me:?}"
    );

    let guard = TempDirGuard::new("elf")?;
    let elf_path = guard.0.join("ump3a_e2e_bin");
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
    assert_eq!(jit_out.canonical, rep.kernel_canonical);
    assert_eq!(jit_out.live_objects, 0);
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
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = zed_rt::RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
    let word = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(word)?;
    assert_eq!(ctx.heap.live_objects(), 0, "live objects must be 0");
    assert_eq!(
        ctx.heap.unique_poison_trips(),
        0,
        "unique poison trips must remain 0"
    );
    eprintln!(
        "[ump3a_e2e] canonical={} stripped_elf={} B sroa_funcs={} sroa_elims={} live_objects=0",
        rep.aot_canonical,
        audit.total_bytes,
        me.ump_sroa_funcs_rewritten,
        me.ump_sroa_aggregates_eliminated
    );
    Ok(())
}

fn build_sroa_zir() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let sx = it.intern("x");
    let sy = it.intern("y");
    let f_cal = it.intern("cal");
    let f_main = it.intern("main");
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_rec = EdgeFact::typed(ZirType::Record(vec![
        (sx, ZirType::Int),
        (sy, ZirType::Int),
    ]));

    let mut b = ModuleBuilder::new();
    let (cr, cp) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_rec.clone())])?;
    let (_, vx) = b.emit_prim(cr, PrimOp::RecordGet(sx), &[cp[0]], f_int.clone(), sp)?;
    let (_, vy) = b.emit_prim(cr, PrimOp::RecordGet(sy), &[cp[0]], f_int.clone(), sp)?;
    let (_, sum) = b.emit_prim(cr, PrimOp::Add, &[vx, vy], f_int.clone(), sp)?;
    b.set_region_results(cr, &[sum])?;
    let cal_id = b.add_function(f_cal, cr, false, sp)?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, kx) = b.emit_const(
        mr,
        ConstVal::Atom(sx),
        EdgeFact::typed(ZirType::Atom(Some(sx))),
        sp,
    )?;
    let (_, ky) = b.emit_const(
        mr,
        ConstVal::Atom(sy),
        EdgeFact::typed(ZirType::Atom(Some(sy))),
        sp,
    )?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(7_i64)), f_int.clone(), sp)?;
    let (_, c2) = b.emit_const(mr, ConstVal::Int(Int::from(9_i64)), f_int.clone(), sp)?;
    let (_, rec) = b.emit_prim(mr, PrimOp::RecordMake, &[kx, c1, ky, c2], f_rec, sp)?;
    let (_, out) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(cal_id),
        },
        &[rec],
        &[f_int],
        sp,
    )?;
    b.set_region_results(mr, &[out[0]])?;
    let main_id = b.add_function(f_main, mr, true, sp)?;
    b.set_entry(main_id);
    Ok((b.finish(), it))
}

fn build_noop_zir() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let f_int = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(42_i64)), f_int, sp)?;
    b.set_region_results(mr, &[c1])?;
    let main_id = b.add_function(f_main, mr, true, sp)?;
    b.set_entry(main_id);
    Ok((b.finish(), it))
}

fn failing_sroa(
    _m: &mut ZirModule,
    _it: &Interner,
    _cfg: &InterprocSroaConfig,
) -> Result<InterprocSroaResult, InterprocSroaError> {
    Err(InterprocSroaError::InvalidZir(
        zed_zir::ZirError::EmptyGraph,
    ))
}

fn missing_cert_sroa(
    m: &mut ZirModule,
    it: &Interner,
    cfg: &InterprocSroaConfig,
) -> Result<InterprocSroaResult, InterprocSroaError> {
    let mut res = sroa_interproc_aggregates(m, it, cfg)?;
    res.cert = None;
    Ok(res)
}

fn tampered_cert_sroa(
    m: &mut ZirModule,
    it: &Interner,
    cfg: &InterprocSroaConfig,
) -> Result<InterprocSroaResult, InterprocSroaError> {
    let mut res = sroa_interproc_aggregates(m, it, cfg)?;
    if let Some(cert) = res.cert.as_mut() {
        let mut bytes = *cert.cert_digest.as_bytes();
        bytes[0] ^= 0xFF;
        cert.cert_digest = zed_hash::Digest::from_bytes(bytes);
    }
    Ok(res)
}

#[test]
fn ump3a_pass_isolation_tamper_rejection_and_ddg_reemit() -> TestRes {
    let (mut m, it) = build_sroa_zir()?;
    let mut rc = plan_module_rc(&m)?;
    let mut rep = MiddleEndReport::default();

    // 1. @fuel isolation (!allow_rec_transform) skips cleanly.
    assert!(!run_ump_interproc_sroa_pass_with(
        &mut m,
        &mut rc,
        &it,
        false,
        &mut rep,
        sroa_interproc_aggregates,
    )?);
    assert_eq!(rep.ump_sroa_aggregates_eliminated, 0);

    // 2. @cryptosafe isolation skips cleanly.
    let mut m_ct = m.clone();
    let entry_f = m_ct.entry.ok_or("missing entry")?;
    m_ct.cryptosafe_funcs.push(entry_f);
    let mut rc_ct = plan_module_rc(&m_ct)?;
    assert!(!run_ump_interproc_sroa_pass_with(
        &mut m_ct,
        &mut rc_ct,
        &it,
        true,
        &mut rep,
        sroa_interproc_aggregates,
    )?);

    // 3. No-op module returns Ok(false).
    let (mut m_noop, it_noop) = build_noop_zir()?;
    let mut rc_noop = plan_module_rc(&m_noop)?;
    assert!(!run_ump_interproc_sroa_pass_with(
        &mut m_noop,
        &mut rc_noop,
        &it_noop,
        true,
        &mut rep,
        sroa_interproc_aggregates,
    )?);

    // 4. Fail-closed: error hook, missing cert, tampered cert all rejected.
    for hook in [failing_sroa, missing_cert_sroa, tampered_cert_sroa] {
        let mut mc = m.clone();
        let mut rcc = rc.clone();
        assert!(
            run_ump_interproc_sroa_pass_with(&mut mc, &mut rcc, &it, true, &mut rep, hook).is_err()
        );
    }

    // 5a. Genuine certified rewrite with had_ddg == false.
    let mut m_nod = m.clone();
    let mut rc_nod = rc.clone();
    assert!(run_ump_interproc_sroa_pass_with(
        &mut m_nod,
        &mut rc_nod,
        &it,
        true,
        &mut rep,
        sroa_interproc_aggregates,
    )?);
    assert_eq!(rep.ump_sroa_funcs_rewritten, 1);
    assert_eq!(rep.ump_sroa_aggregates_eliminated, 1);
    assert!(m_nod.ddg_ranks.is_empty());

    // 5b. Genuine certified rewrite with had_ddg == true re-emits DDG ranks.
    let mut m_ddg = m;
    zed_driver::ddg_emit::emit_module_ddg_ranks(&mut m_ddg, &it)?;
    assert!(!m_ddg.ddg_ranks.is_empty());
    let mut rc_ddg = plan_module_rc(&m_ddg)?;
    assert!(run_ump_interproc_sroa_pass_with(
        &mut m_ddg,
        &mut rc_ddg,
        &it,
        true,
        &mut rep,
        sroa_interproc_aggregates,
    )?);
    assert_eq!(rep.ump_sroa_funcs_rewritten, 2);
    assert_eq!(rep.ump_sroa_aggregates_eliminated, 2);
    Ok(())
}

#[test]
fn ump3a_pass_skips_non_leaf_multi_return_for_stack_guard_abi() -> TestRes {
    let src = r#"
local leaf(a: int) -> int {
  x0 = a * 3 + 7;
  x1 = if x0 > 20 { x0 - 5 } else { x0 + 9 };
  x1 * 2 + a
}
local non_leaf_ret(a: int, b: int) -> (int, int) {
  acc = loop i { initial .s = a; while i < 2; s' = s + i; }.s;
  (leaf(acc) + 1, leaf(b) + 2)
}
main() -> int { (x, y) = non_leaf_ret(5, 9); x + y }
"#;
    let rep = verify_differential_with_mode("ump3a_nl", src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    Ok(())
}
