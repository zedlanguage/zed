//! Adversarial soundness, memory-safety, and linker audit for `zed-rt`, `zed/selfhost/rt`,
//! `zed/backend/link`, and Waves O8-O14.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig, SyntaxMode,
    compile_source, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    run_jit, verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{InlineSmallConfig, inline_small_helpers};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Result<Self, std::io::Error> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "zed_audit_rt_o8_o14_{tag}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
    fn path(&self) -> &std::path::Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn assert_4way_parity(name: &str, src: &str, expected: &str) -> TestRes {
    let compiled = compile_source(&format!("{name}.zed"), src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "unexpected diagnostics for {name}:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "heap leak in {name}");
    let speed = verify_differential(name, src, &OracleConfig::default())?;
    assert_eq!(speed.max_check_executions, 1);
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(speed.kernel_canonical, expected);
    assert_eq!(speed.jit_pre_pe_canonical, expected);
    assert_eq!(speed.jit_post_pe_canonical, expected);
    assert_eq!(speed.aot_canonical, expected);
    Ok(())
}

/// BUG #1 reproducer: `ssa_range_opt::try_emit_gamma_range_check` erases branch
/// side effects and Perceus RC drops in `if x >= 0 then { ...; x <= 10 } else false`.
#[test]
fn repro_bug1_gamma_range_check_erases_branch_rc_drop() -> TestRes {
    let sp = Span::synthetic();
    let mut it = EdgeFact::typed(ZirType::Int);
    it.domain = Some(DomainSummary::from_interval(IntInterval {
        lo: Some(Int::from(-100)),
        hi: Some(Int::from(100)),
    }));
    let bt = EdgeFact::typed(ZirType::Bool);
    let arr_t = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (body, params) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
    let x = params[0];
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), it.clone(), sp)?;
    let (_, c10) = b.emit_const(body, ConstVal::Int(Int::from(10)), it.clone(), sp)?;
    let (_, arr) = b.emit_prim(body, PrimOp::ArrayMake, &[x, c10], arr_t.clone(), sp)?;
    let (_, ge0) = b.emit_prim(body, PrimOp::Ge, &[x, c0], bt.clone(), sp)?;

    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fval) = b.emit_const(br_f, ConstVal::Bool(false), bt.clone(), sp)?;
    b.set_region_results(br_f, &[fval])?;

    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _pushed) = b.emit_prim(br_t, PrimOp::ArrayPush, &[arr, c10], arr_t, sp)?;
    let (_, le10) = b.emit_prim(br_t, PrimOp::Le, &[x, c10], bt.clone(), sp)?;
    b.set_region_results(br_t, &[le10])?;

    let (_, gres) = b.emit_gamma(body, ge0, &[], &[br_f, br_t], std::slice::from_ref(&bt), sp)?;
    b.set_region_results(body, &gres)?;
    let fid = b.add_function(interner.intern("check"), body, true, sp)?;
    let zir = b.finish();
    let rc_plan = plan_module_rc(&zir)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &zir,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let a5 = OwnedWord::int(5);
    let am1 = OwnedWord::int(-1);
    let r1 = jit.call_func_owned(fid, &mut ctx, &[&a5])?;
    let r2 = jit.call_func_owned(fid, &mut ctx, &[&am1])?;
    assert_eq!(r1.as_bool(), Some(true));
    assert_eq!(r2.as_bool(), Some(false));
    ctx.heap.release(r1)?;
    ctx.heap.release(r2)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "BUG #1: try_emit_gamma_range_check skipped branch RC drop and leaked heap objects"
    );
    Ok(())
}

/// BUG #2 reproducer: `ssa_select_opt` silently replaces nested `UnboxedAtom` `Gamma`
/// results with `SsaVal::Unit`, miscompiling `if c1 then (if c2 then #ok else #err) == #ok else false`.
#[test]
fn repro_bug2_ssa_select_opt_nested_unboxed_atom() -> TestRes {
    let src = r#"
check_atom(c1: bool, c2: bool) -> bool {
  ok = #ok;
  err = #err;
  if c1 {
    (if c2 then ok else err) == ok
  } else {
    false
  }
}

main() -> int {
  loop i {
    initial .acc = 0;
    while i < 4;
    c1 = (i mod 2) == 1;
    c2 = (i div 2) == 1;
    acc' = acc * 2 + (if check_atom(c1, c2) then 1 else 0);
  }.acc
}
"#;
    assert_4way_parity("repro_bug2_nested_atom_select", src, "int:1")?;
    // Direct ZIR reproducer: outer Gamma (UnboxedBool) contains inner Gamma (UnboxedAtom).
    let sp = Span::synthetic();
    let bt = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let sym_ok = interner.intern("ok");
    let at_ok = EdgeFact::typed(ZirType::Atom(Some(sym_ok)));
    let at_any = EdgeFact::typed(ZirType::Atom(Some(sym_ok)));
    let mut b = ModuleBuilder::new();
    let (body, params) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(bt.clone()), ParamSpec::new(bt.clone())],
    )?;
    let (_, c_ok) = b.emit_const(body, ConstVal::Atom(sym_ok), at_ok, sp)?;
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cf) = b.emit_const(br_f, ConstVal::Bool(false), bt.clone(), sp)?;
    b.set_region_results(br_f, &[cf])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (in_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(in_f, &[c_ok])?;
    let (in_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(in_t, &[c_ok])?;
    let (_, chosen) = b.emit_gamma(
        br_t,
        params[1],
        &[],
        &[in_f, in_t],
        std::slice::from_ref(&at_any),
        sp,
    )?;
    let (_, is_ok) = b.emit_prim(br_t, PrimOp::Eq, &[chosen[0], c_ok], bt.clone(), sp)?;
    b.set_region_results(br_t, &[is_ok])?;
    let (_, out) = b.emit_gamma(
        body,
        params[0],
        &[],
        &[br_f, br_t],
        std::slice::from_ref(&bt),
        sp,
    )?;
    b.set_region_results(body, &out)?;
    let fid = b.add_function(interner.intern("sel_atom"), body, true, sp)?;
    let zir = b.finish();
    let rc_plan = plan_module_rc(&zir)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &zir,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let t = OwnedWord::bool(true);
    let f = OwnedWord::bool(false);
    let r_tt = jit.call_func_owned(fid, &mut ctx, &[&t, &t])?;
    let r_tf = jit.call_func_owned(fid, &mut ctx, &[&t, &f])?;
    assert_eq!(
        r_tt.as_bool(),
        Some(true),
        "BUG #2: nested UnboxedAtom select returned false for (true, true)"
    );
    assert_eq!(
        r_tf.as_bool(),
        Some(true),
        "BUG #2: nested UnboxedAtom select returned false for (true, false)"
    );
    ctx.heap.release(r_tt)?;
    ctx.heap.release(r_tf)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

/// BUG #3 reproducer: `scalar_ret` elides return `TupleMake`/`RecordMake` that carries
/// Perceus `TryReuse`, leaking the input tuple/record on every call (`live_objects() != 0`).
#[test]
fn repro_bug3_scalar_ret_try_reuse_heap_leak() -> TestRes {
    let src = r#"
bump_pair(x: f64, y: f64, flag: bool) -> (f64, f64) {
  tmp = if flag then (x + 1.0, y + 2.0) else (x + 3.0, y + 4.0);
  (a, b) = tmp;
  a1 = a + 1.0; a2 = a1 + 1.0; a3 = a2 - 1.0; a4 = a3 + 1.0; a5 = a4 - 1.0;
  a6 = a5 + 1.0; a7 = a6 - 1.0; a8 = a7 + 1.0; a9 = a8 - 1.0; a10 = a9 + 1.0; a11 = a10 - 1.0;
  b1 = b + 2.0; b2 = b1 + 1.0; b3 = b2 - 1.0; b4 = b3 + 1.0; b5 = b4 - 1.0;
  b6 = b5 + 1.0; b7 = b6 - 1.0; b8 = b7 + 1.0; b9 = b8 - 1.0; b10 = b9 + 1.0; b11 = b10 - 1.0;
  (a11, b11)
}

main() -> f64 {
  loop i {
    initial .acc = 0.0;
    while i < 4;
    (qa, qb) = bump_pair(1.0, 2.0, i == 0);
    acc' = acc + qa + qb;
  }.acc
}
"#;
    assert_4way_parity(
        "repro_bug3_scalar_ret_try_reuse",
        src,
        "f64:0x4048000000000000",
    )
}

/// BUG #4 reproducer: `inline_small` stale eligibility allows exponential O(2^k) node blowup,
/// and `RecordMake` duplicate-key folding uses first-wins instead of runtime last-wins.
#[test]
fn repro_bug4_inline_small_blowup_and_record_last_wins() -> TestRes {
    let sp = Span::synthetic();
    let it = EdgeFact::typed(ZirType::Int);
    let at = EdgeFact::unknown();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // (a) Acyclic doubling chain f0 -> f1 -> ... -> f7 with ascending FuncIds.
    let (l_body, lp) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
    let (_, c1) = b.emit_const(l_body, ConstVal::Int(Int::from(1)), it.clone(), sp)?;
    let (_, l_add) = b.emit_prim(l_body, PrimOp::Add, &[lp[0], c1], it.clone(), sp)?;
    b.set_region_results(l_body, &[l_add])?;
    let mut prev_fid = b.add_function(interner.intern("f0"), l_body, false, sp)?;
    for k in 1..=7 {
        let (fb, fp) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
        let (_, a) = b.emit_apply(
            fb,
            ApplyTarget::Direct(prev_fid),
            &[fp[0]],
            std::slice::from_ref(&it),
            sp,
        )?;
        let (_, c) = b.emit_apply(
            fb,
            ApplyTarget::Direct(prev_fid),
            &[fp[0]],
            std::slice::from_ref(&it),
            sp,
        )?;
        let (_, s) = b.emit_prim(fb, PrimOp::Add, &[a[0], c[0]], it.clone(), sp)?;
        b.set_region_results(fb, &[s])?;
        prev_fid = b.add_function(interner.intern(&format!("f{k}")), fb, k == 7, sp)?;
    }
    let mut zir = b.finish();
    let cfg = InlineSmallConfig {
        max_callee_nodes: 8,
        max_caller_growth: 16,
        max_module_growth: 64,
        ..InlineSmallConfig::default()
    };
    let nodes_before = zir.nodes.len();
    let _st = inline_small_helpers(&mut zir, &cfg);
    assert!(
        zir.nodes.len() <= nodes_before + cfg.max_module_growth + 16,
        "BUG #4a: stale eligibility caused exponential blowup: {} -> {} nodes (budget {})",
        nodes_before,
        zir.nodes.len(),
        cfg.max_module_growth
    );

    // (b) Duplicate-key RecordMake must fold last-wins (v2), matching runtime record.rs.
    let mut b2 = ModuleBuilder::new();
    let sym_a = interner.intern("a");
    let (hb, hp) = b2.create_region(
        RegionKind::Function,
        &[ParamSpec::new(it.clone()), ParamSpec::new(it.clone())],
    )?;
    let (_, ka1) = b2.emit_const(hb, ConstVal::Atom(sym_a), at.clone(), sp)?;
    let (_, ka2) = b2.emit_const(hb, ConstVal::Atom(sym_a), at.clone(), sp)?;
    let (_, rmk) = b2.emit_prim(
        hb,
        PrimOp::RecordMake,
        &[ka1, hp[0], ka2, hp[1]],
        at.clone(),
        sp,
    )?;
    b2.set_region_results(hb, &[rmk])?;
    let hfid = b2.add_function(interner.intern("mk_dup"), hb, false, sp)?;
    let (mb, mp) = b2.create_region(
        RegionKind::Function,
        &[ParamSpec::new(it.clone()), ParamSpec::new(it.clone())],
    )?;
    let (_, call) = b2.emit_apply(
        mb,
        ApplyTarget::Direct(hfid),
        &[mp[0], mp[1]],
        std::slice::from_ref(&at),
        sp,
    )?;
    let (_, got) = b2.emit_prim(mb, PrimOp::RecordGet(sym_a), &[call[0]], it.clone(), sp)?;
    b2.set_region_results(mb, &[got])?;
    let mfid = b2.add_function(interner.intern("main"), mb, true, sp)?;
    let mut zir2 = b2.finish();
    let _ = inline_small_helpers(&mut zir2, &InlineSmallConfig::default());
    let rc2 = plan_module_rc(&zir2)?;
    let atoms2 = AtomTable::from_interner(&mut interner);
    let jit2 = JitModule::compile(
        &zir2,
        &rc2,
        JitConfig {
            atoms: atoms2,
            ..JitConfig::default()
        },
    )?;
    let mut ctx2 = RtContext::new(DEFAULT_STACK_LIMIT);
    let v11 = OwnedWord::int(11);
    let v22 = OwnedWord::int(22);
    let out = jit2.call_func_owned(mfid, &mut ctx2, &[&v11, &v22])?;
    assert_eq!(
        out.as_int(),
        Some(22),
        "BUG #4b: duplicate-key RecordMake folded first-wins instead of last-wins"
    );
    ctx2.heap.release(out)?;
    assert_eq!(ctx2.heap.live_objects(), 0);
    Ok(())
}

/// BUG #6 reproducer: `zed/backend/link` Safe ICF `R_X64_PC32` / unwind bugs, Mach-O 36-bit
/// rebase truncation, Wasm `R_WASM_ADDR_I32` truncation, and PE SEH unwind frame truncation.
#[test]
fn repro_bug6_backend_link_icf_macho_wasm_pe() -> TestRes {
    let tmp = TempDir::new("link_audit")?;
    let link_dir = repo_root().join("zed/backend/link");
    for entry in fs::read_dir(&link_dir)? {
        let p = entry?.path();
        let is_zed = p.extension().and_then(|e| e.to_str()) == Some("zed");
        let is_man = p.file_name().and_then(|n| n.to_str()) == Some("zed.manifest");
        if (is_zed || is_man)
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let driver = r#"
import icf.{ui_safe_icf};
import macho64_link.{macho64_link};
import pe_coff_tables.{pe_unwind_valid};
import unit_image.{
  R_WASM_ADDR_I32,
  R_X64_ABS64,
  R_X64_PC32,
  SEC_DATA,
  SEC_RODATA,
  SEC_TEXT,
  TGT_ATOM,
  ui_add_atom,
  ui_add_reloc,
  ui_add_unwind,
  ui_gc_sections,
  ui_set_entry,
  unit_image_new,
};
import wasm32_wasi_link.{wasm32_wasi_link};

main() -> int {
  // (a) Safe ICF must pin x86-64 LEA (R_X64_PC32) targets (not call/jmp).
  i0 = unit_image_new(#x86_64);
  i1 = ui_add_atom(i0, "main", SEC_TEXT, [72, 141, 5, 0, 0, 0, 0, 72, 141, 21, 0, 0, 0, 0, 195], 1, 0);
  i2 = ui_add_atom(i1, "f1", SEC_TEXT, [195], 1, 0);
  i3 = ui_add_atom(i2, "f2", SEC_TEXT, [195], 1, 0);
  i4 = ui_add_reloc(i3, 0, 3, R_X64_PC32, 1, TGT_ATOM, -4);
  i5 = ui_add_reloc(i4, 0, 10, R_X64_PC32, 2, TGT_ATOM, -4);
  icf_lea = ui_safe_icf(ui_set_entry(i5, 0), []);
  a_ok = if icf_lea.folded_count == 0 then 1 else 0;

  // (b) Safe ICF must not fold atoms with differing unwind metadata.
  u0 = unit_image_new(#x86_64);
  u1 = ui_add_atom(u0, "main", SEC_TEXT, [232, 0, 0, 0, 0, 232, 0, 0, 0, 0, 195], 1, 0);
  u2 = ui_add_atom(u1, "u1", SEC_TEXT, [195], 1, 0);
  u3 = ui_add_atom(u2, "u2", SEC_TEXT, [195], 1, 0);
  u4 = ui_add_reloc(u3, 0, 1, R_X64_PC32, 1, TGT_ATOM, -4);
  u5 = ui_add_reloc(u4, 0, 6, R_X64_PC32, 2, TGT_ATOM, -4);
  u6 = ui_add_unwind(ui_set_entry(u5, 0), 2, 4, 32, 1);
  icf_unw = ui_safe_icf(u6, []);
  b_ok = if icf_unw.folded_count == 0 then 2 else 0;

  // (c) Mach-O negative rebase target must fail closed with #linkError.
  m0 = unit_image_new(#x86_64);
  m1 = ui_add_atom(m0, "main", SEC_TEXT, [72, 141, 5, 0, 0, 0, 0, 195], 4, 0);
  m2 = ui_add_atom(m1, "d0", SEC_DATA, [0, 0, 0, 0, 0, 0, 0, 0], 8, 0);
  m2b = ui_add_reloc(ui_set_entry(m2, 0), 0, 3, R_X64_PC32, 1, TGT_ATOM, -4);
  m3 = ui_add_reloc(m2b, 1, 0, R_X64_ABS64, 0, TGT_ATOM, 68719476736);
  c_ok = match macho64_link(m3, "t") { #linkError -> 4, _ -> 0 };

  // (d) Wasm R_WASM_ADDR_I32 overflow (2^32) must fail closed with #linkError.
  w0 = unit_image_new(#wasm32);
  w1 = ui_add_atom(w0, "main", SEC_TEXT, [0, 11], 1, 0);
  w2 = ui_add_atom(w1, "ro", SEC_RODATA, [1, 2, 3, 4], 4, 0);
  w3 = ui_add_atom(w2, "da", SEC_DATA, [0, 0, 0, 0], 4, 0);
  w3b = ui_add_reloc(ui_set_entry(w3, 0), 0, 0, R_WASM_ADDR_I32, 2, TGT_ATOM, 0);
  w4 = ui_add_reloc(w3b, 2, 0, R_WASM_ADDR_I32, 1, TGT_ATOM, 4294967296);
  d_ok = match wasm32_wasi_link(w4) { #linkError -> 8, _ -> 0 };

  // (e) PE SEH unwind frame >= 2^32 (x64) / >= 2^28 (arm64) must fail validation.
  p0 = ui_add_unwind(ui_set_entry(ui_add_atom(unit_image_new(#x86_64), "main", SEC_TEXT, [195, 195, 195, 195, 195, 195, 195, 195], 4, 0), 0), 0, 8, 4294967296, 0);
  p1 = ui_add_unwind(ui_set_entry(ui_add_atom(unit_image_new(#aarch64), "main", SEC_TEXT, [192, 3, 95, 214], 4, 0), 0), 0, 4, 268435456, 0);
  e_ok = if !pe_unwind_valid(p0, ui_gc_sections(p0)) && !pe_unwind_valid(p1, ui_gc_sections(p1)) then 16 else 0;

  a_ok + b_ok + c_ok + d_ok + e_ok
}
"#;
    let driver_path = tmp.path().join("driver.zed");
    fs::write(&driver_path, driver)?;
    let ws = load_workspace_from_file(&driver_path, &PackageConfig::default())?;
    let linked = link_workspace_to_source(&ws);
    let compiled = compile_source_with_mode(
        "driver.zed",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !compiled.has_errors(),
        "driver errors:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0);
    assert_eq!(
        out.canonical, "int:31",
        "BUG #6 bitmask (1=icf_lea, 2=icf_unw, 4=macho_rebase, 8=wasm_i32, 16=pe_unwind), got {}",
        out.canonical
    );
    Ok(())
}
