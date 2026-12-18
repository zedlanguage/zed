//! Control-flow cold-path layout, unboxed `Gamma` merges, branchless `Gamma` fusion,
//! 4-way `< 1 MB` ELF parity, and Core-0 PMU `1x -> 8x` scaling verification suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, FuncCodegenInfo, InspectConfig,
    JitConfig, JitModule, LinkConfig, OptLevel, emit_module_object, inspect_module_codegen,
    link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const CTRL_GAMMA_FUSE_SRC: &str = r#"
type OptPair = #empty | #bad | #skip | (int, int);
type BoundedI = int[-1000000..=1000000];
local heavy_sum(n: int, seed: int) -> int =
  loop i { initial acc = seed; while i < n; acc' = acc + ((i * 7 + 3) mod 97); acc' };
local make_opt_pair(m: int) -> OptPair =
  if m == 0 { #empty } else { if m == 1 { #bad } else { if m == 2 { #skip } else { (m * 3, m + 5) } } };
else_two_arms(m: int) -> int {
  v = if m == 0 { #errA } else { if m == 1 { #errB } else { m * 4 } };
  v else #errA -> -10, #errB -> -20
}
else_switch_four(m: int) -> int {
  v = if m == 0 { #e0 } else { if m == 1 { #e1 } else {
    if m == 2 { #e2 } else { if m == 3 { #e3 } else { if m == 4 { #e9 } else { m * 5 } } } } };
  v else #e0 -> 10, #e1 -> 20, #e2 -> 30, #e3 -> 40, #_ -> 99
}
else_niched_pair(m: int) -> int {
  h = (make_opt_pair(m) else #empty -> (1, 2), #bad -> (3, 4));
  (a, b) = h else #skip -> (7, 8); a * 10 + b
}
unboxed_bool_gamma(flag: bool, n: int) -> int =
  if flag { heavy_sum(n, 1) } else { heavy_sum(n, 2) };
guarded_int_merge(mode: int, flag: bool, n: int) -> int {
  r = if mode == 0 { #halt } else { if flag { heavy_sum(n, 5) } else { heavy_sum(n, 9) } };
  r else #halt -> -33
}
multi_out_inline(x: BoundedI, y: BoundedI) -> int {
  (u, v) = if x < y { (x + 1, y - 1) } else { (y + 1, x - 1) };
  (p, q) = if u == v { (u + 2, v) } else { (u - 2, v) }; p * 3 + q
}
nested_inline_pair(c1: bool, c2: bool, x: BoundedI) -> int {
  (a, b) = if c1 { if c2 { (x + 1, x) } else { (x, x + 1) } } else { (x + 2, x) }; a + b
}
single_over_budget(flag: bool, x: BoundedI) -> int =
  if flag { ((x + 1) * 2) - 3 } else { ((x + 4) * 3) - 5 };
@cryptosafe
cs_float_gamma(flag: bool, a: f64, b: f64) -> int {
  (u, v) = if flag { (a + 1.0, b) } else { (b + 2.0, a) }; if u + v > 0.0 { 1 } else { 0 }
}
fused_inv_branchless(x: BoundedI, y: BoundedI) -> int {
  lt = x < y; ge = y <= x; eq = x == y; ne = y != x; gt = x > y; lt_sw = y < x;
  a = if lt { x + 3 } else { y + 5 }; b = if ge { a + 7 } else { a + 11 };
  c = if eq { b + 1 } else { b + 2 }; d = if ne { c + 4 } else { c + 8 };
  e = if gt { x + 1 } else { y + 2 }; f = if lt_sw { e + 3 } else { e + 5 }; d + e + f
}
fused_cfg_heavy(flag: bool, x: BoundedI) -> int {
  inv = !flag;
  a = if flag { ((x + 1) * 2 - 3) + (x mod 7) } else { ((x + 2) * 3 - 5) + (x mod 11) };
  if inv { ((a + 4) * 2 - 1) + (x mod 5) } else { ((a + 6) * 2 - 3) + (x mod 13) }
}
fused_budget_and_mismatch(x: BoundedI, y: BoundedI, z: BoundedI, fa: f64, fb: f64) -> int {
  c1 = x >= y; c2 = x >= y; c3 = x <= y; c4 = x == y; c5 = x < z;
  c6 = c3 && c5; c7 = c4 || c5; f1 = fa < fb; f2 = fb <= fa;
  a = if c1 { (x + 1) * 2 - 3 } else { (y + 2) * 3 - 5 };
  b = if c2 { (a + 4) * 2 - 1 } else { (a + 6) * 2 - 3 };
  u = if c3 { x + 1 } else { y + 1 }; v = if c4 { u + 2 } else { u + 3 };
  w = if c5 { v + 4 } else { v + 5 }; p = if c6 { w + 1 } else { w + 2 };
  q = if c7 { p + 3 } else { p + 4 }; r = if f1 { q + 5 } else { q + 6 };
  s = if f2 { r + 7 } else { r + 8 }; a + b + s
}
tail_rec_gamma(n: int, acc: int) -> int =
  if n <= 0 { acc } else { if n mod 2 == 0 { tail_rec_gamma(n - 1, acc + 1) } else { acc + n } };
flat_map_small_str(k: Utf8String, v: int) -> int {
  m = Map(("a", 11), ("012345", 22), ("0123456789abcd", 33)).set("zedpl", v);
  m[k] else #notFound -> -1
}
cold_runtime_guards(arr: [int], d: int, arg: int) -> int {
  g = (if (12 / d) > 2 { arr[0] else #_ -> 0 } else { arr[1] else #_ -> 0 }) else #divByZero -> -41;
  t = (loop i { initial acc = 0; while (12 / d) > i; acc' = acc + (arr[0] else #_ -> 0) + i; acc' })
    else #divByZero -> -52;
  f1: int -> int = x -> x + (arr[2] else #_ -> 0); f2: int -> int = x -> x - (arr[0] else #_ -> 0);
  fn_pick = if d >= 0 { f1 } else { f2 };
  c = fn_pick(if d == 0 { 12 / d } else { arg }) else #divByZero -> -63; g + t + c
}
main() -> int = else_two_arms(0) + else_two_arms(1) + else_two_arms(5)
  + else_switch_four(0) + else_switch_four(2) + else_switch_four(4) + else_switch_four(6)
  + else_niched_pair(0) + else_niched_pair(1) + else_niched_pair(2) + else_niched_pair(4)
  + unboxed_bool_gamma(true, 5) + unboxed_bool_gamma(false, 5)
  + guarded_int_merge(0, true, 4) + guarded_int_merge(1, false, 4)
  + multi_out_inline(3, 9) + nested_inline_pair(true, false, 7) + single_over_budget(true, 6)
  + cs_float_gamma(true, 1.5, 2.5) + fused_inv_branchless(4, 8) + fused_inv_branchless(8, 4)
  + fused_cfg_heavy(true, 4) + fused_budget_and_mismatch(9, 4, 7, 1.5, 2.5) + tail_rec_gamma(6, 0)
  + flat_map_small_str("a", 44) + flat_map_small_str("0123456789abcd", 44)
  + cold_runtime_guards([10, 20, 30], 3, 25) + cold_runtime_guards([10, 20, 30], 0, 25);
"#;

const PMU_CTRL_FUSE_SRC: &str = r#"
make_tbl(n: int) -> [int] =
  loop i { initial out: [int] = []; while i < n; out' = out.push((i * 29 + 11) mod 509); out' };
hot_scan_fused(tbl: [int]) -> int = loop i {
  initial acc = 0; while i < tbl.len;
  x = tbl[i] else #_ -> 0; y = 250; lt = x < y; ge = y <= x;
  (u, v) = if lt { (x + 1, y - 1) } else { (y + 1, x - 1) };
  a = if ge { u + 3 } else { v + 5 }; b = if lt { a + 7 } else { a + 11 }; acc' = acc + b; acc'
};
probe_const_o1(tbl: [int]) -> int {
  x = tbl[0] else #_ -> 0; y = tbl[tbl.len - 1] else #_ -> 0;
  m = Map(("0123456789abcd", 33), ("zedpl", 44));
  k = m["0123456789abcd"] else #notFound -> 0;
  a = if x < y { x + k } else { y + k }; if y <= x { a + 1 } else { a + 2 }
}
alloc_fused_out(n: int) -> int {
  xs = loop i {
    initial out: [int] = []; while i < n;
    a = if i mod 2 == 0 { i + 3 } else { i + 7 };
    b = if i mod 2 != 0 { a + 1 } else { a + 2 }; out' = out.push(b); out'
  }; xs.len
}
neg_quadratic(n: int) -> int = loop i {
  initial total = 0; while i < n;
  inner = loop j { initial s = 0; while j < n; s' = s + ((i * 5 + j) mod 17); s' };
  total' = total + inner; total'
};
main() -> int = hot_scan_fused(make_tbl(32)) + probe_const_o1(make_tbl(16)) + alloc_fused_out(16);
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(name, src, CompileConfig::at(me), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let m = &cu.residual().ok_or("missing residual")?.residual_module;
    m.funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_jit(cu: &CompiledUnit, opt_level: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let r = cu.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        opt_level,
        enable_proof_opts: opt_level == OptLevel::Speed,
        atoms: cu.atoms,
    };
    Ok(JitModule::compile(
        &r.residual_module,
        &r.residual_rc_plan,
        cfg,
    )?)
}

fn clif_of<'a>(
    infos: &'a [FuncCodegenInfo],
    n: &str,
) -> Result<&'a FuncCodegenInfo, Box<dyn Error>> {
    infos
        .iter()
        .find(|f| f.name == n)
        .ok_or_else(|| format!("missing `{n}`").into())
}

#[test]
fn clif_cold_layout_unboxed_merges_small_inline_and_gamma_fusion_proofs() -> TestRes {
    let cu = compile_unit("ctrl_clif", CTRL_GAMMA_FUSE_SRC, MiddleEndLevel::Release)?;
    let r = cu.residual().ok_or("missing residual")?;
    let (m, rc, it) = (&r.residual_module, &r.residual_rc_plan, Some(&cu.interner));
    let infos = inspect_module_codegen(m, rc, cu.atoms, it, InspectConfig::default())?;
    let acfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: cu.atoms,
        ..AotConfig::default()
    };
    let _ = emit_module_object(m, rc, None, it, &acfg)?;
    for cold_fn in ["else_two_arms", "else_switch_four", "cold_runtime_guards"] {
        assert!(clif_of(&infos, cold_fn)?.clif.contains("cold:"));
    }
    assert!(
        !clif_of(&infos, "unboxed_bool_gamma")?
            .clif
            .contains("uextend.i64")
    );
    assert!(
        !clif_of(&infos, "guarded_int_merge")?
            .clif
            .contains(", i64):")
    );
    let mo = clif_of(&infos, "multi_out_inline")?;
    assert!(mo.clif.contains("select") && !mo.clif.contains("brif"));
    assert!(mo.vcode.as_deref().is_some_and(|v| !v.is_empty()));
    assert!(!clif_of(&infos, "nested_inline_pair")?.clif.contains("brif"));
    let fi = clif_of(&infos, "fused_inv_branchless")?;
    assert!(fi.clif.contains("select") && !fi.clif.contains("brif"));
    assert_eq!(
        clif_of(&infos, "fused_cfg_heavy")?
            .clif
            .matches("brif ")
            .count(),
        1
    );
    let fm = clif_of(&infos, "flat_map_small_str")?;
    assert!(fm.clif.contains("select") && (fm.clif.contains("63") || fm.clif.contains("0x3f")));
    Ok(())
}

#[test]
fn zir_niched_and_multiway_selectors_execute_soundly() -> TestRes {
    let mut it = Interner::new();
    let (_d, leaf) = (it.intern("d0"), it.intern("leaf"));
    let (atoms, sp) = (AtomTable::from_interner(&mut it), Span::synthetic());
    let iv = IntInterval::closed(Int::from(0), Int::from(100));
    let i64_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv));
    let tup_ty = ZirType::Tuple(vec![ZirType::Atom(Some(leaf)), ZirType::Atom(Some(leaf))]);
    let tree_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Atom(Some(leaf)), tup_ty]));
    let tree_c = tree_f.clone();
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let mut b = ModuleBuilder::new();
    let hp_spec = [ParamSpec::new(i64_f.clone())];
    let (hfid, hrid, hp) = b.begin_function(it.intern("id_i"), &hp_spec, true, sp)?;
    b.set_region_results(hrid, &[hp[0]])?;
    let ps = [
        ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ParamSpec::new(i64_f.clone()),
        ParamSpec::new(tree_f),
    ];
    let (fid, rid, p) = b.begin_function(it.intern("zir_niched"), &ps, false, sp)?;
    let (mut b3, mut n3) = (Vec::new(), Vec::new());
    for k in [10_i64, 20, 30] {
        let (rb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cb) = b.emit_const(rb, ConstVal::Int(Int::from(k)), i64_f.clone(), sp)?;
        b.set_region_results(rb, &[cb])?;
        b3.push(rb);
        let (rn, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cn) = b.emit_const(rn, ConstVal::Int(Int::from(k + 1)), i64_f.clone(), sp)?;
        b.set_region_results(rn, &[cn])?;
        n3.push(rn);
    }
    let i64_s = std::slice::from_ref(&i64_f);
    let (_, g_b3) = b.emit_gamma(rid, p[0], &[], &b3, i64_s, sp)?;
    let (_, g_n3) = b.emit_gamma(rid, p[1], &[], &n3, i64_s, sp)?;
    let (hn0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, hc0) = b.emit_apply(hn0, ApplyTarget::Direct(hfid), &[p[1]], i64_s, sp)?;
    b.set_region_results(hn0, &hc0)?;
    let (hn1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, hc1) = b.emit_apply(hn1, ApplyTarget::Direct(hfid), &[g_b3[0]], i64_s, sp)?;
    b.set_region_results(hn1, &hc1)?;
    let (_, g_nh) = b.emit_gamma(rid, p[1], &[], &[hn0, hn1], i64_s, sp)?;
    let mut pairs = Vec::new();
    for val in [3_i64, 4, 5, 6, 7, 8, 9, 11] {
        let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cv) = b.emit_const(r, ConstVal::Int(Int::from(val)), i64_f.clone(), sp)?;
        let (_, cu) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
        b.set_region_results(r, &[cv, cu])?;
        pairs.push(r);
    }
    let out_iu = [i64_f.clone(), unit_f];
    let (_, gn1) = b.emit_gamma(rid, p[1], &[], &pairs[0..2], &out_iu, sp)?;
    let (_, gn2) = b.emit_gamma(rid, p[1], &[], &pairs[2..4], &out_iu, sp)?;
    let (_, gi1) = b.emit_gamma(rid, p[1], &[], &pairs[4..6], &out_iu, sp)?;
    let (_, gi2) = b.emit_gamma(rid, p[1], &[], &pairs[6..8], &out_iu, sp)?;
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, s1) = b.emit_prim(rid, PrimOp::Add, &[g_n3[0], g_nh[0]], int_f.clone(), sp)?;
    let (_, s2) = b.emit_prim(rid, PrimOp::Add, &[gn1[0], gn2[0]], int_f.clone(), sp)?;
    let (_, s3) = b.emit_prim(rid, PrimOp::Add, &[gi1[0], gi2[0]], int_f.clone(), sp)?;
    let (_, s4) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], int_f.clone(), sp)?;
    let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[s4, s3], int_f, sp)?;
    b.set_region_results(rid, &[tot])?;
    let (mfid, mrid, _) = b.begin_function(it.intern("main"), &[], true, sp)?;
    let (_, cf) = b.emit_const(
        mrid,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, c5) = b.emit_const(mrid, ConstVal::Int(Int::from(5)), i64_f, sp)?;
    let (_, clf) = b.emit_const(mrid, ConstVal::Atom(leaf), tree_c, sp)?;
    let out_i = [EdgeFact::typed(ZirType::Int)];
    let (_, mr) = b.emit_apply(mrid, ApplyTarget::Direct(fid), &[cf, c5, clf], &out_i, sp)?;
    b.set_region_results(mrid, &mr)?;
    b.set_entry(mfid);
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let acfg = AotConfig {
        atoms,
        ..AotConfig::default()
    };
    let _ = emit_module_object(&m, &rc, None, Some(&it), &acfg)?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let jit = JitModule::compile(&m, &rc, jcfg)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_func_owned(mfid, &mut ctx, &[])?;
    assert_eq!(out.as_int(), Some(70));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn four_way_differential_parity_cold_errors_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join(format!("zed_ctrl_fuse_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    for (name, src) in [
        ("ctrl_gamma_fuse", CTRL_GAMMA_FUSE_SRC),
        ("pmu_ctrl_fuse", PMU_CTRL_FUSE_SRC),
    ] {
        let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);
        for (me, cg) in [
            (MiddleEndLevel::Off, OptLevel::Fast),
            (MiddleEndLevel::Release, OptLevel::Speed),
        ] {
            let cu = compile_unit(name, src, me)?;
            let jit = compile_jit(&cu, cg)?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let out = jit.call_func_owned(find_func(&cu, "main")?, &mut ctx, &[])?;
            let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(format!("int:{val}"), rep.kernel_canonical);
        }
        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let r = cu.residual().ok_or("missing residual")?;
        let exe = out_dir.join(format!("{name}_bin"));
        let acfg = AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        };
        let obj = emit_module_object(&r.residual_module, &r.residual_rc_plan, None, None, &acfg)?;
        let mut lcfg = LinkConfig::new(&exe);
        lcfg.strip = true;
        link_executable(&obj, &lcfg)?;
        let bytes = fs::read(&exe)?;
        assert!((bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
        let elf = inspect_elf64(&bytes)?;
        assert_eq!(elf.debug_bytes, 0);
        assert!(extract_elf_rpaths(&bytes)?.is_empty());
        assert!(
            elf.defined
                .iter()
                .all(|s| !COMPILER_SYMBOL_DENYLIST.iter().any(|d| s.name.contains(d)))
        );
        let out = Command::new(&exe)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(out.status.success());
        assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.kernel_canonical);
        eprintln!(
            "[4-way] {name}: canonical={} elf_bytes={} debug=0 rpaths=0",
            rep.kernel_canonical,
            bytes.len()
        );
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

fn measure_jit_fn(
    jit: &JitModule,
    label: &str,
    small_n: usize,
    iters: usize,
    prep_fid: Option<FuncId>,
    run_fid: FuncId,
) -> Result<ScalingReport, BenchError> {
    check_scaling(
        label,
        small_n,
        iters,
        |n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let n_arg = OwnedWord::int(n as i64);
            let arg = match prep_fid {
                Some(pf) => jit
                    .call_func_owned(pf, &mut ctx, &[&n_arg])
                    .unwrap_or_else(|_| OwnedWord::int(0)),
                None => n_arg,
            };
            (RefCell::new(ctx), arg)
        },
        |(ctx_cell, arg)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit
                .call_func_owned(run_fid, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    )
}

#[test]
fn core0_pmu_scaling_1x_to_8x_zero_heap_alloc_and_negative_controls() -> TestRes {
    let cu = compile_unit("pmu_ctrl", PMU_CTRL_FUSE_SRC, MiddleEndLevel::Release)?;
    let (mk, sc) = (
        find_func(&cu, "make_tbl")?,
        find_func(&cu, "hot_scan_fused")?,
    );
    let (co, al) = (
        find_func(&cu, "probe_const_o1")?,
        find_func(&cu, "alloc_fused_out")?,
    );
    let qd = find_func(&cu, "neg_quadratic")?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    let req_pmu = std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some();
    let rz = measure_jit_fn(&jit, "ctrl_gamma_fuse_hot_scan", 2_048, 5, Some(mk), sc)?;
    let rc = measure_jit_fn(&jit, "ctrl_gamma_fuse_const_probe", 512, 5, Some(mk), co)?;
    let ra = measure_jit_fn(&jit, "ctrl_gamma_fuse_alloc_out", 512, 5, None, al)?;
    for rep in [&rz, &rc, &ra] {
        eprintln!(
            "[PMU] {}: metric={:?} work={:.2}x bytes={}->{} ({:?})",
            rep.name, rep.metric, rep.work_ratio, rep.bytes_small, rep.bytes_large, rep.bytes_ratio
        );
        if req_pmu {
            assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
        }
    }
    rz.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rz.work_ratio <= WORK_CAP);
    rz.assert_bytes(BytesExpectation::ExpectZero)?;
    rc.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rc.assert_bytes(BytesExpectation::ExpectZero)?;
    ra.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(ra.work_ratio <= WORK_CAP);
    ra.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(ra.bytes_ratio.is_some_and(|r| r <= WORK_CAP));
    assert!(ra.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(rz.assert_bytes(BytesExpectation::MustAllocate).is_err());
    assert!(
        rz.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(
        rc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(measure_jit_fn(&jit, "neg_ctrl_quadratic", 48, 3, None, qd).is_err());
    Ok(())
}
