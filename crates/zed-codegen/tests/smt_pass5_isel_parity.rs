//! Offline Z3 SMT Pass 5 — Instruction Selection, Range-Check Fusion &
//! `@cryptosafe` Branchless Superoptimization: Unit, 4-Way Differential Parity
//! (`zed-kernel == Baseline JIT == Proof-Opt JIT == stripped AOT ELF < 1 MB`),
//! and Negative-Control Regression Tests.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ssa_range_opt::{
    RangeCheckPlan, fuse_range_bounds, is_redundant_bitmask, lea_scale_factor,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable, rt_cmp,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::Word;
use zed_rt::{MainLimits, PortCaps, RtContext};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType,
    plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed-smt5-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn eval_range_plan(plan: RangeCheckPlan, x: i64) -> bool {
    let diff = x.wrapping_sub(plan.base).cast_unsigned();
    match (plan.outside, plan.inclusive) {
        (false, true) => diff <= plan.width,
        (false, false) => diff < plan.width,
        (true, true) => diff > plan.width,
        (true, false) => diff >= plan.width,
    }
}

#[test]
fn fuse_range_bounds_all_8_cases_and_negative_controls() {
    let samples: &[i64] = &[
        i64::MIN,
        i64::MIN + 1,
        -100,
        -1,
        0,
        1,
        5,
        10,
        11,
        50,
        i64::MAX - 1,
        i64::MAX,
    ];
    let pairs: &[(i64, i64)] = &[
        (0, 10),
        (-10, 10),
        (5, 5),
        (5, 6),
        (i64::MIN, i64::MAX),
        (i64::MIN, 0),
        (0, i64::MAX),
        (i64::MAX - 2, i64::MAX),
    ];
    for &(lo, hi) in pairs {
        // 4 inside (And) cases
        let p1 = fuse_range_bounds(true, PrimOp::Ge, lo, PrimOp::Le, hi).expect("Ge/Le");
        let p2 = fuse_range_bounds(true, PrimOp::Ge, lo, PrimOp::Lt, hi).expect("Ge/Lt");
        for &x in samples {
            assert_eq!(eval_range_plan(p1, x), x >= lo && x <= hi);
            assert_eq!(eval_range_plan(p2, x), x >= lo && x < hi);
        }
        if lo < i64::MAX && hi > lo {
            let p3 = fuse_range_bounds(true, PrimOp::Gt, lo, PrimOp::Le, hi).expect("Gt/Le");
            let p4 = fuse_range_bounds(true, PrimOp::Gt, lo, PrimOp::Lt, hi).expect("Gt/Lt");
            for &x in samples {
                assert_eq!(eval_range_plan(p3, x), x > lo && x <= hi);
                assert_eq!(eval_range_plan(p4, x), x > lo && x < hi);
            }
        }
        // 4 outside (Or) cases
        let p5 = fuse_range_bounds(false, PrimOp::Lt, lo, PrimOp::Gt, hi).expect("Lt/Gt");
        let p6 = fuse_range_bounds(false, PrimOp::Lt, lo, PrimOp::Ge, hi).expect("Lt/Ge");
        for &x in samples {
            assert_eq!(eval_range_plan(p5, x), x < lo || x > hi);
            assert_eq!(eval_range_plan(p6, x), x < lo || x >= hi);
        }
        if lo < i64::MAX && hi > lo {
            let p7 = fuse_range_bounds(false, PrimOp::Le, lo, PrimOp::Gt, hi).expect("Le/Gt");
            let p8 = fuse_range_bounds(false, PrimOp::Le, lo, PrimOp::Ge, hi).expect("Le/Ge");
            for &x in samples {
                assert_eq!(eval_range_plan(p7, x), x <= lo || x > hi);
                assert_eq!(eval_range_plan(p8, x), x <= lo || x >= hi);
            }
        }
    }
    // Negative controls: lo == i64::MAX, inverted bounds, and invalid op pairs fail closed.
    assert!(fuse_range_bounds(false, PrimOp::Le, i64::MAX, PrimOp::Gt, i64::MAX).is_none());
    assert!(fuse_range_bounds(false, PrimOp::Le, i64::MAX, PrimOp::Ge, i64::MAX).is_none());
    assert!(fuse_range_bounds(false, PrimOp::Le, 10, PrimOp::Gt, 10).is_none());
    assert!(fuse_range_bounds(false, PrimOp::Le, 10, PrimOp::Ge, 10).is_none());
    assert!(fuse_range_bounds(false, PrimOp::Le, 20, PrimOp::Gt, 10).is_none());
    assert!(fuse_range_bounds(true, PrimOp::Eq, 0, PrimOp::Ne, 10).is_none());

    // Helper checks: is_redundant_bitmask & lea_scale_factor.
    assert!(is_redundant_bitmask(0xFF, 0, 200));
    assert!(!is_redundant_bitmask(0xFF, -1, 200));
    assert!(!is_redundant_bitmask(0xFE, 0, 100));
    assert!(!is_redundant_bitmask(-1, 0, 10));
    assert_eq!(lea_scale_factor(2), Some((1, false)));
    assert_eq!(lea_scale_factor(3), Some((1, true)));
    assert_eq!(lea_scale_factor(4), Some((2, false)));
    assert_eq!(lea_scale_factor(5), Some((2, true)));
    assert_eq!(lea_scale_factor(8), Some((3, false)));
    assert_eq!(lea_scale_factor(9), Some((3, true)));
    assert_eq!(lea_scale_factor(7), None);
}

#[expect(
    unsafe_code,
    reason = "test exercises unsafe JIT execution and RtHeap leak check"
)]
fn assert_four_way_parity(tag: &str, src: &str, expected: i64) -> TestRes {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "{tag}: check failed: p={:?} r={:?} t={:?}",
        p.errors,
        r.errors,
        t.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let main_sym: SymId = interner.intern("main");
    let exp_str = format!("int:{expected}");

    // 1. zed-kernel reference interpreter
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    assert_eq!(
        format!("{k_val:?}"),
        format!("Int(Int(Small({expected})))"),
        "{tag}: kernel mismatch"
    );

    // 2. Baseline JIT (enable_proof_opts: false)
    let jit_base = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    let mut rt_base = RtContext::new(512);
    // SAFETY: `main` takes 0 args on a fresh RtContext.
    let w_base = unsafe { jit_base.call_by_name(main_sym, &mut rt_base, &[])? };
    assert_eq!(
        // SAFETY: `w_base` was returned by `rt_base` and is still live.
        unsafe { rt_cmp::format_word_canonical(&rt_base, w_base) },
        exp_str
    );
    // SAFETY: `w_base` is owned by the caller with RC 1.
    unsafe { rt_base.heap.dec_rc(w_base)? };
    assert_eq!(rt_base.heap.live_objects(), 0, "{tag}: baseline JIT leak");

    // 3. Proof-Opt JIT (enable_proof_opts: true — exercises Pass 5 superopts)
    let jit_opt = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut rt_opt = RtContext::new(512);
    // SAFETY: `main` takes 0 args on a fresh RtContext.
    let w_opt = unsafe { jit_opt.call_by_name(main_sym, &mut rt_opt, &[])? };
    assert_eq!(
        // SAFETY: `w_opt` was returned by `rt_opt` and is still live.
        unsafe { rt_cmp::format_word_canonical(&rt_opt, w_opt) },
        exp_str
    );
    // SAFETY: `w_opt` is owned by the caller with RC 1.
    unsafe { rt_opt.heap.dec_rc(w_opt)? };
    assert_eq!(rt_opt.heap.live_objects(), 0, "{tag}: proof-opt JIT leak");

    // 4. Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols)
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: 512,
        port_caps: PortCaps::default(),
        main_limits: MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: tag.to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &aot_cfg,
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(
        linked.size_bytes < 1_000_000,
        "{tag}: stripped AOT ELF {} bytes >= 1 MB",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    assert!(
        !elf_bytes
            .windows(10)
            .any(|w| w == b"zed_driver" || w == b"cranelift_"),
        "{tag}: stripped AOT ELF must contain 0 compiler symbols"
    );
    let out = Command::new(&linked.path).output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "{tag}: AOT exited {:?}",
        out.status
    );
    assert_eq!(
        String::from_utf8(out.stdout)?.trim_end_matches('\n'),
        exp_str,
        "{tag}: AOT stdout mismatch"
    );
    Ok(())
}

#[test]
fn four_way_parity_range_fusion_select_shl_f64_and_algebraic_folds() -> TestRes {
    let src = r#"
outside_le_gt(x: int[0..=100]) -> int = if x <= 10 || x > 50 then 1 else 0;
outside_le_ge(x: int[0..=100]) -> int = if x <= 10 || x >= 50 then 1 else 0;
sel_shl(c: bool, x: int[0..=1000]) -> int = if c then shl(x, 3) else shr(x, 1);
sel_f64(c: bool, a: f64, b: f64) -> f64 = if c then a + b else a - b;
alg_folds(x: int[0..=1000]) -> int {
  a = bitAnd(x, x);
  b = bitOr(x, x);
  c = bitOr(x, -1);
  d = bitXor(x, x);
  e = x - x;
  f = x + x;
  a + b + c + d + e + f
}
main() -> int {
  r1 = outside_le_gt(10) * 1 + outside_le_gt(11) * 2 + outside_le_gt(50) * 4 + outside_le_gt(51) * 8;
  r2 = outside_le_ge(10) * 16 + outside_le_ge(11) * 32 + outside_le_ge(49) * 64 + outside_le_ge(50) * 128;
  s1 = sel_shl(true, 7) + sel_shl(false, 20);
  f1 = if sel_f64(true, 1.5, 2.5) == 4.0 && sel_f64(false, 5.0, 2.0) == 3.0 then 1000 else 0;
  a1 = alg_folds(25);
  r1 + r2 + s1 + f1 + a1
}
"#;
    assert_four_way_parity("smt5_range_select_alg", src, 1318)
}

#[test]
fn four_way_parity_cryptosafe_ct_masks_and_midpoints() -> TestRes {
    let src = r#"
ct_eq_mask(a: int[-10000..=10000], b: int[-10000..=10000]) -> int {
  d = bitXor(a, b);
  bitXor(shr(bitOr(d, -d), 63), -1)
}
ct_select_mask(m: int, a: int[-10000..=10000], b: int[-10000..=10000]) -> int =
  bitXor(b, bitAnd(bitXor(a, b), m));
ct_lt_s_mask(a: int[-10000..=10000], b: int[-10000..=10000]) -> int {
  d = a - b;
  shr(bitXor(d, bitAnd(bitXor(a, b), bitXor(d, a))), 63)
}
ct_avg_floor(a: int[-10000..=10000], b: int[-10000..=10000]) -> int =
  bitAnd(a, b) + shr(bitXor(a, b), 1);
ct_avg_ceil(a: int[-10000..=10000], b: int[-10000..=10000]) -> int =
  bitOr(a, b) - shr(bitXor(a, b), 1);
main() -> int {
  e1 = ct_select_mask(ct_eq_mask(42, 42), 100, 1);
  e2 = ct_select_mask(ct_eq_mask(42, 43), 100, 2);
  l1 = ct_select_mask(ct_lt_s_mask(-5, 3), 200, 3);
  l2 = ct_select_mask(ct_lt_s_mask(3, -5), 200, 4);
  af = ct_avg_floor(-7, 2);
  ac = ct_avg_ceil(-7, 2);
  e1 + e2 + l1 + l2 + af + ac
}
"#;
    assert_four_way_parity("smt5_ct_masks_avg", src, 301)
}

#[test]
fn four_way_parity_nested_select_and_range_bit_lea_rotl_coverage() -> TestRes {
    let src = r#"
clamp_i(x: int[-1000..=1000], lo: int[-1000..=1000], hi: int[-1000..=1000]) -> int =
  if x < lo then lo else if x > hi then hi else x;
signum_i(x: int[-1000..=1000]) -> int =
  if x < 0 then -1 else if x > 0 then 1 else 0;
nested_bool(c: bool, a: int[0..=100], b: int[0..=100]) -> bool =
  if c then (if a < b then true else a == b) else false;
nested_f32(c1: bool, c2: bool, a: f32, b: f32) -> f32 =
  if c1 then (if c2 then a + b else a - b) else a * b;
nested_f64(c1: bool, c2: bool, a: f64, b: f64) -> f64 =
  if c1 then (if c2 then a + b else -a) else a * b;
nested_shl(c1: bool, c2: bool, x: int[0..=1000]) -> int =
  if c1 then (if c2 then shl(x, 2) else shr(x, 1)) else bitXor(x, 7);
nested_div_fb(c1: bool, c2: bool, x: int[1..=100]) -> int =
  if c1 then (if c2 then x / 2 else x) else x;
nested_atom_fb(c1: bool, c2: bool) -> #a | #b | #c =
  if c1 then (if c2 then #a else #b) else #c;
range_forms(x: int[-50..=100], y: int[-50..=100], flag: bool) -> int {
  b0 = if x >= 0 && x <= 10 then 1 else 0;
  b1 = if x >= 1 && x < 10 then 2 else 0;
  b2 = if 10 <= x && x <= 50 then 4 else 0;
  b3 = if x <= 50 && x >= 10 then 8 else 0;
  b4 = if x >= 0 && y <= 10 then 16 else 0;
  b5 = if x >= 0 then x <= 10 else true;
  b6 = if x is int[10..=50] then 32 else 0;
  b7 = if x > 0 then x <= 10 else flag;
  b0 + b1 + b2 + b3 + b4 + (if b5 then 64 else 0) + b6 + (if b7 then 0 else 0)
}
bit_lea_rotl(x: int[0..=200], y: int[0..=200]) -> int {
  m0 = bitAnd(x, 0);
  m1 = bitAnd(x, -1);
  m2 = bitAnd(x, 255);
  blsr = bitAnd(x, x - 1);
  blsi = bitAnd(x, -x);
  o0 = bitOr(x, 0) + bitOr(0, x) + bitXor(x, 0) + bitXor(0, x);
  lea = (x * 2 + y) + (x * 3 + y) + (4 * x + y) + (5 * x + y);
  m0 + m1 + m2 + blsr + blsi + o0 + lea
}
rotl32_pair(x: int[0..=4294967295]) -> int {
  r1 = bitOr(bitAnd(shl(x, 7), 4294967295), shr(x, 25));
  r2 = bitOr(shr(x, 25), bitAnd(4294967295, shl(x, 7)));
  n1 = bitOr(bitAnd(x, 7), x);
  n2 = bitOr(bitAnd(x + 1, 4294967295), shr(x, 25));
  n3 = bitOr(bitAnd(shl(x, 7), 4294967295), x + 1);
  (r1 - r2) + (n1 - n1) + (n2 - n2) + (n3 - n3)
}
main() -> int {
  c = clamp_i(-5, 0, 10) + clamp_i(5, 0, 10) + clamp_i(25, 0, 10);
  s = signum_i(-3) + signum_i(0) + signum_i(9);
  nb = if nested_bool(true, 3, 5) && !nested_bool(false, 3, 5) then 10 else 0;
  nf32 = if nested_f32(true, true, 1.0f32, 2.0f32) == 3.0f32 then 20 else 0;
  nf64 = if nested_f64(true, false, 4.0, 2.0) == -4.0 then 30 else 0;
  ns = nested_shl(true, true, 5) + nested_shl(true, false, 8) + nested_shl(false, false, 3);
  nd = nested_div_fb(true, true, 10) + (if nested_atom_fb(true, false) == #b then 1 else 0);
  rf = range_forms(5, 5, false) + range_forms(20, 20, true);
  bl = bit_lea_rotl(12, 3) + rotl32_pair(305419896);
  c + s + nb + nf32 + nf64 + ns + nd + rf + bl
}
"#;
    // Expected: c=15, s=0, nb=10, nf32=20, nf64=30, ns=20+4+4=28, nd=5+1=6,
    // rf: range_forms(5,5)=1+2+0+0+16+64+0=83; range_forms(20,20)=0+0+4+8+0+0+32=44 -> 127
    // bl: bit_lea_rotl(12,3): m0=0, m1=12, m2=12, blsr=8, blsi=4, o0=48,
    //     lea=(27)+(39)+(51)+(63)=180, r1-r2=0 -> 264
    // total = 15+0+10+20+30+28+6+127+264 = 500
    assert_four_way_parity("smt5_nested_select_and_bit_ops", src, 500)
}

#[test]
#[expect(
    unsafe_code,
    reason = "test exercises unsafe JIT execution and RtHeap leak check"
)]
fn eager_and_or_range_fusion_zir_jit() -> TestRes {
    let mut it = Interner::new();
    let atoms = AtomTable::from_interner(&mut it);
    let mut b = ModuleBuilder::new();
    let mut int_f = EdgeFact::typed(ZirType::Int);
    int_f.domain = Some(DomainSummary::from_interval(IntInterval {
        lo: Some(Int::from(-100)),
        hi: Some(Int::from(100)),
    }));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let sp = Span::synthetic();

    // fn eager_in(x: int) -> bool = (x >= 10) & (x <= 50)
    let in_sym = it.intern("eager_in");
    let (_, r1, p1) = b.begin_function(
        in_sym,
        &[ParamSpec {
            name: Some(it.intern("x")),
            fact: int_f.clone(),
        }],
        true,
        sp,
    )?;
    let (_, c10) = b.emit_const(r1, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, c50) = b.emit_const(r1, ConstVal::Int(Int::from(50)), int_f.clone(), sp)?;
    let (_, ge) = b.emit_prim(r1, PrimOp::Ge, &[p1[0], c10], bool_f.clone(), sp)?;
    let (_, le) = b.emit_prim(r1, PrimOp::Le, &[p1[0], c50], bool_f.clone(), sp)?;
    let (_, and_v) = b.emit_prim(r1, PrimOp::And, &[ge, le], bool_f.clone(), sp)?;
    b.set_region_results(r1, &[and_v])?;

    // fn eager_out(x: int) -> bool = (x <= 10) | (x > 50)
    let out_sym = it.intern("eager_out");
    let (_, r2, p2) = b.begin_function(
        out_sym,
        &[ParamSpec {
            name: Some(it.intern("x")),
            fact: int_f.clone(),
        }],
        true,
        sp,
    )?;
    let (_, d10) = b.emit_const(r2, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, d50) = b.emit_const(r2, ConstVal::Int(Int::from(50)), int_f.clone(), sp)?;
    let (_, le2) = b.emit_prim(r2, PrimOp::Le, &[p2[0], d10], bool_f.clone(), sp)?;
    let (_, gt2) = b.emit_prim(r2, PrimOp::Gt, &[p2[0], d50], bool_f.clone(), sp)?;
    let (_, or_v) = b.emit_prim(r2, PrimOp::Or, &[le2, gt2], bool_f.clone(), sp)?;
    b.set_region_results(r2, &[or_v])?;

    // fn eager_xor(x: int) -> bool = (x >= 10) ^ (x <= 50) (hits `_ => return None`)
    let xor_sym = it.intern("eager_xor");
    let (_, r3, p3) = b.begin_function(
        xor_sym,
        &[ParamSpec {
            name: Some(it.intern("x")),
            fact: int_f.clone(),
        }],
        true,
        sp,
    )?;
    let (_, e10) = b.emit_const(r3, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, e50) = b.emit_const(r3, ConstVal::Int(Int::from(50)), int_f, sp)?;
    let (_, ge3) = b.emit_prim(r3, PrimOp::Ge, &[p3[0], e10], bool_f.clone(), sp)?;
    let (_, le3) = b.emit_prim(r3, PrimOp::Le, &[p3[0], e50], bool_f.clone(), sp)?;
    let (_, xor_v) = b.emit_prim(r3, PrimOp::Xor, &[ge3, le3], bool_f, sp)?;
    b.set_region_results(r3, &[xor_v])?;

    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let mut rt = RtContext::new(512);
    for (x, exp_in, exp_out, exp_xor) in [
        (9, false, true, true),
        (10, true, true, false),
        (25, true, false, false),
        (51, false, true, true),
    ] {
        // SAFETY: each compiled ZIR function takes 1 unboxed/small-int `Word` on `rt`.
        let w1 = unsafe { jit.call_by_name(in_sym, &mut rt, &[Word::int(x)])? };
        // SAFETY: same 1-arg calling contract on `rt`.
        let w2 = unsafe { jit.call_by_name(out_sym, &mut rt, &[Word::int(x)])? };
        // SAFETY: same 1-arg calling contract on `rt`.
        let w3 = unsafe { jit.call_by_name(xor_sym, &mut rt, &[Word::int(x)])? };
        assert_eq!(w1.as_bool(), Some(exp_in));
        assert_eq!(w2.as_bool(), Some(exp_out));
        assert_eq!(w3.as_bool(), Some(exp_xor));
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
