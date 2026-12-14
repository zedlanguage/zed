//! Wave O13 verification: 4-way parity, CLIF range/select/bit/LEA checks, and benchkit scaling.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::sync::Mutex;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::code_inspect::{EmitKind, InspectConfig, inspect_module_codegen};
use zed_codegen::ssa_range_opt::{
    RangeCheckPlan, fuse_range_bounds, is_redundant_bitmask, lea_scale_factor,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::{FileId, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

static SERIAL: Mutex<()> = Mutex::new(());

type TestRes = Result<(), Box<dyn Error>>;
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
    let fast = verify_differential(
        &format!("{name}_fast"),
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(speed.max_check_executions, 1);
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(speed.kernel_canonical, expected);
    assert_eq!(speed.jit_pre_pe_canonical, expected);
    assert_eq!(speed.jit_post_pe_canonical, expected);
    assert_eq!(speed.aot_canonical, expected);
    assert_eq!(fast.kernel_canonical, expected);
    assert_eq!(fast.aot_canonical, expected);
    Ok(())
}
fn compile_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let atoms = AtomTable::from_interner(&mut interner);
    Ok(JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?)
}
fn clif_for_source(src: &str) -> Result<String, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let atoms = AtomTable::from_interner(&mut interner);
    let infos = inspect_module_codegen(
        &elab.module,
        &elab.rc_plan,
        atoms,
        Some(&interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    let mut out = String::new();
    for info in infos {
        let _ = writeln!(out, "=== {} ===\n{}", info.name, info.clif);
    }
    Ok(out)
}
#[test]
fn wave_o13_unit_classifiers_and_negative_controls() {
    assert_eq!(
        fuse_range_bounds(true, PrimOp::Ge, 10, PrimOp::Le, 20),
        Some(RangeCheckPlan {
            base: 10,
            width: 10,
            inclusive: true,
            outside: false,
        })
    );
    assert_eq!(
        fuse_range_bounds(true, PrimOp::Ge, -5, PrimOp::Lt, 5),
        Some(RangeCheckPlan {
            base: -5,
            width: 10,
            inclusive: false,
            outside: false,
        })
    );
    assert_eq!(
        fuse_range_bounds(true, PrimOp::Gt, 0, PrimOp::Le, 10),
        Some(RangeCheckPlan {
            base: 1,
            width: 9,
            inclusive: true,
            outside: false,
        })
    );
    assert_eq!(
        fuse_range_bounds(true, PrimOp::Gt, 0, PrimOp::Lt, 10),
        Some(RangeCheckPlan {
            base: 1,
            width: 9,
            inclusive: false,
            outside: false,
        })
    );
    let plan = |base, width, inclusive, outside| {
        Some(RangeCheckPlan {
            base,
            width,
            inclusive,
            outside,
        })
    };
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Lt, -10, PrimOp::Gt, 10),
        plan(-10, 20, true, true)
    );
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Lt, 0, PrimOp::Ge, 8),
        plan(0, 8, false, true)
    );
    assert!(fuse_range_bounds(true, PrimOp::Ge, 20, PrimOp::Le, 10).is_none());
    assert_eq!(
        fuse_range_bounds(true, PrimOp::Gt, i64::MAX, PrimOp::Le, i64::MAX),
        None
    );
    assert_eq!(fuse_range_bounds(true, PrimOp::Eq, 0, PrimOp::Le, 10), None);
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Le, 0, PrimOp::Gt, 10),
        plan(1, 9, true, true)
    );
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Le, 10, PrimOp::Gt, 10),
        None
    );
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Ge, 0, PrimOp::Gt, 10),
        None
    );

    assert!(is_redundant_bitmask(0, 0, 0));
    assert!(is_redundant_bitmask(255, 0, 200));
    assert!(is_redundant_bitmask(0xFFFF, 10, 0xFFFF));
    assert!(!is_redundant_bitmask(-1, 0, 10));
    assert!(!is_redundant_bitmask(5, 0, 5));
    assert!(!is_redundant_bitmask(255, -1, 100));
    assert!(!is_redundant_bitmask(255, 0, 256));

    for (k, exp) in [
        (2, Some((1, false))),
        (3, Some((1, true))),
        (4, Some((2, false))),
        (5, Some((2, true))),
        (8, Some((3, false))),
        (9, Some((3, true))),
        (7, None),
        (10, None),
    ] {
        assert_eq!(lea_scale_factor(k), exp);
    }
}
#[test]
fn wave_o13_range_check_fusion_4way_parity_and_clif() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = concat!(
        "in_inc(x: int[-1000..=1000]) -> bool = x >= 10 && x <= 20;\n",
        "in_rev(x: int[-1000..=1000]) -> bool = 10 <= x && 20 >= x;\n",
        "in_half(x: int[-1000..=1000]) -> bool = x >= 0 && x < 16;\n",
        "in_strict(x: int[-1000..=1000]) -> bool = x > -5 && x < 5;\n",
        "in_gt_le(x: int[-1000..=1000]) -> bool = x > 0 && x <= 8;\n",
        "out_or(x: int[-1000..=1000]) -> bool = x < -3 || x > 3;\n",
        "out_ge(x: int[-1000..=1000]) -> bool = x < 0 || x >= 10;\n",
        "score(x: int[-1000..=1000]) -> int =\n",
        "  (if in_inc(x) then 1 else 0)\n",
        "  + (if in_rev(x) then 2 else 0)\n",
        "  + (if in_half(x) then 4 else 0)\n",
        "  + (if in_strict(x) then 8 else 0)\n",
        "  + (if in_gt_le(x) then 16 else 0)\n",
        "  + (if out_or(x) then 32 else 0)\n",
        "  + (if out_ge(x) then 64 else 0);\n",
        "main() -> int = score(-10) + score(-4) + score(0) + score(4) + score(10) + score(20) + score(25);\n",
    );
    assert_4way_parity("wave_o13_range_fusion", src, "int:570")?;

    let clif = clif_for_source(src)?;
    assert!(
        clif.contains("icmp ule") && clif.contains("icmp ult") && clif.contains("icmp ugt"),
        "expected fused unsigned compares in CLIF:\n{clif}"
    );
    Ok(())
}
#[test]
fn wave_o13_nested_branchless_select_and_trap_neg_control_4way_parity() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = concat!(
        "clamp_i(x: int, lo: int, hi: int) -> int = if x < lo then lo else if x > hi then hi else x;\n",
        "signum_i(x: int) -> int = if x < 0 then -1 else if x > 0 then 1 else 0;\n",
        "clamp_f(x: f64, lo: f64, hi: f64) -> f64 = if x < lo then lo else if x > hi then hi else x;\n",
        "safe_div(x: int, d: int) -> int = if d != 0 then x div d else -99;\n",
        "main() -> int {\n",
        "  a = clamp_i(-50, -10, 10) + clamp_i(5, -10, 10) + clamp_i(99, -10, 10);\n",
        "  b = signum_i(-7) + signum_i(0) + signum_i(42);\n",
        "  c = if clamp_f(3.5, 0.0, 2.0) == 2.0 && clamp_f(-1.0, 0.0, 2.0) == 0.0 then 10 else 0;\n",
        "  d = safe_div(100, 0) + safe_div(100, 4);\n",
        "  a + b + c + d\n",
        "}\n",
    );
    assert_4way_parity("wave_o13_nested_select", src, "int:-59")?;

    let clif = clif_for_source(src)?;
    assert!(
        clif.contains("select "),
        "expected branchless select in CLIF:\n{clif}"
    );
    Ok(())
}
#[test]
fn wave_o13_bit_idioms_mask_rotl32_lea_4way_parity_and_clif() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = concat!(
        "lea_mix(x: int[0..=1000], y: int[0..=1000]) -> int {\n",
        "  cx = if x < 0 then 0 else if x > 1000 then 1000 else x;\n",
        "  cy = if y < 0 then 0 else if y > 1000 then 1000 else y;\n",
        "  (cx * 2 + cy) + (cx * 3 + cy) + (cx * 4 + cy) + (cx * 5 + cy) + (cx * 8 + cy) + (cx * 9 + cy)\n",
        "}\n",
        "mask_and_bits(x: int[0..=200]) -> int {\n",
        "  b = if x < 0 then 0 else if x > 200 then 200 else x;\n",
        "  m_red = bitAnd(b, 255);\n",
        "  m_zero = bitAnd(b, 0);\n",
        "  m_all = bitAnd(b, -1);\n",
        "  o_zero = bitOr(b, 0);\n",
        "  x_zero = bitXor(b, 0);\n",
        "  blsr = bitAnd(b, b - 1);\n",
        "  blsi = bitAnd(b, -b);\n",
        "  sh = shl(b, 2) + shr(b, 1);\n",
        "  m_red + m_zero + m_all + o_zero + x_zero + blsr + blsi + sh\n",
        "}\n",
        "rotl32_7(x: int[0..=4294967295]) -> int {\n",
        "  bitOr(bitAnd(shl(x, 7), 4294967295), shr(x, 25))\n",
        "}\n",
        "main() -> int = lea_mix(7, 3) + mask_and_bits(40) + rotl32_7(305419896);\n",
    );
    assert_4way_parity("wave_o13_bit_lea_rotl", src, "int:439041648")?;

    let clif = clif_for_source(src)?;
    assert!(
        clif.contains("rotl ") || clif.contains("rotl."),
        "expected native 32-bit rotl in CLIF:\n{clif}"
    );
    Ok(())
}
#[test]
fn wave_o13_benchkit_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let require_pmu = std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1");
    let make_loop = |n: usize| {
        format!(
            concat!(
                "main() -> int = loop i {{\n",
                "  initial acc = 0;\n",
                "  while i < {n};\n",
                "  in_r = i >= 10 && i <= 5000;\n",
                "  clamped = if i < 16 then 16 else if i > 4096 then 4096 else i;\n",
                "  term = if in_r then clamped * 3 + 1 else clamped;\n",
                "  acc' = acc + bitAnd(term, 65535);\n",
                "  acc'\n",
                "}};\n",
            ),
            n = n
        )
    };
    let jit_small = compile_jit(&make_loop(1_024))?;
    let jit_large = compile_jit(&make_loop(8_192))?;

    let mut rt = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
    let rep: ScalingReport = check_scaling(
        "wave_o13_range_clamp_lea_jit_1x_to_8x",
        1_024,
        5,
        |n| if n == 1_024 { &jit_small } else { &jit_large },
        |jit| {
            let w = jit.call_entry(&mut rt).expect("jit call");
            black_box(w);
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    if require_pmu {
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        assert!(
            rep.work_ratio <= 9.0,
            "work ratio {:.2}x > 9.0x",
            rep.work_ratio
        );
    }

    let comp_rep = check_scaling(
        "wave_o13_compile_scaling",
        8,
        3,
        |n| {
            let mut s = String::new();
            for i in 0..n {
                let _ = writeln!(
                    s,
                    "f{i}(x: int) -> int = if x >= {i} && x <= {} then x * 3 + 1 else x;",
                    i + 100
                );
            }
            let _ = writeln!(s, "main() -> int = f0(42);");
            s
        },
        |src| {
            let c = compile_source("scale_c.zed", src, CompileConfig::default()).expect("compile");
            assert!(!c.has_errors());
            black_box(c);
        },
    )?;
    comp_rep.assert_bytes(BytesExpectation::MustAllocate)?;

    let alloc_neg = check_scaling(
        "wave_o13_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v);
        },
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_neg = check_scaling(
        "wave_o13_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        quad_neg,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
#[test]
fn wave_o13_commutative_bit_select_types_and_edge_paths() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = concat!(
        "rev_range(x: int[-100..=100]) -> bool = x <= 20 && x >= 10;\n",
        "diff_vars(x: int[-100..=100], y: int[-100..=100]) -> bool = x >= 0 && y <= 10;\n",
        "comm_lea_bits(x: int[0..=200], y: int[0..=200]) -> int {\n",
        "  a = (3 * x + y) + (y + 5 * x);\n",
        "  b = bitAnd(0, x) + bitAnd(-1, x) + bitAnd(255, x) + bitOr(0, x) + bitXor(0, x);\n",
        "  a + b + bitAnd(x - 1, x) + bitAnd(-x, x)\n",
        "}\n",
        "comm_rotl(x: int[0..=4294967295]) -> int = bitOr(shr(x, 25), bitAnd(4294967295, shl(x, 7)));\n",
        "nested_bool(x: int[-10..=10]) -> bool = if x < -2 then false else if x > 2 then false else true;\n",
        "nested_shr(x: int[0..=100]) -> int = if x < 10 then shr(x, 1) else if x > 50 then shr(x, 2) else x;\n",
        "nestedf32(x: f32, lo: f32, hi: f32) -> f32 = if x < lo then lo else if x > hi then hi else x;\n",
        "nested_atom(x: int[-5..=5]) -> #neg | #zero | #pos = if x < 0 then #neg else if x > 0 then #pos else #zero;\n",
        "nested_arith(x: int[-50..=50]) -> int = if x < 0 then x + 1 else if x > 10 then x - 1 else x;\n",
        "nested_fadd(x: f64) -> f64 = if x < 0.0 then x + 1.0 else x;\n",
        "bad_rotl(x: int[-10..=10], y: int[0..=3]) -> int = bitOr(bitAnd(shl(x, 7), 4294967295), shr(x, 25)) + bitOr(bitAnd(shl(x, 7), 255), shr(x, 25)) + bitOr(bitAnd(x, 4294967295), y) + bitOr(bitAnd(shl(x, 7), 4294967295), y) + bitOr(bitAnd(shl(x, y), 4294967295), shr(x, y)) + (x * 7 + y) + (x * y + y) + shl(x, y);\n",
        "safe_rem(x: int[0..=100], d: int[0..=10]) -> int = if d != 0 then x mod d else 0;\n",
        "param_else(x: int[-10..=10], b: bool) -> bool = if x >= 0 then x <= 10 else b;\n",
        "too_big_gamma(x: int[0..=100]) -> int = if x < 10 then (x + 1) * 2 + (x + 3) * 4 + (x + 5) else x;\n",
        "main() -> int {\n",
        "  r1 = if rev_range(15) && diff_vars(1, 2) && nested_bool(0) && param_else(5, false) then 1 else 0;\n",
        "  r2 = comm_lea_bits(10, 4); r3 = comm_rotl(1) + bad_rotl(1, 2);\n",
        "  r4 = nested_shr(8) + nested_shr(60) + nested_shr(20) + nested_arith(-5) + nested_arith(20) + safe_rem(10, 3);\n",
        "  r5 = if nestedf32(3.0f32, 0.0f32, 2.0f32) == 2.0f32 && nested_fadd(-1.0) == 0.0 then 1 else 0;\n",
        "  r6 = match nested_atom(3) { #pos -> 1, _ -> 0 };\n",
        "  r1 + r2 + r3 + r4 + r5 + r6 + too_big_gamma(5)\n",
        "}\n",
    );
    assert_4way_parity("wave_o13_comm_edges", src, "int:788")?;
    Ok(())
}
#[test]
fn wave_o13_eager_primop_and_or_range_fusion_zir() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut b = ModuleBuilder::new();
    let mut interner = Interner::new();
    let name = interner.intern("main");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        zed_zir::IntInterval::closed(Int::from(-100i64), Int::from(100i64)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, entry, params) =
        b.begin_function(name, &[ParamSpec::new(int_f.clone())], true, sp)?;
    b.set_entry(fid);
    let x = params[0];
    let (_, c10) = b.emit_const(entry, ConstVal::Int(Int::from(10i64)), int_f.clone(), sp)?;
    let (_, c20) = b.emit_const(entry, ConstVal::Int(Int::from(20i64)), int_f, sp)?;
    let (_, ge) = b.emit_prim(entry, PrimOp::Ge, &[x, c10], bool_f.clone(), sp)?;
    let (_, le) = b.emit_prim(entry, PrimOp::Le, &[x, c20], bool_f.clone(), sp)?;
    let (_, fused_and) = b.emit_prim(entry, PrimOp::And, &[ge, le], bool_f.clone(), sp)?;
    let (_, lt) = b.emit_prim(entry, PrimOp::Lt, &[x, c10], bool_f.clone(), sp)?;
    let (_, gt) = b.emit_prim(entry, PrimOp::Gt, &[x, c20], bool_f.clone(), sp)?;
    let (_, fused_or) = b.emit_prim(entry, PrimOp::Or, &[lt, gt], bool_f.clone(), sp)?;
    let (_, bt) = b.emit_const(entry, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, nf1) = b.emit_prim(entry, PrimOp::And, &[bt, ge], bool_f.clone(), sp)?;
    let (_, nf2) = b.emit_prim(entry, PrimOp::And, &[ge, bt], bool_f.clone(), sp)?;
    let (_, nf3) = b.emit_prim(entry, PrimOp::And, &[ge, ge], bool_f.clone(), sp)?;
    let (_, m1) = b.emit_prim(
        entry,
        PrimOp::Xor,
        &[fused_and, fused_or],
        bool_f.clone(),
        sp,
    )?;
    let (_, m2) = b.emit_prim(entry, PrimOp::Xor, &[nf1, nf2], bool_f.clone(), sp)?;
    let (_, m3) = b.emit_prim(entry, PrimOp::Xor, &[m1, m2], bool_f.clone(), sp)?;
    let (_, both) = b.emit_prim(entry, PrimOp::Xor, &[m3, nf3], bool_f, sp)?;
    b.set_region_results(entry, &[both])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let _jit = JitModule::compile(&zir, &rc, JitConfig::default())?;
    let infos = inspect_module_codegen(
        &zir,
        &rc,
        atoms,
        Some(&interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    let clif = &infos[0].clif;
    assert!(
        clif.contains("icmp ule") && clif.contains("icmp ugt"),
        "expected eager PrimOp::And/Or fused unsigned compares in CLIF:\n{clif}"
    );
    Ok(())
}
