//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! < 1 MB`, `debug_bytes == 0`, `0` RPATH, `0` compiler symbols, `live_objects() == 0`) and
//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks + 3 fail-closed negative controls for
//! Phase-1 §9.2 `primop_canon` algebraic `PrimOp` simplification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::canon_primops;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirError,
    ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn verify_four_way_int(tag: &str, src: &str, expected: i64) -> TestRes {
    let canon = format!("int:{expected}");
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, canon, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, canon,
        "[{tag}] pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, canon,
        "[{tag}] post-PE JIT mismatch"
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!(
        "zed_primop_canon_aot_{tag}_{}_{seq}",
        std::process::id()
    ));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "[{tag}] stripped ELF has RPATH entries"
    );
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF exceeds 1 MB: {}",
        audit.total_bytes
    );
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), canon);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn build_linear_chain_module(n: usize) -> ZirModule {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_sym = intr.intern("chain");
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, r, ps) = b
        .begin_function(f_sym, &[ParamSpec::typed(None, ZirType::Int)], true, sp)
        .unwrap_or_else(|_| unreachable!());
    let (_, c0) = b
        .emit_const(r, ConstVal::Int(Int::from(0i64)), int_f.clone(), sp)
        .unwrap_or_else(|_| unreachable!());
    let (_, c1) = b
        .emit_const(r, ConstVal::Int(Int::from(1i64)), int_f.clone(), sp)
        .unwrap_or_else(|_| unreachable!());
    let mut cur = ps[0];
    for i in 0..n {
        let (_, next) = match i % 4 {
            0 => b.emit_prim(r, PrimOp::Add, &[cur, c0], int_f.clone(), sp),
            1 => b.emit_prim(r, PrimOp::Mul, &[cur, c1], int_f.clone(), sp),
            2 => b.emit_prim(r, PrimOp::BitOr, &[cur, c0], int_f.clone(), sp),
            _ => b.emit_prim(r, PrimOp::Sub, &[cur, c0], int_f.clone(), sp),
        }
        .unwrap_or_else(|_| unreachable!());
        cur = next;
    }
    let _ = b.set_region_results(r, &[cur]);
    b.finish()
}

#[test]
fn primop_canon_identities_four_way_parity() -> TestRes {
    let src = r#"
eval_identities(x: int, b: bool, s: Utf8String) -> int {
  a = ((x + 0) * 1) + (x * 0) + (x - x) + bitAnd(x, 0) + (bitOr(x, 0) - x);
  n = -(-a);
  bb = !!b;
  m = if n < n then n else n;
  s2 = (s ++ "") ++ ("" ++ s);
  arr = ([1, 2] ++ []) ++ ([] ++ [3]);
  ok_b = if bb then 1 else 0;
  m + ok_b + s2.byte_len + arr.len
}

main() -> int = eval_identities(42, true, "zed");
"#;
    // m = 42, ok_b = 1, s2 = "zedzed" (6), arr = [1, 2, 3] (3) => 52
    verify_four_way_int("primop_canon_identities", src, 52)
}

#[test]
fn primop_canon_ieee_float_and_cryptosafe_four_way_parity() -> TestRes {
    let src = r#"
@cryptosafe
ct_mask(x: int) -> int = (x + 0) * 1 + bitAnd(x, 0);

check_float_neg_zero(flag: bool) -> int {
  nz = if flag then -0.0 else 1.0;
  added = nz + 0.0;
  ok_sign = if 1.0 / added > 0.0 then 1 else 0;
  ok_ct = if ct_mask(7) == 7 then 10 else 0;
  ok_sign + ok_ct
}

main() -> int = check_float_neg_zero(true);
"#;
    verify_four_way_int("primop_canon_ieee_ct", src, 11)
}

#[test]
fn primop_canon_pass_linear_pmu_scaling() -> TestRes {
    let rep = check_scaling(
        "primop_canon_pass_linear",
        256,
        3,
        build_linear_chain_module,
        |base_mod| {
            let mut m = base_mod.clone();
            let stats = canon_primops(&mut m).unwrap_or_default();
            black_box(stats.rewrites);
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn primop_canon_negative_controls_pmu() -> TestRes {
    let neg_alloc = check_scaling(
        "neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating body must fail ExpectZero"
    );

    let neg_quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work must fail Linear budget: {neg_quad:?}"
    );

    let neg_sub = check_scaling(
        "neg_sub",
        1_024,
        3,
        |n| n,
        |&n| {
            let mut s: u64 = 1;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s);
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear LCG work must fail Sublinear budget: {neg_sub:?}"
    );
    Ok(())
}

fn ft(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn pr(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    a: &[ValueId],
    ty: ZirType,
) -> Result<ValueId, ZirError> {
    Ok(b.emit_prim(r, op, a, ft(ty), Span::synthetic())?.1)
}

#[test]
fn primop_canon_zir_algebraic_identities_and_float_safety() -> Result<(), ZirError> {
    let (mut intr, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let tys = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Bool),
        ParamSpec::typed(None, ZirType::F64),
        ParamSpec::typed(None, ZirType::Str),
        ParamSpec::typed(None, ZirType::Bytes),
    ];
    let (_, r, ps) = b.begin_function(intr.intern("f"), &tys, true, sp)?;
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0i64)), ft(ZirType::Int), sp)?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1i64)), ft(ZirType::Int), sp)?;
    let (_, ce) = b.emit_const(r, ConstVal::Str(String::new()), ft(ZirType::Str), sp)?;
    let (_, cf0) = b.emit_const(r, ConstVal::F64(CanonF64::new(0.0)), ft(ZirType::F64), sp)?;
    let eb = pr(&mut b, r, PrimOp::BytesMake, &[], ZirType::Bytes)?;
    let a0 = pr(&mut b, r, PrimOp::Add, &[ps[0], c0], ZirType::Int)?;
    let m1 = pr(&mut b, r, PrimOp::Mul, &[a0, c1], ZirType::Int)?;
    let m0 = pr(&mut b, r, PrimOp::Mul, &[m1, c0], ZirType::Int)?;
    let sub0 = pr(&mut b, r, PrimOp::Sub, &[ps[0], ps[0]], ZirType::Int)?;
    let bor0 = pr(&mut b, r, PrimOp::BitOr, &[ps[0], c0], ZirType::Int)?;
    let band0 = pr(&mut b, r, PrimOp::BitAnd, &[bor0, c0], ZirType::Int)?;
    let n1 = pr(&mut b, r, PrimOp::Neg, &[ps[0]], ZirType::Int)?;
    let n2 = pr(&mut b, r, PrimOp::Neg, &[n1], ZirType::Int)?;
    let ci = pr(&mut b, r, PrimOp::CastToInt, &[n2], ZirType::Int)?;
    let nb1 = pr(&mut b, r, PrimOp::Not, &[ps[1]], ZirType::Bool)?;
    let _nb2 = pr(&mut b, r, PrimOp::Not, &[nb1], ZirType::Bool)?;
    let _sc = pr(&mut b, r, PrimOp::Add, &[ps[3], ce], ZirType::Str)?;
    let _bc = pr(&mut b, r, PrimOp::BytesConcat, &[ps[4], eb], ZirType::Bytes)?;
    let _fa0 = pr(&mut b, r, PrimOp::Add, &[ps[2], cf0], ZirType::F64)?;
    let s1 = pr(&mut b, r, PrimOp::Add, &[ci, m0], ZirType::Int)?;
    let s2 = pr(&mut b, r, PrimOp::Add, &[s1, sub0], ZirType::Int)?;
    let s3 = pr(&mut b, r, PrimOp::Add, &[s2, band0], ZirType::Int)?;
    b.set_region_results(r, &[s3])?;
    let mut m = b.finish();
    let rep = canon_primops(&mut m)?;
    assert!(rep.rewrites >= 10 && rep.nodes_folded_to_const >= 3);
    assert_eq!(m.regions.get(r).map(|reg| reg.results[0]), Some(ps[0]));
    Ok(())
}

#[test]
fn primop_canon_zir_cryptosafe_and_gamma_min_collapsed() -> Result<(), ZirError> {
    let (mut intr, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let pi = [ParamSpec::typed(None, ZirType::Int)];
    let (fid_cs, r_cs, ps_cs) = b.begin_function(intr.intern("cs"), &pi, true, sp)?;
    b.record_cryptosafe(fid_cs);
    let (_, c0) = b.emit_const(r_cs, ConstVal::Int(Int::from(0i64)), ft(ZirType::Int), sp)?;
    let add0 = pr(&mut b, r_cs, PrimOp::Add, &[ps_cs[0], c0], ZirType::Int)?;
    b.set_region_results(r_cs, &[add0])?;
    let (_, r_m, ps_m) = b.begin_function(intr.intern("min_self"), &pi, true, sp)?;
    let lt = pr(&mut b, r_m, PrimOp::Lt, &[ps_m[0], ps_m[0]], ZirType::Bool)?;
    let (b0, p0) = b.create_region(RegionKind::GammaBranch, &pi)?;
    b.set_region_results(b0, &[p0[0]])?;
    let (b1, p1) = b.create_region(RegionKind::GammaBranch, &pi)?;
    b.set_region_results(b1, &[p1[0]])?;
    let (_, g_outs) = b.emit_gamma(r_m, lt, &[ps_m[0]], &[b0, b1], &[ft(ZirType::Int)], sp)?;
    b.set_region_results(r_m, &[g_outs[0]])?;
    let mut m = b.finish();
    let rep = canon_primops(&mut m)?;
    assert_eq!((rep.cryptosafe_skipped, rep.gammas_collapsed), (1, 1));
    assert_eq!(m.regions.get(r_cs).map(|reg| reg.results[0]), Some(add0));
    assert_eq!(m.regions.get(r_m).map(|reg| reg.results[0]), Some(ps_m[0]));
    Ok(())
}
