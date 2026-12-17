//! 4-way differential parity, edge-case coverage, and Core-0 Hardware-PMU
//! `1x -> 8x` scaling for `ssa_prim_f64`, `ssa_f64_conv`, and `ssa_prim_boxed_f64`.

#![forbid(unsafe_code)]

use std::{cell::RefCell, error::Error, process::Command, sync::Mutex};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value as KVal;
use zed_num::{CanonF32, CanonF64, Int};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, IntrinsicId,
    ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
static SERIAL: Mutex<()> = Mutex::new(());
type Res<T> = Result<T, Box<dyn Error>>;
type TestRes = Res<()>;
const SCALE_N: usize = 1_024;
const SAMPLES: usize = 5;
const CANON_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

struct TempDir(std::path::PathBuf);
impl TempDir {
    fn new(tag: &str) -> std::io::Result<Self> {
        let p = std::env::temp_dir().join(format!("zed_f64_{tag}_{}", std::process::id()));
        std::fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn prim(
    mb: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    a: &[ValueId],
    f: EdgeFact,
) -> Res<ValueId> {
    Ok(mb.emit_prim(r, op, a, f, Span::synthetic())?.1)
}

fn cval(mb: &mut ModuleBuilder, r: RegionId, v: ConstVal, f: EdgeFact) -> Res<ValueId> {
    Ok(mb.emit_const(r, v, f, Span::synthetic())?.1)
}

fn app1(mb: &mut ModuleBuilder, r: RegionId, fid: FuncId, a: ValueId, f: EdgeFact) -> Res<ValueId> {
    Ok(mb
        .emit_apply(r, ApplyTarget::Direct(fid), &[a], &[f], Span::synthetic())?
        .1[0])
}

fn compile_jit(
    zir: &ZirModule,
    atoms: AtomTable,
    opt: OptLevel,
    proof_opts: bool,
) -> Res<JitModule> {
    let rc = plan_module_rc(zir)?;
    let cfg = JitConfig {
        atoms,
        opt_level: opt,
        enable_proof_opts: proof_opts,
    };
    Ok(JitModule::compile(zir, &rc, cfg)?)
}

fn add_intr(
    mb: &mut ModuleBuilder,
    intr: &mut Interner,
    name: &str,
    id: IntrinsicId,
) -> Res<FuncId> {
    let ps = [ParamSpec::new(EdgeFact::typed(ZirType::F64))];
    let (fid, r, p) = mb.begin_function(intr.intern(name), &ps, false, Span::synthetic())?;
    mb.set_region_results(r, &[p[0]])?;
    mb.record_intrinsic(fid, id);
    Ok(fid)
}

fn build_ad_union_loop_module(intr: &mut Interner) -> Res<ZirModule> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let nd = intr.intern("notDifferentiable");
    let ad = EdgeFact::typed(ZirType::Union(vec![ZirType::F64, ZirType::Atom(Some(nd))]));
    let int_f = EdgeFact::typed(ZirType::Int);
    let ps0 = [ParamSpec::new(int_f.clone()), ParamSpec::new(ad.clone())];
    let (fid, r, ps) = mb.begin_function(intr.intern("ad_union_loop"), &ps0, true, sp)?;
    mb.set_entry(fid);
    let c0 = cval(&mut mb, r, ConstVal::Int(0.into()), int_f.clone())?;
    let c1 = cval(&mut mb, r, ConstVal::Int(1.into()), int_f.clone())?;
    let kh = cval(&mut mb, r, ConstVal::F64(CanonF64::new(0.5)), ad.clone())?;
    let kt = cval(&mut mb, r, ConstVal::F64(CanonF64::new(2.0)), ad.clone())?;
    let lfs = vec![
        int_f.clone(),
        ad.clone(),
        int_f.clone(),
        int_f.clone(),
        ad.clone(),
        ad.clone(),
    ];
    let specs: Vec<_> = lfs.iter().cloned().map(ParamSpec::new).collect();
    let (b, bp) = mb.create_region(RegionKind::ThetaBody, &specs)?;
    let [i, acc, n, one, half, two] = [bp[0], bp[1], bp[2], bp[3], bp[4], bp[5]];
    let ni = prim(&mut mb, b, PrimOp::Add, &[i, one], int_f)?;
    let cond = prim(
        &mut mb,
        b,
        PrimOp::Lt,
        &[ni, n],
        EdgeFact::typed(ZirType::Bool),
    )?;
    let prod = prim(&mut mb, b, PrimOp::Mul, &[acc, half], ad.clone())?;
    let sum = prim(&mut mb, b, PrimOp::Add, &[prod, two], ad.clone())?;
    let diff = prim(&mut mb, b, PrimOp::Sub, &[sum, half], ad.clone())?;
    let quot = prim(&mut mb, b, PrimOp::Div, &[diff, two], ad.clone())?;
    let neg_v = prim(&mut mb, b, PrimOp::Neg, &[quot], ad.clone())?;
    let abs_v = prim(&mut mb, b, PrimOp::Abs, &[neg_v], ad)?;
    mb.set_region_results(b, &[cond, ni, abs_v, n, one, half, two])?;
    let (_, outs) = mb.emit_theta(r, b, &[c0, ps[1], ps[0], c1, kh, kt], &lfs, sp)?;
    mb.set_region_results(r, &[outs[1]])?;
    Ok(mb.finish())
}

fn build_cast_trunc_floor_loop_module(intr: &mut Interner) -> Res<ZirModule> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let iv = IntInterval::closed(Int::from(-1_000_000i64), Int::from(1_000_000i64));
    let bnd = EdgeFact::typed(ZirType::F64).with_domain(DomainSummary::from_interval(iv));
    let trunc_fid = add_intr(&mut mb, intr, "math.trunc", IntrinsicId::MathTrunc)?;
    let floor_fid = add_intr(&mut mb, intr, "math.floor", IntrinsicId::MathFloor)?;
    let ps0 = [ParamSpec::new(int_f.clone()), ParamSpec::new(bnd.clone())];
    let (fid, r, ps) = mb.begin_function(intr.intern("cast_loop"), &ps0, true, sp)?;
    mb.set_entry(fid);
    let c0 = cval(&mut mb, r, ConstVal::Int(0.into()), int_f.clone())?;
    let c1 = cval(&mut mb, r, ConstVal::Int(1.into()), int_f.clone())?;
    let lfs = vec![
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        int_f.clone(),
        bnd.clone(),
    ];
    let specs: Vec<_> = lfs.iter().cloned().map(ParamSpec::new).collect();
    let (b, bp) = mb.create_region(RegionKind::ThetaBody, &specs)?;
    let [i, acc, n, one, x] = [bp[0], bp[1], bp[2], bp[3], bp[4]];
    let ni = prim(&mut mb, b, PrimOp::Add, &[i, one], int_f.clone())?;
    let cond = prim(
        &mut mb,
        b,
        PrimOp::Lt,
        &[ni, n],
        EdgeFact::typed(ZirType::Bool),
    )?;
    let tv = app1(&mut mb, b, trunc_fid, x, bnd.clone())?;
    let it = prim(&mut mb, b, PrimOp::CastToInt, &[tv], int_f.clone())?;
    let fv = app1(&mut mb, b, floor_fid, x, bnd)?;
    let ifl = prim(&mut mb, b, PrimOp::CastToInt, &[fv], int_f.clone())?;
    let s1 = prim(&mut mb, b, PrimOp::Add, &[acc, it], int_f.clone())?;
    let s2 = prim(&mut mb, b, PrimOp::Add, &[s1, ifl], int_f)?;
    mb.set_region_results(b, &[cond, ni, s2, n, one, x])?;
    let (_, outs) = mb.emit_theta(r, b, &[c0, c0, ps[0], c1, ps[1]], &lfs, sp)?;
    mb.set_region_results(r, &[outs[1]])?;
    Ok(mb.finish())
}

fn build_conv_edge_module(intr: &mut Interner) -> Res<ZirModule> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let iv = IntInterval::closed(Int::from(-100i64), Int::from(100i64));
    let small_int = int_f.clone().with_domain(DomainSummary::from_interval(iv));
    let fset = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(-5i64), Int::from(7i64)]),
        is_bottom: false,
    };
    let ceil_fid = add_intr(&mut mb, intr, "math.ceil", IntrinsicId::MathCeil)?;
    let ps0 = [
        ParamSpec::new(small_int.clone()),
        ParamSpec::new(f64_f.clone().with_domain(fset)),
        ParamSpec::new(f64_f.clone()),
        ParamSpec::new(EdgeFact::default()),
    ];
    let (fid, r, ps) = mb.begin_function(intr.intern("conv_edges"), &ps0, true, sp)?;
    mb.set_entry(fid);
    let fi = prim(&mut mb, r, PrimOp::CastToF64, &[ps[0]], f64_f.clone())?;
    let irt = prim(&mut mb, r, PrimOp::CastToInt, &[fi], int_f.clone())?;
    let ifs = prim(&mut mb, r, PrimOp::CastToInt, &[ps[1]], int_f.clone())?;
    let cv = app1(&mut mb, r, ceil_fid, ps[1], f64_f)?;
    let icl = prim(&mut mb, r, PrimOp::CastToInt, &[cv], int_f.clone())?;
    let iunb = prim(&mut mb, r, PrimOp::CastToInt, &[ps[2]], EdgeFact::default())?;
    let f32c = cval(
        &mut mb,
        r,
        ConstVal::F32(CanonF32::new(3.75)),
        EdgeFact::typed(ZirType::F32),
    )?;
    let if32 = prim(&mut mb, r, PrimOp::CastToInt, &[f32c], small_int)?;
    let iw = prim(&mut mb, r, PrimOp::CastToInt, &[ps[3]], EdgeFact::default())?;
    let s1 = prim(&mut mb, r, PrimOp::Add, &[irt, ifs], int_f.clone())?;
    let s2 = prim(&mut mb, r, PrimOp::Add, &[s1, icl], int_f.clone())?;
    let s3 = prim(&mut mb, r, PrimOp::Add, &[s2, if32], int_f)?;
    let s4 = prim(&mut mb, r, PrimOp::Add, &[s3, iunb], EdgeFact::default())?;
    let s5 = prim(&mut mb, r, PrimOp::Add, &[s4, iw], EdgeFact::default())?;
    mb.set_region_results(r, &[s5])?;
    Ok(mb.finish())
}

fn verify_stripped_aot(
    elab: &zed_check::ElaboratedUnit,
    sources: &SourceMap,
    interner: &Interner,
    atoms: AtomTable,
    expected: &str,
) -> TestRes {
    let tmp = TempDir::new("f64_4way")?;
    let exe = tmp.0.join("f64_4way");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: DEFAULT_STACK_LIMIT,
        port_caps: PortCaps::default(),
        main_limits: zed_rt::MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: "/workspace".to_owned(),
        module_name: "f64_4way".to_owned(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(sources),
        Some(interner),
        &cfg,
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    assert!(
        linked.size_bytes < 1_000_000,
        "ELF {} >= 1 MB",
        linked.size_bytes
    );
    let bin = std::fs::read(&linked.path)?;
    for sym in COMPILER_SYMBOL_DENYLIST {
        assert!(!bin.windows(sym.len()).any(|w| w == sym.as_bytes()));
    }
    let out = Command::new(&linked.path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    eprintln!("[f64_4way] stripped_aot_elf_bytes={}", linked.size_bytes);
    assert_eq!(
        String::from_utf8(out.stdout)?.trim(),
        format!("int:{expected}")
    );
    Ok(())
}

fn run_jit_loop_scaling(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    x_val: f64,
    is_f64: bool,
) -> TestRes {
    let rep = check_scaling(
        name,
        SCALE_N,
        SAMPLES,
        |n| {
            let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
            (ctx, OwnedWord::int(n as i64), OwnedWord::f64(x_val))
        },
        |(ctx, n, x)| {
            let mut c = ctx.borrow_mut();
            let Ok(w) = jit.call_by_name_owned(sym, &mut c, &[n, x]) else {
                return 0;
            };
            let v = if is_f64 {
                w.as_f64().map_or(0, f64::to_bits)
            } else {
                w.as_int().unwrap_or(0) as u64
            };
            let _ = c.heap.release(w);
            black_box(v)
        },
    )?;
    eprintln!(
        "[f64_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work_ratio={:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn test_01_4way_parity_f64_rounding_cast_and_stripped_aot() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = r#"
to_i(x: f64) -> int = int(x) else #notFinite -> -999;
main() -> int = {
    a = to_i(-0.0); b = to_i(-0.5); c = to_i(1.5); d = to_i(-1.5);
    e = to_i(4503599627370496.0); f = to_i(123.75); g = to_i(-123.75); h = to_i(0.0 / 0.0);
    a + b + c + d + e + f + g + h
};
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("f64_4way.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let main_sym = interner.intern("main");
    let KVal::Int(ref k_int) = elab.kernel.eval_call(main_sym, &[], &mut interner)? else {
        return Err("expected int from kernel".into());
    };
    let expected = k_int.to_string();
    assert_eq!(expected, "4503599627369497");
    for proof_opts in [false, true] {
        let jit = compile_jit(&elab.module, atoms, OptLevel::Speed, proof_opts)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let w = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert_eq!(w.as_int().map(|n| n.to_string()), Some(expected.clone()));
        ctx.heap.release(w)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    verify_stripped_aot(&elab, &sources, &interner, atoms, &expected)
}

#[test]
fn test_02_f64_conv_edge_cases_and_union_ad_parity() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let zir = build_ad_union_loop_module(&mut interner)?;
    let jit = compile_jit(&zir, atoms, OptLevel::Speed, true)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sym = interner.intern("ad_union_loop");
    let (n, x) = (OwnedWord::int(8), OwnedWord::f64(1.25));
    let out = jit.call_by_name_owned(sym, &mut ctx, &[&n, &x])?;
    let out_f = out.as_f64().ok_or("expected f64")?;
    assert!((out_f - 1.000_003_814_697_265_6).abs() < 1e-12);
    ctx.heap.release(out)?;
    let nan_in = OwnedWord::f64(f64::from_bits(0x7ff8_0000_0000_0001));
    let nan_out = jit.call_by_name_owned(sym, &mut ctx, &[&n, &nan_in])?;
    assert_eq!(nan_out.as_f64().map(f64::to_bits), Some(CANON_NAN_BITS));
    ctx.heap.release(nan_out)?;
    let mut intr2 = Interner::new();
    let atoms2 = AtomTable::from_interner(&mut intr2);
    let conv_jit = compile_jit(
        &build_conv_edge_module(&mut intr2)?,
        atoms2,
        OptLevel::Speed,
        true,
    )?;
    let conv_sym = intr2.intern("conv_edges");
    let (a0, a1, a2, a3) = (
        OwnedWord::int(10),
        OwnedWord::f64(7.0),
        OwnedWord::f64(-2.5),
        OwnedWord::f64(5.9),
    );
    let res = conv_jit.call_by_name_owned(conv_sym, &mut ctx, &[&a0, &a1, &a2, &a3])?;
    assert_eq!(res.as_int(), Some(10 + 7 + 7 + 3 - 2 + 5));
    ctx.heap.release(res)?;
    let a3_int = OwnedWord::int(42);
    let res2 = conv_jit.call_by_name_owned(conv_sym, &mut ctx, &[&a0, &a1, &a2, &a3_int])?;
    assert_eq!(res2.as_int(), Some(10 + 7 + 7 + 3 - 2 + 42));
    ctx.heap.release(res2)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn test_03_core0_pmu_scaling_ad_union_and_f64_cast() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut intr1 = Interner::new();
    let atoms1 = AtomTable::from_interner(&mut intr1);
    let ad_jit = compile_jit(
        &build_ad_union_loop_module(&mut intr1)?,
        atoms1,
        OptLevel::Speed,
        true,
    )?;
    run_jit_loop_scaling(
        "f64_ad_union_loop",
        &ad_jit,
        intr1.intern("ad_union_loop"),
        1.25,
        true,
    )?;
    let mut intr2 = Interner::new();
    let atoms2 = AtomTable::from_interner(&mut intr2);
    let cast_jit = compile_jit(
        &build_cast_trunc_floor_loop_module(&mut intr2)?,
        atoms2,
        OptLevel::Speed,
        true,
    )?;
    run_jit_loop_scaling(
        "f64_cast_trunc_floor_loop",
        &cast_jit,
        intr2.intern("cast_loop"),
        -123.75,
        false,
    )
}

#[test]
fn test_04_fail_closed_pmu_negative_controls() -> TestRes {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(quad.map_or(true, |r| r.work_ratio > HARD_LIMIT_RATIO));
    let alloc_rep = check_scaling_allocating(
        "neg_ctrl_expect_zero_fails",
        1_024,
        SAMPLES,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    let zero_rep = check_scaling(
        "neg_ctrl_must_alloc_fails",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s)
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
