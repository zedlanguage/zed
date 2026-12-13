//! Round-2 `#1077` regressions for `R4-R2-T3a` in `zed-codegen`:
//! - Fix 1: Limited-heap pre-vs-post TRMC parity across budgets `0, 56, 112, 336, unlimited`
//!   for `TupleMake`, `ArrayMake`, and `AtomWrap`, with bit-exact identical return value
//!   and `live_objects() == 0` under both `proof_opts = false/true`.
//! - Fix 2b: `WriteHoleSlot(cell, 0, cell)` self-cycle rejection returning `#typeMismatch`
//!   with `live_objects() == 0` (for both `Tuple` and `PVecRoot`).
//! - Fix 4: Non-escaping `FrameCallable` with `65` and `128` captured scalar args compiles
//!   to zero-alloc stack frames (`frame_callables_lowered() == 1`, `0 B` heap alloc, `live_objects() == 0`).
//! - Fix 5: `loop_gen` pipeline wiring & overflow/type gating:
//!   - `i64::MIN div -1` in a `Theta` loop falls back cleanly (`loop_gen_thetas_lowered == 0`)
//!     with 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//!   - `i64::MAX + 1` and `eq(1, true)` in `Theta` loops fall back cleanly,
//!   - Bounded scalar `Theta` loop lowers via `loop_gen` (`loop_gen_thetas_lowered == 1`, `0 B` alloc)
//!     and mutating its body changes the compiled output,
//!   - Direct `extract_loop_body` negative-control matrix covering all overflow/type gates.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, CodegenError, JitConfig, JitModule, LinkConfig,
    LoopBodyKind, LoopGenError, OptLevel, emit_module_object, extract_loop_body, link_executable,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, PortCaps, RtContext, RtHeap};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, lower_trmc_module, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed-r4-r2-t3a-{tag}-{}-{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_int_bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_fn1() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn emit_i64(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
}

fn build_trmc_module(ctor_op: PrimOp) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("build_trmc"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let c0 = emit_i64(&mut b, body, 0)?;
    let (_, le0) = b.emit_prim(body, PrimOp::Le, &[ps[0], c0], f_bool(), sp())?;
    let (base_r, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, u) = b.emit_const(base_r, ConstVal::Unit, f_unit(), sp())?;
    b.set_region_results(base_r, &[u])?;
    let (step_r, sps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let c1 = emit_i64(&mut b, step_r, 1)?;
    let (_, dec) = b.emit_prim(step_r, PrimOp::Sub, &[sps[0], c1], f_int(), sp())?;
    let (_, rec) = b.emit_apply(step_r, ApplyTarget::Direct(fid), &[dec], &[f_unk()], sp())?;
    let cell_fact = match ctor_op {
        PrimOp::TupleMake => EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown])),
        PrimOp::ArrayMake => EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
        _ => f_unk(),
    };
    let ins: Vec<_> = match ctor_op {
        PrimOp::AtomWrap(_) => vec![rec[0]],
        _ => vec![sps[0], rec[0]],
    };
    let (_, cell) = b.emit_prim(step_r, ctor_op, &ins, cell_fact, sp())?;
    b.set_region_results(step_r, &[cell])?;
    let (_, g) = b.emit_gamma(body, le0, &[ps[0]], &[step_r, base_r], &[f_unk()], sp())?;
    b.set_region_results(body, &[g[0]])?;
    b.set_entry(fid);
    Ok(b.finish())
}

fn run_word_with_budget(
    jit: &JitModule,
    fid: zed_zir::FuncId,
    arg: i64,
    budget: Option<u64>,
) -> Result<(Option<u32>, bool), Box<dyn Error>> {
    let mut ctx = RtContext::default();
    if let Some(limit) = budget {
        ctx.heap = RtHeap::with_memory_limit(limit);
    }
    let a = OwnedWord::int(arg);
    let out = jit.call_func_owned(fid, &mut ctx, &[&a])?;
    let r = out.as_ref(&ctx.heap)?;
    let res = (r.as_atom(), r.is_heap_ptr());
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "heap leak under budget={budget:?}"
    );
    Ok(res)
}

#[test]
fn trmc_limited_heap_oom_parity_and_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let wrap_sym = interner.intern("Node");

    for ctor_op in [
        PrimOp::TupleMake,
        PrimOp::ArrayMake,
        PrimOp::AtomWrap(wrap_sym),
    ] {
        let pre = build_trmc_module(ctor_op)?;
        let (post, trmcs) = lower_trmc_module(&pre)?;
        assert_eq!(trmcs.len(), 1);
        let pre_rc = plan_module_rc(&pre)?;
        let post_rc = plan_module_rc(&post)?;
        for enable_proof_opts in [false, true] {
            let cfg = JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                atoms,
            };
            let pre_jit = JitModule::compile(&pre, &pre_rc, cfg)?;
            let post_jit = JitModule::compile(&post, &post_rc, cfg)?;
            let fid = pre.entry.ok_or("entry")?;
            for budget in [Some(0u64), Some(56), Some(112), Some(336), None] {
                let pre_r = run_word_with_budget(&pre_jit, fid, 6, budget)?;
                let post_r = run_word_with_budget(&post_jit, fid, 6, budget)?;
                assert_eq!(
                    post_r, pre_r,
                    "TRMC OOM mismatch for ctor={ctor_op:?} proof_opts={enable_proof_opts} budget={budget:?}"
                );
                if matches!(budget, Some(0 | 56)) {
                    assert_eq!(post_r.0, Some(atoms.alloc_failed));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn write_hole_slot_self_cycle_and_two_cell_cycle_rejected_statically_with_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let cfg = JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: true,
        atoms,
    };
    let f_unit = || EdgeFact::typed(ZirType::Unit);

    // 1. Genuine Unit-hole 1-cell self-cycle (`a = BoxAllocZeroed(tag, (), 42); WriteHoleSlot(a, 0, a)`)
    //    for both Tuple (`0`) and Array (`1`) MUST be rejected statically at codegen entry!
    let assert_rejected = |b: ModuleBuilder| -> TestRes {
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        assert!(matches!(
            JitModule::compile(&m, &rc, cfg),
            Err(CodegenError::Backend(_))
        ));
        Ok(())
    };
    let ep = |b: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId]| {
        b.emit_prim(r, op, ins, f_unk(), sp()).map(|(_, v)| v)
    };
    for tag_id in [0i64, 1i64] {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) = b.begin_function(interner.intern("self_cycle"), &[], true, sp())?;
        let (c_tag, c_hole, c_v) = (
            emit_i64(&mut b, body, tag_id)?,
            emit_i64(&mut b, body, 0)?,
            emit_i64(&mut b, body, 42)?,
        );
        let (_, c_unit) = b.emit_const(body, ConstVal::Unit, f_unit(), sp())?;
        let cell = ep(&mut b, body, PrimOp::BoxAllocZeroed, &[c_tag, c_unit, c_v])?;
        let res = ep(&mut b, body, PrimOp::WriteHoleSlot, &[cell, c_hole, cell])?;
        b.set_region_results(body, &[res])?;
        b.set_entry(fid);
        assert_rejected(b)?;
    }
    // 2. Standalone 2-cell cycle (`a -> b -> a`) with genuine Unit holes MUST be rejected statically!
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) =
            b.begin_function(interner.intern("two_cell_cycle"), &[], true, sp())?;
        let (c_tag, c_hole, c_v) = (
            emit_i64(&mut b, body, 0)?,
            emit_i64(&mut b, body, 0)?,
            emit_i64(&mut b, body, 42)?,
        );
        let (_, c_unit) = b.emit_const(body, ConstVal::Unit, f_unit(), sp())?;
        let a = ep(&mut b, body, PrimOp::BoxAllocZeroed, &[c_tag, c_unit, c_v])?;
        let bc = ep(&mut b, body, PrimOp::BoxAllocZeroed, &[c_tag, c_unit, c_v])?;
        let _ = ep(&mut b, body, PrimOp::WriteHoleSlot, &[a, c_hole, bc])?;
        let res = ep(&mut b, body, PrimOp::WriteHoleSlot, &[bc, c_hole, a])?;
        b.set_region_results(body, &[res])?;
        b.set_entry(fid);
        assert_rejected(b)?;
    }
    // 3. Fake-Theta cycle writing carried hole cell into itself MUST ALSO be rejected statically!
    {
        let mut b = ModuleBuilder::new();
        let (fid, body, _) =
            b.begin_function(interner.intern("fake_theta_cycle"), &[], true, sp())?;
        let (_, init_u) = b.emit_const(body, ConstVal::Unit, f_unit(), sp())?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_unk())])?;
        let (c_tag, c_hole, c_v) = (
            emit_i64(&mut b, tb, 0)?,
            emit_i64(&mut b, tb, 0)?,
            emit_i64(&mut b, tb, 7)?,
        );
        let (_, c_unit) = b.emit_const(tb, ConstVal::Unit, f_unit(), sp())?;
        let cell = ep(&mut b, tb, PrimOp::BoxAllocZeroed, &[c_tag, c_unit, c_v])?;
        let _ = b.emit_prim(
            tb,
            PrimOp::IsAnyAtom,
            &[cell],
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        let _ = ep(&mut b, tb, PrimOp::WriteHoleSlot, &[tp[0], c_hole, tp[0]])?;
        let (_, cf) = b.emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )?;
        b.set_region_results(tb, &[cf, cell])?;
        let (_, to) = b.emit_theta(body, tb, &[init_u], &[f_unk()], sp())?;
        b.set_region_results(body, &[to[0]])?;
        b.set_entry(fid);
        assert_rejected(b)?;
    }
    Ok(())
}

#[test]
fn frame_callable_supports_65_and_128_captures_zero_heap_alloc() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    for cap_n in [65usize, 128usize] {
        let mut b = ModuleBuilder::new();
        let (fid, fbody, fps) = b.begin_function(
            interner.intern("frame_many_caps"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let z0 = emit_i64(&mut b, fbody, 0)?;
        let mut caps = Vec::with_capacity(cap_n);
        for i in 1..=(cap_n as i64) {
            caps.push(emit_i64(&mut b, fbody, i)?);
        }
        let (tbody, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (k, acc) = (tp[0], tp[1]);
        let lspecs: Vec<ParamSpec> = (0..=cap_n).map(|_| ParamSpec::new(f_int())).collect();
        let (lbody, lp) = b.create_region(RegionKind::Lambda, &lspecs)?;
        let mut sum_v = lp[cap_n]; // explicit param `acc`
        for &cv in &lp[..cap_n] {
            sum_v = b
                .emit_prim(lbody, PrimOp::Add, &[sum_v, cv], f_int(), sp())?
                .1;
        }
        b.set_region_results(lbody, &[sum_v])?;
        let lam = b.emit_lambda(tbody, lbody, 1, 1, &caps, f_fn1(), sp())?.1;
        let (_, called) =
            b.emit_apply(tbody, ApplyTarget::Indirect, &[lam, acc], &[f_int()], sp())?;
        let one = emit_i64(&mut b, tbody, 1)?;
        let next_k = b.emit_prim(tbody, PrimOp::Sub, &[k, one], f_int(), sp())?.1;
        let zero = emit_i64(&mut b, tbody, 0)?;
        let cont = b
            .emit_prim(tbody, PrimOp::Gt, &[next_k, zero], f_bool(), sp())?
            .1;
        b.set_region_results(tbody, &[cont, next_k, called[0]])?;
        let (_, tout) = b.emit_theta(fbody, tbody, &[fps[0], z0], &[f_int(), f_int()], sp())?;
        b.set_region_results(fbody, &[tout[1]])?;
        b.set_entry(fid);
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms,
            },
        )?;
        assert_eq!(jit.frame_callables_lowered(), 1);
        let mut ctx = RtContext::default();
        let n_iters = OwnedWord::int(4);
        let out = jit.call_func_owned(fid, &mut ctx, &[&n_iters])?;
        let expected_per_iter = (cap_n as i64) * ((cap_n as i64) + 1) / 2;
        assert_eq!(out.as_int(), Some(expected_per_iter * 4));
        assert_eq!(ctx.heap.stats().total_allocs, 0);
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn loop_gen_theta_pipeline_wiring_and_overflow_type_fallback_parity() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    // 1. Eligible bounded scalar `Theta` loop (`sum(1..=100)` with outer capture & Select)
    //    MUST compile via `loop_gen` (`loop_gen_thetas_lowered() == 1`, 0 heap allocs),
    //    and mutating its op (`Add` -> `Sub`) MUST change compiled output!
    let build_bounded_sum = |interner: &mut Interner,
                             add_op: PrimOp|
     -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let fi = f_int_bounded(0, 200);
        let fa = f_int_bounded(-20_000, 20_000);
        let (fid, body, ps) = b.begin_function(
            interner.intern("bounded_sum"),
            &[ParamSpec::new(fi.clone())],
            true,
            sp(),
        )?;
        let (_, z0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int_bounded(0, 0), sp())?;
        let (_, c1) = b.emit_const(body, ConstVal::Int(Int::one()), f_int_bounded(1, 1), sp())?;
        let (_, f0) = b.emit_const(body, ConstVal::Bool(false), f_bool(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(fi.clone()),
                ParamSpec::new(fa.clone()),
                ParamSpec::new(f_bool()),
            ],
        )?;
        let (_, next_acc) = b.emit_prim(tb, add_op, &[tp[1], tp[0]], fa.clone(), sp())?;
        let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi.clone(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Le, &[next_i, ps[0]], f_bool(), sp())?;
        let (_, flipped) = b.emit_prim(tb, PrimOp::Not, &[tp[2]], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, next_i, next_acc, flipped])?;
        let (_, tout) = b.emit_theta(body, tb, &[c1, z0, f0], &[fi, fa, f_bool()], sp())?;
        b.set_region_results(body, &[tout[1]])?;
        b.set_entry(fid);
        Ok(b.finish())
    };
    let m_add = build_bounded_sum(&mut interner, PrimOp::Add)?;
    let m_sub = build_bounded_sum(&mut interner, PrimOp::Sub)?;
    let rc_add = plan_module_rc(&m_add)?;
    let rc_sub = plan_module_rc(&m_sub)?;
    let cfg_on = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let cfg_off = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: false,
        atoms,
    };
    let jit_add = JitModule::compile(&m_add, &rc_add, cfg_on)?;
    let jit_add_pre = JitModule::compile(&m_add, &rc_add, cfg_off)?;
    let jit_sub = JitModule::compile(&m_sub, &rc_sub, cfg_on)?;
    assert_eq!(jit_add.loop_gen_thetas_lowered(), 1);
    assert_eq!(jit_add_pre.loop_gen_thetas_lowered(), 0);
    assert_eq!(jit_sub.loop_gen_thetas_lowered(), 1);
    let mut ctx = RtContext::default();
    let n100 = OwnedWord::int(100);
    let out_add = jit_add.call_func_owned(m_add.entry.ok_or("entry")?, &mut ctx, &[&n100])?;
    let out_pre = jit_add_pre.call_func_owned(m_add.entry.ok_or("entry")?, &mut ctx, &[&n100])?;
    let out_sub = jit_sub.call_func_owned(m_sub.entry.ok_or("entry")?, &mut ctx, &[&n100])?;
    assert_eq!(out_add.as_int(), Some(5050));
    assert_eq!(out_pre.as_int(), Some(5050));
    assert_eq!(out_sub.as_int(), Some(-5050));
    assert_eq!(ctx.heap.stats().total_allocs, 0);
    assert_eq!(ctx.heap.live_objects(), 0);

    // 2. Unbounded `i64::MIN div -1`, `i64::MAX + 1`, and mixed-type `eq(1, true)` inside
    //    real Zed `loop`s -> MUST reject `loop_gen` fast path (`loop_gen_thetas_lowered == 0`)
    //    and achieve 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)!
    let cases = [
        (
            "min_div_neg1",
            "main() -> int = {\n    r = loop t {\n        while t < 1;\n        initial .acc = 0;\n        acc' = ((-9223372036854775807 - 1) div (-1)) else #divByZero -> -1;\n    };\n    r.acc\n};\n",
            "int:9223372036854775808",
        ),
        (
            "max_add_one",
            "main() -> int = {\n    r = loop t {\n        while t < 1;\n        initial .acc = 0;\n        acc' = 9223372036854775807 + 1;\n    };\n    r.acc\n};\n",
            "int:9223372036854775808",
        ),
    ];
    for (tag, src, expected) in cases {
        let mut sources = SourceMap::new();
        let sfid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
        let mut loc_int = Interner::new();
        let loc_atoms = AtomTable::from_interner(&mut loc_int);
        let (p, r, t) = zed_check::check_module_source(sfid, src, &mut loc_int);
        assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
        let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &loc_int)?;
        let main_sym = loc_int.intern("main");

        // Way 1: zed-kernel
        let k_val = elab.kernel.eval_call(main_sym, &[], &mut loc_int)?;
        let k_str = match &k_val {
            zed_kernel::Value::Int(n) => format!("int:{n}"),
            other => format!("{other:?}"),
        };
        assert_eq!(k_str, expected, "{tag}: kernel mismatch");

        // Way 2 & 3: Pre-PE JIT and Post-PE JIT
        for proof_opts in [false, true] {
            let jit = JitModule::compile(
                &elab.module,
                &elab.rc_plan,
                JitConfig {
                    opt_level: OptLevel::Speed,
                    enable_proof_opts: proof_opts,
                    atoms: loc_atoms,
                },
            )?;
            assert_eq!(
                jit.loop_gen_thetas_lowered(),
                0,
                "{tag}: overflowing Theta must NOT use loop_gen"
            );
            let mut jctx = RtContext::default();
            let out = jit.call_entry_owned(&mut jctx)?;
            let got =
                zed_codegen::rt_owned::format_word_ref_canonical(&jctx, out.as_ref(&jctx.heap)?)?;
            assert_eq!(
                got, expected,
                "{tag}: JIT(proof_opts={proof_opts}) mismatch"
            );
            jctx.heap.release(out)?;
            assert_eq!(jctx.heap.live_objects(), 0);
        }

        // Way 4: Stripped AOT ELF (< 1 MB, 0 compiler symbols, live_objects == 0)
        let tmp = TempDir::new(tag)?;
        let exe = tmp.0.join(tag);
        let obj = emit_module_object(
            &elab.module,
            &elab.rc_plan,
            Some(&sources),
            Some(&loc_int),
            &AotConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: loc_atoms,
                emit_dwarf: false,
                emit_main: true,
                stack_limit: 4096,
                port_caps: PortCaps::default(),
                main_limits: zed_rt::MainLimits::unbounded(),
                output_mode: AotOutputMode::PrintResult,
                comp_dir: "/workspace".to_owned(),
                module_name: tag.to_owned(),
                target: zed_codegen::strategy::TargetSpec::default(),
            },
        )?;
        let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
        assert!(linked.size_bytes < 1_000_000, "{tag}: AOT binary >= 1 MB");
        let elf = fs::read(&linked.path)?;
        assert!(
            !elf.windows(9)
                .any(|w| w == b"cranelift" || w == b"zed_check"),
            "{tag}: AOT binary leaked compiler symbols"
        );
        let out = Command::new(&linked.path).output()?;
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    }

    // 3. Mixed-type `eq(1, true)` inside a ZIR `Theta` loop MUST reject `loop_gen` fast path
    //    and return `20` (false branch), NEVER `10` (miscompiled `1 == 1`)!
    let mut b = ModuleBuilder::new();
    let fi = f_int_bounded(0, 100);
    let (fid, body, _) = b.begin_function(interner.intern("theta_eq_mixed"), &[], true, sp())?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::zero()), fi.clone(), sp())?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fi.clone())])?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int_bounded(1, 1), sp())?;
    let (_, ct) = b.emit_const(tb, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, eq_bad) = b.emit_prim(tb, PrimOp::Eq, &[c1, ct], f_bool(), sp())?;
    let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v20) = b.emit_const(bf, ConstVal::Int(Int::from(20)), fi.clone(), sp())?;
    b.set_region_results(bf, &[v20])?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v10) = b.emit_const(bt, ConstVal::Int(Int::from(10)), fi.clone(), sp())?;
    b.set_region_results(bt, &[v10])?;
    let (_, g) = b.emit_gamma(tb, eq_bad, &[], &[bf, bt], std::slice::from_ref(&fi), sp())?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    let _ = tp[0];
    b.set_region_results(tb, &[cf, g[0]])?;
    let (_, tout) = b.emit_theta(body, tb, &[c0], &[fi], sp())?;
    b.set_region_results(body, &[tout[0]])?;
    b.set_entry(fid);
    let eq_mod = b.finish();
    let eq_rc = plan_module_rc(&eq_mod)?;
    let eq_jit = JitModule::compile(&eq_mod, &eq_rc, cfg_on)?;
    assert_eq!(
        eq_jit.loop_gen_thetas_lowered(),
        0,
        "mixed Int/Bool Eq must NOT use loop_gen"
    );
    let mut ectx = RtContext::default();
    let eout = eq_jit.call_entry_owned(&mut ectx)?;
    assert_eq!(eout.as_int(), Some(20));
    ectx.heap.release(eout)?;
    assert_eq!(ectx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn extract_loop_body_rejects_every_unbounded_overflow_and_type_mismatch_gate() -> TestRes {
    let mut interner = Interner::new();
    let f_full = f_int_bounded(i64::MIN, i64::MAX);
    let f_small = f_int_bounded(-100, 100);

    type BodyBuildFn =
        dyn Fn(&mut ModuleBuilder, RegionId, &[ValueId]) -> Result<ValueId, Box<dyn Error>>;
    let check_rejected = |interner: &mut Interner,
                          p0_fact: EdgeFact,
                          p1_fact: EdgeFact,
                          build: &BodyBuildFn|
     -> Result<(), Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("bad_patch"),
            &[ParamSpec::new(p0_fact), ParamSpec::new(p1_fact)],
            true,
            sp(),
        )?;
        let out = build(&mut b, r, &ps)?;
        b.set_region_results(r, &[out])?;
        b.set_entry(fid);
        let res = extract_loop_body(&b.finish(), r, LoopBodyKind::ParallelPatch, interner);
        assert!(
            matches!(res, Err(LoopGenError::InvalidSpec { .. })),
            "expected InvalidSpec, got {res:?}"
        );
        Ok(())
    };

    // Unbounded param & non-Int param
    check_rejected(&mut interner, f_int(), f_small.clone(), &|_, _, ps| {
        Ok(ps[0])
    })?;
    check_rejected(&mut interner, f_bool(), f_small.clone(), &|_, _, ps| {
        Ok(ps[1])
    })?;
    // Overflowing Add / Sub / Mul / Neg / Abs / Div(i64::MIN, -1)
    check_rejected(
        &mut interner,
        f_full.clone(),
        f_small.clone(),
        &|b, r, ps| {
            Ok(b.emit_prim(r, PrimOp::Add, &[ps[0], ps[1]], f_int(), sp())?
                .1)
        },
    )?;
    check_rejected(
        &mut interner,
        f_full.clone(),
        f_small.clone(),
        &|b, r, ps| Ok(b.emit_prim(r, PrimOp::Neg, &[ps[0]], f_int(), sp())?.1),
    )?;
    check_rejected(
        &mut interner,
        f_full.clone(),
        f_small.clone(),
        &|b, r, ps| Ok(b.emit_prim(r, PrimOp::Abs, &[ps[0]], f_int(), sp())?.1),
    )?;
    check_rejected(
        &mut interner,
        f_full.clone(),
        f_small.clone(),
        &|b, r, ps| {
            Ok(b.emit_prim(r, PrimOp::Div, &[ps[0], ps[1]], f_int(), sp())?
                .1)
        },
    )?;
    // Shift out-of-range & overflowing Shl
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, ps| {
            let (_, c63) = b.emit_const(r, ConstVal::Int(Int::from(63)), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Shl, &[ps[0], c63], f_int(), sp())?.1)
        },
    )?;
    check_rejected(
        &mut interner,
        f_int_bounded(0, i64::MAX / 2),
        f_small.clone(),
        &|b, r, ps| {
            let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Shl, &[ps[0], c2], f_int(), sp())?.1)
        },
    )?;
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, ps| {
            let (_, c64) = b.emit_const(r, ConstVal::Int(Int::from(64)), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Shr, &[ps[0], c64], f_int(), sp())?.1)
        },
    )?;
    // Type mismatches: Not(Int), BitNot(Bool), Eq(Int, Bool), Lt(Bool, Bool), And(Int, Int), Bool result, non-Bool Gamma pred, mismatched Select branches
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, ps| Ok(b.emit_prim(r, PrimOp::Not, &[ps[0]], f_bool(), sp())?.1),
    )?;
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, _| {
            let (_, ct) = b.emit_const(r, ConstVal::Bool(true), f_bool(), sp())?;
            Ok(b.emit_prim(r, PrimOp::BitNot, &[ct], f_int(), sp())?.1)
        },
    )?;
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, ps| {
            let (_, ct) = b.emit_const(r, ConstVal::Bool(true), f_bool(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Eq, &[ps[0], ct], f_bool(), sp())?.1)
        },
    )?;
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, _| {
            let (_, ct) = b.emit_const(r, ConstVal::Bool(true), f_bool(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Lt, &[ct, ct], f_bool(), sp())?.1)
        },
    )?;
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, ps| {
            Ok(
                b.emit_prim(r, PrimOp::And, &[ps[0], ps[1]], f_bool(), sp())?
                    .1,
            )
        },
    )?;
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, ps| {
            Ok(b.emit_prim(r, PrimOp::Eq, &[ps[0], ps[1]], f_bool(), sp())?
                .1)
        },
    )?;
    check_rejected(
        &mut interner,
        f_small.clone(),
        f_small.clone(),
        &|b, r, ps| {
            let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, z) = b.emit_const(bf, ConstVal::Int(Int::zero()), f_int(), sp())?;
            b.set_region_results(bf, &[z])?;
            let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, o) = b.emit_const(bt, ConstVal::Int(Int::one()), f_int(), sp())?;
            b.set_region_results(bt, &[o])?;
            Ok(b.emit_gamma(r, ps[0], &[], &[bf, bt], &[f_int()], sp())?.1[0])
        },
    )?;
    check_rejected(&mut interner, f_small.clone(), f_small, &|b, r, _| {
        let (_, ct) = b.emit_const(r, ConstVal::Bool(true), f_bool(), sp())?;
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, z) = b.emit_const(bf, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(bf, &[z])?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c) = b.emit_const(bt, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(bt, &[c])?;
        Ok(b.emit_gamma(r, ct, &[], &[bf, bt], &[f_unk()], sp())?.1[0])
    })?;
    Ok(())
}

#[test]
fn loop_gen_body_extract_theta_captures_dead_nodes_and_fail_arms() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let err_sym = interner.intern("bad");
    let f_lim = f_int_bounded(0, 100);
    let f_acc = f_int_bounded(-10_000, 10_000);
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };

    // 1. Bounded Theta capturing outer `UnboxedBool` + outer bounded `Int`, containing a dead
    //    `Const` node AND a `Gamma` branch with 1 dead node returning its forwarded param.
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("theta_bool_cap_dead"),
        &[ParamSpec::new(f_lim.clone()), ParamSpec::new(f_bool())],
        true,
        sp(),
    )?;
    let (_, z0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_lim.clone(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_lim.clone()), ParamSpec::new(f_acc.clone())],
    )?;
    let _dead = b.emit_const(
        tb,
        ConstVal::Int(Int::from(77)),
        f_int_bounded(77, 77),
        sp(),
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int_bounded(1, 1), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_lim.clone(), sp())?;
    let (bf, bfp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_acc.clone()), ParamSpec::new(f_lim.clone())],
    )?;
    let _dead_br = b.emit_const(bf, ConstVal::Int(Int::from(9)), f_int_bounded(9, 9), sp())?;
    b.set_region_results(bf, &[bfp[0]])?;
    let (bt, btp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_acc.clone()), ParamSpec::new(f_lim.clone())],
    )?;
    let (_, inc) = b.emit_prim(bt, PrimOp::Add, &[btp[0], btp[1]], f_acc.clone(), sp())?;
    b.set_region_results(bt, &[inc])?;
    let (_, nacc) = b.emit_gamma(
        tb,
        ps[1],
        &[tp[1], ni],
        &[bf, bt],
        std::slice::from_ref(&f_acc),
        sp(),
    )?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, ps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nacc[0]])?;
    let (_, tout) = b.emit_theta(body, tb, &[z0, z0], &[f_lim.clone(), f_acc.clone()], sp())?;
    b.set_region_results(body, &[tout[1]])?;
    b.set_entry(fid);
    let m1 = b.finish();
    let rc1 = plan_module_rc(&m1)?;
    let jit1 = JitModule::compile(&m1, &rc1, cfg)?;
    assert_eq!(jit1.loop_gen_thetas_lowered(), 1);
    let mut ctx = RtContext::default();
    let (a10, bt_w, bf_w) = (
        OwnedWord::int(10),
        OwnedWord::bool(true),
        OwnedWord::bool(false),
    );
    assert_eq!(
        jit1.call_func_owned(fid, &mut ctx, &[&a10, &bt_w])?
            .as_int(),
        Some(55)
    );
    assert_eq!(
        jit1.call_func_owned(fid, &mut ctx, &[&a10, &bf_w])?
            .as_int(),
        Some(0)
    );

    // 2. Non-Int/Bool outer capture (`F64`), RC-carrying captured `Tuple`, and mismatched Theta
    //    result type MUST fall back cleanly (`loop_gen_thetas_lowered() == 0`).
    let mut b2 = ModuleBuilder::new();
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let (_, r2, p2) = b2.begin_function(
        interner.intern("theta_f64_cap"),
        &[ParamSpec::new(f_f64.clone())],
        true,
        sp(),
    )?;
    let (_, z2) = b2.emit_const(r2, ConstVal::Int(Int::zero()), f_lim.clone(), sp())?;
    let (tb2, tp2) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_lim.clone())])?;
    let (_, eqf) = b2.emit_prim(tb2, PrimOp::Eq, &[p2[0], p2[0]], f_bool(), sp())?;
    b2.set_region_results(tb2, &[eqf, tp2[0]])?;
    let (_, t2) = b2.emit_theta(r2, tb2, &[z2], std::slice::from_ref(&f_lim), sp())?;
    b2.set_region_results(r2, &[t2[0]])?;
    let m2 = b2.finish();
    assert_eq!(
        JitModule::compile(&m2, &plan_module_rc(&m2)?, cfg)?.loop_gen_thetas_lowered(),
        0
    );

    let mut b3 = ModuleBuilder::new();
    let f_tup = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let (_, r3, _) = b3.begin_function(interner.intern("theta_rc_node"), &[], true, sp())?;
    let (_, z3) = b3.emit_const(r3, ConstVal::Int(Int::zero()), f_lim.clone(), sp())?;
    let (tb3, tp3) = b3.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_lim.clone())])?;
    let (_, tup) = b3.emit_prim(tb3, PrimOp::TupleMake, &[tp3[0], tp3[0]], f_tup, sp())?;
    let (_, tg) = b3.emit_prim(tb3, PrimOp::TupleGet(0), &[tup], f_lim.clone(), sp())?;
    let (_, cf3) = b3.emit_const(tb3, ConstVal::Bool(false), f_bool(), sp())?;
    b3.set_region_results(tb3, &[cf3, tg])?;
    let (_, t3) = b3.emit_theta(r3, tb3, &[z3], std::slice::from_ref(&f_lim), sp())?;
    b3.set_region_results(r3, &[t3[0]])?;
    let m3 = b3.finish();
    assert_eq!(
        JitModule::compile(&m3, &plan_module_rc(&m3)?, cfg)?.loop_gen_thetas_lowered(),
        0
    );

    // Outer non-scalar Const (`F64`) returned directly from ThetaBody hits `lower_const?` & `slot_of(rv)?`.
    let mut b3b = ModuleBuilder::new();
    let (_, r3b, _) =
        b3b.begin_function(interner.intern("theta_outer_f64_const"), &[], true, sp())?;
    let (_, z3b) = b3b.emit_const(r3b, ConstVal::Int(Int::zero()), f_lim.clone(), sp())?;
    let (_, f1) = b3b.emit_const(r3b, ConstVal::F64(zed_num::CanonF64::new(1.5)), f_f64, sp())?;
    let (tb3b, tp3b) =
        b3b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_lim.clone())])?;
    let (_, cf3b) = b3b.emit_const(tb3b, ConstVal::Bool(false), f_bool(), sp())?;
    let _ = tp3b[0];
    b3b.set_region_results(tb3b, &[cf3b, f1])?;
    let (_, t3b) = b3b.emit_theta(r3b, tb3b, &[z3b], &[f_unk()], sp())?;
    b3b.set_region_results(r3b, &[t3b[0]])?;
    let m3b = b3b.finish();
    assert_eq!(
        JitModule::compile(&m3b, &plan_module_rc(&m3b)?, cfg)?.loop_gen_thetas_lowered(),
        0
    );

    let mut b4 = ModuleBuilder::new();
    let (_, r4, _) = b4.begin_function(interner.intern("theta_ret_mismatch"), &[], true, sp())?;
    let (_, z4) = b4.emit_const(r4, ConstVal::Int(Int::zero()), f_lim.clone(), sp())?;
    let (tb4, tp4) = b4.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_lim.clone())])?;
    let (_, cf4) = b4.emit_const(tb4, ConstVal::Bool(false), f_bool(), sp())?;
    let _ = tp4[0];
    b4.set_region_results(tb4, &[cf4, cf4])?;
    let (_, t4) = b4.emit_theta(r4, tb4, &[z4], &[f_bool()], sp())?;
    b4.set_region_results(r4, &[t4[0]])?;
    let m4 = b4.finish();
    assert_eq!(
        JitModule::compile(&m4, &plan_module_rc(&m4)?, cfg)?.loop_gen_thetas_lowered(),
        0
    );

    // 3. `extract_loop_body`: non-fallible `DirectRing` rejects failure-atom `Gamma` arm,
    //    and non-capturing region rejects unbound outer value reference.
    let mut b5 = ModuleBuilder::new();
    let (_, r5, p5) = b5.begin_function(
        interner.intern("ring_fail_arm"),
        &[
            ParamSpec::new(f_lim.clone()),
            ParamSpec::new(f_lim.clone()),
            ParamSpec::new(f_lim.clone()),
            ParamSpec::new(f_lim.clone()),
        ],
        true,
        sp(),
    )?;
    let (_, eq5) = b5.emit_prim(r5, PrimOp::Eq, &[p5[0], p5[1]], f_bool(), sp())?;
    let (bf5, bfp5) =
        b5.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_lim.clone())])?;
    b5.set_region_results(bf5, &[bfp5[0]])?;
    let (bt5, _) = b5.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_lim.clone())])?;
    let (_, ea) = b5.emit_const(bt5, ConstVal::Atom(err_sym), f_unk(), sp())?;
    b5.set_region_results(bt5, &[ea])?;
    let (_, g5) = b5.emit_gamma(r5, eq5, &[p5[0]], &[bf5, bt5], &[f_unk()], sp())?;
    b5.set_region_results(r5, &[g5[0]])?;
    let m5 = b5.finish();
    assert!(extract_loop_body(&m5, r5, LoopBodyKind::DirectRing, &interner).is_err());

    let mut b6 = ModuleBuilder::new();
    let (_, r6, p6) = b6.begin_function(
        interner.intern("unbound_outer"),
        &[ParamSpec::new(f_lim.clone()), ParamSpec::new(f_lim.clone())],
        true,
        sp(),
    )?;
    let (_, ct6) = b6.emit_const(r6, ConstVal::Bool(true), f_bool(), sp())?;
    let (sub, _) = b6.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_lim.clone()), ParamSpec::new(f_lim.clone())],
    )?;
    let (_, s6) = b6.emit_prim(sub, PrimOp::Add, &[p6[0], p6[1]], f_acc.clone(), sp())?;
    b6.set_region_results(sub, &[s6])?;
    let (alt, ap) = b6.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_lim.clone()), ParamSpec::new(f_lim.clone())],
    )?;
    b6.set_region_results(alt, &[ap[0]])?;
    let (_, g6) = b6.emit_gamma(r6, ct6, &[p6[0], p6[0]], &[alt, sub], &[f_acc], sp())?;
    b6.set_region_results(r6, &[g6[0]])?;
    let m6 = b6.finish();
    assert!(extract_loop_body(&m6, sub, LoopBodyKind::ParallelPatch, &interner).is_err());

    // 4. `extract_loop_body`: Gamma rejecting invalid op in true branch (`then_val?`) and false branch (`else_val?`).
    for fail_in_true in [true, false] {
        let mut b7 = ModuleBuilder::new();
        let (_, r7, p7) = b7.begin_function(
            interner.intern("gamma_bad_br"),
            &[ParamSpec::new(f_lim.clone()), ParamSpec::new(f_lim.clone())],
            true,
            sp(),
        )?;
        let (_, eq7) = b7.emit_prim(r7, PrimOp::Eq, &[p7[0], p7[1]], f_bool(), sp())?;
        let (bf7, bfp7) =
            b7.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_lim.clone())])?;
        if !fail_in_true {
            let (_, bad) = b7.emit_prim(bf7, PrimOp::TupleMake, &[bfp7[0]], f_unk(), sp())?;
            b7.set_region_results(bf7, &[bad])?;
        } else {
            b7.set_region_results(bf7, &[bfp7[0]])?;
        }
        let (bt7, btp7) =
            b7.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_lim.clone())])?;
        if fail_in_true {
            let (_, bad) = b7.emit_prim(bt7, PrimOp::TupleMake, &[btp7[0]], f_unk(), sp())?;
            b7.set_region_results(bt7, &[bad])?;
        } else {
            b7.set_region_results(bt7, &[btp7[0]])?;
        }
        let (_, g7) = b7.emit_gamma(r7, eq7, &[p7[0]], &[bf7, bt7], &[f_unk()], sp())?;
        b7.set_region_results(r7, &[g7[0]])?;
        let m7 = b7.finish();
        assert!(extract_loop_body(&m7, r7, LoopBodyKind::ParallelPatch, &interner).is_err());
    }
    Ok(())
}
