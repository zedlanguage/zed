//! End-to-end Cranelift JIT & stripped standalone AOT ELF (`< 1 MB`, `0` compiler
//! symbols, `live_objects() == 0`) parity & regression tests for:
//! 1. Single-pass `O(1)`-stack Value-Hole TRMC (`BoxAllocZeroed` + `WriteHoleSlot`)
//!    across `Tuple`, `Array`, and `AtomPayload` constructors + negative controls.
//! 2. Zero-allocation stack `FrameCallable` (`RC_FRAME_IMMORTAL`) closure lowering
//!    across 0-capture, scalar-capture, and RC-capture scopes.
//! 3. Native runtime `@fuel(n)` stack counters returning `#fuelExhausted` across
//!    self-tail recursion, non-tail recursion, `Theta` loops, and `ElseHandle`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, FuelLimits, JitConfig,
    JitModule, LinkConfig, OptLevel, check_standalone_elf, emit_module_object,
    emit_module_object_with_fuel, link_executable, rt_owned,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, lower_trmc_module, plan_module_rc,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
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
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown]))
}
fn f_fn1() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}
fn p1(f: EdgeFact) -> [ParamSpec; 1] {
    [ParamSpec::new(f)]
}
fn emit_i64(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
}
fn emit_unit(b: &mut ModuleBuilder, r: RegionId) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Unit, f_unit(), sp())?.1)
}
fn ep(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ef: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_prim(r, op, ins, ef, sp())?.1)
}
fn eg(
    b: &mut ModuleBuilder,
    r: RegionId,
    c: ValueId,
    brs: &[RegionId],
    ef: &EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(
        b.emit_gamma(r, c, &[], brs, std::slice::from_ref(ef), sp())?
            .1[0],
    )
}

fn run_jit(
    module: &ZirModule,
    atoms: AtomTable,
    fuel: Option<&FuelLimits>,
    proof_opts: bool,
    args: &[OwnedWord],
) -> Result<(String, usize), Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: proof_opts,
        atoms,
    };
    let jit = match fuel {
        Some(f) => JitModule::compile_with_fuel(module, &rc, cfg, f)?,
        None => JitModule::compile(module, &rc, cfg)?,
    };
    let lowered_frames = jit.frame_callables_lowered();
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("missing entry")?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok((text, lowered_frames))
}

fn run_aot(
    tag: &str,
    module: &ZirModule,
    atoms: AtomTable,
    fuel: Option<&FuelLimits>,
    stack_limit: u32,
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-r4t6a-{tag}-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let exe = dir.join(tag);
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = match fuel {
        Some(f) => emit_module_object_with_fuel(module, &rc, None, None, &cfg, f)?,
        None => emit_module_object(module, &rc, None, None, &cfg)?,
    };
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    let bytes = fs::read(&linked.path)?;
    check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    let out = Command::new(&linked.path).output()?;
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(
        out.status.code(),
        Some(0),
        "AOT exit {:?}, stderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned())
}

fn emit_ctor(
    b: &mut ModuleBuilder,
    r: RegionId,
    ctor: PrimOp,
    head: ValueId,
    tail: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    match ctor {
        PrimOp::TupleMake => Ok(b
            .emit_prim(r, PrimOp::TupleMake, &[head, tail], f_tup2(), sp())?
            .1),
        PrimOp::ArrayMake => Ok(b
            .emit_prim(
                r,
                PrimOp::ArrayMake,
                &[head, tail],
                EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
                sp(),
            )?
            .1),
        PrimOp::AtomWrap(sym) => Ok(b
            .emit_prim(r, PrimOp::AtomWrap(sym), &[tail], f_unk(), sp())?
            .1),
        _ => Err("unsupported ctor".into()),
    }
}

/// Builds recursive `build_list(n) = if n <= 0 { () } else { ctor(n, build_list(n - 1)) }`
/// plus optional 0-arg `main()` calling `build_list(fixed_n)` for standalone AOT tests.
fn build_trmc_module(
    interner: &mut Interner,
    ctor: PrimOp,
    abort_at: Option<(i64, SymId)>,
    aot_n: Option<i64>,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (f0, body, ps) =
        b.begin_function(interner.intern("build_list"), &p1(f_int()), true, sp())?;
    let (n, c0) = (ps[0], emit_i64(&mut b, body, 0)?);
    let le0 = ep(&mut b, body, PrimOp::Le, &[n, c0], f_bool())?;
    let (base_r, _) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
    let u0 = emit_unit(&mut b, base_r)?;
    b.set_region_results(base_r, &[u0])?;
    let (step_r, step_ps) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
    let sn = step_ps[0];
    let res_step = if let Some((bad_k, err_sym)) = abort_at {
        let bk = emit_i64(&mut b, step_r, bad_k)?;
        let is_bad = ep(&mut b, step_r, PrimOp::Eq, &[sn, bk], f_bool())?;
        let (ok_r, ok_ps) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
        let (ok_n, one) = (ok_ps[0], emit_i64(&mut b, ok_r, 1)?);
        let prev = ep(&mut b, ok_r, PrimOp::Sub, &[ok_n, one], f_int())?;
        let (_, rec) = b.emit_apply(ok_r, ApplyTarget::Direct(f0), &[prev], &[f_unk()], sp())?;
        let built = emit_ctor(&mut b, ok_r, ctor, ok_n, rec[0])?;
        b.set_region_results(ok_r, &[built])?;
        let (err_r, _) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
        let ea = b
            .emit_const(err_r, ConstVal::Atom(err_sym), f_unk(), sp())?
            .1;
        b.set_region_results(err_r, &[ea])?;
        b.emit_gamma(step_r, is_bad, &[sn], &[ok_r, err_r], &[f_unk()], sp())?
            .1[0]
    } else {
        let one = emit_i64(&mut b, step_r, 1)?;
        let prev = ep(&mut b, step_r, PrimOp::Sub, &[sn, one], f_int())?;
        let (_, rec) = b.emit_apply(step_r, ApplyTarget::Direct(f0), &[prev], &[f_unk()], sp())?;
        emit_ctor(&mut b, step_r, ctor, sn, rec[0])?
    };
    b.set_region_results(step_r, &[res_step])?;
    let (_, gout) = b.emit_gamma(body, le0, &[n], &[step_r, base_r], &[f_unk()], sp())?;
    b.set_region_results(body, &[gout[0]])?;
    if let Some(fixed_n) = aot_n {
        let (fm, mbody, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
        let cn = emit_i64(&mut b, mbody, fixed_n)?;
        let (_, call) = b.emit_apply(mbody, ApplyTarget::Direct(f0), &[cn], &[f_unk()], sp())?;
        b.set_region_results(mbody, &[call[0]])?;
        b.set_entry(fm);
    } else {
        b.set_entry(f0);
    }
    Ok(b.finish())
}

#[test]
fn single_pass_value_hole_trmc_tuple_array_atom_and_deep_aot_parity() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let box_sym = interner.intern("box");
    let abort_sym = interner.intern("abortMid");

    for (label, ctor) in [
        ("tuple", PrimOp::TupleMake),
        ("array", PrimOp::ArrayMake),
        ("atom_payload", PrimOp::AtomWrap(box_sym)),
    ] {
        let before = build_trmc_module(&mut interner, ctor, None, None)?;
        let (after, lowered) = lower_trmc_module(&before)?;
        assert_eq!(lowered.len(), 1, "{label}: expected 1 TRMC site");
        let n_theta = after
            .nodes
            .iter_enumerated()
            .filter(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
            .count();
        assert_eq!(n_theta, 1, "{label}: single-pass TRMC must emit 1 Theta");
        assert!(
            !after
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::ArrayPush)))
        );

        for n in [0i64, 1, 5, 25] {
            let arg = [OwnedWord::int(n)];
            for po in [false, true] {
                assert_eq!(
                    run_jit(&after, atoms, None, po, &arg)?.0,
                    run_jit(&before, atoms, None, po, &arg)?.0
                );
            }
        }
        assert!(
            run_jit(&after, atoms, None, true, &[OwnedWord::int(10_000)])?
                .0
                .len()
                > 20_000
        );
    }

    let before_abort =
        build_trmc_module(&mut interner, PrimOp::TupleMake, Some((3, abort_sym)), None)?;
    let (after_abort, _) = lower_trmc_module(&before_abort)?;
    for po in [false, true] {
        assert_eq!(
            run_jit(&after_abort, atoms, None, po, &[OwnedWord::int(8)])?.0,
            run_jit(&before_abort, atoms, None, po, &[OwnedWord::int(8)])?.0
        );
    }

    let (after_aot, _) = lower_trmc_module(&build_trmc_module(
        &mut interner,
        PrimOp::TupleMake,
        None,
        Some(6),
    )?)?;
    assert_eq!(
        run_aot("trmc_tuple", &after_aot, atoms, None, 32)?,
        run_jit(&after_aot, atoms, None, true, &[])?.0
    );
    Ok(())
}

fn build_frame_callable_loop_module(
    interner: &mut Interner,
    rc_cap: bool,
    aot_n: Option<i64>,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (f0, fbody, fps) =
        b.begin_function(interner.intern("sum_frame"), &p1(f_int()), true, sp())?;
    let (n_in, z0) = (fps[0], emit_i64(&mut b, fbody, 0)?);
    let tps = [ParamSpec::new(f_int()), ParamSpec::new(f_int())];
    let (tbody, tp) = b.create_region(RegionKind::ThetaBody, &tps)?;
    let (k, acc) = (tp[0], tp[1]);
    let cap_val = if rc_cap {
        let c7 = emit_i64(&mut b, tbody, 7)?;
        ep(&mut b, tbody, PrimOp::TupleMake, &[k, c7], f_tup2())?
    } else {
        k
    };
    let cap_f = if rc_cap { f_tup2() } else { f_int() };
    let (lbody, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(cap_f)],
    )?;
    let base_v = if rc_cap {
        ep(&mut b, lbody, PrimOp::TupleGet(0), &[lp[1]], f_int())?
    } else {
        lp[1]
    };
    let lsum = ep(&mut b, lbody, PrimOp::Add, &[lp[0], base_v], f_int())?;
    b.set_region_results(lbody, &[lsum])?;
    let lam = b
        .emit_lambda(tbody, lbody, 1, 1, &[cap_val], f_fn1(), sp())?
        .1;
    let (_, called) = b.emit_apply(tbody, ApplyTarget::Indirect, &[lam, acc], &[f_int()], sp())?;
    let one = emit_i64(&mut b, tbody, 1)?;
    let next_k = ep(&mut b, tbody, PrimOp::Sub, &[k, one], f_int())?;
    let zero = emit_i64(&mut b, tbody, 0)?;
    let cont = ep(&mut b, tbody, PrimOp::Gt, &[next_k, zero], f_bool())?;
    b.set_region_results(tbody, &[cont, next_k, called[0]])?;

    let (_, tout) = b.emit_theta(fbody, tbody, &[n_in, z0], &[f_int(), f_int()], sp())?;
    b.set_region_results(fbody, &[tout[1]])?;

    if let Some(fixed_n) = aot_n {
        let (fm, mbody, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
        let cn = emit_i64(&mut b, mbody, fixed_n)?;
        let (_, res) = b.emit_apply(mbody, ApplyTarget::Direct(f0), &[cn], &[f_int()], sp())?;
        b.set_region_results(mbody, &[res[0]])?;
        b.set_entry(fm);
    } else {
        b.set_entry(f0);
    }
    Ok(b.finish())
}

#[test]
fn frame_callable_stack_lowering_jit_and_aot_zero_leaks_and_escape_safety() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    for rc_cap in [false, true] {
        let m = build_frame_callable_loop_module(&mut interner, rc_cap, None)?;
        let want = format!("int:{}", (1..=500i64).sum::<i64>());
        for po in [false, true] {
            let (got, frame_count) = run_jit(&m, atoms, None, po, &[OwnedWord::int(500)])?;
            assert_eq!((got, frame_count), (want.clone(), 1));
        }
        let m_aot = build_frame_callable_loop_module(&mut interner, rc_cap, Some(200))?;
        let tag = if rc_cap { "frame_rc" } else { "frame_sc" };
        assert_eq!(
            run_aot(tag, &m_aot, atoms, None, 128)?,
            format!("int:{}", (1..=200i64).sum::<i64>())
        );
    }

    // Escaping lambda (returned from helper and called by caller) MUST NOT lower as stack `FrameCallable`!
    let mut b = ModuleBuilder::new();
    let (fmake, body, ps) =
        b.begin_function(interner.intern("make_adder"), &p1(f_int()), true, sp())?;
    let (lbody, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let s = b
        .emit_prim(lbody, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?
        .1;
    b.set_region_results(lbody, &[s])?;
    let lam = b.emit_lambda(body, lbody, 1, 1, &[ps[0]], f_fn1(), sp())?.1;
    b.set_region_results(body, &[lam])?;
    let (fcall, cbody, cps) =
        b.begin_function(interner.intern("use_adder"), &p1(f_int()), true, sp())?;
    let clo = b
        .emit_apply(
            cbody,
            ApplyTarget::Direct(fmake),
            &[cps[0]],
            &[f_fn1()],
            sp(),
        )?
        .1[0];
    let c10 = emit_i64(&mut b, cbody, 10)?;
    let ans = b
        .emit_apply(cbody, ApplyTarget::Indirect, &[clo, c10], &[f_int()], sp())?
        .1[0];
    b.set_region_results(cbody, &[ans])?;
    b.set_entry(fcall);
    let esc_mod = b.finish();
    assert_eq!(
        run_jit(&esc_mod, atoms, None, true, &[OwnedWord::int(9)])?,
        ("int:19".into(), 0)
    );
    Ok(())
}

fn build_fuel_test_module(
    interner: &mut Interner,
    kind: &str,
    with_else_caller: bool,
    aot_n: Option<i64>,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let fuel_sym = interner.intern("fuelExhausted");
    let f0 = match kind {
        "tail" => {
            let (fid, body, ps) =
                b.begin_function(interner.intern("tail_fuel"), &p1(f_int()), true, sp())?;
            let (n, c0) = (ps[0], emit_i64(&mut b, body, 0)?);
            let le0 = ep(&mut b, body, PrimOp::Le, &[n, c0], f_bool())?;
            let (br_done, _) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
            let c42 = emit_i64(&mut b, br_done, 42)?;
            b.set_region_results(br_done, &[c42])?;
            let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
            let one = emit_i64(&mut b, br_rec, 1)?;
            let dec = ep(&mut b, br_rec, PrimOp::Sub, &[rp[0], one], f_int())?;
            let (_, tc) =
                b.emit_apply(br_rec, ApplyTarget::Direct(fid), &[dec], &[f_int()], sp())?;
            b.set_region_results(br_rec, &[tc[0]])?;
            let (_, gout) = b.emit_gamma(body, le0, &[n], &[br_rec, br_done], &[f_int()], sp())?;
            b.set_region_results(body, &[gout[0]])?;
            fid
        }
        "nontail" => {
            let (fid, body, ps) =
                b.begin_function(interner.intern("nontail_fuel"), &p1(f_int()), true, sp())?;
            let (n, c0) = (ps[0], emit_i64(&mut b, body, 0)?);
            let le0 = ep(&mut b, body, PrimOp::Le, &[n, c0], f_bool())?;
            let (br_done, _) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
            let u = emit_unit(&mut b, br_done)?;
            b.set_region_results(br_done, &[u])?;
            let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
            let one = emit_i64(&mut b, br_rec, 1)?;
            let dec = ep(&mut b, br_rec, PrimOp::Sub, &[rp[0], one], f_int())?;
            let (_, rec) =
                b.emit_apply(br_rec, ApplyTarget::Direct(fid), &[dec], &[f_unk()], sp())?;
            let pair = ep(
                &mut b,
                br_rec,
                PrimOp::TupleMake,
                &[rp[0], rec[0]],
                f_tup2(),
            )?;
            b.set_region_results(br_rec, &[pair])?;
            let (_, gout) = b.emit_gamma(body, le0, &[n], &[br_rec, br_done], &[f_unk()], sp())?;
            b.set_region_results(body, &[gout[0]])?;
            fid
        }
        _ => {
            let (fid, body, ps) =
                b.begin_function(interner.intern("theta_fuel"), &p1(f_int()), true, sp())?;
            let (n, c0) = (ps[0], emit_i64(&mut b, body, 0)?);
            let init_pair = ep(&mut b, body, PrimOp::TupleMake, &[n, c0], f_tup2())?;
            let tps = [ParamSpec::new(f_int()), ParamSpec::new(f_tup2())];
            let (tbody, tp) = b.create_region(RegionKind::ThetaBody, &tps)?;
            let (k, pair, i1) = (tp[0], tp[1], emit_i64(&mut b, tbody, 1)?);
            let old_acc = ep(&mut b, tbody, PrimOp::TupleGet(1), &[pair], f_int())?;
            let new_acc = ep(&mut b, tbody, PrimOp::Add, &[old_acc, k], f_int())?;
            let next_k = ep(&mut b, tbody, PrimOp::Sub, &[k, i1], f_int())?;
            let next_pair = ep(
                &mut b,
                tbody,
                PrimOp::TupleMake,
                &[next_k, new_acc],
                f_tup2(),
            )?;
            let z0 = emit_i64(&mut b, tbody, 0)?;
            let cont = ep(&mut b, tbody, PrimOp::Gt, &[next_k, z0], f_bool())?;
            b.set_region_results(tbody, &[cont, next_k, next_pair])?;
            let (_, tout) =
                b.emit_theta(body, tbody, &[n, init_pair], &[f_int(), f_tup2()], sp())?;
            let ans = ep(&mut b, body, PrimOp::TupleGet(1), &[tout[1]], f_int())?;
            b.set_region_results(body, &[ans])?;
            fid
        }
    };

    let entry_fn = if with_else_caller {
        let (fcall, cbody, cps) = b.begin_function(
            interner.intern("catch_fuel"),
            &[ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        let (ebody, eps) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_int())])?;
        let (_, call) =
            b.emit_apply(ebody, ApplyTarget::Direct(f0), &[eps[0]], &[f_unk()], sp())?;
        b.set_region_results(ebody, &[call[0]])?;
        let (harm, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
        )?;
        let fallback = emit_i64(&mut b, harm, 999)?;
        b.set_region_results(harm, &[fallback])?;
        let arm = ElseArm {
            atom: fuel_sym,
            handler: harm,
        };
        let (_, eout) =
            b.emit_else_handle(cbody, ebody, &[arm], None, &[cps[0]], &[f_unk()], sp())?;
        b.set_region_results(cbody, &[eout[0]])?;
        fcall
    } else {
        f0
    };
    if let Some(fixed_n) = aot_n {
        let (fm, mbody, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
        let mn = emit_i64(&mut b, mbody, fixed_n)?;
        let (_, res) = b.emit_apply(
            mbody,
            ApplyTarget::Direct(entry_fn),
            &[mn],
            &[f_unk()],
            sp(),
        )?;
        b.set_region_results(mbody, &[res[0]])?;
        b.set_entry(fm);
    } else {
        b.set_entry(entry_fn);
    }
    Ok((b.finish(), f0))
}

#[test]
fn runtime_fuel_lowering_jit_aot_and_else_handle_with_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let exh_str = format!("atom:{}", atoms.fuel_exhausted);

    // 1. Self-tail recursion: k==0 with @fuel(0) succeeds, k==10 with @fuel(10) succeeds, k==11 exhausts!
    let (m_tail, f_tail) = build_fuel_test_module(&mut interner, "tail", false, None)?;
    let fuel0 = FuelLimits::new().with_limit(f_tail, 0);
    let fuel10 = FuelLimits::new().with_limit(f_tail, 10);
    for po in [false, true] {
        for (fl, k, exp) in [
            (&fuel0, 0, "int:42"),
            (&fuel0, 1, exh_str.as_str()),
            (&fuel10, 10, "int:42"),
            (&fuel10, 11, exh_str.as_str()),
        ] {
            assert_eq!(
                run_jit(&m_tail, atoms, Some(fl), po, &[OwnedWord::int(k)])?.0,
                exp
            );
        }
    }

    // 2. Non-tail recursion building heap tuples: k==5 succeeds, k==6 unwinds with 0 leaks!
    let (m_nt, f_nt) = build_fuel_test_module(&mut interner, "nontail", false, None)?;
    let fuel5 = FuelLimits::new().with_limit(f_nt, 5);
    for po in [false, true] {
        let (ok_s, _) = run_jit(&m_nt, atoms, Some(&fuel5), po, &[OwnedWord::int(5)])?;
        assert!(ok_s.contains('5'), "unexpected nontail ok output: {ok_s}");
        assert_eq!(
            run_jit(&m_nt, atoms, Some(&fuel5), po, &[OwnedWord::int(6)])?.0,
            exh_str
        );
    }

    // 3. Heap-carrying Theta loop: k==5 (4 back-edges) succeeds under @fuel(4), k==6 exhausts!
    let (m_th, f_th) = build_fuel_test_module(&mut interner, "theta", false, None)?;
    let fuel4 = FuelLimits::new().with_limit(f_th, 4);
    for po in [false, true] {
        assert_eq!(
            run_jit(&m_th, atoms, Some(&fuel4), po, &[OwnedWord::int(5)])?.0,
            "int:15"
        );
        assert_eq!(
            run_jit(&m_th, atoms, Some(&fuel4), po, &[OwnedWord::int(6)])?.0,
            exh_str
        );
    }

    // 4. Caller `ElseHandle` catching `#fuelExhausted` in BOTH JIT and standalone stripped AOT ELF!
    let (m_catch, f_catch) = build_fuel_test_module(&mut interner, "tail", true, None)?;
    let fuel_c = FuelLimits::new().with_limit(f_catch, 5);
    for po in [false, true] {
        assert_eq!(
            run_jit(&m_catch, atoms, Some(&fuel_c), po, &[OwnedWord::int(5)])?.0,
            "int:42"
        );
        assert_eq!(
            run_jit(&m_catch, atoms, Some(&fuel_c), po, &[OwnedWord::int(6)])?.0,
            "int:999"
        );
    }
    let (m_aot_ok, f_aot_ok) = build_fuel_test_module(&mut interner, "tail", true, Some(5))?;
    assert_eq!(
        run_aot(
            "fuel_ok",
            &m_aot_ok,
            atoms,
            Some(&FuelLimits::new().with_limit(f_aot_ok, 5)),
            128
        )?,
        "int:42"
    );
    let (m_aot_exh, f_aot_exh) = build_fuel_test_module(&mut interner, "tail", true, Some(20))?;
    assert_eq!(
        run_aot(
            "fuel_exh",
            &m_aot_exh,
            atoms,
            Some(&FuelLimits::new().with_limit(f_aot_exh, 5)),
            128
        )?,
        "int:999"
    );
    Ok(())
}

fn build_self_tail_closure_mod(
    interner: &mut Interner,
    rc_capture: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (f_id, r_id, _) = b.begin_function(interner.intern("mk_id"), &[], true, sp())?;
    let (l_id, l_ps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(l_id, &[l_ps[0]])?;
    let (_, id_fn) = b.emit_lambda(r_id, l_id, 1, 1, &[], f_fn1(), sp())?;
    b.set_region_results(r_id, &[id_fn])?;

    let f_ps = if rc_capture {
        vec![ParamSpec::new(f_int()), ParamSpec::new(f_fn1())]
    } else {
        vec![
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_fn1()),
        ]
    };
    let (f_rec, r_rec, ps) = b.begin_function(interner.intern("f_tail_cb"), &f_ps, true, sp())?;
    let c0 = emit_i64(&mut b, r_rec, 0)?;
    let done = b
        .emit_prim(r_rec, PrimOp::Le, &[ps[0], c0], f_bool(), sp())?
        .1;
    let (br_rec, br_r) = b.create_region(RegionKind::GammaBranch, &f_ps)?;
    let (br_base, br_b) = b.create_region(RegionKind::GammaBranch, &f_ps)?;
    let b0 = emit_i64(&mut b, br_base, 0)?;
    let cb_b = *br_b.last().ok_or("cb")?;
    let cb_base = b
        .emit_apply(
            br_base,
            ApplyTarget::Indirect,
            &[cb_b, b0],
            &[f_int()],
            sp(),
        )?
        .1[0];
    let base_res = if rc_capture {
        cb_base
    } else {
        b.emit_prim(br_base, PrimOp::Add, &[br_b[1], cb_base], f_int(), sp())?
            .1
    };
    b.set_region_results(br_base, &[base_res])?;

    let r1 = emit_i64(&mut b, br_rec, 1)?;
    let nm1 = b
        .emit_prim(br_rec, PrimOp::Sub, &[br_r[0], r1], f_int(), sp())?
        .1;
    let rec_res = if rc_capture {
        let c7 = emit_i64(&mut b, br_rec, 7)?;
        let tup = b
            .emit_prim(br_rec, PrimOp::TupleMake, &[br_r[0], c7], f_tup2(), sp())?
            .1;
        let lps = [ParamSpec::new(f_int()), ParamSpec::new(f_tup2())];
        let (gl, gp) = b.create_region(RegionKind::Lambda, &lps)?;
        let p0 = b
            .emit_prim(gl, PrimOp::TupleGet(0), &[gp[1]], f_int(), sp())?
            .1;
        let sum = b.emit_prim(gl, PrimOp::Add, &[gp[0], p0], f_int(), sp())?.1;
        b.set_region_results(gl, &[sum])?;
        let g = b.emit_lambda(br_rec, gl, 1, 1, &[tup], f_fn1(), sp())?.1;
        b.emit_apply(
            br_rec,
            ApplyTarget::Direct(f_rec),
            &[nm1, g],
            &[f_int()],
            sp(),
        )?
        .1[0]
    } else {
        let lps = [ParamSpec::new(f_int()), ParamSpec::new(f_int())];
        let (gl, gp) = b.create_region(RegionKind::Lambda, &lps)?;
        let sum = b
            .emit_prim(gl, PrimOp::Add, &[gp[0], gp[1]], f_int(), sp())?
            .1;
        b.set_region_results(gl, &[sum])?;
        let g = b
            .emit_lambda(br_rec, gl, 1, 1, &[br_r[0]], f_fn1(), sp())?
            .1;
        let z = emit_i64(&mut b, br_rec, 0)?;
        let prev = b
            .emit_apply(
                br_rec,
                ApplyTarget::Indirect,
                &[br_r[2], z],
                &[f_int()],
                sp(),
            )?
            .1[0];
        let acc2 = b
            .emit_prim(br_rec, PrimOp::Add, &[br_r[1], prev], f_int(), sp())?
            .1;
        b.emit_apply(
            br_rec,
            ApplyTarget::Direct(f_rec),
            &[nm1, acc2, g],
            &[f_int()],
            sp(),
        )?
        .1[0]
    };
    b.set_region_results(br_rec, &[rec_res])?;
    let gout = b
        .emit_gamma(r_rec, done, &ps, &[br_rec, br_base], &[f_int()], sp())?
        .1[0];
    b.set_region_results(r_rec, &[gout])?;

    let (f_main, r_m, mps) = b.begin_function(interner.intern("main"), &p1(f_int()), true, sp())?;
    let idv = b
        .emit_apply(r_m, ApplyTarget::Direct(f_id), &[], &[f_fn1()], sp())?
        .1[0];
    let args = if rc_capture {
        vec![mps[0], idv]
    } else {
        vec![mps[0], emit_i64(&mut b, r_m, 0)?, idv]
    };
    let out = b
        .emit_apply(r_m, ApplyTarget::Direct(f_rec), &args, &[f_int()], sp())?
        .1[0];
    b.set_region_results(r_m, &[out])?;
    b.set_entry(f_main);
    Ok(b.finish())
}

#[test]
fn self_tail_call_closure_param_disables_frame_callable_and_avoids_aliasing() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let m_rc = build_self_tail_closure_mod(&mut interner, true)?;
    let m_sc = build_self_tail_closure_mod(&mut interner, false)?;
    for po in [false, true] {
        let (r0, f0) = run_jit(&m_rc, atoms, None, po, &[OwnedWord::int(0)])?;
        let (r2, f2) = run_jit(&m_rc, atoms, None, po, &[OwnedWord::int(2)])?;
        assert_eq!((r0.as_str(), f0, r2.as_str(), f2), ("int:0", 0, "int:1", 0));
        let (s3, fs) = run_jit(&m_sc, atoms, None, po, &[OwnedWord::int(3)])?;
        assert_eq!((s3.as_str(), fs), ("int:6", 0));
    }
    Ok(())
}

fn wrap_restituted_caller(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    callee: FuncId,
    efs: (&EdgeFact, &EdgeFact),
    pair: (i64, i64),
    bad_sym: SymId,
    fuel_sym: Option<SymId>,
) -> TestRes {
    let (arr_ef, res_ef) = efs;
    let (fm, mr, mps) =
        b.begin_function(interner.intern("outer_rest"), &p1(f_int()), true, sp())?;
    let (t_a, t_b) = (emit_i64(b, mr, pair.0)?, emit_i64(b, mr, pair.1)?);
    let arr = b
        .emit_prim(mr, PrimOp::ArrayMake, &[t_a, t_b], arr_ef.clone(), sp())?
        .1;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let call = b
        .emit_apply(
            eb,
            ApplyTarget::Direct(callee),
            &[arr, mps[0]],
            std::slice::from_ref(res_ef),
            sp(),
        )?
        .1[0];
    b.set_region_results(eb, &[call])?;
    let bad_ef = EdgeFact::typed(ZirType::Atom(Some(bad_sym)));
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &p1(bad_ef))?;
    b.set_region_results(ha, &[arr])?;
    let mut arms = vec![ElseArm {
        atom: bad_sym,
        handler: ha,
    }];
    if let Some(fsym) = fuel_sym {
        let (hf, _) = b.create_region(
            RegionKind::ElseHandler,
            &p1(EdgeFact::typed(ZirType::Atom(Some(fsym)))),
        )?;
        let f777 = emit_i64(b, hf, 777)?;
        b.set_region_results(hf, &[f777])?;
        arms.push(ElseArm {
            atom: fsym,
            handler: hf,
        });
    }
    let eo = b
        .emit_else_handle(mr, eb, &arms, None, &[], &[f_unk()], sp())?
        .1[0];
    b.set_region_results(mr, &[eo])?;
    b.set_entry(fm);
    Ok(())
}

fn emit_rc_frame_call(
    b: &mut ModuleBuilder,
    r: RegionId,
    n_val: ValueId,
    k: i64,
    arg_x: ValueId,
    tup_ii: &EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    let ck = emit_i64(b, r, k)?;
    let (_, u) = b.emit_prim(r, PrimOp::TupleMake, &[n_val, ck], tup_ii.clone(), sp())?;
    let lps = [ParamSpec::new(f_int()), ParamSpec::new(tup_ii.clone())];
    let (gl, gp) = b.create_region(RegionKind::Lambda, &lps)?;
    let (_, u0) = b.emit_prim(gl, PrimOp::TupleGet(0), &[gp[1]], f_int(), sp())?;
    let (_, u1) = b.emit_prim(gl, PrimOp::TupleGet(1), &[gp[1]], f_int(), sp())?;
    let (_, s1) = b.emit_prim(gl, PrimOp::Add, &[gp[0], u0], f_int(), sp())?;
    let (_, s2) = b.emit_prim(gl, PrimOp::Add, &[s1, u1], f_int(), sp())?;
    b.set_region_results(gl, &[s2])?;
    let (_, g) = b.emit_lambda(r, gl, 1, 1, &[u], f_fn1(), sp())?;
    Ok(
        b.emit_apply(r, ApplyTarget::Indirect, &[g, arg_x], &[f_int()], sp())?
            .1[0],
    )
}

#[test]
fn restituted_else_handle_callee_drops_frame_callable_and_enforces_fuel() -> TestRes {
    let mut interner = Interner::new();
    let bad_sym = interner.intern("badRest");
    let atoms = AtomTable::from_interner(&mut interner);
    let fuel_sym = SymId(atoms.fuel_exhausted);
    let tup_ii = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_ef = EdgeFact::typed(arr_t.clone());
    let res_ef = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(bad_sym))]));
    let ps2 = [ParamSpec::new(arr_ef.clone()), ParamSpec::new(f_int())];
    let bad_ef = EdgeFact::typed(ZirType::Atom(Some(bad_sym)));

    // 2a: Restituted callee with RC-capturing FrameCallable on both normal and failure paths.
    let mut b = ModuleBuilder::new();
    let (fc, rc_r, ps) = b.begin_function(interner.intern("callee_fc"), &ps2, false, sp())?;
    let c0 = emit_i64(&mut b, rc_r, 0)?;
    let is_neg = ep(&mut b, rc_r, PrimOp::Lt, &[ps[1], c0], f_bool())?;
    let (br_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (br_bad, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let bad_a = b
        .emit_const(br_bad, ConstVal::Atom(bad_sym), bad_ef.clone(), sp())?
        .1;
    let z0 = emit_i64(&mut b, br_bad, 0)?;
    let _ = emit_rc_frame_call(&mut b, br_bad, ps[1], 9, z0, &tup_ii)?;
    b.set_region_results(br_bad, &[bad_a])?;
    let b10 = emit_i64(&mut b, br_ok, 10)?;
    let res_ok = emit_rc_frame_call(&mut b, br_ok, ps[1], 5, b10, &tup_ii)?;
    let pushed = ep(
        &mut b,
        br_ok,
        PrimOp::ArrayPush,
        &[ps[0], res_ok],
        arr_ef.clone(),
    )?;
    b.set_region_results(br_ok, &[pushed])?;
    let gout = eg(&mut b, rc_r, is_neg, &[br_ok, br_bad], &res_ef)?;
    b.set_region_results(rc_r, &[gout])?;
    wrap_restituted_caller(
        &mut b,
        &mut interner,
        fc,
        (&arr_ef, &res_ef),
        (10, 20),
        bad_sym,
        None,
    )?;
    let m_fc = b.finish();
    assert!(!plan_module_rc(&m_fc)?.restituted_calls.is_empty());
    for po in [false, true] {
        let (ok_s, frames) = run_jit(&m_fc, atoms, None, po, &[OwnedWord::int(7)])?;
        assert!(
            frames >= 2 && ok_s == "array:[int:10,int:20,int:22]",
            "ok={ok_s} f={frames}"
        );
        assert_eq!(
            run_jit(&m_fc, atoms, None, po, &[OwnedWord::int(-1)])?.0,
            "array:[int:10,int:20]"
        );
    }

    // 2b: Restituted callee with `@fuel(5)` enforces fuel budget & cleans up RC args.
    let mut bf = ModuleBuilder::new();
    let (ff, fr, fps) = bf.begin_function(interner.intern("callee_fuel"), &ps2, false, sp())?;
    let fz = emit_i64(&mut bf, fr, 0)?;
    let flt = ep(&mut bf, fr, PrimOp::Lt, &[fps[1], fz], f_bool())?;
    let (br_nn, _) = bf.create_region(RegionKind::GammaBranch, &[])?;
    let (br_neg, _) = bf.create_region(RegionKind::GammaBranch, &[])?;
    let fbad = bf
        .emit_const(br_neg, ConstVal::Atom(bad_sym), bad_ef, sp())?
        .1;
    bf.set_region_results(br_neg, &[fbad])?;
    let fz2 = emit_i64(&mut bf, br_nn, 0)?;
    let feq = ep(&mut bf, br_nn, PrimOp::Eq, &[fps[1], fz2], f_bool())?;
    let (br_step, _) = bf.create_region(RegionKind::GammaBranch, &[])?;
    let (br_done, _) = bf.create_region(RegionKind::GammaBranch, &[])?;
    let p99 = emit_i64(&mut bf, br_done, 99)?;
    let done_a = ep(
        &mut bf,
        br_done,
        PrimOp::ArrayPush,
        &[fps[0], p99],
        arr_ef.clone(),
    )?;
    bf.set_region_results(br_done, &[done_a])?;
    let one = emit_i64(&mut bf, br_step, 1)?;
    let nm1 = ep(&mut bf, br_step, PrimOp::Sub, &[fps[1], one], f_int())?;
    let rc_v = bf
        .emit_apply(
            br_step,
            ApplyTarget::Direct(ff),
            &[fps[0], nm1],
            std::slice::from_ref(&res_ef),
            sp(),
        )?
        .1[0];
    bf.set_region_results(br_step, &[rc_v])?;
    let g2 = eg(&mut bf, br_nn, feq, &[br_step, br_done], &res_ef)?;
    bf.set_region_results(br_nn, &[g2])?;
    let g1 = eg(&mut bf, fr, flt, &[br_nn, br_neg], &res_ef)?;
    bf.set_region_results(fr, &[g1])?;
    wrap_restituted_caller(
        &mut bf,
        &mut interner,
        ff,
        (&arr_ef, &res_ef),
        (42, 9),
        bad_sym,
        Some(fuel_sym),
    )?;
    let m_fuel = bf.finish();
    assert!(!plan_module_rc(&m_fuel)?.restituted_calls.is_empty());
    let fuel5 = FuelLimits::new().with_limit(ff, 5);
    for po in [false, true] {
        for (inp, exp) in [
            (-1, "array:[int:42,int:9]"),
            (5, "array:[int:42,int:9,int:99]"),
            (6, "int:777"),
        ] {
            assert_eq!(
                run_jit(&m_fuel, atoms, Some(&fuel5), po, &[OwnedWord::int(inp)])?.0,
                exp
            );
        }
    }
    Ok(())
}
