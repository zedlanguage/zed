//! `#1077` Round-2 regressions for native `@fuel(n)` lowering (`zed-codegen`):
//! - Mutual-recursion intra-SCC shared fuel counter (`f <-> g`, JIT & AOT, `live_objects() == 0`).
//! - Immediate tripped-`Theta` early-exit cleanup: zero post-`Theta` side effects,
//!   zero second-`Theta` execution, nested `Theta` outer-RC cleanup (`live_objects() == 0`).
//! - Immediate post-call early-exit cleanup on non-tail recursive exhaustion.
//! - Lossless `u64::MAX` stack fuel budget (`[rem: u64, tripped: u64]`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, FuelLimits, JitConfig,
    JitModule, LinkConfig, OptLevel, check_standalone_elf, emit_module_object_with_fuel,
    link_executable, rt_owned,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{ClockReading, OwnedWord, PortCaps, PortError, RtContext, RtPortHost};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc, validate_module,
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
fn f_str() -> EdgeFact {
    EdgeFact::typed(ZirType::Str)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn p1(f: EdgeFact) -> [ParamSpec; 1] {
    [ParamSpec::new(f)]
}
fn emit_i64(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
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

struct CountingPortHost {
    caps: PortCaps,
    pushes: Arc<AtomicUsize>,
}

impl RtPortHost for CountingPortHost {
    fn caps(&self) -> &PortCaps {
        &self.caps
    }
    fn stdin_read_line(&mut self) -> Result<Option<String>, PortError> {
        Ok(None)
    }
    fn stdout_write(&mut self, _bytes: &[u8]) -> Result<(), PortError> {
        self.pushes.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
    fn stderr_write(&mut self, _bytes: &[u8]) -> Result<(), PortError> {
        Ok(())
    }
    fn file_read(&mut self, _path: &str) -> Result<Vec<u8>, PortError> {
        Err(PortError::PermissionDenied {
            capability: "fs.read",
            target: String::new(),
        })
    }
    fn file_write(&mut self, _path: &str, _bytes: &[u8]) -> Result<(), PortError> {
        Err(PortError::PermissionDenied {
            capability: "fs.write",
            target: String::new(),
        })
    }
    fn clock_now(&mut self) -> Result<ClockReading, PortError> {
        Err(PortError::PermissionDenied {
            capability: "clock",
            target: String::new(),
        })
    }
    fn monotonic_ns_unchecked(&self) -> u64 {
        0
    }
}

fn run_jit_with_port(
    module: &ZirModule,
    atoms: AtomTable,
    fuel: &FuelLimits,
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
    let jit = JitModule::compile_with_fuel(module, &rc, cfg, fuel)?;
    let pushes = Arc::new(AtomicUsize::new(0));
    let mut ctx = RtContext::default();
    ctx.set_ports(Box::new(CountingPortHost {
        caps: PortCaps {
            stdout: true,
            ..PortCaps::default()
        },
        pushes: Arc::clone(&pushes),
    }));
    let entry = module.entry.ok_or("missing entry")?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_func_owned(entry, &mut ctx, &refs)?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "RC leak in fueled JIT execution"
    );
    Ok((text, pushes.load(Ordering::SeqCst)))
}

fn run_aot_fuel(
    tag: &str,
    module: &ZirModule,
    atoms: AtomTable,
    fuel: &FuelLimits,
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let rc = plan_module_rc(module)?;
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("zed-r4r2-fuel-{tag}-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let exe = dir.join(tag);
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: 256,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object_with_fuel(module, &rc, None, None, &cfg, fuel)?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    let bytes = fs::read(&linked.path)?;
    check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    let out = Command::new(&linked.path).output()?;
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(out.status.code(), Some(0));
    Ok(String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned())
}

/// Builds mutually recursive `ping(n)` / `pong(n)` carrying heap tuples.
fn build_mutual_scc_module(
    interner: &mut Interner,
    aot_n: Option<i64>,
) -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (f_ping, ping_body, ping_ps) =
        b.begin_function(interner.intern("ping"), &p1(f_int()), true, sp())?;
    let (f_pong, pong_body, pong_ps) =
        b.begin_function(interner.intern("pong"), &p1(f_int()), true, sp())?;

    for (this_body, this_p, peer_fid, base_val) in [
        (ping_body, ping_ps[0], f_pong, 101i64),
        (pong_body, pong_ps[0], f_ping, 202i64),
    ] {
        let c0 = emit_i64(&mut b, this_body, 0)?;
        let le0 = ep(&mut b, this_body, PrimOp::Le, &[this_p, c0], f_bool())?;
        let (br_done, _) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
        let bv = emit_i64(&mut b, br_done, base_val)?;
        b.set_region_results(br_done, &[bv])?;

        let (br_step, sp_ps) = b.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
        let sn = sp_ps[0];
        let tag_c = emit_i64(&mut b, br_step, 7)?;
        let live_tup = ep(&mut b, br_step, PrimOp::TupleMake, &[sn, tag_c], f_tup2())?;
        let one = emit_i64(&mut b, br_step, 1)?;
        let dec = ep(&mut b, br_step, PrimOp::Sub, &[sn, one], f_int())?;
        let (_, rec) = b.emit_apply(
            br_step,
            ApplyTarget::Direct(peer_fid),
            &[dec],
            &[f_int()],
            sp(),
        )?;
        let keep = ep(&mut b, br_step, PrimOp::TupleGet(1), &[live_tup], f_int())?;
        let sum = ep(&mut b, br_step, PrimOp::Add, &[rec[0], keep], f_int())?;
        b.set_region_results(br_step, &[sum])?;

        let (_, gout) = b.emit_gamma(
            this_body,
            le0,
            &[this_p],
            &[br_step, br_done],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(this_body, &[gout[0]])?;
    }

    if let Some(fixed_n) = aot_n {
        let (fm, mb, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
        let cn = emit_i64(&mut b, mb, fixed_n)?;
        let (_, r) = b.emit_apply(mb, ApplyTarget::Direct(f_ping), &[cn], &[f_unk()], sp())?;
        b.set_region_results(mb, &[r[0]])?;
        b.set_entry(fm);
    } else {
        b.set_entry(f_ping);
    }
    Ok((b.finish(), f_ping, f_pong))
}

#[test]
fn mutual_recursion_scc_shares_single_fuel_counter_jit_and_aot() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let exh = format!("atom:{}", atoms.fuel_exhausted);

    let (m, f_ping, f_pong) = build_mutual_scc_module(&mut interner, None)?;
    // Both explicit limits on (ping, pong) AND single-member annotation propagated across SCC!
    let fuel_both = FuelLimits::new()
        .with_limit(f_ping, 5)
        .with_limit(f_pong, 5);
    let fuel_one = FuelLimits::new().with_limit(f_ping, 5);
    assert_eq!(fuel_both.len(), 2);
    assert_eq!(fuel_one.len(), 1);

    for fl in [&fuel_both, &fuel_one] {
        for po in [false, true] {
            // 5 mutual steps: ping(5)->pong(4)->ping(3)->pong(2)->ping(1)->pong(0)=202 + 5*7 = 237.
            assert_eq!(
                run_jit_with_port(&m, atoms, fl, po, &[OwnedWord::int(5)])?.0,
                "int:237"
            );
            // 6 mutual steps exceed shared budget 5 -> must return `#fuelExhausted` with 0 leaks!
            assert_eq!(
                run_jit_with_port(&m, atoms, fl, po, &[OwnedWord::int(6)])?.0,
                exh
            );
        }
    }

    let (m_aot_ok, p_ok, q_ok) = build_mutual_scc_module(&mut interner, Some(5))?;
    let fl_ok = FuelLimits::new().with_limit(p_ok, 5).with_limit(q_ok, 5);
    assert_eq!(
        run_aot_fuel("mutual_ok", &m_aot_ok, atoms, &fl_ok)?,
        "int:237"
    );

    let (m_aot_exh, p_exh, q_exh) = build_mutual_scc_module(&mut interner, Some(10))?;
    let fl_exh = FuelLimits::new().with_limit(p_exh, 5).with_limit(q_exh, 5);
    assert_eq!(run_aot_fuel("mutual_exh", &m_aot_exh, atoms, &fl_exh)?, exh);
    Ok(())
}

/// Builds a function with:
/// - live outer heap tuple `outer_tup` created before Theta #1 and read after Theta #2,
/// - Theta #1 carrying a heap tuple,
/// - a `PortCall::Push` between Theta #1 and Theta #2,
/// - Theta #2 (runs `n2` steps — unbounded if post-Theta execution leaked through!).
fn build_two_thetas_and_port_module(
    interner: &mut Interner,
    aot_n1: Option<i64>,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let port_sym = interner.intern("stdout");
    let (fid, body, ps) =
        b.begin_function(interner.intern("two_thetas"), &p1(f_int()), true, sp())?;
    let n = ps[0];
    let c77 = emit_i64(&mut b, body, 77)?;
    let outer_tup = ep(&mut b, body, PrimOp::TupleMake, &[n, c77], f_tup2())?;

    let c0 = emit_i64(&mut b, body, 0)?;
    let init_pair = ep(&mut b, body, PrimOp::TupleMake, &[n, c0], f_tup2())?;
    let tps = [ParamSpec::new(f_int()), ParamSpec::new(f_tup2())];
    let (t1_body, t1p) = b.create_region(RegionKind::ThetaBody, &tps)?;
    let (k1, p1_v, one1) = (t1p[0], t1p[1], emit_i64(&mut b, t1_body, 1)?);
    let acc1 = ep(&mut b, t1_body, PrimOp::TupleGet(1), &[p1_v], f_int())?;
    let nacc1 = ep(&mut b, t1_body, PrimOp::Add, &[acc1, k1], f_int())?;
    let nk1 = ep(&mut b, t1_body, PrimOp::Sub, &[k1, one1], f_int())?;
    let np1 = ep(&mut b, t1_body, PrimOp::TupleMake, &[nk1, nacc1], f_tup2())?;
    let z1 = emit_i64(&mut b, t1_body, 0)?;
    let cont1 = ep(&mut b, t1_body, PrimOp::Gt, &[nk1, z1], f_bool())?;
    b.set_region_results(t1_body, &[cont1, nk1, np1])?;
    let (_, t1_out) = b.emit_theta(body, t1_body, &[n, init_pair], &[f_int(), f_tup2()], sp())?;

    // Side-effecting PortCall AFTER Theta #1: MUST NOT execute when Theta #1 trips!
    let f_st = EdgeFact::typed(ZirType::State(port_sym));
    let p_state = b
        .emit_const(body, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?
        .1;
    let p_msg = b
        .emit_const(body, ConstVal::Str("after_theta1".into()), f_str(), sp())?
        .1;
    let _ = b.emit_port_call(
        body,
        port_sym,
        PortOp::Push,
        &[p_state, p_msg],
        &[f_st],
        sp(),
    )?;

    // Second Theta #2 AFTER Theta #1: would loop forever if tripped Theta jumped to exit_blk!
    let c_big = emit_i64(&mut b, body, 3)?;
    let (t2_body, t2p) = b.create_region(RegionKind::ThetaBody, &p1(f_int()))?;
    let one2 = emit_i64(&mut b, t2_body, 1)?;
    let nk2 = ep(&mut b, t2_body, PrimOp::Sub, &[t2p[0], one2], f_int())?;
    let z2 = emit_i64(&mut b, t2_body, 0)?;
    let cont2 = ep(&mut b, t2_body, PrimOp::Gt, &[nk2, z2], f_bool())?;
    b.set_region_results(t2_body, &[cont2, nk2])?;
    let (_, t2_out) = b.emit_theta(body, t2_body, &[c_big], &[f_int()], sp())?;

    let s1 = ep(&mut b, body, PrimOp::TupleGet(1), &[t1_out[1]], f_int())?;
    let o1 = ep(&mut b, body, PrimOp::TupleGet(1), &[outer_tup], f_int())?;
    let sum1 = ep(&mut b, body, PrimOp::Add, &[s1, o1], f_int())?;
    let total = ep(&mut b, body, PrimOp::Add, &[sum1, t2_out[0]], f_int())?;
    b.set_region_results(body, &[total])?;

    if let Some(fixed_n) = aot_n1 {
        let (fm, mb, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
        let cn = emit_i64(&mut b, mb, fixed_n)?;
        let (_, r) = b.emit_apply(mb, ApplyTarget::Direct(fid), &[cn], &[f_unk()], sp())?;
        b.set_region_results(mb, &[r[0]])?;
        b.set_entry(fm);
    } else {
        b.set_entry(fid);
    }
    Ok((b.finish(), fid))
}

#[test]
fn tripped_theta_exits_immediately_without_post_theta_effects_or_leaks() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let exh = format!("atom:{}", atoms.fuel_exhausted);

    let (m, fid) = build_two_thetas_and_port_module(&mut interner, None)?;
    // Budget 4: Theta #1 takes (n - 1) back-edges; Theta #2 takes 2 back-edges.
    // For n=2: 1 + 2 = 3 back-edges <= 4 -> succeeds with 1 port push and sum = (2+1)+77+0 = 80!
    // For n=10: Theta #1 trips on back-edge 5 -> MUST return `#fuelExhausted` with 0 port pushes and 0 leaks!
    let fuel4 = FuelLimits::new().with_limit(fid, 4);
    for po in [false, true] {
        let (ok_val, ok_pushes) = run_jit_with_port(&m, atoms, &fuel4, po, &[OwnedWord::int(2)])?;
        assert_eq!((ok_val.as_str(), ok_pushes), ("int:80", 1));

        let (exh_val, exh_pushes) =
            run_jit_with_port(&m, atoms, &fuel4, po, &[OwnedWord::int(10)])?;
        assert_eq!(exh_val, exh);
        assert_eq!(
            exh_pushes, 0,
            "post-Theta PortCall MUST NOT execute after Theta exhausts fuel"
        );
    }

    // Standalone AOT parity when Theta #1 exhausts fuel (0 leaks enforced by `zed_aot_run`!).
    let (m_aot, fid_aot) = build_two_thetas_and_port_module(&mut interner, Some(10))?;
    let fuel_aot = FuelLimits::new().with_limit(fid_aot, 4);
    assert_eq!(run_aot_fuel("theta_exh", &m_aot, atoms, &fuel_aot)?, exh);
    Ok(())
}

#[test]
fn nested_theta_and_nontail_post_call_exhaustion_clean_up_all_live_rc() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let exh = format!("atom:{}", atoms.fuel_exhausted);

    // 1. Nested Theta carrying heap tuples in BOTH outer and inner loops.
    let mut b = ModuleBuilder::new();
    let (fnest, body, ps) =
        b.begin_function(interner.intern("nested_theta"), &p1(f_int()), true, sp())?;
    let z0 = emit_i64(&mut b, body, 0)?;
    let outer_pair = ep(&mut b, body, PrimOp::TupleMake, &[ps[0], z0], f_tup2())?;
    let tps = [ParamSpec::new(f_int()), ParamSpec::new(f_tup2())];
    let (obody, op) = b.create_region(RegionKind::ThetaBody, &tps)?;
    let (ibody, ip) = b.create_region(RegionKind::ThetaBody, &tps)?;
    let i1 = emit_i64(&mut b, ibody, 1)?;
    let ik_next = ep(&mut b, ibody, PrimOp::Sub, &[ip[0], i1], f_int())?;
    let itag = ep(&mut b, ibody, PrimOp::TupleGet(1), &[ip[1]], f_int())?;
    let ip_next = ep(&mut b, ibody, PrimOp::TupleMake, &[ik_next, itag], f_tup2())?;
    let iz = emit_i64(&mut b, ibody, 0)?;
    let icont = ep(&mut b, ibody, PrimOp::Gt, &[ik_next, iz], f_bool())?;
    b.set_region_results(ibody, &[icont, ik_next, ip_next])?;
    let inner_seed = ep(&mut b, obody, PrimOp::TupleMake, &[op[0], op[0]], f_tup2())?;
    let (_, iout) = b.emit_theta(
        obody,
        ibody,
        &[op[0], inner_seed],
        &[f_int(), f_tup2()],
        sp(),
    )?;
    let o1 = emit_i64(&mut b, obody, 1)?;
    let ok_next = ep(&mut b, obody, PrimOp::Sub, &[op[0], o1], f_int())?;
    let oval = ep(&mut b, obody, PrimOp::TupleGet(1), &[op[1]], f_int())?;
    let ival = ep(&mut b, obody, PrimOp::TupleGet(1), &[iout[1]], f_int())?;
    let oacc = ep(&mut b, obody, PrimOp::Add, &[oval, ival], f_int())?;
    let op_next = ep(&mut b, obody, PrimOp::TupleMake, &[ok_next, oacc], f_tup2())?;
    let oz = emit_i64(&mut b, obody, 0)?;
    let ocont = ep(&mut b, obody, PrimOp::Gt, &[ok_next, oz], f_bool())?;
    b.set_region_results(obody, &[ocont, ok_next, op_next])?;
    let (_, oout) = b.emit_theta(
        body,
        obody,
        &[ps[0], outer_pair],
        &[f_int(), f_tup2()],
        sp(),
    )?;
    let ans = ep(&mut b, body, PrimOp::TupleGet(1), &[oout[1]], f_int())?;
    b.set_region_results(body, &[ans])?;
    b.set_entry(fnest);
    let m_nest = b.finish();
    let fl_nest = FuelLimits::new().with_limit(fnest, 3);
    for po in [false, true] {
        assert_eq!(
            run_jit_with_port(&m_nest, atoms, &fl_nest, po, &[OwnedWord::int(5)])?.0,
            exh
        );
    }

    // 2. Non-tail recursive call with live local heap tuple + post-call trap guard (`n == 5 => 1/0`):
    //    if post-call code ran after exhaustion, it would return `#divByZero` instead of `#fuelExhausted`!
    let mut b2 = ModuleBuilder::new();
    let (fnt, nbody, nps) =
        b2.begin_function(interner.intern("nontail_guard"), &p1(f_int()), true, sp())?;
    let c0 = emit_i64(&mut b2, nbody, 0)?;
    let le0 = ep(&mut b2, nbody, PrimOp::Le, &[nps[0], c0], f_bool())?;
    let (bdone, _) = b2.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
    let c1 = emit_i64(&mut b2, bdone, 1)?;
    b2.set_region_results(bdone, &[c1])?;
    let (brec, rps) = b2.create_region(RegionKind::GammaBranch, &p1(f_int()))?;
    let c9 = emit_i64(&mut b2, brec, 9)?;
    let local_tup = ep(&mut b2, brec, PrimOp::TupleMake, &[rps[0], c9], f_tup2())?;
    let one = emit_i64(&mut b2, brec, 1)?;
    let dec = ep(&mut b2, brec, PrimOp::Sub, &[rps[0], one], f_int())?;
    let (_, rcall) = b2.emit_apply(brec, ApplyTarget::Direct(fnt), &[dec], &[f_int()], sp())?;
    let c5 = emit_i64(&mut b2, brec, 5)?;
    let eq5 = ep(&mut b2, brec, PrimOp::Eq, &[rps[0], c5], f_bool())?;
    let (b_ok, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let z_ok = emit_i64(&mut b2, b_ok, 0)?;
    b2.set_region_results(b_ok, &[z_ok])?;
    let (b_trap, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (t_one, t_zero) = (emit_i64(&mut b2, b_trap, 1)?, emit_i64(&mut b2, b_trap, 0)?);
    let div0 = ep(&mut b2, b_trap, PrimOp::Div, &[t_one, t_zero], f_unk())?;
    b2.set_region_results(b_trap, &[div0])?;
    let (_, post_g) = b2.emit_gamma(brec, eq5, &[], &[b_ok, b_trap], &[f_unk()], sp())?;
    let t1 = ep(&mut b2, brec, PrimOp::TupleGet(1), &[local_tup], f_int())?;
    let s0 = ep(&mut b2, brec, PrimOp::Add, &[rcall[0], t1], f_int())?;
    let sum = ep(&mut b2, brec, PrimOp::Add, &[s0, post_g[0]], f_unk())?;
    b2.set_region_results(brec, &[sum])?;
    let (_, gout) = b2.emit_gamma(nbody, le0, &[nps[0]], &[brec, bdone], &[f_unk()], sp())?;
    b2.set_region_results(nbody, &[gout[0]])?;
    b2.set_entry(fnt);
    let m_nt = b2.finish();
    let fl_nt = FuelLimits::new().with_limit(fnt, 2);
    for po in [false, true] {
        // n=2 succeeds with result 1 + 2*9 = 19 and ZERO RC leaks.
        assert_eq!(
            run_jit_with_port(&m_nt, atoms, &fl_nt, po, &[OwnedWord::int(2)])?.0,
            "int:19"
        );
        // n=5 exhausts fuel -> returns `#fuelExhausted` (NOT `#divByZero`) and ZERO RC leaks!
        assert_eq!(
            run_jit_with_port(&m_nt, atoms, &fl_nt, po, &[OwnedWord::int(5)])?.0,
            exh
        );
    }
    Ok(())
}

#[test]
fn u64_max_fuel_budget_is_lossless_and_never_trips_sentinel() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    let (m_mut, f_ping, f_pong) = build_mutual_scc_module(&mut interner, None)?;
    let fl_max = FuelLimits::new()
        .with_limit(f_ping, u64::MAX)
        .with_limit(f_pong, u64::MAX);
    assert_eq!(fl_max.limit_of(f_ping), Some(u64::MAX));
    for po in [false, true] {
        assert_eq!(
            run_jit_with_port(&m_mut, atoms, &fl_max, po, &[OwnedWord::int(4)])?.0,
            "int:129"
        );
    }

    let (m_th, f_th) = build_two_thetas_and_port_module(&mut interner, None)?;
    let fl_th_max = FuelLimits::new().with_limit(f_th, u64::MAX);
    for po in [false, true] {
        assert_eq!(
            run_jit_with_port(&m_th, atoms, &fl_th_max, po, &[OwnedWord::int(4)])?,
            ("int:87".to_owned(), 1)
        );
    }

    // Exercise `cleanup::emit_drop_tail_borrowed_slots` + `scc::in_same_scc` cross-SCC `false`:
    // self-tail-recursive fueled function borrowing an RC array (`xs`), calling non-fueled `len_of`,
    // and tripping an inner `Theta` when `n == 1` (`live_objects() == 0`).
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (f_helper, hbody, hps) = b.begin_function(
        interner.intern("len_of"),
        &[ParamSpec::new(f_arr.clone())],
        true,
        sp(),
    )?;
    let hlen = ep(&mut b, hbody, PrimOp::ArrayLen, &[hps[0]], f_int())?;
    b.set_region_results(hbody, &[hlen])?;

    let (f_walk, wbody, wps) = b.begin_function(
        interner.intern("walk_borrowed_tail"),
        &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, l_outs) = b.emit_apply(
        wbody,
        ApplyTarget::Direct(f_helper),
        &[wps[0]],
        &[f_int()],
        sp(),
    )?;
    let c0 = emit_i64(&mut b, wbody, 0)?;
    let le0 = ep(&mut b, wbody, PrimOp::Le, &[wps[1], c0], f_bool())?;
    let (bdone, d_ps) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
    )?;
    b.set_region_results(bdone, &[d_ps[2]])?;

    let (bstep, s_ps) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(f_arr.clone()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let c1_s = emit_i64(&mut b, bstep, 1)?;
    let is1 = ep(&mut b, bstep, PrimOp::Eq, &[s_ps[1], c1_s], f_bool())?;
    let (btail, tp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int())],
    )?;
    let c1_t = emit_i64(&mut b, btail, 1)?;
    let nm1 = ep(&mut b, btail, PrimOp::Sub, &[tp[1], c1_t], f_int())?;
    let fresh_arr = ep(&mut b, btail, PrimOp::ArrayMake, &[nm1], f_arr.clone())?;
    let (_, trec) = b.emit_apply(
        btail,
        ApplyTarget::Direct(f_walk),
        &[fresh_arr, nm1],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(btail, &[trec[0]])?;

    let (bth, bp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int())],
    )?;
    let (tbody, tbp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let c1_b = emit_i64(&mut b, tbody, 1)?;
    let nxt = ep(&mut b, tbody, PrimOp::Add, &[tbp[0], c1_b], f_int())?;
    let c99 = emit_i64(&mut b, tbody, 99)?;
    let cont = ep(&mut b, tbody, PrimOp::Lt, &[nxt, c99], f_bool())?;
    b.set_region_results(tbody, &[cont, nxt])?;
    let (_, th_o) = b.emit_theta(bth, tbody, &[bp[1]], &[f_int()], sp())?;
    b.set_region_results(bth, &[th_o[0]])?;

    let (_, g_in) = b.emit_gamma(
        bstep,
        is1,
        &[s_ps[0], s_ps[1]],
        &[btail, bth],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(bstep, &[g_in[0]])?;
    let (_, g_out) = b.emit_gamma(
        wbody,
        le0,
        &[wps[0], wps[1], l_outs[0]],
        &[bstep, bdone],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(wbody, &[g_out[0]])?;
    // Actually use `f_walk` with a 0-arg `main` so `run_jit_with_port` builds an RC array cleanly.
    let (f_main, mbody, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    let a0 = emit_i64(&mut b, mbody, 7)?;
    let init_arr = ep(&mut b, mbody, PrimOp::ArrayMake, &[a0], f_arr)?;
    let start_n = emit_i64(&mut b, mbody, 3)?;
    let (_, mout) = b.emit_apply(
        mbody,
        ApplyTarget::Direct(f_walk),
        &[init_arr, start_n],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(mbody, &[mout[0]])?;
    b.set_entry(f_main);
    let m_bt = b.finish();
    let fl_bt = FuelLimits::new().with_limit(f_walk, 4);
    let exh = format!("atom:{}", atoms.fuel_exhausted);
    assert_eq!(run_jit_with_port(&m_bt, atoms, &fl_bt, true, &[])?.0, exh);

    // `#1077` Defect 3: restituted intra-SCC fueled calls (both `static_mask != 0` and
    // propagated mask with `callee_untouched != caller_untouched`) MUST NOT leak on `#fuelExhausted`!
    assert_restituted_intra_scc_fuel_zero_leaks(&mut interner, atoms)?;
    assert_propagated_restitute_fuel_zero_leaks(&mut interner, atoms)?;
    Ok(())
}

fn assert_restituted_intra_scc_fuel_zero_leaks(
    interner: &mut Interner,
    atoms: AtomTable,
) -> Result<(), Box<dyn Error>> {
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_unk = EdgeFact::unknown();
    let oob_sym = interner.intern("outOfBounds");
    let fuel_sym = interner.intern("fuelExhausted");
    let f_oob = EdgeFact::typed(ZirType::Atom(Some(oob_sym)));
    let f_fuel = EdgeFact::typed(ZirType::Atom(Some(fuel_sym)));
    let mut b = ModuleBuilder::new();
    let (f_rec, rbody, rps) = b.begin_function(
        interner.intern("rec_rest_fuel"),
        &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let c0 = emit_i64(&mut b, rbody, 0)?;
    let lt0 = ep(&mut b, rbody, PrimOp::Lt, &[rps[1], c0], f_bool())?;

    // `n < 0`: mutate `xs` (`ArrayPush`) so `xs` has `OwnershipMode::Owned`.
    let (bneg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let pushed = ep(
        &mut b,
        bneg,
        PrimOp::ArrayPush,
        &[rps[0], rps[1]],
        f_arr.clone(),
    )?;
    b.set_region_results(bneg, &[pushed])?;

    // `n >= 0`: if `n == 0` return `#outOfBounds` (leaving `xs` untouched on `#outOfBounds`
    // AND `#fuelExhausted`), else recurse inside `ElseHandle(#outOfBounds -> xs)`!
    let (bnonneg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let c0_b = emit_i64(&mut b, bnonneg, 0)?;
    let eq0 = ep(&mut b, bnonneg, PrimOp::Eq, &[rps[1], c0_b], f_bool())?;
    let (bzero, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let oob_val = b
        .emit_const(bzero, ConstVal::Atom(oob_sym), f_oob.clone(), sp())?
        .1;
    b.set_region_results(bzero, &[oob_val])?;

    let (brec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let c1 = emit_i64(&mut b, eb, 1)?;
    let nm1 = ep(&mut b, eb, PrimOp::Sub, &[rps[1], c1], f_int())?;
    let (rec_apply_nid, rec_out) = b.emit_apply(
        eb,
        ApplyTarget::Direct(f_rec),
        &[rps[0], nm1],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    b.set_region_results(eb, &[rec_out[0]])?;

    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_oob)])?;
    b.set_region_results(eh, &[rps[0]])?;
    let arm = zed_zir::ElseArm {
        atom: oob_sym,
        handler: eh,
    };
    let (_, eout) = b.emit_else_handle(
        brec,
        eb,
        &[arm],
        None,
        &[],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    b.set_region_results(brec, &[eout[0]])?;

    let (_, g_in) = b.emit_gamma(
        bnonneg,
        eq0,
        &[],
        &[brec, bzero],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    b.set_region_results(bnonneg, &[g_in[0]])?;
    let (_, g_out) = b.emit_gamma(
        rbody,
        lt0,
        &[],
        &[bnonneg, bneg],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    b.set_region_results(rbody, &[g_out[0]])?;

    // Outer `main`: tests BOTH caught external restitution on `#fuelExhausted` (`arr_a`
    // returned by handler) AND direct uncaught call (`arr_b` dropped cleanly on early exit).
    let (f_main, mbody, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    let a0 = emit_i64(&mut b, mbody, 11)?;
    let a1 = emit_i64(&mut b, mbody, 22)?;
    let arr_a = ep(&mut b, mbody, PrimOp::ArrayMake, &[a0, a1], f_arr.clone())?;
    let n5 = emit_i64(&mut b, mbody, 5)?;
    let (meb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, mrec) = b.emit_apply(
        meb,
        ApplyTarget::Direct(f_rec),
        &[arr_a, n5],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    b.set_region_results(meb, &[mrec[0]])?;
    let (meh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_fuel)])?;
    let rec_len = ep(&mut b, meh, PrimOp::ArrayLen, &[arr_a], f_int())?;
    b.set_region_results(meh, &[rec_len])?;
    let fuel_arm = zed_zir::ElseArm {
        atom: fuel_sym,
        handler: meh,
    };
    let (_, m_caught) = b.emit_else_handle(
        mbody,
        meb,
        &[fuel_arm],
        None,
        &[],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    let arr_b = ep(&mut b, mbody, PrimOp::ArrayMake, &[a0, a1], f_arr)?;
    let (_, m_uncaught) = b.emit_apply(
        mbody,
        ApplyTarget::Direct(f_rec),
        &[arr_b, n5],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    let total = ep(
        &mut b,
        mbody,
        PrimOp::Add,
        &[m_caught[0], m_uncaught[0]],
        f_unk,
    )?;
    b.set_region_results(mbody, &[total])?;
    b.set_entry(f_main);

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    // Prove the INTRA-SCC recursive call (`rec_apply_nid`) genuinely triggered restitution (`static_mask != 0`)!
    assert!(
        rc.restituted_call(rec_apply_nid)
            .is_some_and(|s| s.slot_mask != 0)
            || !rc.callee_restitute().propagated_calls.is_empty(),
        "regression must genuinely trigger restituted intra-SCC fueled call"
    );

    let fl = FuelLimits::new().with_limit(f_rec, 2);
    let exh = format!("atom:{}", atoms.fuel_exhausted);
    for po in [false, true] {
        // `m_caught` recovers `2` (`arr_a.len`), `m_uncaught` exhausts -> `2 + #fuelExhausted == #fuelExhausted`;
        // `run_jit_with_port` strictly asserts `heap.live_objects() == 0`!
        assert_eq!(run_jit_with_port(&m, atoms, &fl, po, &[])?.0, exh);
    }
    Ok(())
}

fn assert_propagated_restitute_fuel_zero_leaks(
    interner: &mut Interner,
    atoms: AtomTable,
) -> Result<(), Box<dyn Error>> {
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_unk = EdgeFact::unknown();
    let oob_sym = interner.intern("outOfBounds");
    let fuel_sym = interner.intern("fuelExhausted");
    let f_oob = EdgeFact::typed(ZirType::Atom(Some(oob_sym)));
    let f_fuel = EdgeFact::typed(ZirType::Atom(Some(fuel_sym)));
    let mut b = ModuleBuilder::new();

    // Mutual SCC: `ping(xs, n)` <-> `pong(xs, n)`:
    // - `pong` leaves `xs` untouched on BOTH `#outOfBounds` (`n == 0`) AND `#fuelExhausted` (`n == 999`).
    // - `ping` leaves `xs` untouched ONLY on `#outOfBounds` (`n == 0`), while `n < 0` mutates `xs`
    //   (`ArrayPush`) AND returns `#fuelExhausted` -> `caller_untouched(#fuelExhausted) == 0`,
    //   `callee_untouched(#fuelExhausted) == 1`, AND `propagated_calls[(ping->pong, 0)] = 0`!
    let (f_ping, pbody, pps) = b.begin_function(
        interner.intern("ping_prop"),
        &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (f_pong, qbody, qps) = b.begin_function(
        interner.intern("pong_prop"),
        &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;

    let mk_atom_br =
        |b: &mut ModuleBuilder, sym, fact: &EdgeFact| -> Result<RegionId, Box<dyn Error>> {
            let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let v = b.emit_const(r, ConstVal::Atom(sym), fact.clone(), sp())?.1;
            b.set_region_results(r, &[v])?;
            Ok(r)
        };
    let finish_g = |b: &mut ModuleBuilder, r, cond, b0, b1| -> Result<(), Box<dyn Error>> {
        let (_, o) = b.emit_gamma(r, cond, &[], &[b0, b1], std::slice::from_ref(&f_unk), sp())?;
        b.set_region_results(r, &[o[0]])?;
        Ok(())
    };

    // `pong`: n==0 => #outOfBounds; else (n<0 => ArrayPush; else calls `ping(fresh, n-1)` & returns #fuelExhausted).
    let q0 = emit_i64(&mut b, qbody, 0)?;
    let qeq0 = ep(&mut b, qbody, PrimOp::Eq, &[qps[1], q0], f_bool())?;
    let qzero = mk_atom_br(&mut b, oob_sym, &f_oob)?;
    let (qnot0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let q0b = emit_i64(&mut b, qnot0, 0)?;
    let qlt0 = ep(&mut b, qnot0, PrimOp::Lt, &[qps[1], q0b], f_bool())?;
    let (qneg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let qpush = ep(
        &mut b,
        qneg,
        PrimOp::ArrayPush,
        &[qps[0], qps[1]],
        f_arr.clone(),
    )?;
    b.set_region_results(qneg, &[qpush])?;
    let (qrec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let q1 = emit_i64(&mut b, qrec, 1)?;
    let qnm1 = ep(&mut b, qrec, PrimOp::Sub, &[qps[1], q1], f_int())?;
    let qtmp = ep(&mut b, qrec, PrimOp::ArrayMake, &[q1], f_arr.clone())?;
    let _ = b.emit_apply(
        qrec,
        ApplyTarget::Direct(f_ping),
        &[qtmp, qnm1],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    let qfuel = b
        .emit_const(qrec, ConstVal::Atom(fuel_sym), f_fuel.clone(), sp())?
        .1;
    b.set_region_results(qrec, &[qfuel])?;
    finish_g(&mut b, qnot0, qlt0, qrec, qneg)?;
    finish_g(&mut b, qbody, qeq0, qnot0, qzero)?;

    // `ping`: n<0 => ArrayPush + AtomWrap(#fuelExhausted); n==0 => #outOfBounds; else pong(xs, n-1).
    let p0 = emit_i64(&mut b, pbody, 0)?;
    let plt0 = ep(&mut b, pbody, PrimOp::Lt, &[pps[1], p0], f_bool())?;
    let (pneg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let ppush = ep(
        &mut b,
        pneg,
        PrimOp::ArrayPush,
        &[pps[0], pps[1]],
        f_arr.clone(),
    )?;
    let plen = ep(&mut b, pneg, PrimOp::ArrayLen, &[ppush], f_int())?;
    let pbad = ep(&mut b, pneg, PrimOp::AtomWrap(fuel_sym), &[plen], f_fuel)?;
    b.set_region_results(pneg, &[pbad])?;
    let (pnn, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let p0b = emit_i64(&mut b, pnn, 0)?;
    let peq0 = ep(&mut b, pnn, PrimOp::Eq, &[pps[1], p0b], f_bool())?;
    let pzero = mk_atom_br(&mut b, oob_sym, &f_oob)?;
    let (prec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let p1 = emit_i64(&mut b, prec, 1)?;
    let pnm1 = ep(&mut b, prec, PrimOp::Sub, &[pps[1], p1], f_int())?;
    let (ping_call_nid, pcall) = b.emit_apply(
        prec,
        ApplyTarget::Direct(f_pong),
        &[pps[0], pnm1],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    b.set_region_results(prec, &[pcall[0]])?;
    finish_g(&mut b, pnn, peq0, prec, pzero)?;
    finish_g(&mut b, pbody, plt0, pnn, pneg)?;

    // Outer `main`: calls `ping_prop(arr, 5)` inside `ElseHandle(#outOfBounds -> arr)` (mask=1).
    let (f_main, mbody, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    let a0 = emit_i64(&mut b, mbody, 3)?;
    let arr = ep(&mut b, mbody, PrimOp::ArrayMake, &[a0], f_arr)?;
    let n5 = emit_i64(&mut b, mbody, 5)?;
    let (meb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, mcall) = b.emit_apply(
        meb,
        ApplyTarget::Direct(f_ping),
        &[arr, n5],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    b.set_region_results(meb, &[mcall[0]])?;
    let (meh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_oob)])?;
    let mlen = ep(&mut b, meh, PrimOp::ArrayLen, &[arr], f_int())?;
    b.set_region_results(meh, &[mlen])?;
    let arm = zed_zir::ElseArm {
        atom: oob_sym,
        handler: meh,
    };
    let (_, mout) = b.emit_else_handle(
        mbody,
        meb,
        &[arm],
        None,
        &[],
        std::slice::from_ref(&f_unk),
        sp(),
    )?;
    b.set_region_results(mbody, &[mout[0]])?;
    b.set_entry(f_main);

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    assert!(
        rc.callee_restitute()
            .propagated_calls
            .contains_key(&(ping_call_nid, 0)),
        "regression must genuinely trigger propagated_calls[(ping->pong, 0)]"
    );
    let exh = format!("atom:{}", atoms.fuel_exhausted);
    for limit in [1u64, 2u64] {
        let fl = FuelLimits::new().with_limit(f_ping, limit);
        for po in [false, true] {
            // `pong_rest` trips with mask=1 & skips dropping `arr`; `ping_rest`'s `emit_prop_restitute_drops`
            // drops `arr` conditionally (`live_objects() == 0`) before returning `#fuelExhausted`!
            assert_eq!(run_jit_with_port(&m, atoms, &fl, po, &[])?.0, exh);
        }
    }
    Ok(())
}
