//! Slice C2 (`crates/zed-codegen/src/{ssa_*,jit_*}.rs`) coverage closure suite C:
//! closes `ssa_ports`, `ssa_memo`, `ssa_lower_par_bool_inline`, `ssa_lower_par_bool`,
//! `ssa_type_test`, `ssa_lower_fuel`, `ssa_range_opt`, `ssa_theta_fast_loop`,
//! `ssa_fast_loop_opt_emit`, and `ssa_entry`.

use std::error::Error;

use zed_codegen::strategy::TargetSpec;
use zed_codegen::{AtomTable, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParBoolOp, ParamSpec,
    PortOp, PrimOp, RegionId, RegionKind, TypeTestCarrier, TypeTestSpec, ValueId, ZirType,
    plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn unk() -> EdgeFact {
    EdgeFact::unknown()
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(-1_000_000_000_i64),
        Int::from(2_000_000_000_i64),
    )))
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn arr_f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn cfg_speed(interner: &mut Interner) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(interner),
    }
}

fn add_fn(
    b: &mut ModuleBuilder,
    sym: SymId,
    params: &[ParamSpec],
    sp: Span,
) -> Result<(FuncId, RegionId, Vec<ValueId>), Box<dyn Error>> {
    let (reg, p) = b.create_region(RegionKind::Function, params)?;
    let fid = b.add_function(sym, reg, true, sp)?;
    Ok((fid, reg, p))
}

#[test]
fn ports_read_push_memo_edges_and_unboxed_atom_type_test() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_speed(&mut interner);
    let sp = Span::synthetic();

    // 1. PortOp::Read on clock_port & PortOp::Push on log_port
    {
        let mut b = ModuleBuilder::new();
        let clock_p = SymId(cfg.atoms.clock_port);
        let log_p = SymId(cfg.atoms.log_port);
        let st_c = EdgeFact::typed(ZirType::State(clock_p));
        let st_l = EdgeFact::typed(ZirType::State(log_p));

        let s_rd = interner.intern("port_rd_clock");
        let (_, r1, p1) = add_fn(&mut b, s_rd, &[ParamSpec::new(st_c.clone())], sp)?;
        let (_, o1) = b.emit_port_call(r1, clock_p, PortOp::Read, &[p1[0]], &[unk(), st_c], sp)?;
        b.set_region_results(r1, &[o1[0]])?;

        let s_wr = interner.intern("port_push_log");
        let (_, r2, p2) = add_fn(
            &mut b,
            s_wr,
            &[ParamSpec::new(st_l.clone()), ParamSpec::new(unk())],
            sp,
        )?;
        let (_, o2) = b.emit_port_call(r2, log_p, PortOp::Push, &p2, &[st_l], sp)?;
        b.set_region_results(r2, &[o2[0]])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let _jit = JitModule::compile(&m, &rc, cfg)?;
    }

    // 2. Unsupported PortOp::Read and PortOp::Push target port errors
    for op in [PortOp::Read, PortOp::Push] {
        let mut b = ModuleBuilder::new();
        let bad_p = SymId(998);
        let st_b = EdgeFact::typed(ZirType::State(bad_p));
        let sym = interner.intern("bad_rw_port");
        let params = if op == PortOp::Push {
            vec![ParamSpec::new(st_b.clone()), ParamSpec::new(unk())]
        } else {
            vec![ParamSpec::new(st_b.clone())]
        };
        let (_, reg, pv) = add_fn(&mut b, sym, &params, sp)?;
        let out_fs = if op == PortOp::Push {
            vec![st_b]
        } else {
            vec![unk(), st_b]
        };
        let (_, outs) = b.emit_port_call(reg, bad_p, op, &pv, &out_fs, sp)?;
        b.set_region_results(reg, &[outs[0]])?;
        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        assert!(JitModule::compile(&m, &rc, cfg).is_err());
    }

    // 3. Memoized 0-arg function + memoized function with heap Array param (cache-hit dec_rc)
    //    + unboxed Atom TypeTest (SsaVal::Atom) + 0-arg entry
    let mut b = ModuleBuilder::new();
    let s_m0 = interner.intern("memo_zero");
    let (f_m0, r_m0, _) = add_fn(&mut b, s_m0, &[], sp)?;
    let (_, c42) = b.emit_const(r_m0, ConstVal::Int(Int::from(42_i64)), int_f(), sp)?;
    b.set_region_results(r_m0, &[c42])?;

    let s_ma = interner.intern("memo_arr");
    let (f_ma, r_ma, pa) = add_fn(&mut b, s_ma, &[ParamSpec::new(unk())], sp)?;
    let (_, alen) = b.emit_prim(r_ma, PrimOp::ArrayLen, &[pa[0]], int_f(), sp)?;
    b.set_region_results(r_ma, &[alen])?;

    let s_att = interner.intern("atom_tt");
    let (_, r_att, pat) = add_fn(
        &mut b,
        s_att,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
        sp,
    )?;
    let spec_any_atom = TypeTestSpec::carrier(TypeTestCarrier::AnyAtom, false).encode();
    let (_, sv1) = b.emit_const(
        r_att,
        ConstVal::Bytes(spec_any_atom),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, r_a1) = b.emit_prim(r_att, PrimOp::RangeContains, &[sv1, pat[0]], bool_f(), sp)?;
    b.set_region_results(r_att, &[r_a1])?;

    let mut m = b.finish();
    m.memoized_funcs.push(f_m0);
    m.memoized_funcs.push(f_ma);
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;

    let mut ctx = RtContext::new(64);
    #[expect(
        unsafe_code,
        reason = "calling compiled memo and atom TypeTest functions"
    )]
    {
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_m0, &mut ctx, &[]) }?,
            Word::int(42)
        );
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_m0, &mut ctx, &[]) }?,
            Word::int(42)
        );
        let arr = ctx.heap.alloc_flat_i64(&[1, 2, 3], 4)?;
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_ma, &mut ctx, &[arr]) }?,
            Word::int(3)
        );
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_ma, &mut ctx, &[arr]) }?,
            Word::int(3)
        );
        // SAFETY: JIT code and heap words are valid in this test context.
        let _ = unsafe { ctx.heap.dec_rc(arr) };
        let sym_ok = interner.intern("ok");
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_att, &mut ctx, &[Word::atom(sym_ok.0)]) }?,
            Word::bool(true)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn par_bool_boxed_full_scan_and_captured_env_thunks() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_speed(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    // 1. Full-scan ParBool with boxed (EdgeFact::unknown) branch results -> covers SsaVal::Word arm
    let s_fs = interner.intern("pb_full_scan_boxed");
    let (_, r_fs, p_fs) = add_fn(&mut b, s_fs, &[ParamSpec::new(unk())], sp)?;
    let (b0, bp0) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(b0, &[bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(b1, &[bp1[0]])?;
    let (_, res_and) =
        b.emit_par_bool(r_fs, ParBoolOp::And, true, &[p_fs[0]], &[b0, b1], unk(), sp)?;

    let (b2, bp2) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(b2, &[bp2[0]])?;
    let (b3, bp3) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(b3, &[bp3[0]])?;
    let (_, res_or) =
        b.emit_par_bool(r_fs, ParBoolOp::Or, true, &[res_and], &[b2, b3], unk(), sp)?;
    b.set_region_results(r_fs, &[res_or])?;

    // 2. Outlined ParBool with free-variable capture (env_values.push) and impure/unknown output
    let s_env = interner.intern("pb_outlined_env");
    let (_, r_env, p_env) = add_fn(
        &mut b,
        s_env,
        &[ParamSpec::new(int_f()), ParamSpec::new(unk())],
        sp,
    )?;
    let (e0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c0) = b.emit_prim(e0, PrimOp::Eq, &[p_env[0], p_env[1]], unk(), sp)?;
    b.set_region_results(e0, &[c0])?;
    let (e1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, c1) = b.emit_prim(e1, PrimOp::Ne, &[p_env[0], p_env[1]], unk(), sp)?;
    b.set_region_results(e1, &[c1])?;
    let (_, er) = b.emit_par_bool(r_env, ParBoolOp::Or, false, &[], &[e0, e1], unk(), sp)?;
    b.set_region_results(r_env, &[er])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;
    let mut ctx = RtContext::new(64);
    #[expect(unsafe_code, reason = "calling compiled ParBool JIT functions")]
    {
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_fs, &mut ctx, &[Word::bool(true)]) }?,
            Word::bool(true)
        );
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_fs, &mut ctx, &[Word::bool(false)]) }?,
            Word::bool(false)
        );
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_env, &mut ctx, &[Word::int(5), Word::int(5)]) }?,
            Word::bool(true)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn range_opt_all_bound_combinations_and_fueled_fast_theta_f64() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_speed(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    // 1. Range-opt fused comparisons covering (Gt,Le), (Lt,Ge), (Le,Gt), (Le,Ge), reversed, flipped, large base, div/mod 9
    let s_rng = interner.intern("range_opt_all");
    let (_, r_rng, p) = add_fn(&mut b, s_rng, &[ParamSpec::new(int_f())], sp)?;
    let x = p[0];
    let (_, c2) = b.emit_const(r_rng, ConstVal::Int(Int::from(2_i64)), int_f(), sp)?;
    let (_, c10) = b.emit_const(r_rng, ConstVal::Int(Int::from(10_i64)), int_f(), sp)?;
    let (_, c9) = b.emit_const(r_rng, ConstVal::Int(Int::from(9_i64)), int_f(), sp)?;
    let (_, c_hi0) = b.emit_const(
        r_rng,
        ConstVal::Int(Int::from(1_000_000_000_i64)),
        int_f(),
        sp,
    )?;
    let (_, c_hi1) = b.emit_const(
        r_rng,
        ConstVal::Int(Int::from(1_000_000_010_i64)),
        int_f(),
        sp,
    )?;

    // (x > 2) && (x <= 10)
    let (_, gt2) = b.emit_prim(r_rng, PrimOp::Gt, &[x, c2], bool_f(), sp)?;
    let (_, le10) = b.emit_prim(r_rng, PrimOp::Le, &[x, c10], bool_f(), sp)?;
    let (_, a1) = b.emit_prim(r_rng, PrimOp::And, &[gt2, le10], bool_f(), sp)?;
    // Reversed: (x <= 10) && (x >= 2)
    let (_, ge2) = b.emit_prim(r_rng, PrimOp::Ge, &[x, c2], bool_f(), sp)?;
    let (_, a2) = b.emit_prim(r_rng, PrimOp::And, &[le10, ge2], bool_f(), sp)?;
    // Flipped operand: (2 <= x) && (10 >= x)
    let (_, fl1) = b.emit_prim(r_rng, PrimOp::Le, &[c2, x], bool_f(), sp)?;
    let (_, fl2) = b.emit_prim(r_rng, PrimOp::Ge, &[c10, x], bool_f(), sp)?;
    let (_, a3) = b.emit_prim(r_rng, PrimOp::And, &[fl1, fl2], bool_f(), sp)?;
    // (x < 2) || (x >= 10)
    let (_, lt2) = b.emit_prim(r_rng, PrimOp::Lt, &[x, c2], bool_f(), sp)?;
    let (_, ge10) = b.emit_prim(r_rng, PrimOp::Ge, &[x, c10], bool_f(), sp)?;
    let (_, o1) = b.emit_prim(r_rng, PrimOp::Or, &[lt2, ge10], bool_f(), sp)?;
    // (x <= 2) || (x > 10)
    let (_, le2) = b.emit_prim(r_rng, PrimOp::Le, &[x, c2], bool_f(), sp)?;
    let (_, gt10) = b.emit_prim(r_rng, PrimOp::Gt, &[x, c10], bool_f(), sp)?;
    let (_, o2) = b.emit_prim(r_rng, PrimOp::Or, &[le2, gt10], bool_f(), sp)?;
    // (x <= 2) || (x >= 10)
    let (_, o3) = b.emit_prim(r_rng, PrimOp::Or, &[le2, ge10], bool_f(), sp)?;
    // Large base: (x >= 1_000_000_000) && (x <= 1_000_000_010)
    let (_, g_hi) = b.emit_prim(r_rng, PrimOp::Ge, &[x, c_hi0], bool_f(), sp)?;
    let (_, l_hi) = b.emit_prim(r_rng, PrimOp::Le, &[x, c_hi1], bool_f(), sp)?;
    let (_, a4) = b.emit_prim(r_rng, PrimOp::And, &[g_hi, l_hi], bool_f(), sp)?;
    // Strength-reduction mul by 9
    let (_, _m9) = b.emit_prim(r_rng, PrimOp::Mul, &[x, c9], int_f(), sp)?;
    let (_, t1) = b.emit_prim(r_rng, PrimOp::Or, &[a1, a2], bool_f(), sp)?;
    let (_, t2) = b.emit_prim(r_rng, PrimOp::Or, &[a3, o1], bool_f(), sp)?;
    let (_, t3) = b.emit_prim(r_rng, PrimOp::Or, &[o2, o3], bool_f(), sp)?;
    let (_, t4) = b.emit_prim(r_rng, PrimOp::Or, &[t1, t2], bool_f(), sp)?;
    let (_, t5) = b.emit_prim(r_rng, PrimOp::Or, &[t3, a4], bool_f(), sp)?;
    let (_, fin) = b.emit_prim(r_rng, PrimOp::Or, &[t4, t5], bool_f(), sp)?;
    b.set_region_results(r_rng, &[fin])?;

    // 2. Fueled fast Theta pushing F64 values (covers ssa_lower_fuel with_scc_plan,
    //    ssa_theta_fast_loop fueled branch, and ssa_fast_loop_opt_emit F64 paths!)
    let s_f64 = interner.intern("fueled_f64_loop");
    let (fid_f64, r_f64, pf) = add_fn(
        &mut b,
        s_f64,
        &[ParamSpec::new(arr_f64_f()), ParamSpec::new(int_f())],
        sp,
    )?;
    let (_, z0) = b.emit_const(r_f64, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, f0) = b.emit_const(r_f64, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(f64_f())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[pf[0], tp[0]], f64_f(), sp)?;
    let (_, acc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], elem], f64_f(), sp)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, pf[1]], bool_f(), sp)?;
    b.set_region_results(tb, &[cont, ni, acc])?;
    let (_, to) = b.emit_theta(r_f64, tb, &[z0, f0], &[int_f(), f64_f()], sp)?;
    b.set_region_results(r_f64, &[to[1]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let mut base_fuel = FuelLimits::default();
    base_fuel.insert(fid_f64, 100);
    let scc_plan = FuelSccPlan::build(&m, &base_fuel);
    let fuel = base_fuel.with_scc_plan(&scc_plan);
    let spec = TargetSpec::default();
    let jit = JitModule::compile_for_target(&m, &rc, cfg, Some(&fuel), &spec)?;

    let mut ctx = RtContext::new(64);
    let farr = ctx.heap.alloc_flat_f64(&[1.5, 2.5, 3.0, 4.0], 4)?;
    #[expect(unsafe_code, reason = "calling compiled range_opt and fueled f64 loop")]
    {
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_rng, &mut ctx, &[Word::int(5)]) }?,
            Word::bool(true)
        );
        // SAFETY: JIT code and heap words are valid in this test context.
        let sum = unsafe { jit.call_by_name(s_f64, &mut ctx, &[farr, Word::int(4)]) }?;
        assert_eq!(sum, Word::f64(11.0));
        // SAFETY: JIT code and heap words are valid in this test context.
        let _ = unsafe { ctx.heap.dec_rc(farr) };
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
