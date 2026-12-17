//! Slice C2 (`crates/zed-codegen/src/{ssa_*,jit_*}.rs`) coverage closure suite D:
//! targets the remaining uncovered paths in `ssa_entry`, `ssa_lower_par_bool_inline`,
//! `ssa_type_test`, `ssa_range_opt`, `ssa_memo`, `ssa_fast_loop_stack`,
//! `ssa_fast_loop_stack_escape`, `ssa_fast_loop_opt_emit`, `ssa_fast_loop_2d_plan`,
//! `ssa_fast_loop_2d_skew`, `ssa_fast_loop_2d_inner`, and `ssa_fast_loop_2d_skew_step`.

use std::error::Error;

use zed_codegen::strategy::TargetSpec;
use zed_codegen::{AtomTable, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder, ParBoolOp,
    ParamSpec, PrimOp, RegionId, RegionKind, TypeTestCarrier, TypeTestSpec, ValueId, ZirType,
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
fn cov_d_par_bool_word_type_test_entry_memo_range_zir() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_speed(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let arr_i64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let atom_ok = interner.intern("ok");

    // 1. Zero-result function (ssa_entry.rs lines 473-474)
    let s_zero = interner.intern("zero_res");
    let (_, r_zero, _) = add_fn(&mut b, s_zero, &[], sp)?;
    b.set_region_results(r_zero, &[])?;

    // 2. ParBool fueled short-circuit with boxed Word `other` (ssa_lower_par_bool_inline.rs 143-149)
    let s_pb = interner.intern("par_bool_fueled_word");
    let (fid_pb, r_pb, p_pb) = add_fn(
        &mut b,
        s_pb,
        &[ParamSpec::new(unk()), ParamSpec::new(unk())],
        sp,
    )?;
    let (l0, lp0) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(l0, &[lp0[0]])?;
    let (r0, rp0) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(r0, &[rp0[0]])?;
    let (_, pb_and) = b.emit_par_bool(
        r_pb,
        ParBoolOp::And,
        false,
        &[p_pb[0]],
        &[l0, r0],
        unk(),
        sp,
    )?;
    let (l1, lp1) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(l1, &[lp1[0]])?;
    let (r1, rp1) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(r1, &[rp1[0]])?;
    let (_, pb_or) =
        b.emit_par_bool(r_pb, ParBoolOp::Or, false, &[p_pb[1]], &[l1, r1], unk(), sp)?;
    let (_, pair) = b.emit_prim(r_pb, PrimOp::TupleMake, &[pb_and, pb_or], unk(), sp)?;
    b.set_region_results(r_pb, &[pair])?;

    // 3. TypeTest on SsaVal::Atom (ssa_type_test.rs lines 72-75)
    let s_tt = interner.intern("tt_atom");
    let (_, r_tt, _) = add_fn(&mut b, s_tt, &[], sp)?;
    let (_, atom_v) = b.emit_const(
        r_tt,
        ConstVal::Atom(atom_ok),
        EdgeFact::typed(ZirType::Atom(Some(atom_ok))),
        sp,
    )?;
    let spec_bytes = TypeTestSpec::carrier(TypeTestCarrier::AnyAtom, false).encode();
    let (_, spec_v) = b.emit_const(
        r_tt,
        ConstVal::Bytes(spec_bytes),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, tt_res) = b.emit_prim(r_tt, PrimOp::RangeContains, &[spec_v, atom_v], bool_f(), sp)?;
    b.set_region_results(r_tt, &[tt_res])?;

    // 4. Range-opt algebraic identities & bit idioms in raw ZIR (x+0, 0+x, x-x, x&x, x|x, mod 9, blsr, blsi)
    let s_rng = interner.intern("rng_id");
    let (_, r_rng, p_rng) = add_fn(&mut b, s_rng, &[ParamSpec::new(int_f())], sp)?;
    let rx = p_rng[0];
    let (_, z0) = b.emit_const(r_rng, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, c1) = b.emit_const(r_rng, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, c9) = b.emit_const(r_rng, ConstVal::Int(Int::from(9_i64)), int_f(), sp)?;
    let (_, t1) = b.emit_prim(r_rng, PrimOp::Add, &[rx, z0], int_f(), sp)?;
    let (_, t2) = b.emit_prim(r_rng, PrimOp::Add, &[z0, t1], int_f(), sp)?;
    let (_, t3) = b.emit_prim(r_rng, PrimOp::Sub, &[t2, t2], int_f(), sp)?;
    let (_, t4) = b.emit_prim(r_rng, PrimOp::BitAnd, &[t2, t2], int_f(), sp)?;
    let (_, t5) = b.emit_prim(r_rng, PrimOp::BitOr, &[t4, t4], int_f(), sp)?;
    let (_, xm1) = b.emit_prim(r_rng, PrimOp::Sub, &[rx, c1], int_f(), sp)?;
    let (_, blsr) = b.emit_prim(r_rng, PrimOp::BitAnd, &[rx, xm1], int_f(), sp)?;
    let (_, negx) = b.emit_prim(r_rng, PrimOp::Neg, &[rx], int_f(), sp)?;
    let (_, blsi) = b.emit_prim(r_rng, PrimOp::BitAnd, &[rx, negx], int_f(), sp)?;
    let (_, rem9) = b.emit_prim(r_rng, PrimOp::Mod, &[rx, c9], int_f(), sp)?;
    let (_, s1) = b.emit_prim(r_rng, PrimOp::Add, &[t3, t5], int_f(), sp)?;
    let (_, s2) = b.emit_prim(r_rng, PrimOp::Add, &[blsr, blsi], int_f(), sp)?;
    let (_, s3) = b.emit_prim(r_rng, PrimOp::Add, &[s1, s2], int_f(), sp)?;
    let (_, sum) = b.emit_prim(r_rng, PrimOp::Add, &[s3, rem9], int_f(), sp)?;
    b.set_region_results(r_rng, &[sum])?;

    // 5. Memoized function with an Owned parameter via ArrayPush (ssa_memo.rs lines 282-287)
    let s_memo = interner.intern("memo_owned");
    let (fid_memo, r_memo, p_memo) =
        add_fn(&mut b, s_memo, &[ParamSpec::new(arr_i64.clone())], sp)?;
    let (_, mc1) = b.emit_const(r_memo, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, pushed) = b.emit_prim(r_memo, PrimOp::ArrayPush, &[p_memo[0], mc1], arr_i64, sp)?;
    let (_, mlen) = b.emit_prim(r_memo, PrimOp::ArrayLen, &[pushed], int_f(), sp)?;
    b.set_region_results(r_memo, &[mlen])?;

    let mut m = b.finish();
    m.memoized_funcs.push(fid_memo);
    let rc = plan_module_rc(&m)?;
    let mut base_fuel = FuelLimits::default();
    base_fuel.insert(fid_pb, 100);
    let scc_plan = FuelSccPlan::build(&m, &base_fuel);
    let fuel = base_fuel.with_scc_plan(&scc_plan);
    let jit = JitModule::compile_for_target(&m, &rc, cfg, Some(&fuel), &TargetSpec::default())?;

    let mut ctx = RtContext::new(64);
    #[expect(unsafe_code, reason = "calling compiled coverage closure functions")]
    {
        // SAFETY: JIT code and heap words are valid in this test context.
        let _ = unsafe { jit.call_by_name(s_zero, &mut ctx, &[]) }?;
        let p =
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_pb, &mut ctx, &[Word::bool(true), Word::bool(false)]) }?;
        // SAFETY: JIT code and heap words are valid in this test context.
        let _ = unsafe { ctx.heap.dec_rc(p) };
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_tt, &mut ctx, &[]) }?,
            Word::bool(true)
        );
        // SAFETY: JIT code and heap words are valid in this test context.
        let rv = unsafe { jit.call_by_name(s_rng, &mut ctx, &[Word::int(7)]) }?;
        assert!(rv.as_int().is_some());
        let a1 = ctx.heap.alloc_flat_i64(&[10, 20], 4)?;
        let a2 = ctx.heap.alloc_flat_i64(&[10, 20], 4)?;
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_memo, &mut ctx, &[a1]) }?,
            Word::int(3)
        );
        assert_eq!(
            // SAFETY: JIT code and heap words are valid in this test context.
            unsafe { jit.call_by_name(s_memo, &mut ctx, &[a2]) }?,
            Word::int(3)
        );
    }
    Ok(())
}

#[test]
fn cov_d_2d_guarded_and_skew_carried_and_stack_f64() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_speed(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let arr_i64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let oob_sym = interner.intern("outOfBounds");

    // 1. 1D stack-promoted inclusive FlatF64 loop
    let s_f64 = interner.intern("loop_f64_incl");
    let (_, r_f64, p_f64) = add_fn(
        &mut b,
        s_f64,
        &[ParamSpec::new(int_f()), ParamSpec::new(arr_f64.clone())],
        sp,
    )?;
    let (_, z_i) = b.emit_const(r_f64, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, z_f) = b.emit_const(r_f64, ConstVal::F64(CanonF64::new(0.0)), f64_f(), sp)?;
    let (_, empty_f) = b.emit_prim(r_f64, PrimOp::ArrayMake, &[], arr_f64.clone(), sp)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(arr_f64.clone()),
            ParamSpec::new(f64_f()),
            ParamSpec::new(arr_f64.clone()),
            ParamSpec::new(int_f()),
        ],
    )?;
    let (_, one_i) = b.emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, v_f) = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[3], tp[0]], f64_f(), sp)?;
    let (_, next_acc) = b.emit_prim(tb, PrimOp::Add, &[tp[2], v_f], f64_f(), sp)?;
    let (_, pushed) = b.emit_prim(
        tb,
        PrimOp::ArrayPush,
        &[tp[1], next_acc],
        arr_f64.clone(),
        sp,
    )?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one_i], int_f(), sp)?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Le, &[next_i, tp[4]], bool_f(), sp)?;
    b.set_region_results(tb, &[cond, next_i, pushed, next_acc, tp[3], tp[4]])?;
    let (_, touts) = b.emit_theta(
        r_f64,
        tb,
        &[z_i, empty_f, z_f, p_f64[1], p_f64[0]],
        &[int_f(), arr_f64.clone(), f64_f(), arr_f64.clone(), int_f()],
        sp,
    )?;
    let (_, len_f) = b.emit_prim(r_f64, PrimOp::ArrayLen, &[touts[1]], int_f(), sp)?;
    b.set_region_results(r_f64, &[len_f])?;

    // 2. 2D guarded inner Theta + 2D skew with carried_is_push_elem == false + ElseHandle
    let s_2d = interner.intern("loop_2d_guarded_skew");
    let (_, r_2d, p_2d) = add_fn(
        &mut b,
        s_2d,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(bool_f()),
            ParamSpec::new(arr_i64.clone()),
        ],
        sp,
    )?;
    let (_, z0) = b.emit_const(r_2d, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (outer_b, op) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(arr_i64.clone()),
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(bool_f()),
        ],
    )?;
    let (_, o_z0) = b.emit_const(outer_b, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, o_one) = b.emit_const(outer_b, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, o_empty) = b.emit_prim(outer_b, PrimOp::ArrayMake, &[], arr_i64.clone(), sp)?;

    let g_params = [
        ParamSpec::new(arr_i64.clone()),
        ParamSpec::new(int_f()),
        ParamSpec::new(arr_i64.clone()),
        ParamSpec::new(int_f()),
    ];
    let (g_false, gfp) = b.create_region(RegionKind::GammaBranch, &g_params)?;
    b.set_region_results(g_false, &[gfp[0]])?;

    let (g_true, gtp) = b.create_region(RegionKind::GammaBranch, &g_params)?;
    let (inner_b, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(arr_i64.clone()),
            ParamSpec::new(int_f()),
            ParamSpec::new(arr_i64.clone()),
            ParamSpec::new(int_f()),
        ],
    )?;
    let (_, in_one) = b.emit_const(inner_b, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let eh_params = [ParamSpec::new(arr_i64.clone()), ParamSpec::new(int_f())];
    let (eh_body, ebp) = b.create_region(RegionKind::ElseBody, &eh_params)?;
    let (_, eh_get) = b.emit_prim(eh_body, PrimOp::ArrayGet, &[ebp[0], ebp[1]], int_f(), sp)?;
    b.set_region_results(eh_body, &[eh_get])?;
    let eh_arm_params = [
        ParamSpec::new(unk()),
        ParamSpec::new(arr_i64.clone()),
        ParamSpec::new(int_f()),
    ];
    let (eh_arm, _) = b.create_region(RegionKind::ElseHandler, &eh_arm_params)?;
    let (_, eh_fb) = b.emit_const(eh_arm, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    b.set_region_results(eh_arm, &[eh_fb])?;
    let (_, cur_vs) = b.emit_else_handle(
        inner_b,
        eh_body,
        &[ElseArm {
            atom: oob_sym,
            handler: eh_arm,
        }],
        None,
        &[ip[3], ip[0]],
        &[int_f()],
        sp,
    )?;
    let (_, j_plus1) = b.emit_prim(inner_b, PrimOp::Add, &[ip[0], in_one], int_f(), sp)?;
    let (_, next_v) = b.emit_prim(inner_b, PrimOp::ArrayGet, &[ip[3], j_plus1], int_f(), sp)?;
    let (_, elem) = b.emit_prim(inner_b, PrimOp::Add, &[cur_vs[0], next_v], int_f(), sp)?;
    let (_, next_acc2) = b.emit_prim(inner_b, PrimOp::Add, &[elem, ip[2]], int_f(), sp)?;
    let (_, pushed2) = b.emit_prim(
        inner_b,
        PrimOp::ArrayPush,
        &[ip[1], elem],
        arr_i64.clone(),
        sp,
    )?;
    let (_, in_cond) = b.emit_prim(inner_b, PrimOp::Lt, &[j_plus1, ip[4]], bool_f(), sp)?;
    b.set_region_results(
        inner_b,
        &[in_cond, j_plus1, pushed2, next_acc2, ip[3], ip[4]],
    )?;
    let (_, in_outs) = b.emit_theta(
        g_true,
        inner_b,
        &[gtp[3], gtp[2], gtp[3], gtp[0], gtp[1]],
        &[int_f(), arr_i64.clone(), int_f(), arr_i64.clone(), int_f()],
        sp,
    )?;
    b.set_region_results(g_true, &[in_outs[1]])?;

    let (_, g_outs) = b.emit_gamma(
        outer_b,
        op[4],
        &[op[1], op[3], o_empty, o_z0],
        &[g_false, g_true],
        std::slice::from_ref(&arr_i64),
        sp,
    )?;
    let (_, o_next_i) = b.emit_prim(outer_b, PrimOp::Add, &[op[0], o_one], int_f(), sp)?;
    let (_, o_cond) = b.emit_prim(outer_b, PrimOp::Lt, &[o_next_i, op[2]], bool_f(), sp)?;
    b.set_region_results(outer_b, &[o_cond, o_next_i, g_outs[0], op[2], op[3], op[4]])?;
    let (_, o_outs) = b.emit_theta(
        r_2d,
        outer_b,
        &[z0, p_2d[3], p_2d[0], p_2d[1], p_2d[2]],
        &[int_f(), arr_i64.clone(), int_f(), int_f(), bool_f()],
        sp,
    )?;
    let (_, out_len) = b.emit_prim(r_2d, PrimOp::ArrayLen, &[o_outs[1]], int_f(), sp)?;
    b.set_region_results(r_2d, &[out_len])?;

    // 3. Stack-escape Gamma (ssa_fast_loop_stack_escape.rs 351-360)
    let s_esc = interner.intern("stack_esc_gamma");
    let (_, r_esc, p_esc) = add_fn(&mut b, s_esc, &[ParamSpec::new(bool_f())], sp)?;
    let (_, arr_a) = b.emit_prim(r_esc, PrimOp::ArrayMake, &[], arr_i64.clone(), sp)?;
    let (_, arr_b) = b.emit_prim(r_esc, PrimOp::ArrayMake, &[], arr_i64.clone(), sp)?;
    let gp = [
        ParamSpec::new(arr_i64.clone()),
        ParamSpec::new(arr_i64.clone()),
    ];
    let (gf, gf_p) = b.create_region(RegionKind::GammaBranch, &gp)?;
    b.set_region_results(gf, &[gf_p[0]])?;
    let (gt, gt_p) = b.create_region(RegionKind::GammaBranch, &gp)?;
    b.set_region_results(gt, &[gt_p[1]])?;
    let (_, chosen) = b.emit_gamma(r_esc, p_esc[0], &[arr_a, arr_b], &[gf, gt], &[arr_i64], sp)?;
    let (_, ch_len) = b.emit_prim(r_esc, PrimOp::ArrayLen, &[chosen[0]], int_f(), sp)?;
    b.set_region_results(r_esc, &[ch_len])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;
    let mut ctx = RtContext::new(64);
    #[expect(unsafe_code, reason = "calling compiled 2D/stack-escape functions")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let r = unsafe { jit.call_by_name(s_esc, &mut ctx, &[Word::bool(true)]) }?;
    assert_eq!(r, Word::int(0));
    Ok(())
}
