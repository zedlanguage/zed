//! Slice C2 (`crates/zed-codegen/src/{ssa_*,jit_*}.rs`) coverage closure suite E:
//! exercises both JIT (`JITModule`) and AOT (`ObjectModule`) generic instantiations
//! across unswitched self-tail flat-array loops, BCE slack, range idioms, TRMC frames,
//! fueled niched returns, empty byte blobs, unboxed atom/niched-ptr type tests, and
//! 1D/2D fast loops.

use std::error::Error;

use zed_codegen::strategy::TargetSpec;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel,
    emit_module_object, emit_module_object_with_fuel,
};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_rt::{RtContext, Word};
use zed_span::{SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    ParBoolOp, ParamSpec, PrimOp, RegionId, RegionKind, TypeTestCarrier, TypeTestSpec, ValueId,
    ZirType, plan_module_rc,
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

fn aot_cfg(interner: &mut Interner) -> AotConfig {
    AotConfig {
        atoms: AtomTable::from_interner(interner),
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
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
fn cov_e_zed_source_jit_and_aot_unswitch_bce_range_trmc_fuel() -> TestRes {
    let src = r#"
bump_i64(a: [int], i: int) -> [int] =
    if i >= 0 && i + 2 < a.len() {
        x = a[i] else #outOfBounds -> 0;
        y = a[i + 1] else #outOfBounds -> 0;
        a1 = a.set(i, x + y) else #outOfBounds -> a;
        a2 = a1.set(i + 1, y + 1) else #outOfBounds -> a1;
        bump_i64(a2, i + 1)
    } else { a };

bump_f64(a: [f64], i: int) -> [f64] =
    if i >= 0 && i < a.len() {
        x = a[i] else #outOfBounds -> 0.0;
        a1 = a.set(i, x + 1.0) else #outOfBounds -> a;
        bump_f64(a1, i + 1)
    } else { a };

range_idioms(x: int) -> int = {
    c1 = if x >= 1 && x < 10 { 1 } else { 0 };
    c2 = if x > 1 && x <= 10 { 1 } else { 0 };
    c3 = if x > 1 && x < 10 { 1 } else { 0 };
    c4 = if x < 1 || x > 10 { 1 } else { 0 };
    c5 = if x < 1 || x >= 10 { 1 } else { 0 };
    c6 = if x <= 1 || x > 10 { 1 } else { 0 };
    c7 = if x <= 1 || x >= 10 { 1 } else { 0 };
    c1 + c2 + c3 + c4 + c5 + c6 + c7
};

main() -> int = {
    a = bump_i64([1, 2, 3, 4, 5], 0);
    b = bump_f64([1.0, 2.0, 3.0], 0);
    v0 = a[0] else #outOfBounds -> 0;
    _f0 = b[0] else #outOfBounds -> 0.0;
    v0 + range_idioms(5)
};
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("cov_e.zed".to_owned(), src.to_owned())?;
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    assert!(!r.has_errors(), "resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors");
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;

    // Compile via BOTH JIT and AOT to cover both <M: Module> instantiations
    let jcfg = cfg_speed(&mut interner);
    let jm = JitModule::compile(&elab.module, &elab.rc_plan, jcfg)?;
    let acfg = aot_cfg(&mut interner);
    let _obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &acfg,
    )?;

    let mut ctx = RtContext::new(64);
    let s_main = interner.intern("main");
    #[expect(unsafe_code, reason = "calling compiled cov_e main")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let res = unsafe { jm.call_by_name(s_main, &mut ctx, &[]) }?;
    assert!(res.as_int().is_some());
    Ok(())
}

#[test]
fn cov_e_zir_jit_and_aot_entry_blob_type_test_par_bool_and_f64_loop() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let sym_a = interner.intern("alpha");
    let sym_b = interner.intern("beta");
    let sym_none = interner.intern("none");
    let arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));

    // 1. Empty byte blob (ssa_entry.rs lines 473-474)
    let s_blob = interner.intern("empty_blob");
    let (fid_blob, r_blob, _) = add_fn(&mut b, s_blob, &[], sp)?;
    b.set_entry(fid_blob);
    let (_, eb) = b.emit_const(
        r_blob,
        ConstVal::Bytes(vec![]),
        EdgeFact::typed(ZirType::Bytes),
        sp,
    )?;
    b.set_region_results(r_blob, &[eb])?;

    // 2. TypeTest on UnboxedAtom AND NichedPtr (ssa_type_test.rs lines 71-75)
    let _ = sym_b;
    let atom_union = EdgeFact::typed(ZirType::Atom(Some(sym_a)));
    let niched_arr = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Atom(Some(sym_none)),
        ZirType::Array(Box::new(ZirType::Int)),
    ]));
    let s_tt = interner.intern("tt_atom_and_niched");
    let (_, r_tt, p_tt) = add_fn(
        &mut b,
        s_tt,
        &[ParamSpec::new(atom_union), ParamSpec::new(niched_arr)],
        sp,
    )?;
    let spec_any_atom = TypeTestSpec::carrier(TypeTestCarrier::AnyAtom, false).encode();
    let (_, sv) = b.emit_const(
        r_tt,
        ConstVal::Bytes(spec_any_atom),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, r1) = b.emit_prim(r_tt, PrimOp::RangeContains, &[sv, p_tt[0]], bool_f(), sp)?;
    let (_, r2) = b.emit_prim(r_tt, PrimOp::RangeContains, &[sv, p_tt[1]], bool_f(), sp)?;
    let (_, sv_empty) = b.emit_const(
        r_tt,
        ConstVal::Bytes(vec![]),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, _r_eb) = b.emit_prim(
        r_tt,
        PrimOp::RangeContains,
        &[sv_empty, p_tt[0]],
        bool_f(),
        sp,
    )?;
    let (_, r_both) = b.emit_prim(r_tt, PrimOp::BitAnd, &[r1, r2], bool_f(), sp)?;
    b.set_region_results(r_tt, &[r_both])?;

    // 3. ParBool fueled short-circuit with Word `other` (both JIT and AOT!)
    let s_pb = interner.intern("pb_fueled_word_aot");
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
    let (r1b, rp1) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(unk())])?;
    b.set_region_results(r1b, &[rp1[0]])?;
    let (_, pb_or) = b.emit_par_bool(
        r_pb,
        ParBoolOp::Or,
        false,
        &[p_pb[1]],
        &[l1, r1b],
        unk(),
        sp,
    )?;
    let (_, pair) = b.emit_prim(r_pb, PrimOp::TupleMake, &[pb_and, pb_or], unk(), sp)?;
    b.set_region_results(r_pb, &[pair])?;

    // 4. 1D inclusive FlatF64 loop compiled for BOTH JIT and AOT
    let s_f64 = interner.intern("loop_f64_incl_aot");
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

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let mut base_fuel = FuelLimits::default();
    base_fuel.insert(fid_pb, 100);
    let scc_plan = FuelSccPlan::build(&m, &base_fuel);
    let fuel = base_fuel.with_scc_plan(&scc_plan);
    let spec = TargetSpec::default();
    let jcfg = cfg_speed(&mut interner);
    let jit = JitModule::compile_for_target(&m, &rc, jcfg, Some(&fuel), &spec)?;
    let acfg = aot_cfg(&mut interner);
    let _obj = emit_module_object_with_fuel(&m, &rc, None, Some(&interner), &acfg, &fuel)?;

    let mut ctx = RtContext::new(64);
    #[expect(unsafe_code, reason = "calling compiled cov_e ZIR functions")]
    {
        // SAFETY: JIT code and heap words are valid in this test context.
        let bw = unsafe { jit.call_by_name(s_blob, &mut ctx, &[]) }?;
        // SAFETY: JIT code and heap words are valid in this test context.
        let _ = unsafe { ctx.heap.dec_rc(bw) };
        // SAFETY: JIT code and heap words are valid in this test context.
        let tv = unsafe {
            jit.call_by_name(
                s_tt,
                &mut ctx,
                &[Word::atom(sym_a.0), Word::atom(sym_none.0)],
            )
        }?;
        assert!(tv.as_bool().is_some());
    }
    Ok(())
}

#[test]
fn cov_e_unswitched_self_tail_else_handle_get_and_set() -> TestRes {
    let nn_int = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0_i64), Int::from(1_000_000_i64)),
    ));
    for use_f64 in [false, true] {
        let mut it = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let arr_f = if use_f64 {
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
        } else {
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
        };
        let val_f = if use_f64 { f64_f() } else { nn_int.clone() };
        let oob = it.intern("outOfBounds");
        let (fid, r, p) = b.begin_function(
            it.intern("sift_unswitch"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(nn_int.clone()),
                ParamSpec::new(nn_int.clone()),
                ParamSpec::new(val_f.clone()),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        let (bound, val) = (p[2], p[3]);
        let (_, zero) = b.emit_const(r, ConstVal::Int(Int::from(0_i64)), nn_int.clone(), sp)?;
        let (_, one) = b.emit_const(r, ConstVal::Int(Int::from(1_i64)), nn_int.clone(), sp)?;
        let (_, two) = b.emit_const(r, ConstVal::Int(Int::from(2_i64)), nn_int.clone(), sp)?;
        let (_, lp_arr) = b.emit_load_param(r, 0, arr_f.clone(), sp)?;
        let (_, lp_idx) = b.emit_load_param(r, 1, nn_int.clone(), sp)?;
        let (_, mul) = b.emit_prim(r, PrimOp::Mul, &[lp_idx, two], nn_int.clone(), sp)?;
        let (_, ch) = b.emit_prim(r, PrimOp::Add, &[mul, one], nn_int.clone(), sp)?;
        let (_, c_cond) = b.emit_prim(r, PrimOp::Lt, &[ch, bound], bool_f(), sp)?;

        let g_ps = [
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(nn_int.clone()),
            ParamSpec::new(nn_int.clone()),
            ParamSpec::new(val_f.clone()),
        ];
        let (g0, gp0) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
        let (_, _) = b.emit_prim(g0, PrimOp::ArrayGet, &[gp0[0], zero], val_f.clone(), sp)?;
        b.set_region_results(g0, &[gp0[0]])?;

        let (g1, gp1) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
        let (_, mul1) = b.emit_prim(g1, PrimOp::Mul, &[gp1[1], two], nn_int.clone(), sp)?;
        let (_, ch1) = b.emit_prim(g1, PrimOp::Add, &[mul1, one], nn_int.clone(), sp)?;
        let (_, lt) = b.emit_prim(g1, PrimOp::Lt, &[ch1, gp1[2]], bool_f(), sp)?;
        let (ib0, ibp0) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(nn_int.clone()),
                ParamSpec::new(nn_int.clone()),
            ],
        )?;
        b.set_region_results(ib0, &[ibp0[0]])?;
        let (ib1, ibp1) = b.create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(nn_int.clone()),
                ParamSpec::new(nn_int.clone()),
            ],
        )?;
        b.set_region_results(ib1, &[ibp1[1]])?;
        let next_idx = b
            .emit_gamma(
                g1,
                lt,
                &[gp1[1], ch1],
                &[ib0, ib1],
                std::slice::from_ref(&nn_int),
                sp,
            )?
            .1[0];

        // ElseHandle-wrapped ArrayGet -> hits try_unswitched_get
        let (eb_g, ebp_g) = b.create_region(
            RegionKind::ElseBody,
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(nn_int.clone()),
                ParamSpec::new(val_f.clone()),
            ],
        )?;
        let (_, got) = b.emit_prim(
            eb_g,
            PrimOp::ArrayGet,
            &[ebp_g[0], ebp_g[1]],
            val_f.clone(),
            sp,
        )?;
        b.set_region_results(eb_g, &[got])?;
        let (eh_g, ehp_g) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(unk()),
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(nn_int.clone()),
                ParamSpec::new(val_f.clone()),
            ],
        )?;
        b.set_region_results(eh_g, &[ehp_g[3]])?;
        let (_, got_v) = b.emit_else_handle(
            g1,
            eb_g,
            &[ElseArm {
                atom: oob,
                handler: eh_g,
            }],
            None,
            &[gp1[0], next_idx, gp1[3]],
            std::slice::from_ref(&val_f),
            sp,
        )?;

        // ElseHandle-wrapped ArraySet -> hits try_unswitched_set
        let (eb_s, ebp_s) = b.create_region(
            RegionKind::ElseBody,
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(nn_int.clone()),
                ParamSpec::new(val_f.clone()),
            ],
        )?;
        let (_, aset) = b.emit_prim(
            eb_s,
            PrimOp::ArraySet,
            &[ebp_s[0], ebp_s[1], ebp_s[2]],
            arr_f.clone(),
            sp,
        )?;
        b.set_region_results(eb_s, &[aset])?;
        let (eh_s, ehp_s) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(unk()),
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(nn_int.clone()),
                ParamSpec::new(val_f.clone()),
            ],
        )?;
        b.set_region_results(eh_s, &[ehp_s[1]])?;
        let (_, set_v) = b.emit_else_handle(
            g1,
            eb_s,
            &[ElseArm {
                atom: oob,
                handler: eh_s,
            }],
            None,
            &[gp1[0], next_idx, got_v[0]],
            std::slice::from_ref(&arr_f),
            sp,
        )?;

        let (_, call_res) = b.emit_apply(
            g1,
            ApplyTarget::Direct(fid),
            &[set_v[0], next_idx, gp1[2], gp1[3]],
            std::slice::from_ref(&arr_f),
            sp,
        )?;
        b.set_region_results(g1, &call_res)?;
        let _ = zero;
        let (_, out) = b.emit_gamma(
            r,
            c_cond,
            &[lp_arr, lp_idx, bound, val],
            &[g0, g1],
            &[arr_f],
            sp,
        )?;
        b.set_region_results(r, &out)?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jcfg = cfg_speed(&mut it);
        let _jit = JitModule::compile(&m, &rc, jcfg)?;
        let acfg = aot_cfg(&mut it);
        let _obj = emit_module_object(&m, &rc, None, Some(&it), &acfg)?;
    }
    Ok(())
}
