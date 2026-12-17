//! Slice C2 (`crates/zed-codegen/src/{ssa_*,jit_*}.rs`) coverage closure suite F:
//! closes the remaining regions/functions across `ssa_prim_boxed`, `ssa_type_test`,
//! `ssa_range_opt`, `ssa_entry`, `ssa_lower_fuel`, `ssa_fast_loop_opt(_emit)`,
//! `ssa_fast_loop_stack(_escape)`, `ssa_fast_loop_2d_{plan,skew,skew_step,inner}`,
//! and `ssa_flat_mut_tail_bce`.

use std::error::Error;

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel,
    emit_module_object, emit_module_object_with_fuel,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::{SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, TypeTestCarrier, TypeTestSpec, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn unk() -> EdgeFact {
    EdgeFact::unknown()
}

fn nn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0_i64),
        Int::from(1_000_000_i64),
    )))
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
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

fn compile_zed_both(name: &str, src: &str, debug: bool) -> TestRes {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(format!("{name}.zed"), src.to_owned())?;
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty(), "{name} parse errors: {:?}", p.errors);
    assert!(!r.has_errors(), "{name} resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "{name} type errors: {:?}", t.diags);
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let jcfg = cfg_speed(&mut interner);
    let _jm = JitModule::compile(&elab.module, &elab.rc_plan, jcfg)?;
    let mut acfg = aot_cfg(&mut interner);
    acfg.emit_dwarf = debug;
    let _obj = emit_module_object(
        &elab.module,
        &elab.rc_plan,
        Some(&sources),
        Some(&interner),
        &acfg,
    )?;
    Ok(())
}

#[test]
fn cov_f_cryptosafe_boxed_shift_niched_type_test_range_opt_and_fuel() -> TestRes {
    // 1. ssa_range_opt::lea_scale_factor(9) + BitAnd(-1) / BitOr(0)
    assert_eq!(
        zed_codegen::ssa_range_opt::lea_scale_factor(9),
        Some((3, true))
    );

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();

    // 2. Cryptosafe function with boxed Shl/Shr on unknown-typed inputs -> hits ssa_prim_boxed closure
    let cs_name = it.intern("cs_boxed_shift");
    let (cs_fid, cs_r, cs_p) = b.begin_function(
        cs_name,
        &[ParamSpec::new(unk()), ParamSpec::new(unk())],
        true,
        sp,
    )?;
    let (_, shl_v) = b.emit_prim(cs_r, PrimOp::Shl, &[cs_p[0], cs_p[1]], unk(), sp)?;
    let (_, shr_v) = b.emit_prim(cs_r, PrimOp::Shr, &[shl_v, cs_p[1]], unk(), sp)?;
    b.set_region_results(cs_r, &[shr_v])?;

    // 3. Range-opt BitAnd(-1), BitOr(0, x), BitOr(x, 0), Mul(x, 9)
    let ro_name = it.intern("range_bit_ops");
    let (_, ro_r, ro_p) = b.begin_function(ro_name, &[ParamSpec::new(nn_int())], true, sp)?;
    let (_, cm1) = b.emit_const(
        ro_r,
        ConstVal::Int(Int::from(-1_i64)),
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(-1_i64), Int::from(-1_i64)),
        )),
        sp,
    )?;
    let (_, c0) = b.emit_const(ro_r, ConstVal::Int(Int::from(0_i64)), nn_int(), sp)?;
    let (_, c9) = b.emit_const(ro_r, ConstVal::Int(Int::from(9_i64)), nn_int(), sp)?;
    let (_, a1) = b.emit_prim(ro_r, PrimOp::BitAnd, &[ro_p[0], cm1], nn_int(), sp)?;
    let (_, o1) = b.emit_prim(ro_r, PrimOp::BitOr, &[a1, c0], nn_int(), sp)?;
    let (_, o2) = b.emit_prim(ro_r, PrimOp::BitOr, &[c0, o1], nn_int(), sp)?;
    let (_, m9) = b.emit_prim(ro_r, PrimOp::Mul, &[o2, c9], nn_int(), sp)?;
    b.set_region_results(ro_r, &[m9])?;

    // 4. NichedPtr TypeTest + Fueled recursive function returning NichedPtr (Union(Nil, Pair))
    let sym_nil = it.intern("nil");
    let pair_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let niched_ty = ZirType::Union(vec![ZirType::Atom(Some(sym_nil)), pair_ty]);
    let niched_f = EdgeFact::typed(niched_ty);

    let tt_name = it.intern("tt_niched");
    let (_, tt_r, tt_p) =
        b.begin_function(tt_name, &[ParamSpec::new(niched_f.clone())], true, sp)?;
    let spec_bytes = TypeTestSpec::carrier(TypeTestCarrier::Int, false).encode();
    let (_, sv) = b.emit_const(
        tt_r,
        ConstVal::Bytes(spec_bytes),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, tv) = b.emit_prim(tt_r, PrimOp::RangeContains, &[sv, tt_p[0]], bool_f(), sp)?;
    b.set_region_results(tt_r, &[tv])?;

    let fn_fuel = it.intern("fuel_niched_rec");
    let (fuel_fid, fr, fp) = b.begin_function(
        fn_fuel,
        &[ParamSpec::new(nn_int()), ParamSpec::new(niched_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fuel_fid);
    let (_, fz) = b.emit_const(fr, ConstVal::Int(Int::from(0_i64)), nn_int(), sp)?;
    let (_, f1) = b.emit_const(fr, ConstVal::Int(Int::from(1_i64)), nn_int(), sp)?;
    let (_, cond) = b.emit_prim(fr, PrimOp::Le, &[fp[0], fz], bool_f(), sp)?;
    let (g0, gp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(nn_int()), ParamSpec::new(niched_f.clone())],
    )?;
    let (_, dec) = b.emit_prim(g0, PrimOp::Sub, &[gp0[0], f1], nn_int(), sp)?;
    let (_, rec_out) = b.emit_apply(
        g0,
        ApplyTarget::Direct(fuel_fid),
        &[dec, gp0[1]],
        std::slice::from_ref(&niched_f),
        sp,
    )?;
    b.set_region_results(g0, &rec_out)?;
    let (g1, gp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(nn_int()), ParamSpec::new(niched_f.clone())],
    )?;
    b.set_region_results(g1, &[gp1[1]])?;
    let (_, out) = b.emit_gamma(fr, cond, &[fp[0], fp[1]], &[g0, g1], &[niched_f], sp)?;
    b.set_region_results(fr, &out)?;

    let mut m = b.finish();
    m.cryptosafe_funcs.push(cs_fid);
    let rc = plan_module_rc(&m)?;
    let mut base_fuel = FuelLimits::default();
    base_fuel.insert(fuel_fid, 4);
    let scc_plan = FuelSccPlan::build(&m, &base_fuel);
    let fuel = base_fuel.with_scc_plan(&scc_plan);
    let jcfg = cfg_speed(&mut it);
    let _jit = JitModule::compile_with_fuel(&m, &rc, jcfg, &fuel)?;
    let acfg = aot_cfg(&mut it);
    let _obj = emit_module_object_with_fuel(&m, &rc, None, Some(&it), &acfg, &fuel)?;
    Ok(())
}

#[test]
fn cov_f_fast_loops_f64_stack_and_2d_skew_carried() -> TestRes {
    let src = r#"
// 1. Scalar pair return + debug info (ssa_entry)
mk_pair(x: int[0..=1000]) -> (int[0..=2000], int[0..=2000]) = (x + 1, x + 2);

// 2. Self-tail unswitched FlatI64, FlatF64, and multi-array loops (ssa_flat_mut_unswitch + tail_bce)
unswitch_i64(a: [int], i: int[0..=1000], bound: int[0..=1000]) -> [int] =
    if i < bound {
        x = a[i] else #outOfBounds -> 0;
        a1 = a.set(i, x + 1) else #outOfBounds -> a;
        unswitch_i64(a1, i + 1, bound)
    } else { a };

unswitch_f64(a: [f64], i: int[0..=1000], bound: int[0..=1000]) -> [f64] =
    if i < bound {
        x = a[i] else #outOfBounds -> 0.0;
        a1 = a.set(i, x + 1.0) else #outOfBounds -> a;
        unswitch_f64(a1, i + 1, bound)
    } else { a };

unswitch_two(a: [int], b: [int], i: int[0..=1000], bound: int[0..=1000]) -> [int] =
    if i < bound {
        x = a[i] else #outOfBounds -> 0;
        y = b[i] else #outOfBounds -> 0;
        a1 = a.set(i, x + y) else #outOfBounds -> a;
        b1 = b.set(i, y + 1) else #outOfBounds -> b;
        unswitch_two(a1, b1, i + 1, bound)
    } else { a };

// 3. Fast loop with invariant f64 scalar + f64 shift-register reads (ssa_fast_loop_opt_emit)
f64_shift(a: [f64], m: int[0..=1000], scale: f64) -> f64 =
    loop i {
        initial .acc = 0.0;
        while i < m;
        x = a[i] else #outOfBounds -> 0.0;
        y = a[i + 1] else #outOfBounds -> 0.0;
        acc' = acc + (x + y) * scale;
    }.acc;

// 4. Fast loop with ArraySet inside body (ssa_fast_loop_opt)
loop_with_set(a: [int], n: int[0..=1000]) -> [int] =
    loop i {
        initial .cur = a;
        while i < n;
        cur' = cur.set(i, i + 1) else #outOfBounds -> cur;
    }.cur;

// 5. Stack-allocated [f64] in loop with <= bound (ssa_fast_loop_stack)
stack_f64_loop(n: int[0..=100]) -> f64 = {
    arr = loop i {
        initial .a: [f64] = [];
        while i <= n;
        a' = a.push(1.5);
    }.a;
    arr[0] else #outOfBounds -> 0.0
};

// 6. Stack-allocated array in record projection + gamma (ssa_fast_loop_stack_escape)
struct BufRec { buf: [int], tag: int[0..=100] }

stack_rec_proj(n: int[0..=100], flag: bool) -> int = {
    built = loop i {
        initial .a: [int] = [];
        while i < n;
        a' = a.push(i);
    }.a;
    rec = BufRec(buf: built, tag: n);
    chosen: [int] = if flag { rec.buf } else { built };
    loop i {
        initial .s = 0;
        while i < n;
        v = chosen[i] else #outOfBounds -> 0;
        s' = s + v;
    }.s
};

// 7. 2D skewed loop with extra carried scalar + ElseHandle in inner body
stencil_2d_carried(n: int[0..=100], steps: int[0..=100]) -> [int] = {
    init = loop k {
        initial .a: [int] = [];
        while k < n;
        a' = a.push(k);
    }.a;
    loop t {
        initial .row = init;
        while t < steps;
        next_row = loop j {
            initial .out = [0];
            initial acc = 0;
            while j < n;
            l = row[j] else #outOfBounds -> 0;
            r = row[j + 1] else #outOfBounds -> 0;
            out' = out.push(l + r + acc);
            acc' = acc + 1;
        }.out;
        row' = next_row;
    }.row
};

// 8. 2D plan rejection shapes (ssa_fast_loop_2d_plan)
reject_2d_shapes(n: int[0..=100], steps: int[0..=100], flag: bool) -> int = {
    r1 = loop t {
        initial .row = [1, 2, 3, 4];
        while t < steps;
        nr = loop {
            initial j = 1;
            initial .out = [0];
            while j < n;
            v = row[j] else #outOfBounds -> 0;
            j' = j + 1;
            out' = out.push(v);
        }.out;
        row' = nr;
    }.row;
    r2 = loop t {
        initial .row = [true, false];
        while t < steps;
        nr = loop j {
            initial .out = [true];
            while j < 2;
            out' = out.push(flag);
        }.out;
        row' = nr;
    }.row;
    r3 = loop t {
        initial .row = [1, 2, 3];
        while t < steps;
        nr: [int] = if flag {
            loop j {
                initial .out = [0];
                while j < n;
                v = row[j] else #outOfBounds -> 0;
                out' = out.push(v);
            }.out
        } else {
            [t, t + 1]
        };
        row' = nr;
    }.row;
    (r1[0] else #outOfBounds -> 0) + (r3[0] else #outOfBounds -> 0) + (if (r2[0] else #outOfBounds -> false) { 1 } else { 0 })
};

main() -> int = {
    (a, b) = mk_pair(3);
    _u1 = unswitch_i64([1, 2, 3], 0, 3);
    _u2 = unswitch_f64([1.0, 2.0, 3.0], 0, 3);
    _u3 = unswitch_two([1, 2, 3], [4, 5, 6], 0, 3);
    _f = f64_shift([1.0, 2.0, 3.0], 2, 2.0);
    _s = loop_with_set([1, 2, 3], 3);
    _sf = stack_f64_loop(3);
    _sr = stack_rec_proj(3, true);
    _st = stencil_2d_carried(4, 2);
    _rj = reject_2d_shapes(3, 2, true);
    a + b
};
"#;
    compile_zed_both("cov_f_loops", src, true)?;
    let _ctx = RtContext::new(32);
    Ok(())
}
