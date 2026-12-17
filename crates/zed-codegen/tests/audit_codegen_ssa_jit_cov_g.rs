//! Slice C2 (`crates/zed-codegen/src/{ssa_*,jit_*}.rs`) coverage closure suite G:
//! targets the final 11 files (`ssa_flat_mut_unswitch`, `ssa_flat_mut_tail_bce`,
//! `ssa_fast_loop_2d_{plan,skew,skew_step,inner}`, `ssa_fast_loop_stack(_escape)`,
//! `ssa_fast_loop_opt`, `ssa_type_test`, `ssa_lower_fuel`).

use std::error::Error;

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel,
    emit_module_object, emit_module_object_with_fuel,
};
use zed_intern::Interner;
use zed_span::SourceMap;

type TestRes = Result<(), Box<dyn Error>>;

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

fn compile_zed_all(name: &str, src: &str, with_fuel: bool) -> TestRes {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(format!("{name}.zed"), src.to_owned())?;
    let mut interner = Interner::new();
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(p.errors.is_empty(), "{name} parse errors: {:?}", p.errors);
    assert!(!r.has_errors(), "{name} resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "{name} type errors: {:?}", t.diags);
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    if with_fuel {
        let mut base = FuelLimits::default();
        for (func_id, _) in elab.module.funcs.iter_enumerated() {
            base.insert(func_id, 200);
        }
        let scc = FuelSccPlan::build(&elab.module, &base);
        let fuel = base.with_scc_plan(&scc);
        let jcfg = cfg_speed(&mut interner);
        let _jm = JitModule::compile_with_fuel(&elab.module, &elab.rc_plan, jcfg, &fuel)?;
        let acfg = aot_cfg(&mut interner);
        let _obj = emit_module_object_with_fuel(
            &elab.module,
            &elab.rc_plan,
            Some(&sources),
            Some(&interner),
            &acfg,
            &fuel,
        )?;
    } else {
        let jcfg = cfg_speed(&mut interner);
        let _jm = JitModule::compile(&elab.module, &elab.rc_plan, jcfg)?;
        let acfg = aot_cfg(&mut interner);
        let _obj = emit_module_object(
            &elab.module,
            &elab.rc_plan,
            Some(&sources),
            Some(&interner),
            &acfg,
        )?;
    }
    Ok(())
}

#[test]
fn cov_g_unswitched_flat_else_and_2d_f64_skew_and_stack_rec() -> TestRes {
    let src = r#"
// 1. Self-tail unswitched FlatF64 & multi-array FlatF64 with `else #outOfBounds -> []`
//    so `a` is not live in the handler (zero pre/post RC ops -> ssa_flat_else fuses it
//    and calls try_unswitched_get / try_unswitched_set!)
unswitch_f64_clean(a: [f64], i: int[0..=1000], bound: int[0..=1000]) -> [f64] =
    if i < bound {
        x = a[i] else #outOfBounds -> 0.0;
        a1 = a.set(i, x + 1.0) else #outOfBounds -> [];
        unswitch_f64_clean(a1, i + 1, bound)
    } else { a };

unswitch_two_f64(a: [f64], b: [f64], i: int[0..=1000], bound: int[0..=1000]) -> [f64] =
    if i < bound {
        x = a[i] else #outOfBounds -> 0.0;
        y = b[i] else #outOfBounds -> 0.0;
        a1 = a.set(i, x + y) else #outOfBounds -> [];
        b1 = b.set(i, y + 1.0) else #outOfBounds -> [];
        unswitch_two_f64(a1, b1, i + 1, bound)
    } else { a };

// 2. Fast-push loop with ArraySet inside body + Gamma (ssa_fast_loop_opt line 258)
fast_push_with_set(a: [f64], n: int[0..=100], flag: bool) -> [f64] =
    loop i {
        initial .out: [f64] = [];
        initial .cur = a;
        while i < n;
        v = cur[i] else #outOfBounds -> 0.0;
        cur2 = if flag { cur.set(i, v + 1.0) else #outOfBounds -> [] } else { cur };
        out' = out.push(v);
        cur' = cur2;
    }.out;

// 3. Stack-allocated array stored ONLY in a locally projected struct (ssa_fast_loop_stack_escape)
struct LocalBuf { buf: [f64], n: int[0..=100] }

stack_rec_only_proj(n: int[0..=100]) -> f64 = {
    built = loop i {
        initial .a: [f64] = [];
        while i < n;
        a' = a.push(1.0);
    }.a;
    rec = LocalBuf(buf: built, n: n);
    loop i {
        initial .s = 0.0;
        while i < rec.n;
        v = rec.buf[i] else #outOfBounds -> 0.0;
        s' = s + v;
    }.s
};

// 4. 2D skewed FlatF64 loop with extra carried f64 accumulator + ElseHandle in inner body
stencil_2d_f64_carried(n: int[0..=100], steps: int[0..=100]) -> [f64] = {
    init = loop k {
        initial .a: [f64] = [];
        while k < n + 2;
        a' = a.push(1.0);
    }.a;
    loop t {
        initial .row = init;
        while t < steps;
        next_row = loop j {
            initial .out = [0.0];
            initial acc = 0.5;
            while j < n;
            l = row[j] else #outOfBounds -> 0.0;
            r = row[j + 1] else #outOfBounds -> 0.0;
            out' = out.push(l + r + acc);
            acc' = acc + 0.25;
        }.out;
        row' = next_row;
    }.row
};

// 5. 2D guarded inner Theta (outer-invariant bool guard, empty else branch!) + rejection shapes
stencil_2d_guarded_and_rejects(n: int[0..=100], steps: int[0..=100], flag: bool) -> f64 = {
    init = [1.0, 2.0, 3.0, 4.0];
    // Guarded inner theta with outer-invariant `flag` (hits ssa_fast_loop_2d_plan lines 356-358)
    g1 = loop t {
        initial .row = init;
        while t < steps;
        nr = if flag {
            loop j {
                initial .out = [0.0];
                while j < n;
                l = row[j] else #outOfBounds -> 0.0;
                r = row[j + 1] else #outOfBounds -> 0.0;
                out' = out.push(l + r);
            }.out
        } else {
            row
        };
        row' = nr;
    }.row;
    // Two inner thetas in same outer loop (hits line 142)
    g2 = loop t {
        initial .row = init;
        while t < steps;
        r1 = loop j {
            initial .out = [0.0];
            while j < n;
            v = row[j] else #outOfBounds -> 0.0;
            out' = out.push(v);
        }.out;
        r2 = loop j {
            initial .out = [0.0];
            while j < n;
            v = r1[j] else #outOfBounds -> 0.0;
            out' = out.push(v);
        }.out;
        row' = r2;
    }.row;
    // Post-inner Mul (hits line 252)
    g3 = loop t {
        initial .row = init;
        initial .acc = 1;
        while t < steps;
        nr = loop j {
            initial .out = [0.0];
            while j < n;
            v = row[j] else #outOfBounds -> 0.0;
            out' = out.push(v);
        }.out;
        row' = nr;
        acc' = acc * 2;
    }.row;
    (g1[0] else #outOfBounds -> 0.0) + (g2[0] else #outOfBounds -> 0.0) + (g3[0] else #outOfBounds -> 0.0)
};

main() -> f64 = {
    _u1 = unswitch_f64_clean([1.0, 2.0, 3.0], 0, 3);
    _u2 = unswitch_two_f64([1.0, 2.0], [3.0, 4.0], 0, 2);
    _fp = fast_push_with_set([1.0, 2.0, 3.0], 3, true);
    _sr = stack_rec_only_proj(4);
    _st = stencil_2d_f64_carried(4, 2);
    stencil_2d_guarded_and_rejects(2, 2, true)
};
"#;
    compile_zed_all("cov_g_loops", src, false)?;
    Ok(())
}

#[test]
fn cov_g_niched_pair_fuel_and_type_test() -> TestRes {
    let src = r#"
type IntList = #nil | (int, IntList);

build_list(n: int[0..=100]) -> IntList =
    if n <= 0 { #nil } else { (n, build_list(n - 1)) };

is_nil_or_pair(xs: IntList) -> bool =
    match xs {
        #nil -> true,
        (_, _) -> false,
    };

main() -> bool = is_nil_or_pair(build_list(4));
"#;
    compile_zed_all("cov_g_niched", src, true)?;
    Ok(())
}

#[test]
fn type_test_covers_unboxed_atom_unit_bool_int_and_float_carriers() -> TestRes {
    use zed_num::{CanonF64, Int};
    use zed_rt::{RtContext, Word};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, PrimOp, RegionKind, TypeTestCarrier, TypeTestSpec,
        ZirType, plan_module_rc,
    };

    let mut interner = Interner::new();
    let cfg = cfg_speed(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let atom_sym = interner.intern("my_atom");
    let sym = interner.intern("tt_all");
    let (reg, _) = b.create_region(RegionKind::Function, &[])?;
    let _ = b.add_function(sym, reg, true, sp)?;

    let (_, v_atom) = b.emit_const(
        reg,
        ConstVal::Atom(atom_sym),
        EdgeFact::typed(ZirType::Atom(None)),
        sp,
    )?;
    let (_, v_unit) = b.emit_const(reg, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, v_bool) = b.emit_const(
        reg,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, v_int) = b.emit_const(
        reg,
        ConstVal::Int(Int::from(7_i64)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, v_flt) = b.emit_const(
        reg,
        ConstVal::F64(CanonF64::new(1.5)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    let mut last = v_bool;
    for (v, carrier) in [
        (v_atom, TypeTestCarrier::AnyAtom),
        (v_atom, TypeTestCarrier::Int),
        (v_unit, TypeTestCarrier::Unit),
        (v_bool, TypeTestCarrier::Bool),
        (v_int, TypeTestCarrier::Int),
        (v_flt, TypeTestCarrier::Float),
    ] {
        let bytes = TypeTestSpec::carrier(carrier, false).encode();
        let (_, spec_v) = b.emit_const(
            reg,
            ConstVal::Bytes(bytes),
            EdgeFact::typed(ZirType::Unit),
            sp,
        )?;
        let (_, r) = b.emit_prim(
            reg,
            PrimOp::RangeContains,
            &[spec_v, v],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        last = r;
    }
    b.set_region_results(reg, &[last])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;
    let mut ctx = RtContext::new(64);
    #[expect(unsafe_code, reason = "calling compiled TypeTest JIT function")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let res = unsafe { jit.call_by_name(sym, &mut ctx, &[]) }?;
    assert_eq!(res, Word::bool(true));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
