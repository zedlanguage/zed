//! Consolidated coverage tests for non-wavefront safety-audit modified files.
//!
//! Exercises SPIR-V shader emission, domain-proven shift/div/mod + `@cryptosafe`
//! gating, `ssa_entry` AOT/DWARF/blob paths, and fueled external restituted-callee
//! trampoline cleanup paths.

#![expect(
    unsafe_code,
    reason = "integration test invokes JitModule::call_by_name and RtHeap::dec_rc"
)]

use std::error::Error;

use zed_codegen::gpu::tiled::{SpirvTiledKind, TiledKernelSpec, emit_spirv_tiled_shader};
use zed_codegen::{
    AotConfig, AtomTable, FuelLimits, JitConfig, JitModule, OptLevel, emit_module_object_with_fuel,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::{FileId, Span};
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

fn elaborate_src(src: &str) -> Result<(ZirModule, Interner, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(FileId(0), src, &mut interner);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "check failed: parse={:?} resolve={:?} type={:?}",
        p.errors,
        r.errors,
        t.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok((elab.module, interner, atoms))
}

fn closed_iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(lo), Int::from(hi))),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    }
}

fn half_iv(lo: Option<i64>, hi: Option<i64>) -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval {
                lo: lo.map(Int::from),
                hi: hi.map(Int::from),
            }),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    }
}

fn ep(
    mb: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    Ok(mb
        .emit_prim(r, op, ins, EdgeFact::typed(ty), Span::synthetic())?
        .1)
}

#[test]
fn cov_gpu_tiled_spirv_all_shader_kinds() -> Res {
    let spec = TiledKernelSpec::default();
    let kinds = [
        SpirvTiledKind::TiledGemmF32,
        SpirvTiledKind::QuantI4GemmF32,
        SpirvTiledKind::QuantFp8GemmF32,
        SpirvTiledKind::MxFp8DequantF32,
        SpirvTiledKind::WorkgroupReduceF32,
    ];
    for kind in kinds {
        let glsl = emit_spirv_tiled_shader(&spec, kind, None)?;
        assert!(glsl.contains("#version 450"), "missing header: {kind:?}");
        assert!(glsl.contains("void main()"), "missing main: {kind:?}");
    }
    Ok(())
}

#[test]
fn cov_ssa_prim_domain_singleton_divisor_and_cryptosafe_congruence() -> Res {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f_sym = interner.intern("dom_div_mod");
    let cs_sym = interner.intern("cs_cg_div");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let it = EdgeFact::typed(ZirType::Int);

    // Non-const `d` in [7, 7], `sh_hi` in [0, 64], `sh_63` in [1, 63], plus unboxed half-bounded
    // and unbounded shift counts derived from `Add` so `try_emit_domain_shift` hits `b_lo?`/`b_hi?`.
    let (r, ps) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(closed_iv(0, 1000)),
            ParamSpec::new(closed_iv(7, 7)),
            ParamSpec::new(closed_iv(0, 64)),
            ParamSpec::new(closed_iv(1, 1)),
            ParamSpec::new(closed_iv(1, 63)),
        ],
    )?;
    let q = ep(&mut mb, r, PrimOp::Div, &[ps[0], ps[1]], ZirType::Int)?;
    let rem = ep(&mut mb, r, PrimOp::Mod, &[ps[0], ps[1]], ZirType::Int)?;
    let sh_oob_hi = ep(&mut mb, r, PrimOp::Shl, &[ps[3], ps[2]], ZirType::Int)?;
    let sh_ovf = ep(&mut mb, r, PrimOp::Shl, &[ps[3], ps[4]], ZirType::Int)?;
    let unb_sh = mb
        .emit_prim(r, PrimOp::Add, &[rem, ps[3]], it.clone(), sp)?
        .1;
    let nohi_sh = mb
        .emit_prim(r, PrimOp::Add, &[rem, ps[3]], half_iv(Some(0), None), sp)?
        .1;
    let sh_nolo = ep(&mut mb, r, PrimOp::Shr, &[ps[0], unb_sh], ZirType::Int)?;
    let sh_nohi = ep(&mut mb, r, PrimOp::Shr, &[ps[0], nohi_sh], ZirType::Int)?;
    let mut neg_v = ps[3];
    for _ in 0..5 {
        neg_v = mb
            .emit_prim(r, PrimOp::Neg, &[neg_v], closed_iv(-10, 10), sp)?
            .1;
    }
    let abs_deep = ep(&mut mb, r, PrimOp::Abs, &[neg_v], ZirType::Int)?;
    let mut sum = q;
    for v in [rem, sh_oob_hi, sh_ovf, sh_nolo, sh_nohi, abs_deep] {
        sum = ep(&mut mb, r, PrimOp::Add, &[sum, v], ZirType::Int)?;
    }
    mb.set_region_results(r, &[sum])?;
    let fid = mb.add_function(f_sym, r, true, sp)?;
    mb.set_entry(fid);

    // `@cryptosafe`: non-power-of-two congruence-divisible `Div` (mod 6), non-const `a >= 0, b > 0`
    // `Div`/`Mod`, variable shift count (blocked), and constant shift count (allowed).
    let cg_ef = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0i64), Int::from(1000i64))),
            congruence: Some(Congruence {
                modulus: Int::from(6i64),
                rem: Int::from(0i64),
            }),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let (rcr, cps) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(cg_ef),
            ParamSpec::new(closed_iv(2, 10)),
            ParamSpec::new(closed_iv(0, 3)),
        ],
    )?;
    let c6 = mb
        .emit_const(rcr, ConstVal::Int(Int::from(6i64)), it.clone(), sp)?
        .1;
    let c1 = mb
        .emit_const(rcr, ConstVal::Int(Int::from(1i64)), it, sp)?
        .1;
    let cq = ep(&mut mb, rcr, PrimOp::Div, &[cps[0], c6], ZirType::Int)?;
    let dq = ep(&mut mb, rcr, PrimOp::Div, &[cps[0], cps[1]], ZirType::Int)?;
    let dm = ep(&mut mb, rcr, PrimOp::Mod, &[cps[0], cps[1]], ZirType::Int)?;
    let sv = ep(&mut mb, rcr, PrimOp::Shr, &[cps[0], cps[2]], ZirType::Int)?;
    let sc = ep(&mut mb, rcr, PrimOp::Shr, &[cps[0], c1], ZirType::Int)?;
    let mut cs_sum = cq;
    for v in [dq, dm, sv, sc] {
        cs_sum = ep(&mut mb, rcr, PrimOp::Add, &[cs_sum, v], ZirType::Int)?;
    }
    mb.set_region_results(rcr, &[cs_sum])?;
    let cs_fid = mb.add_function(cs_sym, rcr, true, sp)?;
    mb.record_cryptosafe(cs_fid);

    let module = mb.finish();
    let rc_plan = plan_module_rc(&module)?;
    for enable_proof_opts in [true, false] {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts,
            atoms,
        };
        let jit = JitModule::compile(&module, &rc_plan, cfg)?;
        let mut rt = RtContext::default();
        // SAFETY: Test calls compiled functions with inline i64 Words in its own RtContext.
        unsafe {
            let ret = jit.call_by_name(
                f_sym,
                &mut rt,
                &[
                    zed_rt::Word::int(100),
                    zed_rt::Word::int(7),
                    zed_rt::Word::int(1),
                    zed_rt::Word::int(1),
                    zed_rt::Word::int(1),
                ],
            )?;
            assert_eq!(ret.payload() as i64, 45);
            rt.heap.dec_rc(ret)?;
            let ret2 = jit.call_by_name(
                cs_sym,
                &mut rt,
                &[
                    zed_rt::Word::int(60),
                    zed_rt::Word::int(4),
                    zed_rt::Word::int(1),
                ],
            )?;
            assert_eq!(ret2.payload() as i64, 85);
            rt.heap.dec_rc(ret2)?;
        }
        assert_eq!(rt.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn cov_ssa_entry_and_fuel_trampoline_restitute_and_aot() -> Res {
    let src = r#"
maybe_fail(xs: [int], n: int) -> [int] | #boom =
    if n <= 0 {
        #boom
    } else {
        a = xs.push(n);
        b = a.push(n + 1);
        c = b.push(n + 2);
        d = c.push(n + 3);
        e = d.push(n + 4);
        f = e.push(n + 5);
        g = f.push(n + 6);
        g.push(n + 7)
    };

@fuel(100)
wrap_call(n: int) -> int | #fuelExhausted =
    if n > 1 {
        wrap_call(n - 1)
    } else {
        arr = [10, 20, 30, 40];
        r = maybe_fail(arr, n) else { #boom -> arr };
        r.len()
    };

@fuel(100)
prop_call(xs: [int], n: int) -> [int] | #boom | #fuelExhausted =
    if n > 1 {
        prop_call(xs, n - 1)
    } else {
        maybe_fail(xs, n)
    };

pair_ret(x: f64) -> (f64, f64) = (x + 1.0, x + 2.0);

main() -> int = {
    x = wrap_call(0) else { #fuelExhausted -> 0 };
    r2 = prop_call([5, 6], 0) else { #boom -> [9], #fuelExhausted -> [] };
    (p0, p1) = pair_ret(1.0);
    bonus = if p0 + p1 > 4.0 { 1 } else { 0 };
    s_non = "audit";
    x + r2.len() + bonus + s_non.len()
};
"#;
    let (module, mut interner, atoms) = elaborate_src(src)?;
    let rc_plan = plan_module_rc(&module)?;
    assert!(!rc_plan.restituted_calls.is_empty());
    let mut fuel = FuelLimits::new();
    let wrap_sym = interner.intern("wrap_call");
    let prop_sym = interner.intern("prop_call");
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if fdef.name == wrap_sym || fdef.name == prop_sym {
            fuel.insert(fid, 100);
        }
    }
    let main_sym = interner.intern("main");

    for enable_proof_opts in [true, false] {
        let jit = JitModule::compile_with_fuel(
            &module,
            &rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                atoms,
            },
            &fuel,
        )?;
        let mut rt = RtContext::default();
        // SAFETY: Test operates on live Words in its own RtContext.
        unsafe {
            let ret = jit.call_by_name(main_sym, &mut rt, &[])?;
            assert_eq!(ret.payload() as i64, 11);
            rt.heap.dec_rc(ret)?;
        }
        assert_eq!(rt.heap.live_objects(), 0);
    }

    // Exercise `ssa_entry.rs` empty `intern_blob_in_func` (returned so DCE preserves it)
    // and zero-output function return path.
    let mut mb0 = ModuleBuilder::new();
    let sp0 = Span::synthetic();
    let (r_eb, _) = mb0.create_region(RegionKind::Function, &[])?;
    let eb = mb0
        .emit_const(
            r_eb,
            ConstVal::Bytes(Vec::new()),
            EdgeFact::typed(ZirType::Bytes),
            sp0,
        )?
        .1;
    mb0.set_region_results(r_eb, &[eb])?;
    let _f_eb = mb0.add_function(interner.intern("empty_bytes"), r_eb, true, sp0)?;
    let (r0, _) = mb0.create_region(RegionKind::Function, &[])?;
    mb0.set_region_results(r0, &[])?;
    let f0 = mb0.add_function(interner.intern("empty_ret"), r0, true, sp0)?;
    mb0.set_entry(f0);
    let m0 = mb0.finish();
    let rc0 = plan_module_rc(&m0)?;
    let _jit0 = JitModule::compile(
        &m0,
        &rc0,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    // Exercise AOT with emit_dwarf=true (both named and unnamed `func_debug_name` + blob data).
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        emit_dwarf: true,
        atoms,
        ..AotConfig::default()
    };
    let obj0 = emit_module_object_with_fuel(
        &m0,
        &rc0,
        None,
        Some(&interner),
        &aot_cfg,
        &FuelLimits::new(),
    )?;
    let obj1 =
        emit_module_object_with_fuel(&module, &rc_plan, None, Some(&interner), &aot_cfg, &fuel)?;
    let obj2 = emit_module_object_with_fuel(&module, &rc_plan, None, None, &aot_cfg, &fuel)?;
    assert!(!obj0.bytes.is_empty() && !obj1.bytes.is_empty() && !obj2.bytes.is_empty());
    Ok(())
}
