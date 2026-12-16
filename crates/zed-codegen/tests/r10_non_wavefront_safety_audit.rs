//! Adversarial regression tests for non-wavefront / non-O21-O27 `zed-codegen` audit:
//! Perceus RC (`@fuel` trampoline `NichedPtr`, inline `ParBool` `FrameCallable` leak,
//! `NichedPtr` pair-tree promotion & `emit_niched_is_node`), ELF64 `PT_DYNAMIC` + `SHN_XINDEX`
//! constructor audit, `@cryptosafe` domain shift/div-mod lowering, MLIR `ZEDIS` bounds check,
//! Wasm mixed `f32`/`f64` + wide-range bounds, and GPU Ozaki II accumulator overflow + SPIR-V.

#![expect(
    unsafe_code,
    reason = "integration test invokes JitModule::call_by_name and RtHeap::dec_rc"
)]

use std::error::Error;

use zed_codegen::ffi_call::{CtorAuditPolicy, audit_ffi_library_bytes};
use zed_codegen::gpu::quant::{
    OzakiAlphabet, OzakiCertSpec, OzakiSku, compute_garner_inverses, verify_ozaki_cert_with,
};
use zed_codegen::gpu::tiled::{
    SpirvTiledKind, TiledGpuError, TiledKernelSpec, emit_spirv_tiled_shader,
};
use zed_codegen::wasm::{WasmHost, compile_wasm, lower_wat};
use zed_codegen::{AtomTable, FuelLimits, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_rt::RtContext;
use zed_span::{FileId, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

const ELF64_HDR_LEN: usize = 64;
const ELF64_PHDR_LEN: usize = 56;
const ELF64_SHDR_LEN: usize = 64;
const PT_DYNAMIC: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_DYNAMIC: u32 = 6;
const SHT_PROGBITS: u32 = 1;
const DT_INIT_ARRAY: u64 = 25;
const SHN_XINDEX: u16 = 0xFFFF;
const OZAKI_MODULI_16: [i32; 16] = [
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 181, 179, 173, 167,
];
const OZAKI_K_MAX_OVERFLOW: u32 = 200_000;
const OZAKI_K_MAX_SAFE: u32 = 16;
const OZAKI_RETENTION_BITS: u32 = 50;

fn eval_main_i64_zero_leaks(src: &str, opt_level: OptLevel) -> Result<i64, Box<dyn Error>> {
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
    let main_sym = interner.intern("main");
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let cfg = JitConfig {
        opt_level,
        enable_proof_opts: true,
        atoms,
    };
    let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
    let mut rt = RtContext::default();
    // SAFETY: Test operates on live Words in its own RtContext.
    let (val, live) = unsafe {
        let ret = jit.call_by_name(main_sym, &mut rt, &[])?;
        let i = (ret.tag() == zed_rt::tag::INT)
            .then_some(ret.payload() as i64)
            .ok_or_else(|| format!("expected inline int return, got {ret:?}"))?;
        rt.heap.dec_rc(ret)?;
        (i, rt.heap.live_objects())
    };
    assert_eq!(
        live, 0,
        "Perceus RC leak detected: live_objects() == {live}"
    );
    assert_eq!(
        k_val,
        zed_kernel::Value::Int(Int::from(val)),
        "JIT != zed-kernel"
    );
    Ok(val)
}

/// RC-1 & RC-2: `@fuel(1)` function taking and returning a `NichedPtr` pair tree re-entering
/// through a non-SCC helper must drop its `NichedPtr` param cleanly and return a properly
/// tagged `#fuelExhausted` atom without corrupting `PairSlab` or leaking.
#[test]
fn rc01_fuel_trampoline_niched_ptr_param_and_return_zero_leaks() -> Res {
    let src = r#"
type Tree = #leaf | (Tree, Tree);

@fuel(1)
walk(t: Tree) -> Tree | #fuelExhausted = bounce(t);

@fuel(1)
bounce(t: Tree) -> Tree | #fuelExhausted = walk(t);

main() -> int {
  t: Tree = (#leaf, #leaf);
  res = walk(t) else #fuelExhausted -> #leaf;
  match res {
    #leaf -> 42,
    (_, _) -> 99,
  }
}
"#;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty() && !r.has_errors() && !t.has_errors());
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    let walk_sym = interner.intern("walk");
    let bounce_sym = interner.intern("bounce");
    let walk_fid = elab
        .module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == walk_sym)
        .map(|(fid, _)| fid)
        .ok_or("missing walk func")?;
    let bounce_fid = elab
        .module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == bounce_sym)
        .map(|(fid, _)| fid)
        .ok_or("missing bounce func")?;
    let fuel = FuelLimits::new()
        .with_limit(walk_fid, 1)
        .with_limit(bounce_fid, 1);
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let jit = JitModule::compile_with_fuel(&elab.module, &elab.rc_plan, cfg, &fuel)?;
    let main_sym = interner.intern("main");
    let mut rt = RtContext::default();
    // SAFETY: Test operates on live Words in its own RtContext.
    let (val, live) = unsafe {
        let ret = jit.call_by_name(main_sym, &mut rt, &[])?;
        let i = (ret.tag() == zed_rt::tag::INT)
            .then_some(ret.payload() as i64)
            .ok_or_else(|| format!("expected inline int return, got {ret:?}"))?;
        rt.heap.dec_rc(ret)?;
        (i, rt.heap.live_objects())
    };
    assert_eq!(
        live, 0,
        "Perceus RC leak detected: live_objects() == {live}"
    );
    assert_eq!(val, 42);
    Ok(())
}

/// RC-3: Inline-lowered `ParBool` (`&&&`) containing a `FrameCallable` closure capturing a heap
/// array must register its stack slot in `prepare_for_root` so captures are dropped with 0 leaks.
#[test]
fn rc03_inline_par_bool_frame_callable_capture_zero_leaks() -> Res {
    let src = r#"
check(xs: [int]) -> bool {
  ({
    f = (i: int) -> (xs[i] else #outOfBounds -> 0) > 0;
    f(0)
  }) &&& (xs.len > 0)
}

main() -> int = if check([10, 20, 30]) then 7 else 0;
"#;
    assert_eq!(eval_main_i64_zero_leaks(src, OptLevel::Speed)?, 7);
    Ok(())
}

/// ABI-1: Non-recursive pair unions (`#leaf | (Utf8String, #leaf)` and `#leaf | (int, #leaf)`)
/// must NOT promote `Utf8String` or `int` into `ValRepr::NichedPtr` (prevents heap type confusion
/// and mixed-repr SSA corruption).
#[test]
fn abi01_non_recursive_pair_union_does_not_corrupt_str_or_int() -> Res {
    let src = r#"
make_str_pair(s: Utf8String) -> #leaf | (Utf8String, #leaf) = (s, #leaf);
make_int_pair(x: int) -> #leaf | (int, #leaf) = (x, #leaf);

main() -> int {
  p1 = make_str_pair("hello world!");
  p2 = make_int_pair(12345);
  a = match p1 { #leaf -> 0, (s, _) -> s.len };
  b = match p2 { #leaf -> 0, (n, _) -> n };
  a + b
}
"#;
    assert_eq!(eval_main_i64_zero_leaks(src, OptLevel::Speed)?, 12 + 12345);
    Ok(())
}

/// ABI-3a: A decoy `SHT_DYNAMIC` section (`DT_NULL`) must NOT suppress scanning `PT_DYNAMIC`
/// carrying `DT_INIT_ARRAY`.
#[test]
fn abi03_elf64_decoy_sht_dynamic_cannot_shadow_pt_dynamic() -> Res {
    let mut elf = vec![0u8; ELF64_HDR_LEN];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;

    let real_dyn_off = elf.len() as u64;
    elf.extend_from_slice(&DT_INIT_ARRAY.to_le_bytes());
    elf.extend_from_slice(&0x4000u64.to_le_bytes());
    elf.extend_from_slice(&0u64.to_le_bytes());
    elf.extend_from_slice(&0u64.to_le_bytes());
    let real_dyn_sz = elf.len() as u64 - real_dyn_off;

    let decoy_dyn_off = elf.len() as u64;
    elf.extend_from_slice(&[0u8; 16]);
    let decoy_dyn_sz = 16u64;

    let phoff = elf.len() as u64;
    let mut ph = [0u8; ELF64_PHDR_LEN];
    ph[0..4].copy_from_slice(&PT_DYNAMIC.to_le_bytes());
    ph[8..16].copy_from_slice(&real_dyn_off.to_le_bytes());
    ph[32..40].copy_from_slice(&real_dyn_sz.to_le_bytes());
    elf.extend_from_slice(&ph);

    let shoff = elf.len() as u64;
    elf.extend_from_slice(&[0u8; ELF64_SHDR_LEN]);
    let mut sh_dyn = [0u8; ELF64_SHDR_LEN];
    sh_dyn[4..8].copy_from_slice(&SHT_DYNAMIC.to_le_bytes());
    sh_dyn[24..32].copy_from_slice(&decoy_dyn_off.to_le_bytes());
    sh_dyn[32..40].copy_from_slice(&decoy_dyn_sz.to_le_bytes());
    elf.extend_from_slice(&sh_dyn);

    elf[32..40].copy_from_slice(&phoff.to_le_bytes());
    elf[40..48].copy_from_slice(&shoff.to_le_bytes());
    elf[54..56].copy_from_slice(&(ELF64_PHDR_LEN as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&1u16.to_le_bytes());
    elf[58..60].copy_from_slice(&(ELF64_SHDR_LEN as u16).to_le_bytes());
    elf[60..62].copy_from_slice(&2u16.to_le_bytes());
    elf[62..64].copy_from_slice(&0u16.to_le_bytes());

    let res = audit_ffi_library_bytes("decoy.so", &elf, &CtorAuditPolicy::strict());
    assert!(
        res.is_err(),
        "decoy SHT_DYNAMIC bypassed PT_DYNAMIC DT_INIT_ARRAY audit!"
    );
    Ok(())
}

/// ABI-3b: `e_shstrndx == SHN_XINDEX (0xFFFF)` must resolve via `shdr[0].sh_link` to detect
/// `.ctors` by section name.
#[test]
fn abi03_elf64_shn_xindex_resolves_shstrtab_and_catches_ctors() -> Res {
    let mut elf = vec![0u8; ELF64_HDR_LEN];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;

    let strtab = b"\0.ctors\0.shstrtab\0";
    let strtab_off = elf.len() as u64;
    elf.extend_from_slice(strtab);
    let ctors_off = elf.len() as u64;
    elf.extend_from_slice(&[0u8; 8]);

    let shoff = elf.len() as u64;
    let mut sh0 = [0u8; ELF64_SHDR_LEN];
    sh0[40..44].copy_from_slice(&2u32.to_le_bytes());
    elf.extend_from_slice(&sh0);
    let mut sh1 = [0u8; ELF64_SHDR_LEN];
    sh1[0..4].copy_from_slice(&1u32.to_le_bytes());
    sh1[4..8].copy_from_slice(&SHT_PROGBITS.to_le_bytes());
    sh1[24..32].copy_from_slice(&ctors_off.to_le_bytes());
    sh1[32..40].copy_from_slice(&8u64.to_le_bytes());
    elf.extend_from_slice(&sh1);
    let mut sh2 = [0u8; ELF64_SHDR_LEN];
    sh2[0..4].copy_from_slice(&8u32.to_le_bytes());
    sh2[4..8].copy_from_slice(&SHT_STRTAB.to_le_bytes());
    sh2[24..32].copy_from_slice(&strtab_off.to_le_bytes());
    sh2[32..40].copy_from_slice(&(strtab.len() as u64).to_le_bytes());
    elf.extend_from_slice(&sh2);

    elf[40..48].copy_from_slice(&shoff.to_le_bytes());
    elf[58..60].copy_from_slice(&(ELF64_SHDR_LEN as u16).to_le_bytes());
    elf[60..62].copy_from_slice(&3u16.to_le_bytes());
    elf[62..64].copy_from_slice(&SHN_XINDEX.to_le_bytes());

    let res = audit_ffi_library_bytes("xindex.so", &elf, &CtorAuditPolicy::strict());
    assert!(
        res.is_err(),
        "SHN_XINDEX shstrtab failed to resolve .ctors section!"
    );
    Ok(())
}

/// ABI-4: `@cryptosafe` function must NOT emit variable-count hardware `sshr`/`ishl` or
/// variable-time hardware `udiv`/`urem`/`sdiv` in domain-guided lowering.
#[test]
fn abi04_cryptosafe_blocks_domain_var_shift_and_hw_div() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let dom_a = DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::from(0)),
            hi: Some(Int::from(1000)),
        }),
        ..DomainSummary::default()
    };
    let dom_b = DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::from(1)),
            hi: Some(Int::from(63)),
        }),
        ..DomainSummary::default()
    };
    let mut fa = EdgeFact::typed(ZirType::Int);
    fa.domain = Some(dom_a);
    let mut fb = EdgeFact::typed(ZirType::Int);
    fb.domain = Some(dom_b);
    let (rid, params) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec {
                name: None,
                fact: fa,
            },
            ParamSpec {
                name: None,
                fact: fb,
            },
        ],
    )?;
    let (_, s) = mb.emit_prim(
        rid,
        PrimOp::Shr,
        &[params[0], params[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, d) = mb.emit_prim(
        rid,
        PrimOp::Div,
        &[params[0], params[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, out) = mb.emit_prim(rid, PrimOp::Add, &[s, d], EdgeFact::typed(ZirType::Int), sp)?;
    mb.set_region_results(rid, &[out])?;
    let fid = mb.add_function(interner.intern("ct_ops"), rid, true, sp)?;
    mb.set_entry(fid);
    let mut zir = mb.finish();
    zir.cryptosafe_funcs.push(fid);

    let rc = plan_module_rc(&zir)?;
    let clif = dump_module_clif(&zir, &rc, AtomTable::default(), OptLevel::Speed, true)?;
    let fn_ir = clif.split("function %zed_fn_0").nth(1).unwrap_or(&clif);
    assert!(
        !fn_ir.contains("sshr") && !fn_ir.contains("udiv") && !fn_ir.contains("sdiv"),
        "@cryptosafe emitted variable-count sshr or hardware udiv:\n{fn_ir}"
    );
    Ok(())
}

/// WASM-1 & WASM-2: Mixed `f32 < f64` must widen to `f64.lt` (never demote `f64` to `f32`),
/// and `$range_get` must use unsigned `i64.gt_u` bounds check (valid WAT -> Wasm).
#[test]
fn wasm01_mixed_f32_f64_widens_and_range_get_uses_unsigned_bounds() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, lhs) = mb.emit_const(
        rid,
        ConstVal::F32(CanonF32::new(16_777_216.0_f32)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, rhs) = mb.emit_const(
        rid,
        ConstVal::F64(CanonF64::new(16_777_217.0_f64)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, cmp) = mb.emit_prim(
        rid,
        PrimOp::Lt,
        &[lhs, rhs],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, lo) = mb.emit_const(
        rid,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, hi) = mb.emit_const(
        rid,
        ConstVal::Int(Int::from(i64::MAX)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, rng) = mb.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[lo, hi],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp,
    )?;
    let (_, _elem) = mb.emit_prim(
        rid,
        PrimOp::RangeGet,
        &[rng, lo],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(rid, &[cmp])?;
    let fid = mb.add_function(interner.intern("main"), rid, true, sp)?;
    mb.set_entry(fid);
    let zir = mb.finish();

    let wat = lower_wat(&zir, &interner, AtomTable::default(), WasmHost::Standalone)?;
    assert!(
        wat.contains("f64.lt") && !wat.contains("f32.lt"),
        "expected mixed f32 < f64 to widen to f64.lt:\n{wat}"
    );
    assert!(
        wat.contains("i64.gt_u"),
        "expected $range_get to use unsigned i64.gt_u bounds check"
    );
    let wasm = compile_wasm(&zir, &interner, AtomTable::default(), WasmHost::Standalone)?;
    assert!(wasm.starts_with(b"\0asm"));
    Ok(())
}

/// GPU-1: Ozaki II verifier must reject `k_max * (max_m / 2)^2 >= 2^accum_bits`, and SPIR-V
/// residue emitter must avoid signed `-acc` UB on `INT_MIN`.
#[test]
fn gpu01_ozaki_verifier_rejects_accum_overflow_and_spirv_avoids_int_min_ub() -> Res {
    let invs = compute_garner_inverses(&OZAKI_MODULI_16);
    let cert_bytes = include_bytes!("../src/gpu/ozaki2.cert").to_vec();
    let bad_spec = OzakiCertSpec {
        sku: OzakiSku::HopperSm90,
        alphabet: OzakiAlphabet::Int8,
        moduli: OZAKI_MODULI_16.to_vec(),
        garner_invs: invs.clone(),
        k_max: OZAKI_K_MAX_OVERFLOW,
        retention_bits: OZAKI_RETENTION_BITS,
    };
    let res = verify_ozaki_cert_with(&bad_spec, || Ok(cert_bytes.clone()));
    assert_eq!(res, Err(TiledGpuError::InsufficientDynamicRange));

    let ok_spec = OzakiCertSpec {
        sku: OzakiSku::HopperSm90,
        alphabet: OzakiAlphabet::Int8,
        moduli: OZAKI_MODULI_16.to_vec(),
        garner_invs: invs,
        k_max: OZAKI_K_MAX_SAFE,
        retention_bits: OZAKI_RETENTION_BITS,
    };
    let cert = verify_ozaki_cert_with(&ok_spec, || Ok(cert_bytes))?;
    let glsl = emit_spirv_tiled_shader(
        &TiledKernelSpec::default(),
        SpirvTiledKind::OzakiResidueGemm { modulus: 251 },
        Some(&cert),
    )?;
    assert!(
        glsl.contains("0u - uint(acc)") && !glsl.contains("? -acc : acc"),
        "expected unsigned negation in SPIR-V Ozaki residue shader:\n{glsl}"
    );
    Ok(())
}
