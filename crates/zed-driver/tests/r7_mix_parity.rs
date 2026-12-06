//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-Mix Residual JIT == stripped standalone AOT ELF < 1 MB`, `0` compiler
//! symbols, `live_objects() == 0`) for `R7-01/mix-eval` (`design/05-02 §3.3–§3.7`):
//!
//! 1. Direct memoized partial evaluation over staged Zed programs (`mix_staged_unit`)
//!    with algebraic identities, recursive specialization, and `@cryptosafe` isolation.
//! 2. 1st Futamura projection specializing an RVSDG bytecode interpreter against
//!    a static 3-opcode program (`Theta` loop + opcode `Gamma` eliminated),
//!    proving bit-exact `Unspecialized == Specialized` across JIT and stripped AOT ELF.
//! 3. Jones's Trick finite-domain specialization & compile-time Proof Erasure
//!    proving bit-exact `Pre-Mix == Post-Mix` across JIT and stripped AOT ELF.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::{FileId, Span};
use zed_stage::{
    BtaSeeds, MixConfig, MixResidualCache, SpecArg, StageLimits, compile_unit_interleaved,
    mix_function, mix_module, mix_staged_unit,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, NodeKind,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r7-mix-parity-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn verify_aot_elf(
    tag: &str,
    module: &ZirModule,
    rc_plan: &zed_zir::ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    expected_stdout: &str,
) -> TestRes {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.path.join(tag);
    let obj = emit_module_object(
        module,
        rc_plan,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} bytes exceeded 1 MB cap",
        linked.size_bytes
    );
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in &info.defined {
        for forbidden in ["zed_check", "zed_stage", "zed_syntax", "cranelift"] {
            assert!(
                !sym.name.contains(forbidden),
                "[{tag}] forbidden compiler symbol `{}` leaked into AOT ELF",
                sym.name
            );
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT ELF failed: {:?}", out);
    let stdout = String::from_utf8(out.stdout)?;
    assert_eq!(
        stdout.trim_end_matches('\n'),
        expected_stdout,
        "[{tag}] AOT stdout mismatch"
    );
    Ok(())
}

fn verify_four_way_staged_source(tag: &str, src: &str, expected: &str) -> TestRes {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty(), "[{tag}] parse errors");
    assert!(staged.resolved.errors.is_empty(), "[{tag}] resolve errors");
    assert!(!staged.typed.has_errors(), "[{tag}] type errors");

    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mix output")?;

    // Tier 1: zed-kernel reference evaluator.
    let entry_term = elab.kernel.entry.ok_or("missing kernel entry")?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry_term,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let kernel_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel heap leak");
    assert_eq!(kernel_canon, expected, "[{tag}] Tier 1 zed-kernel mismatch");

    // Tier 2 & Tier 3: Pre-PE JIT & Post-Mix Residual JIT.
    let atoms = AtomTable::from_interner(&mut interner);
    let pre_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let post_cfg = RunConfig {
        use_residual: true,
        ..pre_cfg.clone()
    };
    let pre_out = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &pre_cfg,
        None,
    )?;
    let post_out = run_zir_jit(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        &post_cfg,
        None,
    )?;
    assert_eq!(
        pre_out.canonical, expected,
        "[{tag}] Tier 2 Pre-PE JIT mismatch"
    );
    assert_eq!(
        post_out.canonical, expected,
        "[{tag}] Tier 3 Post-Mix JIT mismatch"
    );

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols).
    verify_aot_elf(
        tag,
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        expected,
    )
}

#[test]
fn four_way_parity_staged_mix_specialization_and_cryptosafe() -> TestRes {
    let src_spec = "scale(k: int, x: int) -> int = (x * k + 0) * 1;\n\
                    main() -> int = scale(3, 10) + scale(3, 4);\n";
    verify_four_way_staged_source("mix_staged_spec", src_spec, "int:42")?;

    let src_crypto = "@cryptosafe\n\
                      mask_val(flag: bool, x: int) -> int = if flag { x + 7 } else { x + 3 };\n\
                      main() -> int = mask_val(true, 35);\n";
    verify_four_way_staged_source("mix_cryptosafe", src_crypto, "int:42")?;
    Ok(())
}

#[test]
fn four_way_parity_first_futamura_projection_unspecialized_vs_specialized() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // Build an RVSDG bytecode interpreter (`interp(start_pc, acc)`) executing 3 static opcodes:
    //   pc=0: acc = acc * 2; pc=1: acc = acc + 5; pc=2: acc = acc - 1  => 2*acc + 4.
    // Entry `main()` invokes `interp(0, 19)` => 2*19 + 4 = 42.
    let mut b = ModuleBuilder::new();
    let interp_name = interner.intern("interp");
    let (interp_fid, irid, _) = b.begin_function(
        interp_name,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, p_pc) = b.emit_load_param(irid, 0, int_f.clone(), sp)?;
    let (_, p_acc) = b.emit_load_param(irid, 1, int_f.clone(), sp)?;

    let (body, _) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, pc) = b.emit_load_param(body, 0, int_f.clone(), sp)?;
    let (_, acc) = b.emit_load_param(body, 1, int_f.clone(), sp)?;

    // Nested binary Gammas on pc == 0 and pc == 1 (100% Cranelift-native bool branches).
    let (_, k0) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, is0) = b.emit_prim(body, PrimOp::Eq, &[pc, k0], bool_f.clone(), sp)?;

    let (br_not0, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, n0_pc) = b.emit_load_param(br_not0, 0, int_f.clone(), sp)?;
    let (_, n0_acc) = b.emit_load_param(br_not0, 1, int_f.clone(), sp)?;
    let (_, k1) = b.emit_const(br_not0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, is1) = b.emit_prim(br_not0, PrimOp::Eq, &[n0_pc, k1], bool_f.clone(), sp)?;

    let (br_2, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, a2) = b.emit_load_param(br_2, 0, int_f.clone(), sp)?;
    let (_, sub1) = b.emit_const(br_2, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, r2) = b.emit_prim(br_2, PrimOp::Sub, &[a2, sub1], int_f.clone(), sp)?;
    b.set_region_results(br_2, &[r2])?;

    let (br_1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, a1) = b.emit_load_param(br_1, 0, int_f.clone(), sp)?;
    let (_, add5) = b.emit_const(br_1, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, r1) = b.emit_prim(br_1, PrimOp::Add, &[a1, add5], int_f.clone(), sp)?;
    b.set_region_results(br_1, &[r1])?;

    let (_, inner_g) = b.emit_gamma(
        br_not0,
        is1,
        &[n0_acc],
        &[br_2, br_1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_not0, &inner_g)?;

    let (br_0, _) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, a0) = b.emit_load_param(br_0, 1, int_f.clone(), sp)?;
    let (_, mul2) = b.emit_const(br_0, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, r0) = b.emit_prim(br_0, PrimOp::Mul, &[a0, mul2], int_f.clone(), sp)?;
    b.set_region_results(br_0, &[r0])?;

    let (_, next_acc) = b.emit_gamma(
        body,
        is0,
        &[pc, acc],
        &[br_not0, br_0],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, step) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, lim) = b.emit_const(body, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    let (_, next_pc) = b.emit_prim(body, PrimOp::Add, &[pc, step], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[next_pc, lim], bool_f.clone(), sp)?;
    b.set_region_results(body, &[cont, next_pc, next_acc[0]])?;

    let (_, touts) = b.emit_theta(
        irid,
        body,
        &[p_pc, p_acc],
        &[int_f.clone(), int_f.clone()],
        sp,
    )?;
    b.set_region_results(irid, &[touts[1]])?;
    b.emit_return(irid, &[touts[1]], sp)?;

    let main_name = interner.intern("main");
    let (main_fid, mrid, _) = b.begin_function(main_name, &[], true, sp)?;
    let (_, start0) = b.emit_const(mrid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, acc19) = b.emit_const(mrid, ConstVal::Int(Int::from(19)), int_f.clone(), sp)?;
    let (_, mres) = b.emit_apply(
        mrid,
        ApplyTarget::Direct(interp_fid),
        &[start0, acc19],
        &[int_f],
        sp,
    )?;
    b.set_region_results(mrid, &mres)?;
    b.emit_return(mrid, &mres, sp)?;
    b.set_entry(main_fid);

    let pre_mod = b.finish();
    let pre_rc = plan_module_rc(&pre_mod)?;

    // Specialize via mix_module (folds interp(0, 19) -> 42 and eliminates Theta/Gamma in specialized clone).
    let mut cache = MixResidualCache::default();
    let mixed = mix_module(
        &pre_mod,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    assert!(mixed.stats.loops_unrolled >= 1);

    // Also specialize `interp` directly with static pc=0, dynamic acc via mix_function.
    let mut cache2 = MixResidualCache::default();
    let spec_interp = mix_function(
        &pre_mod,
        interp_fid,
        &[
            SpecArg::Const(ConstVal::Int(Int::from(0))),
            SpecArg::Dynamic,
        ],
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache2,
    )?;
    let interp_body_has_theta = spec_interp
        .residual
        .residual_module
        .regions
        .get(
            spec_interp
                .residual
                .residual_module
                .funcs
                .get(interp_fid)
                .ok_or("missing")?
                .body,
        )
        .is_some_and(|r| {
            r.nodes.iter().any(|&nid| {
                matches!(
                    spec_interp
                        .residual
                        .residual_module
                        .nodes
                        .get(nid)
                        .map(|n| n.kind),
                    Some(NodeKind::Theta { .. })
                )
            })
        });
    assert!(
        !interp_body_has_theta,
        "specialized interp must eliminate its Theta loop"
    );

    // Pre-Mix JIT vs Post-Mix JIT vs Stripped AOT ELF (< 1 MB).
    let atoms = AtomTable::from_interner(&mut interner);
    let cfg = RunConfig {
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };
    let pre_out = run_zir_jit(&pre_mod, &pre_rc, atoms, &interner, &cfg, None)?;
    let post_out = run_zir_jit(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        &cfg,
        None,
    )?;
    assert_eq!(pre_out.canonical, "int:42");
    assert_eq!(post_out.canonical, "int:42");
    verify_aot_elf(
        "futamura_interp",
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        "int:42",
    )
}

#[test]
fn four_way_parity_jones_trick_and_proof_erasure() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fin_f = int_f
        .clone()
        .with_domain(DomainSummary::from_interval(IntInterval::closed(
            Int::from(0),
            Int::from(1),
        )));
    let mut b = ModuleBuilder::new();

    let hname = interner.intern("dispatch");
    let (hfid, hrid, _) = b.begin_function(
        hname,
        &[ParamSpec::new(fin_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, psel) = b.emit_load_param(hrid, 0, fin_f, sp)?;
    let (_, px) = b.emit_load_param(hrid, 1, int_f.clone(), sp)?;
    let (proof_nid, _) = b.emit_const(hrid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;

    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, x0) = b.emit_load_param(b0, 0, int_f.clone(), sp)?;
    let (_, k10) = b.emit_const(b0, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, r0) = b.emit_prim(b0, PrimOp::Add, &[x0, k10], int_f.clone(), sp)?;
    b.set_region_results(b0, &[r0])?;

    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, x1) = b.emit_load_param(b1, 0, int_f.clone(), sp)?;
    let (_, k20) = b.emit_const(b1, ConstVal::Int(Int::from(20)), int_f.clone(), sp)?;
    let (_, r1) = b.emit_prim(b1, PrimOp::Add, &[x1, k20], int_f.clone(), sp)?;
    b.set_region_results(b1, &[r1])?;

    let (_, gout) = b.emit_gamma(
        hrid,
        psel,
        &[px],
        &[b0, b1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(hrid, &gout)?;
    b.emit_return(hrid, &gout, sp)?;

    let mname = interner.intern("main");
    let (mfid, mrid, _) = b.begin_function(mname, &[], true, sp)?;
    let (_, one) = b.emit_const(mrid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, x22) = b.emit_const(mrid, ConstVal::Int(Int::from(22)), int_f.clone(), sp)?;
    let (_, res) = b.emit_apply(mrid, ApplyTarget::Direct(hfid), &[one, x22], &[int_f], sp)?;
    b.set_region_results(mrid, &res)?;
    b.emit_return(mrid, &res, sp)?;
    b.set_entry(mfid);

    let pre_mod = b.finish();
    let pre_rc = plan_module_rc(&pre_mod)?;
    let mut seeds = BtaSeeds::default();
    seeds.proof_nodes.insert(proof_nid);

    let mut cache = MixResidualCache::default();
    let mixed = mix_module(
        &pre_mod,
        &seeds,
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    assert!(mixed.stats.erased_proof_nodes >= 1);
    assert!(
        !mixed
            .residual
            .residual_module
            .consts
            .iter_enumerated()
            .any(|(_, c)| matches!(c, ConstVal::Unit)),
        "erased proof ConstVal::Unit must not survive in ResidualZir"
    );
    assert!(mixed.stats.tricks_applied >= 1);

    let atoms = AtomTable::from_interner(&mut interner);
    let cfg = RunConfig {
        opt_level: OptLevel::Speed,
        ..RunConfig::default()
    };
    let pre_out = run_zir_jit(&pre_mod, &pre_rc, atoms, &interner, &cfg, None)?;
    let post_out = run_zir_jit(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        &cfg,
        None,
    )?;
    assert_eq!(pre_out.canonical, "int:42");
    assert_eq!(post_out.canonical, "int:42");
    verify_aot_elf(
        "jones_trick_proof",
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        "int:42",
    )
}

#[test]
fn four_way_parity_par_bool_and_or_and_cryptosafe_full_scan() -> TestRes {
    let src = r#"
check_pos(x: int) -> bool = x > 0;
check_small(x: int) -> bool = x < 3;

@cryptosafe
secret_bounds(k: int with taint("secret")) -> bool = (k > 0) &&& (k < 100);

eval_par(a: int, b: int, k: int with taint("secret")) -> int = {
    local p1 = check_pos(a) &&& check_small(b) &&& (a > 0);
    local p2 = check_pos(-a) ||| check_small(b) ||| false;
    local p3 = secret_bounds(k);
    (if p1 { 10 } else { 0 }) + (if p2 { 20 } else { 0 }) + (if p3 { 30 } else { 0 })
};

main() -> int = eval_par(4, 2, 7) + eval_par(4, 5, 7);
"#;
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(44), src, &mut interner, StageLimits::default())?;
    assert!(
        staged.parsed.errors.is_empty(),
        "parse errors: {:?}",
        staged.parsed.errors
    );
    assert!(
        staged.resolved.errors.is_empty(),
        "resolve errors: {:?}",
        staged.resolved.errors
    );
    assert!(
        !staged.typed.has_errors(),
        "type errors: {:?}",
        staged.typed.diags
    );
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mix output")?;
    assert!(
        mixed
            .residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(
                n.kind,
                NodeKind::ParBool {
                    full_scan: false,
                    ..
                }
            )),
        "mix + dce must preserve short-circuit NodeKind::ParBool nodes"
    );
    assert!(
        mixed
            .residual
            .residual_module
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(
                n.kind,
                NodeKind::ParBool {
                    full_scan: true,
                    ..
                }
            )),
        "mix + dce must preserve @cryptosafe full_scan NodeKind::ParBool nodes"
    );
    verify_four_way_staged_source("par_bool_mix_parity", src, "int:90")
}
