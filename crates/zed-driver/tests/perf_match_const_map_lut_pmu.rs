//! Compiler Speed Wave P1: CLIF verification, 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! `@cryptosafe` barrier preservation, and Core-0 Hardware-PMU `1x -> 8x`
//! scaling + negative controls for constant total-map CMOV lowering, inline
//! `#atom` / `AtomPayload` decoding, `.rodata` LUTs, and dense `br_table`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    SyntaxMode, compile_source_with_mode, verify_differential,
};
use zed_rt::{OwnedWord, RtContext};
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};
use zed_zir::{FuncId, ModuleRcPlan, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct CompiledKernel {
    module: ZirModule,
    rc_plan: ModuleRcPlan,
    atoms: zed_codegen::AtomTable,
    fid: FuncId,
}

fn compile_kernel(src: &str, entry_name: &str) -> Result<CompiledKernel, Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "perf_match_const_map_lut_pmu.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(zed_driver::DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let (opt_mod, _) = zed_driver::middle_end::optimize_residual(
        &mixed.residual.residual_module,
        &interner,
        MiddleEndLevel::Release,
    )?;
    let (module, rc_plan) = opt_mod.unwrap_or_else(|| {
        (
            mixed.residual.residual_module.clone(),
            mixed.residual.residual_rc_plan.clone(),
        )
    });
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(entry_name))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    Ok(CompiledKernel {
        module,
        rc_plan,
        atoms: cu.atoms,
        fid,
    })
}

fn compile_jit_with_opt(
    k: &CompiledKernel,
    opt_level: OptLevel,
    enable_proof_opts: bool,
) -> Result<JitModule, Box<dyn Error>> {
    Ok(JitModule::compile(
        &k.module,
        &k.rc_plan,
        JitConfig {
            opt_level,
            enable_proof_opts,
            atoms: k.atoms,
        },
    )?)
}

fn assert_four_way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: Pre-PE JIT != Post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: Post-PE JIT != AOT ELF"
    );
    assert_eq!(rep.aot_canonical, want_canon, "{tag}: canonical mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} bytes >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    Ok(())
}

const CONST_MAP_2ARM_SRC: &str = r#"
sign_of(op: #ins | #del) -> int = {
    m = { #ins -> 1, #del -> -1 };
    m[op]
};

hot_sign(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    op = if i mod 2 == 0 { #ins } else { #del };
    acc' = acc + sign_of(op) + (if i mod 3 == 0 { sign_of(#ins) } else { 0 });
}.acc;

main() -> int = hot_sign(12);
"#;

const ATOM_8ARM_LUT_SRC: &str = r#"
enum_weight(k: #k0 | #k1 | #k2 | #k3 | #k4 | #k5 | #k6 | #k7) -> int = match k {
    #k0 -> 3,
    #k1 -> 7,
    #k2 -> 11,
    #k3 -> 13,
    #k4 -> 17,
    #k5 -> 19,
    #k6 -> 23,
    #k7 -> 29,
};

pick_atom(r: int) -> #k0 | #k1 | #k2 | #k3 | #k4 | #k5 | #k6 | #k7 = match r {
    0 -> #k0,
    1 -> #k1,
    2 -> #k2,
    3 -> #k3,
    4 -> #k4,
    5 -> #k5,
    6 -> #k6,
    _ -> #k7,
};

hot_atom_lut(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + enum_weight(pick_atom(i mod 8));
}.acc;

main() -> int = hot_atom_lut(16);
"#;

const INT_16ARM_BR_TABLE_SRC: &str = r#"
dispatch16(op: int, x: int) -> int = match op {
    0 -> x + 1,
    1 -> x + 3,
    2 -> x * 2,
    3 -> x - 5,
    4 -> x + 7,
    5 -> x * 3 + 1,
    6 -> x - 2,
    7 -> x + 11,
    8 -> x * 2 - 3,
    9 -> x + 13,
    10 -> x - 7,
    11 -> x + 17,
    12 -> x * 3 - 2,
    13 -> x + 19,
    14 -> x - 11,
    15 -> x + 23,
    _ -> x,
};

hot_br_table(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + dispatch16(i mod 16, i mod 7);
}.acc;

main() -> int = hot_br_table(32);
"#;

const ADT_AND_FIELD_SWITCH_SRC: &str = r#"
eval_node(e: #lit(int) | #neg(int) | #dbl(int) | #inc(int)) -> int = match e {
    #lit(v) -> v,
    #neg(v) -> -v,
    #dbl(v) -> v * 2,
    #inc(v) -> v + 1,
};

rec_tag_score(r: { tag: #a | #b | #c, v: int }) -> int = match r.tag {
    #a -> r.v + 10,
    #b -> r.v + 20,
    #c -> r.v + 30,
};

tup_tag_score(t: (#a | #b | #c, int)) -> int = match t[0] {
    #a -> 1,
    #b -> 2,
    #c -> 3,
};

main() -> int = {
    x = 5;
    eval_node(#lit(x))
        + eval_node(#neg(x))
        + eval_node(#dbl(x))
        + eval_node(#inc(x))
        + rec_tag_score({ .tag = #b; .v = x; })
        + tup_tag_score((#c, x))
};
"#;

const CRYPTOSAFE_SWITCH_SRC: &str = r#"
@cryptosafe
ct_map(k: int) -> int = match k {
    0 -> 11,
    1 -> 22,
    2 -> 33,
    3 -> 44,
    4 -> 55,
    5 -> 66,
    6 -> 77,
    7 -> 88,
    _ -> 0,
};

main() -> int = ct_map(3);
"#;

const SPARSE_4ARM_CMOV_SRC: &str = r#"
sparse_code(k: int) -> int = match k {
    10 -> 101,
    1000 -> 202,
    50000 -> 303,
    999999 -> 404,
    _ -> -1,
};

main() -> int =
    sparse_code(10) + sparse_code(1000) + sparse_code(50000)
        + sparse_code(999999) + sparse_code(7);
"#;

#[test]
fn clif_zero_user_atom_id_cmov_lut_br_table_and_cryptosafe_barrier() -> TestRes {
    // 1. 2-arm constant total-map `{ #ins -> 1, #del -> -1 }`: zero user_atom_id, branchless select.
    let k_map = compile_kernel(CONST_MAP_2ARM_SRC, "hot_sign")?;
    let clif_map = dump_module_clif(
        &k_map.module,
        &k_map.rc_plan,
        k_map.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif_map.contains("zed_jit_user_atom_id"),
        "constant map CLIF must not call zed_jit_user_atom_id:\n{clif_map}"
    );
    assert!(
        clif_map.contains("select"),
        "2-arm constant map CLIF must lower via branchless select:\n{clif_map}"
    );

    // 2. 4-arm sparse int switch: lowers to branchless select (CMOV) even with huge span.
    let k_sparse = compile_kernel(SPARSE_4ARM_CMOV_SRC, "sparse_code")?;
    let clif_sparse = dump_module_clif(
        &k_sparse.module,
        &k_sparse.rc_plan,
        k_sparse.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif_sparse.contains("select"),
        "4-arm sparse switch must lower via branchless select:\n{clif_sparse}"
    );
    assert!(
        !clif_sparse.contains("br_table"),
        "4-arm sparse switch must not emit br_table:\n{clif_sparse}"
    );

    // 3. 8-arm #atom enum switch: zero user_atom_id, .rodata LUT (symbol_value + load).
    let k_atom = compile_kernel(ATOM_8ARM_LUT_SRC, "hot_atom_lut")?;
    let clif_atom = dump_module_clif(
        &k_atom.module,
        &k_atom.rc_plan,
        k_atom.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif_atom.contains("zed_jit_user_atom_id"),
        "8-arm #atom LUT CLIF must not call zed_jit_user_atom_id:\n{clif_atom}"
    );
    assert!(
        clif_atom.contains("symbol_value") && clif_atom.contains("load.i64"),
        "8-arm #atom LUT CLIF must emit .rodata symbol_value + load.i64:\n{clif_atom}"
    );

    // 4. 16-arm dense int switch with non-constant arms: emits br_table.
    let k_br = compile_kernel(INT_16ARM_BR_TABLE_SRC, "hot_br_table")?;
    let clif_br = dump_module_clif(
        &k_br.module,
        &k_br.rc_plan,
        k_br.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif_br.contains("br_table"),
        "16-arm dense int switch must emit br_table:\n{clif_br}"
    );

    // 5. ADT AtomPayload + record/tuple field #atom switches: zero zed_jit_user_atom_id.
    let k_adt = compile_kernel(ADT_AND_FIELD_SWITCH_SRC, "main")?;
    let clif_adt = dump_module_clif(
        &k_adt.module,
        &k_adt.rc_plan,
        k_adt.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif_adt.contains("zed_jit_user_atom_id"),
        "ADT/record/tuple #atom switch CLIF must not call zed_jit_user_atom_id:\n{clif_adt}"
    );

    // 6. @cryptosafe barrier: NEVER emit br_table or secret-indexed .rodata LUT loads.
    let k_ct = compile_kernel(CRYPTOSAFE_SWITCH_SRC, "ct_map")?;
    let clif_ct = dump_module_clif(
        &k_ct.module,
        &k_ct.rc_plan,
        k_ct.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        !clif_ct.contains("br_table"),
        "@cryptosafe switch must NEVER emit br_table:\n{clif_ct}"
    );
    assert!(
        !clif_ct.contains("symbol_value"),
        "@cryptosafe switch must NEVER emit .rodata LUT symbol_value:\n{clif_ct}"
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_all_match_and_const_map_forms() -> TestRes {
    assert_four_way("const_map_2arm", CONST_MAP_2ARM_SRC, "int:4")?;
    assert_four_way("atom_8arm_lut", ATOM_8ARM_LUT_SRC, "int:244")?;
    assert_four_way("int_16arm_br_table", INT_16ARM_BR_TABLE_SRC, "int:250")?;
    assert_four_way("adt_and_field_switch", ADT_AND_FIELD_SWITCH_SRC, "int:44")?;
    assert_four_way("cryptosafe_switch", CRYPTOSAFE_SWITCH_SRC, "int:44")?;
    assert_four_way("sparse_4arm_cmov", SPARSE_4ARM_CMOV_SRC, "int:1009")?;
    Ok(())
}

fn run_kernel_once(jit: &JitModule, fid: FuncId, n: i64) -> i64 {
    let mut ctx = RtContext::new(256);
    let arg = OwnedWord::int(black_box(n));
    let w = jit
        .call_func_owned(fid, &mut ctx, &[&arg])
        .unwrap_or_else(|_| OwnedWord::int(0));
    let v = w.as_int().unwrap_or(0);
    let _ = ctx.heap.release(w);
    assert_eq!(ctx.heap.live_objects(), 0);
    black_box(v)
}

#[test]
fn pmu_zero_alloc_linear_scaling_and_opt_speedup() -> TestRes {
    // 1. 2-arm constant total-map `{ #ins -> 1, #del -> -1 }`: 0->0 B, linear scaling, opt speedup.
    let k_map = compile_kernel(CONST_MAP_2ARM_SRC, "hot_sign")?;
    let jit_map_opt = compile_jit_with_opt(&k_map, OptLevel::Speed, true)?;
    let jit_map_noopt = compile_jit_with_opt(&k_map, OptLevel::Fast, false)?;
    assert_eq!(run_kernel_once(&jit_map_opt, k_map.fid, 12), 4);
    assert_eq!(run_kernel_once(&jit_map_noopt, k_map.fid, 12), 4);

    let rep_map_opt = check_scaling(
        "const_map_2arm_cmov_opt",
        4_096,
        3,
        |n| n as i64,
        |&n| run_kernel_once(&jit_map_opt, k_map.fid, n),
    )?;
    rep_map_opt.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_map_opt.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;

    let rep_map_noopt = check_scaling(
        "const_map_2arm_noopt",
        4_096,
        3,
        |n| n as i64,
        |&n| run_kernel_once(&jit_map_noopt, k_map.fid, n),
    )?;
    assert!(
        rep_map_opt.work_large < rep_map_noopt.work_large,
        "expected OptLevel::Speed work ({}) < OptLevel::Fast ({})",
        rep_map_opt.work_large,
        rep_map_noopt.work_large
    );

    // 2. 8-arm #atom enum .rodata LUT: 0->0 B, linear scaling.
    let k_atom = compile_kernel(ATOM_8ARM_LUT_SRC, "hot_atom_lut")?;
    let jit_atom = compile_jit_with_opt(&k_atom, OptLevel::Speed, true)?;
    assert_eq!(run_kernel_once(&jit_atom, k_atom.fid, 16), 244);
    let rep_atom = check_scaling(
        "atom_8arm_rodata_lut",
        4_096,
        3,
        |n| n as i64,
        |&n| run_kernel_once(&jit_atom, k_atom.fid, n),
    )?;
    rep_atom.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_atom.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;

    // 3. 16-arm dense int br_table: 0->0 B, linear scaling.
    let k_br = compile_kernel(INT_16ARM_BR_TABLE_SRC, "hot_br_table")?;
    let jit_br = compile_jit_with_opt(&k_br, OptLevel::Speed, true)?;
    assert_eq!(run_kernel_once(&jit_br, k_br.fid, 32), 250);
    let rep_br = check_scaling(
        "int_16arm_br_table",
        4_096,
        3,
        |n| n as i64,
        |&n| run_kernel_once(&jit_br, k_br.fid, n),
    )?;
    rep_br.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_br.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let alloc_rep = check_scaling(
        "neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { .. }) => Ok(()),
        Ok(rep) => {
            assert!(matches!(
                rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 }),
                Err(BenchError::WorkLimitExceeded { .. })
            ));
            Ok(())
        }
        Err(e) => Err(Box::new(e)),
    }
}
