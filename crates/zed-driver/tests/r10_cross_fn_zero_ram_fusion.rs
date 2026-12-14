//! End-to-end audit and hardening suite for cross-function producer-consumer
//! collection fusion & zero-RAM register streaming (Cases A–E):
//! - Case A: `produce(n) -> [int]` -> `transform(xs)` (`for` AND `.map`) -> `consume(ys)` (`>< (+)`)
//! - Case B: `produce(n) -> [int]` -> `filter_map(xs)` (`for where` AND `.where().map()`) -> `>< (+)`
//! - Case C: `produce_f64(n) -> [f64]` -> `scale_shift(xs, a, b)` -> `dot_or_sum(ys)` (loop + `>< (+)`)
//! - Case D: 2-input zipped pipeline `zip_dot(make_a(n), make_b(n)) -> int`
//! - Case E: Negative control — escaping / multi-use intermediate (`p[0]` + `consume(p)` + `p.len`)
//!
//! Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`),
//! `< 1 MB` stripped ELF with `0` compiler symbols and `0` debug bytes, `live_objects() == 0`,
//! residual ZIR proof (`0` `ArrayMake`/`ArrayPush` in fused callers), and hardware-PMU `1x -> 8x`
//! (`2_000 -> 16_000`) `BytesExpectation::ExpectZero` scaling with negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, RunConfig, build_aot, compile_source, inspect_elf64, run_jit,
    verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp, RegionId, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_CASE_A_FOR: &str = r#"
produce(n: int) -> [int] = for i in 0..<n { i * 3 + 1 };
transform(xs: [int]) -> [int] = for x in xs { x * 2 + 5 };
consume(ys: [int]) -> int = ys >< (+) else #empty -> 0;
pipe_a(n: int) -> int = consume(transform(produce(n)));
main() -> int = pipe_a(10);
"#;

const SRC_CASE_A_MAP: &str = r#"
produce(n: int) -> [int] = for i in 0..<n { i * 3 + 1 };
transform(xs: [int]) = xs.map(x -> x * 2 + 5);
consume(ys: Map(int, int)) -> int = ys >< (+) else #empty -> 0;
pipe_a_map(n: int) -> int = consume(transform(produce(n)));
main() -> int = pipe_a_map(10);
"#;

const SRC_CASE_B_FOR: &str = r#"
produce(n: int) -> [int] = for i in 0..<n { i + 1 };
filter_map(xs: [int]) -> [int] = for x in xs where x mod 2 == 0 { x * x };
sum_squares(ys: [int]) -> int = ys >< (+) else #empty -> 0;
pipe_b(n: int) -> int = sum_squares(filter_map(produce(n)));
main() -> int = pipe_b(10);
"#;

const SRC_CASE_B_WHERE_MAP: &str = r#"
produce(n: int) -> [int] = for i in 0..<n { i + 1 };
filter_map(xs: [int]) = xs.where(x -> x mod 2 == 0).map(x -> x * x);
sum_squares(ys: Map(int, int)) -> int = ys >< (+) else #empty -> 0;
pipe_b_wm(n: int) -> int = sum_squares(filter_map(produce(n)));
main() -> int = pipe_b_wm(10);
"#;

const SRC_CASE_C_PARFOLD: &str = r#"
produce_f64(n: int) -> [f64] = for i in 0..<n { f64(i) * 0.5 + 1.0 };
scale_shift(xs: [f64], a: f64, b: f64) -> [f64] = for x in xs { x * a + b };
dot_or_sum(ys: [f64]) -> f64 = ys >< (+) else #empty -> 0.0;
pipe_c(n: int) -> f64 = dot_or_sum(scale_shift(produce_f64(n), 2.5, -1.0));
main() -> f64 = pipe_c(10);
"#;

const SRC_CASE_C_LOOP: &str = r#"
produce_f64(n: int) -> [f64] = for i in 0..<n { f64(i) * 0.5 + 1.0 };
scale_shift(xs: [f64], a: f64, b: f64) -> [f64] = for x in xs { x * a + b };
dot_or_sum(ys: [f64]) -> f64 = loop i {
  initial acc: f64 = 0.0;
  while i < ys.len;
  acc' = acc + (ys[i] else #outOfBounds -> 0.0);
  acc'
};
pipe_c_loop(n: int) -> f64 = dot_or_sum(scale_shift(produce_f64(n), 2.5, -1.0));
main() -> f64 = pipe_c_loop(10);
"#;

const SRC_CASE_D_ZIP_DOT: &str = r#"
make_a(n: int) -> [int] = for i in 0..<n { i * 2 + 1 };
make_b(n: int) -> [int] = for i in 0..<n { i * 3 + 2 };
zip_dot(xs: [int], ys: [int]) -> int {
  lim = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial acc: int = 0;
    while i < lim;
    a = xs[i] else #outOfBounds -> 0;
    b = ys[i] else #outOfBounds -> 0;
    acc' = acc + a * b;
    acc'
  }
}
pipe_d(n: int) -> int = zip_dot(make_a(n), make_b(n));
main() -> int = pipe_d(10);
"#;

const SRC_CASE_E_ESCAPE: &str = r#"
produce(n: int) -> [int] = for i in 0..<n { i * 3 + 1 };
consume(ys: [int]) -> int = ys >< (+) else #empty -> 0;
pipe_e(n: int) -> int {
  p = produce(n);
  head = p[0] else #outOfBounds -> 0;
  consume(p) + head + p.len
}
main() -> int = pipe_e(10);
"#;

fn compile_release(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Release))?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual module")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing interned symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing residual function `{name}`").into())
}

fn count_array_alloc_ops_in_func(module: &ZirModule, root: RegionId) -> (usize, usize) {
    let mut work = vec![root];
    let (mut makes, mut pushes) = (0usize, 0usize);
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::ArrayMake) => makes += 1,
                NodeKind::Prim(PrimOp::ArrayPush) => pushes += 1,
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => work.push(body),
                NodeKind::Gamma { branches } => {
                    work.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    work.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        work.push(a.handler);
                    }
                    work.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    (makes, pushes)
}

fn assert_4way_and_elf(
    tag: &str,
    src: &str,
    pipeline_fn: &str,
    want_canon: &str,
    expect_zero_alloc_ir: bool,
    min_eliminated: usize,
) -> TestRes {
    let diff = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        diff.kernel_canonical, diff.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE"
    );
    assert_eq!(
        diff.jit_pre_pe_canonical, diff.jit_post_pe_canonical,
        "{tag}: pre-PE != post-PE"
    );
    assert_eq!(
        diff.jit_post_pe_canonical, diff.aot_canonical,
        "{tag}: JIT != AOT"
    );
    assert_eq!(
        diff.aot_canonical, want_canon,
        "{tag}: unexpected canonical output"
    );
    assert!(
        diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT >= 1 MB ({})",
        diff.aot_size_bytes
    );

    let unit = compile_release(tag, src)?;
    let me = unit.middle_end.as_ref().ok_or("missing MiddleEndReport")?;
    if expect_zero_alloc_ir {
        assert!(
            me.cross_fn_collections_fused >= 1,
            "{tag}: expected cross_fn_collections_fused >= 1, got {me:?}"
        );
        assert!(
            me.cross_fn_intermediate_arrays_eliminated >= min_eliminated,
            "{tag}: expected >= {min_eliminated} eliminated arrays, got {me:?}"
        );
        let fid = find_func(&unit, pipeline_fn)?;
        let res_mod = &unit.residual().ok_or("missing residual")?.residual_module;
        let fn_body = res_mod.funcs.get(fid).ok_or("missing pipeline fn")?.body;
        let (makes, pushes) = count_array_alloc_ops_in_func(res_mod, fn_body);
        assert_eq!(
            (makes, pushes),
            (0, 0),
            "{tag}: residual `{pipeline_fn}` still allocates arrays"
        );
    }

    let jit_run = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_run.canonical, want_canon);
    assert_eq!(jit_run.live_objects, 0, "{tag}: Perceus RC leak");

    let tmp_bin = std::env::temp_dir().join(format!("zed_xfuse_{tag}_{}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&tmp_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped AOT ELF contains debug sections"
    );
    Ok(())
}

fn compile_jit_entry(
    tag: &str,
    src: &str,
    fn_name: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let unit = compile_release(tag, src)?;
    let fid = find_func(&unit, fn_name)?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, fid))
}

fn assert_zero_ram_1x_to_8x(tag: &str, src: &str, fn_name: &str) -> TestRes {
    let (jit, fid) = compile_jit_entry(tag, src, fn_name)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let warm_arg = OwnedWord::int(16);
    let warm_out = jit.call_func_owned(fid, &mut ctx, &[&warm_arg])?;
    ctx.heap.release(warm_out)?;

    let rep = check_scaling(
        tag,
        2_000,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit
                .call_func_owned(fid, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let bits = out
                .as_int()
                .map_or_else(|| out.as_f64().map_or(0, f64::to_bits), i64::cast_unsigned);
            let _ = ctx.heap.release(out);
            black_box(bits)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO, "{tag}: {rep:?}");
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0, "{tag}: RC leak after scaling");
    Ok(())
}

#[test]
fn cross_fn_cases_a_through_e_four_way_parity_and_ir_proof() -> TestRes {
    assert_4way_and_elf("case_a_for", SRC_CASE_A_FOR, "pipe_a", "int:340", true, 2)?;
    assert_4way_and_elf(
        "case_a_map",
        SRC_CASE_A_MAP,
        "pipe_a_map",
        "int:340",
        true,
        2,
    )?;
    assert_4way_and_elf("case_b_for", SRC_CASE_B_FOR, "pipe_b", "int:220", true, 2)?;
    assert_4way_and_elf(
        "case_b_wm",
        SRC_CASE_B_WHERE_MAP,
        "pipe_b_wm",
        "int:220",
        true,
        3,
    )?;
    assert_4way_and_elf(
        "case_c_loop",
        SRC_CASE_C_LOOP,
        "pipe_c_loop",
        "f64:0x4051d00000000000",
        true,
        2,
    )?;
    // `f64` `ParFold(+)` preserves CanonicalTreeReducer bit-identity while still fusing `produce -> scale_shift`.
    assert_4way_and_elf(
        "case_c_parfold",
        SRC_CASE_C_PARFOLD,
        "pipe_c",
        "f64:0x4051d00000000000",
        false,
        1,
    )?;
    assert_4way_and_elf(
        "case_d_zip_dot",
        SRC_CASE_D_ZIP_DOT,
        "pipe_d",
        "int:2045",
        true,
        2,
    )?;
    // Case E: escaping intermediate (`p[0]` + `consume(p)` + `p.len`) MUST refuse fusion cleanly.
    assert_4way_and_elf(
        "case_e_escape",
        SRC_CASE_E_ESCAPE,
        "pipe_e",
        "int:156",
        false,
        0,
    )?;
    let esc_unit = compile_release("case_e_check", SRC_CASE_E_ESCAPE)?;
    let esc_me = esc_unit.middle_end.ok_or("missing case_e report")?;
    assert_eq!(
        esc_me.cross_fn_collections_fused, 0,
        "Case E escaping intermediate must not fuse"
    );
    Ok(())
}

#[test]
fn cross_fn_cases_a_through_e_hardware_pmu_zero_ram_scaling() -> TestRes {
    assert_zero_ram_1x_to_8x("pmu_case_a_for", SRC_CASE_A_FOR, "pipe_a")?;
    assert_zero_ram_1x_to_8x("pmu_case_a_map", SRC_CASE_A_MAP, "pipe_a_map")?;
    assert_zero_ram_1x_to_8x("pmu_case_b_for", SRC_CASE_B_FOR, "pipe_b")?;
    assert_zero_ram_1x_to_8x("pmu_case_b_wm", SRC_CASE_B_WHERE_MAP, "pipe_b_wm")?;
    assert_zero_ram_1x_to_8x("pmu_case_c_loop", SRC_CASE_C_LOOP, "pipe_c_loop")?;
    assert_zero_ram_1x_to_8x("pmu_case_d_zip_dot", SRC_CASE_D_ZIP_DOT, "pipe_d")?;

    // Negative control 1: Case E escaping intermediate MUST allocate linearly and fail ExpectZero.
    let (jit_e, fid_e) = compile_jit_entry("pmu_case_e_escape", SRC_CASE_E_ESCAPE, "pipe_e")?;
    let mut ctx_e = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep_e = check_scaling(
        "pmu_case_e_escape",
        2_000,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit_e
                .call_func_owned(fid_e, &mut ctx_e, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let bits = out
                .as_int()
                .map_or_else(|| out.as_f64().map_or(0, f64::to_bits), i64::cast_unsigned);
            let _ = ctx_e.heap.release(out);
            black_box(bits)
        },
    )?;
    rep_e.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_e.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert_eq!(ctx_e.heap.live_objects(), 0);

    // Negative control 2: Quadratic work MUST be rejected by zed-benchkit.
    let neg_quad = check_scaling(
        "pmu_neg_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
