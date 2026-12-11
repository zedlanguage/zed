//! Hardware-PMU `1x -> 8x` scaling benchmarks and active negative controls for
//! `zed/backend/lowzir_common.zed` + `native_x64.zed` / `native_arm64.zed`:
//! 1. `lz_validate_ir` over secret-heavy `@cryptosafe` programs with exact
//!    per-secret `Wipe` accounting (`64 -> 512` ops): `<= 9.0x`, `MustAllocate`.
//! 2. `x64_compile_fn` + `arm64_compile_fn` forced-spill chains (`max_regs = 0`,
//!    `128 -> 1024` ops) verifying `O(N)` work AND constant `spill_slots <= 3`
//!    (`<= 9.0x`, `MustAllocate`).
//! 3. `O(1)` `ExpectZero` opcode check (`<= 1.5x`, `0 -> 0 B`).
//! 4. Active negative controls proving `WorkLimitExceeded`, `SublinearLimitExceeded`,
//!    and `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_stripped(rel: &str) -> Result<String, Box<dyn Error>> {
    let raw = fs::read_to_string(repo_root().join(rel))?;
    Ok(raw
        .lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n"))
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[r9_a21_backend_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

const A21_SCALING_DRIVER: &str = r#"
mk_val_vec(n: int, col: int) -> Vec(int) {
    init_v = if col == 0 || col == 4 then 1 else 0;
    lp = loop i {
        while i < n;
        initial .out: Vec(int) = [init_v];
        prev = if i == 0 then 0 else 2 * i - 1;
        out' = if col == 0 { out.push(2).push(8) }
            else if col == 1 { out.push(prev).push(prev) }
            else if col == 4 { out.push(1).push(0) }
            else { out.push(0).push(0) };
    }.out;
    if col == 0 then lp.push(10) else if col == 1 then lp.push(2 * n - 1) else lp.push(0)
}

mk_spill_vec(n: int, col: int) -> Vec(int) =
    loop i {
        while i < n;
        initial .out: Vec(int) = [];
        v = if col == 0 { if i == 0 { 1 } else if i + 1 == n { 10 } else { 2 } }
            else if col == 1 { if i == 0 { 0 } else { i - 1 } }
            else { 0 };
        out' = out.push(v);
    }.out;

run_crypto_validate(ops: Vec(int), a0: Vec(int), a1: Vec(int), imm: Vec(int), sec: Vec(int)) -> int =
    lz_validate_ir(ops, a0, a1, imm, sec, true);

run_x64_forced_spill(ops: Vec(int), a0: Vec(int), a1: Vec(int), imm: Vec(int), sec: Vec(int)) -> int {
    img = x64_compile_fn(ops, a0, a1, imm, sec, false, 0);
    img.code.len * 100 + img.spill_slots
}

run_arm64_forced_spill(ops: Vec(int), a0: Vec(int), a1: Vec(int), imm: Vec(int), sec: Vec(int)) -> int {
    img = arm64_compile_fn(ops, a0, a1, imm, sec, false, 0);
    img.code.len * 100 + img.spill_slots
}

bench_lz_o1_valid(n: int) -> int = if lz_op_is_valid(n mod 15) { 1 } else { 0 };

main() -> int = 0;
"#;

struct BenchSyms {
    mk_val: zed_intern::SymId,
    mk_spill: zed_intern::SymId,
    val: zed_intern::SymId,
    x64: zed_intern::SymId,
    a64: zed_intern::SymId,
    o1: zed_intern::SymId,
}

struct OwnedIrFixture {
    ctx: RtContext,
    vecs: [Option<OwnedWord>; 5],
    live_baseline: u64,
}

impl Drop for OwnedIrFixture {
    fn drop(&mut self) {
        for slot in &mut self.vecs {
            if let Some(w) = slot.take() {
                let _ = self.ctx.heap.release(w);
            }
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedIrFixture leaked");
    }
}

fn compile_scaling_jit() -> Result<(JitModule, BenchSyms), Box<dyn Error>> {
    let src = format!(
        "{}\n\n{}\n\n{}\n\n{A21_SCALING_DRIVER}",
        read_stripped("zed/backend/lowzir_common.zed")?,
        read_stripped("zed/backend/native_x64.zed")?,
        read_stripped("zed/backend/native_arm64.zed")?,
    );
    let unit = compile_source_with_mode(
        "r9_a21_be_scaling.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let syms = BenchSyms {
        mk_val: unit.interner.get("mk_val_vec").ok_or("sym")?,
        mk_spill: unit.interner.get("mk_spill_vec").ok_or("sym")?,
        val: unit.interner.get("run_crypto_validate").ok_or("sym")?,
        x64: unit.interner.get("run_x64_forced_spill").ok_or("sym")?,
        a64: unit.interner.get("run_arm64_forced_spill").ok_or("sym")?,
        o1: unit.interner.get("bench_lz_o1_valid").ok_or("sym")?,
    };
    Ok((jit, syms))
}

fn make_ir_fixture(
    jit: &JitModule,
    builder_sym: zed_intern::SymId,
    n: usize,
) -> Result<OwnedIrFixture, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let n_arg = OwnedWord::int(i64::try_from(n)?);
    let mut vecs: [Option<OwnedWord>; 5] = [None, None, None, None, None];
    for (col, slot) in vecs.iter_mut().enumerate() {
        let c_arg = OwnedWord::int(i64::try_from(col)?);
        *slot = Some(jit.call_by_name_owned(builder_sym, &mut ctx, &[&n_arg, &c_arg])?);
    }
    let live_baseline = ctx.heap.live_objects();
    assert!(live_baseline > 0, "ir fixture init failed");
    Ok(OwnedIrFixture {
        ctx,
        vecs,
        live_baseline,
    })
}

fn call_ir_i64(jit: &JitModule, sym: zed_intern::SymId, fx: &mut OwnedIrFixture) -> i64 {
    let [Some(v0), Some(v1), Some(v2), Some(v3), Some(v4)] = &fx.vecs else {
        return -1;
    };
    match jit.call_by_name_owned(sym, &mut fx.ctx, &[v0, v1, v2, v3, v4]) {
        Ok(w) => {
            let v = w
                .as_ref(&fx.ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            let _ = fx.ctx.heap.release(w);
            v
        }
        Err(_) => -1,
    }
}

fn call_sym_i64(jit: &JitModule, ctx: &mut RtContext, sym: zed_intern::SymId, n: usize) -> i64 {
    let arg = OwnedWord::int(i64::try_from(n).unwrap_or(0));
    match jit.call_by_name_owned(sym, ctx, &[&arg]) {
        Ok(w) => {
            let v = w
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            let _ = ctx.heap.release(w);
            v
        }
        Err(_) => -1,
    }
}

fn check_negative_controls(r_val: &ScalingReport) -> TestRes {
    let r_quad = check_scaling(
        "neg_ctrl_a21_quadratic",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64) ^ 0x9e37));
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(r_quad, Err(BenchError::WorkLimitExceeded { .. })));
    assert!(matches!(
        r_val.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        r_val.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn r9_a21_backend_validation_and_spill_reuse_pmu_scaling() -> TestRes {
    let (jit, syms) = compile_scaling_jit()?;
    // Pre-allocate all 5-vector Low-ZIR fixtures strictly outside measured closures.
    let mut val_s = make_ir_fixture(&jit, syms.mk_val, 64)?;
    let mut val_l = make_ir_fixture(&jit, syms.mk_val, 512)?;
    let r_val = check_scaling(
        "a21_lz_validate_crypto_64_to_512",
        64,
        8,
        |n| n == 64,
        |&is_small| {
            let fx = if is_small { &mut val_s } else { &mut val_l };
            let st = call_ir_i64(&jit, syms.val, fx);
            assert_eq!(st, 0);
            black_box(st);
        },
    )?;
    assert_eq!(val_s.ctx.heap.live_objects(), val_s.live_baseline);
    assert_eq!(val_l.ctx.heap.live_objects(), val_l.live_baseline);
    assert_linear(&r_val, BytesExpectation::MustAllocate)?;

    let mut sp_s = make_ir_fixture(&jit, syms.mk_spill, 128)?;
    let mut sp_l = make_ir_fixture(&jit, syms.mk_spill, 1024)?;
    let r_x64 = check_scaling(
        "a21_x64_forced_spill_reuse_128_to_1024",
        128,
        8,
        |n| n == 128,
        |&is_small| {
            let fx = if is_small { &mut sp_s } else { &mut sp_l };
            let res = call_ir_i64(&jit, syms.x64, fx);
            assert!(res > 0 && res % 100 <= 3);
            black_box(res);
        },
    )?;
    assert_linear(&r_x64, BytesExpectation::MustAllocate)?;

    let r_a64 = check_scaling(
        "a21_arm64_forced_spill_reuse_128_to_1024",
        128,
        8,
        |n| n == 128,
        |&is_small| {
            let fx = if is_small { &mut sp_s } else { &mut sp_l };
            let res = call_ir_i64(&jit, syms.a64, fx);
            assert!(res > 0 && res % 100 <= 3);
            black_box(res);
        },
    )?;
    assert_eq!(sp_s.ctx.heap.live_objects(), sp_s.live_baseline);
    assert_eq!(sp_l.ctx.heap.live_objects(), sp_l.live_baseline);
    assert_linear(&r_a64, BytesExpectation::MustAllocate)?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_o1 = check_scaling(
        "a21_lz_op_valid_o1",
        64,
        8,
        |n| n,
        |&n| {
            let ok = call_sym_i64(&jit, &mut ctx, syms.o1, n);
            assert_eq!(ok, 1);
            black_box(ok);
        },
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    check_negative_controls(&r_val)
}
