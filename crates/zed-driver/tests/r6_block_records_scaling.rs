//! Pinned hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for `R6-00/block-verify` (`design/03-02 §2.1`, `design/03-06 §6.1`):
//!
//! 1. Nested Form 2 `if..else` record collapse + `local`/non-`local` coexistence
//!    compile + elaborate (`N = 32 -> 256`, `MustAllocate`).
//! 2. Transitive `readsExternal`/`writesExternal` SCC call-chain checking
//!    (`N = 32 -> 256`, `MustAllocate`).
//! 3. Form 2 exposed-bindings loop JIT execution (`N = 1_024 -> 8_192`,
//!    `MustAllocate`, linear work + linear transient record churn, `live_objects() == 0`).
//! 4. Form 3 `local`-masked tail-recursive steady-state JIT execution
//!    (`N = 1_024 -> 8_192`, `ExpectZero`, `0 -> 0 B`, `live_objects() == 0`).
//! 5. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::{check_module_source, elaborate_unit_checked};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_opt::{PipelineOptConfig, optimize_module};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_zir::{apply_alias_facts, plan_module_rc};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r6_block_records_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    min_work: f64,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn gen_nested_form2_collapse_src(leaves: usize) -> String {
    fn write_tree(out: &mut String, lo: usize, hi: usize) {
        if hi - lo <= 1 {
            let _ = write!(out, "local h = y + {lo}; a = h; b = h * 3;");
            return;
        }
        let mid = lo + (hi - lo) / 2;
        let _ = write!(out, "if x < {mid} {{ ");
        write_tree(out, lo, mid);
        let _ = write!(out, " }} else {{ ");
        write_tree(out, mid, hi);
        let _ = write!(out, " }}");
    }
    let mut src = String::with_capacity(leaves * 96 + 128);
    let _ = writeln!(src, "collapse(x: int, y: int) {{");
    write_tree(&mut src, 0, leaves);
    let _ = writeln!(src, "\n}}");
    let _ = writeln!(
        src,
        "main() -> int {{ local r = collapse(0, 7); r.a + r.b }}"
    );
    src
}

fn gen_transitive_effects_chain_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 110 + 160);
    let _ = writeln!(src, "clk = 0 with pull();");
    let _ = writeln!(src, "w0(v: int) {{ m.stdout <- v; }}");
    for i in 1..n {
        let prev = i - 1;
        let _ = writeln!(src, "w{i}(v: int) {{ w{prev}(v + 1); }}");
    }
    let _ = writeln!(src, "r0() {{ clk }}");
    for i in 1..n {
        let prev = i - 1;
        let _ = writeln!(src, "r{i}() {{ r{prev}() }}");
    }
    let last = n - 1;
    let _ = writeln!(src, "main() {{ local _x = r{last}(); w{last}(1); }}");
    src
}

fn compile_opt_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let opt = optimize_module(&elab.module, &interner, &PipelineOptConfig::default())?;
    let mut module = opt.module;
    let rc_plan = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc_plan);
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        },
    )?;
    Ok(jit)
}

#[test]
fn scaling_nested_form2_collapse_compile_and_elab_linear() -> TestRes {
    let rep = check_scaling(
        "r6_block_records_form2_collapse_compile_elab_32_to_256",
        32,
        5,
        gen_nested_form2_collapse_src,
        |src| {
            let mut interner = Interner::new();
            let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty() && !typed.has_errors());
            let elab = elaborate_unit_checked(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            assert!(elab.is_ok(), "elab failed: {:?}", elab.err());
            black_box(elab)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_transitive_effects_scc_chain_check_linear() -> TestRes {
    let rep = check_scaling(
        "r6_block_records_transitive_effects_scc_32_to_256",
        32,
        5,
        gen_transitive_effects_chain_src,
        |src| {
            let mut interner = Interner::new();
            let (parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty() && !typed.has_errors());
            black_box(typed.def_types.len())
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_form2_exposed_loop_jit_linear_zero_leak() -> TestRes {
    let loop_src = |iters: usize| {
        format!(
            "\
main() -> int {{
  local r = loop t {{
    while t < {iters};
    initial a = 0;
    initial b = 1;
    local step = t + 1;
    a' = a + step;
    b' = b + 2;
  }};
  r.a + r.b
}}
"
        )
    };
    let jit_small = compile_opt_jit(&loop_src(1_024))?;
    let jit_large = compile_opt_jit(&loop_src(8_192))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "r6_block_records_form2_loop_jit_1024_to_8192",
        1_024,
        5,
        |n| if n == 1_024 { &jit_small } else { &jit_large },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "JIT Form 2 loop failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_form3_masked_tail_rec_jit_zero_alloc_linear() -> TestRes {
    let rec_src = |iters: usize| {
        format!(
            "\
sum_masked(i: int, n: int, acc: int) -> int {{
  if i >= n {{
    local done = acc;
    done
  }} else {{
    local step = i + 1;
    local next = acc + step;
    sum_masked(step, n, next)
  }}
}}
main() -> int {{
  local ans = sum_masked(0, {iters}, 0);
  ans
}}
"
        )
    };
    let jit_small = compile_opt_jit(&rec_src(1_024))?;
    let jit_large = compile_opt_jit(&rec_src(8_192))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "r6_block_records_form3_masked_jit_zero_alloc_1024_to_8192",
        1_024,
        5,
        |n| if n == 1_024 { &jit_small } else { &jit_large },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "JIT Form 3 loop failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    assert_linear(
        &rep,
        BytesExpectation::ExpectZero,
        4.0,
        PREFERRED_RATIO,
        1.0,
    )
}

#[test]
fn scaling_negative_controls_reject_quadratic_and_unexpected_alloc() -> TestRes {
    let quad_res = check_scaling(
        "r6_block_records_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(N^2) control, got {quad_res:?}"
    );

    let alloc_rep = check_scaling(
        "r6_block_records_neg_expect_zero_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    log_report(&alloc_rep);
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on ExpectZero control, got {alloc_err:?}"
    );
    Ok(())
}
