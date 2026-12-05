//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for
//! `R6-00/block-elab` (`design/03-02 §2.1`, `design/03-04 §4.4`):
//!
//! 1. Deep nested Form 2 `if..else` leaf-collapsing tree elaboration (`N = 32 -> 256`).
//! 2. Wide Form 2 exposed-bindings record elaboration with coexisting `local` helpers
//!    (`N = 32 -> 256`).
//! 3. Form 3 `local`-masked bare-expression chain elaboration (`N = 64 -> 512`).
//! 4. Form 0 one-armed `if` + Form 0/2 `for` & `loop` elaboration (`N = 24 -> 192`).
//! 5. Steady-state JIT execution over compiled Form 0 `loop` (`N = 1_024 -> 8_192`,
//!    `BytesExpectation::ExpectZero`, `0 -> 0 B`) and Form 3 `loop` (`N = 256 -> 2_048`,
//!    RC-balanced `BytesExpectation::MustAllocate`, `live_objects() == 0`).
//! 6. Explicit negative controls (`WorkLimitExceeded` on `O(N^2)` work and
//!    `UnexpectedAllocation` on `ExpectZero`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r6_block_elab_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

struct ElabFixture {
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
}

fn build_elab_fixture(src: &str) -> ElabFixture {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    ElabFixture {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn gen_nested_form2_if_chain(leaves: usize) -> String {
    fn write_tree(out: &mut String, lo: usize, hi: usize) {
        if hi - lo <= 1 {
            let _ = write!(out, "local t = y + {lo}; a = t; b = t * 2;");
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
    let _ = writeln!(src, "choose(x: int, y: int) {{");
    write_tree(&mut src, 0, leaves);
    let _ = writeln!(src, "\n}}");
    let _ = writeln!(src, "main() -> int {{ local r = choose(0, 5); r.a + r.b }}");
    src
}

fn gen_wide_form2_record(fields: usize) -> String {
    let mut src = String::with_capacity(fields * 64 + 128);
    let _ = writeln!(src, "build(x: int) {{");
    for i in 0..fields {
        let _ = writeln!(src, "  local h{i} = x + {i};");
        let _ = writeln!(src, "  f{i} = h{i} * 2;");
    }
    let _ = writeln!(src, "}}");
    let _ = writeln!(src, "main() -> int {{ local r = build(3); r.f0 }}");
    src
}

fn gen_form3_local_chain(n: usize) -> String {
    let mut src = String::with_capacity(n * 48 + 128);
    let _ = writeln!(src, "chain(x: int) -> int {{");
    let _ = writeln!(src, "  local v0 = x + 1;");
    for i in 1..n {
        let prev = i - 1;
        let _ = writeln!(src, "  local v{i} = v{prev} + 1;");
    }
    let last = n - 1;
    let _ = writeln!(src, "  v{last}");
    let _ = writeln!(src, "}}");
    let _ = writeln!(src, "main() -> int {{ chain(1) }}");
    src
}

fn gen_form0_and_loop_for_unit(n: usize) -> String {
    let mut src = String::with_capacity(n * 110 + 160);
    let _ = writeln!(src, "main() {{");
    for i in 0..n {
        let _ = writeln!(src, "  if {i} == 0 {{ print({i}); }};");
        let _ = writeln!(src, "  for k in 0..<2 {{ print(k + {i}); }};");
    }
    let _ = writeln!(src, "}}");
    src
}

#[test]
fn scaling_form2_nested_if_tree_elaboration_linear() -> TestRes {
    let rep = check_scaling(
        "r6_block_elab_nested_form2_if_32_to_256",
        32,
        5,
        |n| build_elab_fixture(&gen_nested_form2_if_chain(n)),
        |fix| {
            let elab = elaborate_unit_checked(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.interner,
            );
            assert!(elab.is_ok(), "elaboration failed: {:?}", elab.err());
            black_box(elab)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_form2_wide_record_elaboration_linear() -> TestRes {
    let rep = check_scaling(
        "r6_block_elab_wide_form2_record_32_to_256",
        32,
        5,
        |n| build_elab_fixture(&gen_wide_form2_record(n)),
        |fix| {
            let elab = elaborate_unit_checked(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.interner,
            );
            assert!(elab.is_ok(), "elaboration failed: {:?}", elab.err());
            black_box(elab)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_form3_local_masked_chain_elaboration_linear() -> TestRes {
    let rep = check_scaling(
        "r6_block_elab_form3_local_chain_64_to_512",
        64,
        5,
        |n| build_elab_fixture(&gen_form3_local_chain(n)),
        |fix| {
            let elab = elaborate_unit_checked(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.interner,
            );
            assert!(elab.is_ok(), "elaboration failed: {:?}", elab.err());
            black_box(elab)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_form0_one_armed_if_and_for_elaboration_linear() -> TestRes {
    let rep = check_scaling(
        "r6_block_elab_form0_if_for_24_to_192",
        24,
        5,
        |n| build_elab_fixture(&gen_form0_and_loop_for_unit(n)),
        |fix| {
            let elab = elaborate_unit_checked(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.interner,
            );
            assert!(elab.is_ok(), "elaboration failed: {:?}", elab.err());
            black_box(elab)
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_form0_and_form3_compiled_loops_runtime_linear() -> TestRes {
    fn compile_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
        let mut fix = build_elab_fixture(src);
        let elab = elaborate_unit_checked(
            &fix.parsed.arena,
            &fix.parsed.top_decls,
            &fix.resolved,
            &fix.typed,
            &fix.interner,
        )?;
        let atoms = AtomTable::from_interner(&mut fix.interner);
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(jit)
    }

    // 1. Form 0 effect-guarded scalar loop: pure registers, ZERO heap allocations (`ExpectZero`).
    let form0_src = |iters: usize| {
        format!(
            "\
main() {{
  loop t {{
    while t < {iters};
    if t < 0 {{ print(t); }};
  }};
}}
"
        )
    };
    let jit0_small = compile_jit(&form0_src(1_024))?;
    let jit0_large = compile_jit(&form0_src(8_192))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep0 = check_scaling(
        "r6_block_elab_form0_loop_jit_zero_alloc_1024_to_8192",
        1_024,
        5,
        |n| if n == 1_024 { &jit0_small } else { &jit0_large },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "JIT Form 0 execution failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    assert_linear(
        &rep0,
        BytesExpectation::ExpectZero,
        2.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. Form 3 bare-expression loop with `local` state + step-locals: linear work & RC-balanced bytes.
    let form3_src = |iters: usize| {
        format!(
            "\
main() -> int {{
  loop t {{
    while t < {iters};
    initial s = 0;
    local s' = s + t;
    local cur = s + t;
    cur
  }}
}}
"
        )
    };
    let jit3_small = compile_jit(&form3_src(256))?;
    let jit3_large = compile_jit(&form3_src(2_048))?;
    let rep3 = check_scaling(
        "r6_block_elab_form3_loop_jit_rc_256_to_2048",
        256,
        5,
        |n| if n == 256 { &jit3_small } else { &jit3_large },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "JIT Form 3 execution failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    assert_linear(
        &rep3,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_negative_controls_reject_quadratic_and_unexpected_alloc() -> TestRes {
    // 1. O(N^2) work must be rejected by WorkLimitExceeded.
    let quad_res = check_scaling(
        "r6_block_elab_neg_quadratic",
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
    eprintln!("[r6_block_elab_scaling] quadratic control rejected: {quad_res:?}");

    // 2. Heap-allocating closure under ExpectZero must be rejected by UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "r6_block_elab_neg_expect_zero",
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
