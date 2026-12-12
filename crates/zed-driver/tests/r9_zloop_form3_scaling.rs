//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for
//! Form-3 `loop` lowering (`PostTheta` and `PerStepPostCommit`):
//!
//! 1. Compiled zero-`gen_var` `PostTheta` Form-3 loop steady-state JIT
//!    execution (`N = 1_024 -> 8_192`, `BytesExpectation::ExpectZero`, `0 -> 0 B`).
//! 2. Compiled `PostTheta` `sum_evens` Form-3 loop steady-state JIT execution
//!    (`N = 1_024 -> 8_192`, linear `RetiredInstructions`, `O(1)` heap bytes,
//!    `live_objects() == 0`).
//! 3. `PostTheta` & `PerStepPostCommit` Form-3 loop elaboration scaling
//!    (`N = 32 -> 256` generation variables / step locals, `MustAllocate`).
//! 4. Three explicit negative controls proving `WorkLimitExceeded`,
//!    `UnexpectedAllocation`, and `SublinearLimitExceeded`.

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
    println!(
        "[r9_zloop_form3_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn build_dot_fixture(src: &str) -> ElabFixture {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags);
    ElabFixture {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn compile_jit(src: &str) -> Result<JitModule, Box<dyn Error>> {
    let mut fix = build_dot_fixture(src);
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

fn gen_post_theta_multi_gv_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 72 + 128);
    let _ = writeln!(src, "main() -> int = loop i {{");
    for j in 0..n {
        let _ = writeln!(src, "    initial a{j} = {j};");
    }
    let _ = writeln!(src, "    while i < 4;");
    for j in 0..n {
        let _ = writeln!(src, "    a{j}' = a{j} + 1;");
    }
    let last = n - 1;
    let _ = writeln!(src, "    a0' + a{last}'");
    let _ = writeln!(src, "}};");
    src
}

fn gen_per_step_multi_local_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 72 + 160);
    let _ = writeln!(src, "main() -> int = loop i {{");
    let _ = writeln!(src, "    initial acc = 0;");
    let _ = writeln!(src, "    while i < 4;");
    let _ = writeln!(src, "    v0 = i + 1;");
    for j in 1..n {
        let prev = j - 1;
        let _ = writeln!(src, "    v{j} = v{prev} + 1;");
    }
    let last = n - 1;
    let _ = writeln!(src, "    acc' = acc + v{last};");
    let _ = writeln!(src, "    acc' + v{last}");
    let _ = writeln!(src, "}};");
    src
}

fn gen_primed_dag_chain_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 88 + 160);
    let _ = writeln!(src, "main() -> int = loop i {{");
    for j in 0..n {
        let _ = writeln!(src, "    initial a{j} = {j};");
    }
    let _ = writeln!(src, "    while i < 4;");
    // Reverse source order so topological DAG scheduling must reorder all N edges `a{k}' -> a{k-1}'`.
    for j in (1..n).rev() {
        let prev = j - 1;
        let _ = writeln!(src, "    a{j}' = a{prev}' + a{j} + 1;");
    }
    let _ = writeln!(src, "    a0' = a0 + 1;");
    let last = n - 1;
    let _ = writeln!(src, "    a{last}'");
    let _ = writeln!(src, "}};");
    src
}

#[test]
fn scaling_post_theta_form3_jit_loops_linear_and_zero_alloc() -> TestRes {
    // 1. Zero-gen-var PostTheta Form-3 loop: pure registers, ZERO heap allocations (`ExpectZero`).
    let zero_gv_src =
        |iters: usize| format!("main() -> int = loop i {{\n    while i < {iters};\n    42\n}};\n");
    let jit_z_small = compile_jit(&zero_gv_src(1_024))?;
    let jit_z_large = compile_jit(&zero_gv_src(8_192))?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep_z = check_scaling(
        "r9_zloop_post_theta_zero_gv_jit_1024_to_8192",
        1_024,
        5,
        |n| {
            if n == 1_024 {
                &jit_z_small
            } else {
                &jit_z_large
            }
        },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "JIT zero-gv failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    assert_linear(
        &rep_z,
        BytesExpectation::ExpectZero,
        2.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. PostTheta `sum_evens` Form-3 loop: linear work & O(1) Perceus-reused gen_state.
    let sum_evens_src = |iters: usize| {
        format!(
            "main() -> int = loop i {{\n\
                 initial acc = 0;\n\
                 while i < {iters};\n\
                 if i mod 2 == 0 {{ acc' = acc + i; }};\n\
                 acc'\n\
             }};\n"
        )
    };
    let jit_s_small = compile_jit(&sum_evens_src(1_024))?;
    let jit_s_large = compile_jit(&sum_evens_src(8_192))?;
    let rep_s = check_scaling(
        "r9_zloop_post_theta_sum_evens_jit_1024_to_8192",
        1_024,
        5,
        |n| {
            if n == 1_024 {
                &jit_s_small
            } else {
                &jit_s_large
            }
        },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "JIT sum_evens failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    // Single-slot `gen_state` allocates O(1) entry bytes reused in place by Perceus (`<= 1.5x`).
    assert_linear(
        &rep_s,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        1.5,
    )
}

#[test]
fn scaling_form3_post_theta_and_per_step_elaboration_linear() -> TestRes {
    let rep_pt = check_scaling(
        "r9_zloop_post_theta_elab_32_to_256",
        32,
        5,
        |n| build_dot_fixture(&gen_post_theta_multi_gv_src(n)),
        |fix| {
            let elab = elaborate_unit_checked(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.interner,
            );
            assert!(elab.is_ok(), "PostTheta elab failed: {:?}", elab.err());
            black_box(elab)
        },
    )?;
    assert_linear(
        &rep_pt,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let rep_ps = check_scaling(
        "r9_zloop_per_step_post_commit_elab_256_to_2048",
        256,
        5,
        |n| build_dot_fixture(&gen_per_step_multi_local_src(n)),
        |fix| {
            let elab = elaborate_unit_checked(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.interner,
            );
            assert!(
                elab.is_ok(),
                "PerStepPostCommit elab failed: {:?}",
                elab.err()
            );
            black_box(elab)
        },
    )?;
    assert_linear(
        &rep_ps,
        BytesExpectation::MustAllocate,
        4.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let rep_dag = check_scaling(
        "r9_zloop_primed_dag_chain_elab_32_to_256",
        32,
        5,
        |n| build_dot_fixture(&gen_primed_dag_chain_src(n)),
        |fix| {
            let elab = elaborate_unit_checked(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.interner,
            );
            assert!(
                elab.is_ok(),
                "Primed DAG chain elab failed: {:?}",
                elab.err()
            );
            black_box(elab)
        },
    )?;
    assert_linear(
        &rep_dag,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // B1 regression: branch-local alias chain inside conditional primed update must
    // check in strictly linear O(B + V + E) time (NOT O(N^2) fixed-point iteration).
    let gen_branch_alias_src = |n: usize| -> String {
        let mut src = String::with_capacity(n * 48 + 200);
        let _ = writeln!(src, "main() -> int = loop i {{");
        let _ = writeln!(src, "    initial acc = 0;");
        let _ = writeln!(src, "    while i < 4;");
        let _ = writeln!(src, "    if i >= 0 {{");
        let _ = writeln!(src, "        t0 = acc + i;");
        for j in 1..n {
            let prev = j - 1;
            let _ = writeln!(src, "        t{j} = t{prev} + 1;");
        }
        let last = n - 1;
        let _ = writeln!(src, "        acc' = t{last};");
        let _ = writeln!(src, "    }};");
        let _ = writeln!(src, "    acc'");
        let _ = writeln!(src, "}};");
        src
    };
    let rep_alias = check_scaling(
        "r9_zloop_branch_alias_chain_check_32_to_256",
        32,
        5,
        gen_branch_alias_src,
        |src| {
            let mut interner = Interner::new();
            let (parsed, _res, typed) = check_module_source_with_config(
                FileId(0),
                src,
                &mut interner,
                CheckConfig::DOT_ASSIGN,
            );
            assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
            assert!(!typed.has_errors(), "type: {:?}", typed.diags);
            black_box(typed.diags.len())
        },
    )?;
    assert_linear(
        &rep_alias,
        BytesExpectation::MustAllocate,
        2.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

#[test]
fn scaling_form3_negative_controls_prove_checks_fail() -> TestRes {
    let quad_res = check_scaling(
        "r9_zloop_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_res:?}"
    );

    let alloc_rep = check_scaling(
        "r9_zloop_neg_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    log_report(&alloc_rep);
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
    assert!(
        matches!(
            alloc_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );
    Ok(())
}
