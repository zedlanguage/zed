//! Hardware-PMU `1x -> 8x` scaling verification and negative controls for
//! `R3-02a` (`keypaths`, `as`/`into` compilation, multi-level `as`/`into`
//! execution, `::keypaths`, `O(1)` `::origin.show`, and `O(1)` `keypath_shard`).
//!
//! All setup/compilation runs strictly OUTSIDE measured closures; heap results
//! are stored in pre-reserved buffers and released AFTER the measured batch so
//! teardown contributes zero noise and `live_objects() == 0` is verified.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r3_02a_wire_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, compile_source};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CompiledHarness {
    jit: JitModule,
    fn_sym: SymId,
}

fn compile_harness(tag: &str, src: &str, fn_name: &str) -> Result<CompiledHarness, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Release))?;
    assert!(
        !unit.has_errors(),
        "scaling fixture `{tag}` failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit_cfg = JitConfig {
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg)?;
    let fn_sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}` symbol"))?;
    Ok(CompiledHarness { jit, fn_sym })
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r3_02a_wire_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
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

fn build_nested_map_input(ctx: &mut RtContext, n: usize) -> Result<OwnedWord, Box<dyn Error>> {
    let inner_fn = r#"
mk_inner(k0: int) -> Map(int, int) = Map((k0 * 2, k0 + 1), (k0 * 2 + 1, k0 + 2));
mk_outer(n: int) -> Map(int, Map(int, int)) = {
    local m = loop i {
        initial acc = Map();
        while i < n;
        acc' = acc.set(i, mk_inner(i));
    };
    m.acc
};
main() -> int = 0;
"#;
    let h = compile_harness("mk_nested.zed", inner_fn, "mk_outer")?;
    let n_w = OwnedWord::int(i64::try_from(n)?);
    let out = h.jit.call_by_name_owned(h.fn_sym, ctx, &[&n_w])?;
    Ok(out)
}

fn build_flat_map_input(ctx: &mut RtContext, n: usize) -> Result<OwnedWord, Box<dyn Error>> {
    let src = r#"
mk_flat(n: int) -> Map(int, int) = {
    local r = loop i {
        initial acc = Map();
        while i < n;
        acc' = acc.set(i, i * 3 + 1);
    };
    r.acc
};
main() -> int = 0;
"#;
    let h = compile_harness("mk_flat.zed", src, "mk_flat")?;
    let n_w = OwnedWord::int(i64::try_from(n)?);
    let out = h.jit.call_by_name_owned(h.fn_sym, ctx, &[&n_w])?;
    Ok(out)
}

#[test]
fn r3_02a_as_into_nested_exec_scales_linearly_with_zero_leaks() -> BenchRes {
    let src = r#"
run_remap(m: Map(int, Map(int, int))) -> Map(int, Map(int, int)) =
    m as k1 -> k2 -> v into (k1 + 1) -> (k2 + 1) -> (v + 1);
main() -> int = 0;
"#;
    let h = compile_harness("remap_exec.zed", src, "run_remap")?;
    let mut ctx_s = RtContext::default();
    let mut ctx_l = RtContext::default();
    let in_s = build_nested_map_input(&mut ctx_s, 128)?;
    let in_l = build_nested_map_input(&mut ctx_l, 1024)?;

    let ctx_s = RefCell::new(ctx_s);
    let ctx_l = RefCell::new(ctx_l);
    let trash_s: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::with_capacity(64));
    let trash_l: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::with_capacity(64));

    let rep = check_scaling(
        "r3_02a_as_into_nested_exec",
        128,
        5,
        |n| n == 1024,
        |&is_large| {
            let (ctx_cell, arg, trash) = if is_large {
                (&ctx_l, &in_l, &trash_l)
            } else {
                (&ctx_s, &in_s, &trash_s)
            };
            let out = h
                .jit
                .call_by_name_owned(h.fn_sym, &mut ctx_cell.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "JIT remap failed");
            if let Ok(w) = out {
                let raw = w.as_raw_word();
                trash.borrow_mut().push(w);
                black_box(raw)
            } else {
                black_box(zed_rt::Word::unit())
            }
        },
    )?;

    {
        let mut cs = ctx_s.borrow_mut();
        for w in trash_s.borrow_mut().drain(..) {
            cs.heap.release(w)?;
        }
        cs.heap.release(in_s)?;
        assert_eq!(cs.heap.live_objects(), 0);
    }
    {
        let mut cl = ctx_l.borrow_mut();
        for w in trash_l.borrow_mut().drain(..) {
            cl.heap.release(w)?;
        }
        cl.heap.release(in_l)?;
        assert_eq!(cl.heap.live_objects(), 0);
    }

    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn r3_02a_keypaths_entries_scales_linearly_and_origin_shard_are_o1_zero_alloc() -> BenchRes {
    let entries_src = r#"
run_entries(m: Map(int, int)) -> [Utf8String] = m::keypaths;
main() -> int = 0;
"#;
    let h_ent = compile_harness("kp_entries.zed", entries_src, "run_entries")?;
    let mut ctx_s = RtContext::default();
    let mut ctx_l = RtContext::default();
    let flat_s = build_flat_map_input(&mut ctx_s, 128)?;
    let flat_l = build_flat_map_input(&mut ctx_l, 1024)?;

    let ctx_s = RefCell::new(ctx_s);
    let ctx_l = RefCell::new(ctx_l);
    let trash_s: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::with_capacity(64));
    let trash_l: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::with_capacity(64));

    let rep_ent = check_scaling(
        "r3_02a_keypaths_entries",
        128,
        5,
        |n| n == 1024,
        |&is_large| {
            let (ctx_cell, arg, trash) = if is_large {
                (&ctx_l, &flat_l, &trash_l)
            } else {
                (&ctx_s, &flat_s, &trash_s)
            };
            let out =
                h_ent
                    .jit
                    .call_by_name_owned(h_ent.fn_sym, &mut ctx_cell.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "JIT keypaths failed");
            if let Ok(w) = out {
                let raw = w.as_raw_word();
                trash.borrow_mut().push(w);
                black_box(raw)
            } else {
                black_box(zed_rt::Word::unit())
            }
        },
    )?;

    {
        let mut cs = ctx_s.borrow_mut();
        for w in trash_s.borrow_mut().drain(..) {
            cs.heap.release(w)?;
        }
        cs.heap.release(flat_s)?;
        assert_eq!(cs.heap.live_objects(), 0);
    }
    {
        let mut cl = ctx_l.borrow_mut();
        for w in trash_l.borrow_mut().drain(..) {
            cl.heap.release(w)?;
        }
        cl.heap.release(flat_l)?;
        assert_eq!(cl.heap.live_objects(), 0);
    }

    assert_report(
        &rep_ent,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )?;

    // O(1) zero-allocation `keypath_shard` across 1x -> 8x prefix/shard inputs:
    let shard_src = r#"
run_shard(k: int, sc: int) -> int = keypath_shard(k, 1, sc);
main() -> int = 0;
"#;
    let h_sh = compile_harness("kp_shard.zed", shard_src, "run_shard")?;
    let ctx_sh = RefCell::new(RtContext::default());
    let sc_w = OwnedWord::int(64);
    let rep_sh = check_scaling(
        "r3_02a_keypath_shard_o1",
        100,
        7,
        |n| OwnedWord::int(i64::try_from(n).unwrap_or(0)),
        |k_w| {
            let mut c = ctx_sh.borrow_mut();
            let mut acc = 0i64;
            for _ in 0..256 {
                let out = h_sh
                    .jit
                    .call_by_name_owned(h_sh.fn_sym, &mut c, &[k_w, &sc_w]);
                assert!(out.is_ok());
                if let Ok(w) = out {
                    acc ^= w.as_raw_word().as_int().unwrap_or(0);
                    let _ = c.heap.release(w);
                }
            }
            black_box(acc)
        },
    )?;
    assert_eq!(ctx_sh.borrow().heap.live_objects(), 0);
    assert_report(
        &rep_sh,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )?;

    // O(1) zero-allocation `::origin.show` on a pre-constructed opaque `Origin`:
    let ori_src = r#"
mk_ori(k: int) = k::origin;
read_show(o: { __zed_origin: #origin }) -> Utf8String = o.show;
main() -> int = 0;
"#;
    let unit_ori = compile_source(
        "ori_o1.zed",
        ori_src,
        CompileConfig::at(MiddleEndLevel::Release),
    )?;
    assert!(
        !unit_ori.has_errors(),
        "{}",
        unit_ori.render_diagnostics(DiagFormat::Plain)
    );
    let res_ori = unit_ori.residual().ok_or("missing residual")?;
    let ori_cfg = JitConfig {
        atoms: unit_ori.atoms,
        ..JitConfig::default()
    };
    let jit_ori = JitModule::compile(&res_ori.residual_module, &res_ori.residual_rc_plan, ori_cfg)?;
    let mk_sym = unit_ori.interner.get("mk_ori").ok_or("mk_ori")?;
    let show_sym = unit_ori.interner.get("read_show").ok_or("read_show")?;
    let mut ctx_o = RtContext::default();
    let o_small = jit_ori.call_by_name_owned(mk_sym, &mut ctx_o, &[&OwnedWord::int(1)])?;
    let o_large = jit_ori.call_by_name_owned(mk_sym, &mut ctx_o, &[&OwnedWord::int(800_000)])?;
    let ctx_o = RefCell::new(ctx_o);
    let rep_ori = check_scaling(
        "r3_02a_origin_show_o1",
        100,
        7,
        |n| n == 800,
        |&is_large| {
            let mut c = ctx_o.borrow_mut();
            let o = if is_large { &o_large } else { &o_small };
            let mut acc = 0u64;
            for _ in 0..256 {
                let out = jit_ori.call_by_name_owned(show_sym, &mut c, &[o]);
                assert!(out.is_ok());
                if let Ok(w) = out {
                    acc ^= w.payload_bits();
                    let _ = c.heap.release(w);
                }
            }
            black_box(acc)
        },
    )?;
    {
        let mut co = ctx_o.borrow_mut();
        co.heap.release(o_small)?;
        co.heap.release(o_large)?;
        assert_eq!(co.heap.live_objects(), 0);
    }
    assert_report(
        &rep_ori,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn r3_02a_as_into_compiler_pipeline_scales_linearly() -> BenchRes {
    let gen_src = |n: usize| -> String {
        let mut s = String::new();
        for i in 0..n {
            let _ = writeln!(
                s,
                "r{i}(m: Map(int, int)) -> Map(int, int) = m as k -> v into (k + {i}) -> (v + 1);"
            );
        }
        s.push_str("main() -> int = 0;\n");
        s
    };
    let src_s = gen_src(8);
    let src_l = gen_src(64);
    let rep = check_scaling(
        "r3_02a_as_into_compile",
        8,
        3,
        |n| n == 64,
        |&is_large| {
            let src = if is_large { &src_l } else { &src_s };
            let out = compile_source(
                "remap_pipe.zed",
                src,
                CompileConfig::at(MiddleEndLevel::Off),
            );
            assert!(out.as_ref().is_ok_and(|u| !u.has_errors()));
            black_box(out)
        },
    )?;
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn r3_02a_scaling_negative_controls_prove_every_check_can_fail() -> BenchRes {
    // 1. Quadratic workload MUST fail O(n) check with WorkLimitExceeded:
    let quad = check_scaling(
        "neg_quadratic_rejected",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic workload unexpectedly passed O(n): {quad:?}"
    );

    // 2. Linear workload MUST fail Sublinear O(1) bound:
    let lin = check_scaling(
        "neg_linear_rejected_by_o1",
        512,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        })
        .is_err(),
        "linear workload unexpectedly passed Sublinear O(1): {lin:?}"
    );

    // 3. Allocating workload MUST fail ExpectZero check:
    let alloc_rep = check_scaling(
        "neg_alloc_rejected_by_zero",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating workload unexpectedly passed ExpectZero: {alloc_rep:?}"
    );
    Ok(())
}
