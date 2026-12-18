//! Loop-range `0 <= i < arr.len` bounds-check and `#outOfBounds` `ElseHandle`
//! elimination (`zed_opt::bounds_elim`) end-to-end integration, fail-closed
//! soundness, 4-way `< 1 MB` stripped ELF parity, and Core-0 hardware-PMU
//! `1x -> 8x` scaling verification suite.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::NodeKind;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const HOT_LOOPS_SRC: &str = r#"
make_vec(n: int, bias: f64) -> [f64] = loop i {
  initial out: [f64] = [];
  while i < n;
  v = if (i mod 3) == 0 then bias + 0.25 else bias - 0.125;
  out' = out.push(v);
  out'
};

dot_loop(xs: [f64], ys: [f64]) -> f64 {
  n = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial acc = 0.0;
    while i < n;
    x = xs[i] else #outOfBounds -> 0.0;
    y = ys[i] else #outOfBounds -> 0.0;
    acc' = acc + x * y;
    acc'
  }
}

axpy_loop(a: f64, xs: [f64], ys: [f64]) -> [f64] {
  n = if xs.len < ys.len then xs.len else ys.len;
  loop i {
    initial out = ys;
    while i < n;
    x = xs[i] else #outOfBounds -> 0.0;
    y = out[i] else #outOfBounds -> 0.0;
    out' = out.set(i, a * x + y) else #outOfBounds -> out;
    out'
  }
}

stencil_loop(xs: [f64]) -> f64 = {
  res = loop {
    initial i = 1;
    initial .acc = 0.0;
    if i >= xs.len - 1 { break; };
    l = xs[i - 1] else #outOfBounds -> 0.0;
    c = xs[i] else #outOfBounds -> 0.0;
    r = xs[i + 1] else #outOfBounds -> 0.0;
    acc' = acc + 0.25 * l + 0.5 * c + 0.25 * r;
    i' = i + 1;
  };
  res.acc
};

const_arr_get() -> f64 {
  a = [1.5, 2.5, 3.5];
  a[1] else #outOfBounds -> 0.0
}

main() -> f64 {
  xs = make_vec(32, 1.0);
  ys = make_vec(32, 0.5);
  d = dot_loop(xs, ys);
  ax = axpy_loop(2.0, xs, ys);
  s = stencil_loop(ax);
  c = const_arr_get();
  d + s + c
}
"#;

const FAIL_CLOSED_SRC: &str = r#"
oob_neg_start(xs: [f64]) -> f64 = {
  res = loop {
    initial i = -1;
    initial .acc = 0.0;
    if i >= xs.len { break; };
    v = xs[i] else #outOfBounds -> -100.0;
    acc' = acc + v;
    i' = i + 1;
  };
  res.acc
};

oob_at_len(xs: [f64]) -> f64 = {
  res = loop {
    initial i = 0;
    initial .acc = 0.0;
    if i > xs.len { break; };
    v = xs[i] else #outOfBounds -> -200.0;
    acc' = acc + v;
    i' = i + 1;
  };
  res.acc
};

oob_mutated_len(xs: [f64]) -> f64 = {
  res = loop {
    initial i = 0;
    initial a = xs;
    initial .acc = 0.0;
    if i >= xs.len { break; };
    v = a[i] else #outOfBounds -> -50.0;
    acc' = acc + v;
    a' = if i == 0 then [] else a;
    i' = i + 1;
  };
  res.acc
};

@cryptosafe
cs_loop(xs: [f64]) -> f64 = loop i {
  initial acc = 0.0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0.0;
  acc' = acc + v;
  acc'
};

main() -> f64 {
  xs = [1.0, 2.0, 3.0];
  oob_neg_start(xs) + oob_at_len(xs) + oob_mutated_len(xs) + cs_loop(xs)
}
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: me,
        ..CompileConfig::default()
    };
    let cu = compile_source_with_mode(name, src, cfg, DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_jit(cu: &CompiledUnit, opt_level: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level,
            enable_proof_opts: opt_level == OptLevel::Speed,
            atoms: cu.atoms,
        },
    )?)
}

fn count_else_handles_in_func(cu: &CompiledUnit, fn_name: &str) -> Result<usize, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    let m = &res.residual_module;
    let fid = find_func(cu, fn_name)?;
    let entry_body = m.funcs.get(fid).ok_or("missing func")?.body;
    let mut stack = vec![entry_body];
    let mut visited = Vec::new();
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        if visited.contains(&rid) {
            continue;
        }
        visited.push(rid);
        let Some(reg) = m.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = m.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    count += 1;
                    stack.push(body);
                    for arm in m.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                NodeKind::Gamma { branches } => {
                    stack.extend(m.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Theta { body } => stack.push(body),
                _ => {}
            }
        }
    }
    Ok(count)
}

#[test]
fn bounds_elim_removes_else_handles_in_hot_loops_and_preserves_fail_closed() -> TestRes {
    let cu_off = compile_unit("hot_off", HOT_LOOPS_SRC, MiddleEndLevel::Off)?;
    let cu_rel = compile_unit("hot_rel", HOT_LOOPS_SRC, MiddleEndLevel::Release)?;
    for fname in ["dot_loop", "axpy_loop", "stencil_loop", "const_arr_get"] {
        let before = count_else_handles_in_func(&cu_off, fname)?;
        let after = count_else_handles_in_func(&cu_rel, fname)?;
        assert!(
            before >= 1,
            "expected >=1 ElseHandle in `{fname}` under Off"
        );
        assert_eq!(
            after, 0,
            "expected 0 ElseHandles in `{fname}` under Release, got {after}"
        );
    }

    let fc_rel = compile_unit("fc_rel", FAIL_CLOSED_SRC, MiddleEndLevel::Release)?;
    for fname in ["oob_neg_start", "oob_at_len", "oob_mutated_len", "cs_loop"] {
        let after = count_else_handles_in_func(&fc_rel, fname)?;
        assert!(
            after >= 1,
            "fail-closed `{fname}` MUST preserve ElseHandle, got {after}"
        );
    }
    Ok(())
}

#[test]
fn bounds_elim_four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join(format!("zed_be_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    for (name, src) in [
        ("hot_loops", HOT_LOOPS_SRC),
        ("fail_closed", FAIL_CLOSED_SRC),
    ] {
        let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);

        for (me, cg) in [
            (MiddleEndLevel::Off, OptLevel::Fast),
            (MiddleEndLevel::Release, OptLevel::Speed),
        ] {
            let cu = compile_unit(name, src, me)?;
            let fid = find_func(&cu, "main")?;
            let jit = compile_jit(&cu, cg)?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let out = jit.call_func_owned(fid, &mut ctx, &[])?;
            assert!(out.as_f64().is_some(), "expected f64 result from `{name}`");
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0);
        }

        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let res = cu.residual().ok_or("missing residual")?;
        let exe_path = out_dir.join(format!("{name}_bin"));
        let obj = emit_module_object(
            &res.residual_module,
            &res.residual_rc_plan,
            None,
            None,
            &AotConfig {
                opt_level: OptLevel::Speed,
                atoms: cu.atoms,
                output_mode: AotOutputMode::PrintResult,
                ..AotConfig::default()
            },
        )?;
        let mut link_cfg = LinkConfig::new(&exe_path);
        link_cfg.strip = true;
        link_executable(&obj, &link_cfg)?;
        let elf_bytes = fs::read(&exe_path)?;
        assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
        let elf = inspect_elf64(&elf_bytes)?;
        assert_eq!(elf.debug_bytes, 0);
        assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
        for sym in &elf.defined {
            for denied in COMPILER_SYMBOL_DENYLIST {
                assert!(!sym.name.contains(denied));
            }
        }
        let run_out = Command::new(&exe_path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(run_out.status.success());
        assert_eq!(
            String::from_utf8(run_out.stdout)?.trim(),
            rep.kernel_canonical
        );
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn bounds_elim_core0_pmu_1x_to_8x_scaling_zero_heap_and_negative_controls() -> TestRes {
    let cu_off = compile_unit("pmu_off", HOT_LOOPS_SRC, MiddleEndLevel::Off)?;
    let cu_rel = compile_unit("pmu_rel", HOT_LOOPS_SRC, MiddleEndLevel::Release)?;
    let jit_off = compile_jit(&cu_off, OptLevel::Fast)?;
    let jit_rel = compile_jit(&cu_rel, OptLevel::Speed)?;

    let mk_rel = find_func(&cu_rel, "make_vec")?;
    let dot_off = find_func(&cu_off, "dot_loop")?;
    let dot_rel = find_func(&cu_rel, "dot_loop")?;
    let sten_rel = find_func(&cu_rel, "stencil_loop")?;

    let rep_off = check_scaling(
        "bounds_elim_dot_off",
        2_048,
        5,
        |n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let nw = OwnedWord::int(n as i64);
            let b1 = OwnedWord::f64(1.0);
            let b2 = OwnedWord::f64(0.5);
            let xs = jit_rel
                .call_func_owned(mk_rel, &mut ctx, &[&nw, &b1])
                .expect("make_vec xs");
            let ys = jit_rel
                .call_func_owned(mk_rel, &mut ctx, &[&nw, &b2])
                .expect("make_vec ys");
            (RefCell::new(ctx), xs, ys)
        },
        |(ctx_cell, xs, ys)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit_off
                .call_func_owned(dot_off, &mut ctx, &[xs, ys])
                .expect("dot_off");
            let bits = w.as_f64().unwrap_or(0.0).to_bits();
            let _ = ctx.heap.release(w);
            black_box(bits)
        },
    )?;

    let rep_dot = check_scaling(
        "bounds_elim_dot_release",
        2_048,
        5,
        |n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let nw = OwnedWord::int(n as i64);
            let b1 = OwnedWord::f64(1.0);
            let b2 = OwnedWord::f64(0.5);
            let xs = jit_rel
                .call_func_owned(mk_rel, &mut ctx, &[&nw, &b1])
                .expect("make_vec xs");
            let ys = jit_rel
                .call_func_owned(mk_rel, &mut ctx, &[&nw, &b2])
                .expect("make_vec ys");
            (RefCell::new(ctx), xs, ys)
        },
        |(ctx_cell, xs, ys)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit_rel
                .call_func_owned(dot_rel, &mut ctx, &[xs, ys])
                .expect("dot_rel");
            let bits = w.as_f64().unwrap_or(0.0).to_bits();
            let _ = ctx.heap.release(w);
            black_box(bits)
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep_dot.metric, WorkMetric::RetiredInstructions);
    }
    rep_dot.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_dot.work_ratio <= 9.0, "ratio={}", rep_dot.work_ratio);
    rep_dot.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] dot_loop 1x->8x: Off={} Release={} ({:.2}x speedup) ratio={:.2}x",
        rep_off.work_large,
        rep_dot.work_large,
        rep_off.work_large as f64 / rep_dot.work_large.max(1) as f64,
        rep_dot.work_ratio,
    );

    let rep_sten = check_scaling(
        "bounds_elim_stencil_release",
        2_048,
        5,
        |n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let nw = OwnedWord::int(n as i64);
            let b1 = OwnedWord::f64(1.0);
            let xs = jit_rel
                .call_func_owned(mk_rel, &mut ctx, &[&nw, &b1])
                .expect("make_vec");
            (RefCell::new(ctx), xs)
        },
        |(ctx_cell, xs)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit_rel
                .call_func_owned(sten_rel, &mut ctx, &[xs])
                .expect("stencil");
            let bits = w.as_f64().unwrap_or(0.0).to_bits();
            let _ = ctx.heap.release(w);
            black_box(bits)
        },
    )?;
    rep_sten.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_sten.work_ratio <= 9.0, "ratio={}", rep_sten.work_ratio);
    rep_sten.assert_bytes(BytesExpectation::ExpectZero)?;

    // Negative control 1 (neg_quad): O(n^2) MUST fail Linear.
    let neg_quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(neg_quad.is_err(), "O(n^2) negative control must fail");

    // Negative control 2 (neg_sub): O(1) LCG MUST fail Linear { min_ratio: 1.5 }.
    let neg_sub = check_scaling(
        "neg_sub",
        2_048,
        5,
        |n| n as u64,
        |&seed| {
            let mut x = seed.wrapping_add(1);
            for _ in 0..64 {
                x = x
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            black_box(x)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 1.5 })
            .is_err(),
        "O(1) LCG negative control must fail Linear"
    );

    // Negative control 3 (neg_alloc): heap allocation MUST fail ExpectZero & pass MustAllocate.
    let neg_alloc = check_scaling(
        "neg_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    neg_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}
