//! Tight Loop-Index, Accumulator & Inter-Procedural Array-Length Domain Refinement
//! (`theta_iv_*`, `theta_acc_refine`, `theta_arr_refine`, `interproc_arr_domain*`)
//! end-to-end integration, soundness, 4-way differential parity (`< 1 MB` stripped
//! AOT ELF), and Core-0 hardware-PMU `1x -> 8x` scaling verification suite.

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
    analyze_module_opts, emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const REFINED_DOMAIN_SRC: &str = r#"
local build_bounded_tbl() -> [int] = loop i {
  initial out: [int] = [];
  while i < 32;
  out' = out.push((i * 19 + 7) mod 251);
  out'
};

local sum_prefix_helper(tbl: [int], lim: int) -> int = {
  fwd = loop i {
    initial acc = 0;
    while i < lim;
    v = tbl[i] else #_ -> 0;
    acc' = acc + v;
    acc'
  };
  brk = loop {
    initial j = 0;
    initial .acc = 0;
    if j >= lim { break; };
    v = tbl[j] else #_ -> 0;
    acc' = (acc * 33 + v) mod 65521;
    j' = j + 1;
  };
  fwd + brk.acc
};

local mutate_preserve_len(tbl: [int]) -> [int] = loop i {
  initial a = tbl;
  while i < 32;
  cur = a[i] else #_ -> 0;
  a' = a.set(i, (cur + 3) mod 251) else #_ -> a;
  a'
};

scan_bytes_acc(bs: Bytes) -> int = loop i {
  initial acc = 0;
  while i < bs.len;
  b = bs[i] else #_ -> 0;
  acc' = acc + b;
  acc'
};

scan_break_bytes_acc(bs: Bytes) -> int = {
  res = loop {
    initial i = 0;
    initial .acc = 0;
    if i >= bs.len { break; };
    b = bs[i] else #_ -> 0;
    acc' = acc + b;
    i' = i + 1;
  };
  res.acc
};

main() -> int {
  t0 = build_bounded_tbl();
  t1 = mutate_preserve_len(t0);
  a = sum_prefix_helper(t0, 32);
  b = sum_prefix_helper(t1, 24);
  c = sum_prefix_helper(t1, 16);
  d = sum_prefix_helper(t0, 8);
  a + b + c + d
}
"#;

const FAIL_CLOSED_SRC: &str = r#"
unguarded_lim(tbl: [int], lim: int) -> int = {
  res = loop {
    initial i = 0;
    initial .acc = 0;
    if i >= lim { break; };
    v = tbl[i] else #outOfBounds -> -999;
    acc' = acc + v;
    i' = i + 1;
  };
  res.acc
};

@cryptosafe
cs_scan(tbl: [int]) -> int = loop i {
  initial acc = 0;
  while i < tbl.len;
  v = tbl[i] else #_ -> 0;
  acc' = acc + v;
  acc'
};

bigint_overflow_acc(n: int) -> int = {
  step = 4611686018427387900;
  big = loop i {
    initial acc = step;
    while i < n;
    acc' = acc + step;
    acc'
  };
  (((big - step) - step) - step) - 4611686018427387800
};

main() -> int {
  t = [10, 20, 30];
  a = unguarded_lim(t, 5);
  b = cs_scan(t);
  c = bigint_overflow_acc(3);
  a + b + c
}
"#;

const PMU_ACC_SCAN_SRC: &str = r#"
make_byte_tbl(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push((i * 29 + 11) mod 256);
  out'
};

scan_bounded_acc(tbl: [int]) -> int = loop i {
  initial acc = 0;
  while i < tbl.len;
  v = tbl[i] else #_ -> 0;
  b = v mod 256;
  acc' = (acc + b) mod 1000000007;
  acc'
};

main() -> int = scan_bounded_acc(make_byte_tbl(64));
"#;

const NEG_QUADRATIC_SRC: &str = r#"
run_quadratic(n: int) -> int = loop i {
  initial total = 0;
  while i < n;
  inner = loop j {
    initial s = 0;
    while j < n;
    s' = s + ((i * 7 + j) mod 13);
    s'
  };
  total' = total + inner;
  total'
};
main() -> int = run_quadratic(16);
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

fn inspect_fn_bce_and_adds(
    cu: &CompiledUnit,
    fn_name: &str,
) -> Result<(usize, usize, usize, usize), Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    let m = &res.residual_module;
    let plan = analyze_module_opts(m, &res.residual_rc_plan, true);
    let fid = find_func(cu, fn_name)?;
    let entry_body = m.funcs.get(fid).ok_or("missing func")?.body;
    let mut stack = vec![entry_body];
    let mut visited = Vec::new();
    let (mut get_tot, mut get_bce, mut add_tot, mut add_i64) = (0usize, 0usize, 0usize, 0usize);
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
                NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArraySet | PrimOp::BytesGet) => {
                    get_tot += 1;
                    get_bce += usize::from(plan.node(nid).elide_bounds);
                }
                NodeKind::Prim(PrimOp::Add) => {
                    if let Some(f) = m.node_outputs(nid).and_then(|o| m.edge_fact(*o.first()?))
                        && f.ty == ZirType::Int
                    {
                        add_tot += 1;
                        let ok = f
                            .domain
                            .as_ref()
                            .and_then(|d| d.interval.as_ref())
                            .is_some_and(|iv| iv.lo.is_some() && iv.hi.is_some());
                        add_i64 += usize::from(ok);
                    }
                }
                NodeKind::Gamma { branches } => {
                    stack.extend(m.gamma_branches(branches).unwrap_or(&[]))
                }
                NodeKind::Theta { body } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    stack.extend(m.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                    stack.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    Ok((get_tot, get_bce, add_tot, add_i64))
}

#[test]
fn interproc_bce_and_bounded_accumulator_domains_fire_and_fail_closed() -> TestRes {
    let cu = compile_unit(
        "refined_domain",
        REFINED_DOMAIN_SRC,
        MiddleEndLevel::Release,
    )?;
    let (gt, gb, at, ab) = inspect_fn_bce_and_adds(&cu, "scan_bytes_acc")?;
    assert!(
        gt >= 1 && gb == gt && at >= 1 && ab == at,
        "scan_bytes_acc: {gb}/{gt} {ab}/{at}"
    );
    let (bgt, bgb, bat, bab) = inspect_fn_bce_and_adds(&cu, "scan_break_bytes_acc")?;
    assert!(
        bgt >= 1 && bgb * 4 >= bgt * 3 && bat >= 1 && bab * 2 >= bat,
        "scan_break_bytes_acc: bce={bgb}/{bgt} add={bab}/{bat}"
    );
    let (_, _, bt, bb) = inspect_fn_bce_and_adds(&cu, "build_bounded_tbl")?;
    assert!(bt >= 1 && bb == bt, "build_bounded_tbl: add={bb}/{bt}");
    let (mut helper_bce, mut helper_i64) = (0usize, 0usize);
    for f in cu
        .residual()
        .ok_or("no residual")?
        .residual_module
        .funcs
        .values()
    {
        if let Some(nm) = cu.interner.resolve(f.name)
            && nm.starts_with("sum_prefix_helper")
            && let Ok((_, b, _, a)) = inspect_fn_bce_and_adds(&cu, nm)
        {
            helper_bce += b;
            helper_i64 += a;
        }
    }
    assert!(
        helper_bce >= 6 && helper_i64 >= 20,
        "interproc helper: bce={helper_bce} add={helper_i64}"
    );

    let fc_cu = compile_unit("fail_closed", FAIL_CLOSED_SRC, MiddleEndLevel::Release)?;
    let (ugt, ugb, _, _) = inspect_fn_bce_and_adds(&fc_cu, "unguarded_lim")?;
    assert!(
        ugt >= 1 && ugb < ugt,
        "unguarded_lim must retain bounds check: {ugb}/{ugt}"
    );
    let (_, _, cat, cab) = inspect_fn_bce_and_adds(&fc_cu, "cs_scan")?;
    assert!(
        cat >= 2 && cab < cat,
        "@cryptosafe cs_scan must NOT stamp intervals: {cab}/{cat}"
    );
    let (_, _, big_adds, big_i64) = inspect_fn_bce_and_adds(&fc_cu, "bigint_overflow_acc")?;
    assert!(
        big_adds >= 1 && big_i64 < big_adds,
        "BigInt acc narrowed: {big_i64}/{big_adds}"
    );
    Ok(())
}

#[test]
fn refined_domain_four_way_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join(format!("zed_theta_arr_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    for (name, src) in [
        ("refined_domain", REFINED_DOMAIN_SRC),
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
            let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0);
            assert_eq!(format!("int:{val}"), rep.kernel_canonical);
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
fn theta_iv_arr_domain_core0_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let cu = compile_unit("pmu_acc_scan", PMU_ACC_SCAN_SRC, MiddleEndLevel::Release)?;
    let (gt, gb, at, ab) = inspect_fn_bce_and_adds(&cu, "scan_bounded_acc")?;
    assert!(gt >= 1 && gb == gt && at >= 1 && ab == at);

    let make_fid = find_func(&cu, "make_byte_tbl")?;
    let scan_fid = find_func(&cu, "scan_bounded_acc")?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;

    let scan_rep = check_scaling(
        "theta_acc_scan_zero_heap",
        2_048,
        5,
        |n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let n_arg = OwnedWord::int(n as i64);
            let tbl = jit
                .call_func_owned(make_fid, &mut ctx, &[&n_arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            (RefCell::new(ctx), tbl)
        },
        |(ctx_cell, tbl)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit
                .call_func_owned(scan_fid, &mut ctx, &[tbl])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(scan_rep.metric, WorkMetric::RetiredInstructions);
    }
    scan_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(scan_rep.work_ratio <= 9.0, "got {}", scan_rep.work_ratio);
    scan_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        scan_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );

    let build_rep = check_scaling(
        "theta_builder_must_alloc",
        256,
        5,
        |n| {
            let ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            (RefCell::new(ctx), n as i64)
        },
        |(ctx_cell, n)| {
            let mut ctx = ctx_cell.borrow_mut();
            let arg = OwnedWord::int(black_box(*n));
            let w = jit
                .call_func_owned(make_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let _ = ctx.heap.release(w);
            black_box(*n)
        },
    )?;
    build_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(build_rep.work_ratio <= 9.0, "got {}", build_rep.work_ratio);
    build_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        build_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    let neg_cu = compile_unit("neg_quad", NEG_QUADRATIC_SRC, MiddleEndLevel::Release)?;
    let neg_fid = find_func(&neg_cu, "run_quadratic")?;
    let neg_jit = compile_jit(&neg_cu, OptLevel::Speed)?;
    let neg_rep = check_scaling(
        "neg_quad",
        64,
        3,
        |n| {
            let ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            (RefCell::new(ctx), n as i64)
        },
        |(ctx_cell, n)| {
            let mut ctx = ctx_cell.borrow_mut();
            let arg = OwnedWord::int(black_box(*n));
            let w = neg_jit
                .call_func_owned(neg_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    );
    let lin = WorkExpectation::Linear { min_ratio: 1.5 };
    assert!(neg_rep.is_err() || neg_rep.is_ok_and(|r| r.assert_work(lin).is_err()));
    Ok(())
}
