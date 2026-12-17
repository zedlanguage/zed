//! P1 Symbolic Loop Bounds-Check Elimination (`proof_opts` / `proof_opts_bce`)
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
use zed_zir::{NodeKind, PrimOp, ValueId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LOOP_PATTERNS_SRC: &str = r#"
local make_tbl(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push((i * 17 + 5) mod 251);
  out'
};

scan_while_len(tbl: [int]) -> int = loop i {
  initial acc = 0;
  while i < tbl.len;
  v = tbl[i] else #_ -> 0;
  acc' = acc + v;
  acc'
};

scan_while_guarded_n(tbl: [int], n: int) -> int =
  if n <= tbl.len {
    loop i {
      initial acc = 0;
      while i < n;
      v = tbl[i] else #_ -> 0;
      acc' = acc + v;
      acc'
    }
  } else {
    -1
  };

scan_break_guarded_n(tbl: [int], n: int) -> int =
  if n <= tbl.len {
    res = loop {
      initial i = 0;
      initial .acc = 0;
      if i >= n { break; };
      v = tbl[i] else #_ -> 0;
      acc' = acc + v;
      i' = i + 1;
    };
    res.acc
  } else {
    -1
  };

scan_bytes_len(bs: Bytes) -> int = loop i {
  initial acc = 0;
  while i < bs.len;
  b = bs[i] else #_ -> 0;
  acc' = acc + b;
  acc'
};

scan_base_plus_i(tbl: [int], base: int, k: int) -> int =
  if base >= 0 && k >= 0 && base + k <= tbl.len {
    loop i {
      initial acc = 0;
      while i < k;
      v = tbl[base + i] else #_ -> 0;
      acc' = acc + v;
      acc'
    }
  } else {
    -1
  };

scan_nested_2d(grid: [int], rows: int, cols: int) -> int =
  if rows >= 0 && cols >= 0 && rows * cols <= grid.len {
    loop r {
      initial total = 0;
      while r < rows;
      base = r * cols;
      row_sum = loop c {
        initial s = 0;
        while c < cols;
        v = grid[base + c] else #_ -> 0;
        s' = s + v;
        s'
      };
      total' = total + row_sum;
      total'
    }
  } else {
    -1
  };

mutate_in_place_len(tbl: [int]) -> int {
  updated = loop i {
    initial a = tbl;
    while i < tbl.len;
    cur = a[i] else #_ -> 0;
    a' = a.set(i, cur + 1) else #_ -> a;
    a'
  };
  scan_while_len(updated)
}

main() -> int {
  t = make_tbl(16);
  s1 = scan_while_len(t);
  s2 = scan_while_guarded_n(t, 12);
  s3 = scan_break_guarded_n(t, 12);
  s4 = scan_base_plus_i(t, 4, 8);
  s5 = scan_nested_2d(t, 4, 4);
  s6 = mutate_in_place_len(t);
  s1 + s2 + s3 + s4 + s5 + s6
}
"#;

const FAIL_CLOSED_SRC: &str = r#"
unguarded_n(tbl: [int], n: int) -> int = {
  res = loop {
    initial i = 0;
    initial .acc = 0;
    if i >= n { break; };
    v = tbl[i] else #outOfBounds -> -999;
    acc' = acc + v;
    i' = i + 1;
  };
  res.acc
};

neg_start(tbl: [int]) -> int = {
  res = loop {
    initial i = -1;
    initial .acc = 0;
    if i >= tbl.len { break; };
    v = tbl[i] else #outOfBounds -> -777;
    acc' = acc + v;
    i' = i + 1;
  };
  res.acc
};

@cryptosafe
cs_guarded(tbl: [int], i: int) -> int =
  if i >= 0 && i < tbl.len { tbl[i] else #_ -> 0 } else { -1 };

main() -> int {
  t = [10, 20, 30];
  e: [int] = [];
  a = unguarded_n(t, 5);
  b = unguarded_n(e, 1);
  c = neg_start(t);
  d = cs_guarded(t, 1);
  a + b + c + d
}
"#;

const PMU_SCAN_SRC: &str = r#"
make_tbl(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push((i * 31 + 7) mod 1021);
  out'
};

scan_sum_guarded(tbl: [int]) -> int = loop i {
  initial acc = 0;
  while i < tbl.len;
  v = tbl[i] else #_ -> 0;
  acc' = acc + v;
  acc'
};

main() -> int = scan_sum_guarded(make_tbl(64));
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

fn count_param0_bce(cu: &CompiledUnit, fn_name: &str) -> Result<(usize, usize), Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    let m = &res.residual_module;
    let plan = analyze_module_opts(m, &res.residual_rc_plan, true);
    let fid = find_func(cu, fn_name)?;
    let entry_body = m.funcs.get(fid).ok_or("missing func")?.body;
    let p0: Option<ValueId> = m
        .regions
        .get(entry_body)
        .and_then(|r| r.params.first().copied());
    let mut stack = vec![entry_body];
    let mut visited = Vec::new();
    let (mut total, mut elided) = (0usize, 0usize);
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
                    let target = m.node_inputs(nid).and_then(|ins| ins.first().copied());
                    if p0.is_none() || target == p0 || fn_name == "mutate_in_place_len" {
                        total += 1;
                        if plan.node(nid).elide_bounds {
                            elided += 1;
                        }
                    }
                }
                NodeKind::Gamma { branches } => {
                    stack.extend(m.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Theta { body } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in m.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    Ok((total, elided))
}

#[test]
fn symbolic_bce_fires_on_real_zed_loops_and_preserves_fail_closed_guards() -> TestRes {
    let cu = compile_unit("loop_patterns", LOOP_PATTERNS_SRC, MiddleEndLevel::Release)?;
    for fname in [
        "scan_while_len",
        "scan_while_guarded_n",
        "scan_break_guarded_n",
        "scan_bytes_len",
        "scan_base_plus_i",
        "scan_nested_2d",
        "mutate_in_place_len",
    ] {
        let (total, elided) = count_param0_bce(&cu, fname)?;
        assert!(
            total >= 1 && elided == total,
            "expected 100% BCE in `{fname}`: elided={elided}/{total}"
        );
    }

    let fc_cu = compile_unit("fail_closed", FAIL_CLOSED_SRC, MiddleEndLevel::Release)?;
    for fname in ["unguarded_n", "neg_start", "cs_guarded"] {
        let (total, elided) = count_param0_bce(&fc_cu, fname)?;
        assert!(
            total >= 1 && elided == 0,
            "fail-closed `{fname}` must NOT elide user bounds: elided={elided}/{total}"
        );
    }

    let jit = compile_jit(&fc_cu, OptLevel::Speed)?;
    let entry = find_func(&fc_cu, "main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_func_owned(entry, &mut ctx, &[])?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    assert_eq!(val, -3634);
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn bce_four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join(format!("zed_bce_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    for (name, src) in [
        ("loop_patterns", LOOP_PATTERNS_SRC),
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
fn bce_loop_scan_core0_pmu_scaling_1x_to_8x_zero_heap() -> TestRes {
    let cu = compile_unit("pmu_scan", PMU_SCAN_SRC, MiddleEndLevel::Release)?;
    let (total, elided) = count_param0_bce(&cu, "scan_sum_guarded")?;
    assert!(total >= 1 && elided == total, "BCE {elided}/{total}");

    let make_fid = find_func(&cu, "make_tbl")?;
    let scan_fid = find_func(&cu, "scan_sum_guarded")?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;

    let rep = check_scaling(
        "bce_scan_guarded",
        2_048,
        5,
        |n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let n_arg = OwnedWord::int(n as i64);
            let tbl = jit
                .call_func_owned(make_fid, &mut ctx, &[&n_arg])
                .expect("make_tbl");
            (RefCell::new(ctx), tbl)
        },
        |(ctx_cell, tbl)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit
                .call_func_owned(scan_fid, &mut ctx, &[tbl])
                .expect("scan_sum_guarded");
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    )?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 9.0,
        "expected <=9.0x, got {}",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // Fail-closed negative control: O(n^2) quadratic loop MUST fail Linear expectation.
    let neg_cu = compile_unit("neg_quad", NEG_QUADRATIC_SRC, MiddleEndLevel::Release)?;
    let neg_fid = find_func(&neg_cu, "run_quadratic")?;
    let neg_jit = compile_jit(&neg_cu, OptLevel::Speed)?;
    let neg_rep = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let arg = OwnedWord::int(black_box(n));
            let w = neg_jit
                .call_func_owned(neg_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    );
    assert!(neg_rep.is_err(), "O(n^2) negative control MUST fail closed");
    Ok(())
}
