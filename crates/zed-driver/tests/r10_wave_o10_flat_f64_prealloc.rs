//! Wave O10 parity, CLIF hot-loop audit, loop-builder preallocation, budget safety,
//! and selfhost lockstep suite for unboxed `FlatF64` (`[f64]`), `Bytes` (`uload8`),
//! and static trip-count capacity preallocation.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::{Path, PathBuf};

use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, OptLevel, analyze_module_opts,
    check_standalone_elf, inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, PackageConfig, RunConfig, SyntaxMode, build_aot,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file, run_jit,
    verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const CLIF_AUDIT_SRC: &str = r#"
build_f64(n: int[0..=200000]) -> [f64] = {
    r = loop i {
        initial .out: [f64] = [];
        while i < n;
        out' = out.push(f64(i) * 0.25 + 1.0);
    };
    r.out
};

build_i64(n: int[0..=200000]) -> [int] = {
    r = loop i {
        initial .out: [int] = [];
        while i <= n;
        out' = out.push(i * 3 + 1);
    };
    r.out
};

build_boxed(n: int[0..=200000]) -> [{ k: int, v: int }] = {
    r = loop i {
        initial .out: [{ k: int, v: int }] = [];
        while i < n;
        out' = out.push({ k: i, v: i + 1 });
    };
    r.out
};

dot_f64(a: [f64], b: [f64]) -> f64 = {
    r = loop i {
        initial .sum: f64 = 0.0;
        while i < a.len;
        av = a[i] else #outOfBounds -> 0.0;
        bv = b[i] else #outOfBounds -> 0.0;
        sum' = sum + av * bv;
    };
    r.sum
};

sum_bytes(bs: Bytes) -> int = {
    r = loop i {
        initial .acc: int = 0;
        while i < bs.len;
        v = bs[i] else #outOfBounds -> 0;
        acc' = acc + v;
    };
    r.acc
};

main() -> f64 = {
    a = build_f64(64);
    b = build_f64(64);
    xs = build_i64(8);
    recs = build_boxed(4);
    bs = Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18);
    dot_f64(a, b) + f64(sum_bytes(bs) + xs.len + recs.len)
};
"#;

const FLAT_F64_EDGE_CASES_SRC: &str = r#"
build_f64(n: int[-10..=1000]) -> [f64] = {
    r = loop i {
        initial .out: [f64] = [];
        while i < n;
        out' = out.push(f64(i) * 0.5 - 2.0);
    };
    r.out
};

scale_in_place(xs: [f64]) -> [f64] = {
    r = loop i {
        initial .cur: [f64] = xs;
        while i < xs.len;
        v = cur[i] else #outOfBounds -> 0.0;
        cur' = cur.set(i, v * 2.0 + 0.25) else #outOfBounds -> cur;
    };
    r.cur
};

main() -> (int, int, f64, f64, bool, bool, f64) = {
    neg = build_f64(-3);
    emp = build_f64(0);
    base = build_f64(16);
    // Shared alias (RC == 2) forces COW on scale_in_place while preserving `base`.
    scaled = scale_in_place(base);
    b0 = base[0] else #outOfBounds -> 99.0;
    s0 = scaled[0] else #outOfBounds -> 99.0;
    // IEEE-754 special values: -0.0, +Inf, -Inf, NaN canonicalization.
    sp = [-0.0, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0];
    sp2 = sp.push(3.5);
    inf_ok = (sp2[1] else #outOfBounds -> 0.0) > 1.0e300;
    nan_v = sp2[3] else #outOfBounds -> 0.0;
    nan_ok = nan_v != nan_v;
    last = sp2[4] else #outOfBounds -> 0.0;
    (neg.len, emp.len, b0, s0, inf_ok, nan_ok, last)
};
"#;

const BYTES_AND_Q4_Q8_SRC: &str = r#"
make_bytes(n: int[0..=256]) -> Bytes = {
    base = Bytes(
        19, 52, 86, 120, 154, 188, 222, 240,
        17, 34, 51, 68, 85, 102, 119, 136
    );
    r = loop i {
        initial .acc: Bytes = base;
        while i < n;
        acc' = acc ++ base;
    };
    r.acc
};

raw_byte(bs: Bytes, i: int[0..=100]) -> int | #outOfBounds = bs[i];

sum_bytes_range(bs: Bytes) -> int = {
    n = bs.len;
    r = loop i {
        initial .acc: int = 0;
        while i < n;
        acc' = acc + (bs[i] else #outOfBounds -> 0);
    };
    r.acc
};

q4_q8_row(w: Bytes, x: Bytes, blocks: int[0..=32]) -> int = {
    r = loop b {
        initial .acc: int = 0;
        while b < blocks;
        wb = b * 16;
        xb = b * 32;
        inner = loop k {
            initial .s: int = 0;
            while k < 16;
            p = w[wb + k] else #outOfBounds -> 0;
            lo = bitAnd(p, 15) - 8;
            hi = shr(p, 4) - 8;
            x0 = (x[xb + k] else #outOfBounds -> 0) - 128;
            x1 = (x[xb + 16 + k] else #outOfBounds -> 0) - 128;
            s' = s + lo * x0 + hi * x1;
        };
        acc' = acc + inner.s;
    };
    r.acc
};

main() -> (int, int, int, int, int) = {
    small = Bytes(5, 10, 15, 20);
    heap_bs = make_bytes(3);
    sub = heap_bs.slice(7, 23);
    oob = small[99] else #outOfBounds -> -7;
    rb = match raw_byte(heap_bs, 2) { #outOfBounds -> -1, v -> v };
    w = make_bytes(3);
    x = make_bytes(7);
    (sum_bytes_range(small) + rb, small.len, sum_bytes_range(sub), oob, q4_q8_row(w, x, 4))
};
"#;

const ADVERSARIAL_HUGE_N_SRC: &str = r#"
huge_early_exit(n: int[0..=200000]) -> [f64] = {
    r = loop i {
        initial .out: [f64] = [];
        while i < n;
        out' = if i < 4 { out.push(f64(i) + 1.0) } else { out };
    };
    r.out
};

main() -> (int, f64) = {
    xs = huge_early_exit(200000);
    (xs.len, xs[3] else #outOfBounds -> -1.0)
};
"#;

fn copy_zed_tree(src: &Path, dst: &Path) -> TestRes {
    std::fs::create_dir_all(dst)?;
    for entry in std::fs::read_dir(src)? {
        let e = entry?;
        let ty = e.file_type()?;
        let p = e.path();
        let out = dst.join(e.file_name());
        if ty.is_dir() {
            copy_zed_tree(&p, &out)?;
        } else if p.extension().is_some_and(|x| x == "zed") {
            std::fs::copy(&p, &out)?;
        }
    }
    Ok(())
}

#[test]
fn clif_hot_loop_fast_paths_prealloc_and_bounds_elision() -> TestRes {
    let unit = compile_source_with_mode(
        "o10_clif_audit.zed",
        CLIF_AUDIT_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;

    // Verify Theta `while i < seq.len` bounds elision triggers when proof opts are enabled.
    let plan = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, true);
    assert!(
        plan.stats.elided_bounds_checks >= 2,
        "expected >= 2 elided bounds checks (dot_f64 + sum_bytes), got {}",
        plan.stats.elided_bounds_checks
    );
    let plan_off = analyze_module_opts(&res.residual_module, &res.residual_rc_plan, false);
    assert_eq!(plan_off.stats.elided_bounds_checks, 0);

    let clif_fns = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    let by_name = |name: &str| -> Result<&str, Box<dyn Error>> {
        clif_fns
            .iter()
            .find(|f| f.name == name)
            .map(|f| f.clif.as_str())
            .ok_or_else(|| format!("missing CLIF for {name}").into())
    };

    // Cranelift CLIF formats imported runtime calls as `fnN = u0:K sigM` (4-arg i64 -> i64, i64).
    // Verify preallocation emits the `isub.i64` + `select` capacity clamp before the loop in all 3
    // builders, and `build_f64` emits inline `FlatF64` `store notrap aligned` with `cold:` fallback.
    for builder in ["build_f64", "build_i64", "build_boxed"] {
        let clif = by_name(builder)?;
        assert!(
            clif.contains("isub.i64") && clif.contains("select"),
            "{builder} must preallocate capacity via clamped trip-count before loop:\n{clif}"
        );
    }
    assert!(
        by_name("build_f64")?.contains("store notrap aligned")
            && by_name("build_f64")?.contains("cold:"),
        "build_f64 must emit inline FlatF64 store with cold fallback"
    );
    let dot_clif = by_name("dot_f64")?;
    assert!(dot_clif.contains("load.f64"), "dot_f64 must emit load.f64");
    let bytes_clif = by_name("sum_bytes")?;
    assert!(
        bytes_clif.contains("uload8"),
        "sum_bytes must emit inline uload8:\n{bytes_clif}"
    );

    // Negative control: disabling proof opts removes preallocation call.
    let clif_off = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: false,
        },
    )?;
    let build_off = clif_off
        .iter()
        .find(|f| f.name == "build_f64")
        .ok_or("missing build_f64 (proof opts off)")?;
    assert!(
        !build_off.clif.contains("isub.i64"),
        "negative control: proof_opts=false must not emit inline FlatF64 fast-path store"
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf_audit() -> TestRes {
    for (name, src) in [
        ("o10_clif_audit", CLIF_AUDIT_SRC),
        ("o10_flat_f64_edge_cases", FLAT_F64_EDGE_CASES_SRC),
        ("o10_bytes_and_q4_q8", BYTES_AND_Q4_Q8_SRC),
    ] {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "[{name}]");
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical, "[{name}]");
        assert_eq!(rep.kernel_canonical, rep.aot_canonical, "[{name}]");
        assert!(
            rep.aot_size_bytes < 1_000_000,
            "[{name}] stripped AOT ELF >= 1 MB: {}",
            rep.aot_size_bytes
        );

        let unit = compile_source_with_mode(
            &format!("{name}.zed"),
            src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit_out.live_objects, 0, "[{name}] JIT leaked objects");

        let tmp =
            std::env::temp_dir().join(format!("zed_o10_elf_audit_{name}_{}", std::process::id()));
        let aot = build_aot(&unit, &BuildConfig::new(&tmp))?;
        assert!(aot.binary.size_bytes < 1_000_000);
        let elf = std::fs::read(&tmp)?;
        check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
        let _ = std::fs::remove_file(&tmp);
    }
    Ok(())
}

#[test]
fn adversarial_huge_trip_count_budget_safety() -> TestRes {
    let unit = compile_source_with_mode(
        "o10_huge_n.zed",
        ADVERSARIAL_HUGE_N_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    // Tight 64 KiB budget: speculative n=200_000 (1.6 MB unclamped) MUST clamp on loop entry
    // without OOMing and return the exact 4-element result with 0 live objects.
    let tight = RunConfig {
        main_limits: zed_rt::MainLimits {
            max_heap_bytes: Some(64 * 1024),
            ..zed_rt::MainLimits::default()
        },
        ..RunConfig::default()
    };
    let out = run_jit(&unit, &tight, None)?;
    assert_eq!(out.live_objects, 0, "huge-n early-exit must not leak");
    assert_eq!(out.canonical, "tuple:(int:4,f64:0x4010000000000000)");

    // Negative control: impossibly tiny 16-byte budget must fail cleanly with OOM or error.
    let impossible = RunConfig {
        main_limits: zed_rt::MainLimits {
            max_heap_bytes: Some(16),
            ..zed_rt::MainLimits::default()
        },
        ..RunConfig::default()
    };
    let res = run_jit(&unit, &impossible, None);
    let failed_or_oom = match res {
        Err(_) => true,
        Ok(o) => o.canonical != "tuple:(int:4,f64:0x4010000000000000)",
    };
    assert!(
        failed_or_oom,
        "negative control: 16-byte budget must not succeed"
    );
    Ok(())
}

#[test]
fn selfhost_wave_o10_lockstep_parity() -> TestRes {
    let ws = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let sh = ws.join("zed/selfhost");
    let src = r#"
import rt.heap.{heap_new, heap_header, heap_release_live};
import rt.heap_tags.{obj_tag_flat_i64, obj_tag_flat_f64, obj_tag_array};
import rt.flat_vec_prealloc.{
  array_prealloc_boxed,
  array_prealloc_flat_f64,
  array_prealloc_flat_i64,
  clamped_prealloc_cap,
  heap_alloc_array_with_capacity,
};
import rt.word.{word_int};
import codegen.s3_core.clif_ir.{IrSig, ir_func_new, ir_func_dump};
import codegen.ssa_bytes_fast.{emit_bytes_get_fast, emit_bytes_len_fast};
import codegen.ssa_loop_prealloc.{
  can_elide_theta_index_bounds,
  compute_prealloc_cap,
  prealloc_kind_for_repr,
};

main() -> (int, int, bool, bool, bool) {
  h0 = heap_new();
  (h1, w1) = match heap_alloc_array_with_capacity(h0, array_prealloc_flat_f64(), 8) {
    #rtErr(_) -> (h0, word_int(0)),
    p -> p,
  };
  tag1 = match heap_header(h1, w1) { #rtErr(_) -> -1, hdr -> hdr.tag };
  cap1 = match heap_header(h1, w1) { #rtErr(_) -> -1, hdr -> hdr.cap };
  h2 = heap_release_live(h1, w1);
  clamped = clamped_prealloc_cap(h2, 1000000000, 8);
  rt_ok = h2.stats.live_objects == 0
    && tag1 == obj_tag_flat_f64()
    && cap1 == 8
    && clamped == 4194304
    && obj_tag_flat_i64() == 20
    && obj_tag_array() == 5;

  f0 = ir_func_new("bytes_probe", IrSig(params: [], returns: []));
  p1 = emit_bytes_get_fast(f0, 0, 1, #wordReg(2, 3), #i64Reg(4), #unboxedI64, true);
  p2 = emit_bytes_len_fast(p1[0], 0, 1, #wordReg(2, 3), #unboxedI64);
  ir_ok = ir_func_dump(p2[0]).len > 40;

  plan_ok = prealloc_kind_for_repr(#unboxedF64) == array_prealloc_flat_f64()
    && prealloc_kind_for_repr(#unboxedI64) == array_prealloc_flat_i64()
    && prealloc_kind_for_repr(#boxedWord) == array_prealloc_boxed()
    && compute_prealloc_cap(10, false) == 10
    && compute_prealloc_cap(10, true) == 11
    && compute_prealloc_cap(-5, false) == 0
    && can_elide_theta_index_bounds(0, 1, true, true)
    && !can_elide_theta_index_bounds(0, 2, true, true);
  (tag1, cap1, rt_ok, ir_ok, plan_ok)
}
"#;
    let tmp = std::env::temp_dir().join(format!("zed_o10_sh_probe_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp)?;
    std::fs::copy(sh.join("zed.manifest"), tmp.join("zed.manifest"))?;
    for dir in [
        "rt", "codegen", "hash", "num", "span", "ds", "intern", "zir",
    ] {
        copy_zed_tree(&sh.join(dir), &tmp.join(dir))?;
    }
    let entry = tmp.join("o10_selfhost_probe.zed");
    std::fs::write(&entry, src)?;
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let loaded = load_workspace_from_file(&entry, &pkg_cfg)?;
    let linked = link_workspace_to_source(&loaded);
    let unit = compile_source_with_mode(
        "o10_selfhost_probe.zed",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0);
    assert_eq!(
        out.canonical,
        "tuple:(int:21,int:8,bool:true,bool:true,bool:true)"
    );
    let _ = std::fs::remove_dir_all(&tmp);
    Ok(())
}
