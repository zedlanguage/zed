//! `W4` parity, CLIF hot-loop audit, edge-case, and selfhost lockstep suite for
//! flat unboxed `i64`/`f64` arrays (`ObjTag::FlatI64 = 20`, `ObjTag::FlatF64 = 21`)
//! and inline Cranelift fast paths.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, OptLevel, check_standalone_elf,
    inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, PackageConfig, RunConfig, SyntaxMode, build_aot,
    compile_source, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    run_jit, verify_differential_with_mode,
};
use zed_rt::ObjTag;

type TestRes = Result<(), Box<dyn Error>>;

const LEVENSHTEIN_DP_SRC: &str = r#"
make_row(i: int[0..=100000], n: int[0..=100000], acc: [int[0..=100000]]) -> [int[0..=100000]] =
    if i > n { acc } else {
        ni = if i < 100000 then i + 1 else 100000;
        make_row(ni, n, acc.push(i))
    };

dp_row(
    j: int[1..=100000],
    n: int[0..=100000],
    ch_a: int[0..=255],
    bs: [int[0..=255]],
    prev: [int[0..=100000]],
    curr: [int[0..=100000]],
) -> [int[0..=100000]] =
    if j > n { curr } else {
        ch_b = bs[j - 1] else #outOfBounds -> 0;
        cost = if ch_a == ch_b then 0 else 1;
        up_raw = prev[j] else #outOfBounds -> 0;
        left_raw = curr[j - 1] else #outOfBounds -> 0;
        diag_raw = prev[j - 1] else #outOfBounds -> 0;
        up = if up_raw < 100000 then up_raw + 1 else 100000;
        left = if left_raw < 100000 then left_raw + 1 else 100000;
        diag = if diag_raw + cost <= 100000 then diag_raw + cost else 100000;
        m1 = if up < left then up else left;
        best = if m1 < diag then m1 else diag;
        next_curr = curr.set(j, best) else #outOfBounds -> curr;
        nj = if j < 100000 then j + 1 else 100000;
        dp_row(nj, n, ch_a, bs, prev, next_curr)
    };

dp_outer(
    i: int[1..=100000],
    m: int[0..=100000],
    n: int[0..=100000],
    as_arr: [int[0..=255]],
    bs: [int[0..=255]],
    prev: [int[0..=100000]],
    curr: [int[0..=100000]],
) -> int[0..=100000] =
    if i > m {
        prev[n] else #outOfBounds -> 0
    } else {
        ch_a = as_arr[i - 1] else #outOfBounds -> 0;
        c0 = curr.set(0, i) else #outOfBounds -> curr;
        c1 = dp_row(1, n, ch_a, bs, prev, c0);
        ni = if i < 100000 then i + 1 else 100000;
        dp_outer(ni, m, n, as_arr, bs, c1, prev)
    };

main() -> int = {
    a = [107, 105, 116, 116, 101, 110];
    b = [115, 105, 116, 116, 105, 110, 103];
    prev = make_row(0, 7, []);
    curr = make_row(0, 7, []);
    dp_outer(1, 6, 7, a, b, prev, curr)
};
"#;

const F64_AND_EDGE_CASES_SRC: &str = r#"
build_f64(i: int[0..=10000], n: int[0..=10000], acc: [f64]) -> [f64] =
    if i >= n { acc } else {
        ni = if i < 10000 then i + 1 else 10000;
        build_f64(ni, n, acc.push(f64(i) * 0.5 + 1.0))
    };

scale_f64(i: int[0..=10000], n: int[0..=10000], xs: [f64]) -> [f64] =
    if i >= n { xs } else {
        v = xs[i] else #outOfBounds -> 0.0;
        xs2 = xs.set(i, v * 2.0 + 0.25) else #outOfBounds -> xs;
        ni = if i < 10000 then i + 1 else 10000;
        scale_f64(ni, n, xs2)
    };

sum_f64(i: int[0..=10000], n: int[0..=10000], xs: [f64], acc: f64) -> f64 =
    if i >= n { acc } else {
        v = xs[i] else #outOfBounds -> 0.0;
        ni = if i < 10000 then i + 1 else 10000;
        sum_f64(ni, n, xs, acc + v)
    };

main() -> (f64, bool, bool, bool, int, int) = {
    xs0 = build_f64(0, 8, []);
    // Shared COW negative control: mutating `xs1` must never alias `xs0`.
    xs1 = scale_f64(0, 8, xs0);
    s0 = sum_f64(0, 8, xs0, 0.0);
    s1 = sum_f64(0, 8, xs1, 0.0);
    // Slicing, concat, equality, type tests, OOB restitution, and BigInt promotion.
    a: [int] = [1, 2, 3, 4];
    b: [int] = a.set(1, 20) else #outOfBounds -> a;
    oob_keep: [int] = b.set(99, 777) else #outOfBounds -> b;
    sl: [int] = oob_keep.slice(1, 3);
    cat: [int] = sl ++ [5];
    big = 1000000000000000000000;
    prom_push: [int] = cat.push(big);
    prom_set: [int] = a.set(0, big) else #outOfBounds -> a;
    eq_ok = (cat == [20, 3, 5]) && (a[1] else #outOfBounds -> -1) == 2 && (oob_keep[1] else #outOfBounds -> -1) == 20;
    ty_ok = (xs1 is [f64]) && (a is [int]);
    prom_ok = (prom_push[3] else #outOfBounds -> 0) == big && (prom_set[0] else #outOfBounds -> 0) == big;
    (s0 + s1, eq_ok, ty_ok, prom_ok, prom_push.len, cat.len)
};
"#;

const BOUNDS_ELIDED_SRC: &str = r#"
fixed_update(k: int[0..=3]) -> int[0..=1000] = {
    a = [10, 20, 30, 40];
    b = a.set(k, 99);
    b[k]
};
main() -> int = fixed_update(2);
"#;

#[test]
fn clif_audit_proves_zero_hot_calls_in_dp_loop_and_bounds_elision() -> TestRes {
    // 1. Levenshtein DP inner loop `dp_row`: hot blocks MUST emit inline uload8/uload32/load/store
    //    with ZERO runtime calls to array_get, pvec_set, len, or user_atom_id on the hot path!
    let unit = compile_source("w4_dp.zed", LEVENSHTEIN_DP_SRC, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let clif_fns = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    let dp_clif = clif_fns
        .iter()
        .find(|f| f.name == "dp_row")
        .map(|f| f.clif.as_str())
        .ok_or("missing dp_row CLIF")?;
    assert!(
        dp_clif.contains("uload8.i64"),
        "expected inline ObjTag uload8 in dp_row:\n{dp_clif}"
    );
    assert!(
        dp_clif.contains("uload32"),
        "expected inline len uload32 in dp_row:\n{dp_clif}"
    );
    assert!(
        dp_clif.contains("+24"),
        "expected inline +24 flat payload access in dp_row:\n{dp_clif}"
    );
    // Every block containing `+24` (the hot flat load/store fast blocks) must contain ZERO `call`s!
    let mut fast_blocks_checked = 0usize;
    for blk in dp_clif.split("\nblock").skip(1) {
        if blk.contains("+24") {
            assert!(
                !blk.contains("call "),
                "hot flat-vec block must contain ZERO calls:\nblock{blk}"
            );
            assert!(
                !blk.contains(" cold:"),
                "hot flat-vec block must not be marked cold:\nblock{blk}"
            );
            fast_blocks_checked += 1;
        }
    }
    assert!(
        fast_blocks_checked >= 4,
        "expected >= 4 inline +24 fast blocks in dp_row (3 reads + 1 store), got {fast_blocks_checked}\n{dp_clif}"
    );
    // Every block calling `array_get`, `pvec_set`, `user_atom_id`, or `len` in `dp_row` MUST be `cold:`!
    for blk in dp_clif.split("\nblock").skip(1) {
        if blk.contains("call ") {
            let header = blk.lines().next().unwrap_or("");
            let is_else_cleanup = blk.contains("iconst.i64 0\n") || blk.contains("jump block");
            assert!(
                header.contains("cold")
                    || (is_else_cleanup
                        && !blk.contains("array_get")
                        && !blk.contains("pvec_set")
                        && !blk.contains("user_atom_id")),
                "every runtime call in dp_row must be on a cold fallback block:\nblock{blk}"
            );
        }
    }

    // 2. Bounded fixed-length `ArrayGet` + `ArraySet` elides the bounds check completely.
    let b_unit = compile_source("w4_bounds.zed", BOUNDS_ELIDED_SRC, CompileConfig::default())?;
    assert!(!b_unit.has_errors());
    let b_res = b_unit.residual().ok_or("missing residual")?;
    let b_clif = inspect_module_codegen(
        &b_res.residual_module,
        &b_res.residual_rc_plan,
        b_unit.atoms,
        Some(&b_unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::Clif,
        },
    )?;
    let fu = b_clif
        .iter()
        .find(|f| f.name == "fixed_update")
        .ok_or("missing fixed_update CLIF")?;
    assert!(
        fu.opt_stats.elided_bounds_checks >= 2,
        "expected >= 2 elided bounds checks (ArraySet + ArrayGet), got {:?}",
        fu.opt_stats
    );
    assert!(
        !fu.clif.contains("uload32"),
        "bounds-elided fixed_update must NOT emit uload32 length check:\n{}",
        fu.clif
    );
    let jit_b = run_jit(&b_unit, &RunConfig::default(), None)?;
    assert_eq!(jit_b.canonical, "int:99");
    assert_eq!(jit_b.live_objects, 0);
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf_audit() -> TestRes {
    for (name, src, want) in [
        ("w4_levenshtein_dp", LEVENSHTEIN_DP_SRC, "int:3"),
        ("w4_f64_edge_cases", F64_AND_EDGE_CASES_SRC, ""),
        ("w4_bounds_elided", BOUNDS_ELIDED_SRC, "int:99"),
    ] {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(
            rep.kernel_canonical, rep.jit_pre_pe_canonical,
            "[{name}] kernel != Pre-PE JIT"
        );
        assert_eq!(
            rep.kernel_canonical, rep.jit_post_pe_canonical,
            "[{name}] kernel != Post-PE JIT"
        );
        assert_eq!(
            rep.kernel_canonical, rep.aot_canonical,
            "[{name}] kernel != stripped AOT ELF"
        );
        if !want.is_empty() {
            assert_eq!(rep.kernel_canonical, want, "[{name}] unexpected result");
        }
        assert!(
            rep.aot_size_bytes < 1_000_000,
            "[{name}] stripped AOT ELF >= 1 MB: {}",
            rep.aot_size_bytes
        );

        // Standalone ELF symbol & leak audit on the compiled unit.
        let unit = compile_source_with_mode(
            &format!("{name}.zed"),
            src,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(jit_out.live_objects, 0, "[{name}] JIT leaked objects");
        let tmp =
            std::env::temp_dir().join(format!("zed_w4_elf_audit_{name}_{}", std::process::id()));
        let aot = build_aot(&unit, &BuildConfig::new(&tmp))?;
        assert!(aot.binary.size_bytes < 1_000_000);
        let elf = std::fs::read(&tmp)?;
        check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
        let _ = std::fs::remove_file(&tmp);
    }
    Ok(())
}

#[test]
fn selfhost_flat_vec_and_ssa_flat_vec_lockstep_parity() -> TestRes {
    let ws = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let sh = ws.join("zed/selfhost");
    let src = r#"
import rt.heap.{heap_new, heap_retain_live, heap_release_live, heap_header};
import rt.heap_tags.{obj_tag_flat_i64, obj_tag_flat_f64, obj_tag_pvec_root};
import rt.flat_vec.{
  heap_alloc_flat_i64,
  heap_alloc_flat_filled,
  heap_flat_get,
  heap_flat_len,
  heap_flat_push,
  heap_flat_set,
  heap_flat_slice,
};
import rt.word.{word_int, word_unit, word_as_int};
import codegen.s3_core.clif_ir.{IrSig, ir_func_new, ir_func_dump};
import codegen.ssa_flat_vec.{emit_array_get_flat_fast, emit_array_set_flat_fast, emit_array_push_flat_fast};

main() -> (int, int, int, bool, bool) {
  h0 = heap_new();
  (h1, a) = match heap_alloc_flat_i64(h0, [10, 20, 30], 4) { #rtErr(_) -> (h0, word_int(0)), p -> p };
  (h2, a2) = match heap_flat_set(h1, a, 1, word_int(200)) { #rtErr(_) -> (h1, a), p -> p };
  (h3, a3) = match heap_flat_push(h2, a2, word_int(40)) { #rtErr(_) -> (h2, a2), p -> p };
  h4 = heap_retain_live(h3, a3);
  (h5, b) = match heap_flat_set(h4, a3, 0, word_int(999)) { #rtErr(_) -> (h4, a3), p -> p };
  v_a0 = match heap_flat_get(h5, a3, 0) { #rtErr(_) -> -1, w -> match word_as_int(w) { #none -> -1, n -> n } };
  v_b0 = match heap_flat_get(h5, b, 0) { #rtErr(_) -> -1, w -> match word_as_int(w) { #none -> -1, n -> n } };
  (h6, prom) = match heap_flat_push(h5, b, word_unit()) { #rtErr(_) -> (h5, b), p -> p };
  prom_tag = match heap_header(h6, prom) { #rtErr(_) -> -1, hdr -> hdr.tag };
  (h7, sl) = match heap_flat_slice(h6, a3, 1, 3) { #rtErr(_) -> (h6, a3), p -> p };
  sl_len = match heap_flat_len(h7, sl) { #rtErr(_) -> -1, n -> n };
  h8 = heap_release_live(heap_release_live(heap_release_live(h7, sl), prom), a3);
  live_ok = h8.stats.live_objects == 0 && prom_tag == obj_tag_pvec_root();

  f0 = ir_func_new("probe", IrSig(params: [], returns: []));
  p1 = emit_array_get_flat_fast(f0, 0, 1, #wordReg(2, 3), #i64Reg(4), #unboxedI64, false);
  p2 = emit_array_set_flat_fast(p1[0], 0, 1, #wordReg(2, 3), #i64Reg(4), #i64Reg(5), #boxedWord, 1, false);
  p3 = emit_array_push_flat_fast(p2[0], 0, 1, #wordReg(2, 3), #i64Reg(5), #boxedWord);
  dump = ir_func_dump(p3[0]);
  ir_ok = dump.len > 40 && obj_tag_flat_i64() == 20 && obj_tag_flat_f64() == 21;
  (v_a0, v_b0, sl_len, live_ok, ir_ok)
}
"#;
    let tmp = std::env::temp_dir().join(format!("zed_w4_sh_probe_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp)?;
    std::fs::copy(sh.join("zed.manifest"), tmp.join("zed.manifest"))?;
    for dir in [
        "rt", "codegen", "hash", "num", "span", "ds", "intern", "zir",
    ] {
        copy_zed_tree(&sh.join(dir), &tmp.join(dir))?;
    }
    let entry = tmp.join("w4_selfhost_probe.zed");
    std::fs::write(&entry, src)?;
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let loaded = load_workspace_from_file(&entry, &pkg_cfg)?;
    let linked = link_workspace_to_source(&loaded);
    let _ = std::fs::remove_dir_all(&tmp);
    let unit = compile_source_with_mode(
        "w4_selfhost_probe.zed",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "selfhost probe compile errors:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(
        out.canonical,
        "tuple:(int:10,int:999,int:2,bool:true,bool:true)"
    );
    assert_eq!(out.live_objects, 0);
    assert_eq!(ObjTag::FlatI64 as u8, 20);
    assert_eq!(ObjTag::FlatF64 as u8, 21);
    Ok(())
}

fn copy_zed_tree(src: &std::path::Path, dst: &std::path::Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dst)?;
    for entry in std::fs::read_dir(src)? {
        let entry = entry?;
        let p = entry.path();
        let target = dst.join(entry.file_name());
        if p.is_dir() {
            copy_zed_tree(&p, &target)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            std::fs::copy(&p, &target)?;
        }
    }
    Ok(())
}
