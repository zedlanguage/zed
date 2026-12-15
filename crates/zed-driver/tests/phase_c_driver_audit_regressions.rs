//! Phase C Chunk 4 regression suite for `zed-driver`:
//! 1. Strictly iterative stack-safety & zero-leak error rollback in
//!    `kernel_to_word`, `word_to_kernel`, `format_word_surface`, and
//!    `values_bit_identical` on deeply nested values (`depth = 2000`).
//! 2. Self-contained external `DotAssign` `libzed` package compatibility
//!    (both pure `DotAssign` packages and mixed Legacy-entry + `DotAssign`
//!    `libzed` packages, plus `run_tests_file_with_mode` / `run_tests_source_with_mode`).
//! 3. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `live_objects() == 0`) for A5 explicit-tag `else`
//!    and A7 named-argument reordered indirect/IIFE calls in both `Legacy` and
//!    `DotAssign`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig, compile_workspace_file,
    format_word_surface, kernel_to_word, run_jit, run_tests_file, run_tests_file_with_mode,
    run_tests_source_with_mode, values_bit_identical, verify_differential_with_mode,
    word_to_kernel,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::RtContext;
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_tmp(tag: &str) -> PathBuf {
    static SEQ: AtomicU64 = AtomicU64::new(1);
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("zed_phase_c_drv_{tag}_{}_{id}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    dir
}

#[test]
fn deep_value_codec_roundtrip_surface_and_bit_eq_are_stack_safe_and_leak_free() -> TestRes {
    // Build a 1,500-deep nested tuple/record structure and verify iterative roundtrip.
    let mut deep = Value::F64(CanonF64::new(-0.0));
    let mut deep_pos = Value::F64(CanonF64::new(0.0));
    for i in 0..1_500usize {
        if i % 2 == 0 {
            deep = Value::Tuple(vec![deep]);
            deep_pos = Value::Tuple(vec![deep_pos]);
        } else {
            let mut m1 = BTreeMap::new();
            m1.insert(SymId(1), deep);
            deep = Value::Record(m1);
            let mut m2 = BTreeMap::new();
            m2.insert(SymId(1), deep_pos);
            deep_pos = Value::Record(m2);
        }
    }
    assert!(values_bit_identical(&deep, &deep));
    assert!(
        !values_bit_identical(&deep, &deep_pos),
        "-0.0 and +0.0 deep inside nested structures must compare bit-unequal"
    );

    let mut ctx = RtContext::default();
    let owned = kernel_to_word(&mut ctx, &deep)?;
    let decoded = word_to_kernel(&ctx, owned.as_ref(&ctx.heap)?)?;
    assert!(values_bit_identical(&deep, &decoded));

    let mut interner = Interner::new();
    let _ = interner.intern("pad");
    let _ = interner.intern("next");
    let rendered = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &interner);
    assert!(rendered.contains("next:"));
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Exercise Family, Range (open, closed, half-open, end-overflow), and IntervalSet roundtrips.
    let mut fam = BTreeMap::new();
    fam.insert(Value::Int(Int::from(1)), Value::Str("one".into()));
    fam.insert(Value::Int(Int::from(2)), Value::Str("two".into()));
    let fam_v = Value::Family(fam);
    let fam_w = kernel_to_word(&mut ctx, &fam_v)?;
    assert_eq!(word_to_kernel(&ctx, fam_w.as_ref(&ctx.heap)?)?, fam_v);
    assert!(format_word_surface(&ctx, fam_w.as_ref(&ctx.heap)?, &interner).contains("Map("));
    ctx.heap.release(fam_w)?;

    for rng in [
        zed_kernel::IntRange::open(Int::from(0)),
        zed_kernel::IntRange::closed(Int::from(1), Int::from(5)),
        zed_kernel::IntRange::half_open(Int::from(2), Int::from(6)),
    ] {
        let rv = Value::Range(rng);
        let rw = kernel_to_word(&mut ctx, &rv)?;
        assert_eq!(word_to_kernel(&ctx, rw.as_ref(&ctx.heap)?)?, rv);
        let _ = format_word_surface(&ctx, rw.as_ref(&ctx.heap)?, &interner);
        ctx.heap.release(rw)?;
    }
    let bad_end_rng = Value::Range(zed_kernel::IntRange::closed(
        Int::from(0),
        Int::from(1i128 << 100),
    ));
    assert!(kernel_to_word(&mut ctx, &bad_end_rng).is_err());

    // OOM error-path sweep for `kernel_to_word` (Int bigint, Rat, Str, Bytes, IntervalSet).
    let mut oom_ctx = RtContext::with_limits(1, 0);
    for v in [
        Value::Int(Int::from(1i128 << 100)),
        Value::Rat(zed_num::Rat::new(Int::from(1), Int::from(3))?),
        Value::Str("oom-exceeds-inline-small-string-threshold-0123456789abcdef".into()),
        Value::Bytes(vec![1u8; 64]),
        Value::IntervalSet(vec![(1, 2)]),
    ] {
        assert!(kernel_to_word(&mut oom_ctx, &v).is_err());
    }
    assert_eq!(oom_ctx.heap.live_objects(), 0);

    // Exercise IntervalSet roundtrip + surface formatting (`value_codec` + `value_codec_typed`).
    let iv = Value::IntervalSet(vec![(1, 3), (10, 20)]);
    let iv_w = kernel_to_word(&mut ctx, &iv)?;
    let iv_back = word_to_kernel(&ctx, iv_w.as_ref(&ctx.heap)?)?;
    assert_eq!(iv_back, iv);
    let iv_surf = format_word_surface(&ctx, iv_w.as_ref(&ctx.heap)?, &interner);
    assert_eq!(iv_surf, "IntervalSet([1..=3, 10..=20])");
    // Unresolved bare & payload atom id surface format + PSet/Array decode (`value_codec.rs`).
    let bare_unres = zed_rt::OwnedWord::atom(9999);
    assert_eq!(
        format_word_surface(&ctx, bare_unres.as_ref(&ctx.heap)?, &interner),
        "#9999"
    );
    let ps_item = zed_rt::OwnedWord::int(11);
    let arr_w = ctx.heap.alloc_array_owned(&[&ps_item])?;
    assert_eq!(
        word_to_kernel(&ctx, arr_w.as_ref(&ctx.heap)?)?,
        Value::Tuple(vec![Value::Int(Int::from(11))])
    );
    assert_eq!(
        format_word_surface(&ctx, arr_w.as_ref(&ctx.heap)?, &interner),
        "[11]"
    );
    let pset_w = ctx.heap.alloc_pset_owned(&[&ps_item])?;
    assert_eq!(
        format_word_surface(&ctx, pset_w.as_ref(&ctx.heap)?, &interner),
        "Set(11)"
    );
    ctx.heap.release(pset_w)?;
    ctx.heap.release(arr_w)?;
    ctx.heap.release(ps_item)?;
    ctx.heap.release(bare_unres)?;
    let unres_atom = Value::Atom {
        name: SymId(9999),
        payload: vec![Value::Int(Int::from(1))],
    };
    let ua_w = kernel_to_word(&mut ctx, &unres_atom)?;
    let ua_surf = format_word_surface(&ctx, ua_w.as_ref(&ctx.heap)?, &interner);
    assert_eq!(ua_surf, "#9999(1)");
    ctx.heap.release(ua_w)?;
    ctx.heap.release(iv_w)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    // Mid-conversion error (unsupported closure/range overflow) must release all prior words.
    let bad_nested = Value::Tuple(vec![
        Value::Str("allocated_before_error".to_owned()),
        Value::Tuple(vec![
            Value::Bytes(vec![1, 2, 3]),
            Value::Range(zed_kernel::IntRange::open(Int::from(1i128 << 100))),
        ]),
    ]);
    assert!(kernel_to_word(&mut ctx, &bad_nested).is_err());
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "partial kernel_to_word failure leaked heap objects"
    );
    Ok(())
}

#[test]
fn external_dot_assign_libzed_compat_works_for_mixed_legacy_and_pure_dot_assign() -> TestRes {
    let base = mk_tmp("dot_libzed");
    let pkg = base.join("app");
    let lz = base.join("libzed");
    fs::create_dir_all(lz.join("src/math"))?;
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        lz.join("zed.manifest"),
        "version = \"0.1.0\";\ncprefix = \"libzed\";\n",
    )?;
    // External `libzed` module written strictly in `DotAssign` syntax.
    fs::write(
        lz.join("src/math/acc.zed"),
        "sum_to(n: int) -> int = loop {\n\
           initial i = 0;\n\
           initial .acc = 0;\n\
           while i < n;\n\
           acc' = acc + i;\n\
           i' = i + 1;\n\
         }.acc\n\
         test { 5 -> 10 }\n",
    )?;
    // User package written in Legacy syntax importing a `DotAssign` `libzed` module!
    let entry = pkg.join("main.zed");
    let (main_src, expected_canon) = if std::env::var_os("ZED_LIBZED_DIR").is_some() {
        (
            "import libzed.math.num as ln;\n\
             main() -> int = {\n\
                 local g = ln.floor_div(12, 2) else #divByZero -> 0;\n\
                 g + 10\n\
             };\n",
            "int:16",
        )
    } else {
        (
            "import libzed.math.acc as la;\n\
             main() -> int = {\n\
                 local total = la.sum_to(6);\n\
                 total + 1\n\
             };\n",
            "int:16",
        )
    };
    fs::write(&entry, main_src)?;

    let cw = compile_workspace_file(
        &entry,
        PackageConfig {
            syntax_mode: SyntaxMode::Legacy,
            ..PackageConfig::default()
        },
    )?;
    assert!(
        !cw.has_errors(),
        "mixed Legacy + DotAssign libzed errors: {:?}",
        cw.diagnostics
    );
    let out = run_jit(cw.require_compiled()?, &RunConfig::default(), None)?;
    assert_eq!(out.canonical, expected_canon);
    assert_eq!(out.live_objects, 0);

    // Running tests directly on the `DotAssign` `libzed` file works both implicitly and explicitly.
    let lz_file = lz.join("src/math/acc.zed");
    let rep_auto = run_tests_file(&lz_file, &RunConfig::default())?;
    assert_eq!((rep_auto.passed, rep_auto.failed), (1, 0));
    let rep_explicit =
        run_tests_file_with_mode(&lz_file, &RunConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!((rep_explicit.passed, rep_explicit.failed), (1, 0));

    // Standalone `run_tests_source_with_mode` in `DotAssign` mode (including zero-arg method test).
    let dot_src = "struct Pt { x: int }\n\
                   Pt.norm() -> int = this.x\n\
                   test { Pt(x: 5) -> 5 }\n\
                   inc_sum(n: int) -> int {\n  x = n + 1;\n  x * 2\n}\n\
                   test { 4 -> 10 }\n";
    let rep_src = run_tests_source_with_mode(
        "dot_inline.zed",
        dot_src,
        &RunConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!((rep_src.passed, rep_src.failed), (2, 0));

    // Missing prelude manifest diagnostic path (`workspace_loader.rs::enqueue_manifest_prelude`).
    let bad_pre = base.join("bad_prelude_pkg");
    fs::create_dir_all(&bad_pre)?;
    fs::write(
        bad_pre.join("zed.manifest"),
        "version = \"0.1.0\";\nprelude = \"no_such_prelude\";\n",
    )?;
    let bp_entry = bad_pre.join("main.zed");
    fs::write(&bp_entry, "main() -> int = 1;\n")?;
    let bp_ws = zed_driver::load_workspace_from_file(&bp_entry, &PackageConfig::default())?;
    assert!(bp_ws.has_errors());

    let _ = fs::remove_dir_all(&base);
    Ok(())
}

#[test]
fn phase_c_a5_and_a7_4way_differential_parity_legacy_and_dot_assign() -> TestRes {
    let oracle_cfg = OracleConfig::default();

    let legacy_src = r#"
sub(a: int, b: int) -> int = a - b;
apply(f: (a: int, b: int) -> int, x: int, y: int) -> int = f(b: y, a: x);
main() -> (int, int) = {
    local xs = [10, 20];
    local v = xs[5] else #outOfBounds -> 42;
    local d = apply(sub, 50, 8);
    (v, d)
};
"#;
    let dot_src = r#"
sub(a: int, b: int) -> int = a - b;
apply(f: (a: int, b: int) -> int, x: int, y: int) -> int = f(b: y, a: x);
main() -> (int, int) = {
    xs = [10, 20];
    v = xs[5] else #outOfBounds -> 42;
    d = apply(sub, 50, 8);
    (v, d)
};
"#;

    for (tag, src, mode) in [
        ("phase_c_a5_a7_legacy", legacy_src, SyntaxMode::Legacy),
        ("phase_c_a5_a7_dot", dot_src, SyntaxMode::DotAssign),
    ] {
        let rep = verify_differential_with_mode(tag, src, &oracle_cfg, mode)?;
        assert_eq!(rep.max_check_executions, 1);
        assert_eq!(rep.aot_canonical, "tuple:(int:42,int:42)");
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    }
    Ok(())
}
