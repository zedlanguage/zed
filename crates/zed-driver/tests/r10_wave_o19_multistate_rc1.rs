//! Wave O19 integration, scaling, aliasing negative-control, 4-way differential
//! parity, and selfhost lockstep tests for multi-state `Theta` aggregate unpacking
//! and `RC == 1` in-place `.push()` / `.set()` preservation.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, compile_source,
    verify_differential,
};
use zed_intern::SymId;
use zed_opt::unpack_theta_aggregate_state;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_PACKED_RECORD_PUSH3: &str = r#"
packed_record_push3(n: int) -> int {
  st = loop i {
    initial acc: { nw: [int], nm: [int], nv: [int] } = { .nw = []; .nm = []; .nv = []; };
    while i < n;
    acc' = { .nw = acc.nw.push(i); .nm = acc.nm.push(i * 2); .nv = acc.nv.push(i * 3); };
    acc'
  };
  st.nw.len + st.nm.len + st.nv.len
}
main() -> int = packed_record_push3(64);
"#;

const SRC_PACKED_TUPLE_PUSH3: &str = r#"
packed_tuple_push3(n: int) -> int {
  st = loop i {
    initial acc: ([int], [int], [int]) = ([], [], []);
    while i < n;
    (nw, nm, nv) = acc;
    acc' = (nw.push(i), nm.push(i * 2), nv.push(i * 3));
    acc'
  };
  (a, b, c) = st;
  a.len + b.len + c.len
}
main() -> int = packed_tuple_push3(64);
"#;

const SRC_PACKED_TUPLE_SET2: &str = r#"
packed_tuple_set2(n: int) -> int {
  a0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(0); xs' };
  b0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(0); xs' };
  st = loop i {
    initial acc: ([int], [int]) = (a0, b0);
    while i < n;
    (a, b) = acc;
    a1 = a.set(i, i + 1) else #outOfBounds -> a;
    b1 = b.set(i, i * 2) else #outOfBounds -> b;
    acc' = (a1, b1);
    acc'
  };
  (fa, fb) = st;
  last_a = fa[n - 1] else #outOfBounds -> 0;
  last_b = fb[n - 1] else #outOfBounds -> 0;
  fa.len + fb.len + last_a + last_b
}
main() -> int = packed_tuple_set2(64);
"#;

const SRC_PACKED_RECORD_SET2: &str = r#"
packed_record_set2(n: int) -> int {
  a0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(0); xs' };
  b0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(0); xs' };
  st = loop i {
    initial acc: { a: [int], b: [int] } = { .a = a0; .b = b0; };
    while i < n;
    a1 = acc.a.set(i, i + 1) else #outOfBounds -> acc.a;
    b1 = acc.b.set(i, i * 2) else #outOfBounds -> acc.b;
    acc' = { .a = a1; .b = b1; };
    acc'
  };
  last_a = st.a[n - 1] else #outOfBounds -> 0;
  last_b = st.b[n - 1] else #outOfBounds -> 0;
  st.a.len + st.b.len + last_a + last_b
}
main() -> int = packed_record_set2(64);
"#;

const SRC_PACKED_STRUCT_SET2: &str = r#"
struct PairArr { a: [int], b: [int] }
packed_struct_set2(n: int) -> int {
  a0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(0); xs' };
  b0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(0); xs' };
  st = loop i {
    initial acc: PairArr = PairArr(a: a0, b: b0);
    while i < n;
    a1 = acc.a.set(i, i + 1) else #outOfBounds -> acc.a;
    b1 = acc.b.set(i, i * 2) else #outOfBounds -> acc.b;
    acc' = PairArr(a: a1, b: b1);
    acc'
  };
  st.a.len + st.b.len
}
main() -> int = packed_struct_set2(64);
"#;

const SRC_ALIASED_COW_NEGATIVE_CONTROL: &str = r#"
aliased_set2(n: int) -> int {
  a0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(7); xs' };
  b0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(11); xs' };
  st = loop i {
    initial acc: { a: [int], b: [int] } = { .a = a0; .b = b0; };
    while i < n;
    a1 = acc.a.set(i, i + 100) else #outOfBounds -> acc.a;
    b1 = acc.b.set(i, i + 200) else #outOfBounds -> acc.b;
    acc' = { .a = a1; .b = b1; };
    acc'
  };
  orig_a0 = a0[0] else #outOfBounds -> -1;
  orig_a_last = a0[n - 1] else #outOfBounds -> -1;
  orig_b0 = b0[0] else #outOfBounds -> -1;
  mut_a0 = st.a[0] else #outOfBounds -> -1;
  mut_b0 = st.b[0] else #outOfBounds -> -1;
  orig_a0 * 10000 + orig_a_last * 1000 + orig_b0 * 100 + mut_a0 + mut_b0
}
main() -> int = aliased_set2(32);
"#;

const SRC_QUADRATIC_COW_NEGATIVE_CONTROL: &str = r#"
quadratic_cow_snapshots(n: int) -> int {
  a0 = loop i { initial xs: [int] = []; while i < n; xs' = xs.push(0); xs' };
  snaps = loop i {
    initial cur: [int] = a0;
    initial hist: [[int]] = [];
    while i < n;
    hist' = hist.push(cur);
    cur' = cur.set(i, i + 1) else #outOfBounds -> cur;
    hist'
  };
  snaps.len
}
"#;

struct CompiledFn {
    jit: JitModule,
    sym: SymId,
}

fn compile_fn(tag: &str, src: &str, fn_name: &str) -> Result<CompiledFn, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Release,
        ..CompileConfig::default()
    };
    let unit = compile_source(tag, src, cfg)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}` in `{tag}`"))?;
    Ok(CompiledFn { jit, sym })
}

fn call_i64_check_leak(cf: &CompiledFn, arg: i64) -> Result<i64, Box<dyn Error>> {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let a = OwnedWord::int(arg);
    let out = cf.jit.call_by_name_owned(cf.sym, &mut ctx, &[&a])?;
    let v = out.as_int().ok_or("expected int return")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC heap leak detected");
    Ok(v)
}

fn call_i64_fast(cf: &CompiledFn, arg: i64) -> i64 {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let a = OwnedWord::int(arg);
    let Ok(out) = cf.jit.call_by_name_owned(cf.sym, &mut ctx, &[&a]) else {
        return i64::MIN;
    };
    let v = out.as_int().unwrap_or(i64::MIN);
    let _ = ctx.heap.release(out);
    v
}

fn assert_4way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    assert_eq!(
        rep.aot_canonical, want_canon,
        "canonical mismatch on `{tag}`"
    );
    Ok(())
}

#[test]
fn o19_packed_push3_and_set2_unpack_and_release_cleanly() -> TestRes {
    let cases = [
        (
            "rec_push3",
            SRC_PACKED_RECORD_PUSH3,
            "packed_record_push3",
            64_i64,
            192_i64,
        ),
        (
            "tup_push3",
            SRC_PACKED_TUPLE_PUSH3,
            "packed_tuple_push3",
            64_i64,
            192_i64,
        ),
        (
            "tup_set2",
            SRC_PACKED_TUPLE_SET2,
            "packed_tuple_set2",
            64_i64,
            318_i64,
        ),
        (
            "rec_set2",
            SRC_PACKED_RECORD_SET2,
            "packed_record_set2",
            64_i64,
            318_i64,
        ),
        (
            "str_set2",
            SRC_PACKED_STRUCT_SET2,
            "packed_struct_set2",
            64_i64,
            128_i64,
        ),
    ];
    for (tag, src, fn_name, n, want) in cases {
        let cfg = CompileConfig {
            middle_end: MiddleEndLevel::Off,
            ..CompileConfig::default()
        };
        let unit = compile_source(tag, src, cfg)?;
        let mut pre_opt = unit
            .residual()
            .ok_or("missing residual")?
            .residual_module
            .clone();
        let rep = unpack_theta_aggregate_state(&mut pre_opt)?;
        assert!(
            rep.slots_unpacked >= 1
                && rep.aggregates_eliminated >= 1
                && rep.projections_folded >= 2,
            "expected unpack on `{tag}`, got {rep:?}"
        );
        let cf = compile_fn(tag, src, fn_name)?;
        assert_eq!(
            call_i64_check_leak(&cf, n)?,
            want,
            "result mismatch on `{tag}`"
        );
    }
    Ok(())
}

#[test]
fn o19_negative_control_externally_aliased_array_preserves_original_via_cow() -> TestRes {
    let cf = compile_fn(
        "aliased_cow",
        SRC_ALIASED_COW_NEGATIVE_CONTROL,
        "aliased_set2",
    )?;
    // orig_a0=7, orig_a_last=7, orig_b0=11, mut_a0=100, mut_b0=200 => 70000+7000+1100+100+200 = 78400
    let got = call_i64_check_leak(&cf, 32)?;
    assert_eq!(
        got, 78_400,
        "externally aliased arrays must remain untouched via COW"
    );
    Ok(())
}

#[test]
fn o19_4way_differential_parity_and_selfhost_lockstep() -> TestRes {
    assert_4way("o19_rec_push3_4way", SRC_PACKED_RECORD_PUSH3, "int:192")?;
    assert_4way("o19_tup_set2_4way", SRC_PACKED_TUPLE_SET2, "int:318")?;
    assert_4way(
        "o19_aliased_cow_4way",
        SRC_ALIASED_COW_NEGATIVE_CONTROL,
        "int:78400",
    )?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .ok_or("missing repo root")?
        .to_path_buf();
    let selfhost_path = root.join("zed/selfhost/opt/theta_unpack_state.zed");
    let selfhost_src = std::fs::read_to_string(&selfhost_path)?;
    let cf = compile_fn(
        "selfhost_theta_unpack_state",
        &selfhost_src,
        "verify_theta_unpack_state",
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let res = cf.jit.call_by_name_owned(cf.sym, &mut ctx, &[])?;
    assert_eq!(
        res.as_bool(),
        Some(true),
        "selfhost verify_theta_unpack_state() must pass"
    );
    ctx.heap.release(res)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "selfhost lockstep leaked heap objects"
    );
    Ok(())
}

#[test]
fn o19_benchkit_1x_to_8x_linear_scaling_and_quadratic_negative_control() -> TestRes {
    let cf_push3 = compile_fn(
        "scale_push3",
        SRC_PACKED_RECORD_PUSH3,
        "packed_record_push3",
    )?;
    let cf_set2 = compile_fn("scale_set2", SRC_PACKED_RECORD_SET2, "packed_record_set2")?;
    let cf_quad = compile_fn(
        "scale_quad",
        SRC_QUADRATIC_COW_NEGATIVE_CONTROL,
        "quadratic_cow_snapshots",
    )?;
    assert_eq!(call_i64_check_leak(&cf_push3, 16)?, 48);
    assert_eq!(call_i64_check_leak(&cf_set2, 16)?, 78);
    assert_eq!(call_i64_check_leak(&cf_quad, 16)?, 16);
    let rep_push3 = check_scaling_allocating(
        "o19_packed_record_push3_linear",
        256,
        8,
        |n| n as i64,
        |&n| black_box(call_i64_fast(&cf_push3, n)),
    )?;
    rep_push3.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_push3
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating push3 loop must reject ExpectZero"
    );
    let rep_set2 = check_scaling_allocating(
        "o19_packed_record_set2_zero_cow_linear",
        256,
        8,
        |n| n as i64,
        |&n| black_box(call_i64_fast(&cf_set2, n)),
    )?;
    rep_set2.assert_bytes(BytesExpectation::MustAllocate)?;
    let set2_ratio = rep_set2.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        set2_ratio < 12.0,
        "packed_record_set2 must scale O(n) (~8x), got {set2_ratio:.2}x"
    );

    // Negative control: genuine per-iteration aliasing forces O(n^2) COW cloning and MUST
    // exceed the O(n) work budget (`BenchError::WorkLimitExceeded`).
    let quad = check_scaling_allocating(
        "o19_quadratic_cow_negative_control",
        128,
        8,
        |n| n as i64,
        |&n| black_box(call_i64_fast(&cf_quad, n)),
    );
    assert!(
        matches!(
            quad,
            Err(BenchError::BytesLimitExceeded { .. } | BenchError::WorkLimitExceeded { .. })
        ),
        "quadratic COW negative control must fail linear budget, got {quad:?}"
    );
    let quad_work = check_scaling(
        "o19_quadratic_work_negative_control",
        128,
        8,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for x in 0..n {
                for y in 0..n {
                    acc = acc.wrapping_add(black_box((x ^ y) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_work, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work negative control must fail with WorkLimitExceeded, got {quad_work:?}"
    );
    Ok(())
}

#[test]
fn o19_middle_end_ddg_and_cryptosafe_paths() -> TestRes {
    // 1. Diagnostics-with-errors path in `run_middle_end_and_ddg`.
    let bad = compile_source(
        "o19_bad.zed",
        "main() -> int = \"bad\";",
        CompileConfig::default(),
    )?;
    assert!(bad.has_errors());

    // 2. Post-DDG module with a small helper triggers `needs_rc && !opt.ddg_ranks.is_empty()`.
    let helper_src = "inc(x: int) -> int = x + 1;\nmain(a: int) -> int = inc(a) + inc(a);";
    let off_cfg = CompileConfig {
        middle_end: MiddleEndLevel::Off,
        ..CompileConfig::default()
    };
    let h_unit = compile_source("o19_helper.zed", helper_src, off_cfg)?;
    let h_mod = &h_unit.residual().ok_or("missing residual")?.residual_module;
    let (h_opt, h_rep) = zed_driver::middle_end::optimize_residual(
        h_mod,
        &h_unit.interner,
        MiddleEndLevel::Release,
    )?;
    assert!(h_opt.is_some() && h_rep.applied);

    // 3. `@cryptosafe` module with an AD plan exercises `early_opt` + `ddg_ranks` re-emission.
    let cs_src = "@cryptosafe\nmain() -> int = 1 + 2;";
    let cs_cfg = CompileConfig {
        middle_end: MiddleEndLevel::Off,
        ..CompileConfig::default()
    };
    let cs_unit = compile_source("o19_cs.zed", cs_src, cs_cfg)?;
    let mut cs_mod = cs_unit
        .residual()
        .ok_or("missing cs residual")?
        .residual_module
        .clone();
    cs_mod.ad_sites.push(zed_zir::ZirAdSite {
        func: zed_zir::FuncId(0),
        primal_func: zed_zir::FuncId(0),
        kind: zed_zir::ZirAdKind::Jvp,
        axis: 0,
        use_reals: true,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    let (cs_opt, cs_rep) = zed_driver::middle_end::optimize_residual(
        &cs_mod,
        &cs_unit.interner,
        MiddleEndLevel::Release,
    )?;
    assert_eq!(cs_rep.skipped, Some("cryptosafe_funcs"));
    let _ = cs_opt;

    // 4. Invalid `ParFold` flags exercise `apply_fold_plans?` and `run_egraph_and_fusion_passes?`.
    let mut b = zed_zir::ModuleBuilder::new();
    let sp = zed_span::Span::new(
        zed_span::FileId(0),
        zed_span::BytePos(0),
        zed_span::BytePos(0),
    );
    let ti = zed_zir::EdgeFact::typed(zed_zir::ZirType::Int);
    let main_sym = h_unit.interner.get("main").ok_or("missing main")?;
    let (f0, r0, _) = b.begin_function(main_sym, &[], true, sp)?;
    let (_, c0) = b.emit_const(r0, zed_zir::ConstVal::Int(0_i64.into()), ti.clone(), sp)?;
    let (_, bf) = b.emit_const(r0, zed_zir::ConstVal::Int((-1_i64).into()), ti.clone(), sp)?;
    let (_, out) = b.emit_prim(r0, zed_zir::PrimOp::ParFold, &[c0, bf], ti, sp)?;
    b.set_region_results(r0, &[out])?;
    b.set_entry(f0);
    assert!(
        zed_driver::middle_end::optimize_residual(
            &b.finish(),
            &h_unit.interner,
            MiddleEndLevel::Release,
        )
        .is_err()
    );
    Ok(())
}
