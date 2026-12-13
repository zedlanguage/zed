//! Targeted coverage suite for Track 2 Wavefront DP & Loop-Lowering Frontend/
//! Elaboration (`W1`, `W2`, `W3`, `W5`, `W6`) across `bounds_prop`,
//! `lower_gen_body`, `lower_gen_parse`, `lower_local_decl`, `indexed`,
//! `indexed_dense*`, and `mutual_kernel`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, Value, eval_with_ports_and_interner};
use zed_span::FileId;
use zed_zir::validate_module;

type TestRes = Result<(), Box<dyn Error>>;

fn check_and_eval_int(src: &str, tag: &str) -> Result<i128, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse errors: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "[{tag}] resolve errors: {:?}",
        resolved.errors
    );
    assert!(
        !typed.has_errors(),
        "[{tag}] type errors: {:?}",
        typed.diags
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    validate_module(&elab.module)?;
    let entry = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = std::collections::BTreeMap::new();
    let mut ports = MemoryPorts::default();
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, &mut interner);
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
        &interner,
    )?;
    match &val {
        Value::Int(n) => n
            .to_i128()
            .ok_or_else(|| format!("[{tag}] non-i128 int").into()),
        other => Err(format!("[{tag}] expected int, got {other:?}").into()),
    }
}

fn check_and_elaborate(src: &str, tag: &str) -> TestRes {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse errors: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "[{tag}] resolve errors: {:?}",
        resolved.errors
    );
    assert!(
        !typed.has_errors(),
        "[{tag}] type errors: {:?}",
        typed.diags
    );
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    validate_module(&elab.module)?;
    Ok(())
}

#[test]
fn bounds_prop_arithmetic_countdown_domain_and_tuple_initial() -> TestRes {
    // Covers eval_expr_bounds_rec Unary::Neg, BinOp::Add/Sub (opt_add/opt_sub),
    // AffineCeilDiv with positive & negative step, non-positive diff, DomainLen,
    // tuple initial (LoopLowerState::gen_var_fact_by_name), shared_rhs_cache,
    // and loop-body Decl::IndexedDef + Stmt::IndexedDef.
    let src = r#"
local step_pair(a: int, b: int) -> (int, int) = (a + 1, b + 2);

local countdown(n: int[0..=10]) -> int {
  k: int[-5..=5] = -2;
  a = loop i {
    initial x: int = n;
    while x > 0;
    x' = x - 2;
    x'
  };
  b = loop i {
    initial s: int = 0;
    while i < n + 1;
    s' = s + i;
    s'
  };
  c = loop i {
    initial s: int = 0;
    while i < n - 1;
    s' = s + 1;
    s'
  };
  d = loop i {
    initial s: int = 0;
    while i < -k;
    s' = s + 1;
    s'
  };
  e = loop i {
    initial p, q = (1, 2);
    while i < 3;
    (p', q') = step_pair(p, q);
    p' + q'
  };
  arr = [1, 2, 3];
  mapped = for x in arr { x + 1 };
  f = mapped.len;
  g = loop i {
    initial acc: int = 0;
    while i < 2;
    row[j in 0..=2] = j + i;
    r2[j in 0..=1] = j * 2 + i;
    acc' = acc + row[2] + r2[1];
    acc'
  };
  a + b + c + d + e + f + g
}

main() -> int = countdown(4);
"#;
    let v = check_and_eval_int(src, "bounds_prop_and_loop_indexed")?;
    assert!(v > 0, "expected positive sum, got {v}");
    Ok(())
}

#[test]
fn dense_1d_bool_unit_descending_and_dynamic_hi() -> TestRes {
    // Covers 1D dense family with bool & unit elements (emit_dummy_elem),
    // descending axis schedule (lower_flat_bound_axis descending),
    // dynamic HiSpec::Def with inclusive (0..=n) and exclusive (0..<n) bounds,
    // and checked dynamic 1D reads.
    let src = r#"
local run_1d(n: int[1..=16], q: int[0..=20]) -> int {
  fib[i in 2..=5] = fib[i - 1] + fib[i - 2] with fib[0] = 0, fib[1] = 1;
  flags[i in 0..=n] = i mod 2 == 0;
  units[i in 0..<n] = ();
  excl[i in 0..<n] = i * 3;
  v_fib = fib[5];
  v_flag = if (flags[q] else #notFound -> false) then 1 else 0;
  _u = units[0] else #notFound -> ();
  v_excl = excl[n - 1] else #notFound -> 0;
  v_fib + v_flag + v_excl
}

main() -> int = run_1d(5, 2);
"#;
    let v = check_and_eval_int(src, "dense_1d_variants")?;
    // fib[5]=5, flags[2]=true->1, excl[4]=12 => 18
    assert_eq!(v, 18);
    Ok(())
}

#[test]
fn dense_2d_ring2_point_boundary_typed_offset_and_last_col() -> TestRes {
    // Covers Ring2 with:
    // - point row-0 boundary d[0][0] = 7 AND range row-0 boundary d[0][j in 1..=n]
    // - typed offset variable `step: int[1..=1] = 1` in d[i - step][j] & d[i][j - step]
    //   (exercises classify_relative_offset_in_arena expr_ty closures in read + plan!)
    // - same-row constant boundary read d[i][0] (c < main_lo1)
    // - dynamic exclusive upper bound 0..<m / 0..<n (expr_matches_hi Sub/Add)
    // - needs_last_col == true (post-read of d[i][n] and d[m][j]).
    let src = r#"
local ring2_rich(m: int[2..=12], n: int[2..=12]) -> int {
  // Ring2 with point row-0 boundary d[0][0] = 7, range row-0 boundary, same-row const read d[i][0],
  // and last-col + last-row reads (genuinely lowers via Ring2 -> covers apply_ring2_row0_boundary point arm).
  d[i in 1..=m][j in 1..=n] = d[i - 1][j] + d[i][j - 1] + d[i][0]
    with d[0][0] = 7,
    d[0][j in 1..=n] = j,
    d[i in 1..=m][0] = i;
  last_row = d[m][n] else #notFound -> 0;
  last_col = d[1][n] else #notFound -> 0;

  e[i in 1..<m][j in 1..<n] = e[i - 1][j] + e[i][j - 1]
    with e[0][j in 0..<n] = 1,
    e[i in 1..<m][0] = 1;
  e_end = e[m - 1][n - 1] else #notFound -> 0;
  e_col = e[1][n - 1] else #notFound -> 0;

  // Constant-bound Ring2 with point boundary.
  c[i in 1..=3][j in 1..=3] = c[i - 1][j] + c[i][j - 1]
    with c[0][0] = 2,
    c[0][j in 1..=3] = j,
    c[i in 1..=3][0] = i;
  c_end = c[3][3] else #notFound -> 0;

  last_row + last_col + e_end + e_col + c_end
}

main() -> int = ring2_rich(4, 3);
"#;
    let v = check_and_eval_int(src, "ring2_rich")?;
    assert!(v > 0, "expected positive ring2 result, got {v}");
    Ok(())
}

#[test]
fn dense_2d_full_grid_lag2_checked_read_and_overflow_bound() -> TestRes {
    // Covers FullGrid 2D dense lowering:
    // - lag-2 outer recurrence (infer_2d_family_retention -> FullGrid, compute_outer_lag = 2)
    // - interior read d[1][1] (post-reads not restricted to last row/col)
    // - checked dynamic 2D read d[r][c]
    // - dynamic huge upper bound triggering total_max = None (rows_max * stride_max > i64::MAX - 4).
    let src = r#"
local full_grid_2d(m: int[2..=8], n: int[2..=8], r: int[0..=10], c: int[0..=10]) -> int {
  g[i in 2..=m][j in 1..=n] = g[i - 2][j] + g[i - 1][j] + g[i][j - 1]
    with g[0][j in 0..=n] = 1,
    g[1][j in 0..=n] = 2,
    g[i in 2..=m][0] = 1;
  a = g[1][1] else #notFound -> 0;
  b = g[r][c] else #notFound -> 0;
  a + b
}

local huge_bound_2d(m: int[0..=4000000000], n: int[0..=4000000000]) -> int {
  h[i in 0..=m][j in 0..=n] = i + j;
  h[0][0] else #notFound -> 0
}

main() -> int = full_grid_2d(4, 3, 3, 2) + huge_bound_2d(2, 2);
"#;
    let v = check_and_eval_int(src, "full_grid_2d")?;
    assert!(v > 0);
    Ok(())
}

#[test]
fn dense_plan_and_scan_fallback_paths() -> TestRes {
    // Exercises clean None-fallback paths across indexed_dense_plan and
    // indexed_dense_scan:
    // - lambda capture of family (Expr::Lambda mentioning def)
    // - non-capturing lambda in same block (Expr::Lambda NOT mentioning def)
    // - record literal shorthand ({ f }) and non-shorthand ({ x: f[0] })
    // - annotated expr, inner block with nested local val & indexed def
    // - Form-2 exported family (.exp)
    // - ring2 rejections: missing col boundary, row-0 self-read, non-const col boundary,
    //   invalid same-row read, lag-0 2D family, non-dense open/negative step.
    let src = r#"
local scan_cases(n: int[1..=4]) -> int {
  // 1. Captured inside lambda -> fallback to Map
  f1[i in 0..=2] = i + 1;
  lam1 = (x: int[0..=2]) -> f1[x];
  // 2. Non-capturing lambda + inner block + annotated expr after dense family
  f2[i in 0..=2] = i * 2;
  lam2 = (x: int) -> x + 1;
  inner = {
    z = lam2(1);
    sub[k in 0..=1] = k + z;
    f2[2] + sub[1]
  };
  // 3. Record field capturing family -> fallback to Map
  f3[i in 0..=1] = i + 10;
  rec = { f3: };
  v3 = rec.f3[0] else #notFound -> 0;
  // 4. Form-2 exported family -> fallback to Map
  exported = {
    .f4[i in 0..=1] = i + 5;
  };
  v4 = exported.f4[0] else #notFound -> 0;
  // 5. Ring2 rejected: 2D range-by-range boundary hits wildcard in classify_ring2_boundaries
  r_box[i in 1..=2][j in 1..=2] = r_box[i - 1][j] + r_box[i][j - 1]
    with r_box[r in 0..=0][j in 0..=2] = r + j,
    r_box[i in 1..=2][0] = i;
  // 6. Ring2 rejected: missing column-0 boundary (only col 1 given while main_lo=2)
  r_miss[i in 1..=2][j in 2..=3] = r_miss[i - 1][j]
    with r_miss[0][j in 0..=3] = j,
    r_miss[i in 1..=2][1] = i;
  // 7. Ring2 rejected: col boundary has wrong row range (0..=2 vs main_lo=1, disjoint at [0,0])
  r_badcol[i in 1..=2][j in 1..=2] = r_badcol[i - 1][j]
    with r_badcol[0][j in 1..=2] = j,
    r_badcol[i in 0..=2][0] = i;
  // 8. Lag-0 2D family (no self-reads, outer_max_lag == 0 -> Ring2)
  r_lag0[i in 1..=2][j in 1..=2] = i + j
    with r_lag0[0][j in 0..=2] = j,
    r_lag0[i in 1..=2][0] = i;
  // 9. Lag-2 2D family -> Ring2 rejected -> FullGrid
  r_lag2[i in 2..=3][j in 0..=2] = r_lag2[i - 2][j] + 1
    with r_lag2[0][j in 0..=2] = 0,
    r_lag2[1][j in 0..=2] = 1;

  v_ann: int = f2[1];
  lam1(1) + inner + v3 + v4 + v_ann
    + r_box[2][2]
    + r_miss[2][3]
    + r_badcol[2][2]
    + r_lag0[2][2]
    + r_lag2[3][0]
    + n
}

main() -> int = scan_cases(2);
"#;
    let v = check_and_eval_int(src, "scan_fallbacks")?;
    assert!(v > 0);
    Ok(())
}

#[test]
fn mutual_kernel_with_prior_local_and_indexed_def() -> TestRes {
    // Covers bind_prior_kblock_items (Bind, BindDef, wildcard) + mutual local functions
    // in KernelLowerer.
    let src = r#"
local compute(n: int[0..=10]) -> int {
  base = 1;
  tbl[k in 0..=2] = k + base;
  helper(x: int) -> int = x + (tbl[1] else #notFound -> 0);
  even(x: int[0..=10]) -> int = if x == 0 then helper(0) else odd(x - 1);
  odd(x: int[0..=10]) -> int = if x == 0 then 0 else even(x - 1);
  even(n)
}

main() -> int = compute(4);
"#;
    let v = check_and_eval_int(src, "mutual_kernel_prior_items")?;
    assert_eq!(v, 2);
    Ok(())
}

#[test]
fn loop_with_effect_and_checked_elaboration_only() -> TestRes {
    // Covers loop effect_exprs / effect_ports path in lower_gen_parse & lower_gen_body.
    let src = r#"
main() -> int {
  loop i {
    initial s = 0;
    while i < 2;
    log <- "hi";
    s' = s + 1;
    s'
  }
}
"#;
    check_and_elaborate(src, "loop_with_effect")
}

#[test]
fn legacy_decl_indexed_def_in_loop_and_bounds_prop_edges() -> TestRes {
    // Covers Stmt::Decl(Decl::IndexedDef) inside loop and block (lower_gen_parse,
    // lower_local_decl, indexed, indexed_dense_scan) plus bounds_prop edge cases:
    // unbounded opt_add/opt_sub, non-positive diff (start >= bound), and scan stmt kids
    // (Return, labelled call, record non-shorthand).
    let legacy_src = r#"
local take_lbl(x: int) -> int = x + 1;

local work(n: int[0..=6], u: int) -> int = {
    local a = loop i {
        initial s = 0;
        while i < n + u;
        s' = s + 1;
    }.s;
    local b = loop i {
        initial s = 0;
        while i < n - u;
        s' = s + 1;
    }.s;
    local c = loop i {
        initial x = 0;
        while x > 5;
        x' = x - 1;
    }.x;
    local d = loop i {
        initial acc = 0;
        while i < 2;
        local row[j in 0..=2] = j + i;
        acc' = acc + row[2];
    }.acc;
    local p[k in 0..=1] = k;
    local f[k in 0..=3] = k * 2;
    local lam_leg = (k: int) -> {
        local bx = k + 1;
        local bg[m in 0..=1] = m;
        local bh(a: int) -> int = a + 1;
        bx + bg[0] + bh(1)
    };
    local r = { a: f[1], b: take_lbl(x: f[2]) };
    local t = r.a + r.b + p[0] + lam_leg(1);
    if t < 0 { return 0; };
    a + b + c + d + t
};

main() -> int = work(2, 1);
"#;
    let mut interner = Interner::new();
    let cfg = CheckConfig {
        dot_assign: false,
        ..CheckConfig::default()
    };
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), legacy_src, &mut interner, cfg);
    assert!(
        parsed.errors.is_empty(),
        "legacy parse errors: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "legacy type errors: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    validate_module(&elab.module)?;
    Ok(())
}

#[test]
fn final_six_file_coverage_edges() -> TestRes {
    // Hits the remaining uncovered regions across:
    // - bounds_prop.rs (MaxZero negative shifted bound, step-2 up/down loops)
    // - lower_gen_body.rs (EvalBreakStmt finishing a break arm with a local stmt)
    // - mutual_kernel.rs (wildcard KBlockItem before mutual local fns)
    // - indexed_dense.rs (descending boundary clause, tuple-element 1D family)
    // - indexed_dense_plan.rs (partial-index ref fallback, c > hi_max, !hi_le_spec,
    //   RangeKind::Below const, dynamic non-name hi, point-key 2D, gap main_lo != lo+1)
    // - indexed_dense_scan.rs (bare escape, labelled pun escape, non-shorthand record,
    //   annotated expr + inner block inside lambda, expr_matches_hi Add / wildcard).
    let src = r#"
local id_any(x: Map(int, int)) -> int = 1;
local take_lbl_map(f_lbl: Map(int, int)) -> int = 1;

local edges_main(n: int[2..=5], u: int, k: int[0..=2], big: int[0..=9223372036854775807]) -> int | #notFound {
  // 1. bounds_prop: negative shifted bound + step-2 ascending/descending with dynamic bound `n`
  neg_loop = loop i {
    initial s = 0;
    while i < -3;
    s' = s + 1;
    s'
  };
  up2 = loop i {
    initial x = 0;
    while x < n;
    x' = x + 2;
    x'
  };
  down2 = loop i {
    initial x = n;
    while x > 0;
    x' = x - 2;
    x'
  };
  down_zero = loop i {
    initial x = 0;
    while x > n;
    x' = x - 2;
    x'
  };
  // 2. lower_gen_body EvalBreakStmt -> advance_level_breaks (else arm finishes with push stmt)
  brk_loop = loop i {
    initial s = 0;
    while i < 5;
    if i == 2 {
      break;
    } else {
      _y = i + 1;
      log <- "c";
    };
    s' = s + 1;
    s'
  };
  // 3. mutual_kernel wildcard KBlockItem (discard expr before mutual fns)
  _ = 1 + 2;
  ev(x: int[0..=4]) -> int = if x == 0 then 1 else od(x - 1);
  od(x: int[0..=4]) -> int = if x == 0 then 0 else ev(x - 1);
  m_val = ev(2);
  // 4. indexed_dense_plan: c > hi_max, !hi_le_spec, RangeKind::Below const,
  //    dynamic non-name hi, point-key 2D, axis0.main_lo != lo + 1,
  //    check_ring2_self_reads Other (L358), classify_ring2_boundaries self-read (L376),
  //    compute_outer_lag 0 self-reads (L441).
  a_hi_pt[i in 0..=2] = i with a_hi_pt[5] = 9;
  a_bhi[i in 1..=2][j in 0..=2] = i + j with a_bhi[0][j in 0..=n] = j;
  a_below[i in 0..<3] = i;
  a_expr_hi[i in 0..=(n + 1)] = i;
  a_unb_hi[i in 0..=u] = i;
  a_pt2d[0][j in 0..=2] = j;
  r_gap[i in 2..=3][j in 1..=2] = r_gap[i - 1][j]
    with r_gap[0][j in 0..=2] = j,
    r_gap[1][j in 0..=2] = 1,
    r_gap[i in 2..=3][0] = i;
  r_col0_read[i in 1..=3][j in 1..=2] = r_col0_read[0][j] + r_col0_read[i - 1][j]
    with r_col0_read[0][j in 0..=2] = j,
    r_col0_read[i in 1..=3][0] = i;
  r_noread_gap[i in 2..=3][j in 1..=2] = i + j
    with r_noread_gap[0][j in 0..=2] = j,
    r_noread_gap[1][j in 0..=2] = 1,
    r_noread_gap[i in 2..=3][0] = i;
  a3d[i in 0..=1][j in 0..=1][k in 0..=1] = i + j + k;
  a_huge_hi[i in 0..=big] = i;
  r_nc[i in 1..=2][j in 1..=2] = i + j with r_nc[0][k] = 0;
  a_bnc[i in 1..=2][j in 1..=2] = i + j with a_bnc[0][j in k..=2] = j;
  a_bhi_bad[i in 1..=2][j in 1..=2] = i + j with a_bhi_bad[0][j in 0..=u] = j;
  r_cbelow[i in 1..<4][j in 1..<4] = r_cbelow[i - 1][j] + r_cbelow[i][j - 1]
    with r_cbelow[0][j in 0..<4] = j,
    r_cbelow[i in 1..<4][0] = i;
  // 5. indexed_dense: 2D mixed point + range row-0 boundary + tuple 1D
  b_desc[i in 1..=2][j in 0..=3] = b_desc[i - 1][j] + 1
    with b_desc[0][3] = 0,
    b_desc[0][j in 0..=2] = j;
  a_tup[i in 0..=2] = (i, i + 1);
  // 6. indexed_dense_scan: bare ref escape, labelled-arg pun escape, non-shorthand record,
  //    lambda with annotated expr, expr_matches_hi Add / wildcard.
  f_bare[i in 0..=2] = i + 1;
  v_bare = id_any(f_bare);
  f_lbl[i in 0..=2] = i + 2;
  v_lbl = take_lbl_map(f_lbl:);
  f_scan[i in 0..=2] = i * 3;
  rec = { a: f_scan[0], b: 1 };
  lam_ann = (k: int) -> (@canonicalTree ([1, 2] >< (+))) + k;
  r2_below[i in 1..<n][j in 1..<n] = r2_below[i - 1][j] + r2_below[i][j - 1]
    with r2_below[0][j in 0..<n] = j,
    r2_below[i in 1..<n][0] = i;
  v_add_hi = r2_below[n + (-1)][n - 1] else #notFound -> 0;
  v_mul_hi = r2_below[n * 1][n - 1] else #notFound -> 0;
  (t0, _) = a_tup[1];

  neg_loop + up2 + down2 + down_zero + brk_loop + m_val + v_bare + v_lbl + rec.a + lam_ann(1)
    + v_add_hi + v_mul_hi + a_below[2] + b_desc[2][0] + t0
    + a_hi_pt[5]
    + a_bhi[2][2]
    + (a_expr_hi[0] else #notFound -> 0)
    + (a_unb_hi[0] else #notFound -> 0)
    + a_pt2d[0][1]
    + r_gap[3][2]
    + r_col0_read[3][2]
    + r_noread_gap[3][2]
    + a3d[1][1][1]
    + a_huge_hi[0]
    + r_nc[1][1]
    + a_bnc[1][1]
    + a_bhi_bad[1][1]
    + r_cbelow[3][3]
}

main() -> int | #notFound = edges_main(3, 2, 0, 1);
"#;
    check_and_elaborate(src, "final_six_file_coverage_edges")
}
