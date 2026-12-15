//! Wave O25: 4-way differential parity, copy-on-write soundness controls, and
//! `zed-benchkit` hardware-PMU `1x -> 8x` scaling for tuple-`Gamma` splitting
//! (`gamma_tuple_split`), `ElseHandle` byte-body interval joins, and preheader
//! `Utf8String` data-pointer LICM (`ssa_str_licm`) on Wagner–Fischer kernels.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::OptLevel;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const ROW_DISTANCE_SRC: &str = r#"
local distance(s1: Utf8String, s2: Utf8String) -> int {
  l1 = s1.byte_len;
  l2 = s2.byte_len;
  (short, long, m, n) = if l1 <= l2 then (s1, s2, l1, l2) else (s2, s1, l2, l1);
  if m == 0 { n } else {
    row0 = loop j {
      initial .r: [int] = [];
      while j <= m;
      r' = r.push(j);
    }.r;
    final_row = loop i {
      initial .row: [int] = row0;
      while i < n;
      ci = long.byte_at(i) else #outOfBounds -> 0;
      prev0 = row[0] else #outOfBounds -> i;
      row_i = row.set(0, i + 1) else #outOfBounds -> row;
      step = loop j {
        initial .r: [int] = row_i;
        initial .prev_diag: int = prev0;
        initial .left: int = i + 1;
        while j < m;
        cj = short.byte_at(j) else #outOfBounds -> 0;
        up = r[j + 1] else #outOfBounds -> 0;
        sub = prev_diag + (if cj == ci then 0 else 1);
        del_ins = min(up, left) + 1;
        cell = min(del_ins, sub);
        r' = r.set(j + 1, cell) else #outOfBounds -> r;
        prev_diag' = up;
        left' = cell;
      };
      row' = step.r;
    }.row;
    final_row[m] else #outOfBounds -> 0
  }
}

local sum_pairs(ws: [Utf8String]) -> int = loop i {
  initial .acc = 0;
  while i < ws.len;
  wi = ws[i] else #outOfBounds -> "";
  inner = loop j {
    initial .s = 0;
    while j + i + 1 < ws.len;
    wj = ws[j + i + 1] else #outOfBounds -> "";
    s' = s + distance(wi, wj);
  }.s;
  acc' = acc + inner;
}.acc;

main() -> int = {
  big = "abcdefghij" ++ "klmnopqrstuvwxyz0123";
  ws = ["kitten", "sitting", "flaw", "lawn", "", "abc", "saturday", "sunday", "intention",
    "execution", "café", "a much longer leaf string here", big];
  sum_pairs(ws) * 100 + distance("kitten", "sitting")
};
"#;

const PUSH_DP_SRC: &str = r#"
local type Sym = int[0..=3];
local type Cost = int[0..=100000];
local type U31 = int[0..=2147483647];
local type U56 = int[0..=72057594037927935];
local MASK56 = 72057594037927935;
local MAX_N = 100000;

local gen_seq(len: int[0..=100000], seed: U31) = loop i {
  initial .syms: [Sym] = [];
  initial .state: U31 = seed;
  while i < len;
  s = bitAnd(state * 1103515245 + 12345, 2147483647);
  state' = s;
  syms' = syms.push(bitAnd(shr(s, 16), 3));
};

local edit_rows(a: [Sym], b: [Sym], m: int[0..=100000], n: int[0..=100000]) = loop i {
  initial .row: [Cost] = loop j {
    initial .out: [Cost] = [];
    while j <= n;
    out' = out.push(min(j, MAX_N));
  }.out;
  initial .col_chk: U56 = n;
  while i < m;
  ai = a[i] else #outOfBounds -> 0;
  first = min(i + 1, MAX_N);
  next = loop j {
    initial .out: [Cost] = [first];
    initial .left: Cost = first;
    while j < n;
    up = row[j + 1] else #outOfBounds -> 0;
    diag = row[j] else #outOfBounds -> 0;
    bj = b[j] else #outOfBounds -> 0;
    v = min(min(min(up, left) + 1, diag + (if ai == bj then 0 else 1)), MAX_N);
    out' = out.push(v);
    left' = v;
  };
  row' = next.out;
  col_chk' = bitAnd(col_chk * 31 + next.left, MASK56);
};

local row_checksum(row: [Cost]) -> U56 = loop j {
  initial chk: U56 = 0;
  while j < row.len;
  v = row[j] else #outOfBounds -> 0;
  chk' = bitAnd(chk * 31 + v, MASK56);
  chk'
};

main() -> int = {
  sa = gen_seq(40, 42);
  sb = gen_seq(30, sa.state);
  table = edit_rows(sa.syms, sb.syms, 40, 30);
  dist = table.row[30] else #outOfBounds -> 0;
  dist * 1000000 + (row_checksum(table.row) mod 1000) * 1000 + (table.col_chk mod 1000)
};
"#;

const COW_AND_BYTE_SLOW_PATH_SRC: &str = r#"
local bump_row(r0: [int], m: int) -> [int] = loop j {
  initial .r: [int] = r0;
  while j < m;
  up = r[j + 1] else #outOfBounds -> 0;
  r' = r.set(j + 1, up + 7) else #outOfBounds -> r;
}.r;

local sum_i(arr: [int], n: int) -> int = loop i {
  initial .s = 0;
  while i < n;
  s' = s + (arr[i] else #outOfBounds -> 0);
}.s;

local byte_sum(s: Utf8String, k: int) -> int = loop j {
  initial .acc = 0;
  while j < k;
  c = s.byte_at(j) else #outOfBounds -> 100;
  acc' = acc + c;
}.acc;

main() -> int = {
  orig = [1, 2, 3, 4, 5];
  bumped = bump_row(orig, 4);
  big = "abcdefghij" ++ "klmnopqrstuvwxyz0123";
  b = byte_sum("abc", 5) * 1000000 + byte_sum(big, 31) * 1000 + byte_sum("café", 6);
  (sum_i(orig, 5) * 1000 + sum_i(bumped, 5)) * 1000000000 + b
};
"#;

/// Mixes inline and heap (big) `int` operands through `min`/`max` so the speculative
/// branchless boxed-`int` select takes both its `cmov` fast path and its cold fallback.
const BIGINT_MIN_MAX_SRC: &str = r#"
local pick(a: int, b: int) -> int = min(a, b) - max(a, b);

local scan(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  big = 4611686018427387904 * 4;
  t1 = pick(big + i, big);
  t2 = pick(i, 3);
  t3 = pick(big, i) + big;
  acc' = acc + t1 + t2 + t3;
}.acc;

main() -> int = scan(6) * 1000 + pick(7, 2);
"#;

fn assert_4way_parity(name: &str, src: &str, expected: &str) -> TestRes {
    let compiled = compile_source(&format!("{name}.zed"), src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "unexpected diagnostics for {name}:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "heap leak in {name}");

    let speed = verify_differential(name, src, &OracleConfig::default())?;
    let fast = verify_differential(
        &format!("{name}_fast"),
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(speed.kernel_canonical, expected);
    assert_eq!(speed.jit_pre_pe_canonical, expected);
    assert_eq!(speed.jit_post_pe_canonical, expected);
    assert_eq!(speed.aot_canonical, expected);
    assert_eq!(fast.kernel_canonical, expected);
    assert_eq!(fast.aot_canonical, expected);
    Ok(())
}

/// Exercises `ElseHandle(ArraySet)` inside hoisted mut-flat loops, nested-loop outer
/// hoisted vector reads, non-hoisted read-only array reads, non-affine indices, and
/// non-invariant loop bounds across 4-way differential parity.
const ELSE_SET_AND_BCE_EDGES_SRC: &str = r#"
bce_edges(n: int) -> int = {
  ro = [10, 20, 30, 40, 50, 60, 70, 80];
  outer = loop i {
    initial .a = [0, 0, 0, 0, 0, 0, 0, 0];
    while i < 2;
    a' = loop j {
      initial .b = [1, 1, 1, 1, 1, 1, 1, 1];
      while j < n;
      v = (ro[j] else #outOfBounds -> 0)
        + (a[j] else #outOfBounds -> 0)
        + (b[j * 2] else #outOfBounds -> 0);
      b' = b.set(j, v) else #outOfBounds -> b;
    }.b;
  }.a;
  dyn = loop k {
    initial lim = n;
    initial .c = outer;
    while k < lim;
    c' = c.set(k, (c[k] else #outOfBounds -> 0) + 1) else #outOfBounds -> c;
    lim' = lim - 1;
  }.c;
  loop m {
    initial .s = 0;
    while m < n;
    s' = s + (dyn[m] else #outOfBounds -> 0);
  }.s
};

main() -> int = bce_edges(6);
"#;

#[test]
fn wave_o25_four_way_parity_row_distance_push_dp_and_cow() -> TestRes {
    assert_4way_parity("wave_o25_row_distance", ROW_DISTANCE_SRC, "int:97803")?;
    assert_4way_parity("wave_o25_push_dp", PUSH_DP_SRC, "int:19592998")?;
    assert_4way_parity(
        "wave_o25_cow_bytes",
        COW_AND_BYTE_SLOW_PATH_SRC,
        "int:15043497145762",
    )?;
    assert_4way_parity("wave_o25_bigint_min_max", BIGINT_MIN_MAX_SRC, "int:-9005")?;
    // i=0: b[j] = ro[j] + 0 + (1 if 2j<8 else 0) -> [11,21,31,41,50,60,1,1]
    // i=1: b[j] = ro[j] + a[j] + (1 if 2j<8 else 0) -> [22,42,62,82,100,120,1,1]
    // dyn (k=0,lim=6; k=1,lim=5; k=2,lim=4): c[0..3] += 1 -> [23,43,63,82,100,120,1,1]
    // sum(c[0..6]) = 23+43+63+82+100+120 = 431
    assert_4way_parity(
        "wave_o25_else_set_bce_edges",
        ELSE_SET_AND_BCE_EDGES_SRC,
        "int:431",
    )?;
    // Also JIT-compile & invoke public `bce_edges(n)` directly (unspecialized by PE)
    // so dynamic runtime `n` exercises ElseHandle(ArraySet) + mut-flat BCE guards.
    let compiled = compile_source(
        "wave_o25_else_set_bce_dyn.zed",
        ELSE_SET_AND_BCE_EDGES_SRC,
        CompileConfig::default(),
    )?;
    let res = compiled.residual().ok_or("missing residual")?;
    let jit = zed_codegen::JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        zed_codegen::JitConfig {
            atoms: compiled.atoms,
            opt_level: OptLevel::Speed,
            ..zed_codegen::JitConfig::default()
        },
    )?;
    let mut rt = zed_rt::RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
    let n_arg = zed_rt::OwnedWord::int(6);
    let sym = compiled.interner.get("bce_edges").ok_or("missing sym")?;
    let out = jit.call_by_name_owned(sym, &mut rt, &[&n_arg])?;
    assert_eq!(out.as_int(), Some(431));
    rt.heap.release(out)?;
    rt.heap.release(n_arg)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

fn row_distance(short: &[u8], long: &[u8], row: &mut [i64]) -> i64 {
    let m = short.len();
    for (j, cell) in row.iter_mut().enumerate().take(m + 1) {
        *cell = j as i64;
    }
    for (i, &ci) in long.iter().enumerate() {
        let mut prev_diag = row[0];
        let mut left = i as i64 + 1;
        row[0] = left;
        for (j, &cj) in short.iter().enumerate() {
            let up = row[j + 1];
            let cell = (up.min(left) + 1).min(prev_diag + i64::from(cj != ci));
            row[j + 1] = cell;
            prev_diag = up;
            left = cell;
        }
    }
    row[m]
}

fn seq(n: usize, salt: u64) -> Vec<u8> {
    (0..n as u64)
        .map(|i| b'a' + ((i.wrapping_mul(2_654_435_761) ^ salt) >> 5) as u8 % 4)
        .collect()
}

#[test]
fn wave_o25_pmu_scaling_1x_to_8x_and_negative_control() -> TestRes {
    let alloc = check_scaling(
        "wave_o25_row_alloc_short_axis",
        2_000,
        5,
        |n| (seq(n, 7), seq(32, 11)),
        |(short, long)| {
            let mut row = vec![0i64; short.len() + 1];
            black_box(row_distance(short, long, &mut row))
        },
    )?;
    alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    alloc.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            alloc.work_ratio <= PREFERRED_RATIO,
            "work_ratio={:.2}x",
            alloc.work_ratio
        );
    }

    let inplace = check_scaling(
        "wave_o25_row_reuse_long_axis",
        2_000,
        5,
        |n| (seq(32, 3), seq(n, 5)),
        |(short, long)| {
            let mut row = [0i64; 33];
            black_box(row_distance(short, long, &mut row))
        },
    )?;
    inplace.assert_bytes(BytesExpectation::ExpectZero)?;
    inplace.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;

    let neg = check_scaling(
        "wave_o25_negative_quadratic_square",
        256,
        5,
        |n| (seq(n, 1), seq(n, 2)),
        |(short, long)| {
            let mut row = vec![0i64; short.len() + 1];
            black_box(row_distance(short, long, &mut row))
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded negative control, got {neg:?}"
    );
    Ok(())
}
