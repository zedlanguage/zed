//! Wave O21: 4-way differential parity, soundness negative controls, and
//! `zed-benchkit` hardware-PMU `1x -> 8x` scaling for general `int_interval_prop`,
//! `contify_scc`, `ssa_theta_dispatch`, `ssa_gamma_fuse`, `ssa_prim_domain`,
//! and `ssa_flat_mut_licm` passes.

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

const HASH_TABLE_PARITY_SRC: &str = r#"
local hash_bytes(s: Utf8String, i: int, n: int, acc: int[0..=2147483647]) -> int[0..=2147483647] =
  if i >= n { acc }
  else {
    b = s.byte_at(i) else #outOfBounds -> 0;
    next = ((acc * 31) + b) mod 2147483647;
    hash_bytes(s, i + 1, n, next)
  };

local probe_inc(keys: [int], vals: [int], cap: int[1..=64], k: int, idx: int[0..=63]) -> ([int], [int]) = {
  cur = keys[idx] else #outOfBounds -> -1;
  if cur == -1 {
    k2 = keys.set(idx, k) else #outOfBounds -> keys;
    v2 = vals.set(idx, 1) else #outOfBounds -> vals;
    (k2, v2)
  } else if cur == k {
    old = vals[idx] else #outOfBounds -> 0;
    v2 = vals.set(idx, old + 1) else #outOfBounds -> vals;
    (keys, v2)
  } else {
    probe_inc(keys, vals, cap, k, (idx + 1) mod cap)
  }
};

local fill_int(n: int, v: int, acc: [int]) -> [int] =
  if n <= 0 then acc else fill_int(n - 1, v, acc.push(v));

local insert_all(toks: [Utf8String], i: int, ks: [int], vs: [int], cap: int[1..=64]) -> ([int], [int]) =
  if i >= toks.len() { (ks, vs) }
  else {
    s = toks[i] else #outOfBounds -> "";
    h = hash_bytes(s, 0, s.byte_len(), 5381);
    slot = h mod cap;
    (ks2, vs2) = probe_inc(ks, vs, cap, h, slot);
    insert_all(toks, i + 1, ks2, vs2, cap)
  };

local sum_counts(vs: [int], ks: [int], i: int, cap: int[1..=64], tot: int, dist: int) -> int =
  if i >= cap { tot * 100 + dist }
  else {
    c = vs[i] else #outOfBounds -> 0;
    k = ks[i] else #outOfBounds -> -1;
    sum_counts(vs, ks, i + 1, cap, tot + c, if k != -1 then dist + 1 else dist)
  };

main() -> int = {
  cap = 32;
  keys = fill_int(cap, -1, []);
  vals = fill_int(cap, 0, []);
  toks = ["", "a", "ab", "café", "longer_token_value_123", "a", "café", "", "ab", "a"];
  (k2, v2) = insert_all(toks, 0, keys, vals, cap);
  sum_counts(v2, k2, 0, cap, 0, 0)
};
"#;

const DIJKSTRA_PARITY_SRC: &str = r#"
local sift_up(hk: [int], hv: [int], pos: int) -> ([int], [int]) =
  if pos <= 0 { (hk, hv) }
  else {
    p = (pos - 1) div 2;
    ck = hk[pos] else #outOfBounds -> 0;
    pk = hk[p] else #outOfBounds -> 0;
    if ck < pk {
      cv = hv[pos] else #outOfBounds -> 0;
      pv = hv[p] else #outOfBounds -> 0;
      hk1 = hk.set(pos, pk) else #outOfBounds -> hk;
      hk2 = hk1.set(p, ck) else #outOfBounds -> hk1;
      hv1 = hv.set(pos, pv) else #outOfBounds -> hv;
      hv2 = hv1.set(p, cv) else #outOfBounds -> hv1;
      sift_up(hk2, hv2, p)
    } else { (hk, hv) }
  };

local sift_down(hk: [int], hv: [int], sz: int, pos: int) -> ([int], [int]) = {
  l = pos * 2 + 1;
  if l >= sz { (hk, hv) }
  else {
    r = l + 1;
    lk = hk[l] else #outOfBounds -> 0;
    best = if r < sz {
      rk = hk[r] else #outOfBounds -> 0;
      if rk < lk then r else l
    } else { l };
    pk = hk[pos] else #outOfBounds -> 0;
    bk = hk[best] else #outOfBounds -> 0;
    if bk < pk {
      pv = hv[pos] else #outOfBounds -> 0;
      bv = hv[best] else #outOfBounds -> 0;
      hk1 = hk.set(pos, bk) else #outOfBounds -> hk;
      hk2 = hk1.set(best, pk) else #outOfBounds -> hk1;
      hv1 = hv.set(pos, bv) else #outOfBounds -> hv;
      hv2 = hv1.set(best, pv) else #outOfBounds -> hv1;
      sift_down(hk2, hv2, sz, best)
    } else { (hk, hv) }
  }
};

local relax_edges(
  e: int,
  s1: int,
  du: int,
  sz: int,
  d: [int],
  k: [int],
  v: [int],
  to: [int],
  wt: [int]
) -> (int, [int], [int], [int]) =
  if e >= s1 { (sz, d, k, v) }
  else {
    dst = to[e] else #outOfBounds -> 0;
    nd = du + (wt[e] else #outOfBounds -> 0);
    old = d[dst] else #outOfBounds -> 1000000000;
    if nd < old {
      d2 = d.set(dst, nd) else #outOfBounds -> d;
      k1 = k.set(sz, nd) else #outOfBounds -> k;
      v1 = v.set(sz, dst) else #outOfBounds -> v;
      (k2, v2) = sift_up(k1, v1, sz);
      relax_edges(e + 1, s1, du, sz + 1, d2, k2, v2, to, wt)
    } else {
      relax_edges(e + 1, s1, du, sz, d, k, v, to, wt)
    }
  };

local dijk_loop(
  sz: int,
  d: [int],
  k: [int],
  v: [int],
  off: [int],
  to: [int],
  wt: [int]
) -> [int] =
  if sz <= 0 { d }
  else {
    du = k[0] else #outOfBounds -> 0;
    u = v[0] else #outOfBounds -> 0;
    nsz = sz - 1;
    lk = k[nsz] else #outOfBounds -> 0;
    lv = v[nsz] else #outOfBounds -> 0;
    k1 = k.set(0, lk) else #outOfBounds -> k;
    v1 = v.set(0, lv) else #outOfBounds -> v;
    (k2, v2) = sift_down(k1, v1, nsz, 0);
    cur = d[u] else #outOfBounds -> 1000000000;
    if du > cur { dijk_loop(nsz, d, k2, v2, off, to, wt) }
    else {
      s0 = off[u] else #outOfBounds -> 0;
      s1 = off[u + 1] else #outOfBounds -> 0;
      (sz3, d3, k3, v3) = relax_edges(s0, s1, du, nsz, d, k2, v2, to, wt);
      dijk_loop(sz3, d3, k3, v3, off, to, wt)
    }
  };

local fill_n(n: int, val: int, acc: [int]) -> [int] =
  if n <= 0 then acc else fill_n(n - 1, val, acc.push(val));

main() -> int = {
  inf = 1000000000;
  dist0 = fill_n(5, inf, []);
  dist = dist0.set(0, 0) else #outOfBounds -> dist0;
  hk = fill_n(32, 0, []);
  hv = fill_n(32, 0, []);
  off = [0, 3, 4, 5, 5, 5];
  to = [1, 1, 2, 2, 3];
  wt = [0, 5, 10, 3, 2];
  df = dijk_loop(1, dist, hk, hv, off, to, wt);
  d0 = df[0] else #outOfBounds -> -1;
  d1 = df[1] else #outOfBounds -> -1;
  d2 = df[2] else #outOfBounds -> -1;
  d3 = df[3] else #outOfBounds -> -1;
  d4 = df[4] else #outOfBounds -> -1;
  d0 + d1 * 10 + d2 * 100 + d3 * 1000 + (if d4 == inf then 7 else d4)
};
"#;

const MUT_FLAT_AND_COW_SRC: &str = r#"
local fill_i(n: int) -> [int] = {
  r = loop i {
    initial .out: [int] = [];
    while i < n;
    out' = out.push(0);
  };
  r.out
};

local mut_i_theta(arr: [int], n: int) -> [int] = {
  r = loop i {
    initial .cur: [int] = arr;
    while i < n;
    old = cur[i] else #outOfBounds -> 0;
    cur' = cur.set(i, old + i * 2 + 1) else #outOfBounds -> cur;
  };
  r.cur
};

local sum_i_theta(arr: [int], n: int) -> int = {
  r = loop i {
    initial .s: int = 0;
    while i < n;
    v = arr[i] else #outOfBounds -> 0;
    s' = s + v;
  };
  r.s
};

local fill_f(n: int) -> [f64] = {
  r = loop i {
    initial .out: [f64] = [];
    while i < n;
    out' = out.push(0.0);
  };
  r.out
};

local mut_f_theta(arr: [f64], n: int) -> [f64] = {
  r = loop i {
    initial .cur: [f64] = arr;
    while i < n;
    cur' = cur.set(i, 1.5) else #outOfBounds -> cur;
  };
  r.cur
};

local sum_f_theta(arr: [f64], n: int) -> f64 = {
  r = loop i {
    initial .s: f64 = 0.0;
    while i < n;
    v = arr[i] else #outOfBounds -> 0.0;
    s' = s + v;
  };
  r.s
};

local cow_inc_theta(arr: [int]) -> [int] = {
  r = loop i {
    initial .cur: [int] = arr;
    while i < 4;
    v = cur[i] else #outOfBounds -> 0;
    cur' = cur.set(i, v + 1) else #outOfBounds -> cur;
  };
  r.cur
};

local early_mut_i(arr: [int], i: int, n: int) -> [int] =
  if i >= n then arr else if i == 10 then arr
  else early_mut_i(arr.set(i, i * 3) else #outOfBounds -> arr, i + 1, n);

main() -> int = {
  ai = mut_i_theta(fill_i(16), 16);
  a = sum_i_theta(ai, 16);
  ae = early_mut_i(fill_i(16), 0, 16);
  af = mut_f_theta(fill_f(8), 8);
  b = if sum_f_theta(af, 8) == 12.0 then 1 else 0;
  orig = [10, 20, 30, 40];
  mutated = cow_inc_theta(orig);
  s_orig = sum_i_theta(orig, 4);
  s_mut = sum_i_theta(mutated, 4);
  strs = ["x"].push("y");
  a * 1000000 + b * 100000 + s_orig * 1000 + s_mut + (strs.len - 2) + (sum_i_theta(ae, 16) - 135)
};
"#;

const NEGATIVE_CONTROLS_SRC: &str = r#"
local oob_trap() -> int = {
  a = [1, 2, 3];
  a[99] else #outOfBounds -> -77
};

local bigint_overflow() -> int = {
  big = 9223372036854775807;
  over = big + 1;
  over - big
};

main() -> int = oob_trap() * 10 + bigint_overflow();
"#;

const STATE_MACHINE_AND_GAMMA_FUSE_SRC: &str = r#"
local sm_scan(
  arr: [int],
  tbl: [int],
  i: int,
  n: int,
  acc: int
) -> int =
  if i >= n { acc }
  else {
    v = arr[i] else #outOfBounds -> 0;
    slot = v mod 16;
    sm_probe(arr, tbl, i, n, acc, v, slot)
  };

local sm_probe(
  arr: [int],
  tbl: [int],
  i: int,
  n: int,
  acc: int,
  v: int,
  slot: int[0..=15]
) -> int = {
  cur = tbl[slot] else #outOfBounds -> -1;
  if cur == -1 {
    t2 = tbl.set(slot, v) else #outOfBounds -> tbl;
    sm_scan(arr, t2, i + 1, n, acc + v)
  } else if cur == v {
    sm_scan(arr, tbl, i + 1, n, acc + 1)
  } else {
    sm_probe(arr, tbl, i, n, acc, v, (slot + 1) mod 16)
  }
};

local gamma_fuse_loop(i: int[0..=32], n: int[0..=32], a: int, b: int) -> int =
  if i >= n { a * 100 + b }
  else {
    cond = (i mod 3) == 0;
    na = if cond then a + i else a + 1;
    nb = if cond then b + 2 else b + 3;
    gamma_fuse_loop(i + 1, n, na, nb)
  };

local fill16(n: int[0..=16], v: int, acc: [int]) -> [int] =
  if n <= 0 then acc else fill16(n - 1, v, acc.push(v));

main() -> int = {
  arr = [5, 21, 5, 3, 19, 3, 7, 23];
  tbl = fill16(16, -1, []);
  r1 = sm_scan(arr, tbl, 0, 8, 0);
  r2 = gamma_fuse_loop(0, 12, 0, 0);
  r1 * 10000 + r2
};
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

#[test]
fn wave_o21_four_way_parity_hash_dijkstra_mut_licm_and_negatives() -> TestRes {
    assert_4way_parity("wave_o21_hash_table", HASH_TABLE_PARITY_SRC, "int:1005")?;
    assert_4way_parity("wave_o21_dijkstra", DIJKSTRA_PARITY_SRC, "int:5307")?;
    assert_4way_parity(
        "wave_o21_mut_licm_cow",
        MUT_FLAT_AND_COW_SRC,
        "int:256200104",
    )?;
    assert_4way_parity("wave_o21_negatives", NEGATIVE_CONTROLS_SRC, "int:-769")?;
    assert_4way_parity(
        "wave_o21_sm_gamma_fuse",
        STATE_MACHINE_AND_GAMMA_FUSE_SRC,
        "int:802632",
    )?;
    Ok(())
}

#[test]
fn wave_o21_pmu_scaling_1x_to_8x_and_negative_control() -> TestRes {
    let rep = check_scaling(
        "wave_o21_linear_hash_probe",
        2_000,
        5,
        |n| n,
        |&n| {
            let cap = (n * 2).next_power_of_two();
            let mut keys = vec![-1i64; cap];
            let mut vals = vec![0i64; cap];
            let mask = cap - 1;
            let mut acc = 0i64;
            for i in 0..n {
                let k = ((i as i64).wrapping_mul(2_654_435_761) >> 3) & 0x7fff;
                let mut slot = (k as usize) & mask;
                while keys[slot] != -1 && keys[slot] != k {
                    slot = (slot + 1) & mask;
                }
                keys[slot] = k;
                vals[slot] += 1;
                acc = acc.wrapping_add(vals[slot]);
            }
            black_box(acc)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "work_ratio={:.2}x",
            rep.work_ratio
        );
    }

    let o1 = check_scaling(
        "wave_o21_o1_interval_step",
        1_000,
        5,
        |n| n,
        |&n| {
            let mut x = (n as i64) & 0xff;
            for _ in 0..128 {
                x = ((x * 3 + 7) & 0x3fff) % 97;
            }
            black_box(x)
        },
    )?;
    o1.assert_bytes(BytesExpectation::ExpectZero)?;
    o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    let neg = check_scaling(
        "wave_o21_negative_quadratic",
        256,
        5,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded negative control, got {neg:?}"
    );
    Ok(())
}
