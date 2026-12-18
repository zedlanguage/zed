//! Adversarial Wave 7 (Part B) — 4-way differential (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `debug_bytes == 0`, `live_objects() == 0`)
//! fuzzer for Waves `#115` (algebraic-union recursive tree rewrites with `RC=1` unique reuse vs
//! `RC=2` shared CoW fallback and `#owned` parameter promotion), `#117` (`ParBool` short-circuit
//! `any`/`all`/`none`/`find`, `ParFold` below/above `tau_fork`, tiled wavefront boundaries), and
//! combined `#111`–`#117` multi-pass adversarial interactions.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug)]
struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(if seed == 0 {
            0xD1B5_4A32_D192_ED03
        } else {
            seed
        })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn range(&mut self, n: usize) -> usize {
        if n <= 1 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_w7b_fuzz_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_4way_and_elf(tag: &str, src: &str, deep_elf: bool) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)
        .map_err(|e| format!("{tag}: 4-way oracle failed: {e}\n--- SRC ---\n{src}"))?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: pre-PE"
    );
    assert_eq!(
        rep.kernel_canonical, rep.jit_post_pe_canonical,
        "{tag}: post-PE"
    );
    assert_eq!(rep.kernel_canonical, rep.aot_canonical, "{tag}: AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= 1 MB"
    );
    if !deep_elf {
        return Ok(rep.aot_size_bytes);
    }
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe = tmp.0.join(tag);
    let mut bcfg = BuildConfig::new(exe.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let elf = fs::read(&exe)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "{tag}: stripped ELF kept debug bytes");
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "{tag}: RPATH leaked");
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    Ok(audit.total_bytes)
}

/// Family 4 (`#115`): Algebraic-union recursive tree rewrites exercising both unique (`RC=1`)
/// in-place reuse + `#owned` parameter promotion and shared (`RC=2` DAG) CoW fallback.
fn gen_tree_reuse_case(idx: usize, rng: &mut Rng) -> String {
    let depth = 3 + (idx % 4);
    let delta = 1 + (rng.range(9) as i64);
    let mirror = idx % 2 == 1;
    let shared_dag = idx % 3 != 0;
    let map_body = if mirror {
        format!("(v + {delta}, map_tree(r), map_tree(l))")
    } else {
        format!("(v + {delta}, map_tree(l), map_tree(r))")
    };
    let driver = if shared_dag {
        r#"
  sub = make_tree(depth - 1, 5);
  // Shared DAG: `sub` has RC=2 across left/right arms -> CoW fallback MUST preserve `sub`.
  dag: Tree = (99, sub, sub);
  rewritten = map_tree(dag);
  sum_tree(rewritten) + sum_tree(sub) * 3"#
    } else {
        r#"
  // Unique tree: RC=1 throughout -> in-place Perceus reuse + #owned parameter promotion.
  u = make_tree(depth, 3);
  u1 = map_tree(u);
  u2 = map_tree(u1);
  sum_tree(u2)"#
    };
    format!(
        r#"
type Tree = #leaf | (int, Tree, Tree);

local make_tree(d: int, seed: int) -> Tree {{
  if d <= 0 {{ #leaf }} else {{
    (seed, make_tree(d - 1, seed * 2 + 1), make_tree(d - 1, seed * 2 + 2))
  }}
}}

local map_tree(t: Tree) -> Tree = match t {{
  #leaf -> #leaf,
  (v, l, r) -> {map_body},
}};

local sum_tree(t: Tree) -> int = match t {{
  #leaf -> 0,
  (v, l, r) -> v + sum_tree(l) + sum_tree(r),
}};

main() -> int {{
  depth = {depth};
  {driver}
}}
"#
    )
}

/// Family 5 (`#117`): `ParBool` short-circuiting (`find`/`any`/`all`/`none`), `ParFold` below and
/// above `tau_fork`, and non-tile-aligned 2D wavefront DP boundaries under `ZED_RT_ASSERT_UNIQUE=1`.
fn gen_par_wavefront_case(idx: usize, rng: &mut Rng) -> String {
    let sizes = [0usize, 1, 7, 16, 64, 256, 512, 1024];
    let n = sizes[idx % sizes.len()];
    let rows = [1usize, 3, 7, 15, 19, 25][idx % 6];
    let cols = [1usize, 5, 11, 17, 23, 31][(idx * 2 + 1) % 6];
    let target = if n == 0 {
        5
    } else {
        match idx % 4 {
            0 => 0,
            1 => n / 2,
            2 => n.saturating_sub(1),
            _ => n + 99,
        }
    };
    let salt = 1 + (rng.range(13) as i64);
    format!(
        r#"
local wavefront_2d(rows: int, cols: int, salt: int) -> int {{
  prev0 = loop j {{
    initial .row: [int] = [];
    while j < cols;
    row' = row.push((j + salt) mod 31);
  }}.row;
  last_row = loop r {{
    initial .prev = prev0;
    while r < rows;
    cur = loop c {{
      initial .row: [int] = [];
      initial .left = (r + salt) mod 29;
      while c < cols;
      up = prev[c] else #outOfBounds -> 0;
      diag = if c > 0 {{ prev[c - 1] else #outOfBounds -> 0 }} else {{ 0 }};
      v = ((up + left + diag + salt) mod 997);
      row' = row.push(v);
      left' = v;
    }}.row;
    prev' = cur;
  }}.prev;
  last_row[cols - 1] else #outOfBounds -> 0
}}

main() -> int {{
  xs = loop i {{
    initial .a: [int] = [];
    while i < {n};
    a' = a.push(i);
  }}.a;
  // Short-circuiting find + all/any/none equivalents + associative fold below/above tau_fork.
  f_hit = xs.find(x -> x == {target}) else #none -> -1;
  f_miss = xs.find(x -> x == -999) else #none -> -2;
  has_hit = match xs.find(x -> x >= {target}) {{ #none -> 0, _ -> 1 }};
  all_nonneg = match xs.find(x -> x < 0) {{ #none -> 1, _ -> 0 }};
  none_big = match xs.find(x -> x > 999999) {{ #none -> 1, _ -> 0 }};
  folded = xs.fold(0, (acc, x) -> acc + ((x * {salt}) mod 97));
  wf = wavefront_2d({rows}, {cols}, {salt});
  f_hit + f_miss + has_hit * 10 + all_nonneg * 100 + none_big * 1000 + folded + wf
}}
"#
    )
}

/// Family 6: Combined `#111 + #112 + #113 + #115 + #117` multi-pass adversarial interaction cases.
fn gen_combined_wave7_case(idx: usize, rng: &mut Rng) -> String {
    let d = [3i64, 7, 10, 17, 127, 65537][idx % 6];
    let depth = 3 + (idx % 3);
    let steps = 10 + (rng.range(10) as i64);
    format!(
        r#"
type Tree = #leaf | (int, Tree, Tree);

local make_tree(dep: int, seed: int) -> Tree {{
  if dep <= 0 {{ #leaf }} else {{
    (seed, make_tree(dep - 1, seed + 1), make_tree(dep - 1, seed + 2))
  }}
}}

local map_tree(t: Tree) -> Tree = match t {{
  #leaf -> #leaf,
  (v, l, r) -> ((v mod {d}) + 1, map_tree(l), map_tree(r)),
}};

local sum_tree(t: Tree) -> int = match t {{
  #leaf -> 0,
  (v, l, r) -> v + sum_tree(l) + sum_tree(r),
}};

local step_state(
  st: {{ inner: {{ a: int, b: int }}, tag: int }},
  k: int,
) -> {{ inner: {{ a: int, b: int }}, tag: int }} {{
  s = "0123456789abcd";
  sub = s.slice(k mod 5, (k mod 5) + 7);
  b0 = sub.byte_at(0) else #_ -> 0;
  {{ .inner = {{ .a = st.inner.a + b0 + (k mod {d}); .b = st.inner.b + sub.len; }}; .tag = st.tag + 1; }}
}}

main() -> int {{
  st0 = {{ .inner = {{ .a = 1; .b = 2; }}; .tag = 0; }};
  st = loop i {{
    initial .cur = st0;
    while i < {steps};
    cur' = step_state(cur, i);
  }}.cur;
  t = map_tree(make_tree({depth}, st.tag));
  xs = (0..=127).toArray;
  hit = xs.find(x -> (x mod {d}) == 2) else #none -> -1;
  folded = xs.fold(0, (acc, x) -> acc + (x mod {d}));
  st.inner.a + st.inner.b + sum_tree(t) + hit + folded
}}
"#
    )
}

#[test]
fn fuzz_wave7_family4_algebraic_tree_reuse_12_4way() -> TestRes {
    let mut rng = Rng::new(0x7115_0004);
    let mut max_elf = 0u64;
    for i in 0..12 {
        let src = gen_tree_reuse_case(i, &mut rng);
        let elf = assert_4way_and_elf(&format!("w7_tree_{i}"), &src, i % 4 == 0)?;
        max_elf = max_elf.max(elf);
    }
    eprintln!("[W7-F4] #115 Tree Reuse+CoW+Owned: 12/12 4-way PASS (max ELF={max_elf} B)");
    Ok(())
}

#[test]
fn fuzz_wave7_family5_parbool_parfold_wavefront_12_4way() -> TestRes {
    let mut rng = Rng::new(0x7117_0005);
    let mut max_elf = 0u64;
    for i in 0..12 {
        let src = gen_par_wavefront_case(i, &mut rng);
        let elf = assert_4way_and_elf(&format!("w7_par_{i}"), &src, i % 4 == 0)?;
        max_elf = max_elf.max(elf);
    }
    eprintln!("[W7-F5] #117 ParBool+ParFold+Wavefront: 12/12 4-way PASS (max ELF={max_elf} B)");
    Ok(())
}

#[test]
fn fuzz_wave7_family6_combined_multipass_8_4way() -> TestRes {
    let mut rng = Rng::new(0x7118_0006);
    let mut max_elf = 0u64;
    for i in 0..8 {
        let src = gen_combined_wave7_case(i, &mut rng);
        let elf = assert_4way_and_elf(&format!("w7_comb_{i}"), &src, i % 2 == 0)?;
        max_elf = max_elf.max(elf);
    }
    eprintln!("[W7-F6] Combined #111-#117 Mega: 8/8 4-way PASS (max ELF={max_elf} B)");
    Ok(())
}

/// Family 3 (`#113`): Lemire `fastmod` divisors (`1,2,3,7,10,100,1000,2^k-1,2^k+1`), edge dividends
/// (`0, ±1, ±2^31, ±2^62`), small-int overflow boundaries, and non-speculative `CMOV` traps.
fn gen_fastmod_cmov_case(idx: usize, rng: &mut Rng) -> String {
    const DIVS: [i64; 13] = [1, 2, 3, 7, 10, 100, 1000, 15, 17, 127, 129, 65535, 65537];
    const EDGES: [i64; 11] = [
        0,
        1,
        -1,
        2_147_483_647,
        -2_147_483_648,
        4_611_686_018_427_387_903,
        -4_611_686_018_427_387_904,
        4_611_686_018_427_387_904,
        -4_611_686_018_427_387_903,
        1_000_000_007,
        -1_000_000_007,
    ];
    let d1 = DIVS[idx % DIVS.len()];
    let d2 = DIVS[(idx * 5 + 3) % DIVS.len()];
    let e1 = EDGES[idx % EDGES.len()];
    let e2 = EDGES[(idx * 3 + 2) % EDGES.len()];
    let k = (rng.range(17) as i64) - 8;
    format!(
        r#"
local fastmod_edges(x: int) -> int {{
  m1 = x mod {d1};
  m2 = (x + 1) mod {d2};
  m3 = (x - 1) mod {d1};
  q1 = x / {d1};
  m1 + m2 + m3 + (q1 mod 97)
}}
local no_spec_cmov(cond: bool, arr: [int], idx: int, denom: int) -> int {{
  a = if cond {{ 100 }} else {{ (42 / denom) else #divByZero -> -11 }};
  b = if !cond {{ arr[idx] else #outOfBounds -> -13 }} else {{ 200 }};
  a + b
}}
main() -> int {{
  arr = [10, 20, 30];
  s1 = fastmod_edges({e1}) + fastmod_edges({e2}) + fastmod_edges({k});
  // Small-int overflow boundary arithmetic (promotes cleanly if needed, never wraps silently).
  big = 4611686018427387900 + 20;
  ov = (big - 4611686018427387900) + ((big mod {d1}) + (big mod {d2}));
  c1 = no_spec_cmov(true, arr, 99, 0);
  c2 = no_spec_cmov(false, arr, 99, 0);
  c3 = no_spec_cmov(false, arr, 1, 7);
  s1 + ov + c1 + c2 + c3
}}
"#
    )
}

#[test]
fn fuzz_wave7_family3_fastmod_overflow_cmov_16_4way() -> TestRes {
    let mut rng = Rng::new(0x7113_0003);
    let mut max_elf = 0u64;
    for i in 0..16 {
        let src = gen_fastmod_cmov_case(i, &mut rng);
        let elf = assert_4way_and_elf(&format!("w7_fmod_{i}"), &src, i % 4 == 0)?;
        max_elf = max_elf.max(elf);
    }
    eprintln!("[W7-F3] #113 fastmod+Overflow+CMOV: 16/16 4-way PASS (max ELF={max_elf} B)");
    Ok(())
}

/// Family 2 (`#112`): `SmallStr` / `SmallBytes` exhaustive boundary lengths `0,1,7,13,14,15,16,32`,
/// multi-byte UTF-8, empty/reversed/clamped slices, OOB error arms, and `@cryptosafe` cold paths.
fn gen_smallstr_case(idx: usize, rng: &mut Rng) -> String {
    const ASCII_POOL: [&str; 8] = [
        "",
        "a",
        "abcdefg",
        "0123456789abc",
        "0123456789abcd",
        "0123456789abcde",
        "0123456789abcdef",
        "0123456789abcdef0123456789abcdef",
    ];
    const UTF8_POOL: [&str; 4] = ["héllo!", "αβγδεζ", "🚀✨🎉a", "日本語テスト123456"];
    let s_ascii = ASCII_POOL[idx % ASCII_POOL.len()];
    let s_utf8 = UTF8_POOL[(idx / 2) % UTF8_POOL.len()];
    let lo = (rng.range(20) as i64) - 4;
    let hi = (rng.range(38) as i64) - 2;
    let oob_idx = 40 + (rng.range(20) as i64);
    format!(
        r#"
@cryptosafe
local ct_probe(s: Utf8String, lo: int, hi: int) -> int {{
  sub = s.slice(lo, hi);
  b0 = sub.byte_at(0) else #_ -> -7;
  b_oob = sub.byte_at({oob_idx}) else #_ -> 19;
  sub.len + b0 + b_oob
}}
main() -> int {{
  sa = "{s_ascii}";
  su = "{s_utf8}";
  a1 = sa.slice({lo}, {hi});
  a2 = sa.slice({hi}, {lo});
  a3 = sa.slice(0, 14);
  a4 = sa.slice(1, 15);
  a5 = sa.slice(0, 0);
  u1 = su.slice(0, 2);
  u2 = su.slice(1, 5);
  u3 = su.slice(-3, 99);
  bs = sa.bytes();
  b1 = bs.slice({lo}, {hi});
  b2 = bs.slice({hi}, {lo});
  b3 = bs.slice(0, 14);
  b4 = bs.slice(1, 15);
  c1 = b1[0] else #_ -> -3;
  c2 = b1[{oob_idx}] else #_ -> 23;
  c3 = a1.byte_at(0) else #_ -> -5;
  c4 = a1.byte_at({oob_idx}) else #_ -> 29;
  ct = ct_probe(sa, {lo}, {hi});
  a1.len + a2.len + a3.len + a4.len + a5.len + u1.len + u2.len + u3.len
    + b1.len + b2.len + b3.len + b4.len + c1 + c2 + c3 + c4 + ct
}}
"#
    )
}

#[test]
fn fuzz_wave7_family2_smallstr_smallbytes_16_4way() -> TestRes {
    let mut rng = Rng::new(0x7112_0002);
    let mut max_elf = 0u64;
    for i in 0..16 {
        let src = gen_smallstr_case(i, &mut rng);
        let elf = assert_4way_and_elf(&format!("w7_sstr_{i}"), &src, i % 4 == 0)?;
        max_elf = max_elf.max(elf);
    }
    eprintln!("[W7-F2] #112 SmallStr/SmallBytes Slicing: 16/16 4-way PASS (max ELF={max_elf} B)");
    Ok(())
}
