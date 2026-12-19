//! Deterministic adversarial pure-Zed generators for Wave 15 Families 5-8:
//! - Family 5 (`#162`): Dominator `RecordGet`/`ArrayLen`/`StrLen`/`BytesLen`/`TupleGet` CSE,
//!   `Theta` hoisting, mutation barriers, and `@cryptosafe` isolation.
//! - Family 6 (`#163`): SIMD remainder lengths `0..=17`, negative/zero/NaN floats.
//! - Family 7 (`#164`): CLIF peephole signed zero & store barriers.
//! - Family 8 (`#166`): Pure-`Gamma` Perceus reuse on unique (`RC == 1`) and shared (`RC >= 2`)
//!   records, tuples, and arrays.

use super::Rng;

fn gen_f5_cse_dom_and_hoist(
    variant: usize,
    idx: usize,
    s: usize,
    b: usize,
    iters: usize,
) -> String {
    if variant == 0 {
        let flag = if idx % 8 == 0 { "true" } else { "false" };
        format!(
            r#"
type Header = {{ stride: int, bias: int, scale: int }};
dup_reads(h: Header, pair: (int, int), xs: [int], txt: String, bs: Bytes, flg: bool) -> int {{
  a = h.stride + xs.len + txt.len + bs.len;
  (p0, p1) = pair;
  c = if flg {{
    h.stride * h.scale + xs.len + txt.len + bs.len + p0
  }} else {{
    h.bias + h.stride + xs.len + bs.len + p1
  }};
  a + c + h.stride + xs.len + txt.len + bs.len
}}
main() -> int {{
  h: Header = {{ .stride = {s}; .bias = {b}; .scale = 2; }};
  dup_reads(h, ({s}, {b}), [10, 20, 30, 40], "zedpl_cse", Bytes(1, 2, 3, 4, 5), {flag})
}}
"#
        )
    } else {
        format!(
            r#"
type Header = {{ stride: int, bias: int, scale: int }};
hoist_loop(h: Header, xs: [int], bs: Bytes, n: int) -> int {{
  loop i {{
    initial .acc = 0;
    while i < n;
    acc' = acc + h.stride * h.scale + h.bias + xs.len + bs.len + i;
  }}.acc
}}
main() -> int {{
  h: Header = {{ .stride = {s}; .bias = {b}; .scale = 3; }};
  hoist_loop(h, [1, 2, 3, 4, 5], Bytes(9, 8, 7), {iters})
}}
"#
        )
    }
}

/// Family 5 (`#162`): Dominator-scoped `RecordGet`/`TupleGet`/`ArrayLen`/`StrLen`/`BytesLen`
/// CSE, `Theta` loop hoisting, mutation invalidation, and `@cryptosafe` isolation.
pub fn gen_f5_cse_record_len(idx: usize, rng: &mut Rng) -> String {
    let variant = idx % 4;
    let s = 2 + rng.range(11);
    let b = 3 + rng.range(13);
    let iters = 8 + rng.range(12);
    if variant < 2 {
        return gen_f5_cse_dom_and_hoist(variant, idx, s, b, iters);
    }
    if variant == 2 {
        format!(
            r#"
type BoxRec = {{ v: int, tag: int }};
mut_barrier(n: int) -> int {{
  res = loop i {{
    initial .r: BoxRec = {{ .v = {s}; .tag = 1; }};
    initial .xs: [int] = [{b}];
    initial .acc = 0;
    while i < n;
    l0 = xs.len;
    v0 = r.v;
    xs' = xs.push(v0 + i);
    r' = {{ .v = v0 + l0; .tag = r.tag + 1; }};
    acc' = acc + l0 + v0 + r'.v + xs'.len;
  }};
  res.acc + res.r.tag + res.xs.len
}}
main() -> int = mut_barrier({iters});
"#
        )
    } else {
        format!(
            r#"
type KeyHdr = {{ a: int, b: int }};
@cryptosafe
cs_reads(k: KeyHdr, bs: Bytes, xs: [int]) -> int {{
  k.a + k.a + k.b + bs.len + bs.len + xs.len + xs.len
}}
main() -> int {{
  k: KeyHdr = {{ .a = {s}; .b = {b}; }};
  cs_reads(k, Bytes(1, 2, 3, 4), [7, 8, 9])
}}
"#
        )
    }
}

/// Family 6 (`#163`): SIMD remainder lengths `0..=17` (plus `23`, `35`), negative values,
/// `-0.0`/`+0.0`, and NaN float injection across dot/sum/xor reductions.
pub fn gen_f6_simd_remainders(idx: usize, rng: &mut Rng) -> String {
    let n = if idx <= 17 {
        idx
    } else if idx == 18 {
        23
    } else {
        35
    };
    let s1 = 1 + rng.range(19);
    let s2 = 3 + rng.range(23);
    let nan_stmt = if idx == 5 || idx == 11 || idx == 17 {
        "fx = fx0.set(fx0.len - 1, 0.0 / 0.0) else #outOfBounds -> fx0;"
    } else {
        "fx = fx0;"
    };
    let sign_expr = if idx % 3 == 0 { "-0.0" } else { "0.0" };
    format!(
        r#"
mk_f(n: int, s: int) -> [f64] = loop i {{
  initial out: [f64] = [];
  while i < n;
  v = f64(((i * 13 + s) mod 41) - 20) * 0.25;
  out' = out.push(v);
  out'
}};
mk_i(n: int, s: int) -> [int] = loop i {{
  initial out: [int] = [];
  while i < n;
  out' = out.push(((i * 29 + s) mod 251) - 125);
  out'
}};
dot_f(xs: [f64], ys: [f64]) -> f64 = loop i {{
  initial acc = {sign_expr};
  while i < xs.len;
  acc' = acc + (xs[i] else #_ -> 0.0) * (ys[i] else #_ -> 0.0);
  acc'
}};
sum_f(xs: [f64]) -> f64 = loop i {{
  initial acc = {sign_expr};
  while i < xs.len;
  acc' = acc + (xs[i] else #_ -> 0.0);
  acc'
}};
sum_i(xs: [int]) -> int = loop i {{
  initial acc = 0;
  while i < xs.len;
  acc' = acc + (xs[i] else #_ -> 0);
  acc'
}};
xor_i(xs: [int]) -> int = loop i {{
  initial acc = 0;
  while i < xs.len;
  acc' = bitXor(acc, xs[i] else #_ -> 0);
  acc'
}};
main() -> int {{
  fx0 = mk_f({n}, {s1});
  {nan_stmt}
  fy = mk_f({n}, {s2});
  ix = mk_i({n}, {s1});
  d = dot_f(fx, fy);
  sf = sum_f(fx);
  f_tag = if d != d || sf != sf {{ 777 }} else {{ if d + sf >= 0.0 {{ 1 }} else {{ 2 }} }};
  sum_i(ix) + xor_i(ix) + f_tag * 1000
}}
"#
    )
}

fn gen_f7_signed_zero_and_ident(variant: usize, n: usize, k: usize) -> String {
    if variant == 0 {
        format!(
            r#"
signed_zero_pos(n: int) -> f64 = loop i {{
  initial acc = -0.0;
  while i < n;
  acc' = (acc + 0.0) * 1.0;
  acc'
}};
signed_zero_neg(n: int) -> f64 = loop i {{
  initial acc = -0.0;
  while i < n;
  acc' = (acc + (-0.0)) * 1.0;
  acc'
}};
main() -> int {{
  zp = signed_zero_pos({n});
  zn = signed_zero_neg({n});
  ok_p = if (1.0 / zp) > 0.0 {{ 10 }} else {{ -10 }};
  ok_n = if (1.0 / zn) < 0.0 {{ 20 }} else {{ -20 }};
  ok_p + ok_n + {k}
}}
"#
        )
    } else {
        format!(
            r#"
mk(n: int) -> [int] = loop i {{
  initial out: [int] = [];
  while i < n;
  out' = out.push(((i * 31 + {k}) mod 307) - 150);
  out'
}};
tight(tbl: [int]) -> int = loop i {{
  initial acc = 0;
  while i < tbl.len;
  x = tbl[i] else #_ -> 0;
  y = if x >= 0 {{ x }} else {{ x }};
  z = bitXor(bitOr((y + 0) * 1, 0), 0);
  acc' = acc + z + (tbl.len - tbl.len);
  acc'
}};
main() -> int = tight(mk({n}));
"#
        )
    }
}

/// Family 7 (`#164`): Post-lowering CLIF peephole signed-zero rules (`-0.0 + 0.0` vs `-0.0 + -0.0`)
/// and load/store barrier preservation under interleaved array mutations.
pub fn gen_f7_clif_peephole(idx: usize, rng: &mut Rng) -> String {
    let variant = idx % 4;
    let n = 8 + rng.range(24);
    let k = 1 + rng.range(15);
    if variant < 2 {
        return gen_f7_signed_zero_and_ident(variant, n, k);
    }
    if variant == 2 {
        format!(
            r#"
store_barrier(n: int) -> int {{
  res = loop i {{
    initial .arr: [int] = [1, 2, 3, 4];
    initial .acc = 0;
    while i < n;
    slot = i mod 4;
    before = arr[slot] else #outOfBounds -> -1;
    arr' = arr.set(slot, before + i + {k}) else #outOfBounds -> arr;
    after = arr'[slot] else #outOfBounds -> -2;
    acc' = acc + (after - before);
  }};
  res.acc + (res.arr[0] else #outOfBounds -> 0)
}}
main() -> int = store_barrier({n});
"#
        )
    } else {
        format!(
            r#"
mk(n: int) -> [int] = loop i {{
  initial out: [int] = [];
  while i < n;
  v = bitXor((i + 0) * 1, 0) + {k};
  out' = out.push(v);
  out'
}};
probe(tbl: [int]) -> int {{
  a = tbl[0] else #_ -> 0;
  b = tbl[tbl.len - 1] else #_ -> 0;
  bitXor(a + 0, b * 1)
}}
main() -> int = probe(mk({n}));
"#
        )
    }
}

fn gen_f8_records(variant: usize, idx: usize, a0: usize, b0: usize, iters: usize) -> String {
    if variant == 0 {
        format!(
            r#"
type Pair = {{ x: int, y: int, z: int }};
step_unique(p: Pair, k: int) -> Pair {{
  if (k mod 2) == 0 {{
    {{ .x = p.x + k; .y = p.y - 1; .z = p.z + 2; }}
  }} else {{
    {{ .x = p.x - 1; .y = p.y + k; .z = p.z + 3; }}
  }}
}}
main() -> int {{
  out = loop i {{
    initial .p: Pair = {{ .x = {a0}; .y = {b0}; .z = 5; }};
    while i < {iters};
    p' = step_unique(p, i);
  }}.p;
  out.x + out.y * 2 + out.z * 3
}}
"#
        )
    } else {
        let cond = if idx % 8 == 1 { "true" } else { "false" };
        format!(
            r#"
type Node = {{ a: int, b: int, c: int }};
update_node(n: Node, flg: bool) -> Node {{
  if flg {{
    {{ .a = n.a + 100; .b = n.b + 200; .c = n.c + 300; }}
  }} else {{
    {{ .a = n.a - 10; .b = n.b - 20; .c = n.c - 30; }}
  }}
}}
main() -> int {{
  orig: Node = {{ .a = {a0}; .b = {b0}; .c = 7; }};
  alias = orig;
  updated = update_node(orig, {cond});
  ok = (alias.a == {a0}) && (alias.b == {b0}) && (alias.c == 7);
  if ok {{ updated.a + updated.b + updated.c + alias.a }} else {{ -9999 }}
}}
"#
        )
    }
}

/// Family 8 (`#166`): Pure-`Gamma` Perceus reuse on BOTH unique (`RC == 1`) and
/// shared/aliased (`RC >= 2`) records, tuples, and arrays.
pub fn gen_f8_gamma_perceus(idx: usize, rng: &mut Rng) -> String {
    let variant = idx % 4;
    let a0 = 1 + rng.range(19);
    let b0 = 2 + rng.range(23);
    let iters = 8 + rng.range(14);
    if variant < 2 {
        return gen_f8_records(variant, idx, a0, b0, iters);
    }
    if variant == 2 {
        format!(
            r#"
step_tup(t: (int, int, int), k: int) -> (int, int, int) {{
  (x, y, z) = t;
  if (k mod 3) == 0 {{
    (x + k, y + 1, z - 1)
  }} else {{
    (x - 1, y + k, z + 2)
  }}
}}
main() -> int {{
  base: (int, int, int) = ({a0}, {b0}, 9);
  shared_res = step_tup(base, 3);
  (bx, by, bz) = base;
  (sx, sy, sz) = shared_res;
  uniq_res = loop i {{
    initial .t: (int, int, int) = ({a0}, {b0}, 1);
    while i < {iters};
    t' = step_tup(t, i);
  }}.t;
  (ux, uy, uz) = uniq_res;
  if bx == {a0} && by == {b0} && bz == 9 {{
    sx + sy + sz + ux + uy + uz
  }} else {{
    -8888
  }}
}}
"#
        )
    } else {
        format!(
            r#"
flip_arr(xs: [int], flg: bool) -> [int] {{
  if flg {{
    xs.set(0, 999) else #outOfBounds -> xs
  }} else {{
    xs.set(1, 888) else #outOfBounds -> xs
  }}
}}
main() -> int {{
  orig = [{a0}, {b0}, 3, 4];
  alias = orig;
  m1 = flip_arr(orig, true);
  m2 = flip_arr(orig, false);
  uniq = loop i {{
    initial .u: [int] = [{a0}, {b0}, 5, 6];
    while i < {iters};
    u' = if (i mod 2) == 0 {{
      u.set(0, (u[0] else #_ -> 0) + i) else #_ -> u
    }} else {{
      u.set(1, (u[1] else #_ -> 0) + i) else #_ -> u
    }};
  }}.u;
  ok = (alias[0] else #_ -> -1) == {a0} && (alias[1] else #_ -> -1) == {b0};
  if ok {{
    (m1[0] else #_ -> 0) + (m2[1] else #_ -> 0)
      + (uniq[0] else #_ -> 0) + (uniq[1] else #_ -> 0)
  }} else {{
    -7777
  }}
}}
"#
        )
    }
}
