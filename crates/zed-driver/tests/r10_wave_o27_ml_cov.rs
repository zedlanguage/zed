//! Wave O27 ML compiler-pushdown coverage suite across all 12 `MlKernel` variants.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AotConfig, JitConfig, JitModule, OptLevel, emit_module_object};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{CompileConfig, compile_source_with_mode};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

const ML_COV_SRC: &str = r#"
struct Q4M { rows: int, cols: int, scales: [f64], qs: [int] }
struct Q8V { scales: [f64], qs: [int] }
struct OptP { w: [f64], m: [f64], v: [f64] }
struct KvC { k: [f64], v: [f64] }
local gf(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
gf_pub(xs: [f64], i: int) -> f64 = xs[i] else #outOfBounds -> 0.0;
local gi(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> 0;
local pow_i_f(b: f64, e: int) -> f64 = loop k {
  initial .p = 1.0;
  while k < e;
  p' = p * b;
}.p;
trunc_a(x: f64) -> int {
  neg = x < 0.0;
  mag = if neg then 0.0 - x else x;
  top = loop step {
    initial .p = 1.0;
    initial .k = 0;
    initial .b = 1;
    while step < 53 && p * 2.0 <= mag;
    p' = p * 2.0;
    k' = k + 1;
    b' = b * 2;
  };
  res = loop step {
    initial rem = mag;
    initial p = top.p;
    initial .acc = 0;
    initial bit = top.b;
    while step <= top.k;
    take = rem >= p;
    rem' = if take then rem - p else rem;
    acc' = if take then acc + bit else acc;
    p' = p * 0.5;
    bit' = bit div 2;
  }.acc;
  if neg then 0 - res else res
}
pow2_a(k: int) -> f64 {
  neg = k < 0;
  n = if neg then 0 - k else k;
  base = if neg then 0.5 else 2.0;
  loop step {
    initial .acc = 1.0;
    initial b = base;
    initial e = n;
    while step < 64 && e > 0;
    acc' = if bitAnd(e, 1) == 1 then acc * b else acc;
    b' = b * b;
    e' = shr(e, 1);
  }.acc
}
exp_a(x: f64) -> f64 {
  cx = if x < -700.0 then -700.0 else if x > 700.0 then 700.0 else x;
  s = cx * 1.4426950408889634;
  k = trunc_a(if s >= 0.0 then s + 0.5 else s - 0.5);
  r = cx - f64(k) * 0.6931471805599453;
  p = 1.0 + r * (1.0 + r * (0.5 + r * (1.0 / 6.0 + r * (1.0 / 24.0 + r * (1.0 / 120.0 + r * (1.0 / 720.0 + r * (1.0 / 5040.0 + r * (1.0 / 40320.0 + r * (1.0 / 362880.0 + r / 3628800.0)))))))));
  p * pow2_a(k)
}
gemv_q4_commuted(w: Q4M, x: Q8V) -> [f64] {
  nb = w.cols div 10;
  loop r {
    initial .out: [f64] = [];
    while r < w.rows;
    s = loop b {
      initial .acc = 0.0;
      while b < nb;
      dw = gf(w.scales, r * nb + b);
      dx = gf(x.scales, b);
      qb = (r * nb + b) * 5;
      xb = b * 10;
      isum = loop j {
        initial .tot = 0;
        while j < 5;
        byte = gi(w.qs, qb + j);
        lo = bitAnd(15, byte) - 8;
        hi = bitAnd(15, shr(byte, 4)) - 8;
        tot' = tot + lo * gi(x.qs, xb + j * 2) + hi * gi(x.qs, xb + j * 2 + 1);
      }.tot;
      acc' = acc + dw * dx * f64(isum);
    }.acc;
    out' = out.push(s);
  }.out
}
gemv_q4_pow2(w: Q4M, x: Q8V) -> [f64] {
  nb = shr(w.cols, 3);
  loop r {
    initial .out: [f64] = [];
    while r < w.rows;
    s = loop b {
      initial .acc = 0.0;
      while b < nb;
      dx = gf(x.scales, b);
      dw = gf(w.scales, r * nb + b);
      qb = (r * nb + b) * 4;
      xb = b * 8;
      isum = loop j {
        initial .tot = 0;
        while j < 4;
        byte = gi(w.qs, qb + j);
        hi = bitAnd(shr(byte, 4), 15) - 8;
        lo = bitAnd(byte, 15) - 8;
        tot' = tot + gi(x.qs, xb + j * 2 + 1) * hi + gi(x.qs, xb + j * 2) * lo;
      }.tot;
      acc' = acc + f64(isum) * (dx * dw);
    }.acc;
    out' = out.push(s);
  }.out
}
rms_norm_k(x: [f64], w: [f64]) -> [f64] {
  n = x.len();
  ss = loop i {
    initial .acc = 0.0;
    while i < n;
    v = gf_pub(x, i);
    acc' = acc + v * v;
  }.acc;
  inv = 1.0 / sqrt(ss / f64(n) + 1.0e-5);
  loop i {
    initial .out: [f64] = [];
    while i < n;
    out' = out.push(gf(x, i) * inv * gf(w, i));
  }.out
}
lin_fwd_p(x: [f64], w: [f64], b: [f64], rows: int, in_d: int[1..], out_d: int[1..]) -> [f64] = loop idx {
  initial .out: [f64] = [];
  while idx < rows * out_d;
  bi = idx div out_d;
  o = idx mod out_d;
  acc = loop k {
    initial .s = gf(b, o);
    while k < in_d;
    s' = s + gf(x, bi * in_d + k) * gf(w, o * in_d + k);
  }.s;
  out' = out.push(acc);
}.out;
lin_fwd_pow2(x: [f64], w: [f64], b: [f64]) -> [f64] = loop idx {
  initial .out: [f64] = [];
  while idx < 16;
  bi = shr(idx, 3);
  o = bitAnd(idx, 7);
  acc = loop k {
    initial .s = gf(b, o);
    while k < 4;
    s' = s + gf(x, k + shl(bi, 2)) * gf(w, k + shl(o, 2));
  }.s;
  out' = out.push(acc);
}.out;
lin_dw_p(x: [f64], dy: [f64], rows: int, in_d: int[1..], out_d: int[1..]) -> [f64] = loop idx {
  initial .out: [f64] = [];
  while idx < out_d * in_d;
  o = idx div in_d;
  k = idx mod in_d;
  acc = loop bi {
    initial .s = 0.0;
    while bi < rows;
    s' = s + gf(dy, bi * out_d + o) * gf(x, bi * in_d + k);
  }.s;
  out' = out.push(acc);
}.out;
lin_dw_pow2(x: [f64], dy: [f64]) -> [f64] = loop idx {
  initial .out: [f64] = [];
  while idx < 32;
  o = idx div 4;
  k = idx mod 4;
  acc = loop bi {
    initial .s = 0.0;
    while bi < 2;
    s' = s + gf(dy, bi * 8 + o) * gf(x, bi * 4 + k);
  }.s;
  out' = out.push(acc);
}.out;
lin_dx_p(dy: [f64], w: [f64], rows: int, in_d: int[1..], out_d: int[1..]) -> [f64] = loop idx {
  initial .out: [f64] = [];
  while idx < rows * in_d;
  bi = idx div in_d;
  k = idx mod in_d;
  acc = loop o {
    initial .s = 0.0;
    while o < out_d;
    s' = s + gf(dy, bi * out_d + o) * gf(w, o * in_d + k);
  }.s;
  out' = out.push(acc);
}.out;
lin_dx_pow2(dy: [f64], w: [f64]) -> [f64] = loop idx {
  initial .out: [f64] = [];
  while idx < 8;
  bi = idx div 4;
  k = idx mod 4;
  acc = loop o {
    initial .s = 0.0;
    while o < 8;
    s' = s + gf(dy, bi * 8 + o) * gf(w, o * 4 + k);
  }.s;
  out' = out.push(acc);
}.out;
lin_db_p(dy: [f64], rows: int, out_d: int) -> [f64] = loop o {
  initial .out: [f64] = [];
  while o < out_d;
  acc = loop bi {
    initial .s = 0.0;
    while bi < rows;
    s' = s + gf(dy, bi * out_d + o);
  }.s;
  out' = out.push(acc);
}.out;
lin_db_pow2(dy: [f64]) -> [f64] = loop o {
  initial .out: [f64] = [];
  while o < 8;
  acc = loop bi {
    initial .s = 0.0;
    while bi < 2;
    s' = s + gf(dy, bi * 8 + o);
  }.s;
  out' = out.push(acc);
}.out;
local fd_fn(x: f64, a: f64, b: f64) -> f64 = -x * a + b;
h_inner(z: f64) -> f64 = (z - 0.5) / 2.0;
h_outer(z: f64) -> f64 = -h_inner(z) + 1.0;
elem_fd_map(xs: [f64], a: f64, b: f64) -> [f64] = loop i {
  initial .out: [f64] = [];
  while i < xs.len();
  v = gf(xs, i);
  out' = out.push((fd_fn(v + 1.0e-5, a, b) - fd_fn(v - 1.0e-5, a, b)) / 2.0e-5);
}.out;
elem_unary_map(xs: [f64]) -> [f64] = loop i {
  initial .out: [f64] = [];
  while i < xs.len();
  v = gf(xs, i);
  out' = out.push(h_outer(-v) - v / 3.0);
}.out;
attn_f4(q: [f64], kv: KvC, win_len: int) -> [f64] {
  scale = 1.0 / sqrt(f64(4));
  loop h {
    initial .out: [f64] = [];
    while h < 2;
    ho = h * 4;
    sc_lp = loop t {
      initial .sc: [f64] = [];
      initial .mx = -1.0e30;
      while t < win_len;
      ko = t * 8 + ho;
      dot = loop d {
        initial .s = 0.0;
        while d < 4;
        s' = s + gf(q, ho + d) * gf(kv.k, ko + d);
      }.s * scale;
      sc' = sc.push(dot);
      mx' = if dot > mx then dot else mx;
    };
    ex_lp = loop t {
      initial .ex: [f64] = [];
      initial .esum = 0.0;
      while t < win_len;
      e = exp_a(gf(sc_lp.sc, t) - sc_lp.mx);
      ex' = ex.push(e);
      esum' = esum + e;
    };
    inv_es = 1.0 / ex_lp.esum;
    out' = loop d {
      initial .acc = out;
      while d < 4;
      val = loop t {
        initial .s = 0.0;
        while t < win_len;
        s' = s + gf(ex_lp.ex, t) * inv_es * gf(kv.v, t * 8 + ho + d);
      }.s;
      acc' = acc.push(val);
    }.acc;
  }.out
}
attn_f3(q: [f64], kv: KvC, win_len: int) -> [f64] {
  scale = 1.0 / sqrt(f64(3));
  loop h {
    initial .out: [f64] = [];
    while h < 2;
    ho = h * 3;
    sc_lp = loop t {
      initial .sc: [f64] = [];
      initial .mx = -1.0e30;
      while t < win_len;
      ko = t * 6 + ho;
      dot = loop d {
        initial .s = 0.0;
        while d < 3;
        s' = s + gf(q, ho + d) * gf(kv.k, ko + d);
      }.s * scale;
      sc' = sc.push(dot);
      mx' = if dot > mx then dot else mx;
    };
    ex_lp = loop t {
      initial .ex: [f64] = [];
      initial .esum = 0.0;
      while t < win_len;
      e = exp_a(gf(sc_lp.sc, t) - sc_lp.mx);
      ex' = ex.push(e);
      esum' = esum + e;
    };
    inv_es = 1.0 / ex_lp.esum;
    out' = loop d {
      initial .acc = out;
      while d < 3;
      val = loop t {
        initial .s = 0.0;
        while t < win_len;
        s' = s + gf(ex_lp.ex, t) * inv_es * gf(kv.v, t * 6 + ho + d);
      }.s;
      acc' = acc.push(val);
    }.acc;
  }.out
}
adamw_odd(po: OptP, grad: [f64], step: int) -> OptP {
  bc1 = 1.0 - pow_i_f(0.9, step);
  bc2 = 1.0 - pow_i_f(0.999, step);
  n = po.w.len();
  r = loop i {
    initial .nw: [f64] = [];
    initial .nm: [f64] = [];
    initial .nv: [f64] = [];
    while i < n;
    g = gf(grad, i);
    mi = 0.9 * gf(po.m, i) + 0.1 * g;
    vi = 0.999 * gf(po.v, i) + 0.001 * g * g;
    wi = gf(po.w, i) * (1.0 - (0.002 / 2.0) * (0.005 + 0.005)) - 0.001 * (mi / bc1) / (sqrt(vi / bc2) + 1.0e-8);
    nw' = nw.push(wi);
    nm' = nm.push(mi);
    nv' = nv.push(vi);
  };
  OptP(w: r.nw, m: r.nm, v: r.nv)
}
pot_f(z: f64) -> f64 = -(z * z) + z / 2.0;
local grad_fd(f: f64 -> f64, x: f64, eps: f64) -> f64 = (f(x + eps) - f(x - eps)) / (2.0 * eps);
elem_ho_fd(xs: [f64]) -> [f64] = loop i {
  initial .out: [f64] = [];
  while i < xs.len();
  out' = out.push(grad_fd(pot_f, gf(xs, i), 1.0e-5));
}.out;
local neg_indirect_map(xs: [f64], f: f64 -> f64) -> [f64] = loop i {
  initial .out: [f64] = [];
  while i < xs.len();
  out' = out.push(f(gf(xs, i)));
}.out;
neg_nonempty_push(xs: [f64]) -> [f64] = loop i {
  initial .out: [f64] = [0.0];
  while i < xs.len();
  out' = out.push(gf(xs, i) + 1.0);
}.out;
neg_gt_loop(xs: [f64]) -> [f64] = loop i {
  initial .out: [f64] = [];
  while xs.len() > i;
  out' = out.push(gf(xs, i) * 2.0);
}.out;
neg_mha_few(q: [f64], kv: KvC, win_len: int) -> [f64] {
  scale = 1.0 / sqrt(4.0);
  loop h {
    initial .out: [f64] = [];
    while h < 2;
    out' = out.push(gf(q, h) * scale + gf(kv.k, win_len));
  }.out
}
not_a_kernel(a: int, b: int, c: int, d: int) -> int = a + b + c + d;
local fill_f(n: int, v: f64) -> [f64] = loop i { initial .o: [f64] = []; while i < n; o' = o.push(v); }.o;
main() -> int {
  w3 = Q4M(rows: 3, cols: 10, scales: [0.5, 0.25, 0.75], qs: [137, 153, 121, 136, 140, 120, 130, 145, 110, 150, 125, 135, 142, 118, 128]);
  x10 = Q8V(scales: [0.25], qs: [1, -2, 3, -4, 5, -6, 7, -8, 9, -1]);
  w2 = Q4M(rows: 2, cols: 8, scales: [0.5, 0.25], qs: [137, 153, 121, 136, 140, 120, 130, 145]);
  x8 = Q8V(scales: [0.25], qs: [1, -2, 3, -4, 5, -6, 7, -8]);
  q4a = gemv_q4_commuted(w3, x10);
  q4b = gemv_q4_pow2(w2, x8);
  rn = rms_norm_k(fill_f(5, 0.5), fill_f(5, 1.25));
  x15 = fill_f(15, 0.5);
  w45 = fill_f(45, 0.25);
  b9 = fill_f(9, 0.1);
  y_p = lin_fwd_p(x15, w45, b9, 3, 5, 9);
  y_2 = lin_fwd_pow2(fill_f(8, 0.5), fill_f(32, 0.25), fill_f(8, 0.1));
  dw_p = lin_dw_p(x15, y_p, 3, 5, 9);
  dw_2 = lin_dw_pow2(fill_f(8, 0.5), y_2);
  dx_p = lin_dx_p(y_p, w45, 3, 5, 9);
  dx_2 = lin_dx_pow2(y_2, fill_f(32, 0.25));
  db_p = lin_db_p(y_p, 3, 9);
  db_2 = lin_db_pow2(y_2);
  em = elem_fd_map(y_p, 2.0, 0.5);
  eu = elem_unary_map(y_p);
  eho = elem_ho_fd(y_p);
  at4 = attn_f4(fill_f(8, 0.25), KvC(k: fill_f(16, 0.2), v: fill_f(16, 0.3)), 2);
  at3 = attn_f3(fill_f(6, 0.25), KvC(k: fill_f(12, 0.2), v: fill_f(12, 0.3)), 2);
  ad = adamw_odd(OptP(w: fill_f(5, 1.0), m: fill_f(5, 0.0), v: fill_f(5, 0.0)), fill_f(5, 0.2), 2);
  e_edge = exp_a(-800.0) + exp_a(0.25) + (if exp_a(800.0) > 1.0e100 then 1.0 else 0.0);
  t_edge = f64(trunc_a(-3.9) + (if trunc_a(1.0e14) > 0 then 1 else 2)) + pow2_a(-2000) + (if pow2_a(2000) > 1.0e100 then 1.0 else 0.0) + f64(not_a_kernel(1, 2, 3, 4));
  ni = neg_indirect_map(y_p, pot_f); nne = neg_nonempty_push(y_p); ngt = neg_gt_loop(y_p); nmf = neg_mha_few(fill_f(8, 0.25), KvC(k: fill_f(16, 0.2), v: fill_f(16, 0.3)), 2);
  acc = gf(q4a, 0) + gf(q4b, 0) + gf(rn, 0) + gf(y_p, 0) + gf(y_2, 0) + gf(dw_p, 0) + gf(dw_2, 0) + gf(dx_p, 0) + gf(dx_2, 0) + gf(db_p, 0) + gf(db_2, 0) + gf(em, 0) + gf(eu, 0) + gf(eho, 0) + gf(at4, 0) + gf(at3, 0) + gf(ad.w, 0) + gf(ni, 0) + gf(nne, 0) + gf(ngt, 0) + gf(nmf, 0) + e_edge + t_edge;
  trunc_a(acc * 100.0)
}
"#;

#[test]
fn wave_o27_ml_cov_all_kernels_simd_tails_and_edges() -> Result<(), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        "r10_wave_o27_ml_cov.zed",
        ML_COV_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;

    // 1. Pre-PE JIT (exercises Call-based `gf`/`gi` `raw_else_get` + scalar Call substitution).
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let jit_pre = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx_pre = RtContext::new(DEFAULT_STACK_LIMIT);
    let out_pre = jit_pre.call_by_name_owned(main_sym, &mut ctx_pre, &[])?;
    let val_pre = out_pre
        .as_ref(&ctx_pre.heap)?
        .as_word()
        .as_int()
        .ok_or("pre-PE main did not return int")?;
    ctx_pre.heap.release(out_pre)?;
    assert_eq!(ctx_pre.heap.live_objects(), 0, "pre-PE heap leak");

    // 2. Post-PE JIT (exercises strength-reduced shifts/masks & constant-folded bounds).
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit_post = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx_post = RtContext::new(DEFAULT_STACK_LIMIT);
    let out_post = jit_post.call_by_name_owned(main_sym, &mut ctx_post, &[])?;
    let val_post = out_post
        .as_ref(&ctx_post.heap)?
        .as_word()
        .as_int()
        .ok_or("post-PE main did not return int")?;
    ctx_post.heap.release(out_post)?;
    assert_eq!(ctx_post.heap.live_objects(), 0, "post-PE heap leak");

    assert_ne!(val_pre, 0);
    assert_eq!(val_pre, val_post, "Pre-PE and Post-PE mismatch");

    // 3. AOT ObjectModule with DWARF enabled (exercises ObjectModule + atoms_data + record_debug).
    let aot_obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            emit_dwarf: true,
            ..AotConfig::default()
        },
    )?;
    assert!(
        !aot_obj.bytes.is_empty(),
        "AOT object bytes must be non-empty"
    );
    Ok(())
}
