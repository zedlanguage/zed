//! Canonical natural-form Zed programs exercising the three pushdown passes.

/// 3-pass softmax attention per query row (scores built by a `for` builder).
pub const ATTN_SRC: &str = r"
/// Attention head.
attend_head(q: [f64], k: [f64], v: [f64], n: int, d: int) -> [[f64]] = for i in 0..<n {
    s = for j in 0..<n {
      loop t {
        initial acc = 0.0;
        while t < d;
        qa = q[i * d + t] else #outOfBounds -> 0.0;
        kb = k[j * d + t] else #outOfBounds -> 0.0;
        acc' = acc + qa * kb;
        acc'
      }
    };
    m = loop j {
      initial mx = -1.0 / 0.0;
      while j < n;
      sj = s[j] else #outOfBounds -> 0.0;
      mx' = if sj > mx then sj else mx;
      mx'
    };
    l = loop j {
      initial acc = 0.0;
      while j < n;
      sj = s[j] else #outOfBounds -> 0.0;
      acc' = acc + exp(sj - m);
      acc'
    };
    for t in 0..<d {
      o = loop j {
        initial acc = 0.0;
        while j < n;
        sj = s[j] else #outOfBounds -> 0.0;
        vjt = v[j * d + t] else #outOfBounds -> 0.0;
        acc' = acc + exp(sj - m) * vjt;
        acc'
      };
      o / l
    }
};

/// Exported `exp` probe so host executors share the program's own `exp`.
exp_probe(x: f64) -> f64 = exp(x);
";

/// Matmul + bias + activation + layer normalization epilogue.
pub const EPI_SRC: &str = r"
/// Smooth activation.
act(x: f64) -> f64 = x / (1.0 + exp(-1.702 * x));

/// Linear + activation + layer norm.
linear_act_norm(w: [f64], b: [f64], x: [f64], rows: int, cols: int) -> [f64] {
  h = for r in 0..<rows {
    z = loop c {
      initial acc = 0.0;
      while c < cols;
      wv = w[r * cols + c] else #outOfBounds -> 0.0;
      xv = x[c] else #outOfBounds -> 0.0;
      acc' = acc + wv * xv;
      acc'
    };
    act(z + (b[r] else #outOfBounds -> 0.0))
  };
  mean = loop j {
    initial acc = 0.0;
    while j < rows;
    hj = h[j] else #outOfBounds -> 0.0;
    acc' = acc + hj;
    acc'
  } / f64(rows);
  var = loop j {
    initial acc = 0.0;
    while j < rows;
    hj = h[j] else #outOfBounds -> 0.0;
    acc' = acc + (hj - mean) * (hj - mean);
    acc'
  } / f64(rows);
  for j in 0..<rows { ((h[j] else #outOfBounds -> 0.0) - mean) / sqrt(var + 0.00001) }
}
";

/// `vmap` over a batch-minor layout.
pub const VMAP_SRC: &str = r"
/// Batched contraction over `x[j * nb + b]`.
vmap_contract(x: [f64], w: [f64], nb: int) -> [f64] = for b in 0..<nb {
  loop j {
    initial acc = 0.0;
    while j < w.len;
    xv = x[j * nb + b] else #outOfBounds -> 0.0;
    wj = w[j] else #outOfBounds -> 0.0;
    acc' = acc + xv * xv * wj;
    acc'
  }
};
";

/// Differentiated state-space scan.
pub const SCAN_SRC: &str = r"
/// Scan recurrence.
ssm_run(h0: f64, n: int) -> f64 = loop k {
  while k < n;
  initial .h = h0;
  h' = 0.9 * h + 0.1 * h * h + 0.05;
}.h;

/// Checkpointed gradient of the scan.
ssm_grad(h0: f64) -> (f64, ()) = grad(ssm_run, h0, 64, checkpoints: 6, steps: 64);
";

/// `vmap` written with an explicit loop builder instead of a range comprehension.
pub const VMAP_LOOP_SRC: &str = r"
/// Batched contraction (loop-builder form).
vmap_loop(x: [f64], w: [f64], nb: int) -> [f64] = loop b {
  initial .out: [f64] = [];
  while b < nb;
  y = loop j {
    initial acc = 0.0;
    while j < w.len;
    xv = x[j * nb + b] else #outOfBounds -> 0.0;
    wj = w[j] else #outOfBounds -> 0.0;
    acc' = acc + xv * xv * wj;
    acc'
  };
  out' = out.push(y);
}.out;

/// Normalization epilogue over a loop-built buffer.
norm_loop(x: [f64], n: int) -> [f64] {
  h = loop r {
    initial .out: [f64] = [];
    while r < n;
    out' = out.push(2.0 * (x[r] else #outOfBounds -> 0.0) + 1.0);
  }.out;
  mean = loop j {
    initial acc = 0.0;
    while j < n;
    hj = h[j] else #outOfBounds -> 0.0;
    acc' = acc + hj;
    acc'
  } / f64(n);
  var = loop j {
    initial acc = 0.0;
    while j < n;
    hj = h[j] else #outOfBounds -> 0.0;
    acc' = acc + (hj - mean) * (hj - mean);
    acc'
  } / f64(n);
  loop j {
    initial .out: [f64] = [];
    while j < n;
    out' = out.push(((h[j] else #outOfBounds -> 0.0) - mean) / sqrt(var + 0.00001));
  }.out
}
";

/// All remaining quantized formats (`i2` dot, `q4_k` two-level gemv, `i8` per-tensor gemm,
/// `fp8_e4m3` / `mxfp4` / `nvfp4` LUT, swapped operand order, and rejected forms).
pub const QUANT_FORMATS_SRC: &str = r"
/// i2 dot product (swapped add/mul/mask order).
i2_dot(w: [int], s: [f64], x: [f64], cols: int) -> f64 = loop i {
  initial acc = 0.0;
  while i < cols;
  b = w[shr(i, 2)] else #outOfBounds -> 0;
  q = bitAnd(3, shr(b, 2 * bitAnd(i, 3))) - 2;
  sc = s[shr(i, 5)] else #outOfBounds -> 0.0;
  xv = x[i] else #outOfBounds -> 0.0;
  acc' = xv * (f64(q) * sc) + acc;
  acc'
};

/// q4_k two-level super-block * sub-block GEMV.
q4k_gemv(w: [int], ds: [f64], ss: [f64], x: [f64], rows: int, cols: int) -> [f64] = for r in 0..<rows {
  wb = r * shr(cols, 1);
  sb = r * shr(cols, 5);
  db = r * shr(cols, 8);
  loop i {
    initial acc = 0.0;
    while i < cols;
    b = w[wb + shr(i, 1)] else #outOfBounds -> 0;
    q = bitAnd(shr(b, 4 * bitAnd(i, 1)), 15) - 8;
    sc = (ds[db + shr(i, 8)] else #outOfBounds -> 0.0) * (ss[sb + shr(i, 5)] else #outOfBounds -> 0.0);
    xv = x[i] else #outOfBounds -> 0.0;
    acc' = acc + sc * f64(q) * xv;
    acc'
  }
};

/// i8 per-tensor GEMM (two enclosing loops).
i8_gemm(w: [int], sc: f64, x: [f64], m: int, n: int, k: int) -> [[f64]] = for r in 0..<m {
  wb = r * k;
  for c in 0..<n {
    xb = c * k;
    loop i {
      initial acc = 0.0;
      while i < k;
      q = w[wb + i] else #outOfBounds -> 0;
      xv = x[xb + i] else #outOfBounds -> 0.0;
      acc' = acc + sc * f64(q) * xv;
      acc'
    }
  }
};

/// FP8 E4M3 LUT dot product.
fp8_dot(w: [int], lut: [f64], s: [f64], x: [f64], cols: int) -> f64 = loop i {
  initial acc = 0.0;
  while i < cols;
  c = bitAnd(w[i] else #outOfBounds -> 0, 255);
  d = lut[c] else #outOfBounds -> 0.0;
  sc = s[shr(i, 5)] else #outOfBounds -> 0.0;
  acc' = acc + sc * d * (x[i] else #outOfBounds -> 0.0);
  acc'
};

/// MXFP4 (block 32) and NVFP4 (block 16) LUT dot products.
mxfp4_dot(w: [int], lut: [f64], s: [f64], x: [f64], cols: int) -> f64 = loop i {
  initial acc = 0.0;
  while i < cols;
  b = w[shr(i, 1)] else #outOfBounds -> 0;
  c = bitAnd(shr(b, 4 * bitAnd(i, 1)), 15);
  d = lut[c] else #outOfBounds -> 0.0;
  sc = s[shr(i, 5)] else #outOfBounds -> 0.0;
  acc' = acc + sc * d * (x[i] else #outOfBounds -> 0.0);
  acc'
};

/// NVFP4 (block 16) LUT dot product.
nvfp4_dot(w: [int], lut: [f64], s: [f64], x: [f64], cols: int) -> f64 = loop i {
  initial acc = 0.0;
  while i < cols;
  b = w[shr(i, 1)] else #outOfBounds -> 0;
  c = bitAnd(shr(b, 4 * bitAnd(i, 1)), 15);
  d = lut[c] else #outOfBounds -> 0.0;
  sc = s[shr(i, 4)] else #outOfBounds -> 0.0;
  acc' = acc + sc * d * (x[i] else #outOfBounds -> 0.0);
  acc'
};

/// Negative controls: non-const mask, direct-index LUT, non-invariant weight/scale, non-shr/non-const scale.
bad_quant(w: [int], lut: [f64], s: [f64], x: [f64], mask: int, sh: int[0..], cols: int) -> f64 {
  a = loop i {
    initial acc = 0.0;
    while i < cols;
    q = bitAnd(w[i] else #outOfBounds -> 0, mask);
    acc' = acc + (s[shr(i, 5)] else #outOfBounds -> 0.0) * f64(q) * (x[i] else #outOfBounds -> 0.0);
    acc'
  };
  b = loop i {
    initial acc = 0.0;
    while i < cols;
    d = lut[i] else #outOfBounds -> 0.0;
    acc' = acc + (s[shr(i, 5)] else #outOfBounds -> 0.0) * d * (x[i] else #outOfBounds -> 0.0);
    acc'
  };
  c = loop i {
    initial acc = 0.0;
    while i < cols;
    loc = [i, i + 1];
    q = loc[i] else #outOfBounds -> 0;
    acc' = acc + (s[shr(i, 5)] else #outOfBounds -> 0.0) * f64(q) * (x[i] else #outOfBounds -> 0.0);
    acc'
  };
  d = loop i {
    initial acc = 0.0;
    while i < cols;
    q = w[i] else #outOfBounds -> 0;
    sc = (s[i] else #outOfBounds -> 0.0) + 1.0;
    acc' = acc + sc * f64(q) * (x[i] else #outOfBounds -> 0.0);
    acc'
  };
  e = loop i {
    initial acc = 0.0;
    while i < cols;
    q = w[i] else #outOfBounds -> 0;
    sc = s[shr(i, sh)] else #outOfBounds -> 0.0;
    acc' = acc + sc * f64(q) * (x[i] else #outOfBounds -> 0.0);
    acc'
  };
  f = loop i {
    initial acc = 0.0;
    while i < cols;
    q = w[i] else #outOfBounds -> 0;
    ls = [f64(i), 1.0];
    sc = ls[shr(i, 5)] else #outOfBounds -> 0.0;
    acc' = acc + sc * f64(q) * (x[i] else #outOfBounds -> 0.0);
    acc'
  };
  a + b + c + d + e + f
}
";

/// Independent reductions, direct-call `fam` producer, non-builder helper, and non-max `Gamma`.
pub const REDUCE_EXTRA_SRC: &str = r"
/// Direct-call element-wise producer.
make_scores(x: [f64], n: int) -> [f64] = for i in 0..<n { (x[i] else #outOfBounds -> 0.0) * 2.0 };

/// Direct-call non-loop helper.
pass_through(x: [f64]) -> [f64] = x;

/// Independent pair over an opaque input plus dependent chains over direct-call helpers.
reduce_variants(x: [f64], n: int, flag: bool) -> (f64, f64, f64, f64) {
  s1 = loop i {
    initial acc = 0.0;
    while i < n;
    acc' = acc + (x[i] else #outOfBounds -> 0.0);
    acc'
  };
  s2 = loop i {
    initial acc = 0.0;
    while i < n;
    v = x[i] else #outOfBounds -> 0.0;
    acc' = acc + v * v;
    acc'
  };
  buf = make_scores(x, n);
  g = loop i {
    initial acc = 0.0;
    while i < n;
    v = buf[i] else #outOfBounds -> 0.0;
    acc' = if flag then acc else acc + v;
    acc'
  };
  g2 = loop i {
    initial acc = 0.0;
    while i < n;
    v = buf[i] else #outOfBounds -> 0.0;
    acc' = acc + (v - g);
    acc'
  };
  pt = pass_through(x);
  p1 = loop i {
    initial acc = 0.0;
    while i < n;
    acc' = acc + (pt[i] else #outOfBounds -> 0.0);
    acc'
  };
  p2 = loop i {
    initial acc = 0.0;
    while i < n;
    acc' = acc + (pt[i] else #outOfBounds -> 0.0) - p1;
    acc'
  };
  (s1, s2, g2, p2)
}
";

/// Stride variations (`KeepContiguous`, `Shl`, const `Mul`, invariant `Mul` left, offset, rejected)
/// and AD scan variations (`jvp`, non-loop primal, static trip count `< CONST`).
pub const VMAP_EXTRA_SRC: &str = r"
/// Row-major (`KeepContiguous`), `Shl`, const `Mul` both orders, invariant `Mul` left + offset, rejected.
stride_cases(x: [f64], nb: int, d: int, off: int, sh: int[0..]) -> ([f64], [f64], [f64], [f64], [f64], [f64], [f64], f64) {
  keep = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[b * d + j] else #outOfBounds -> 0.0); acc' }
  };
  shl_l = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[shl(j, 2) + b] else #outOfBounds -> 0.0); acc' }
  };
  cmul_r = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[j * 4 + b] else #outOfBounds -> 0.0); acc' }
  };
  cmul_l = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[4 * j + b] else #outOfBounds -> 0.0); acc' }
  };
  inv_l = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[off + nb * j + b] else #outOfBounds -> 0.0); acc' }
  };
  non_unit = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[b * 2 + j * 4] else #outOfBounds -> 0.0); acc' }
  };
  nonlin = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[b * j] else #outOfBounds -> 0.0); acc' }
  };
  bad_sub = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[b + (j - 1)] else #outOfBounds -> 0.0); acc' }
  };
  bad_shl = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[shl(j, sh) + b] else #outOfBounds -> 0.0); acc' }
  };
  bad_shl2 = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[shl(j, 70) + b] else #outOfBounds -> 0.0); acc' }
  };
  bad_shl3 = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[shl(b * j, 2) + b] else #outOfBounds -> 0.0); acc' }
  };
  bad_mul = for b in 0..<nb {
    loop j { initial acc = 0.0; while j < d; acc' = acc + (x[(b * j) * 4 + b] else #outOfBounds -> 0.0); acc' }
  };
  outer_red = loop b {
    initial acc = 0.0;
    while b < nb;
    inner = loop j { initial s = 0.0; while j < d; s' = s + (x[j * nb + b] else #outOfBounds -> 0.0); s' };
    acc' = acc + inner + (bad_sub[b] else #outOfBounds -> 0.0) + (bad_shl[b] else #outOfBounds -> 0.0)
      + (bad_shl2[b] else #outOfBounds -> 0.0) + (bad_shl3[b] else #outOfBounds -> 0.0)
      + (bad_mul[b] else #outOfBounds -> 0.0);
    acc'
  };
  (keep, shl_l, cmul_r, cmul_l, inv_l, non_unit, nonlin, outer_red)
}

/// Deep (>8) affine nesting rejected cleanly.
deep_stride(x: [f64], nb: int, d: int) -> [f64] = for b in 0..<nb {
  loop j {
    initial acc = 0.0;
    while j < d;
    idx = (((((((((j + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + b;
    acc' = acc + (x[idx] else #outOfBounds -> 0.0);
    acc'
  }
};
";

/// AD scan variations: static trip count (`k < 32`), non-loop primal, and `jvp` (skipped).
pub const SCAN_EXTRA_SRC: &str = r"
/// Static-trip scan (`k < 32`) without explicit `steps:`.
static_scan(h0: f64) -> f64 = loop k {
  while k < 32;
  initial .h = h0;
  h' = 0.9 * h + 0.1;
}.h;

/// Non-loop primal skipped by scan checkpointing.
no_loop_primal(x: f64) -> f64 = x * x + 1.0;

/// Exercises `grad` (static trip), `grad` (non-loop primal), and `jvp` (skipped).
scan_ad_variants(x: f64) -> (f64, f64, (f64, f64)) = (
  grad(static_scan, x),
  grad(no_loop_primal, x),
  jvp(no_loop_primal, x, 1.0),
);
";
