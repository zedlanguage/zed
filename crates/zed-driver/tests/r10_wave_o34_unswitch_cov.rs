//! Wave O34: 4-way differential parity & coverage for self-tail flat-array
//! loop unswitching (`FlatI64`, `FlatF64`, multi-array `band`, fast/cold/OOB,
//! non-hoisted get/set fallback, stack guard, scalar return), symbolic slack
//! BCE (`i + c < bound`), and fueled tail-borrow lowering.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{FuelLimits, JitConfig, JitModule};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_rt::RtContext;

type TestRes = Result<(), Box<dyn Error>>;

const UNSWITCH_I64_SRC: &str = r#"
local type I = int[0..=10000];
local type N = int[0..=1000];

local step_two(a: [I], b: [I], i: N, n: N) -> ([I], [I]) =
  if i < n {
    bv = b[i] else #outOfBounds -> 5;
    raw = bv + i;
    v: I = if raw <= 10000 then raw else 10000;
    v2: I = if v < 10000 then v + 1 else 10000;
    tmp: [I] = [v, v2];
    tmp2 = tmp.set(i, v) else #outOfBounds -> tmp;
    tv = tmp2[0] else #outOfBounds -> 0;
    raw_u = v + (tv mod 2);
    vu: I = if raw_u <= 10000 then raw_u else 10000;
    a1 = a.set(i, vu) else #outOfBounds -> a;
    b1 = b.set(i, v2) else #outOfBounds -> b;
    ni = i + 1;
    if ni < n { step_two(a1, b1, ni, n) } else { (a1, b1) }
  } else { (a, b) };

local make_arr(a: [I], i: N, n: N, base: I) -> [I] =
  if i < n {
    raw = base + i;
    v: I = if raw <= 10000 then raw else 10000;
    make_arr(a.push(v), i + 1, n, base)
  } else { a };

main() -> int = {
  n: N = 16;
  a0 = make_arr([], 0, n, 0);
  b0 = make_arr([], 0, n, 10);
  (r_fast, _) = step_two(a0, b0, 0, n);
  a1 = make_arr([], 0, n, 0);
  b1 = make_arr([], 0, n, 20);
  (r_shared, _) = step_two(a1, b1, 0, n);
  (r_oob, _) = step_two(make_arr([], 0, 4, 0), make_arr([], 0, 4, 5), 0, n);
  s1 = (r_fast[15] else #outOfBounds -> 0) + (r_shared[3] else #outOfBounds -> 0);
  s2 = (a1[0] else #outOfBounds -> 0) + (r_oob[2] else #outOfBounds -> 0);
  bx: [int] = [1, 2, 3];
  bx1 = bx.set(1, 9) else #outOfBounds -> bx;
  bv = bx1[1] else #outOfBounds -> 0;
  s1 + s2 + bv
};
"#;

const UNSWITCH_F64_SRC: &str = r#"
local type N = int[0..=1000];

local bump_f64(a: [f64], i: N, n: N) -> [f64] =
  if i < n {
    tmp = [1.0, 2.0];
    tv = tmp[0] else #outOfBounds -> 0.0;
    tmp2 = tmp.set(0, tv) else #outOfBounds -> tmp;
    tv2 = tmp2[0] else #outOfBounds -> 0.0;
    v = a[i] else #outOfBounds -> 0.0;
    a1 = a.set(i, v + 0.5 + tv2) else #outOfBounds -> a;
    ni = i + 1;
    if ni < n { bump_f64(a1, ni, n) } else { a1 }
  } else { a };

local make_f64(a: [f64], i: N, n: N) -> [f64] =
  if i < n { make_f64(a.push(1.0), i + 1, n) } else { a };

main() -> int = {
  n: N = 16;
  a0 = make_f64([], 0, n);
  r0 = bump_f64(a0, 0, n);
  a1 = make_f64([], 0, n);
  r1 = bump_f64(a1, 0, n);
  x = (r0[15] else #outOfBounds -> 0.0) + (r1[2] else #outOfBounds -> 0.0)
    + (a1[0] else #outOfBounds -> 0.0);
  if x > 5.9 { 6 } else { 0 }
};
"#;

const SLACK_BCE_SRC: &str = r#"
local type I = int[0..=1000000];
local type N = int[0..=1000];

local slack_walk(a: [I], i: N, j: N, n: N, acc: I) -> I =
  if i + 3 < n {
    if j < n {
      if i + 2 < n {
        v0 = a[i] else #outOfBounds -> 0;
        v1 = a[i + 1] else #outOfBounds -> 0;
        v2 = a[i + 2] else #outOfBounds -> 0;
        v3 = a[i + 3] else #outOfBounds -> 0;
        vj = a[j] else #outOfBounds -> 0;
        s0 = v0 + v3;
        w: I = if s0 <= 1000000 then s0 else 1000000;
        a1 = a.set(i, w) else #outOfBounds -> a;
        s1 = acc + v1 + v2 + vj;
        nacc: I = if s1 <= 1000000 then s1 else 1000000;
        ni = i + 1;
        nj = j + 1;
        if ni < n {
          if nj < n { slack_walk(a1, ni, nj, n, nacc) } else { nacc }
        } else { nacc }
      } else { acc }
    } else { acc }
  } else { acc };

local make_i(a: [I], i: N, n: N) -> [I] =
  if i < n { make_i(a.push(i + 1), i + 1, n) } else { a };

main() -> int = {
  n: N = 16;
  a0 = make_i([], 0, n);
  slack_walk(a0, 0, 0, n, 0)
};
"#;

const FUELED_BORROW_SRC: &str = r#"
local type I = int[0..=10000];
local type N = int[0..=1000];

local sum_a(a: [I], i: N, n: N, acc: int) -> int =
  if i >= n { acc } else {
    sum_b(a, i + 1, n, acc + (a[i] else #outOfBounds -> 0))
  };

local sum_b(a: [I], i: N, n: N, acc: int) -> int =
  if i >= n { acc } else {
    sum_a(a, i + 1, n, acc + (a[i] else #outOfBounds -> 0))
  };

local make_i(a: [I], i: N, n: N) -> [I] =
  if i < n { make_i(a.push(i + 1), i + 1, n) } else { a };

main() -> int = {
  a0 = make_i([], 0, 8);
  sum_a(a0, 0, 8, 0) + (a0[0] else #outOfBounds -> 0)
};
"#;

fn check_4way(name: &str, src: &str) -> TestRes {
    let compiled = compile_source(&format!("{name}.zed"), src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "unexpected diagnostics for {name}:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "heap leak in {name}");
    let report = verify_differential(name, src, &OracleConfig::default())?;
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} bytes >= {}",
        report.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);
    Ok(())
}

#[test]
fn o34_unswitch_i64_f64_and_slack_bce_4way_parity() -> TestRes {
    check_4way("o34_unswitch_i64", UNSWITCH_I64_SRC)?;
    check_4way("o34_unswitch_f64", UNSWITCH_F64_SRC)?;
    check_4way("o34_slack_bce", SLACK_BCE_SRC)?;
    let cu = compile_source(
        "o34_fueled_borrow.zed",
        FUELED_BORROW_SRC,
        CompileConfig::default(),
    )?;
    let res = cu.staged.residual.as_ref().ok_or("missing residual")?;
    let mut fuel = FuelLimits::default();
    for (fid, _) in res.residual_module.funcs.iter_enumerated() {
        fuel.insert(fid, 100_000);
    }
    let cfg = JitConfig {
        atoms: cu.atoms,
        ..JitConfig::default()
    };
    let jit =
        JitModule::compile_with_fuel(&res.residual_module, &res.residual_rc_plan, cfg, &fuel)?;
    let mut ctx = RtContext::new(256);
    let out = jit.call_entry(&mut ctx)?;
    assert_eq!(out.as_int(), Some(37));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
