//! Targeted live-Cranelift SLP coverage tests for `F64X2`, `F32X4`, and `I64X2`
//! ops (`fdiv`, `sqrt`, `fneg`, `fabs`, `iadd`, `isub`, `imul`, `ineg`, `band`, `bor`, `bxor`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, OracleConfig, SyntaxMode, compile_source_with_mode, verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

const F64_ALL_OPS_SRC: &str = r#"
import math.{sqrt};

f64_ops(a0: f64, a1: f64, k: f64) -> f64 {
  q0 = sqrt(a0);
  q1 = sqrt(a1);
  d0 = q0 / k;
  d1 = q1 / k;
  n0 = -d0;
  n1 = -d1;
  b0 = abs(n0);
  b1 = abs(n1);
  s0 = b0 * b0;
  s1 = b1 * b1;
  s0 + s1
}

main() -> f64 = f64_ops(9.0, 16.0, 2.0);
"#;

const F32_4LANE_SRC: &str = r#"
f32_ops(a0: f32, a1: f32, a2: f32, a3: f32, k: f32) -> f32 {
  x0 = a0 + k;
  x1 = a1 + k;
  x2 = a2 + k;
  x3 = a3 + k;
  y0 = x0 * x0;
  y1 = x1 * x1;
  y2 = x2 * x2;
  y3 = x3 * x3;
  z0 = y0 - a0;
  z1 = y1 - a1;
  z2 = y2 - a2;
  z3 = y3 - a3;
  (z0 + z1) + (z2 + z3)
}

main() -> f32 = f32_ops(1.0, 2.0, 3.0, 4.0, 0.5);
"#;

const I64_BOUNDED_OPS_SRC: &str = r#"
i64_ops(a0: int, a1: int, b0: int, b1: int) -> int
  requires a0 >= -100 && a0 <= 100
  requires a1 >= -100 && a1 <= 100
  requires b0 >= -100 && b0 <= 100
  requires b1 >= -100 && b1 <= 100
{
  s0 = a0 + b0;
  s1 = a1 + b1;
  d0 = s0 - a0;
  d1 = s1 - a1;
  m0 = d0 * b0;
  m1 = d1 * b1;
  n0 = -m0;
  n1 = -m1;
  p0 = bitAnd(n0, 255);
  p1 = bitAnd(n1, 255);
  q0 = bitOr(p0, 15);
  q1 = bitOr(p1, 15);
  r0 = bitXor(q0, 5);
  r1 = bitXor(q1, 5);
  r0 + r1
}

main() -> int = i64_ops(12, -7, 5, 9);
"#;

#[test]
fn live_clif_and_4way_parity_cover_f64_f32_and_i64_slp_ops() -> TestRes {
    for (tag, src) in [
        ("slp_f64_all_ops.zed", F64_ALL_OPS_SRC),
        ("slp_f32_4lane.zed", F32_4LANE_SRC),
        ("slp_i64_bounded.zed", I64_BOUNDED_OPS_SRC),
    ] {
        let unit =
            compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{tag}: {:?}",
            unit.diagnostics.as_slice()
        );
        let res = unit.residual().ok_or("missing residual")?;
        let clif = dump_module_clif(
            &res.residual_module,
            &res.residual_rc_plan,
            unit.atoms,
            OptLevel::Speed,
            true,
        )?;
        assert!(!clif.contains("fma"), "{tag}: must never emit FMA");
        let rep = verify_differential(tag, src, &OracleConfig::default())?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{tag}");
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical, "{tag}");
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag}");
    }
    Ok(())
}
