//! Rust-to-Zed differential parity for `zed/selfhost/opt/quant_gemm_fuse*` and `opt.ml_view*`,
//! including `FPTaylor` error-bound attachment, fused GEMV bit parity, mutation negative control,
//! and 4-way stripped AOT ELF (< 1 MB) verification.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;
#[expect(dead_code, reason = "shared program source")]
#[path = "r10_compiler_pushdown_ml/helpers.rs"]
mod ml_helpers;

use corpus::{Oracle, bytes_val, lower_zed_to_zir_wire, wrap_glue};
use helpers::{StagedWorkspace, TestRes, assert_4way_and_elf};
use zed_num::{Int, Rat};
use zed_opt::quant_gemm_fuse::{
    QuantFuseConfig, QuantOperand, block_error_bound, plan_quant_kernels, quant_gemv_fused,
    quant_gemv_reference,
};

fn expected_quant(module: &zed_zir::ZirModule) -> Result<String, Box<dyn std::error::Error>> {
    let cfg = QuantFuseConfig {
        approx_abs_budget: Some(Rat::one()),
        ..QuantFuseConfig::default()
    };
    let rep = plan_quant_kernels(module, &cfg)?;
    let q4 = rep.kernels.first().ok_or("missing q4 kernel")?;
    let loose_b = q4.bound.as_ref().ok_or("missing loose bound")?;
    let tight = Rat::new(Int::from(1), Int::pow2(80))?;
    let tight_b = block_error_bound(&q4.plan, &cfg, &tight).ok_or("missing tight bound")?;
    let words: Vec<i64> = (0..64).map(|i| ((i * 19 + 5) % 256) as i64).collect();
    let scales: Vec<f64> = (0..4).map(|i| 0.125 * (i as f64 + 1.0)).collect();
    let x: Vec<f64> = (0..64).map(|i| (i as f64 - 31.5) * 0.05).collect();
    let op = QuantOperand {
        words: &words,
        scales: &scales,
        super_scales: &[],
        lut: &[],
        rows: 2,
        cols: 64,
    };
    let rf = quant_gemv_reference(&q4.plan, &op, &x);
    let fu = quant_gemv_fused(&q4.plan, &op, &x, 1);
    assert_eq!(
        rf.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
        fu.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
    );
    Ok(format!(
        "ok|{}|{}|{}|{}|{}|{}|{}|{}",
        rep.kernels.len(),
        rep.digest.to_hex(),
        loose_b.within_budget,
        tight_b.within_budget,
        loose_b.abs_error.num(),
        loose_b.abs_error.den(),
        fu[0].to_bits(),
        fu[1].to_bits(),
    ))
}

const QUANT_GLUE_IMPORTS: &str = "import intern.interner.{interner_new};\n\
import num.error.{int_dec_str};\n\
import num.float.{f64_to_bits};\n\
import num.int.{int_to_string};\n\
import num.rat.{rat_one};\n\
import opt.fold_plan_exec_neumaier.{get_f64};\n\
import opt.quant_gemm_fuse.{plan_quant_kernels};\n\
import opt.quant_gemm_fuse.bound.{block_error_bound, quant_fuse_config_default};\n\
import opt.quant_gemm_fuse.kernel.{QuantOperand, quant_gemv_fused, quant_gemv_reference};\n\
import opt.quant_gemm_fuse.tests.{run_quant_gemm_fuse_self_tests};\n\
import verify.fptaylor.{rat_inv_pow2};\n\
import zir.codec_bin.{decode_binary};\n";

const QUANT_GLUE_DEFS: &str = r#"
/// Differential probe for `opt.quant_gemm_fuse*` over compiled ZIR binary bytes.
probe_quant(bs: [int]) -> Utf8String {
  self_ok = if run_quant_gemm_fuse_self_tests() then "ok" else "fail";
  match decode_binary(bs, interner_new()) {
    #err(_) -> "dec_err",
    fx -> {
      cfg = quant_fuse_config_default() with { approx_abs_budget = #some(rat_one()) };
      match plan_quant_kernels(fx[1], cfg) {
        #err(_) -> "plan_err",
        #ok(rep) -> match rep.kernels[0] {
          #outOfBounds -> "no_kernel",
          q4 -> match q4.bound {
            #none -> "no_bound",
            #some(lb) -> match block_error_bound(q4.plan, cfg, rat_inv_pow2(80)) {
              #none -> "no_tight",
              #some(tb) -> {
                words = loop i {
                  initial .ws: [int] = [];
                  while i < 64;
                  ws' = ws.push((i * 19 + 5) mod 256);
                }.ws;
                scales = loop i {
                  initial .ss: [f64] = [];
                  while i < 4;
                  ss' = ss.push(0.125 * (f64(i) + 1.0));
                }.ss;
                x = loop i {
                  initial .xs: [f64] = [];
                  while i < 64;
                  xs' = xs.push((f64(i) - 31.5) * 0.05);
                }.xs;
                op = QuantOperand(words:, scales:, super_scales: [], lut: [], rows: 2, cols: 64);
                rf = quant_gemv_reference(q4.plan, op, x);
                fu = quant_gemv_fused(q4.plan, op, x, 1);
                r0 = f64_to_bits(get_f64(rf, 0, 0.0));
                f0 = f64_to_bits(get_f64(fu, 0, 0.0));
                f1 = f64_to_bits(get_f64(fu, 1, 0.0));
                if r0 != f0 { "ref_mismatch" } else {
                  lb_s = if lb.within_budget then "true" else "false";
                  tb_s = if tb.within_budget then "true" else "false";
                  self_ok
                    ++ "|"
                    ++ int_dec_str(rep.kernels.len)
                    ++ "|"
                    ++ rep.digest.to_hex
                    ++ "|"
                    ++ lb_s
                    ++ "|"
                    ++ tb_s
                    ++ "|"
                    ++ int_to_string(lb.abs_error.num)
                    ++ "|"
                    ++ int_to_string(lb.abs_error.den)
                    ++ "|"
                    ++ int_dec_str(f0)
                    ++ "|"
                    ++ int_dec_str(f1)
                }
              },
            },
          },
        },
      }
    },
  }
}
/// Lightweight digest probe used by the mutation negative control.
probe_quant_digest(bs: [int]) -> Utf8String = match decode_binary(bs, interner_new()) {
  #err(_) -> "dec_err",
  fx -> match plan_quant_kernels(fx[1], quant_fuse_config_default()) {
    #err(_) -> "plan_err",
    #ok(rep) -> rep.digest.to_hex,
  },
};
"#;

#[test]
fn selfhost_quant_gemm_fuse_differential_parity() -> TestRes {
    let (zir_mod, _, wire) = lower_zed_to_zir_wire(ml_helpers::QUANT_SRC)?;
    let expected = expected_quant(&zir_mod)?;
    let base_digest = plan_quant_kernels(&zir_mod, &QuantFuseConfig::default())?
        .digest
        .to_hex();
    let glue = wrap_glue(QUANT_GLUE_IMPORTS, QUANT_GLUE_DEFS);
    let oracle = Oracle::compile(
        "r10_opt_quant",
        &glue,
        &["probe_quant", "probe_quant_digest"],
    )?;
    let got = oracle.call_str("probe_quant", &[bytes_val(&wire)])?;
    assert_eq!(got, expected, "selfhost quant_gemm_fuse drifted from Rust");
    assert_eq!(
        oracle.call_str("probe_quant_digest", &[bytes_val(&wire)])?,
        base_digest
    );

    let ws = StagedWorkspace::new("r10_opt_quant_mut")?;
    ws.mutate(
        "quant_gemm_fuse.zed",
        "lanes = if block != 0 then gcd_int(raw_lanes, block) else raw_lanes;",
        "lanes = if block != 0 then min(1, gcd_int(raw_lanes, block)) else raw_lanes;",
    )?;
    let mut_oracle =
        Oracle::compile_with_ws("r10_opt_quant_mut", ws, &glue, &["probe_quant_digest"])?;
    let mut_got = mut_oracle.call_str("probe_quant_digest", &[bytes_val(&wire)])?;
    assert_ne!(
        mut_got, base_digest,
        "mutation negative control must change digest"
    );

    let four_way_entry = "//! 4-way stripped ELF parity entry for `opt.quant_gemm_fuse`.\n\
         import num.float.{f64_to_bits};\n\
         import opt.fold_plan_exec_neumaier.{get_f64};\n\
         import opt.quant_gemm_fuse.kernel.{QuantOperand, quant_gemv_fused, quant_gemv_reference};\n\
         import zir.ml_kernel.{QuantKernelPlan, quant_format_canonical_codec};\n\
         /// Entry.\n\
         main() -> int {\n\
           p = QuantKernelPlan(\n\
             theta: 0,\n\
             update: 1,\n\
             format: #i4,\n\
             codec: quant_format_canonical_codec(#i4),\n\
             shape: #gemv,\n\
             block: 8,\n\
             super_block: 0,\n\
             lanes: 4,\n\
             order: #sequentialLeftToRight,\n\
             row_parallel: true,\n\
           );\n\
           op = QuantOperand(\n\
             words: [159, 16, 136, 170],\n\
             scales: [0.5],\n\
             super_scales: [],\n\
             lut: [],\n\
             rows: 1,\n\
             cols: 8,\n\
           );\n\
           x = [1.0, -0.5, 0.25, 2.0, -1.0, 0.5, 1.5, -0.25];\n\
           r = quant_gemv_reference(p, op, x);\n\
           f = quant_gemv_fused(p, op, x, 2);\n\
           if f64_to_bits(get_f64(r, 0, 0.0)) == f64_to_bits(get_f64(f, 0, 0.0)) then 1 else 0\n\
         }\n";
    assert_4way_and_elf("r10_opt_quant_4way", four_way_entry, "1")?;
    Ok(())
}
