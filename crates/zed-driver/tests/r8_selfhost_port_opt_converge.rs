//! Rust-to-Zed differential parity for `opt.converge` (including full 4-stage
//! `optimize_r4_converged`) and `opt.reuse` + Value-Hole parity.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, lower_zed_to_zir_wire, wrap_glue};
use helpers::TestRes;
use zed_opt::{
    ConvergeConfig, PipelineOptConfig, RecFuseConfig, ReuseOptConfig, converge_module,
    optimize_r4_converged, optimize_reuse, verify_converge_cert, verify_reuse_opt_cert,
    verify_value_hole_parity,
};
use zed_zir::{ValueHoleOp, ValueHoleProgram};

#[test]
fn converge_and_reuse_differential_parity() -> TestRes {
    let src = r#"/// Step function for fixpoint convergence.
step_fn(x: int) -> int = if x <= 0 then 0 else x - 1;

/// Tail-recursive fixpoint wrapper.
run_fix(x: int) -> int {
  nxt = step_fn(x);
  if nxt == x then x else run_fix(nxt)
}
"#;
    let (zir_mod, interner, zir_wire) = lower_zed_to_zir_wire(src)?;
    let cv_res = converge_module(&zir_mod, &interner, &ConvergeConfig::default())?;
    verify_converge_cert(&zir_mod, &cv_res.module, &cv_res.cert, &interner)?;
    let r4_res = optimize_r4_converged(
        &zir_mod,
        &interner,
        &PipelineOptConfig::default(),
        &RecFuseConfig::release(),
        &ReuseOptConfig::default(),
        &ConvergeConfig::default(),
    )?;

    let ru_res = optimize_reuse(&zir_mod, &interner, &ReuseOptConfig::default())?;
    verify_reuse_opt_cert(
        &zir_mod,
        &ru_res.module,
        &ru_res.rc_plan,
        &ru_res.plan,
        &ru_res.cert,
        &interner,
    )?;
    let vh_prog = ValueHoleProgram {
        op: ValueHoleOp::MapAffine { scale: 2, bias: 3 },
        input_unique: true,
        frame_callable_step: true,
    };
    let vh_rep = verify_value_hole_parity(&[1, 2, 3, 4, 5], vh_prog)?;

    let expected = format!(
        "{}:{}|{}|{}:{}|{}:{}",
        cv_res.stats.from_tail_rec,
        cv_res.cert.cert_digest.to_hex(),
        r4_res.canonical_digest.to_hex(),
        ru_res.stats.trmc_lowered,
        ru_res.cert.cert_digest.to_hex(),
        vh_rep.input_len,
        vh_rep.opt_stats.heap_cell_allocs,
    );

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import opt.converge.{converge_module, cv_config_default, cv_verify_cert, \
           optimize_r4_converged};\n\
         import opt.fuse.types.{pipeline_opt_config_default};\n\
         import opt.rec_fuse.types.{rec_fuse_config_release};\n\
         import opt.reuse.{optimize_reuse, verify_reuse_opt_cert};\n\
         import opt.reuse_parity.{verify_value_hole_parity};\n\
         import opt.reuse_types.{reuse_opt_config_default};\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.reuse_loop_eval_types.{ValueHoleProgram};\n",
        r#"
/// Differential probe for `opt.converge` and `opt.reuse` + Value-Hole parity.
probe_converge_reuse(zir_bytes: [int]) -> Utf8String = match decode_binary(zir_bytes, interner_new()) {
  #err(_) -> "dec_err",
  (it, zm) -> {
    cv_s = match converge_module(zm, it, cv_config_default()) {
      #invalidZir(_) -> "cv_err",
      #rcPlan(_) -> "cv_err",
      #certMismatch(_) -> "cv_err",
      #opt(_) -> "cv_err",
      #recFuse(_) -> "cv_err",
      #reuse(_) -> "cv_err",
      cr -> match cv_verify_cert(zm, cr.module, cr.cert, it) {
        #ok -> int_dec_str(cr.stats.from_tail_rec) ++ ":" ++ cr.cert.cert_digest.to_hex,
        _ -> "cvv_err",
      },
    };
    r4_s = match optimize_r4_converged(
      zm,
      it,
      pipeline_opt_config_default(),
      rec_fuse_config_release(),
      reuse_opt_config_default(),
      cv_config_default(),
    ) {
      #invalidZir(_) -> "r4_err",
      #rcPlan(_) -> "r4_err",
      #certMismatch(_) -> "r4_err",
      #opt(_) -> "r4_err",
      #recFuse(_) -> "r4_err",
      #reuse(_) -> "r4_err",
      r4 -> r4.canonical_digest.to_hex,
    };
    ru_s = match optimize_reuse(zm, it, reuse_opt_config_default()) {
      #invalidZir(_) -> "ru_err",
      #reuseLoop(_) -> "ru_err",
      #certMismatch(_) -> "ru_err",
      #parityMismatch(_) -> "ru_err",
      rr -> match verify_reuse_opt_cert(zm, rr.module, rr.rc_plan, rr.plan, rr.cert, it) {
        #invalidZir(_) -> "ruv_err",
        #reuseLoop(_) -> "ruv_err",
        #certMismatch(_) -> "ruv_err",
        #parityMismatch(_) -> "ruv_err",
        _ -> int_dec_str(rr.stats.trmc_lowered) ++ ":" ++ rr.cert.cert_digest.to_hex,
      },
    };
    vh_prog = ValueHoleProgram(op: #mapAffine(2, 3), input_unique: true, frame_callable_step: true);
    vh_s = match verify_value_hole_parity([1, 2, 3, 4, 5], vh_prog) {
      #invalidZir(_) -> "vh_err",
      #reuseLoop(_) -> "vh_err",
      #certMismatch(_) -> "vh_err",
      #parityMismatch(_) -> "vh_err",
      rep -> int_dec_str(rep.input_len) ++ ":" ++ int_dec_str(rep.opt_stats.heap_cell_allocs),
    };
    cv_s ++ "|" ++ r4_s ++ "|" ++ ru_s ++ "|" ++ vh_s
  },
};
"#,
    );

    let oracle = Oracle::compile("laws_fuse_converge_reuse", &glue, &["probe_converge_reuse"])?;
    assert_eq!(
        oracle.call_str("probe_converge_reuse", &[bytes_val(&zir_wire)])?,
        expected
    );
    Ok(())
}
