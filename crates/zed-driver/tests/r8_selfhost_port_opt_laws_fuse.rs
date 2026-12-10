//! Rust-to-Zed differential parity for `opt.laws`, `opt.fuse`, and `optimize_module`.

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
    FuseConfig, LawConfig, PipelineOptConfig, fuse_module, optimize_laws, optimize_module,
};
use zed_verify::validate_verify_cert;

#[test]
fn laws_and_weld_fuse_pipeline_differential_parity() -> TestRes {
    let src = r#"/// Exercises arithmetic/boolean identities and producer-consumer array loop fusion.
alg_and_fuse(x: int, b: bool, xs: [int]) -> int {
  a = ((x + 0) * 1) + (if true then 5 else 9);
  c = if !!b then a else a + 0;
  ys = loop i {
    initial .out: [int] = [];
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    out' = out.push((v + 1) * 2);
  }.out;
  loop i {
    initial .acc = c;
    while i < ys.len;
    acc' = acc + (ys[i] else #outOfBounds -> 0);
  }.acc
}
"#;
    let (zir_mod, interner, zir_wire) = lower_zed_to_zir_wire(src)?;
    let law_res = optimize_laws(&zir_mod, &interner, &LawConfig::default())?;
    validate_verify_cert(&law_res.cert)?;
    let fuse_res = fuse_module(&law_res.module, &interner, &FuseConfig::default())?;
    validate_verify_cert(&fuse_res.cert)?;
    let pipe_res = optimize_module(&zir_mod, &interner, &PipelineOptConfig::default())?;
    validate_verify_cert(&pipe_res.cert)?;

    let expected = format!(
        "{}:{}:{}|{}:{}:{}|{}:{}:{}",
        law_res.stats.rewrites_applied,
        law_res.cert.initial.to_hex(),
        law_res.cert.final_addr.to_hex(),
        fuse_res.stats.fusions_applied,
        fuse_res.plans.len(),
        fuse_res.cert.final_addr.to_hex(),
        pipe_res.law_stats.rewrites_applied,
        pipe_res.fuse_stats.fusions_applied,
        pipe_res.cert.final_addr.to_hex(),
    );

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import opt.fuse.{fuse_module, optimize_module};\n\
         import opt.fuse.types.{fuse_config_default, pipeline_opt_config_default};\n\
         import opt.laws.{laws_config_default, optimize_laws};\n\
         import verify.cert_validate.{validate_verify_cert};\n\
         import zir.codec_bin.{decode_binary};\n",
        r#"
/// Differential probe for `optimize_laws`, `fuse_module`, and `optimize_module`.
probe_laws_fuse(zir_bytes: [int]) -> Utf8String = match decode_binary(zir_bytes, interner_new()) {
  #err(_) -> "dec_err",
  (it, zm) -> match optimize_laws(zm, it, laws_config_default()) {
    #invalidZir(_) -> "law_err",
    #invalidCert(_) -> "law_err",
    lr -> {
      lv = match validate_verify_cert(lr.cert) { #ok -> true, _ -> false };
      match fuse_module(lr.module, it, fuse_config_default()) {
        #invalidZir(_) -> "fuse_err",
        #invalidCert(_) -> "fuse_err",
        fr -> {
          fv = match validate_verify_cert(fr.cert) { #ok -> true, _ -> false };
          match optimize_module(zm, it, pipeline_opt_config_default()) {
            #invalidZir(_) -> "pipe_err",
            #invalidCert(_) -> "pipe_err",
            pr -> {
              pv = match validate_verify_cert(pr.cert) { #ok -> true, _ -> false };
              if !lv || !fv || !pv { "cert_err" } else {
                int_dec_str(lr.stats.rewrites_applied) ++ ":" ++ lr.cert.initial_addr.to_hex ++ ":"
                  ++ lr.cert.final_addr.to_hex ++ "|" ++ int_dec_str(fr.stats.fusions_applied) ++ ":"
                  ++ int_dec_str(fr.plans.len) ++ ":" ++ fr.cert.final_addr.to_hex ++ "|"
                  ++ int_dec_str(pr.law_stats.rewrites_applied) ++ ":"
                  ++ int_dec_str(pr.fuse_stats.fusions_applied) ++ ":" ++ pr.cert.final_addr.to_hex
              }
            },
          }
        },
      }
    },
  },
};
"#,
    );

    let oracle = Oracle::compile("laws_fuse_pipeline", &glue, &["probe_laws_fuse"])?;
    assert_eq!(
        oracle.call_str("probe_laws_fuse", &[bytes_val(&zir_wire)])?,
        expected
    );
    Ok(())
}
