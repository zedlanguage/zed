//! Rust-to-Zed differential parity for `zed/selfhost/opt/online_reduce_fuse*` over real compiled
//! attention and matmul-epilogue-norm ZIR modules, plus mutation negative control.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;
#[expect(dead_code, reason = "shared program catalog")]
#[path = "r10_compiler_pushdown_ml/programs.rs"]
mod programs;

use corpus::{Oracle, bytes_val, wrap_glue};
use helpers::{StagedWorkspace, TestRes};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_opt::online_reduce_fuse::{
    AttnOperands, EpilogueOperands, ReduceFuseConfig, attention_fused, attention_reference,
    epilogue_norm_fused, epilogue_norm_reference, plan_reduce_fusion,
};
use zed_syntax::SyntaxMode;
use zed_zir::{ZirModule, encode_binary};

fn compile_to_wire(
    name: &str,
    src: &str,
) -> Result<(ZirModule, zed_intern::Interner, Vec<u8>), Box<dyn std::error::Error>> {
    let full = format!("{src}\n/// Entry.\nmain() -> int = 0;\n");
    let unit =
        compile_source_with_mode(name, &full, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{name}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let module = unit
        .elaborated()
        .ok_or("missing elaborated unit")?
        .module
        .clone();
    let wire = encode_binary(&module, &unit.interner)?;
    Ok((module, unit.interner, wire))
}

fn expected_reduce(
    attn_mod: &zed_zir::ZirModule,
    attn_int: &zed_intern::Interner,
    epi_mod: &zed_zir::ZirModule,
) -> Result<String, Box<dyn std::error::Error>> {
    let strict = ReduceFuseConfig::default();
    let online = ReduceFuseConfig {
        allow_online_rescale: true,
        ..ReduceFuseConfig::default()
    };
    let r_strict = plan_reduce_fusion(attn_mod, Some(attn_int), &strict)?;
    let r_online = plan_reduce_fusion(attn_mod, Some(attn_int), &online)?;
    let r_no_int = plan_reduce_fusion(attn_mod, None, &online)?;
    let r_epi = plan_reduce_fusion(epi_mod, None, &strict)?;

    let q: Vec<f64> = (0..12).map(|i| (i as f64 - 5.0) * 0.2).collect();
    let k: Vec<f64> = (0..12).map(|i| (i as f64 - 3.0) * 0.15).collect();
    let v: Vec<f64> = (0..12).map(|i| (i as f64 + 1.0) * 0.1).collect();
    let op = AttnOperands {
        q: &q,
        k: &k,
        v: &v,
        nq: 4,
        n: 4,
        d: 3,
    };
    let plan = r_strict.plans.first().ok_or("missing attention plan")?;
    let poly_exp = |x: f64| 1.0 + x + 0.5 * x * x;
    let a_ref = attention_reference(&op, &poly_exp);
    let a_fus = attention_fused(plan, &op, &poly_exp);
    assert_eq!(
        a_ref.iter().map(|z| z.to_bits()).collect::<Vec<_>>(),
        a_fus.iter().map(|z| z.to_bits()).collect::<Vec<_>>()
    );

    let w: Vec<f64> = (0..12).map(|i| (i as f64 - 4.0) * 0.1).collect();
    let b = [0.1, -0.2, 0.3, 0.05];
    let x = [0.5, -0.4, 0.8];
    let eop = EpilogueOperands {
        w: &w,
        b: &b,
        x: &x,
        rows: 4,
        cols: 3,
        eps: 1e-5,
    };
    let act = |z: f64| z * z + 0.5 * z;
    let e_ref = epilogue_norm_reference(&eop, &act);
    let e_fus = epilogue_norm_fused(&eop, &act);
    assert_eq!(
        e_ref.iter().map(|z| z.to_bits()).collect::<Vec<_>>(),
        e_fus.iter().map(|z| z.to_bits()).collect::<Vec<_>>()
    );

    Ok(format!(
        "ok|{}|{}|{}|{}|{}|{}|{}",
        r_strict.digest.to_hex(),
        r_online.digest.to_hex(),
        r_no_int.digest.to_hex(),
        r_epi.digest.to_hex(),
        a_fus[0].to_bits(),
        a_fus[11].to_bits(),
        e_fus[2].to_bits(),
    ))
}

const REDUCE_GLUE_IMPORTS: &str = "import intern.interner.{interner_new};\n\
import num.error.{int_dec_str};\n\
import num.float.{f64_to_bits};\n\
import opt.fold_plan_exec_neumaier.{get_f64};\n\
import opt.online_reduce_fuse.{plan_reduce_fusion, reduce_fuse_config_default};\n\
import opt.online_reduce_fuse.kernel.{AttnOperands, EpilogueOperands, attention_fused, attention_reference, epilogue_norm_fused, epilogue_norm_reference};\n\
import opt.online_reduce_fuse.tests.{run_online_reduce_fuse_self_tests};\n\
import zir.codec_bin.{decode_binary};\n";

const REDUCE_GLUE_DEFS: &str = r#"
/// Differential probe for `opt.online_reduce_fuse*` over compiled attention and epilogue ZIR bytes.
probe_reduce(attn_bs: [int], epi_bs: [int]) -> Utf8String {
  self_ok = if run_online_reduce_fuse_self_tests() then "ok" else "fail";
  match decode_binary(attn_bs, interner_new()) {
    #err(_) -> "dec_attn_err",
    af -> match decode_binary(epi_bs, interner_new()) {
      #err(_) -> "dec_epi_err",
      ef -> {
        strict = reduce_fuse_config_default();
        online = strict with { allow_online_rescale = true };
        r_s = plan_reduce_fusion(af[1], #some(af[0]), strict);
        r_o = plan_reduce_fusion(af[1], #some(af[0]), online);
        r_n = plan_reduce_fusion(af[1], #none, online);
        r_e = plan_reduce_fusion(ef[1], #none, strict);
        match (r_s, r_o, r_n, r_e) {
          (#ok(rs), #ok(ro), #ok(rn), #ok(re)) -> match rs.plans[0] {
            #outOfBounds -> "no_attn_plan",
            plan -> {
              q = loop i { initial .xs: [f64] = []; while i < 12; xs' = xs.push((f64(i) - 5.0) * 0.2); }.xs;
              k = loop i { initial .xs: [f64] = []; while i < 12; xs' = xs.push((f64(i) - 3.0) * 0.15); }.xs;
              v = loop i { initial .xs: [f64] = []; while i < 12; xs' = xs.push((f64(i) + 1.0) * 0.1); }.xs;
              op = AttnOperands(q:, k:, v:, nq: 4, n: 4, d: 3);
              poly_exp = (x: f64) -> 1.0 + x + 0.5 * x * x;
              ar = attention_reference(op, poly_exp);
              afus = attention_fused(plan, op, poly_exp);
              w = loop i { initial .xs: [f64] = []; while i < 12; xs' = xs.push((f64(i) - 4.0) * 0.1); }.xs;
              eop = EpilogueOperands(w:, b: [0.1, -0.2, 0.3, 0.05], x: [0.5, -0.4, 0.8], rows: 4, cols: 3, eps: 0.00001);
              act = (z: f64) -> z * z + 0.5 * z;
              er = epilogue_norm_reference(eop, act);
              efus = epilogue_norm_fused(eop, act);
              if f64_to_bits(get_f64(ar, 0, 0.0)) != f64_to_bits(get_f64(afus, 0, 0.0))
                || f64_to_bits(get_f64(er, 2, 0.0)) != f64_to_bits(get_f64(efus, 2, 0.0)) {
                "ref_mismatch"
              } else {
                self_ok
                  ++ "|"
                  ++ rs.digest.to_hex
                  ++ "|"
                  ++ ro.digest.to_hex
                  ++ "|"
                  ++ rn.digest.to_hex
                  ++ "|"
                  ++ re.digest.to_hex
                  ++ "|"
                  ++ int_dec_str(f64_to_bits(get_f64(afus, 0, 0.0)))
                  ++ "|"
                  ++ int_dec_str(f64_to_bits(get_f64(afus, 11, 0.0)))
                  ++ "|"
                  ++ int_dec_str(f64_to_bits(get_f64(efus, 2, 0.0)))
              }
            },
          },
          _ -> "plan_err",
        }
      },
    },
  }
}
"#;

#[test]
fn selfhost_online_reduce_fuse_differential_parity() -> TestRes {
    let (attn_mod, attn_int, attn_wire) = compile_to_wire("r10_sh_attn.zed", programs::ATTN_SRC)?;
    let (epi_mod, _, epi_wire) = compile_to_wire("r10_sh_epi.zed", programs::EPI_SRC)?;
    let expected = expected_reduce(&attn_mod, &attn_int, &epi_mod)?;
    let glue = wrap_glue(REDUCE_GLUE_IMPORTS, REDUCE_GLUE_DEFS);
    let oracle = Oracle::compile("r10_opt_reduce", &glue, &["probe_reduce"])?;
    let got = oracle.call_str(
        "probe_reduce",
        &[bytes_val(&attn_wire), bytes_val(&epi_wire)],
    )?;
    assert_eq!(
        got, expected,
        "selfhost online_reduce_fuse drifted from Rust"
    );

    let ws = StagedWorkspace::new("r10_opt_reduce_mut")?;
    ws.mutate(
        "online_reduce_fuse.zed",
        "interner_resolve_or_empty(it, fd.name) == \"exp\"",
        "interner_resolve_or_empty(it, fd.name) == \"__never\"",
    )?;
    let mut_oracle = Oracle::compile_with_ws("r10_opt_reduce_mut", ws, &glue, &["probe_reduce"])?;
    let mut_got = mut_oracle.call_str(
        "probe_reduce",
        &[bytes_val(&attn_wire), bytes_val(&epi_wire)],
    )?;
    assert_ne!(
        mut_got, expected,
        "mutation negative control must change online digest"
    );
    Ok(())
}
