//! Rust-to-Zed differential parity for `opt.egraph` (including `zir_bridge`, linear
//! AC-flattening, extraction, and certificate emission) plus 4-way stripped AOT ELF (< 1 MB)
//! audit #2.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, lower_zed_to_zir_wire, wrap_glue};
use helpers::{TestRes, assert_4way_and_elf};
use zed_num::Int;
use zed_opt::egraph::zir_bridge::{
    ZirConvergeConfig, converge_zir_func, splice_extracted_funcs_into_module,
};
use zed_opt::{
    BackoffScheduler, DefaultCostModel, EAcOp, EGraph, ENode, ExtractConfig, SchedulerConfig,
    check_weak_term_acyclicity, compute_canonical_digests, extract_acyclic, extract_dag_aware,
    standard_algebraic_rules, verify_extracted_dag_acyclic,
};
use zed_verify::egraph_verify::{VerifyPolicy, verify_egraph_cert};
use zed_zir::{FuncId, alpha_hash_module};

#[test]
fn egraph_saturation_ac_bridge_splice_and_4way_elf() -> TestRes {
    // 1. Direct EGraph saturation + linear AC flattening + extraction + acyclicity.
    let mut eg = EGraph::new();
    let vx = eg.add(ENode::Var(0))?;
    let vy = eg.add(ENode::Var(1))?;
    let c0 = eg.add(ENode::ConstInt(Int::from(0)))?;
    let c1 = eg.add(ENode::ConstInt(Int::from(1)))?;
    let ac_sum = eg.add_ac_flattened(EAcOp::Add, &[vx, vy, c0])?;
    let expr = eg.add_ac_flattened(EAcOp::Mul, &[ac_sum, c1])?;
    let rules = standard_algebraic_rules();
    let acyc = check_weak_term_acyclicity(&rules)?;
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let sat = sched.saturate(&mut eg, &rules)?;
    let digests = compute_canonical_digests(&eg);
    let root_dig = digests.class_digest(&eg, expr)?.to_hex();
    let model = DefaultCostModel::default();
    let ex_acyc = extract_acyclic(&eg, expr, &model, ExtractConfig::default())?;
    verify_extracted_dag_acyclic(&ex_acyc)?;
    let ex_dag = extract_dag_aware(&eg, expr, &model, ExtractConfig::default())?;
    verify_extracted_dag_acyclic(&ex_dag)?;

    // 2. ZIR bridge `converge_zir_func` + `splice_extracted_funcs_into_module` on a 2-function module.
    let src = "/// First pure fn.\nf(x: int) -> int = (x + 0) * 1;\n/// Second pure fn.\ng(a: int, b: int) -> int = (a + b) + 0;\n";
    let (zir_mod, interner, zir_wire) = lower_zed_to_zir_wire(src)?;
    let conv_f = converge_zir_func(
        &zir_mod,
        FuncId(0),
        &ZirConvergeConfig::default(),
        &interner,
    )?;
    let conv_g = converge_zir_func(
        &zir_mod,
        FuncId(1),
        &ZirConvergeConfig::default(),
        &interner,
    )?;
    verify_egraph_cert(&conv_f.cert, &VerifyPolicy::strict_default())?;
    verify_egraph_cert(&conv_g.cert, &VerifyPolicy::strict_default())?;
    let spliced = splice_extracted_funcs_into_module(
        &zir_mod,
        &[
            (FuncId(0), &conv_f.extracted),
            (FuncId(1), &conv_g.extracted),
        ],
        &interner,
    )?;
    let spliced_dig = alpha_hash_module(&spliced, &interner)?.to_hex();

    let expected = format!(
        "{}|{}|{}|{}|{}|{}|{}|{}|{}",
        acyc.scc_count,
        sat.iterations,
        root_dig,
        ex_acyc.nodes.len(),
        ex_dag.nodes.len(),
        conv_f.canonical_digest.to_hex(),
        conv_f.egraph_digest.to_hex(),
        conv_g.canonical_digest.to_hex(),
        spliced_dig,
    );

    let glue = wrap_glue(
        "import intern.interner.{interner_new};\n\
         import num.error.{int_dec_str};\n\
         import opt.egraph.{egraph_add, egraph_add_ac_flattened, egraph_canonical_digests, \
           egraph_check_acyclicity, egraph_new, egraph_saturate_standard, egraph_standard_rules};\n\
         import opt.egraph.extract.{extract_default_config, extract_default_cost_model, \
           extract_run_acyclic, extract_run_dag_aware, extract_verify_dag_acyclic};\n\
         import opt.egraph.hash.{cd_class_digest};\n\
         import opt.egraph.node.{eac_add, eac_mul, enode_const_int, enode_var};\n\
         import opt.egraph.zir_bridge.{converge_zir_func, splice_extracted_funcs_into_module};\n\
         import opt.egraph.zir_bridge.types.{zbe_is_ok, zir_converge_config_default};\n\
         import verify.egraph_verify.{egraph_strict_policy, egraph_verify_cert};\n\
         import zir.codec_bin.{decode_binary};\n\
         import zir.hash.{alpha_hash_module};\n",
        r#"
/// Runs direct e-graph saturation/extraction and 2-fn `zir_bridge` converge + splice.
probe_egraph(zir_bytes: [int]) -> Utf8String = {
  r0 = egraph_add(egraph_new(), enode_var(0));
  r1 = egraph_add(r0.eg, enode_var(1));
  r2 = egraph_add(r1.eg, enode_const_int(0));
  r3 = egraph_add(r2.eg, enode_const_int(1));
  r4 = egraph_add_ac_flattened(r3.eg, eac_add(), [r0.id, r1.id, r2.id]);
  r5 = egraph_add_ac_flattened(r4.eg, eac_mul(), [r4.id, r3.id]);
  acyc = egraph_check_acyclicity(egraph_standard_rules());
  sat = egraph_saturate_standard(r5.eg);
  cds = egraph_canonical_digests(sat.eg);
  (rdig, _) = cd_class_digest(cds, sat.eg, r5.id);
  ex1 = extract_run_acyclic(sat.eg, r5.id, extract_default_cost_model(), extract_default_config());
  ex2 = extract_run_dag_aware(sat.eg, r5.id, extract_default_cost_model(), extract_default_config());
  v1 = extract_verify_dag_acyclic(ex1.dag);
  v2 = extract_verify_dag_acyclic(ex2.dag);
  acyc_ok = if acyc.err.tag == 0 && v1.tag == 0 && v2.tag == 0 then int_dec_str(acyc.report.scc_count) else "err";

  z_tail = match decode_binary(zir_bytes, interner_new()) {
    #err(_) -> "dec_err",
    (it, zm) -> {
      cfg = zir_converge_config_default();
      (cf, ef) = converge_zir_func(zm, 0, cfg, it);
      (cg, eg_err) = converge_zir_func(zm, 1, cfg, it);
      pol = egraph_strict_policy();
      vf_ok = match egraph_verify_cert(cf.cert, pol) { #ok(_) -> true, #err(_) -> false };
      vg_ok = match egraph_verify_cert(cg.cert, pol) { #ok(_) -> true, #err(_) -> false };
      if !zbe_is_ok(ef) || !zbe_is_ok(eg_err) || !vf_ok || !vg_ok { "conv_err" } else {
        (sp, sp_err) = splice_extracted_funcs_into_module(zm, [(0, cf.extracted), (1, cg.extracted)], it);
        if !zbe_is_ok(sp_err) { "sp_err" } else {
          sp_hex = match alpha_hash_module(sp, it) { #err(_) -> "hash_err", d -> d.to_hex };
          cf.canonical_digest.to_hex ++ "|" ++ cf.egraph_digest.to_hex ++ "|"
            ++ cg.canonical_digest.to_hex ++ "|" ++ sp_hex
        }
      }
    },
  };
  acyc_ok ++ "|" ++ int_dec_str(sat.report.iterations) ++ "|" ++ rdig.to_hex ++ "|"
    ++ int_dec_str(ex1.dag.nodes.len) ++ "|" ++ int_dec_str(ex2.dag.nodes.len) ++ "|" ++ z_tail
};
"#,
    );

    let oracle = Oracle::compile("sym_eg_egraph", &glue, &["probe_egraph"])?;
    assert_eq!(
        oracle.call_str("probe_egraph", &[bytes_val(&zir_wire)])?,
        expected
    );

    // 4-Way Stripped AOT ELF Probe #2: focused `opt.egraph` AC-flattening + congruence rebuild (< 1 MB).
    let four_way_src = r#"//! 4-way differential probe #2 for `opt.egraph` AC-flattening and congruence rebuild.
import opt.egraph.analysis.{mr_explicit, rs_secret_safe};
import opt.egraph.core.{eg_add, eg_find, eg_new};
import opt.egraph.core_ac.{eg_add_ac_flattened};
import opt.egraph.node.{eac_add, eac_mul, enode_const_int, enode_var};
import opt.egraph.rebuild.{eg_rebuild, eg_union};

/// Builds `y * (x + 0)` and `y * x`, unions `x + 0 == x`, rebuilds congruence, and returns `77`.
main() -> int {
  r0 = eg_add(eg_new(), enode_var(0));
  r1 = eg_add(r0.eg, enode_var(1));
  r2 = eg_add(r1.eg, enode_const_int(0));
  r3 = eg_add_ac_flattened(r2.eg, eac_add(), [r0.id, r2.id]);
  r4 = eg_add_ac_flattened(r3.eg, eac_mul(), [r1.id, r3.id]);
  r5 = eg_add_ac_flattened(r4.eg, eac_mul(), [r1.id, r0.id]);
  u0 = eg_union(r5.eg, r3.id, r0.id, mr_explicit(1, rs_secret_safe()));
  rb = eg_rebuild(u0.eg);
  f4 = eg_find(rb.eg, r4.id);
  f5 = eg_find(f4.eg, r5.id);
  ok_eg = u0.merged && rb.err.tag == 0 && rb.stats.congruence_merges == 1 && f4.id == f5.id;
  if ok_eg then 77 else 0
}
"#;
    assert_4way_and_elf("opt_4way_egraph_ac_congruence", four_way_src, "77")?;
    Ok(())
}
