//! Rust-to-Zed differential parity for `zed/selfhost/opt/vmap_batch_lift*` over real compiled
//! `vmap`, loop-builder, and differentiated `scan` ZIR modules, including `ScanUnits` validation,
//! bit-exact lifted contractions and Revolve checkpointed VJP, plus a mutation negative control.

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
use zed_kernel::Value;
use zed_num::Int;
use zed_opt::ad_opt::plan_revolve;
use zed_opt::vmap_batch_lift::{
    BatchLiftConfig, ScanUnits, batched_contract_lifted, batched_contract_reference,
    plan_batch_lifts, plan_scan_checkpoints, scan_vjp_checkpointed, scan_vjp_full_tape,
};
use zed_syntax::SyntaxMode;
use zed_zir::ml_kernel::PhysDim;
use zed_zir::{ZirModule, encode_binary};

fn compile_to_wire(
    name: &str,
    src: &str,
) -> Result<(ZirModule, Vec<u8>), Box<dyn std::error::Error>> {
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
    Ok((module, wire))
}

fn expected_vmap(
    vmap_mod: &zed_zir::ZirModule,
    loop_mod: &zed_zir::ZirModule,
    scan_mod: &zed_zir::ZirModule,
) -> Result<String, Box<dyn std::error::Error>> {
    let cfg = BatchLiftConfig::default();
    let r_vmap = plan_batch_lifts(vmap_mod, &cfg)?;
    let r_loop = plan_batch_lifts(loop_mod, &cfg)?;
    let primal = scan_mod
        .ad_sites
        .first()
        .ok_or("missing AD site")?
        .primal_func;
    let good_units = [ScanUnits {
        func: primal,
        state_in: PhysDim::METER,
        state_out: PhysDim::METER,
        objective: PhysDim::METER,
        param: PhysDim::SECOND,
    }];
    let bad_units = [ScanUnits {
        state_out: PhysDim::SECOND,
        ..good_units[0]
    }];
    let r_scan = plan_scan_checkpoints(scan_mod, &cfg, &good_units)?;
    assert!(plan_scan_checkpoints(scan_mod, &cfg, &bad_units).is_err());

    let plan = r_vmap.plans.first().ok_or("missing lift plan")?;
    let x: Vec<f64> = (0..20).map(|i| (i as f64 - 9.0) * 0.15).collect();
    let w = [0.25, -0.5, 0.75, 1.25, -0.1];
    let sq = |v: f64| v * v;
    let b_ref = batched_contract_reference(&x, &w, 4, &sq);
    let b_lift = batched_contract_lifted(plan, &x, &w, 4, &sq);
    assert_eq!(
        b_ref.iter().map(|z| z.to_bits()).collect::<Vec<_>>(),
        b_lift.iter().map(|z| z.to_bits()).collect::<Vec<_>>()
    );

    let xs: Vec<f64> = (0..16).map(|t| (t as f64 - 7.0) * 0.1).collect();
    let rev = plan_revolve(xs.len(), 3)?;
    let (fg0, fg1) = scan_vjp_full_tape(0.9, 0.4, 1.5, 0.2, &xs);
    let (cg0, cg1) = scan_vjp_checkpointed(&rev, 0.9, 0.4, 1.5, 0.2, &xs).ok_or("ckpt fail")?;
    assert_eq!(
        (fg0.to_bits(), fg1.to_bits()),
        (cg0.to_bits(), cg1.to_bits())
    );

    Ok(format!(
        "ok|{}|{}|{}|true|{}|{}|{}",
        r_vmap.digest.to_hex(),
        r_loop.digest.to_hex(),
        r_scan.digest.to_hex(),
        b_lift[1].to_bits(),
        cg0.to_bits(),
        cg1.to_bits(),
    ))
}

const VMAP_GLUE_IMPORTS: &str = "import intern.interner.{interner_new};\n\
import num.error.{int_dec_str};\n\
import num.float.{f64_to_bits};\n\
import opt.ad_opt.revolve.{plan_revolve};\n\
import opt.fold_plan_exec_neumaier.{get_f64};\n\
import opt.vmap_batch_lift.{ScanUnits, batch_lift_config_default, plan_batch_lifts, plan_scan_checkpoints};\n\
import opt.vmap_batch_lift.kernel.{batched_contract_lifted, batched_contract_reference, scan_vjp_checkpointed, scan_vjp_full_tape};\n\
import opt.vmap_batch_lift.tests.{run_vmap_batch_lift_self_tests};\n\
import zir.codec_bin.{decode_binary};\n\
import zir.linalg_ad_meta.{ZirAdSite};\n\
import zir.ml_kernel_fusion.{phys_dim_meter, phys_dim_second};\n";

const VMAP_GLUE_DEFS: &str = r#"
/// Differential probe for `opt.vmap_batch_lift*` over compiled vmap, loop, and scan ZIR bytes.
probe_vmap(vmap_bs: [int], loop_bs: [int], scan_bs: [int], ad_func: int, ad_primal: int, ad_steps: int, ad_ckpt: int) -> Utf8String {
  self_ok = if run_vmap_batch_lift_self_tests() then "ok" else "fail";
  match decode_binary(vmap_bs, interner_new()) {
    #err(_) -> "dec_vmap_err",
    vf -> match decode_binary(loop_bs, interner_new()) {
      #err(_) -> "dec_loop_err",
      lf -> match decode_binary(scan_bs, interner_new()) {
        #err(_) -> "dec_scan_err",
        sf -> {
          cfg = batch_lift_config_default();
          site = ZirAdSite(
            func: ad_func,
            primal_func: ad_primal,
            kind: #grad,
            axis: 0,
            use_reals: false,
            kinks_zero: false,
            checkpoints: if ad_ckpt >= 0 then #some(ad_ckpt) else #none,
            steps: if ad_steps >= 0 then #some(ad_steps) else #none,
            lowered: false,
          );
          scan_m = sf[1] with { ad_sites = [site] };
          good_u: [ScanUnits] = [
            ScanUnits(
              func: ad_primal,
              state_in: phys_dim_meter(),
              state_out: phys_dim_meter(),
              objective: phys_dim_meter(),
              param: phys_dim_second(),
            ),
          ];
          bad_u: [ScanUnits] = [
            ScanUnits(
              func: ad_primal,
              state_in: phys_dim_meter(),
              state_out: phys_dim_second(),
              objective: phys_dim_meter(),
              param: phys_dim_second(),
            ),
          ];
          bad_rejected = match plan_scan_checkpoints(scan_m, cfg, bad_u) {
            #err(#unitMismatch(_, _)) -> true,
            _ -> false,
          };
          match plan_batch_lifts(vf[1], cfg) {
            #err(_) -> "vmap_plan_err",
            #ok(rv) -> match plan_batch_lifts(lf[1], cfg) {
              #err(_) -> "loop_plan_err",
              #ok(rl) -> match plan_scan_checkpoints(scan_m, cfg, good_u) {
                #err(_) -> "scan_plan_err",
                #ok(rs) -> match rv.plans[0] {
                  #outOfBounds -> "no_lift_plan",
                  plan -> {
                    x = loop i { initial .xs: [f64] = []; while i < 20; xs' = xs.push((f64(i) - 9.0) * 0.15); }.xs;
                    w = [0.25, -0.5, 0.75, 1.25, -0.1];
                    sq = (v: f64) -> v * v;
                    br = batched_contract_reference(x, w, 4, sq);
                    bl = batched_contract_lifted(plan, x, w, 4, sq);
                    xs = loop t { initial .out: [f64] = []; while t < 16; out' = out.push((f64(t) - 7.0) * 0.1); }.out;
                    (fg0, fg1) = scan_vjp_full_tape(0.9, 0.4, 1.5, 0.2, xs);
                    ck = match plan_revolve(xs.len, 3) {
                      #invalidRevolveBudget(_, _) -> #none,
                      #invalidRevolveSchedule(_) -> #none,
                      #invalidZir(_) -> #none,
                      #vjpError(_) -> #none,
                      #jvpError(_) -> #none,
                      rev -> scan_vjp_checkpointed(rev, 0.9, 0.4, 1.5, 0.2, xs),
                    };
                    match ck {
                      #none -> "ckpt_err",
                      #some((cg0, cg1)) -> if f64_to_bits(get_f64(br, 1, 0.0)) != f64_to_bits(get_f64(bl, 1, 0.0))
                        || f64_to_bits(fg0) != f64_to_bits(cg0)
                        || f64_to_bits(fg1) != f64_to_bits(cg1) { "ref_mismatch" } else {
                        bad_s = if bad_rejected then "true" else "false";
                        self_ok
                          ++ "|"
                          ++ rv.digest.to_hex
                          ++ "|"
                          ++ rl.digest.to_hex
                          ++ "|"
                          ++ rs.digest.to_hex
                          ++ "|"
                          ++ bad_s
                          ++ "|"
                          ++ int_dec_str(f64_to_bits(get_f64(bl, 1, 0.0)))
                          ++ "|"
                          ++ int_dec_str(f64_to_bits(cg0))
                          ++ "|"
                          ++ int_dec_str(f64_to_bits(cg1))
                      },
                    }
                  },
                },
              },
            },
          }
        },
      },
    },
  }
}
"#;

#[test]
fn selfhost_vmap_batch_lift_differential_parity() -> TestRes {
    let (vmap_mod, vmap_wire) = compile_to_wire("r10_sh_vmap.zed", programs::VMAP_SRC)?;
    let (loop_mod, loop_wire) = compile_to_wire("r10_sh_loop.zed", programs::VMAP_LOOP_SRC)?;
    let (scan_mod, scan_wire) = compile_to_wire("r10_sh_scan.zed", programs::SCAN_SRC)?;
    let expected = expected_vmap(&vmap_mod, &loop_mod, &scan_mod)?;
    let glue = wrap_glue(VMAP_GLUE_IMPORTS, VMAP_GLUE_DEFS);
    let oracle = Oracle::compile("r10_opt_vmap", &glue, &["probe_vmap"])?;
    let site = scan_mod.ad_sites.first().ok_or("missing AD site")?;
    let iv = |x: i64| Value::Int(Int::from(x));
    let args = [
        bytes_val(&vmap_wire),
        bytes_val(&loop_wire),
        bytes_val(&scan_wire),
        iv(i64::from(site.func.0)),
        iv(i64::from(site.primal_func.0)),
        iv(site.steps.map_or(-1, |s| i64::try_from(s).unwrap_or(-1))),
        iv(site
            .checkpoints
            .map_or(-1, |c| i64::try_from(c).unwrap_or(-1))),
    ];
    let got = oracle.call_str("probe_vmap", &args)?;
    assert_eq!(got, expected, "selfhost vmap_batch_lift drifted from Rust");

    let ws = StagedWorkspace::new("r10_opt_vmap_mut")?;
    ws.mutate(
        "vmap_batch_lift.zed",
        "lanes: max(1, config.lanes),",
        "lanes: min(1, max(1, config.lanes)),",
    )?;
    let mut_oracle = Oracle::compile_with_ws("r10_opt_vmap_mut", ws, &glue, &["probe_vmap"])?;
    let mut_got = mut_oracle.call_str("probe_vmap", &args)?;
    assert_ne!(
        mut_got, expected,
        "mutation negative control must change digest"
    );
    Ok(())
}
