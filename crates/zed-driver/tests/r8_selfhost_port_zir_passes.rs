//! Rust-to-Zed differential parity for the `zed/selfhost/zir/` passes: contification, Perceus RC
//! planning and balance checking, share analysis, forward and reverse automatic differentiation,
//! closure escape analysis, constructor-tail-recursion detection, keypath lineage, the module
//! summary, and the ported `zed-zir` unit tests. Each test compiles one small glue program so that
//! it loads only the modules it needs.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use std::error::Error;

use corpus::{Oracle, bytes_val, chain_module, decode, elaborated_text, fixture_texts};
use helpers::TestRes;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ClosureAllocMode, ConstVal, EdgeFact, JvpConfig, JvpError, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ShareRoots, VjpConfig, VjpResult, ZirModule, ZirType, analyze_frame_callables,
    analyze_share, build_zir_lineage, contify_module, detect_trmc_candidates, encode_binary,
    format_module, format_summary, gradient_module, jvp_module, parse_module, plan_module_rc,
    verify_rc_balance, verify_share_plan, vjp_module,
};

/// Imports shared by every binary-decoded pass glue (no `encode_binary` or `zir_error_show`).
const COMMON_IMPORTS: &str = "import intern.interner.{StringInterner, SymId, interner_intern, interner_new, interner_resolve_or_empty, sym_id};
import num.error.{int_dec_str};
import span.types.{span_synthetic};
import zir.codec_bin_dec.{decode_binary_impl};
import zir.error_show.{codec_error_show};
import zir.ir.{FuncDef, Node, Region, ZirModule};
import zir.ir_ops.{IdSpan};
";

/// Helpers shared by every binary-decoded pass glue.
const COMMON_DEFS: &str = r#"
/// Comma-terminated decimal list of [xs].
ints_csv(xs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < xs.len;
  out' = out ++ int_dec_str(xs[i] else #outOfBounds -> 0) ++ ",";
}.out;

/// Deterministic structural fingerprint of [m] (counts, functions, regions, node wiring, pools).
mod_fp(m: ZirModule, it: StringInterner) -> Utf8String = {
  ent = match m.entry { #none -> -1, #some(fid) -> fid };
  head = ints_csv([ent, m.funcs.len, m.regions.len, m.nodes.len, m.values.len, m.consts.len,
    m.value_pool.len, m.region_pool.len]);
  df = FuncDef(name: sym_id(0), body: 0, exported: false, span: span_synthetic());
  fs = loop i {
    initial .out = "";
    while i < m.funcs.len;
    f = m.funcs[i] else #outOfBounds -> df;
    ex = if f.exported then "1" else "0";
    out' = out ++ interner_resolve_or_empty(it, f.name) ++ ":" ++ int_dec_str(f.body) ++ ":" ++ ex ++ ";";
  }.out;
  dr = Region(kind: #function, params: [], nodes: [], results: []);
  rs = loop i {
    initial .out = "";
    while i < m.regions.len;
    r = m.regions[i] else #outOfBounds -> dr;
    out' = out ++ ints_csv([r.params.len, r.nodes.len, r.results.len]);
  }.out;
  dn = Node(region: 0, kind: #returnNode, inputs: IdSpan(start: 0, len: 0), outputs: IdSpan(start: 0, len: 0));
  ns = loop i {
    initial .out = "";
    while i < m.nodes.len;
    n = m.nodes[i] else #outOfBounds -> dn;
    out' = out ++ ints_csv([n.region, n.inputs.start, n.inputs.len, n.outputs.start, n.outputs.len]);
  }.out;
  head ++ "|" ++ fs ++ "|" ++ rs ++ "|" ++ ns ++ "|" ++ ints_csv(m.value_pool) ++ "|" ++ ints_csv(m.region_pool)
};

/// Interns `notDifferentiable`, the failure atom of the strict IEEE differentiation configs.
nd_sym(it: StringInterner) -> (StringInterner, SymId) = {
  r = interner_intern(it, "notDifferentiable");
  (r[0], r[1])
};
"#;

/// Assembles one glue program from probe-specific imports and definitions.
fn glue(imports: &str, defs: &str) -> String {
    format!(
        "//! Pass differential probes for the `zir` port.\n{COMMON_IMPORTS}\
         {imports}{COMMON_DEFS}{defs}\n/// Entry point required by the workspace loader.\n\
         main() -> int {{\n  1\n}}\n"
    )
}

/// Rust reference matching `mod_fp` field-for-field.
fn rust_mod_fp(m: &ZirModule, it: &Interner) -> String {
    let ent = m.entry.map_or(-1i64, |f| i64::from(f.0));
    let head = format!(
        "{ent},{},{},{},{},{},{},{},",
        m.funcs.len(),
        m.regions.len(),
        m.nodes.len(),
        m.values.len(),
        m.consts.len(),
        m.value_pool.len(),
        m.region_pool.len()
    );
    let mut fs = String::new();
    for f in m.funcs.values() {
        let nm = it.resolve_or_empty(f.name);
        let ex = if f.exported { "1" } else { "0" };
        fs += &format!("{nm}:{}:{ex};", f.body.0);
    }
    let mut rs = String::new();
    for r in m.regions.values() {
        rs += &csv([r.params.len(), r.nodes.len(), r.results.len()].map(|x| x as u64));
    }
    let mut ns = String::new();
    for n in m.nodes.values() {
        ns += &csv([
            u64::from(n.region.0),
            u64::from(n.inputs.start),
            u64::from(n.inputs.len),
            u64::from(n.outputs.start),
            u64::from(n.outputs.len),
        ]);
    }
    let vp = csv(m.value_pool.iter().map(|v| u64::from(v.0)));
    let rp = csv(m.region_pool.iter().map(|r| u64::from(r.0)));
    format!("{head}|{fs}|{rs}|{ns}|{vp}|{rp}")
}

/// Every corpus fixture plus programs with closures, constructor tail recursion, and float math.
fn pass_texts() -> Result<Vec<(String, String)>, Box<dyn Error>> {
    let extra = [
        (
            "closures",
            "//! Closures.\n\n/// Applies [f] to [x].\napply(f: int -> int, x: int) -> int = f(x);\n\n\
             /// Adds [k] through a lambda.\nadd_k(k: int, x: int) -> int = apply((y: int) -> y + k, x);\n",
        ),
        (
            "trmc",
            "//! Constructor-tail recursion.\n\n/// A list of integers.\n\
             type IntList = #nil | (int, IntList);\n\n/// Builds the list `n, n - 1, ..., 1`.\n\
             down(n: int) -> IntList = if n <= 0 then #nil else (n, down(n - 1));\n",
        ),
        (
            "math",
            "//! Float math.\n\n/// A smooth function of two arguments.\n\
             f(x: f64, y: f64) -> f64 = x * x * y + 3.0 * x - y / 2.0;\n\n/// Calls [f] twice.\n\
             g(x: f64) -> f64 = f(x, x + 1.0) * f(2.0, x);\n",
        ),
    ];
    let mut out = fixture_texts()?;
    for (name, src) in extra {
        out.push((name.to_owned(), elaborated_text(name, src)?));
    }
    Ok(out)
}

/// Comma-terminated decimal list, matching the glue's `ints_csv`.
fn csv<I: IntoIterator<Item = u64>>(xs: I) -> String {
    xs.into_iter().map(|x| format!("{x},")).collect()
}

/// Calls `probe` on every pass fixture (encoded canonically as binary bytes) and compares with `rust`.
fn check_all(o: &Oracle, probe: &str, rust: fn(&str) -> TestResString) -> TestRes {
    for (name, text) in &pass_texts()? {
        let (m, int) = decode(text)?;
        let wire = encode_binary(&m, &int)?;
        assert_eq!(
            o.call(probe, &[bytes_val(&wire)])?,
            Value::Str(rust(text)?),
            "[{probe} {name}]"
        );
    }
    Ok(())
}

/// Result type of the Rust reference renderers.
type TestResString = Result<String, Box<dyn Error>>;

const CONTIFY: &str = r#"
/// Contification stats and the contified module structural fingerprint.
probe_contify(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match contify_module(fx[1]) {
    #err(e) -> "err:" ++ zir_error_show(e),
    r -> {
      s = r[1];
      head = ints_csv([s.lambdas_inspected, s.lambdas_contified, s.single_call_inlined, s.join_points_lowered,
        s.recursive_lambdas_lowered, s.theta_loops_created, s.tail_calls_eliminated, s.lambdas_kept]);
      head ++ "|" ++ mod_fp(r[0], fx[0])
    },
  },
};
"#;

fn rust_contify(text: &str) -> TestResString {
    let (m, int) = decode(text)?;
    Ok(match contify_module(&m) {
        Err(e) => format!("err:{e}"),
        Ok((c, s)) => {
            let head = csv([
                s.lambdas_inspected,
                s.lambdas_contified,
                s.single_call_inlined,
                s.join_points_lowered,
                s.recursive_lambdas_lowered,
                s.theta_loops_created,
                s.tail_calls_eliminated,
                s.lambdas_kept,
            ]
            .map(|x| x as u64));
            format!("{head}|{}", rust_mod_fp(&c, &int))
        }
    })
}

#[test]
fn differential_contify() -> TestRes {
    let o = Oracle::compile(
        "contify",
        &glue(
            "import zir.contify.{contify_module};\nimport zir.error_show.{zir_error_show};\n",
            CONTIFY,
        ),
    )?;
    check_all(&o, "probe_contify", rust_contify)
}

const RC_PLAN: &str = r#"
/// Perceus RC plan op counts across decoded binary modules.
probe_rc_plan(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match plan_module_rc(fx[1]) {
    #err(e) -> "err:" ++ rc_plan_error_show(e),
    #ok(plan) -> {
      s = rc_plan_rc_stats(plan);
      ints_csv([s.dups, s.drops, s.reuses, s.restitutes, s.dismantle_takes, s.drop_residuals])
    },
  },
};
"#;

fn rust_rc_plan(text: &str) -> TestResString {
    let (m, _) = decode(text)?;
    Ok(match plan_module_rc(&m) {
        Err(e) => format!("err:{e}"),
        Ok(plan) => {
            let s = plan.rc_stats();
            csv([
                s.dups,
                s.drops,
                s.reuses,
                s.restitutes,
                s.dismantle_takes,
                s.drop_residuals,
            ]
            .map(|x| x as u64))
        }
    })
}

#[test]
fn differential_rc_plan() -> TestRes {
    let imports = "import zir.rc_insert.{plan_module_rc};\nimport zir.rc_model.{rc_plan_rc_stats};\n\
                   import zir.rc_model_show.{rc_plan_error_show};\n";
    let o = Oracle::compile("rc_plan", &glue(imports, RC_PLAN))?;
    check_all(&o, "probe_rc_plan", rust_rc_plan)
}

/// Builder-based RC plan + `verify_rc_balance` parity glue (no `codec_bin`, stays well under 60s in dev).
const RC_VERIFY_GLUE: &str = r#"//! Builder-based Perceus RC balance verification glue.
import intern.interner.{interner_intern, interner_new};
import num.error.{int_dec_str};
import span.types.{span_synthetic};
import zir.builder.{
  builder_begin_function,
  builder_create_region,
  builder_finish,
  builder_new,
  builder_set_entry,
  builder_set_region_results,
  param_spec_new,
};
import zir.builder_emit.{builder_emit_const, builder_emit_prim, builder_emit_theta};
import zir.facts.{edge_fact_typed};
import zir.rc_insert.{plan_module_rc};
import zir.rc_model.{rc_plan_rc_stats};
import zir.rc_model_show.{rc_plan_error_show};
import zir.rc_verify.{verify_rc_balance};

/// Builds a tuple+theta module via `zir.builder`, runs `plan_module_rc` + `verify_rc_balance`.
probe_rc_verify() -> Utf8String = {
  (_, nm) = interner_intern(interner_new(), "loop_rc");
  sp = span_synthetic();
  fi = edge_fact_typed(#int);
  fb = edge_fact_typed(#bool);
  ft = edge_fact_typed(#tuple([#int, #int]));
  match builder_begin_function(builder_new(), nm, [param_spec_new(fi)], true, sp) {
    #err(_) -> "bf",
    (b0, fid, rid, ps) -> {
      b1 = builder_set_entry(b0, fid);
      x = ps[0] else #outOfBounds -> 0;
      match builder_emit_const(b1, rid, #int(0), fi, sp) {
        #err(_) -> "c0",
        (b2, _, c0) -> match builder_emit_prim(b2, rid, #tupleMake, [c0, x], ft, sp) {
          #err(_) -> "tm0",
          (b3, _, t0) -> match builder_create_region(b3, #thetaBody, [param_spec_new(ft), param_spec_new(fi)]) {
            #err(_) -> "cr",
            (b4, tb, tp) -> {
              t_cur = tp[0] else #outOfBounds -> 0;
              i_cur = tp[1] else #outOfBounds -> 0;
              match builder_emit_prim(b4, tb, #tupleGet(0), [t_cur], fi, sp) {
                #err(_) -> "g0",
                (b5, _, a) -> match builder_emit_prim(b5, tb, #tupleGet(1), [t_cur], fi, sp) {
                  #err(_) -> "g1",
                  (b6, _, d) -> match builder_emit_prim(b6, tb, #add, [a, d], fi, sp) {
                    #err(_) -> "ad",
                    (b7, _, a2) -> match builder_emit_prim(b7, tb, #tupleMake, [a2, d], ft, sp) {
                      #err(_) -> "tm1",
                      (b8, _, nt) -> match builder_emit_const(b8, tb, #int(1), fi, sp) {
                        #err(_) -> "c1",
                        (b9, _, one) -> match builder_emit_prim(b9, tb, #sub, [i_cur, one], fi, sp) {
                          #err(_) -> "sb",
                          (b10, _, rem) -> match builder_emit_const(b10, tb, #int(0), fi, sp) {
                            #err(_) -> "cz",
                            (b11, _, cz) -> match builder_emit_prim(b11, tb, #gt, [rem, cz], fb, sp) {
                              #err(_) -> "gt",
                              (b12, _, cond) -> match builder_set_region_results(b12, tb, [cond, nt, rem]) {
                                #err(_) -> "srt",
                                b13 -> match builder_emit_theta(b13, rid, tb, [t0, x], [ft, fi], sp) {
                                  #err(_) -> "th",
                                  (b14, _, outs) -> {
                                    out0 = outs[0] else #outOfBounds -> 0;
                                    match builder_set_region_results(b14, rid, [out0]) {
                                      #err(_) -> "sr",
                                      b15 -> {
                                        m = builder_finish(b15);
                                        match plan_module_rc(m) {
                                          #err(e) -> "err:" ++ rc_plan_error_show(e),
                                          #ok(plan) -> {
                                            s = rc_plan_rc_stats(plan);
                                            v = match verify_rc_balance(m, plan) {
                                              #ok -> "ok",
                                              #err(e) -> rc_plan_error_show(e),
                                            };
                                            int_dec_str(s.dups) ++ "," ++ int_dec_str(s.drops) ++ ","
                                              ++ int_dec_str(s.reuses) ++ "," ++ int_dec_str(s.restitutes)
                                              ++ "," ++ int_dec_str(s.dismantle_takes) ++ ","
                                              ++ int_dec_str(s.drop_residuals) ++ ",|" ++ v
                                          },
                                        }
                                      },
                                    }
                                  },
                                },
                              },
                            },
                          },
                        },
                      },
                    },
                  },
                },
              }
            },
          },
        },
      }
    },
  }
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

#[test]
fn differential_rc_verify_balance() -> TestRes {
    let o = Oracle::compile("rc_verify", RC_VERIFY_GLUE)?;
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let ft = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        it.intern("loop_rc"),
        &[ParamSpec::new(fi.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), fi.clone(), sp)?;
    let (_, t0) = b.emit_prim(rid, PrimOp::TupleMake, &[c0, ps[0]], ft.clone(), sp)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(ft.clone()), ParamSpec::new(fi.clone())],
    )?;
    let (_, a) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[0]], fi.clone(), sp)?;
    let (_, d) = b.emit_prim(tb, PrimOp::TupleGet(1), &[tp[0]], fi.clone(), sp)?;
    let (_, a2) = b.emit_prim(tb, PrimOp::Add, &[a, d], fi.clone(), sp)?;
    let (_, nt) = b.emit_prim(tb, PrimOp::TupleMake, &[a2, d], ft.clone(), sp)?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), fi.clone(), sp)?;
    let (_, rem) = b.emit_prim(tb, PrimOp::Sub, &[tp[1], one], fi.clone(), sp)?;
    let (_, cz) = b.emit_const(tb, ConstVal::Int(Int::zero()), fi.clone(), sp)?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Gt, &[rem, cz], fb, sp)?;
    b.set_region_results(tb, &[cond, nt, rem])?;
    let (_, outs) = b.emit_theta(rid, tb, &[t0, ps[0]], &[ft, fi], sp)?;
    b.set_region_results(rid, &[outs[0]])?;
    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    let s = plan.rc_stats();
    let head = csv([
        s.dups,
        s.drops,
        s.reuses,
        s.restitutes,
        s.dismantle_takes,
        s.drop_residuals,
    ]
    .map(|x| x as u64));
    let v = verify_rc_balance(&m, &plan).map_or_else(|e| e.to_string(), |()| "ok".into());
    assert_eq!(o.call_str("probe_rc_verify", &[])?, format!("{head}|{v}"));
    Ok(())
}

const SHARE: &str = r#"
/// Share-analysis stats, plan digest, and the share-plan verdict for the default roots.
probe_share(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match analyze_share(fx[1], share_roots_new()) {
    #err(_) -> "err",
    #ok(plan) -> {
      s = share_plan_stats(plan, fx[1]);
      head = ints_csv([s.local_heap_values, s.shared_heap_values, s.scalar_values, s.promote_sites,
        s.parallel_regions, s.parallel_funcs]);
      v = match verify_share_plan(fx[1], share_roots_new(), plan) { #ok -> "ok", #err(_) -> "err" };
      head ++ "|" ++ plan.digest.to_hex ++ "|" ++ v
    },
  },
};
"#;

fn rust_share(text: &str) -> TestResString {
    let (m, _) = decode(text)?;
    let roots = ShareRoots::default();
    Ok(match analyze_share(&m, &roots) {
        Err(_) => "err".to_owned(),
        Ok(plan) => {
            let s = plan.stats(&m);
            let head = csv([
                s.local_heap_values,
                s.shared_heap_values,
                s.scalar_values,
                s.promote_sites,
                s.parallel_regions,
                s.parallel_funcs,
            ]
            .map(|x| x as u64));
            let v = if verify_share_plan(&m, &roots, &plan).is_ok() {
                "ok"
            } else {
                "err"
            };
            format!("{head}|{}|{v}", plan.digest.to_hex())
        }
    })
}

#[test]
fn differential_share_plan() -> TestRes {
    let imports = "import zir.share.{share_plan_stats, share_roots_new};\n\
                   import zir.share_analyze.{analyze_share};\nimport zir.share_verify.{verify_share_plan};\n";
    let o = Oracle::compile("share", &glue(imports, SHARE))?;
    check_all(&o, "probe_share", rust_share)
}

const JVP: &str = r#"
/// Forward-mode JVP stats and the transformed module structural fingerprint (strict IEEE config).
probe_jvp(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> {
    (it, sym) = nd_sym(fx[0]);
    match jvp_module(fx[1], jvp_config_strict_ieee(sym)) {
      #err(_) -> "err",
      #ok(r) -> {
        s = r.stats;
        head = ints_csv([s.funcs_transformed, s.regions_transformed, s.nodes_emitted, s.zero_tangents_elided,
          s.kinks_guarded]);
        head ++ "|" ++ mod_fp(r.module, it)
      },
    }
  },
};
"#;

fn rust_jvp(text: &str) -> TestResString {
    let (m, mut int) = decode(text)?;
    let sym = int.intern("notDifferentiable");
    Ok(match jvp_module(&m, &JvpConfig::strict_ieee(sym)) {
        Err(_) => "err".to_owned(),
        Ok(r) => {
            let s = &r.stats;
            let head = csv([
                s.funcs_transformed,
                s.regions_transformed,
                s.nodes_emitted,
                s.zero_tangents_elided,
                s.kinks_guarded,
            ]
            .map(|x| x as u64));
            format!("{head}|{}", rust_mod_fp(&r.module, &int))
        }
    })
}

#[test]
fn differential_jvp() -> TestRes {
    let imports =
        "import zir.ad_jvp.{jvp_module};\nimport zir.ad_jvp.types.{jvp_config_strict_ieee};\n";
    let o = Oracle::compile("jvp", &glue(imports, JVP))?;
    check_all(&o, "probe_jvp", rust_jvp)
}

const VJP_HELPER: &str = r#"
/// Renders a VJP result as its stats and transformed module structural fingerprint.
vjp_str(res: VjpRes, it: StringInterner) -> Utf8String = match res {
  #err(_) -> "err",
  #ok(r) -> {
    s = r.stats;
    head = ints_csv([s.funcs_transformed, s.regions_transformed, s.nodes_emitted, s.zero_cotangents_elided,
      s.kinks_guarded, s.theta_loops_linear, s.theta_loops_checkpointed, s.fanout_accumulations]);
    head ++ "|" ++ mod_fp(r.module, it)
  },
};
"#;

const VJP_ONLY: &str = r#"
/// Reverse-mode VJP of every function (strict IEEE config).
probe_vjp(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> {
    (it, sym) = nd_sym(fx[0]);
    vjp_str(vjp_module(fx[1], vjp_config_strict_ieee(sym)), it)
  },
};
"#;

const GRAD_ONLY: &str = r#"
/// Reverse-mode gradient of every function (strict IEEE config).
probe_grad(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> {
    (it, sym) = nd_sym(fx[0]);
    vjp_str(gradient_module(fx[1], vjp_config_strict_ieee(sym)), it)
  },
};
"#;

fn rust_vjp(text: &str, grad: bool) -> TestResString {
    let (m, mut int) = decode(text)?;
    let cfg = VjpConfig::strict_ieee(int.intern("notDifferentiable"));
    let res: Result<VjpResult, _> = if grad {
        gradient_module(&m, &cfg)
    } else {
        vjp_module(&m, &cfg)
    };
    Ok(match res {
        Err(_) => "err".to_owned(),
        Ok(r) => {
            let s = &r.stats;
            let head = csv([
                s.funcs_transformed,
                s.regions_transformed,
                s.nodes_emitted,
                s.zero_cotangents_elided,
                s.kinks_guarded,
                s.theta_loops_linear,
                s.theta_loops_checkpointed,
                s.fanout_accumulations,
            ]
            .map(|x| x as u64));
            format!("{head}|{}", rust_mod_fp(&r.module, &int))
        }
    })
}

#[test]
fn differential_vjp() -> TestRes {
    let imports = "import zir.ad_vjp.{vjp_module};\nimport zir.ad_vjp.types.{VjpRes, vjp_config_strict_ieee};\n";
    let o = Oracle::compile("vjp", &glue(imports, &format!("{VJP_HELPER}{VJP_ONLY}")))?;
    for (name, text) in &pass_texts()? {
        let (m, int) = decode(text)?;
        let wire = encode_binary(&m, &int)?;
        assert_eq!(
            o.call("probe_vjp", &[bytes_val(&wire)])?,
            Value::Str(rust_vjp(text, false)?),
            "[{name} vjp]"
        );
    }
    Ok(())
}

#[test]
fn differential_gradient() -> TestRes {
    let imports = "import zir.ad_vjp.{gradient_module};\nimport zir.ad_vjp.types.{VjpRes, vjp_config_strict_ieee};\n";
    let o = Oracle::compile("grad", &glue(imports, &format!("{VJP_HELPER}{GRAD_ONLY}")))?;
    for (name, text) in &pass_texts()? {
        let (m, int) = decode(text)?;
        let wire = encode_binary(&m, &int)?;
        assert_eq!(
            o.call("probe_grad", &[bytes_val(&wire)])?,
            Value::Str(rust_vjp(text, true)?),
            "[{name} grad]"
        );
    }
    Ok(())
}

const REUSE: &str = r#"
/// Renders one escape summary.
summary_str(s: FuncEscapeSummary) -> Utf8String = ints_csv([s.func, s.param_count, s.nonescaping_fn_params]) ++ ";";

/// Renders one frame-callable site.
site_str(s: FrameCallableSite) -> Utf8String = {
  mode = match s.alloc_mode { #heapRc -> "heap", #frameCallable -> "frame" };
  sent = match s.refcount_sentinel { #none -> "-", #some(v) -> int_dec_str(v) };
  ints_csv([s.region, s.lambda_node, s.lambda_value]) ++ mode ++ "," ++ sent ++ ";"
};

/// Escape summaries and frame-callable sites of the closure escape analysis.
probe_escape(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match analyze_frame_callables(fx[1]) {
    #err(_) -> "err",
    a -> {
      sums = loop i {
        initial .out = "";
        while i < a[0].len;
        out' = out ++ match a[0][i] { #outOfBounds -> "oob", s -> summary_str(s) };
      }.out;
      sites = loop i {
        initial .out = "";
        while i < a[1].len;
        out' = out ++ match a[1][i] { #outOfBounds -> "oob", s -> site_str(s) };
      }.out;
      sums ++ "|" ++ sites
    },
  },
};

/// Renders one constructor-tail-recursion candidate.
trmc_str(c: TrmcCandidate) -> Utf8String = ints_csv([c.func, c.gamma_node, c.recursive_branch_index,
  c.recursive_call_node, c.constructor_node, c.hole_field_index]) ++ ";";

/// Constructor-tail-recursion candidates.
probe_trmc(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> {
    cs = detect_trmc_candidates(fx[1]);
    loop i {
      initial .out = "";
      while i < cs.len;
      out' = out ++ match cs[i] { #outOfBounds -> "oob", c -> trmc_str(c) };
    }.out
  },
};
"#;

fn rust_escape(text: &str) -> TestResString {
    let (m, _) = decode(text)?;
    Ok(match analyze_frame_callables(&m) {
        Err(_) => "err".to_owned(),
        Ok((sums, sites)) => {
            let mut out = String::new();
            for s in &sums {
                let row = [
                    u64::from(s.func.0),
                    u64::from(s.param_count),
                    s.nonescaping_fn_params,
                ];
                out += &format!("{};", csv(row));
            }
            out.push('|');
            for s in &sites {
                let ids = csv([s.region.0, s.lambda_node.0, s.lambda_value.0].map(u64::from));
                let mode = match s.alloc_mode {
                    ClosureAllocMode::HeapRc => "heap",
                    ClosureAllocMode::FrameCallable => "frame",
                };
                let sent = s
                    .refcount_sentinel
                    .map_or_else(|| "-".to_owned(), |v| v.to_string());
                out += &format!("{ids}{mode},{sent};");
            }
            out
        }
    })
}

fn rust_trmc(text: &str) -> TestResString {
    let (m, _) = decode(text)?;
    let mut out = String::new();
    for c in detect_trmc_candidates(&m) {
        let ids = [
            c.func.0,
            c.gamma_node.0,
            c.recursive_branch_index,
            c.recursive_call_node.0,
        ];
        let ids = ids
            .into_iter()
            .chain([c.constructor_node.0, c.hole_field_index]);
        out += &format!("{};", csv(ids.map(u64::from)));
    }
    Ok(out)
}

#[test]
fn differential_closure_escape_and_trmc() -> TestRes {
    let imports = "import zir.reuse_loop_escape.{analyze_frame_callables};\n\
                   import zir.reuse_loop_trmc.{detect_trmc_candidates};\n\
                   import zir.reuse_loop_types.{FrameCallableSite, FuncEscapeSummary, TrmcCandidate};\n";
    let o = Oracle::compile("reuse", &glue(imports, REUSE))?;
    check_all(&o, "probe_escape", rust_escape)?;
    check_all(&o, "probe_trmc", rust_trmc)?;
    // The constructor-tail-recursive fixture must yield a candidate, so the comparison is not vacuous.
    let (_, down) = pass_texts()?
        .into_iter()
        .find(|(n, _)| n == "trmc")
        .ok_or("no trmc fixture")?;
    assert!(
        !rust_trmc(&down)?.is_empty(),
        "trmc fixture has no candidate"
    );
    Ok(())
}

const LINEAGE: &str = r#"
/// Keypath lineage size of decoded binary module.
probe_lineage(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  fx -> match build_zir_lineage(fx[1], fx[0]) {
    #err(e) -> "err:" ++ zir_error_show(e),
    l -> int_dec_str(l.entries.len),
  },
};
"#;

/// Builder-based `zir.pretty.format_summary` glue (zero `codec_bin`, stays ~20s in dev).
const SUMMARY_BUILDER_GLUE: &str = r#"//! Builder-based pretty summary differential probe.
import intern.interner.{interner_intern, interner_new};
import num.float.{canon_f64_from_bits};
import span.types.{span_synthetic};
import zir.builder.{
  builder_begin_function,
  builder_finish,
  builder_new,
  builder_set_region_results,
  param_spec_new,
};
import zir.builder_emit.{builder_emit_const, builder_emit_prim};
import zir.codec_text_float_parse.{parse_f64_token};
import zir.error_show.{codec_error_show};
import zir.facts.{edge_fact_typed};
import zir.pretty.{format_summary};

/// Builds `chain(x) = (x + x) + x` with unused `0.01` constant and formats its module summary.
probe_summary_chain(n: int) -> Utf8String = {
  (it, nm) = interner_intern(interner_new(), "chain");
  sp = span_synthetic();
  fi = edge_fact_typed(#int);
  ff = edge_fact_typed(#f64);
  f01 = match parse_f64_token("0.01") { #invalid -> canon_f64_from_bits(0), c -> c };
  match builder_begin_function(builder_new(), nm, [param_spec_new(fi)], true, sp) {
    #err(_) -> "bf",
    (b0, _, body, ps) -> {
      x = ps[0] else #outOfBounds -> 0;
      match builder_emit_const(b0, body, #f64(f01), ff, sp) {
        #err(_) -> "ec",
        (b1, _, _) -> {
          st = loop i {
            initial .b = b1;
            initial .acc = x;
            initial .ok = true;
            while i < n && ok;
            step = builder_emit_prim(b, body, #add, [acc, x], fi, sp);
            b' = match step { #err(_) -> b, (b_next, _, _) -> b_next };
            acc' = match step { #err(_) -> acc, (_, _, a_next) -> a_next };
            ok' = match step { #err(_) -> false, (_, _, _) -> true };
          };
          if !st.ok then "pr" else match builder_set_region_results(st.b, body, [st.acc]) {
            #err(_) -> "sr",
            b_end -> match format_summary(builder_finish(b_end), it) {
              #err(e) -> "err:" ++ codec_error_show(e),
              s -> s,
            },
          }
        },
      }
    },
  }
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

/// Text facade (`zir.pretty.{format_module, parse_module}`) differential probe (zero `codec_bin`).
const PRETTY_TEXT_GLUE: &str = r#"//! Pretty facade format/parse differential probe.
import intern.interner.{interner_new};
import zir.error_show.{codec_error_show};
import zir.pretty.{format_module, parse_module};

/// Parses canonical ZIR text through `parse_module` and reprints it through `format_module`.
probe_pretty_rt(text: Utf8String) -> Utf8String = match parse_module(text, interner_new()) {
  #err(e) -> "err:" ++ codec_error_show(e),
  (it, m) -> match format_module(m, it) { #err(e) -> "enc:" ++ codec_error_show(e), s -> s },
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

fn rust_lineage(text: &str) -> TestResString {
    let (m, int) = decode(text)?;
    Ok(build_zir_lineage(&m, &int).map_or_else(|e| format!("err:{e}"), |l| l.len().to_string()))
}

#[test]
fn differential_lineage() -> TestRes {
    let imports = "import zir.error_show.{zir_error_show};\nimport zir.keypath_lineage.{build_zir_lineage};\n";
    let o = Oracle::compile("lineage", &glue(imports, LINEAGE))?;
    check_all(&o, "probe_lineage", rust_lineage)
}

#[test]
fn differential_summary() -> TestRes {
    let o = Oracle::compile("summary", SUMMARY_BUILDER_GLUE)?;
    for n in [1usize, 4, 8] {
        let (m, int) = chain_module(n)?;
        let want = format_summary(&m, &int).unwrap_or_else(|e| format!("err:{e}"));
        assert_eq!(
            o.call("probe_summary_chain", &[Value::Int(Int::from(n as i64))])?,
            Value::Str(want),
            "[summary chain{n}]"
        );
    }
    Ok(())
}

#[test]
fn differential_pretty_format_and_parse() -> TestRes {
    let o = Oracle::compile("pretty_rt", PRETTY_TEXT_GLUE)?;
    let texts = fixture_texts()?;
    for (name, text) in &texts[..4] {
        let mut int = Interner::new();
        let m = parse_module(text, &mut int)?;
        let want = format_module(&m, &int)?;
        assert_eq!(o.call_str("probe_pretty_rt", &[text])?, want, "[{name}]");
    }
    Ok(())
}

/// Runs the Zed ports of the `zed-zir` unit tests; each returns `true` when its checks pass.
const UNIT_TESTS: &str = r#"//! Runs the ported unit tests.
import zir.hash.scc_dead_tests.{
  collect_used_outside_region_marks_exact_cross_region_escapes,
  dead_peer_outside_region_escape_sets_complex_without_child_walk,
};
import zir.rc_reuse_tests.{
  remove_indices_compacts_unsorted_and_duplicate_positions_in_one_pass,
  reuse_pool_skips_live_inputs_preserves_lifo_and_handles_stamp_wrap,
  zero_mask_residual_is_childless_only_for_a_statically_unique_shell,
};
import zir.remap_emit.sign_tests.{
  a_power_needs_a_lambda_with_an_integer_or_tuple_key,
  component_power_needs_its_own_projection_domain,
  invalid_or_dynamic_projections_cannot_supply_a_group_domain,
  omitted_and_packed_groups_require_unambiguous_evidence,
  only_uniform_tuple_unions_share_coordinate_indices,
};

/// Bitmask of passing ported unit tests across `scc_dead_tests`, `rc_reuse_tests`, and `sign_tests`.
probe_units() -> int = {
  b0 = if collect_used_outside_region_marks_exact_cross_region_escapes() then 1 else 0;
  b1 = if dead_peer_outside_region_escape_sets_complex_without_child_walk() then 2 else 0;
  b2 = if reuse_pool_skips_live_inputs_preserves_lifo_and_handles_stamp_wrap() then 4 else 0;
  b3 = if remove_indices_compacts_unsorted_and_duplicate_positions_in_one_pass() then 8 else 0;
  b4 = if component_power_needs_its_own_projection_domain() then 16 else 0;
  b5 = if only_uniform_tuple_unions_share_coordinate_indices() then 32 else 0;
  b6 = if omitted_and_packed_groups_require_unambiguous_evidence() then 64 else 0;
  b7 = if a_power_needs_a_lambda_with_an_integer_or_tuple_key() then 128 else 0;
  b8 = if invalid_or_dynamic_projections_cannot_supply_a_group_domain() then 256 else 0;
  b9 = if zero_mask_residual_is_childless_only_for_a_statically_unique_shell() then 512 else 0;
  b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

#[test]
fn ported_zir_unit_tests_pass() -> TestRes {
    let o = Oracle::compile("units", UNIT_TESTS)?;
    assert_eq!(o.call("probe_units", &[])?, Value::Int(Int::from(1023i64)));
    Ok(())
}

#[test]
fn regression_ad_jvp_rejects_par_bool_and_unmapped_values() -> TestRes {
    // 1. Valid ZIR module with a pure `ParBool` node: both Rust & Zed JVP must fail closed!
    let mut it = Interner::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (f0, r0, ps) = mb.begin_function(
        it.intern("par_jvp"),
        &[ParamSpec::new(bool_f.clone())],
        true,
        sp,
    )?;
    let (br0, bp0) =
        mb.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bool_f.clone())])?;
    mb.set_region_results(br0, &[bp0[0]])?;
    let (br1, bp1) =
        mb.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bool_f.clone())])?;
    mb.set_region_results(br1, &[bp1[0]])?;
    let (_, pb_out) = mb.emit_par_bool(
        r0,
        zed_zir::ParBoolOp::And,
        false,
        &[ps[0]],
        &[br0, br1],
        bool_f,
        sp,
    )?;
    mb.set_region_results(r0, &[pb_out])?;
    mb.set_entry(f0);
    let m = mb.finish();
    zed_zir::validate_module(&m)?;
    let cfg = JvpConfig::strict_ieee(it.intern("notDifferentiable"));
    let rust_err = jvp_module(&m, &cfg).expect_err("Rust jvp_module must reject ParBool");
    let want_par = "parallel structured control nodes are not supported in forward-mode JVP";
    assert!(
        matches!(rust_err, JvpError::MalformedOperand { reason, .. } if reason == want_par),
        "unexpected Rust JVP error: {rust_err:?}"
    );
    let wire = encode_binary(&m, &it)?;
    let jvp_err_glue = glue(
        "import zir.ad_jvp.{jvp_module};\n\
         import zir.ad_jvp.analyze_kink.{KinkAnalysis};\n\
         import zir.ad_jvp.state.{jvp_check_mapped_val, jvp_state_init};\n\
         import zir.ad_jvp.types.{jvp_config_strict_ieee};\n",
        r#"
/// Verifies `jvp_module` rejects `ParBool` and `jvp_check_mapped_val` latches unmapped operands.
probe_jvp_hardening(bs: [int]) -> Utf8String = match decode_binary_impl(bs, interner_new()) {
  #err(e) -> "dec:" ++ codec_error_show(e),
  fx -> {
    (_, nd) = nd_sym(fx[0]);
    cfg = jvp_config_strict_ieee(nd);
    par_msg = match jvp_module(fx[1], cfg) {
      #err(#malformedOperand(me)) -> me.reason,
      #err(_) -> "other_err",
      #ok(_) -> "ok",
    };
    k = KinkAnalysis(region_may_kink: [], func_may_kink: [], func_in_kink: [], slice_has_kinks: false);
    st1 = jvp_check_mapped_val(jvp_state_init(fx[1], cfg, k), 99, 7);
    unm_msg = match st1.builder.first_err {
      #some(#malformedOperand(me)) -> me.reason,
      _ -> "none",
    };
    par_msg ++ "|" ++ unm_msg
  },
};
"#,
    );
    let o = Oracle::compile("jvp_hardening", &jvp_err_glue)?;
    assert_eq!(
        o.call("probe_jvp_hardening", &[bytes_val(&wire)])?,
        Value::Str(format!("{want_par}|unmapped source value in JVP"))
    );
    Ok(())
}
