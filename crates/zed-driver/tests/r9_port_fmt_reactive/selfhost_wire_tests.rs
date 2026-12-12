//! Live Rust-vs-Zed differential parity tests for:
//! 1. Upgraded 27-keyword standalone `zed/bootstrap_full/compiler/format.zed` (all 27 Zed keywords,
//!    multi-char operators, `DotAssign` `if..then..else`, bare `x = e;`, dot-exposed `.x = e;`, punning);
//! 2. Real finalized `zed/selfhost/` wiring bridges under `zed/bootstrap_full/`:
//!    - `compiler/format/selfhost_wire.zed` -> `zed/selfhost/syntax/format/{canon,comment_reflow}.zed`
//!    - `compiler/reactive/selfhost_wire.zed` -> `zed/selfhost/{stage/reactive,opt/hoist}.zed`
//!    - `rt/reactive_dag/selfhost_wire.zed` -> `zed/selfhost/rt/reactive_dag.zed`
//!    - `rt/retained_port/selfhost_wire.zed` -> `zed/selfhost/rt/retained_port.zed`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, RunConfig, SyntaxMode, compile_source_with_mode,
    compile_workspace_file, kernel_to_word, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, run_jit, word_to_kernel,
};
use zed_kernel::Value;
use zed_opt::hoist::{HoistDirective, HoistKind, HoistPlan, hoist_invariant_subgraphs};
use zed_rt::retained_port::{
    PortId, PortRetentionProfile, PortSafety, PortSiteCandidate, PortStratum, SiteId,
    plan_port_retention,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_stage::reactive::{ReactivityProfile, WaveRootSpec, plan_reactivity};
use zed_syntax::format::{format_source_canonical_with_mode, reflow_comment_block};
use zed_zir::{NodeId, ValueId, encode_binary};

use super::{JitRunner, TempDirGuard, TestRes, bytes_lit, read_zed, strip_main};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dot_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let tgt = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_dir_recursive(&p, &tgt)?;
        } else {
            fs::copy(&p, &tgt)?;
        }
    }
    Ok(())
}

fn stage_selfhost_with_bridge(
    tag: &str,
    pkgs: &[&str],
    bridges: &[(&str, &str)],
    entry_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let sh = repo_root().join("zed/selfhost");
    fs::copy(sh.join("zed.manifest"), tmp.path().join("zed.manifest"))?;
    for &pkg in pkgs {
        copy_dir_recursive(&sh.join(pkg), &tmp.path().join(pkg))?;
    }
    for &(dst_rel, src_rel) in bridges {
        let dst = tmp.path().join(dst_rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&dst, read_zed(src_rel)?)?;
    }
    let entry = tmp.path().join("wire_entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

fn eval_ws_value(tag: &str, entry: &Path) -> Result<Value, Box<dyn Error>> {
    let loaded = load_workspace_from_file(entry, &dot_pkg())?;
    assert!(
        !loaded.has_errors(),
        "[{tag}] workspace load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] leaked RtHeap");
    Ok(val)
}

#[test]
fn standalone_format_27_keywords_and_dot_assign_parity() -> TestRes {
    let all_kws = "local if else then struct div mod type import match loop initial while until break return for in where with is not as into true false interface";
    let all_ops = "== != <= >= -> && || ++ ..= ..< .. <- :: >< [ ] . @ '";
    let dot_src =
        "mk(a: int, b: int) {\n  x = a + 1;\n  .val = if x > 0 then g(a: a, b: 1) else 0;\n}\n";
    let rust_dot = format_source_canonical_with_mode(FileId(0), dot_src, SyntaxMode::DotAssign)?;
    let mut src = strip_main(&read_zed("zed/bootstrap_full/compiler/format.zed")?);
    src.push_str(&format!(
        "\ntest_kw_kinds() -> Vec(int) = fmt_lex({}).kinds;\n\
         test_op_kinds() -> Vec(int) = fmt_lex({}).kinds;\n\
         test_dot_out() -> Vec(int) = fmt_format_canonical({}).out;\n\
         test_dot_meta() -> Vec(int) = {{ r = fmt_format_canonical({}); [fmt_keyword_count(), fmt_canon_line_width(), r.status, r.changed] }};\n\
         main() -> int = 0;\n",
        bytes_lit(all_kws),
        bytes_lit(all_ops),
        bytes_lit(dot_src),
        bytes_lit(dot_src),
    ));
    let mut jit = JitRunner::compile("test_fmt_27kw.zed", &src)?;
    assert_eq!(
        jit.ints("test_kw_kinds", &[])?,
        vec![
            5, 6, 7, 8, 9, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50,
            51, 52, 53, 54, 0
        ]
    );
    assert_eq!(
        jit.ints("test_op_kinds", &[])?,
        vec![
            18, 19, 21, 23, 28, 29, 30, 60, 61, 62, 63, 64, 65, 66, 55, 56, 57, 58, 59, 0
        ]
    );
    assert_eq!(jit.bytes_str("test_dot_out", &[])?, rust_dot.formatted);
    assert_eq!(jit.ints("test_dot_meta", &[])?, vec![27, 110, 0, 1]);
    Ok(())
}

#[test]
fn real_selfhost_format_wire_byte_for_byte_parity_on_multiconstruct_zed() -> TestRes {
    let cases: &[(&str, bool)] = &[
        (
            "//! Doc header\nstruct Pt { x: int, y: int }\ntype N = int[0..=15];\nmk(a:int,b:int){h=a+b;.sum=if h>0 then Pt(x:a,y:b).x else 0;}\n",
            true,
        ),
        (
            "f(xs:[int],i:int)->int{v=xs[i] else #outOfBounds->0;match v{0->1,(1|2)->2,k->k*3}}\n",
            true,
        ),
        (
            "sum_evens(n:int)->int=loop i{initial acc=0;while i<n;if i mod 2==0{acc'=acc+i;};acc'};\n",
            true,
        ),
        (
            "g(a:int)->int={local t=(a*3);if t>10 {t+1} else {t-1}};\n",
            false,
        ),
    ];
    let entry_src = r#"
import bf_fmt_wire.{bf_fmt_canon, bf_fmt_reflow_comment, bf_fmt_tree_batch, bf_fmt_verify_ast};

probe_canon(src: Utf8String, is_dot: bool) -> (int, bool, Utf8String) {
  r = bf_fmt_canon(src, is_dot);
  (r.status, r.changed, r.formatted)
}

probe_extra() -> (int, int, int, Utf8String) {
  bad_ast = bf_fmt_verify_ast("f(x: int) -> int = x + 1;\n", "f(x: int) -> int = x + 2;\n");
  bad_syn = bf_fmt_canon("f(x: int -> = +++ ;", true).status;
  reflow = bf_fmt_reflow_comment("///", ["hello   world", "from zed formatter"], 0, 24);
  batch = bf_fmt_tree_batch(["f(x:int)->int=x+1;", "broken(->"], true);
  r0 = reflow[0] else #outOfBounds -> "";
  r1 = reflow[1] else #outOfBounds -> "";
  (bad_ast, bad_syn, batch.files_ok * 10 + batch.files_failed, r0 ++ "\n" ++ r1)
}

main() -> int = 0;
"#;
    let (_tmp, entry) = stage_selfhost_with_bridge(
        "wire_fmt",
        &["span", "intern", "hash", "ds", "syntax"],
        &[(
            "bf_fmt_wire.zed",
            "zed/bootstrap_full/compiler/format/selfhost_wire.zed",
        )],
        entry_src,
    )?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg())?;
    assert!(
        !loaded.has_errors(),
        "wire_fmt load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let unit = compile_source_with_mode(
        "wire_fmt_linked",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym_c = unit
        .interner
        .get("probe_canon")
        .ok_or("missing probe_canon")?;
    let sym_e = unit
        .interner
        .get("probe_extra")
        .ok_or("missing probe_extra")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for &(src, is_dot) in cases {
        let mode = if is_dot {
            SyntaxMode::DotAssign
        } else {
            SyntaxMode::Legacy
        };
        let rust_out = format_source_canonical_with_mode(FileId(0), src, mode)?;
        let w_src = kernel_to_word(&mut ctx, &Value::Str(src.to_owned()))?;
        let w_dot = OwnedWord::bool(is_dot);
        let out = jit.call_by_name_owned(sym_c, &mut ctx, &[&w_src, &w_dot])?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out)?;
        ctx.heap.release(w_src)?;
        assert_eq!(
            val,
            Value::Tuple(vec![
                Value::Int(0.into()),
                Value::Bool(rust_out.changed),
                Value::Str(rust_out.formatted.clone()),
            ])
        );
        // Verify 0-drift idempotence on the formatted output too.
        let w_f = kernel_to_word(&mut ctx, &Value::Str(rust_out.formatted.clone()))?;
        let out2 = jit.call_by_name_owned(sym_c, &mut ctx, &[&w_f, &w_dot])?;
        let val2 = word_to_kernel(&ctx, out2.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out2)?;
        ctx.heap.release(w_f)?;
        assert_eq!(
            val2,
            Value::Tuple(vec![
                Value::Int(0.into()),
                Value::Bool(false),
                Value::Str(rust_out.formatted),
            ])
        );
    }
    let rust_reflow = reflow_comment_block("///", &["hello   world", "from zed formatter"], 0, 24);
    let extra_w = jit.call_by_name_owned(sym_e, &mut ctx, &[])?;
    let extra = word_to_kernel(&ctx, extra_w.as_ref(&ctx.heap)?)?;
    ctx.heap.release(extra_w)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(
        extra,
        Value::Tuple(vec![
            Value::Int(3.into()),
            Value::Int(1.into()),
            Value::Int(11.into()),
            Value::Str(rust_reflow.join("\n")),
        ])
    );
    Ok(())
}

#[test]
fn real_selfhost_reactive_hoist_rdag_and_retained_port_wire_parity() -> TestRes {
    // 1. Compile a real Zed program to ZIR, serialize via `encode_binary`, and compare
    //    `zed/bootstrap_full/compiler/reactive/selfhost_wire.zed` against Rust `plan_reactivity` + `hoist_invariant_subgraphs`!
    let prog = "main(x: int) -> int = loop i {\n  initial acc = 0;\n  while i < 8;\n  acc' = acc + x + (2 * 3);\n  acc'\n};\n";
    let compiled = compile_source_with_mode(
        "wire_zir_sample",
        prog,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let elab = compiled.elaborated().ok_or("missing elab")?;
    let bin_bytes = encode_binary(&elab.module, &compiled.interner)?;
    let r_spec = WaveRootSpec::default();
    let r_plan = plan_reactivity(&elab.module, &r_spec, &ReactivityProfile::balanced())?;
    let r_hoist = hoist_invariant_subgraphs(
        &elab.module,
        &HoistPlan {
            directives: vec![HoistDirective {
                node: NodeId(0),
                kind: HoistKind::InitOnce,
            }],
            ..HoistPlan::default()
        },
    )?;

    let bytes_str = bin_bytes
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let react_entry = format!(
        "import bf_react_wire.{{bf_hoist_zir_bin, bf_reactive_plan_zir_bin}};\n\
         import opt.hoist.model.{{HoistDirective}};\n\
         main() -> (bool, int, Utf8String, bool, int, Utf8String) {{\n\
           bs = [{bytes_str}];\n\
           rp = bf_reactive_plan_zir_bin(bs, 1, -1, -1);\n\
           hp = bf_hoist_zir_bin(bs, [HoistDirective(node: 0, kind: #initOnce)]);\n\
           (rp.ok, rp.node_count, rp.digest_hex, hp.ok, hp.refusal_tags.len, hp.digest_hex)\n\
         }}\n"
    );
    let (_tmp_r, entry_r) = stage_selfhost_with_bridge(
        "wire_react_hoist",
        &[
            "span", "intern", "hash", "ds", "num", "diag", "domains", "zir", "stage", "opt",
        ],
        &[(
            "bf_react_wire.zed",
            "zed/bootstrap_full/compiler/reactive/selfhost_wire.zed",
        )],
        &react_entry,
    )?;
    let got_rh = eval_ws_value("wire_react_hoist", &entry_r)?;
    assert_eq!(
        got_rh,
        Value::Tuple(vec![
            Value::Bool(true),
            Value::Int((elab.module.nodes.len() as i64).into()),
            Value::Str(r_plan.plan_digest.to_hex()),
            Value::Bool(true),
            Value::Int((r_hoist.report.refusals.len() as i64).into()),
            Value::Str(r_hoist.report.hoist_digest.to_hex()),
        ])
    );

    // 2. Real `zed/bootstrap_full/rt/{reactive_dag,retained_port}/selfhost_wire.zed` parity!
    let rust_cands = vec![
        PortSiteCandidate {
            site_id: SiteId(1),
            port_id: PortId(1),
            adapter_verified: true,
            static_stratum: PortStratum::Static,
            dynamic_stratum: PortStratum::WaveReactive(0),
            hot_stratum: PortStratum::HotTransient,
            safety: PortSafety::Clean,
            expected_waves: 64,
            change_prob_ppm: 250_000,
            cost_immediate: 800,
            cost_retain: 200,
            cost_patch: 30,
            cost_invoke: 15,
            resource_cost: 64,
        },
        PortSiteCandidate {
            site_id: SiteId(2),
            port_id: PortId(2),
            adapter_verified: true,
            static_stratum: PortStratum::InitOnce,
            dynamic_stratum: PortStratum::WaveReactive(0),
            hot_stratum: PortStratum::HotTransient,
            safety: PortSafety::SecretOrCryptosafe,
            expected_waves: 64,
            change_prob_ppm: 250_000,
            cost_immediate: 900,
            cost_retain: 200,
            cost_patch: 30,
            cost_invoke: 15,
            resource_cost: 64,
        },
    ];
    let rust_rp = plan_port_retention(&rust_cands, PortRetentionProfile::balanced());
    let rust_rp_dig: Vec<Value> = rust_rp
        .plan_digest
        .iter()
        .map(|&b| Value::Int(i64::from(b).into()))
        .collect();

    let rt_entry = r#"
import bf_rdag_wire.{bf_rdag_build_cutoff_chain, bf_rdag_err_code, bf_rdag_eval_wave, bf_rdag_release};
import bf_rport_wire.{bf_rport_plan_retention};
import rt.reactive_dag.{ReactiveDag};
import rt.retained_port_types.{PortSiteCandidate, PortStratum};

main() -> (int, int, int, int, int, [int]) {
  cands = [
    PortSiteCandidate(site_id: 1, port_id: 1, adapter_verified: true, static_stratum: PortStratum(tier: 0, depth: 0), dynamic_stratum: PortStratum(tier: 3, depth: 0), hot_stratum: PortStratum(tier: 4, depth: 0), safety: #clean, expected_waves: 64, change_prob_ppm: 250000, cost_immediate: 800, cost_retain: 200, cost_patch: 30, cost_invoke: 15, resource_cost: 64),
    PortSiteCandidate(site_id: 2, port_id: 2, adapter_verified: true, static_stratum: PortStratum(tier: 1, depth: 0), dynamic_stratum: PortStratum(tier: 3, depth: 0), hot_stratum: PortStratum(tier: 4, depth: 0), safety: #secret, expected_waves: 64, change_prob_ppm: 250000, cost_immediate: 900, cost_retain: 200, cost_patch: 30, cost_invoke: 15, resource_cost: 64),
  ];
  rp = bf_rport_plan_retention(cands, 1);
  match bf_rdag_build_cutoff_chain(8) {
    (dag0 is ReactiveDag) -> match bf_rdag_eval_wave(dag0, [(20, 99)]) {
      (dag1, out1, tel1) -> {
        init_err = match bf_rdag_eval_wave(dag1, [(10, 1)]) {
          (_, _, _) -> 0,
          e -> bf_rdag_err_code(e),
        };
        dag2 = bf_rdag_release(dag1);
        rel_err = match bf_rdag_eval_wave(dag2, [(20, 1)]) {
          (_, _, _) -> 0,
          e -> bf_rdag_err_code(e),
        };
        o0 = out1[0] else #outOfBounds -> -1;
        (o0, tel1.cutoff_hits, init_err, rel_err, rp.retained_site_count, rp.plan_digest)
      },
      e -> (bf_rdag_err_code(e), 0, 0, 0, 0, []),
    },
    e -> (bf_rdag_err_code(e), 0, 0, 0, 0, []),
  }
}
"#;
    let (_tmp_rt, entry_rt) = stage_selfhost_with_bridge(
        "wire_rt_rdag_rport",
        &["hash", "rt"],
        &[
            (
                "bf_rdag_wire.zed",
                "zed/bootstrap_full/rt/reactive_dag/selfhost_wire.zed",
            ),
            (
                "bf_rport_wire.zed",
                "zed/bootstrap_full/rt/retained_port/selfhost_wire.zed",
            ),
        ],
        rt_entry,
    )?;
    let cw = compile_workspace_file(&entry_rt, dot_pkg())?;
    assert!(
        !cw.has_errors(),
        "{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let jit_rt = run_jit(cw.require_compiled()?, &RunConfig::default(), None)?;
    assert_eq!(jit_rt.live_objects, 0);
    let got_rt = eval_ws_value("wire_rt_rdag_rport", &entry_rt)?;
    // o0 = clamp(99, 0..10)=10 + 7 (node 4) + 7*5 (nodes 5..11) = 52; cutoff_hits = 1; init_err = 7; rel_err = 11; retained = 1
    assert_eq!(
        got_rt,
        Value::Tuple(vec![
            Value::Int(52.into()),
            Value::Int(1.into()),
            Value::Int(7.into()),
            Value::Int(11.into()),
            Value::Int((rust_rp.retained_site_count as i64).into()),
            Value::Tuple(rust_rp_dig),
        ])
    );
    let _ = ValueId(0);
    Ok(())
}
