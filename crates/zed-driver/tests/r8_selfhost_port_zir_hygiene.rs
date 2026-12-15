//! Per-file rules, CanonFmt stability, `Mirrors:` coverage of `crates/zed-zir/src/`, and grouped
//! zero-diagnostic typechecks for the DotAssign port in `zed/selfhost/zir/`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use helpers::{TestRes, check_file_hygiene, run_staged_jit, typecheck_modules, zed_files, zir_dir};
use zed_driver::{
    DocSiteConfig, SyntaxMode, extract_doc_workspace, format_doc_issue, verify_doc_workspace,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

/// Number of typecheck groups; each group must finish in under 60 s in a debug build.
const TC_GROUPS: usize = 8;

fn zir_src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-zir/src")
}

/// Returns every `.rs` file under `dir`, recursively, relative to `crates/zed-zir/src/`.
fn rust_files(dir: &Path, out: &mut BTreeSet<String>) -> TestRes {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            let rel = path.strip_prefix(zir_src_dir())?;
            out.insert(rel.to_string_lossy().replace('\\', "/"));
        }
    }
    Ok(())
}

/// Parses `src`, formats it canonically, and asserts no change, idempotence, and an unchanged AST.
fn check_canon_fmt(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert!(
        canon.formatted == again.formatted,
        "{rel}: CanonFmt not idempotent"
    );
    let mut int2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
    assert!(p2.errors.is_empty(), "{rel}: formatted: {:?}", p2.errors);
    let (d1, d2) = (&p1.top_decls, &p2.top_decls);
    check_modules_structurally_equal_with_mode(&p1.arena, &int1, d1, &p2.arena, &int2, d2, mode)
        .map_err(|m| format!("{rel}: AST drift after CanonFmt: {m:?}"))?;
    assert!(!canon.changed, "{rel}: CanonFmt drift");
    Ok(())
}

#[test]
fn every_zir_file_meets_hygiene_rules_and_has_no_canon_fmt_drift() -> TestRes {
    let base = zir_dir();
    let files = zed_files(&base)?;
    assert!(
        files.len() >= 500,
        "only {} .zed files under zed/selfhost/zir/",
        files.len()
    );
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        check_canon_fmt(&rel, &src)?;
    }
    Ok(())
}

#[test]
fn every_zed_zir_rust_file_is_mirrored_by_a_zed_module() -> TestRes {
    let mut rust = BTreeSet::new();
    rust_files(&zir_src_dir(), &mut rust)?;
    // `lib.rs` holds only `mod` declarations and `pub use` re-exports; Zed has no re-export
    // construct, so no module can mirror it.
    rust.remove("lib.rs");
    let mut mirrored = BTreeSet::new();
    for path in zed_files(&zir_dir())? {
        let src = fs::read_to_string(&path)?;
        let header = src.lines().take_while(|l| l.starts_with("//!"));
        for line in header {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-zir/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
    }
    let missing: Vec<&String> = rust.iter().filter(|r| !mirrored.contains(*r)).collect();
    assert!(
        missing.is_empty(),
        "Rust files with no `Mirrors:` module: {missing:?}"
    );
    let stale: Vec<&String> = mirrored.iter().filter(|r| !rust.contains(*r)).collect();
    assert!(
        stale.is_empty(),
        "`Mirrors:` lines naming missing Rust files: {stale:?}"
    );
    Ok(())
}

#[test]
fn every_zir_module_passes_strict_zeddoc_verification() -> TestRes {
    let cfg = DocSiteConfig {
        syntax_mode: SyntaxMode::DotAssign,
        document_private: true,
        strict_links: true,
    };
    let ws = extract_doc_workspace(&zir_dir(), cfg)?;
    assert_eq!(
        ws.modules.len(),
        554,
        "expected all 554 zed/selfhost/zir modules"
    );
    let report = verify_doc_workspace(&ws, SyntaxMode::DotAssign)?;
    assert!(
        report.errors.is_empty(),
        "ZedDoc strict-links verification failed ({} errors):\n{}",
        report.errors.len(),
        report
            .errors
            .iter()
            .take(20)
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        report.links_checked > 25_000,
        "unexpectedly few checked doc links: {}",
        report.links_checked
    );
    Ok(())
}

/// Typechecks the `group`-th of `TC_GROUPS` contiguous slices of the sorted file list.
fn typecheck_group(group: usize) -> TestRes {
    let files = zed_files(&zir_dir())?;
    let per = files.len().div_ceil(TC_GROUPS);
    let lo = (group * per).min(files.len());
    let hi = ((group + 1) * per).min(files.len());
    typecheck_modules(&format!("tc{group}"), &files[lo..hi])
}

/// Generates one `#[test]` per `name => group;` row.
macro_rules! typecheck_tests {
    ($($name:ident => $group:expr;)*) => { $(#[test] fn $name() -> TestRes { typecheck_group($group) })* };
}

typecheck_tests! {
    typecheck_zir_group_0 => 0;
    typecheck_zir_group_1 => 1;
    typecheck_zir_group_2 => 2;
    typecheck_zir_group_3 => 3;
    typecheck_zir_group_4 => 4;
    typecheck_zir_group_5 => 5;
    typecheck_zir_group_6 => 6;
    typecheck_zir_group_7 => 7;
}

#[test]
fn selfhost_contify_rewrites_par_bool_par_fork_dag_and_preserves_plans() -> TestRes {
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec,
        EdgeFact, ForkMode, JoinMode, ModuleBuilder, ParBoolOp, ParForkEmitSpec, ParamSpec, PrimOp,
        RegionKind, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec,
        WorkQuantum, ZirType, alpha_hash_module, contify_module, encode_binary, validate_module,
    };

    let mut int = Interner::new();
    let syn = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let q = WorkQuantum::constant(25, 50, 0);
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        int.intern("f"),
        &[ParamSpec::new(fb.clone()), ParamSpec::new(fi.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);
    b.record_memoized(fid);

    let (pb0, _) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(fi.clone())])?;
    let (_, t0) = b.emit_const(pb0, ConstVal::Bool(true), fb.clone(), syn)?;
    b.set_region_results(pb0, &[t0])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(fi.clone())])?;
    let (_, t1) = b.emit_const(pb1, ConstVal::Bool(false), fb.clone(), syn)?;
    b.set_region_results(pb1, &[t1])?;
    let (_, pb_v) = b.emit_par_bool(r0, ParBoolOp::Or, false, &[ps[1]], &[pb0, pb1], fb, syn)?;

    let (pf0, _) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(fi.clone())])?;
    let (_, pf0_lp) = b.emit_load_param(pf0, 0, fi.clone(), syn)?;
    b.set_region_results(pf0, &[pf0_lp])?;
    let (pf1, _) = b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(fi.clone())])?;
    let (_, c1) = b.emit_const(pf1, ConstVal::Int(Int::from(1)), fi.clone(), syn)?;
    b.set_region_results(pf1, &[c1])?;
    let (_, pf_vs) = b.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(pb_v),
            forwarded_inputs: &[ps[1]],
            branches: &[pf0, pf1],
            branch_quanta: vec![q, q],
            out_facts: &[fi.clone(), fi.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        syn,
    )?;

    let (dc0, _) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(fi.clone())])?;
    let (_, dc0_lp) = b.emit_load_param(dc0, 0, fi.clone(), syn)?;
    b.set_region_results(dc0, &[dc0_lp])?;
    let (dc1, _) = b.create_region(RegionKind::DagChunk, &[ParamSpec::new(fi.clone())])?;
    let (_, dc1_lp) = b.emit_load_param(dc1, 0, fi.clone(), syn)?;
    b.set_region_results(dc1, &[dc1_lp])?;
    let (_, dag_vs) = b.emit_dag_schedule(
        r0,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Guarded,
            guard: Some(ps[0]),
            outer_inputs: &[pf_vs[0]],
            chunks: vec![
                DagChunkMeta {
                    region: dc0,
                    quantum: q,
                    heft_rank: 20,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::OuterInput(0)],
                    result_count: 1,
                },
                DagChunkMeta {
                    region: dc1,
                    quantum: q,
                    heft_rank: 10,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: vec![DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    }],
                    result_count: 1,
                },
            ],
            edges: vec![DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            }],
            output_sources: vec![(1, 0)],
            out_facts: std::slice::from_ref(&fi),
        },
        syn,
    )?;

    let (lr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(fi.clone())])?;
    let (_, l_lp) = b.emit_load_param(lr, 0, fi.clone(), syn)?;
    let (_, sum) = b.emit_prim(lr, PrimOp::Add, &[l_lp, pf_vs[1]], fi.clone(), syn)?;
    b.set_region_results(lr, &[sum])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, lam_v) = b.emit_lambda(r0, lr, 1, 1, &[], fn_f, syn)?;
    let (_, res) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lam_v, dag_vs[0]],
        std::slice::from_ref(&fi),
        syn,
    )?;
    b.set_region_results(r0, &res)?;
    b.attach_theta_plan(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(3),
        None,
        ThetaKeyOnlySplit {
            enabled: false,
            key_only_slots: vec![],
            cryptosafe_padded_bound: None,
        },
        false,
        None,
        syn,
        &int,
    ));

    let m = b.finish();
    validate_module(&m)?;
    let (rust_out, rust_stats) = contify_module(&m)?;
    let rust_hex = alpha_hash_module(&rust_out, &int)?.to_hex();
    let bs: Vec<String> = encode_binary(&m, &int)?
        .into_iter()
        .map(|x| x.to_string())
        .collect();
    let zed_src = format!(
        "//! Differential contify check on ParBool + ParFork + DagSchedule + plans.\n\
         import intern.interner.{{interner_new}};\n\
         import hash.digest.{{digest_to_hex}};\n\
         import zir.codec_bin_dec.{{decode_binary_impl}};\n\
         import zir.contify.{{contify_module}};\n\
         import zir.hash.{{alpha_hash_module}};\n\n\
         main() -> (Utf8String, int, int, int, int, int) {{\n  \
           match decode_binary_impl([{}], interner_new()) {{\n    \
             #err(_) -> (\"dec_err\", 0, 0, 0, 0, 0),\n    \
             (int1, mod0) -> match contify_module(mod0) {{\n      \
               #err(_) -> (\"contify_err\", 0, 0, 0, 0, 0),\n      \
               (mod1, st) -> match alpha_hash_module(mod1, int1) {{\n        \
                 #err(_) -> (\"hash_err\", 0, 0, 0, 0, 0),\n        \
                 d -> (digest_to_hex(d), st.lambdas_contified, mod1.memoized_funcs.len, \
                       mod1.par_fork_plans.len, mod1.dag_schedules.len, mod1.theta_plans.len),\n      \
               }},\n    \
             }},\n  \
           }}\n\
         }}\n",
        bs.join(", ")
    );
    let got = run_staged_jit("contify_par_dag_plans", &zed_src)?;
    let expected = format!(
        "(\"{rust_hex}\", {}, {}, {}, {}, {})",
        rust_stats.lambdas_contified,
        rust_out.memoized_funcs.len(),
        rust_out.par_fork_plans.len(),
        rust_out.dag_schedules.len(),
        rust_out.theta_plans.len()
    );
    assert_eq!(got, expected);
    assert_eq!(rust_out.memoized_funcs.len(), 1);
    Ok(())
}
