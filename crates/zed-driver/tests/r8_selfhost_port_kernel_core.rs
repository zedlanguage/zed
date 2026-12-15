//! Differential parity, `CanonFmt` (`SyntaxMode::DotAssign`), call-graph reachability,
//! source-mutation controls, and 4-way `< 1 MB` stripped AOT ELF verification suite for
//! the pure-Zed self-hosting port of `crates/zed-kernel` core (`zed/selfhost/kernel/**`).
#![forbid(unsafe_code)]

#[path = "port_kernel_core/cases_core.rs"]
mod cases_core;
#[path = "port_kernel_core/cases_ports_lineage.rs"]
mod cases_ports_lineage;
#[path = "port_kernel_core/cases_prims.rs"]
mod cases_prims;
#[path = "port_kernel_core/support.rs"]
pub mod support;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;

use support::{TestRes, four_way, mutated_case, probe_header, run_jit_cases};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{DiagFormat, LoadedUnit, load_workspace_from_file};
use zed_resolve::{DefId, Resolution, ResolvedWorkspace};
use zed_syntax::ast::{Decl, Expr, ExprId};

const ALL_PROBES: &[(&str, &str)] = &[
    ("probe_fold", "probe_fold"),
    ("probe_term_hash", "probe_term_hash"),
    ("probe_value_ord", "probe_value_ord"),
    ("probe_pmap_pseq", "probe_pmap_ops"),
    ("probe_pmap_pseq", "probe_pseq_ops"),
    ("probe_keypath", "probe_keypath_ops"),
    ("probe_keypath", "probe_keypath_digest_only"),
    ("probe_interval_set", "probe_interval_set_ops"),
    ("probe_prim_scalar", "probe_prim_scalar"),
    ("probe_prim_scalar", "probe_prim_cast"),
    ("probe_prim_scalar", "probe_prim_str"),
    ("probe_coll_remap", "probe_coll_ops"),
    ("probe_coll_remap", "probe_remap_classes"),
    ("probe_reduce", "probe_reduce_diff"),
    ("probe_reduce", "probe_compensated_sum_only"),
    ("probe_reduce_scan_seq", "probe_scan_seq"),
    ("probe_joins", "probe_join3_diff"),
    ("probe_joins", "probe_join_nway"),
    ("probe_ports_lineage", "probe_ports_and_analysis"),
    ("probe_lineage", "probe_lineage_ops"),
    ("probe_eval_core", "probe_eval_trampoline"),
    ("probe_eval_core", "probe_eval_fuel_and_par"),
    ("probe_eval_family", "probe_eval_fam_ops"),
    ("probe_eval_family", "probe_eval_fold_and_r3"),
    ("probe_eval_fix_gen", "probe_eval_fix_all"),
    ("probe_eval_fix_gen", "probe_eval_gen_ops"),
    ("probe_eval_four_way", "probe_eval_four_way"),
    ("probe_eval_aot", "probe_fw_eval_frames_fuel"),
    ("probe_eval_aot_fam", "probe_fw_family_ops"),
    ("probe_eval_aot_trie", "probe_fw_trie"),
    ("probe_eval_aot", "probe_fw_fix_tx_pending"),
    ("probe_eval_scaling", "make_fam_fold_case"),
    ("probe_eval_scaling", "make_fix_chain_case"),
    ("probe_eval_scaling", "make_gen_case"),
    ("probe_eval_scaling", "make_lazy_handle"),
    ("probe_eval_scaling", "make_concrete_handle"),
    ("probe_eval_scaling", "eval_case_run"),
    ("probe_eval_scaling", "eval_lazy_demand_o1"),
    ("probe_eval_scaling", "eval_lazy_unbounded_o1"),
    ("probe_eval_scaling", "eval_concrete_lookup_log"),
    ("probe_eval_scaling", "eval_case_quadratic"),
];

fn record_res(
    resolved: &ResolvedWorkspace,
    targets: &mut BTreeSet<DefId>,
    res: Option<&Resolution>,
) {
    match res {
        Some(Resolution::Single(d)) => {
            targets.insert(*d);
        }
        Some(
            Resolution::Overload(set)
            | Resolution::Ufcs {
                candidates: set, ..
            },
        ) => {
            targets.extend(resolved.overload_candidates(*set).iter());
        }
        _ => {}
    }
}

fn collect_edges(
    unit: &LoadedUnit,
    resolved: &ResolvedWorkspace,
    spans: &[(usize, usize, DefId)],
    edges: &mut BTreeMap<DefId, BTreeSet<DefId>>,
) -> TestRes {
    let ur = resolved.units.get(unit.id).ok_or("missing resolution")?;
    let arena = &unit.parsed.arena;
    for n in 0..u32::try_from(arena.expr_count())? {
        let e = ExprId(n);
        let Some(span) = arena.expr_span(e) else {
            continue;
        };
        let pos = span.start.as_usize();
        let i = spans.partition_point(|(lo, _, _)| *lo <= pos);
        let Some(&(_, end, caller)) = i.checked_sub(1).and_then(|j| spans.get(j)) else {
            continue;
        };
        if pos >= end {
            continue;
        }
        let targets = edges.entry(caller).or_default();
        record_res(resolved, targets, ur.expr_resolution(e));
        match arena.expr(e) {
            Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => {
                for idx in 0..args.len() {
                    record_res(resolved, targets, ur.call_arg_pun_resolution(e, idx));
                }
            }
            Some(Expr::Record(fields)) => {
                for idx in 0..fields.len() {
                    record_res(resolved, targets, ur.record_field_pun_resolution(e, idx));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

#[test]
fn port_sources_are_canonical_and_documented() -> TestRes {
    let root = support::repo_root();
    let banned = [
        concat!("TO", "DO"),
        concat!("FIX", "ME"),
        concat!("/ho", "me/"),
        concat!("/Use", "rs/"),
        concat!("/vend", "or/"),
    ];
    let files = support::kernel_files()?;
    assert!(
        files.len() >= 50,
        "expected >= 50 kernel .zed files, found {}",
        files.len()
    );
    for (i, rel) in files.iter().enumerate() {
        let src = fs::read_to_string(root.join(support::KERNEL_DIR).join(rel))?;
        assert!(
            src.starts_with("//!"),
            "{rel:?}: missing //! module doc header"
        );
        assert!(
            src.lines().count() <= 500,
            "{rel:?}: {} LOC > 500",
            src.lines().count()
        );
        for token in banned {
            assert!(!src.contains(token), "{rel:?} contains banned token");
        }
        let mut previous = "";
        for l in src.lines() {
            assert!(
                l.chars().count() <= 110,
                "{rel:?}: line exceeds 110 cols ({}): {l}",
                l.chars().count()
            );
            assert!(
                !l.contains("else _ ->")
                    && !(l.starts_with(' ') && l.trim_start().starts_with("local "))
                    && !l.contains("positional"),
                "{rel:?}: banned syntax on line: {l}"
            );
            if l.starts_with(|c: char| c.is_ascii_alphabetic()) && !l.starts_with("import ") {
                assert!(
                    previous.starts_with("///"),
                    "{rel:?}: missing /// doc before: {l}"
                );
            }
            previous = l;
        }
        let fid = zed_span::FileId(i.try_into()?);
        let mut interner = zed_intern::Interner::new();
        let parsed = zed_syntax::parse_module_with_mode(fid, &src, &mut interner, DotAssign);
        assert!(parsed.errors.is_empty(), "{rel:?}: {:?}", parsed.errors);
        for id in parsed.top_decls {
            if matches!(parsed.arena.decl(id), Some(Decl::Function { .. })) {
                let s = parsed.arena.decl_span(id).ok_or("missing span")?;
                let lines = src[s.start.as_usize()..s.end.as_usize()].lines().count();
                assert!(lines <= 80, "{rel:?}: function exceeds 80 LOC ({lines})");
            }
        }
        let f = zed_syntax::format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(src, f.formatted, "CanonFmt drift in {rel:?}");
    }
    Ok(())
}

#[test]
fn differential_call_graph_reaches_all_kernel_modules() -> TestRes {
    let mut entry = probe_header(ALL_PROBES);
    writeln!(&mut entry, "import kernel.lib.{{kernel_core_smoke}};")?;
    entry.push_str(support::UNUSED_MAIN);
    let (_dir, path) = support::stage_selfhost_workspace("call_graph", &entry)?;
    let ws = load_workspace_from_file(&path, &support::dot_pkg_config())?;
    assert!(
        !ws.has_errors(),
        "{}",
        zed_driver::render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let resolved = ws.resolved.as_ref().ok_or("missing resolved workspace")?;
    let root_names: BTreeSet<String> = ALL_PROBES
        .iter()
        .map(|(_, f)| (*f).to_owned())
        .chain(std::iter::once("kernel_core_smoke".to_owned()))
        .collect();
    let mut funcs = BTreeMap::new();
    let mut edges = BTreeMap::<DefId, BTreeSet<DefId>>::new();
    let mut roots = Vec::new();
    let mut modules = BTreeMap::new();
    for unit in &ws.units {
        if unit.path.first().is_none_or(|p| p != "kernel") {
            continue;
        }
        modules.insert(unit.dotted.clone(), 0usize);
        let ur = resolved.units.get(unit.id).ok_or("missing resolution")?;
        let mut spans = Vec::new();
        for &id in &unit.parsed.top_decls {
            if let Some(Decl::Function { name, .. }) = unit.parsed.arena.decl(id) {
                let def = ur.decl_def(id).ok_or("missing function")?;
                let span = unit.parsed.arena.decl_span(id).ok_or("missing span")?;
                let fname = ws
                    .interner
                    .resolve(*name)
                    .ok_or("unnamed function")?
                    .to_owned();
                if root_names.contains(&fname)
                    && (unit.dotted.starts_with("kernel.tests.") || unit.dotted == "kernel.lib")
                {
                    roots.push(def);
                }
                spans.push((span.start.as_usize(), span.end.as_usize(), def));
                funcs.insert(def, (unit.dotted.clone(), fname));
            }
        }
        spans.sort();
        collect_edges(unit, resolved, &spans, &mut edges)?;
    }
    let mut seen = BTreeSet::new();
    while let Some(id) = roots.pop() {
        if seen.insert(id)
            && let Some(callees) = edges.get(&id)
        {
            roots.extend(callees);
        }
    }
    for (id, (module, _)) in &funcs {
        if seen.contains(id) {
            *modules.get_mut(module).ok_or("unknown module")? += 1;
        }
    }
    for rel in support::kernel_files()? {
        let module = format!(
            "kernel.{}",
            rel.with_extension("")
                .display()
                .to_string()
                .replace('/', ".")
        );
        let count = modules
            .get(&module)
            .ok_or_else(|| format!("module absent from differential workspace: {module}"))?;
        if funcs.values().any(|(m, _)| m == &module) {
            assert!(*count > 0, "unreached kernel module: {module}");
        }
    }
    eprintln!(
        "kernel core call graph: {} modules, {}/{} functions reached",
        modules.len(),
        seen.len(),
        funcs.len()
    );
    Ok(())
}

#[test]
fn differential_jit_term_hash_and_values() -> TestRes {
    let hdr_t = probe_header(&[("probe_term_hash", "probe_term_hash")]);
    run_jit_cases("jit_term_hash", &hdr_t, &cases_core::term_hash_cases())?;
    let hdr_v = probe_header(&[("probe_value_ord", "probe_value_ord")]);
    run_jit_cases("jit_value_ord", &hdr_v, &cases_core::value_ord_cases())
}

#[test]
fn differential_jit_pmap_pseq_keypath_intervals() -> TestRes {
    let hdr = probe_header(&[
        ("probe_pmap_pseq", "probe_pmap_ops"),
        ("probe_pmap_pseq", "probe_pseq_ops"),
        ("probe_keypath", "probe_keypath_ops"),
        ("probe_interval_set", "probe_interval_set_ops"),
    ]);
    run_jit_cases(
        "jit_pmap_pseq_kp_iv",
        &hdr,
        &cases_core::pmap_pseq_keypath_interval_cases(),
    )
}

#[test]
fn differential_jit_scalar_cast_str_prims() -> TestRes {
    let hdr = probe_header(&[
        ("probe_prim_scalar", "probe_prim_scalar"),
        ("probe_prim_scalar", "probe_prim_cast"),
        ("probe_prim_scalar", "probe_prim_str"),
    ]);
    run_jit_cases(
        "jit_scalar_cast_str",
        &hdr,
        &cases_prims::scalar_cast_str_cases(),
    )
}

#[test]
fn differential_jit_coll_reduce_scan_seq_joins() -> TestRes {
    let hdr = probe_header(&[
        ("probe_coll_remap", "probe_coll_ops"),
        ("probe_coll_remap", "probe_remap_classes"),
        ("probe_reduce", "probe_reduce_diff"),
        ("probe_reduce_scan_seq", "probe_scan_seq"),
        ("probe_joins", "probe_join3_diff"),
        ("probe_joins", "probe_join_nway"),
    ]);
    run_jit_cases(
        "jit_coll_reduce_join",
        &hdr,
        &cases_prims::coll_reduce_join_cases(),
    )
}

#[test]
fn differential_jit_ports_analysis_and_lineage() -> TestRes {
    let hdr = probe_header(&[
        ("probe_ports_lineage", "probe_ports_and_analysis"),
        ("probe_lineage", "probe_lineage_ops"),
    ]);
    run_jit_cases(
        "jit_ports_lineage",
        &hdr,
        &cases_ports_lineage::ports_and_lineage_cases(),
    )
}

#[test]
fn four_way_kernel_pmap_pseq() -> TestRes {
    let hdr = probe_header(&[
        ("probe_pmap_pseq", "probe_pmap_ops"),
        ("probe_pmap_pseq", "probe_pseq_ops"),
    ]);
    let cases: Vec<_> = cases_core::pmap_pseq_keypath_interval_cases()
        .into_iter()
        .filter(|c| c.expr.starts_with("probe_pmap_ops(") || c.expr.starts_with("probe_pseq_ops("))
        .collect();
    four_way("four_way_pmap_pseq", &hdr, &cases)
}

#[test]
fn four_way_kernel_interval_set() -> TestRes {
    let hdr = probe_header(&[("probe_interval_set", "probe_interval_set_ops")]);
    let cases: Vec<_> = cases_core::pmap_pseq_keypath_interval_cases()
        .into_iter()
        .filter(|c| c.expr.starts_with("probe_interval_set_ops("))
        .collect();
    four_way("four_way_interval_set", &hdr, &cases)
}

#[test]
fn four_way_kernel_keypath() -> TestRes {
    let hdr = probe_header(&[("probe_keypath", "probe_keypath_digest_only")]);
    let full = cases_core::pmap_pseq_keypath_interval_cases()
        .into_iter()
        .find(|c| c.expr == "probe_keypath_ops(42)")
        .ok_or("missing keypath case")?;
    // First 32 (d0) + 32 (fad) + 1 (shard) + 32 (prng) = 97 ints, plus `kp_t.steps.len == 2`.
    let mut want = full.want[..97].to_vec();
    want.push(2);
    four_way(
        "four_way_keypath",
        &hdr,
        &[support::case(
            "probe_keypath_digest_only(42)".to_owned(),
            want,
        )],
    )
}

#[test]
fn four_way_kernel_compensated_sum() -> TestRes {
    let hdr = probe_header(&[("probe_reduce", "probe_compensated_sum_only")]);
    let fvals = [1e16_f64, 1.0, -1e16, 1.0];
    let fbits: Vec<i64> = fvals.iter().map(|f| f.to_bits() as i64).collect();
    let mut cs = zed_kernel::CompensatedSum::new();
    for &f in &fvals {
        cs.push(f);
    }
    let want = vec![cs.finish().map_or(-1, |c| i128::from(c.to_bits()))];
    four_way(
        "four_way_compensated_sum",
        &hdr,
        &[support::case(
            format!("probe_compensated_sum_only({})", support::zlist(&fbits)),
            want,
        )],
    )
}

#[test]
fn mutation_controls_catch_intentional_kernel_bugs() -> TestRes {
    // 1. Mutate BLAKE3 tag in `keypath.zed` (`0xA1` -> `0xA9`) -> caught by `probe_keypath_ops`.
    let hdr_kp = probe_header(&[("probe_keypath", "probe_keypath_ops")]);
    let kp_case = cases_core::pmap_pseq_keypath_interval_cases()
        .into_iter()
        .find(|c| c.expr.starts_with("probe_keypath_ops("))
        .ok_or("missing keypath case")?;
    let (got1, want1) = mutated_case(
        "mut_keypath_tag",
        &hdr_kp,
        "keypath.zed",
        "KP_HASH_TAG_PATH = 0xA1;",
        "KP_HASH_TAG_PATH = 0xA9;",
        kp_case,
    )?;
    assert_ne!(got1, want1);

    // 2. Mutate BLAKE3 interchangeable port tag in `port_policy.zed` (`0x49` -> `0x4A`) -> caught!
    let hdr_pp = probe_header(&[("probe_ports_lineage", "probe_ports_and_analysis")]);
    let pp_case = cases_ports_lineage::ports_and_lineage_cases()
        .into_iter()
        .find(|c| c.expr.starts_with("probe_ports_and_analysis("))
        .ok_or("missing port_policy case")?;
    let (got2, want2) = mutated_case(
        "mut_port_policy_tag",
        &hdr_pp,
        "port_policy.zed",
        "TAG_PORT_POLICY = 0x49;",
        "TAG_PORT_POLICY = 0x4A;",
        pp_case,
    )?;
    assert_ne!(got2, want2);

    // 3. Mutate Neumaier compensated-sum correction in `reduce.zed` -> caught by `probe_reduce_diff`!
    let hdr_rd = probe_header(&[("probe_reduce", "probe_reduce_diff")]);
    let rd_case = cases_prims::coll_reduce_join_cases()
        .into_iter()
        .find(|c| c.expr.starts_with("probe_reduce_diff("))
        .ok_or("missing reduce case")?;
    let (got3, want3) = mutated_case(
        "mut_neumaier",
        &hdr_rd,
        "reduce.zed",
        "(s, c1 + c2 + err)",
        "(s, c1 + c2 + err * 0.0)",
        rd_case,
    )?;
    assert_ne!(got3, want3);
    Ok(())
}
