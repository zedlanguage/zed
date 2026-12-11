//! Differential parity, `CanonFmt` (`SyntaxMode::DotAssign`), call-graph reachability,
//! source-mutation controls, and 4-way `< 1 MB` stripped AOT ELF verification suite for
//! Half 2 of the pure-Zed self-hosting port of `crates/zed-kernel` (`zed/selfhost/kernel/**`:
//! evaluator/trampoline, lazy families & streams, fixed points, and generation evaluator).
#![forbid(unsafe_code)]

#[path = "port_kernel_core/support.rs"]
pub mod support;

#[path = "port_kernel_eval/cases_family.rs"]
mod cases_family;
#[path = "port_kernel_eval/oracle.rs"]
mod oracle;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;

use support::{TestRes, four_way, mutated_case, probe_header, run_jit_cases};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{DiagFormat, LoadedUnit, load_workspace_from_file};
use zed_resolve::{DefId, Resolution, ResolvedWorkspace};
use zed_syntax::ast::{Decl, Expr, ExprId};

const EVAL_PROBES: &[(&str, &str)] = &[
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

const HALF2_PREFIXES: &[&str] = &["eval", "family", "fix", "gen_eval", "tests/probe_eval_"];

fn is_half2_rel(rel: &str) -> bool {
    HALF2_PREFIXES.iter().any(|p| rel.starts_with(p))
}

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
fn port_eval_sources_are_canonical_and_documented() -> TestRes {
    let root = support::repo_root();
    let banned = [
        concat!("TO", "DO"),
        concat!("FIX", "ME"),
        concat!("/ho", "me/"),
        concat!("/Use", "rs/"),
        concat!("/vend", "or/"),
    ];
    let files: Vec<_> = support::kernel_files()?
        .into_iter()
        .filter(|rel| is_half2_rel(&rel.to_string_lossy().replace('\\', "/")))
        .collect();
    assert!(
        files.len() >= 40,
        "expected >= 40 Half-2 kernel eval .zed files, found {}",
        files.len()
    );
    for (i, rel) in files.iter().enumerate() {
        let src = fs::read_to_string(root.join(support::KERNEL_DIR).join(rel))?;
        let fid = zed_span::FileId(i.try_into()?);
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
fn differential_call_graph_reaches_all_kernel_eval_modules() -> TestRes {
    let mut entry = probe_header(EVAL_PROBES);
    writeln!(&mut entry, "import kernel.eval_wire.{{kernel_eval}};")?;
    entry.push_str(support::UNUSED_MAIN);
    let (_dir, path) = support::stage_selfhost_workspace("eval_call_graph", &entry)?;
    let ws = load_workspace_from_file(&path, &support::dot_pkg_config())?;
    assert!(
        !ws.has_errors(),
        "{}",
        zed_driver::render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let resolved = ws.resolved.as_ref().ok_or("missing resolved workspace")?;
    let root_names: BTreeSet<String> = EVAL_PROBES
        .iter()
        .map(|(_, f)| (*f).to_owned())
        .chain(std::iter::once("kernel_eval".to_owned()))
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
                    && (unit.dotted.starts_with("kernel.tests.")
                        || unit.dotted == "kernel.eval_wire")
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
    let mut eval_mods = 0usize;
    for rel in support::kernel_files()? {
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        if !is_half2_rel(&rel_str) {
            continue;
        }
        eval_mods += 1;
        let module = format!(
            "kernel.{}",
            rel.with_extension("")
                .display()
                .to_string()
                .replace('/', ".")
        );
        let count = modules
            .get(&module)
            .ok_or_else(|| format!("Half-2 module absent from workspace: {module}"))?;
        if funcs.values().any(|(m, _)| m == &module) {
            assert!(*count > 0, "unreached Half-2 kernel module: {module}");
        }
    }
    eprintln!(
        "kernel eval call graph: {eval_mods} Half-2 modules ({} total kernel modules), {}/{} functions reached",
        modules.len(),
        seen.len(),
        funcs.len()
    );
    Ok(())
}

#[test]
fn differential_jit_eval_all_half2_semantics() -> TestRes {
    let hdr = probe_header(&[
        ("probe_eval_core", "probe_eval_trampoline"),
        ("probe_eval_core", "probe_eval_fuel_and_par"),
        ("probe_eval_family", "probe_eval_fam_ops"),
        ("probe_eval_family", "probe_eval_fold_and_r3"),
        ("probe_eval_fix_gen", "probe_eval_fix_all"),
        ("probe_eval_fix_gen", "probe_eval_gen_ops"),
        ("probe_eval_four_way", "probe_eval_four_way"),
    ]);
    let mut all = oracle::core_cases();
    all.extend(cases_family::family_cases());
    all.extend(cases_family::fix_gen_cases());
    all.extend(cases_family::four_way_cases());
    run_jit_cases("jit_eval_all_half2", &hdr, &all)
}

#[test]
fn four_way_kernel_eval_frames_and_fuel() -> TestRes {
    let hdr = probe_header(&[("probe_eval_aot", "probe_fw_eval_frames_fuel")]);
    four_way(
        "four_way_eval_frames_fuel",
        &hdr,
        &cases_family::aot_eval_frames_fuel_cases(),
    )
}

#[test]
fn four_way_kernel_eval_family_ops_and_trie() -> TestRes {
    let hdr_fam = probe_header(&[("probe_eval_aot_fam", "probe_fw_family_ops")]);
    four_way(
        "four_way_family_ops",
        &hdr_fam,
        &cases_family::aot_family_ops_cases(),
    )?;
    let hdr_trie = probe_header(&[("probe_eval_aot_trie", "probe_fw_trie")]);
    four_way(
        "four_way_family_trie",
        &hdr_trie,
        &cases_family::aot_family_trie_cases(),
    )
}

#[test]
fn four_way_kernel_eval_fix_tx_and_pending() -> TestRes {
    let hdr = probe_header(&[("probe_eval_aot", "probe_fw_fix_tx_pending")]);
    four_way(
        "four_way_fix_tx_pending",
        &hdr,
        &cases_family::aot_fix_tx_pending_cases(),
    )
}

#[test]
fn mutation_controls_eval_and_fuel() -> TestRes {
    // 1. Mutate `ifCond` false branch in `eval.zed` -> caught by `probe_eval_trampoline`.
    let hdr_core = probe_header(&[("probe_eval_core", "probe_eval_trampoline")]);
    let core_case = oracle::core_cases()
        .into_iter()
        .find(|c| c.expr.starts_with("probe_eval_trampoline("))
        .ok_or("missing trampoline case")?;
    let (got1, want1) = mutated_case(
        "mut_eval_if_branch",
        &hdr_core,
        "eval.zed",
        "#bool(false) -> #ok(s, #next(#eval(else_br)), frames),",
        "#bool(false) -> #ok(s, #next(#eval(then_br)), frames),",
        core_case,
    )?;
    assert_ne!(got1, want1);

    // 2. Mutate `eval_fuel.zed` `@fuel(n)` decrement -> caught by `probe_eval_fuel_and_par`.
    let hdr_fuel = probe_header(&[("probe_eval_core", "probe_eval_fuel_and_par")]);
    let fuel_case = oracle::core_cases()
        .into_iter()
        .find(|c| c.expr.starts_with("probe_eval_fuel_and_par(10, 3,"))
        .ok_or("missing fuel case")?;
    let (got2, want2) = mutated_case(
        "mut_eval_fuel_dec",
        &hdr_fuel,
        "eval_fuel.zed",
        "sc1 = sc with { rem = sc.rem - 1 };\n    scopes1 = set_fuel_scope(st.scopes, idx, sc1);",
        "sc1 = sc with { rem = sc.rem };\n    scopes1 = set_fuel_scope(st.scopes, idx, sc1);",
        fuel_case,
    )?;
    assert_ne!(got2, want2);
    Ok(())
}

#[test]
fn mutation_controls_family_and_fix() -> TestRes {
    // 3. Mutate `family_demand.zed` `#takeSlice` contains_key result -> caught by `probe_eval_fam_ops`.
    let hdr_fam = probe_header(&[("probe_eval_family", "probe_eval_fam_ops")]);
    let fam_case = cases_family::family_cases()
        .into_iter()
        .find(|c| c.expr.starts_with("probe_eval_fam_ops("))
        .ok_or("missing family case")?;
    let (got3, want3) = mutated_case(
        "mut_family_take_slice",
        &hdr_fam,
        "family_demand.zed",
        "#ok(s1, b) -> #done(#ready(s1, #bool(b), stack)),",
        "#ok(s1, b) -> #done(#ready(s1, #bool(!b), stack)),",
        fam_case,
    )?;
    assert_ne!(got3, want3);

    // 4. Mutate `fix.zed` cycle check -> caught by `probe_eval_fix_all`.
    let hdr_fix = probe_header(&[("probe_eval_fix_gen", "probe_eval_fix_all")]);
    let fix_case = cases_family::fix_gen_cases()
        .into_iter()
        .find(|c| c.expr.starts_with("probe_eval_fix_all(7, 0)"))
        .ok_or("missing fix case")?;
    let (got4, want4) = mutated_case(
        "mut_fix_cycle_err",
        &hdr_fix,
        "fix.zed",
        "if cycled {",
        "if !cycled {",
        fix_case,
    )?;
    assert_ne!(got4, want4);
    Ok(())
}
