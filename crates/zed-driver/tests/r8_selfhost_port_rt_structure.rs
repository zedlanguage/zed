//! Structural coverage, canonical source checks, and real source-mutation controls.
#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_rt_support.rs"]
pub mod support;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use support::{Res, TestRes};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, LoadedUnit, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file,
};
use zed_resolve::{DefId, Resolution, ResolvedWorkspace};
use zed_syntax::ast::{Decl, ExprId};

/// Entrypoints called by the independently linked Rust comparisons.
const PROBES: &str = "interval_errors rope_split casing memo_standard rope_text interval_owned deque pam_edit backoff blake3 breaker clock frames hedge retry cmp cmp_words set_read vec_read map_insert map_remove fact fold fuel intervals limits mask nested pam
    pmap pool pset pvec queue rope rope_ints scalar_codec stack tier tree_split varint varint_stream
    word_arith zset hex base64 pmu ports replay_merkle eop reactive resource_store dbsp_fold
    keypath_shard keypath_fmt word_cmp_leaf codecs_vfs tls fold_quantum dbsp_issues wavefront_tile
    w8_fast flat_vec_prealloc pair_slab wavefront_affine";

#[test]
fn differential_call_graph_reaches_port() -> TestRes {
    let mut entry = String::new();
    let names = PROBES
        .split_whitespace()
        .map(|s| format!("probe_{s}"))
        .collect::<BTreeSet<_>>();
    use std::fmt::Write as _;
    for name in &names {
        writeln!(&mut entry, "import rt.tests.{name}.{{{name}}};")?;
    }
    entry.push_str(support::UNUSED_MAIN);
    let (_dir, path) = support::stage_selfhost_workspace("call_graph", &entry)?;
    let ws = load_workspace_from_file(&path, &support::dot_pkg_config())?;
    assert!(
        !ws.has_errors(),
        "{}",
        zed_driver::render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let resolved = ws.resolved.as_ref().ok_or("missing resolved workspace")?;
    let mut funcs = BTreeMap::new();
    let mut edges = BTreeMap::<DefId, BTreeSet<DefId>>::new();
    let mut roots = Vec::new();
    let mut modules = BTreeMap::new();
    for unit in &ws.units {
        if unit.path.first().is_none_or(|p| p != "rt") {
            continue;
        }
        modules.insert(unit.dotted.clone(), 0usize);
        let ur = resolved.units.get(unit.id).ok_or("missing resolution")?;
        let mut spans = Vec::new();
        for &id in &unit.parsed.top_decls {
            if let Some(Decl::Function { name, .. }) = unit.parsed.arena.decl(id) {
                let def = ur.decl_def(id).ok_or("missing function")?;
                let span = unit
                    .parsed
                    .arena
                    .decl_span(id)
                    .ok_or("missing function span")?;
                let name = ws
                    .interner
                    .resolve(*name)
                    .ok_or("unnamed function")?
                    .to_string();
                if names.contains(&name) && unit.dotted == format!("rt.tests.{name}") {
                    roots.push(def);
                }
                spans.push((span.start.as_usize(), span.end.as_usize(), def));
                funcs.insert(def, (unit.dotted.clone(), name));
            }
        }
        spans.sort();
        collect_edges(unit, resolved, &spans, &mut edges)?;
    }
    assert_eq!(roots.len(), names.len());
    let mut seen = BTreeSet::new();
    while let Some(id) = roots.pop() {
        if seen.insert(id)
            && let Some(callees) = edges.get(&id)
        {
            roots.extend(callees);
        }
    }
    let mut dead = Vec::new();
    for (id, (module, name)) in &funcs {
        if seen.contains(id) {
            *modules.get_mut(module).ok_or("unknown module")? += 1;
        } else {
            dead.push(format!("{module}.{name}"));
        }
    }
    for path in support::rt_files()? {
        let module = format!(
            "rt.{}",
            path.with_extension("")
                .display()
                .to_string()
                .replace('/', ".")
        );
        let count = modules
            .get(&module)
            .ok_or_else(|| format!("module absent from differential workspace: {module}"))?;
        if funcs.values().any(|(m, _)| m == &module) {
            assert!(*count > 0, "unreached module {module}");
        }
    }
    eprintln!(
        "{} imported modules, {}/{} functions reached; unreached: {dead:?}",
        modules.len(),
        funcs.len() - dead.len(),
        funcs.len()
    );
    assert!((funcs.len() - dead.len()) * 100 >= 95 * funcs.len());
    Ok(())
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
        match ur.expr_resolution(e) {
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
    Ok(())
}

#[test]
fn port_sources_are_canonical_and_documented() -> TestRes {
    let root = support::repo_root();
    for (i, rel) in support::rt_files()?.iter().enumerate() {
        let src = fs::read_to_string(root.join(support::RT_DIR).join(rel))?;
        if !rel.starts_with("tests") {
            let mirror = src
                .lines()
                .next()
                .and_then(|line| line.strip_prefix("//! Mirrors: "))
                .ok_or("missing Mirrors header")?;
            assert!(
                mirror.starts_with("crates/zed-rt/src/")
                    && mirror.ends_with(".rs")
                    && root.join(mirror).is_file(),
                "{rel:?}: {mirror}"
            );
        }
        assert!(src.lines().count() <= 500, "{rel:?}");
        for token in ["TODO", "FIXME", "/home/", "/Users/", "/vendor/"] {
            assert!(!src.contains(token), "{rel:?} contains {token}");
        }
        if rel.starts_with("tests") {
            assert!(
                src.starts_with("//! Differential probe support for the Rust runtime oracle."),
                "{rel:?}"
            );
        }
        let mut previous = "";
        for l in src.lines() {
            assert!(l.chars().count() <= 110, "{rel:?}: {l}");
            assert!(
                !l.contains("else _ ->")
                    && !(l.starts_with(' ') && l.trim_start().starts_with("local ")),
                "{rel:?}: {l}"
            );
            if l.contains("else #rtErr(_)") {
                assert!(
                    rel == std::path::Path::new("heap.zed")
                        && (l.starts_with("heap_retain_live(")
                            || l.starts_with("heap_release_live(")),
                    "unreviewed error discard in {rel:?}: {l}"
                );
            }
            if l.starts_with(|c: char| c.is_ascii_alphabetic()) && !l.starts_with("import ") {
                assert!(previous.starts_with("///"), "{rel:?}: {l}");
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
                assert!(
                    src[s.start.as_usize()..s.end.as_usize()].lines().count() <= 80,
                    "overlong function: {rel:?}"
                );
            }
        }
        let f = zed_syntax::format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(src, f.formatted, "format drift in {rel:?}");
    }
    Ok(())
}

fn mutated_case(
    tag: &str,
    file: &str,
    from: &str,
    to: &str,
    c: support::Case,
) -> Res<(Vec<i128>, Vec<i128>)> {
    let src = support::driver_src(
        &support::header(std::slice::from_ref(&c)),
        std::slice::from_ref(&c),
        support::UNUSED_MAIN,
    );
    let (dir, entry) = support::stage_selfhost_workspace(tag, &src)?;
    let path = dir.path().join("rt").join(file);
    let original = fs::read_to_string(&path)?;
    assert_eq!(
        original.matches(from).count(),
        1,
        "mutation no longer targets a single expression"
    );
    fs::write(&path, original.replace(from, to))?;
    let ws = load_workspace_from_file(&entry, &support::dot_pkg_config())?;
    assert!(!ws.has_errors());
    let j = support::JitHarness::from_linked(tag, &link_workspace_to_source(&ws))?;
    let observed = j.call0("case_0")?;
    let values = support::expect_items(&observed)?
        .iter()
        .map(support::expect_int)
        .collect::<Res<Vec<_>>>()?;
    let Err(mismatch) = support::compare_observations(tag, &c, &values) else {
        return Err("mutation escaped the differential comparison".into());
    };
    eprintln!("detected source mutation: {mismatch}");
    assert!(mismatch.to_string().contains(&c.expr));
    Ok((values, c.want))
}

#[test]
fn mutation_of_inline_join_changes_differential() -> TestRes {
    let scheduler = zed_rt::HeartbeatScheduler::new(zed_rt::HeartbeatConfig::manual(
        1,
        std::time::Duration::from_nanos(100),
    ))?;
    scheduler.scope(|c| c.join(|_| (), |_| ()));
    let stats = scheduler.stats();
    let c = support::case(
        "probe_pool(1,4,4,64)".into(),
        vec![0, 0, stats.total_joins.into(), stats.inline_joins.into()],
    );
    let (got, want) = mutated_case(
        "mut_pool",
        "heartbeat_pool.zed",
        "pool.stats.total_joins + 1",
        "pool.stats.total_joins + 7",
        c,
    )?;
    assert_ne!(got, want);
    assert_eq!(got, [0, 0, 7, 1]);
    Ok(())
}

#[test]
fn mutation_of_heap_count_changes_differential() -> TestRes {
    let mut h = zed_rt::RtHeap::new();
    let v = zed_rt::OwnedWord::int(0);
    let root = h.alloc_pvec_owned(&[&v])?;
    h.release(root).map_err(|e| format!("{e:?}"))?;
    let c = support::case("probe_vec_read(1)".into(), vec![0, h.live_objects().into()]);
    let (got, want) = mutated_case(
        "mut_heap",
        "heap.zed",
        "= heap_stats(heap).live_objects;",
        "= heap_stats(heap).live_objects + 1;",
        c,
    )?;
    assert_ne!(got, want);
    assert_eq!(got, [0, 1]);
    Ok(())
}

#[test]
fn memo_arena_rejects_unavailable_physical_wipe() -> TestRes {
    let entry_src = "import rt.memo.{memo_limits_unbounded};\n\
        import rt.memo.arena_core.{memo_arena_with_config};\n\
        main() -> int = memo_arena_with_config(memo_limits_unbounded(), #standard).heap_id;";
    let linked = support::link_staged_entry("arena_policy_ok", entry_src)?;
    let _ = support::compile_clean("arena_policy_ok", &linked)?;
    let bad_linked = support::link_staged_entry(
        "arena_policy_bad",
        &entry_src.replace("#standard", "#cryptoWipeOnDrop"),
    )?;
    let rejected = compile_source_with_mode(
        "arena_policy_bad",
        &bad_linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    let message = rejected.render_diagnostics(DiagFormat::Plain);
    assert!(
        rejected.has_errors()
            && message.contains("cryptoWipeOnDrop")
            && (message.contains("E_UNHANDLED_FAILURE") || message.contains("E_TYPE_MISMATCH")),
        "{message}"
    );
    Ok(())
}

#[test]
fn copied_handles_cannot_read_a_recycled_slot() -> TestRes {
    let src = r#"
import rt.heap.{heap_new, heap_release_live, rt_heap_live_objects};
import rt.owned.{heap_alloc_bytes_owned};
import rt.owned_core.{heap_check_owned, heap_check_ref, owned_word_as_ref};
main() -> [int] = match heap_alloc_bytes_owned(heap_new(), [17]) {
  #rtErr(e) -> [-1, e.kind],
  (h, first) -> match owned_word_as_ref(h, first) {
    #rtErr(e) -> [-2, e.kind],
    old_ref -> {
      freed = heap_release_live(h, first.word);
      match heap_alloc_bytes_owned(freed, [29]) {
        #rtErr(e) -> [-3, e.kind],
        (again, second) -> {
          a = match heap_check_ref(again, old_ref) { #rtErr(e) -> e.kind, _ -> -1 };
          b = match heap_check_owned(again, first) { #rtErr(e) -> e.kind, _ -> -1 };
          c = match heap_check_owned(again, second) { #rtErr(e) -> -e.kind, _ -> 1 };
          end = heap_release_live(again, second.word);
          [if first.word.payload == second.word.payload then 1 else 0, a, b, c, rt_heap_live_objects(end)]
        },
      }
    },
  },
};
"#;
    let j = support::JitHarness::compile("recycled_allocation", src)?;
    let result = j.call0("main")?;
    let items = support::expect_items(&result)?
        .iter()
        .map(support::expect_int)
        .collect::<Res<Vec<_>>>()?;
    assert_eq!(items, [1, 3, 3, 1, 0]);
    Ok(())
}

#[test]
fn four_way_pair_slab() -> TestRes {
    support::four_way(
        "pair_slab",
        &[
            support::case(
                "probe_pair_slab(7, 42)".to_string(),
                vec![7, 42, 1, 1, 0, 337, 8, 1, 0],
            ),
            support::case(
                "probe_pair_slab(0, 0)".to_string(),
                vec![0, 0, 1, 1, 0, 0, 8, 1, 0],
            ),
        ],
    )
}
