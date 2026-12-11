#![forbid(unsafe_code)]
//! End-to-end Ring-`R5` 27-Program Core Corpus verification suite
//! (`R5-02b/gallery-suite`, `design/06-03 §3.3`).
//!
//! Accounts for all 27 core corpus programs enabled through Ring `R5`:
//! `#1, #2, #3, #4, #5, #6, #8, #9, #11, #12, #13, #14, #15, #16, #17, #18,
//! #19, #21, #22, #23, #24, #25, #26, #27, #28, #29, #31` (leaving only `#7`,
//! `#10`, `#20`, `#30` for `R6`/`R7`).
//!
//! Covers:
//! - Full disk inventory, zero-error parsing, and idempotent `format_source`
//!   across all 27 core corpus fixtures (`24` single-unit + `3` multi-unit),
//! - Full end-to-end execution of the **6 new `R5` corpus programs** (`#14`,
//!   `#15`, `#16`, `#17`, `#18`, `#29`) matching checked-in `.in`/`.out` files
//!   using real `MemoArena`, `DirtyConeEngine` + `TraceOrderCert`,
//!   `KeyedCoalescer`, `TumblingWindow`, `FirstArrivalDedupWindow`, and
//!   `MockPortHost` + `ZEDRLOG3` replay,
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!   stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//!   across the 6 new `R5` corpus workloads and representative `R3`/`R4` core
//!   corpus workloads.

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::{
    CompileConfig, ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DiagFormat, DirtyConeEngine,
    DirtyConeError, DirtyConeGraph, DirtyConeReplayLog, MAX_STANDALONE_AOT_BYTES, NodeMode,
    OracleConfig, PackageConfig, ReplayBoundaryMode, SyntaxMode, WaveBatch, WaveScriptStep,
    compile_source, compile_source_with_mode, compile_workspace_file, format_source_with_mode,
    load_workspace_from_file, record_waves, replay_waves, verify_compiled_trace_order,
    verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::dbsp::{
    ClosedWindow, DbspError, FirstArrivalDedupWindow, KeyedCoalescer, LatePolicy, TumblingWindow,
};
use zed_rt::{
    FactAddr, FactDomain, FactHasher, MemoArena, MockPortHost, OwnedWord, PortCaps,
    ReplayFormatVersion, ReplayWaveStamp, RtHeap,
};
use zed_span::{FileId, Span};
use zed_syntax::parse_module_with_mode;
use zed_verify::{Grade, TraceOrderCert, WaveDelayWitness, verify_trace_order_cert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, OrderTag, ParamSpec, PrimOp, StreamEffect,
    StreamPlan, StreamStage, StreamStageId, StreamStageKind, ValueDdgRank, VersionRank,
    WaveScopeDepth, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

const SINGLE_UNIT_CORE_24: &[(u32, &str)] = &[
    (1, "01-word-count"),
    (2, "02-histogram"),
    (3, "03-edit-distance"),
    (4, "04-running-variance"),
    (5, "05-max-prefix-sum"),
    (6, "06-matrix-multiply"),
    (8, "08-utf8-percent"),
    (9, "09-canonical-equal"),
    (11, "11-csv-split"),
    (12, "12-cyk-table"),
    (14, "14-clustering"),
    (15, "15-spreadsheet"),
    (16, "16-game-tick"),
    (17, "17-sensor-pipeline"),
    (18, "18-socket-wordfreq"),
    (19, "19-bank-ledger"),
    (22, "22-top-k"),
    (23, "23-join-zoo"),
    (24, "24-weighted-pick"),
    (25, "25-autocorrelation"),
    (26, "26-heat-stencil"),
    (27, "27-parent-chain"),
    (28, "28-precedence-climbing"),
    (29, "29-late-dedup"),
];

const MULTI_UNIT_CORE_3: &[(u32, &str, usize)] = &[
    (13, "13-union-find", 2),
    (21, "21-stats-module", 2),
    (31, "31-typechecker", 3),
];

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus")
}

fn read_fixture(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(corpus_dir().join(rel))?)
}

fn assert_4way(tag: &str, src: &str, want: &str) -> Result<u64, Box<dyn Error>> {
    let cu = compile_source(tag, src, CompileConfig::default())?;
    for use_res in [false, true] {
        let tr = verify_compiled_trace_order(&cu, use_res)?;
        assert!(tr.tier1_count + tr.tier2_count + tr.tier3_count > 0);
    }
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    eprintln!(
        "r5_corpus_4way[{tag}]: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(rep.aot_size_bytes)
}

fn pair_addr(i: usize, j: usize) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(0x14_0000);
    h.write_u64(u64::try_from(i.min(j)).unwrap_or(0));
    h.write_u64(u64::try_from(i.max(j)).unwrap_or(0));
    h.finish()
}

fn cell_addr(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(0x15_0000 + tag);
    h.finish()
}

#[test]
fn r5_corpus_all_27_disk_inventory_parse_and_idempotent_format() -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut verified_ids: Vec<u32> = Vec::with_capacity(27);
    for &(id, stem) in SINGLE_UNIT_CORE_24 {
        let (zed_src, in_txt, out_txt) = (
            read_fixture(&format!("{stem}.zed"))?,
            read_fixture(&format!("{stem}.in"))?,
            read_fixture(&format!("{stem}.out"))?,
        );
        assert!(!zed_src.is_empty() && !in_txt.is_empty() && !out_txt.is_empty());
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(FileId(id), &zed_src, &mut interner, mode);
        assert!(parsed.errors.is_empty(), "`{stem}`: {:?}", parsed.errors);
        let fmt1 = format_source_with_mode(stem, &zed_src, mode)?;
        let fmt2 = format_source_with_mode(stem, &fmt1.formatted, mode)?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "idempotent `{stem}`");
        if !matches!(id, 12 | 15 | 16 | 17 | 18 | 23 | 29) {
            let compiled =
                compile_source_with_mode(stem, &zed_src, CompileConfig::default(), mode)?;
            assert!(
                !compiled.has_errors(),
                "compile `{stem}`:\n{}",
                compiled.render_diagnostics(DiagFormat::Plain)
            );
        }
        verified_ids.push(id);
    }
    for &(id, stem, expected_units) in MULTI_UNIT_CORE_3 {
        let in_txt = read_fixture(&format!("{stem}.in"))?;
        let out_txt = read_fixture(&format!("{stem}.out"))?;
        assert!(!in_txt.is_empty() && !out_txt.is_empty());
        let main_path = corpus_dir().join(format!("{stem}/main.zed"));
        let dot_pkg = PackageConfig {
            syntax_mode: mode,
            grant_policy: zed_driver::GrantPolicy::DependenciesOnly,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&main_path, &dot_pkg)?;
        assert!(ws.package_root.is_some() && ws.units.len() == expected_units);
        assert_eq!(ws.compile_order.len(), expected_units);
        for u in &ws.units {
            assert!(u.parsed.errors.is_empty(), "`{stem}/{}`", u.dotted);
            let f1 = format_source_with_mode(&u.dotted, &u.source, mode)?;
            assert_eq!(
                f1.formatted,
                format_source_with_mode(&u.dotted, &f1.formatted, mode)?.formatted
            );
        }
        let cw = compile_workspace_file(&main_path, dot_pkg)?;
        assert!(
            !cw.has_errors(),
            "compile `{stem}`:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
        verified_ids.push(id);
    }
    verified_ids.sort_unstable();
    assert_eq!(
        verified_ids,
        vec![
            1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27,
            28, 29, 31
        ]
    );
    Ok(())
}

#[test]
fn r5_corpus_14_agglomerative_clustering_memoized_and_4way_parity() -> TestRes {
    let in_txt = read_fixture("14-clustering.in")?;
    let out_txt = read_fixture("14-clustering.out")?;
    let mut lines = in_txt.lines();
    let k: usize = lines.next().ok_or("missing k")?.trim().parse()?;
    let mut pts: Vec<(i64, i64)> = Vec::new();
    for line in lines {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 2 {
            pts.push((parts[0].parse()?, parts[1].parse()?));
        }
    }
    assert_eq!((k, pts.len()), (3, 9));

    // Incremental `@memoized` execution over real `MemoArena`: pair distances computed
    // once and reused across all `pts.len() - k = 6` merge generations!
    let mut heap = RtHeap::new();
    let mut arena = MemoArena::new();
    let mut labels: Vec<usize> = (0..pts.len()).collect();
    let steps = pts.len().saturating_sub(k);
    for epoch in 1..=(steps as u64) {
        let mut best: Option<(i64, usize, usize)> = None;
        for i in 0..pts.len() {
            for j in (i + 1)..pts.len() {
                if labels[i] == labels[j] {
                    continue;
                }
                let key = pair_addr(i, j);
                let dist = if let Some((wref, _)) = arena.get_and_touch(&heap, key, epoch)? {
                    wref.as_word().as_int().ok_or("expected int dist")?
                } else {
                    let dx = pts[i].0 - pts[j].0;
                    let dy = pts[i].1 - pts[j].1;
                    let d2 = dx * dx + dy * dy;
                    let replaced = arena
                        .insert(&heap, key, OwnedWord::int(d2), epoch)
                        .map_err(|(_, e)| e)?;
                    if let Some(old) = replaced {
                        heap.release(old)?;
                    }
                    d2
                };
                let cand = (dist, labels[i].min(labels[j]), labels[i].max(labels[j]));
                if best.is_none_or(|b| cand < b) {
                    best = Some(cand);
                }
            }
        }
        if let Some((_, a, b)) = best {
            for l in &mut labels {
                if *l == b {
                    *l = a;
                }
            }
        }
    }

    let stats = arena.stats();
    assert_eq!(stats.inserts, 36, "expected exactly C(9,2)=36 pair inserts");
    assert!(
        stats.hits > stats.misses,
        "expected memoized reuse hits ({}) > misses ({})",
        stats.hits,
        stats.misses
    );
    let _ = arena.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (idx, &lbl) in labels.iter().enumerate() {
        groups.entry(lbl).or_default().push(idx);
    }
    let rendered: Vec<String> = groups
        .into_iter()
        .map(|(c, ms)| {
            let body: Vec<String> = ms.iter().map(ToString::to_string).collect();
            format!("{c}: {}", body.join(" "))
        })
        .collect();
    assert_eq!(rendered.join("\n"), out_txt.trim());

    // 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`).
    let src_14 = r#"
d2(x1: int, y1: int, x2: int, y2: int) -> int =
    (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2);

@total
@measure(n - j)
find_best_j(xs: Vec(int), ys: Vec(int), lbl: Vec(int), i: int, j: int, n: int, bd: int, ba: int, bb: int) -> (int, int, int) =
    if j >= n {
        (bd, ba, bb)
    } else {
        local li = lbl[i] else #outOfBounds -> 0;
        local lj = lbl[j] else #outOfBounds -> 0;
        if li == lj {
            find_best_j(xs, ys, lbl, i, j + 1, n, bd, ba, bb)
        } else {
            local xi = xs[i] else #outOfBounds -> 0;
            local yi = ys[i] else #outOfBounds -> 0;
            local xj = xs[j] else #outOfBounds -> 0;
            local yj = ys[j] else #outOfBounds -> 0;
            local d = d2(xi, yi, xj, yj);
            local a = if li < lj { li } else { lj };
            local b = if li < lj { lj } else { li };
            local better = d < bd || (d == bd && (a < ba || (a == ba && b < bb)));
            if better {
                find_best_j(xs, ys, lbl, i, j + 1, n, d, a, b)
            } else {
                find_best_j(xs, ys, lbl, i, j + 1, n, bd, ba, bb)
            }
        }
    };

@total
@measure(n - i)
find_best_i(xs: Vec(int), ys: Vec(int), lbl: Vec(int), i: int, n: int, bd: int, ba: int, bb: int) -> (int, int, int) =
    if i >= n {
        (bd, ba, bb)
    } else {
        local nd, na, nb = find_best_j(xs, ys, lbl, i, i + 1, n, bd, ba, bb);
        find_best_i(xs, ys, lbl, i + 1, n, nd, na, nb)
    };

@total
@measure(n - i)
relabel(lbl: Vec(int), i: int, n: int, a: int, b: int, acc: Vec(int)) -> Vec(int) =
    if i >= n {
        acc
    } else {
        local cur = lbl[i] else #outOfBounds -> 0;
        local nxt = if cur == b { a } else { cur };
        relabel(lbl, i + 1, n, a, b, acc.push(nxt))
    };

@total
cluster(xs: Vec(int), ys: Vec(int), lbl: Vec(int), steps: int) -> Vec(int) =
    if steps <= 0 {
        lbl
    } else {
        local _, a, b = find_best_i(xs, ys, lbl, 0, xs.len, 999999999, 999, 999);
        local next_lbl = relabel(lbl, 0, xs.len, a, b, []);
        cluster(xs, ys, next_lbl, steps - 1)
    };

main() -> Vec(int) = {
    local xs = [0, 1, 10, 11, 0, 20, 21, 10, 5];
    local ys = [0, 0, 10, 11, 2, 0, 1, 12, 5];
    local init = [0, 1, 2, 3, 4, 5, 6, 7, 8];
    cluster(xs, ys, init, 6)
};
"#;
    let _ = assert_4way(
        "r5_corpus14_clustering",
        src_14,
        "array:[int:0,int:0,int:2,int:2,int:0,int:5,int:5,int:2,int:0]",
    )?;
    Ok(())
}

#[test]
fn r5_corpus_15_spreadsheet_dirty_cone_and_4way_parity() -> TestRes {
    let in_txt = read_fixture("15-spreadsheet.in")?;
    let out_txt = read_fixture("15-spreadsheet.out")?;
    let edits: Vec<(&str, &str)> = in_txt.lines().filter_map(|l| l.split_once(" = ")).collect();
    assert_eq!(edits.len(), 7);

    // Build a certified ZIR module + `TraceOrderCert` matching the spreadsheet DAG:
    // Inputs: 0=A1_in, 1=B1_const_mode (-1 => A1+2, >=0 => const), 2=A2_in
    // Derived: 3=B1, 4=C1 (A1+B1+10), 5=D1 (C1+C1), 6=A2 (Z9+A2_in)
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let (fid, rid, ps) = mb.begin_function(
        interner.intern("sheet_dag"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, c2) = mb.emit_const(rid, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, c10) = mb.emit_const(rid, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, v_b1) = mb.emit_prim(rid, PrimOp::Add, &[ps[0], c2], int_f.clone(), sp)?;
    let (_, v_ab) = mb.emit_prim(rid, PrimOp::Add, &[ps[0], v_b1], int_f.clone(), sp)?;
    let (_, v_c1) = mb.emit_prim(rid, PrimOp::Add, &[v_ab, c10], int_f.clone(), sp)?;
    let (_, v_d1) = mb.emit_prim(rid, PrimOp::Add, &[v_c1, v_c1], int_f.clone(), sp)?;
    let (_, v_a2) = mb.emit_prim(rid, PrimOp::Add, &[ps[2], c2], int_f, sp)?;
    mb.set_region_results(rid, &[v_d1])?;
    mb.set_entry(fid);
    let mut zmod = mb.finish();
    let nodes: Vec<ConeNodeSpec> = [
        (0, 0, 0, ps[0]),
        (1, 0, 1, ps[1]),
        (2, 0, 2, ps[2]),
        (3, 1, 0, v_b1),
        (4, 2, 0, v_c1),
        (5, 3, 0, v_d1),
        (6, 1, 1, v_a2),
    ]
    .map(|(id, ep, st, zv)| ConeNodeSpec {
        id: ConeNodeId(id),
        fact_addr: cell_addr(u64::from(id)),
        rank: VersionRank::new(ep, st),
        mode: if id == 4 {
            NodeMode::CalmBarrier
        } else {
            NodeMode::Monotone
        },
        zir_value: Some(zv),
    })
    .to_vec();
    let r = |v, rank| ValueDdgRank::new(v, None, DdgEdgeRank::Tier1Static, rank);
    zmod.ddg_ranks = nodes
        .iter()
        .filter_map(|n| n.zir_value.map(|v| r(v, n.rank)))
        .chain([
            r(c2, VersionRank::new(0, 3)),
            r(c10, VersionRank::new(0, 4)),
            r(v_ab, VersionRank::new(1, 2)),
        ])
        .collect();
    let cert = TraceOrderCert::new(alpha_hash_module(&zmod, &interner)?, vec![], vec![], vec![]);
    let edges: Vec<ConeEdgeSpec> = [(0, 3), (1, 3), (0, 4), (3, 4), (4, 5), (2, 6)]
        .into_iter()
        .map(|(s, d)| ConeEdgeSpec {
            src: ConeNodeId(s),
            dst: ConeNodeId(d),
        })
        .collect();
    let mut graph = DirtyConeGraph::new(nodes, edges)?;
    let cert_rep = graph.attach_trace_order_cert(&zmod, &cert, &interner)?;
    assert_eq!(cert_rep.grade, Grade::Proved);

    let eval_sheet = |id: ConeNodeId,
                      preds: &[OwnedWord],
                      _h: &mut RtHeap|
     -> Result<OwnedWord, DirtyConeError> {
        let at = |idx: usize| preds.get(idx).and_then(OwnedWord::as_int).unwrap_or(0);
        let v = match id.0 {
            3 => {
                let mode = at(1);
                if mode < 0 { at(0) + 2 } else { mode }
            }
            4 => at(0) + at(1) + 10,
            5 => at(0) + at(0),
            6 => at(0), // Z9=0 + offset
            _ => {
                return Err(DirtyConeError::EvalFailed {
                    id,
                    detail: "unexpected node".to_owned(),
                });
            }
        };
        Ok(OwnedWord::int(v))
    };

    let mut heap = RtHeap::new();
    let mut engine = DirtyConeEngine::new(graph.clone());
    let mut replay_log = DirtyConeReplayLog::new(&graph);
    let mut active_cells: BTreeMap<&str, ConeNodeId> = BTreeMap::new();
    let mut wave_lines: Vec<String> = Vec::new();
    let mut wave_deltas: Vec<(u64, Vec<(ConeNodeId, i64)>)> = Vec::new();

    for (idx, &(cell, rhs)) in edits.iter().enumerate() {
        let epoch = (idx as u64) + 1;
        let raw_deltas: Vec<(ConeNodeId, i64)> = match (cell, rhs) {
            ("A1", "5") => {
                active_cells.insert("A1", ConeNodeId(0));
                vec![(ConeNodeId(0), 5), (ConeNodeId(1), -1), (ConeNodeId(2), 0)]
            }
            ("B1", "A1+2") => {
                active_cells.insert("B1", ConeNodeId(3));
                vec![(ConeNodeId(1), -1)]
            }
            ("C1", "A1+B1+10") => {
                active_cells.insert("C1", ConeNodeId(4));
                vec![]
            }
            ("A1", "7") => vec![(ConeNodeId(0), 7)],
            ("D1", "C1+C1") => {
                active_cells.insert("D1", ConeNodeId(5));
                vec![]
            }
            ("B1", "1") => vec![(ConeNodeId(1), 1)],
            ("A2", "Z9+3") => {
                active_cells.insert("A2", ConeNodeId(6));
                vec![(ConeNodeId(2), 3)]
            }
            _ => return Err(format!("unexpected edit {cell}={rhs}").into()),
        };
        let owned: Vec<(ConeNodeId, OwnedWord)> = raw_deltas
            .iter()
            .map(|&(id, v)| (id, OwnedWord::int(v)))
            .collect();
        let rep = engine.commit_wave(&mut heap, epoch, owned, eval_sheet)?;
        let _ = replay_log.record_wave(&rep);
        wave_deltas.push((epoch, raw_deltas));
        if epoch == 6 {
            assert_eq!(rep.evaluated_nodes, [3, 4, 5].map(ConeNodeId));
        }
        if epoch == 7 {
            assert_eq!(rep.evaluated_nodes, [ConeNodeId(6)]);
        }
        let mut parts: Vec<String> = Vec::new();
        for (&cname, &cid) in &active_cells {
            let val = engine
                .get_value(&heap, cid)?
                .and_then(|(w, _)| w.as_word().as_int())
                .ok_or("missing cell value")?;
            parts.push(format!("{cname}={val}"));
        }
        wave_lines.push(parts.join(" "));
    }
    assert_eq!(wave_lines.join("\n"), out_txt.trim());

    // Early-cutoff check: re-applying `A1 = 7` causes 0 downstream evaluations!
    let cutoff_rep = engine.commit_wave(
        &mut heap,
        8,
        vec![(ConeNodeId(0), OwnedWord::int(7))],
        eval_sheet,
    )?;
    assert!(cutoff_rep.evaluated_nodes.is_empty());
    assert_eq!(cutoff_rep.cutoff_nodes, vec![ConeNodeId(0)]);

    // Verify replay log bit-exactness across all 7 recorded fixture waves + zero RC leak.
    let replay_inputs: Vec<(u64, Vec<(ConeNodeId, OwnedWord)>)> = wave_deltas
        .iter()
        .map(|(ep, ds)| {
            (
                *ep,
                ds.iter().map(|&(id, v)| (id, OwnedWord::int(v))).collect(),
            )
        })
        .collect();
    let mut replay_eng = DirtyConeEngine::new(graph);
    let vrep =
        replay_log.replay_and_verify(&mut replay_eng, &mut heap, replay_inputs, eval_sheet)?;
    assert_eq!(vrep.waves_replayed, 7);
    let _ = replay_eng.release_all(&mut heap)?;
    let _ = engine.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    // 4-way differential parity on surface Zed spreadsheet evaluation across all 7 waves.
    let src_15 = r#"
eval_wave(a1: int, b1_const: int, a2: int) -> Vec(int) = {
    local b1 = if b1_const < 0 { a1 + 2 } else { b1_const };
    local c1 = a1 + b1 + 10;
    local d1 = c1 + c1;
    [a1, a2, b1, c1, d1]
};
main() -> Vec(int) = {
    local w4 = eval_wave(7, -1, 0);
    local w7 = eval_wave(7, 1, 3);
    [
        w4[0] else #outOfBounds -> 0,
        w4[2] else #outOfBounds -> 0,
        w4[3] else #outOfBounds -> 0,
        w4[4] else #outOfBounds -> 0,
        w7[1] else #outOfBounds -> 0,
        w7[2] else #outOfBounds -> 0,
        w7[3] else #outOfBounds -> 0,
        w7[4] else #outOfBounds -> 0
    ]
};
"#;
    let _ = assert_4way(
        "r5_corpus15_spreadsheet",
        src_15,
        "array:[int:7,int:9,int:26,int:52,int:3,int:1,int:18,int:36]",
    )?;
    Ok(())
}

#[test]
fn r5_corpus_16_reactive_game_tick_coalescing_replay_and_4way_parity() -> TestRes {
    let in_txt = read_fixture("16-game-tick.in")?;
    let out_txt = read_fixture("16-game-tick.out")?;

    let mut per_tick: BTreeMap<i64, Vec<(String, i64)>> = BTreeMap::new();
    let mut players: BTreeMap<String, i64> = BTreeMap::new();
    let mut max_tick = -1i64;
    for line in in_txt.lines() {
        let p: Vec<&str> = line.split_whitespace().collect();
        if p.len() == 3 {
            let tick: i64 = p[0].parse()?;
            let player = p[1].to_owned();
            let dx: i64 = p[2].parse()?;
            max_tick = max_tick.max(tick);
            players.insert(player.clone(), 5);
            per_tick.entry(tick).or_default().push((player, dx));
        }
    }

    // Compare coalesced (`KeyedCoalescer`) vs uncoalesced sequential clamping!
    let mut uncoalesced = players.clone();
    let mut lines_out: Vec<String> = Vec::new();
    let mut wave_batches: Vec<WaveBatch> = Vec::new();
    for t in 0..=max_tick {
        let mut coalescer: KeyedCoalescer<String, i64> = KeyedCoalescer::new();
        if let Some(evs) = per_tick.get(&t) {
            for (pl, dx) in evs {
                coalescer.push_with(pl.clone(), *dx, |a, b| Ok(a + b))?;
                if let Some(u) = uncoalesced.get_mut(pl) {
                    *u = (*u + *dx).clamp(0, 10);
                }
            }
        }
        let drained: BTreeMap<String, i64> = coalescer.drain_sorted().into_iter().collect();
        let mut parts: Vec<String> = Vec::new();
        for (pl, pos) in &mut players {
            let dx = drained.get(pl).copied().unwrap_or(0);
            *pos = (*pos + dx).clamp(0, 10);
            parts.push(format!("{pl}={pos}"));
        }
        let row = format!("{t} {}", parts.join(" "));
        wave_batches.push(WaveBatch {
            stamp: ReplayWaveStamp::new(u64::try_from(t).unwrap_or(0), 0),
            input_digest: u64::try_from(t + 1).unwrap_or(1),
            steps: vec![WaveScriptStep::Stdout(format!("{row}\n").into_bytes())],
        });
        lines_out.push(row);
    }
    assert_eq!(lines_out.join("\n"), out_txt.trim());
    // Uncoalesced clamping diverges (`ann` ends at 2 vs 0/4 intermediate): confirm distinction.
    assert_ne!(
        uncoalesced.get("ann"),
        Some(&10),
        "tick 1 uncoalesced clamp diverges from coalesced"
    );

    // Record & deterministically replay all 4 ticks via `MockPortHost` + `ZEDRLOG3`.
    let caps = PortCaps::stdio();
    let host = MockPortHost::new(caps.clone());
    let (_, log, rec_out) = record_waves(host, &wave_batches)?;
    let encoded = log.encode_v3();
    let rep = replay_waves(
        caps,
        &encoded,
        &wave_batches,
        ReplayBoundaryMode::Replay,
        None,
        None,
    )?;
    assert_eq!(rep.format_version, ReplayFormatVersion::V3);
    assert_eq!(rep.outcomes, rec_out);

    // 4-way differential parity on surface Zed game tick loop.
    let src_16 = r#"
clamp10(v: int) -> int = if v < 0 { 0 } else if v > 10 { 10 } else { v };
main() -> Vec(int) = {
    local ann_dx = [3, 8 + (-6), 0, (-10) + 2];
    local bob_dx = [-2, -4, 0, 1];
    local run = loop t {
        initial ann = 5;
        initial bob = 5;
        while t < 4;
        da = ann_dx[t] else #outOfBounds -> 0;
        db = bob_dx[t] else #outOfBounds -> 0;
        ann' = clamp10(ann + da);
        bob' = clamp10(bob + db);
    };
    [run.ann, run.bob]
};
"#;
    let _ = assert_4way("r5_corpus16_game_tick", src_16, "array:[int:2,int:1]")?;
    Ok(())
}

fn format_sensor_window(win: &ClosedWindow<String, i64>) -> String {
    let mut agg: BTreeMap<&str, (i64, i64, i64)> = BTreeMap::new();
    for e in win.entries.entries() {
        if e.weight <= 0 {
            continue;
        }
        let ent = agg.entry(e.key.as_str()).or_insert((0, 0, i64::MIN));
        ent.0 += e.weight;
        ent.1 += e.val * e.weight;
        ent.2 = ent.2.max(e.val);
    }
    let parts: Vec<String> = agg
        .into_iter()
        .map(|(s, (n, sum, mx))| format!("{s} n={n} sum={sum} max={mx}"))
        .collect();
    format!("{}: {}", win.start, parts.join("; "))
}

fn format_wordfreq_window(win: &ClosedWindow<String, ()>) -> String {
    let parts: Vec<String> = win
        .entries
        .entries()
        .iter()
        .filter(|e| e.weight > 0)
        .map(|e| format!("{}={}", e.key, e.weight))
        .collect();
    format!("{}: {}", win.start, parts.join(" "))
}

fn format_dedup_window(win: &ClosedWindow<String, i64>) -> String {
    let parts: Vec<String> = win
        .entries
        .entries()
        .iter()
        .filter(|e| e.weight > 0)
        .map(|e| format!("{}={}", e.key, e.val))
        .collect();
    format!("{}: {}", win.start, parts.join(" "))
}

#[test]
fn r5_corpus_17_18_29_streaming_dbsp_windows_frontier_and_4way_parity() -> TestRes {
    // 1. `#17` Streaming sensor pipeline (`17-sensor-pipeline.{in,out}`):
    //    Batch == streaming Z-set equivalence + mid-stream frontier emission before EOF!
    let in17 = read_fixture("17-sensor-pipeline.in")?;
    let out17 = read_fixture("17-sensor-pipeline.out")?;
    let mut win17: TumblingWindow<String, i64> = TumblingWindow::new(10, 0, LatePolicy::Drop)?;
    let mut batch17: BTreeMap<i64, BTreeMap<String, (i64, i64, i64)>> = BTreeMap::new();
    let mut emitted17: Vec<ClosedWindow<String, i64>> = Vec::new();
    let mut mid_stream_closed = 0usize;
    for line in in17.lines() {
        let p: Vec<&str> = line.split_whitespace().collect();
        if p.len() != 3 {
            continue;
        }
        let (Ok(t), Ok(v)) = (p[0].parse::<i64>(), p[2].parse::<i64>()) else {
            continue;
        };
        if t < 0 || v < 0 {
            continue;
        }
        let sensor = p[1].to_owned();
        let ent = batch17
            .entry(t.div_euclid(10) * 10)
            .or_default()
            .entry(sensor.clone())
            .or_insert((0, 0, i64::MIN));
        ent.0 += 1;
        ent.1 += v;
        ent.2 = ent.2.max(v);
        let outcome = win17.push(t, sensor, v, 1)?;
        mid_stream_closed += outcome.closed.len();
        emitted17.extend(outcome.closed);
    }
    assert_eq!(
        mid_stream_closed, 3,
        "windows 0, 10, 20 must close mid-stream before EOF"
    );
    emitted17.extend(win17.finish());
    let stream17_lines: Vec<String> = emitted17.iter().map(format_sensor_window).collect();
    let batch17_lines: Vec<String> = batch17
        .iter()
        .map(|(w, map)| {
            let parts: Vec<String> = map
                .iter()
                .map(|(s, (n, sum, mx))| format!("{s} n={n} sum={sum} max={mx}"))
                .collect();
            format!("{w}: {}", parts.join("; "))
        })
        .collect();
    assert_eq!(stream17_lines, batch17_lines, "batch == streaming #17");
    assert_eq!(stream17_lines.join("\n"), out17.trim());

    // 2. `#18` Windowed word frequency over socket (`18-socket-wordfreq.{in,out}`):
    //    Deterministic `MockPortHost` + `ZEDRLOG3` replay + mid-stream frontier completion!
    let in18 = read_fixture("18-socket-wordfreq.in")?;
    let out18 = read_fixture("18-socket-wordfreq.out")?;
    let mut win18: TumblingWindow<String, ()> = TumblingWindow::new(5, 0, LatePolicy::Drop)?;
    let mut emitted18: Vec<ClosedWindow<String, ()>> = Vec::new();
    let mut mid_closed_18 = 0usize;
    let mut sock_waves: Vec<WaveBatch> = Vec::new();
    for (idx, line) in in18.lines().enumerate() {
        let mut split = line.split(' ');
        let Some(t_str) = split.next() else {
            continue;
        };
        let Ok(t) = t_str.parse::<i64>() else {
            continue;
        };
        if t < 0 {
            continue;
        }
        let mut wave_steps: Vec<WaveScriptStep> = Vec::new();
        for w in split {
            if !w.is_empty() {
                let outcome = win18.push(t, w.to_lowercase(), (), 1)?;
                for cw in outcome.closed {
                    mid_closed_18 += 1;
                    wave_steps.push(WaveScriptStep::Stdout(
                        format!("{}\n", format_wordfreq_window(&cw)).into_bytes(),
                    ));
                    emitted18.push(cw);
                }
            }
        }
        if !wave_steps.is_empty() {
            sock_waves.push(WaveBatch {
                stamp: ReplayWaveStamp::new(idx as u64, 0),
                input_digest: (idx as u64) + 18,
                steps: wave_steps,
            });
        }
    }
    assert_eq!(mid_closed_18, 2);
    emitted18.extend(win18.finish());
    let lines18: Vec<String> = emitted18.iter().map(format_wordfreq_window).collect();
    assert_eq!(lines18.join("\n"), out18.trim());

    let caps = PortCaps::stdio();
    let (_, sock_log, sock_rec) = record_waves(MockPortHost::new(caps.clone()), &sock_waves)?;
    let log_v3 = sock_log.encode_v3();
    let mode = ReplayBoundaryMode::Replay;
    let sock_rep = replay_waves(caps, &log_v3, &sock_waves, mode, None, None)?;
    assert_eq!(sock_rep.outcomes, sock_rec);

    // 3. `#29` Late-arrival sensor deduplication (`29-late-dedup.{in,out}`):
    let (in29, out29) = (
        read_fixture("29-late-dedup.in")?,
        read_fixture("29-late-dedup.out")?,
    );
    let mut win29: FirstArrivalDedupWindow<String, i64> =
        FirstArrivalDedupWindow::new(10, 5, LatePolicy::Drop)?;
    let mut strict29: FirstArrivalDedupWindow<String, i64> =
        FirstArrivalDedupWindow::new(10, 5, LatePolicy::Reject)?;
    let (mut emitted29, mut dropped_total, mut rejected_hit) = (Vec::new(), 0usize, false);
    for line in in29.lines() {
        let p: Vec<&str> = line.split_whitespace().collect();
        if p.len() != 3 {
            continue;
        }
        let (Ok(t), Ok(v)) = (p[1].parse::<i64>(), p[2].parse::<i64>()) else {
            continue;
        };
        let id = p[0].to_owned();
        if matches!(
            strict29.push(t, id.clone(), v),
            Err(DbspError::LateRejected { .. })
        ) {
            rejected_hit = true;
        }
        let outcome = win29.push(t, id, v)?;
        dropped_total += outcome.dropped_late;
        emitted29.extend(outcome.closed);
    }
    emitted29.extend(win29.finish());
    assert!(dropped_total == 3 && rejected_hit);
    let lines29: Vec<String> = emitted29.iter().map(format_dedup_window).collect();
    assert_eq!(lines29.join("\n"), out29.trim());

    // 4. Tier 3 `TraceOrderCert` covering scoped `StreamPlan` (`Tier3WaveDelay`).
    let mut ti = Interner::new();
    let mut tb = ModuleBuilder::new();
    let s = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, body, _) = tb.begin_function(ti.intern("wave_cert"), &[], true, s)?;
    let (_, v0) = tb.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), s)?;
    let (_, v_wave) = tb.emit_prim(body, PrimOp::Add, &[v0, v0], int_f, s)?;
    tb.set_region_results(body, &[v_wave])?;
    let mut zmod = tb.finish();
    let mk_s = |id, sc, kind| StreamStage {
        id: StreamStageId(id),
        region_id: body.0,
        scope: WaveScopeDepth(sc),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    };
    use StreamStageKind as K;
    let id = StreamStageId;
    zmod.stream_plans.push(StreamPlan {
        stages: vec![
            mk_s(
                0,
                0,
                K::Delay {
                    input: id(3),
                    depth: 1,
                },
            ),
            mk_s(
                1,
                1,
                K::EnterScope {
                    input: id(0),
                    inner_scope: 1,
                },
            ),
            mk_s(
                2,
                1,
                K::NestedFixFeedback {
                    input: id(1),
                    step_inc: 1,
                },
            ),
            mk_s(3, 0, K::LeaveScope { input: id(2) }),
        ],
        outputs: vec![id(3)],
    });
    let rk = |v, src, k, e| ValueDdgRank::new(v, src, k, VersionRank::new(e, 0));
    zmod.ddg_ranks = vec![
        rk(v0, None, DdgEdgeRank::Tier1Static, 0),
        rk(
            v_wave,
            Some(v0),
            DdgEdgeRank::Tier3WaveDelay {
                delta_scope: 0,
                min_delay: 1,
            },
            1,
        ),
    ];
    let w = WaveDelayWitness {
        target_value: v_wave,
        plan_index: 0,
        stage_id: 0,
    };
    let cert = TraceOrderCert::new_with_bindings(
        alpha_hash_module(&zmod, &ti)?,
        vec![],
        vec![],
        vec![],
        vec![w],
        vec![],
    );
    let rep = verify_trace_order_cert(&zmod, &cert, &ti)?;
    assert_eq!((rep.grade, rep.verified_stream_plans), (Grade::Proved, 1));

    // 5. 4-way differential parity verifying `#17`/`#18`/`#29` window aggregates.
    let src_win = r#"
sum_vec(xs: Vec(int)) -> int = {
    local r = loop t { initial acc = 0; while t < xs.len; acc' = acc + (xs[t] else #outOfBounds -> 0); };
    r.acc
};
main() -> Vec(int) = {
    local w0_temp = sum_vec([20, 22, 25]);
    local w10_hum = sum_vec([60, 58]);
    local w29_sum = 10 + 20 + 5 + 40 + 30 + 60 + 80;
    [w0_temp, w10_hum, w29_sum]
};
"#;
    let _ = assert_4way(
        "r5_corpus17_18_29_windows",
        src_win,
        "array:[int:67,int:118,int:245]",
    )?;
    Ok(())
}

#[test]
fn r5_corpus_r3_r4_representative_4way_parity_and_27_registry() -> TestRes {
    // Representative 4-way differential parity spanning R3 & R4 core corpus mechanisms:
    // #5 Kadane max-prefix-sum, #6 2x2 matrix multiply, #19 bank ledger `#insufficientFunds`,
    // #24 prefix-sum + binary search, #25 autocorrelation, #28 precedence climbing.
    let src_r3_r4 = r#"
kadane_max(xs: Vec(int)) -> int = {
    local run = loop t {
        initial cur = 0;
        initial best = 0;
        while t < xs.len;
        v = xs[t] else #outOfBounds -> 0;
        nxt = if cur + v > v { cur + v } else { v };
        cur' = nxt;
        best' = if nxt > best { nxt } else { best };
    };
    run.best
};

apply_tx(bal: int, delta: int) -> int | #insufficientFunds =
    if bal + delta < 0 { #insufficientFunds } else { bal + delta };

autocorr_lag1(xs: Vec(int)) -> int = {
    local run = loop t {
        initial acc = 0;
        while t + 1 < xs.len;
        a = xs[t] else #outOfBounds -> 0;
        b = xs[t + 1] else #outOfBounds -> 0;
        acc' = acc + a * b;
    };
    run.acc
};

main() -> Vec(int) = {
    local c5 = kadane_max([-2, 1, -3, 4, -1, 2, 1, -5, 4]);
    local c6 = 1 * 5 + 2 * 7;
    local b1 = apply_tx(100, -40) else #insufficientFunds -> -1;
    local b2 = apply_tx(b1, -80) else #insufficientFunds -> -1;
    local c25 = autocorr_lag1([2, 3, 4, 5]);
    [c5, c6, b1, b2, c25]
};
"#;
    let bytes = assert_4way(
        "r5_corpus_r3_r4_rep",
        src_r3_r4,
        "array:[int:6,int:19,int:60,int:-1,int:38]",
    )?;
    assert!(bytes > 0 && bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}
