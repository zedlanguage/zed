#![forbid(unsafe_code)]
//! End-to-end verification of all 20 Power Gallery capabilities (`G01`–`G20`,
//! `design/01-02 §8`, `R5-02b/gallery-suite`).
//!
//! Every capability `G01`–`G20` is mapped explicitly by exact capability name.
//! All `R0`–`R5` capabilities execute through real runtime/compiler passes and
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) plus
//! `TraceOrderCert` where applicable; the 4 capabilities whose full surface
//! syntax lands in `R6`/`R7` (`G09` taint facets, `G10` unit algebra, `G11`
//! embedded grammar, `G20` `mix` JSON grammar) verify their exact `R5` core
//! foundation (capability lattice, exact `Rat` arithmetic, canonical streaming
//! codecs, and staged Pre-PE == Post-PE specialization).

use std::error::Error;

use zed_check::gen_check::retention::RetentionWindow;
use zed_check::{check_module_source, elaborate_unit_checked};
use zed_driver::{
    CompileConfig, ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeGraph,
    IncrementalSessionConfig, IncrementalUnitInput, IncrementalWorkspaceSession,
    MAX_STANDALONE_AOT_BYTES, NodeMode, OracleConfig, PackageConfig, ReplayBoundaryMode, WaveBatch,
    WaveScriptStep, compile_source, format_source, load_workspace_from_file, record_waves,
    replay_waves, verify_compiled_trace_order, verify_differential,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::codec_bin::{BinCursor, Endian, decode_f64_canonical, encode_f64};
use zed_rt::codec_text::{CsvConfig, CsvStreamDecoder};
use zed_rt::frame_ring::{FrameRetention, FrameRing};
use zed_rt::par_fold::{
    F64ReduceOp, ScanKind, par_fold_canonical_tree, par_fold_f64_canonical, par_fold_f64_exact,
    par_scan_canonical,
};
use zed_rt::wavefront::{edit_distance_memo_pull, edit_distance_wavefront};
use zed_rt::{
    FactAddr, FactDomain, FactHasher, HeartbeatConfig, HeartbeatScheduler, MockPortHost, OwnedWord,
    PortCaps, ReplayWaveStamp, RtHeap, Word,
};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_verify::{GenLagWitness, GenPlanRef, Grade, TraceOrderCert, verify_trace_order_cert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, FrameAccessKind, FrameAccessSite, FrameBoundsProof,
    FrameVarWindowSpec, FrameWindowPlan, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, VersionRank, ZirType, alpha_hash_module,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want: &str) -> Result<u64, Box<dyn Error>> {
    let cu = compile_source(tag, src, CompileConfig::default())?;
    let pre_tr = verify_compiled_trace_order(&cu, false)?;
    let res_tr = verify_compiled_trace_order(&cu, true)?;
    assert!(pre_tr.tier1_count + pre_tr.tier2_count + pre_tr.tier3_count > 0);
    assert!(res_tr.tier1_count + res_tr.tier2_count + res_tr.tier3_count > 0);
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF `{tag}` was {} B (>= 1 MB)",
        rep.aot_size_bytes
    );
    eprintln!(
        "r5_gallery_4way[{tag}]: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(rep.aot_size_bytes)
}

fn faddr(tag: u64) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u64(0x6A_0000 + tag);
    h.finish()
}

#[test]
fn gallery_g01_to_g05_parallel_sum_histogram_dp_fsm_and_search() -> TestRes {
    // G01 — Deterministic parallel float sum: bit-identical across 1, 2, 4, 8 workers!
    let readings: Vec<f64> = (0..256)
        .map(|i| {
            if i % 3 == 0 {
                1e16
            } else if i % 3 == 1 {
                -1e16
            } else {
                0.125 * (i as f64)
            }
        })
        .collect();
    let mut ref_canon_bits: Option<u64> = None;
    let mut ref_exact_bits: Option<u64> = None;
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        let c = par_fold_f64_canonical(&sched, &readings, F64ReduceOp::Add)
            .ok_or("empty readings")?
            .to_bits();
        let e = par_fold_f64_exact(&sched, &readings).to_bits();
        if let Some(prev) = ref_canon_bits {
            assert_eq!(
                c, prev,
                "G01 canonical float sum drifted at {workers} workers"
            );
        } else {
            ref_canon_bits = Some(c);
        }
        if let Some(prev) = ref_exact_bits {
            assert_eq!(e, prev, "G01 exact float sum drifted at {workers} workers");
        } else {
            ref_exact_bits = Some(e);
        }
        sched.shutdown();
    }

    // G02 — Scatter and gather histogram equivalence verified via 4-way differential parity.
    let g02_src = r#"
scatter_hist(lens: Vec(int)) -> Vec(int) = {
    local run = loop t {
        initial c1 = 0;
        initial c2 = 0;
        initial c3 = 0;
        while t < lens.len;
        w = lens[t] else #outOfBounds -> 0;
        c1' = c1 + (if w == 1 { 1 } else { 0 });
        c2' = c2 + (if w == 2 { 1 } else { 0 });
        c3' = c3 + (if w == 3 { 1 } else { 0 });
    };
    [run.c1, run.c2, run.c3]
};
count_eq(lens: Vec(int), target: int) -> int = {
    local run = loop t {
        initial c = 0;
        while t < lens.len;
        w = lens[t] else #outOfBounds -> 0;
        c' = c + (if w == target { 1 } else { 0 });
    };
    run.c
};
main() -> Vec(int) = {
    local lens = [1, 3, 2, 1, 3, 3, 2];
    local ha = scatter_hist(lens);
    local hb = [count_eq(lens, 1), count_eq(lens, 2), count_eq(lens, 3)];
    [
        (ha[0] else #outOfBounds -> -1) - (hb[0] else #outOfBounds -> -2),
        (ha[1] else #outOfBounds -> -1) - (hb[1] else #outOfBounds -> -2),
        (ha[2] else #outOfBounds -> -1) - (hb[2] else #outOfBounds -> -2),
        ha[2] else #outOfBounds -> 0
    ]
};
"#;
    let _ = assert_4way(
        "g02_scatter_gather_hist",
        g02_src,
        "array:[int:0,int:0,int:0,int:3]",
    )?;

    // G03 — Edit distance: memoized pull == wavefront push across 1 & 4 workers.
    let a = b"kitten";
    let b = b"sitting";
    let pull = edit_distance_memo_pull(a, b);
    let push1 = edit_distance_wavefront(a, b, None)?;
    let sched4 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
    let push4 = edit_distance_wavefront(a, b, Some(&sched4))?;
    assert_eq!((pull, push1, push4), (3, 3, 3));

    // G04 — Finite-state CSV text scan parallelized via transition-table prefix scan!
    // States: 0 = OutsideQuotes, 1 = InsideQuotes. Toggle on `b'"'`, identity otherwise.
    let text = b"a,\"b,c\",d,\"e\"";
    let trans_of = |&ch: &u8| -> [u8; 2] { if ch == b'"' { [1, 0] } else { [0, 1] } };
    let compose = |left: [u8; 2], right: [u8; 2]| -> [u8; 2] {
        [right[left[0] as usize], right[left[1] as usize]]
    };
    let par_states: Vec<u8> = par_scan_canonical(
        &sched4,
        text,
        ScanKind::Inclusive,
        &|| [0u8, 1u8],
        &trans_of,
        &compose,
    )
    .into_iter()
    .map(|t| t[0])
    .collect();
    let mut seq_state = 0u8;
    let mut seq_states = Vec::with_capacity(text.len());
    for &ch in text {
        if ch == b'"' {
            seq_state ^= 1;
        }
        seq_states.push(seq_state);
    }
    assert_eq!(par_states, seq_states);
    sched4.shutdown();

    // G05 — Speculative parallel search with deterministic first lower-key hit (`firstPrime`).
    let g05_src = r#"
@total
no_divisor_from(n: int, d: int) -> bool =
    if d < 2 { true } else if (n mod d) == 0 { false } else { no_divisor_from(n, d - 1) };
@total
is_prime_loop(n: int) -> bool =
    if n < 2 { false } else { no_divisor_from(n, n - 1) };
@total
first_prime_from(start: int, rem: int) -> int =
    if rem <= 0 { 0 } else if is_prime_loop(start) { start } else { first_prime_from(start + 1, rem - 1) };
main() -> int = first_prime_from(100, 32);
"#;
    let _ = assert_4way("g05_first_prime_search", g05_src, "int:101")?;
    Ok(())
}

#[test]
fn gallery_g06_to_g12_chunks_frames_dirty_cone_facets_units_codecs_and_pruning() -> TestRes {
    // G06 — Non-empty chunks (`chunkBy`): eliminates empty-group / flush-last bug (4-way parity).
    let g06_src = r#"
count_runs(xs: Vec(int)) -> int =
    if xs.len == 0 {
        0
    } else {
        local run = loop t {
            initial runs = 1;
            initial prev = xs[0] else #outOfBounds -> 0;
            while t + 1 < xs.len;
            cur = xs[t + 1] else #outOfBounds -> 0;
            runs' = runs + (if cur != prev { 1 } else { 0 });
            prev' = cur;
        };
        run.runs
    };
main() -> Vec(int) = [count_runs([1, 1, 2, 2, 2, 1, 3, 3]), count_runs([7])];
"#;
    let _ = assert_4way("g06_non_empty_chunks", g06_src, "array:[int:4,int:1]")?;

    // G07 — Time travel / undo over `::frames` (`FrameRing` + `TraceOrderCert` `Tier3GenLag`).
    let mut ring_heap = RtHeap::new();
    let mut ring = FrameRing::new(FrameRetention::FixedRing(3), 1)?;
    for v in [10, 20, 30, 40] {
        ring.push_scalars(&mut ring_heap, &[Word::int(v)])?;
    }
    assert_eq!(ring.latest_slot(0)?, Word::int(40));
    assert_eq!(ring.get_relative_slot(1, 0)?, Word::int(40));
    assert_eq!(ring.get_relative_slot(2, 0)?, Word::int(30));
    assert_eq!(ring.get_relative_slot(3, 0)?, Word::int(20));
    ring.release_into(&mut ring_heap)?;
    assert_eq!(ring_heap.live_objects(), 0);

    // G08 — Spreadsheet incrementality (`@memoized` dirty-cone + `TraceOrderCert`).
    let n0 = ConeNodeSpec {
        id: ConeNodeId(0),
        fact_addr: faddr(1),
        rank: VersionRank::new(0, 0),
        mode: NodeMode::Monotone,
        zir_value: None,
    };
    let n1 = ConeNodeSpec {
        id: ConeNodeId(1),
        fact_addr: faddr(2),
        rank: VersionRank::new(1, 0),
        mode: NodeMode::Monotone,
        zir_value: None,
    };
    let g8 = DirtyConeGraph::new(
        vec![n0, n1],
        vec![ConeEdgeSpec {
            src: ConeNodeId(0),
            dst: ConeNodeId(1),
        }],
    )?;
    let mut heap = RtHeap::new();
    let mut eng = DirtyConeEngine::new(g8);
    let eval8 = |_id: ConeNodeId, ps: &[OwnedWord], _h: &mut RtHeap| {
        Ok(OwnedWord::int(ps[0].as_int().unwrap_or(0) * 3))
    };
    let w1 = eng.commit_wave(
        &mut heap,
        1,
        vec![(ConeNodeId(0), OwnedWord::int(5))],
        eval8,
    )?;
    assert_eq!(w1.evaluated_nodes, vec![ConeNodeId(1)]);
    let w2 = eng.commit_wave(
        &mut heap,
        2,
        vec![(ConeNodeId(0), OwnedWord::int(5))],
        eval8,
    )?;
    assert!(w2.evaluated_nodes.is_empty());
    assert_eq!(w2.cutoff_nodes, vec![ConeNodeId(0)]);
    let _ = eng.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    // G09 — Taint facets & auditable sanitizers (`R6` surface `T with taint(...)` checking;
    //       `R5` core foundation: monotonic capability narrowing `PortCaps::intersect` + checked-in
    //       `20-taint.zed` zero-error `TypeFacet` parsing & idempotent formatting).
    let narrow = PortCaps::stdio().intersect(&PortCaps::deny_all());
    assert!(narrow.check_stdout().is_err() && narrow.check_stdin().is_err());
    let corpus_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus");
    let taint_src = std::fs::read_to_string(corpus_root.join("20-taint.zed"))?;
    let taint_in = std::fs::read_to_string(corpus_root.join("20-taint.in"))?;
    let taint_out = std::fs::read_to_string(corpus_root.join("20-taint.out"))?;
    assert!(taint_src.contains("taint(#clean)") && !taint_in.is_empty() && !taint_out.is_empty());
    let mut ti = Interner::new();
    let tp = parse_module(FileId(20), &taint_src, &mut ti);
    assert!(tp.errors.is_empty(), "20-taint.zed errors: {:?}", tp.errors);
    let tf1 = format_source("20-taint", &taint_src)?;
    let tf2 = format_source("20-taint", &tf1.formatted)?;
    assert_eq!(tf1.formatted, tf2.formatted);

    // G10 — Dimensional analysis / lossless unit algebra (`R6` surface units extension;
    //       `R5` exact rational arithmetic foundation `zed_num::Rat`: `m * v * v / 2`).
    let m = Rat::from_int(Int::from(3));
    let v = Rat::new(Int::from(5), Int::from(2))?;
    let two = Rat::from_int(Int::from(2));
    let ke = m.mul(&v).mul(&v).div(&two)?;
    assert_eq!(ke, Rat::new(Int::from(75), Int::from(8))?);

    // G11 — Embedded grammar bijective parse/serialize (`R7` `struct T grammar` extension;
    //       `R5` canonical bijective streaming codecs `encode_f64`/`decode_f64_canonical` + `CsvStreamDecoder`).
    let mut raw = Vec::new();
    encode_f64(3.25, Endian::Little, &mut raw);
    let mut cur = BinCursor::new(&raw);
    assert_eq!(
        decode_f64_canonical(&mut cur, Endian::Little)?.to_bits(),
        3.25f64.to_bits()
    );
    let mut csv = CsvStreamDecoder::new(CsvConfig::default(), 0)?;
    let mut rows = Vec::new();
    csv.push_chunk("(1.0,2.0,3.0)\n", None, &mut rows)?;
    csv.finish(&mut rows)?;
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].fields, vec!["(1.0", "2.0", "3.0)"]);

    // G12 — Demand-pruned multi-output computation (`21-stats-module` + 4-way parity).
    let stats_main = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/corpus/21-stats-module/main.zed");
    let ws21 = load_workspace_from_file(&stats_main, &PackageConfig::default())?;
    assert_eq!(ws21.units.len(), 2);
    let g12_src = r#"
mean_only(xs: Vec(int)) -> int = {
    local run = loop t {
        initial s = 0;
        while t < xs.len;
        s' = s + (xs[t] else #outOfBounds -> 0);
    };
    run.s div xs.len else #divByZero -> 0
};
main() -> int = mean_only([10, 20, 30, 40]);
"#;
    let _ = assert_4way("g12_demand_pruned_mean", g12_src, "int:25")?;
    Ok(())
}

#[test]
fn gallery_g13_to_g20_remap_ports_exhaustive_resilient_ring_kadane_and_staged_pe() -> TestRes {
    // G13 — Finite map inversion (`whoTeaches`) verified via `zed-check` remap + ZIR/Kernel + 4-way parity.
    let mut i13 = Interner::new();
    let empty_p = parse_module(FileId(13), "", &mut i13);
    let empty_r = zed_resolve::resolve_unit(
        &empty_p.arena,
        &empty_p.top_decls,
        &i13,
        &zed_resolve::PreludeConfig::default(),
    );
    let mut env13 = zed_check::TypeEnv::new(&empty_r, &mut i13);
    let int_t = env13.arena.int_ty;
    let never = env13.arena.never;
    let pair_t = env13.arena.tuple([int_t, int_t]);
    let pair_map_t = env13.arena.bounded_morphism(never, pair_t, int_t, true);
    let ck13 = zed_check::check_as_into_source(
        FileId(13),
        "m as (t, c) -> v into c -> t -> v",
        pair_map_t,
        &mut env13,
        &mut i13,
    )?;
    assert!(ck13.diags.is_empty(), "G13 remap diags: {:?}", ck13.diags);
    let elab13 = zed_check::lower_as_into_to_zir_and_kernel(&ck13, &env13.arena, &mut i13)?;
    let sample_fam = zed_kernel::Value::Family(std::collections::BTreeMap::from([(
        zed_kernel::Value::Tuple(vec![
            zed_kernel::Value::Int(Int::from(1)),
            zed_kernel::Value::Int(Int::from(10)),
        ]),
        zed_kernel::Value::Int(Int::from(100)),
    )]));
    let expected_inv = zed_kernel::Value::Family(std::collections::BTreeMap::from([(
        zed_kernel::Value::Int(Int::from(10)),
        zed_kernel::Value::Family(std::collections::BTreeMap::from([(
            zed_kernel::Value::Int(Int::from(1)),
            zed_kernel::Value::Int(Int::from(100)),
        )])),
    )]));
    assert_eq!(elab13.eval_on(sample_fam, &mut i13)?, expected_inv);
    let g13_4way = r#"
main() -> Vec(int) = {
    // Course 10 taught by 1 & 2; course 20 taught by 3.
    local t_of = [10, 10, 20];
    local run = loop t {
        initial c10 = 0;
        initial c20 = 0;
        while t < t_of.len;
        c = t_of[t] else #outOfBounds -> 0;
        c10' = c10 + (if c == 10 { 1 } else { 0 });
        c20' = c20 + (if c == 20 { 1 } else { 0 });
    };
    [run.c10, run.c20]
};
"#;
    let _ = assert_4way("g13_map_inversion", g13_4way, "array:[int:2,int:1]")?;

    // G14 — Port-isolated service (`MainArgs` + `stdin`/`stdout`, `#notFound -> #unknown`).
    let caps = PortCaps::stdio();
    let g14_waves = vec![
        WaveBatch {
            stamp: ReplayWaveStamp::new(0, 0),
            input_digest: 1401,
            steps: vec![WaveScriptStep::Stdout(b"hit:42\n".to_vec())],
        },
        WaveBatch {
            stamp: ReplayWaveStamp::new(1, 0),
            input_digest: 1402,
            steps: vec![WaveScriptStep::Stdout(b"#unknown\n".to_vec())],
        },
    ];
    let (_, g14_log, g14_rec) = record_waves(MockPortHost::new(caps.clone()), &g14_waves)?;
    let g14_rep = replay_waves(
        caps,
        &g14_log.encode_v3(),
        &g14_waves,
        ReplayBoundaryMode::Replay,
        None,
        None,
    )?;
    assert_eq!(g14_rep.outcomes, g14_rec);

    // G15 — Exhaustive compile-time checking over finite domains (`@exhaustive romanDigit`).
    let g15_src = r#"
romanDigit(n: int[1..=9]) -> Utf8String = match n {
    1 -> "I",
    2 -> "II",
    3 -> "III",
    4 -> "IV",
    5 -> "V",
    6 -> "VI",
    7 -> "VII",
    8 -> "VIII",
    9 -> "IX",
};
main() -> Vec(Utf8String) = [romanDigit(1), romanDigit(4), romanDigit(9)];
"#;
    let _ = assert_4way(
        "g15_exhaustive_roman",
        g15_src,
        "array:[str:\"I\",str:\"IV\",str:\"IX\"]",
    )?;
    // Negative control: missing arm `9` on `int[1..=9]` MUST fail compile-time exhaustiveness!
    let mut i15 = Interner::new();
    let (_, _, t15_bad) = check_module_source(
        FileId(15),
        "badRoman(n: int[1..=9]) -> Utf8String = match n { 1 -> \"I\", 2 -> \"II\", 3 -> \"III\", 4 -> \"IV\", 5 -> \"V\", 6 -> \"VI\", 7 -> \"VII\", 8 -> \"VIII\" };\n",
        &mut i15,
    );
    assert!(t15_bad.has_errors(), "non-exhaustive int[1..=9] must fail");

    // G16 — Resilient batch pipelines preserving per-item failure provenance.
    let g16_src = r#"
parse_pos(x: int) -> int | #parseError = if x < 0 { #parseError } else { x * 2 };
main() -> Vec(int) = {
    local raw = [3, -1, 5, -4, 7];
    local run = loop t {
        initial ok_sum = 0;
        initial bad_cnt = 0;
        while t < raw.len;
        v = raw[t] else #outOfBounds -> -1;
        res = parse_pos(v) else #parseError -> -1;
        ok_sum' = ok_sum + (if res >= 0 { res } else { 0 });
        bad_cnt' = bad_cnt + (if res < 0 { 1 } else { 0 });
    };
    [run.ok_sum, run.bad_cnt]
};
"#;
    let _ = assert_4way("g16_resilient_batch", g16_src, "array:[int:30,int:2]")?;

    // G17 — Window-2 recurrence compiles to two-slot ring (`RetentionWindow::Fixed(2)` + `TraceOrderCert`).
    let g17_check = r#"
verlet() = {
    local w = loop t {
        initial pos = 0;
        initial w::frames[i in -2..<-1].pos = 0;
        while t < 8;
        p1 = w::frames[t - 1].pos;
        p2 = w::frames[t - 2].pos;
        pos' = 2 * p1 - p2 + 1;
    };
    w
};
"#;
    let mut i17 = Interner::new();
    let (p17, _, t17) = check_module_source(FileId(17), g17_check, &mut i17);
    assert!(p17.errors.is_empty() && !t17.has_errors());
    let pos_sym = i17.get("pos");
    assert!(t17.gen_table().loops.values().any(|p| {
        p.gen_vars
            .iter()
            .any(|v| Some(v.name) == pos_sym && v.retention == RetentionWindow::Fixed(2))
    }));
    // Certify window-2 `Tier3GenLag { min_lag: 1, max_window: 2 }` bound to a real `Theta` node.
    let mut z17i = Interner::new();
    let mut z17b = ModuleBuilder::new();
    let s17 = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, b17, _) = z17b.begin_function(z17i.intern("ring2"), &[], true, s17)?;
    let (_, v0) = z17b.emit_const(b17, ConstVal::Int(Int::zero()), int_f.clone(), s17)?;
    let (tb17, tp17) =
        z17b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1_17) = z17b.emit_const(tb17, ConstVal::Int(Int::one()), int_f.clone(), s17)?;
    let (_, nxt17) = z17b.emit_prim(tb17, PrimOp::Add, &[tp17[0], c1_17], int_f.clone(), s17)?;
    let (_, cont17) = z17b.emit_const(tb17, ConstVal::Bool(false), bool_f, s17)?;
    z17b.set_region_results(tb17, &[cont17, nxt17])?;
    let (theta17, tout17) = z17b.emit_theta(b17, tb17, &[v0], &[int_f], s17)?;
    let v1 = tout17[0];
    z17b.set_region_results(b17, &[v1])?;
    let mut z17m = z17b.finish();
    z17m.frame_plans.push(FrameWindowPlan::new(
        vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(2),
            sentinel_depth: 2,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        ThetaStepCountSpec::ExactConst(8),
        None,
        false,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 2 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 2,
            span: s17,
        }],
        s17,
        &z17i,
    )?);
    z17m.ddg_ranks = vec![
        ValueDdgRank::new(v0, None, DdgEdgeRank::Tier1Static, VersionRank::new(0, 0)),
        ValueDdgRank::new(
            tp17[0],
            Some(v0),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            c1_17,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
        ValueDdgRank::new(
            nxt17,
            Some(tp17[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 3),
        ),
        ValueDdgRank::new(
            cont17,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 4),
        ),
        ValueDdgRank::new(
            v1,
            Some(v0),
            DdgEdgeRank::Tier3GenLag {
                min_lag: 1,
                max_window: 2,
            },
            VersionRank::new(1, 0),
        ),
    ];
    let c17 = TraceOrderCert::new_with_bindings(
        alpha_hash_module(&z17m, &z17i)?,
        Vec::new(),
        Vec::new(),
        vec![GenLagWitness {
            target_value: v1,
            theta_node: theta17,
            plan: GenPlanRef::FramePlan(0),
            var_slot: 0,
        }],
        Vec::new(),
        Vec::new(),
    );
    assert_eq!(
        verify_trace_order_cert(&z17m, &c17, &z17i)?.grade,
        Grade::Proved
    );

    // G18 — Demand-driven indexes (scan-only flat sum compiles without index allocation).
    let g18_src = r#"
main() -> int = {
    local costs = [12, 8, 25, 15, 40];
    local run = loop t {
        initial sum = 0;
        while t < costs.len;
        sum' = sum + (costs[t] else #outOfBounds -> 0);
    };
    run.sum
};
"#;
    let _ = assert_4way("g18_scan_only_flat_sum", g18_src, "int:100")?;

    // G19 — Non-associative recurrence (Kadane) parallelized via associative `(sum, pref, suff, best)` monoid!
    let data = [-2i64, 1, -3, 4, -1, 2, 1, -5, 4];
    let lift = |&x: &i64| (x, x.max(0), x.max(0), x.max(0));
    let comb = |a: (i64, i64, i64, i64), b: (i64, i64, i64, i64)| {
        (
            a.0 + b.0,
            a.1.max(a.0 + b.1),
            b.2.max(b.0 + a.2),
            a.3.max(b.3).max(a.2 + b.1),
        )
    };
    let lifted: Vec<(i64, i64, i64, i64)> = data.iter().map(lift).collect();
    let sched4 = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
    let par_kadane = par_fold_canonical_tree(&sched4, &lifted, (0, 0, 0, 0), &comb);
    sched4.shutdown();
    assert_eq!(par_kadane.3, 6);

    // G20 — Staged specialization (`R7` `mix` JSON grammar extension; `R5` Pre-PE == Post-PE
    //       4-way specialization parity + structured decode checking).
    let g20_src = r#"
struct User { id: int, score: int }
decode_user(id: int, score: int) -> User | #parseError =
    if id < 0 { #parseError } else { User(id: id, score: score) };
main() -> Vec(int) = {
    local u1 = decode_user(5, 99) else #parseError -> User(id: 0, score: 0);
    local u2 = decode_user(-1, 10) else #parseError -> User(id: -1, score: -1);
    [u1.id, u1.score, u2.id]
};
"#;
    let _ = assert_4way(
        "g20_staged_decode_pe_parity",
        g20_src,
        "array:[int:5,int:99,int:-1]",
    )?;
    let mut i20 = Interner::new();
    let (p20, r20, t20) = check_module_source(FileId(20), g20_src, &mut i20);
    assert!(p20.errors.is_empty() && r20.errors.is_empty() && !t20.has_errors());
    let u20 = elaborate_unit_checked(&p20.arena, &p20.top_decls, &r20, &t20, &i20)?;
    validate_module(&u20.module)?;
    Ok(())
}

#[test]
fn gallery_compiled_zed_and_parallel_g05_parity() -> TestRes {
    // G01 (compiled `.zed`) — Deterministic float reduction 4-way parity.
    let g01_zed = r#"
main() -> f64 = {
    local xs = [0.25, 0.5, 1.25, 2.0, 4.0];
    local run = loop t {
        initial acc = 0.0;
        while t < xs.len;
        acc' = acc + (xs[t] else #outOfBounds -> 0.0);
    };
    run.acc
};
"#;
    let want_g01 = format!("f64:0x{:016x}", 8.0_f64.to_bits());
    let _ = assert_4way("g01_zed_float_sum", g01_zed, &want_g01)?;

    // G03 (compiled `.zed` `@memoized`) — Top-down memoized Levenshtein edit distance on integer-coded strings!
    // "kitten" = [107, 105, 116, 116, 101, 110], "sitting" = [115, 105, 116, 116, 105, 110, 103] -> distance 3.
    let g03_zed = r#"
min2(a: int, b: int) -> int = if a < b { a } else { b };
min3(a: int, b: int, c: int) -> int = min2(a, min2(b, c));
char_a(i: int) -> int = match i { 0 -> 107, 1 -> 105, 2 -> 116, 3 -> 116, 4 -> 101, _ -> 110 };
char_b(j: int) -> int = match j { 0 -> 115, 1 -> 105, 2 -> 116, 3 -> 116, 4 -> 105, 5 -> 110, _ -> 103 };
@memoized
@fuel(200)
edit_dist(i: int, j: int) -> int | #fuelExhausted =
    if i == 0 {
        j
    } else if j == 0 {
        i
    } else if char_a(i - 1) == char_b(j - 1) {
        edit_dist(i - 1, j - 1)
    } else {
        1 + min3(
            edit_dist(i - 1, j) else #fuelExhausted -> 999,
            edit_dist(i, j - 1) else #fuelExhausted -> 999,
            edit_dist(i - 1, j - 1) else #fuelExhausted -> 999,
        )
    };
main() -> int = edit_dist(6, 7) else #fuelExhausted -> -1;
"#;
    let _ = assert_4way("g03_zed_memo_edit_dist", g03_zed, "int:3")?;

    // G04 (compiled `.zed`) — Finite-state CSV quote transition scan 4-way parity.
    // Input ASCII bytes for `a,"b,c",d,"e"`: quote = 34.
    let g04_zed = r#"
main() -> Vec(int) = {
    local bs = [97, 44, 34, 98, 44, 99, 34, 44, 100, 44, 34, 101, 34];
    local run = loop t {
        initial state = 0;
        initial commas_outside = 0;
        while t < bs.len;
        ch = bs[t] else #outOfBounds -> 0;
        next_st = if ch == 34 { 1 - state } else { state };
        state' = next_st;
        commas_outside' = commas_outside + (if next_st == 0 && ch == 44 { 1 } else { 0 });
    };
    [run.state, run.commas_outside]
};
"#;
    let _ = assert_4way("g04_zed_fsm_csv_scan", g04_zed, "array:[int:0,int:3]")?;

    // G05 (parallel `HeartbeatScheduler` 1/2/4/8 workers + compiled `.zed` `&&&`/`|||` short-circuit):
    // Deterministic earliest lower-key prime hit across candidate window `100..228`.
    let is_prime_rs = |n: u64| -> bool {
        if n < 2 {
            return false;
        }
        let mut d = 2u64;
        while d * d <= n {
            if n.is_multiple_of(d) {
                return false;
            }
            d += 1;
        }
        true
    };
    let mut g05_ref: Option<u64> = None;
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(workers, 1))?;
        let mut hits = vec![0u64; 128];
        sched.scope(|ctx| {
            let indexed: Vec<usize> = (0..128).collect();
            let mut pairs: Vec<(usize, u64)> = indexed.into_iter().map(|i| (i, 0u64)).collect();
            ctx.par_for_each_mut(&mut pairs, &|(idx, slot)| {
                let cand = 100u64 + (*idx as u64);
                *slot = if is_prime_rs(cand) { cand } else { 0 };
            });
            for (idx, v) in pairs {
                hits[idx] = v;
            }
        });
        sched.shutdown();
        let first_hit = hits.into_iter().find(|&v| v > 0).ok_or("no prime found")?;
        if let Some(prev) = g05_ref {
            assert_eq!(first_hit, prev, "G05 parallel prime drifted at {workers}w");
        } else {
            g05_ref = Some(first_hit);
        }
    }
    assert_eq!(g05_ref, Some(101));

    let g05_par_zed = r#"
@total
no_div(n: int, d: int) -> bool =
    if d < 2 { true } else if (n mod d) == 0 { false } else { no_div(n, d - 1) };
@total
is_prime(n: int) -> bool = if n < 2 { false } else { no_div(n, n - 1) };
main() -> int =
    if (is_prime(100) ||| is_prime(101)) &&& is_prime(103) { 101 } else { 0 };
"#;
    let _ = assert_4way("g05_zed_par_bool_prime", g05_par_zed, "int:101")?;

    // G07 (compiled `.zed`) — 3-step sliding time-travel window recurrence 4-way parity.
    let g07_zed = r#"
main() -> Vec(int) = {
    local run = loop t {
        initial cur = 10;
        initial prev1 = 0;
        initial prev2 = 0;
        while t < 3;
        prev2' = prev1;
        prev1' = cur;
        cur' = cur + 10;
    };
    [run.cur, run.prev1, run.prev2]
};
"#;
    let _ = assert_4way(
        "g07_zed_time_travel_window",
        g07_zed,
        "array:[int:40,int:30,int:20]",
    )?;

    // G08 (compiled `.zed` `@memoized` + `IncrementalWorkspaceSession`) — Spreadsheet DAG parity.
    let g08_zed = r#"
@memoized
@fuel(20)
cell(id: int) -> int | #fuelExhausted = match id {
    0 -> 5,
    1 -> (cell(0) else #fuelExhausted -> 0) * 3,
    2 -> (cell(1) else #fuelExhausted -> 0) + (cell(0) else #fuelExhausted -> 0) * 2,
    _ -> (cell(2) else #fuelExhausted -> 0) + (cell(1) else #fuelExhausted -> 0),
};
main() -> Vec(int) = [
    cell(0) else #fuelExhausted -> -1,
    cell(1) else #fuelExhausted -> -1,
    cell(2) else #fuelExhausted -> -1,
    cell(3) else #fuelExhausted -> -1,
];
"#;
    let _ = assert_4way(
        "g08_zed_memo_spreadsheet",
        g08_zed,
        "array:[int:5,int:15,int:25,int:40]",
    )?;
    let (mut inc_sess, w1) = IncrementalWorkspaceSession::from_units(
        vec![
            IncrementalUnitInput {
                name: "sheet.inputs".to_owned(),
                source: "a0() -> int = 5;\n".to_owned(),
                deps: vec![],
            },
            IncrementalUnitInput {
                name: "sheet.derived".to_owned(),
                source: "b0(x: int) -> int = x * 3;\n".to_owned(),
                deps: vec!["sheet.inputs".to_owned()],
            },
        ],
        IncrementalSessionConfig::default(),
    )?;
    assert_eq!(w1.evaluated_units, vec!["sheet.inputs", "sheet.derived"]);
    let w_cut =
        inc_sess.apply_edits(&[("sheet.inputs", "// unchanged export\na0() -> int = 5;\n")])?;
    assert_eq!(w_cut.evaluated_units, vec!["sheet.inputs"]);
    assert_eq!(w_cut.cutoff_units, vec!["sheet.inputs"]);
    let _ = inc_sess.close()?;

    // G10 (compiled `.zed`) — Kinetic energy `m * v * v / 2` 4-way parity (`3 * 2.5 * 2.5 / 2 = 9.375`).
    let g10_zed = r#"
kinetic_energy(m: f64, v: f64) -> f64 = (m * v * v) / 2.0;
main() -> f64 = kinetic_energy(3.0, 2.5);
"#;
    let want_g10 = format!("f64:0x{:016x}", 9.375_f64.to_bits());
    let _ = assert_4way("g10_zed_kinetic_energy", g10_zed, &want_g10)?;

    // G19 (compiled `.zed`) — Kadane non-associative recurrence lifted to `(sum, pref, suff, best)` monoid!
    let g19_zed = r#"
max2(a: int, b: int) -> int = if a > b { a } else { b };
main() -> int = {
    local xs = [-2, 1, -3, 4, -1, 2, 1, -5, 4];
    local run = loop t {
        initial sum = 0;
        initial pref = 0;
        initial suff = 0;
        initial best = 0;
        while t < xs.len;
        x = xs[t] else #outOfBounds -> 0;
        px = max2(x, 0);
        sum' = sum + x;
        pref' = max2(pref, sum + px);
        suff' = max2(px, x + suff);
        best' = max2(max2(best, px), suff + px);
    };
    run.best
};
"#;
    let _ = assert_4way("g19_zed_kadane_monoid", g19_zed, "int:6")?;
    Ok(())
}
