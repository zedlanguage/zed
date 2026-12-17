//! Pre-v0.0.1 audit, coverage closure, 4-way differential parity, and Core-0
//! Hardware-PMU `1x -> 8x` scaling suite for `crates/zed-driver/src/` Slice C:
//! `dirty_cone/`, `doc_site/`, `gardel/`, `live_debug/`, `live_eval/`,
//! `live_patch/`, `lsp_session/`, `pure_zed_be/`, `rpc_split/`, `unit_link/`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_driver::dirty_cone::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeGraph, NodeMode,
};
use zed_driver::gardel::black_box::{check_black_box_unit, render_black_box_report};
use zed_driver::gardel::compat_diff::{
    diff_compat_sources, render_compat_diff_json, render_compat_diff_plain,
};
use zed_driver::gardel::cursor::{AstCursor, ValueCursor};
use zed_driver::gardel::relevant_laws::{query_relevant_laws, render_relevant_laws};
use zed_driver::gardel::trace_replay::{
    build_canonical_trace, encode_trace_jsonl, render_trace_check_json, render_trace_check_plain,
    replay_check_trace,
};
use zed_driver::live_eval::{
    EvalCap, LiveCodeTable, LiveTableConfig, compile_source_to_native, compile_source_to_zir_named,
    run_native_handle_i64_zero_alloc, verify_zir_binary,
};
use zed_driver::live_patch::{LivePatchCap, extract_zed_module_fn_specs};
use zed_driver::lsp_session::{LspSessionConfig, LspWorkspaceSession};
use zed_driver::pure_zed_be::fixpoint::{attest_stage2_stage3_bytes, blake3_hex};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig, SyntaxMode,
    compile_source, compile_source_with_mode, compile_workspace_file, verify_differential,
    verify_unit_differential,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::{FactAddr, OwnedWord, PortCaps, ReplayLog, RtContext, RtHeap};
use zed_stage::rt_compile::InputTaint;
use zed_zir::VersionRank;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-slice-c-audit-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn slice_c_gardel_value_cursor_ast_cursor_black_box_compat_and_replay_closure() -> TestRes {
    // 1. ValueCursor redaction, field/index navigation, parent, path
    let mut interner = Interner::new();
    let k_pub = interner.intern("pub_f");
    let k_sec = interner.intern("sec_f");
    let rec = Value::Record(
        [
            (k_pub, Value::Int(10.into())),
            (k_sec, Value::Int(99.into())),
        ]
        .into_iter()
        .collect(),
    );
    let mut red = BTreeSet::new();
    red.insert("sec_f".to_owned());
    let vc = ValueCursor::with_redacted_fields(rec, red);
    assert_eq!(vc.visible_fields(&interner), vec!["pub_f".to_owned()]);
    assert!(vc.enter_field(&interner, "sec_f").is_none());
    let child = vc.enter_field(&interner, "pub_f").ok_or("missing pub_f")?;
    assert_eq!(child.path().len(), 1);
    assert!(child.current(&interner).is_some());
    assert!(child.parent().is_some());
    assert!(vc.parent().is_none());

    // 2. AstCursor children & enter_named
    let cur = AstCursor::from_source("f(x: int) -> int = x + 1;\n", SyntaxMode::DotAssign)?;
    assert!(!cur.children().is_empty());
    let fnode = cur.enter_named("f").ok_or("missing f node")?;
    assert_eq!(fnode.current().name, "f");
    assert!(fnode.enter_named("nonexistent").is_none());

    // 3. Black-box audit on private local function with inline test table
    let bb_src = "local priv_fn(x: int) -> int = x + 1\ntest {\n  (1) -> 2;\n};\nmain() -> int = priv_fn(1);\n";
    let bb_unit = compile_source_with_mode(
        "bb.zed",
        bb_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let bb_rep = check_black_box_unit(&bb_unit, bb_src.len());
    assert!(!bb_rep.violations.is_empty());
    assert!(render_black_box_report(&bb_rep, false).contains("E_BLACK_BOX_PRIVATE_ACCESS"));

    // 4. compat_diff: optional param added, param domain widened, failure atom added/removed,
    //    struct equivalent & required field added, type alias equivalent & changed
    let old_src = concat!(
        "type AliasSame = int[0..=10];\n",
        "type AliasDiff = int[0..=10];\n",
        "struct Pt { x: int, y: int }\n",
        "f_opt(x: int) -> int = x;\n",
        "f_wide(x: int[0..=10]) -> int = x;\n",
        "f_atom_add(x: int) -> int = x;\n",
        "f_atom_rem(x: int) -> int | #fail = x;\n",
    );
    let new_src = concat!(
        "type AliasSame = int[0..=10];\n",
        "type AliasDiff = Utf8String;\n",
        "struct Pt { x: int, y: int, z: int }\n",
        "f_opt(x: int, y: int = 0) -> int = x + y;\n",
        "f_wide(x: int[0..=100]) -> int = x;\n",
        "f_atom_add(x: int) -> int | #boom = x;\n",
        "f_atom_rem(x: int) -> int = x;\n",
    );
    let diff = diff_compat_sources("m_old", old_src, "m_new", new_src, SyntaxMode::DotAssign)?;
    assert!(!diff.changes.is_empty());
    assert!(render_compat_diff_plain(&diff).contains("breaking"));
    assert!(render_compat_diff_json(&diff).contains("\"changes\""));

    // 5. relevant_laws on @cryptosafe function
    let crypto_src = "@cryptosafe f(x: int) -> int = x + 1;\n";
    let laws = query_relevant_laws("crypto.zed", crypto_src, "f", SyntaxMode::DotAssign)?;
    assert!(laws.laws.iter().any(|l| l.id.contains("cryptosafe")));
    assert!(render_relevant_laws(&laws, false).contains("cryptosafe"));

    // 6. trace_replay divergence on return_value
    let tr_src = "main() -> int = 42;\n";
    let tr_unit = compile_source("tr.zed", tr_src, CompileConfig::default())?;
    let bogus = build_canonical_trace(tr_src, "99", "int:99", 0, &ReplayLog::default())?;
    let jsonl = encode_trace_jsonl(&bogus);
    let chk = replay_check_trace(&tr_unit, tr_src, &jsonl, &RunConfig::default())?;
    assert!(!chk.divergences.is_empty());
    assert!(render_trace_check_plain(&chk).contains("return_value"));
    assert!(render_trace_check_json(&chk).contains("divergences"));
    Ok(())
}

#[test]
fn slice_c_live_eval_fixpoint_unit_link_interp_and_lsp_closure() -> TestRes {
    // 1. live_eval/verify.rs error paths
    let cap = EvalCap::pure(1, "slice_c_test");
    assert!(
        verify_zir_binary(
            &cap,
            b"not-valid-zir",
            Interner::new(),
            None,
            InputTaint::default()
        )
        .is_err()
    );
    assert!(compile_source_to_zir_named(&cap, "main() -> int = 1;\n", "no_such").is_err());

    // 2. pure_zed_be/fixpoint.rs public APIs
    assert_eq!(blake3_hex(b"abc"), blake3_hex(b"abc"));
    assert!(attest_stage2_stage3_bytes(b"", b"x").is_err());
    assert!(attest_stage2_stage3_bytes(b"a", b"b").is_err());
    let att = attest_stage2_stage3_bytes(b"same-elf", b"same-elf")?;
    assert_eq!(att.stage2_blake3, att.stage3_blake3);

    // 3. unit_link/interp.rs multi-unit non-entry string interpolation + type alias + union
    let tmp = TempDir::new("interp_ws")?;
    fs::write(tmp.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        tmp.path().join("fmt_mod.zed"),
        concat!(
            "type MyStr = Utf8String;\n",
            "type StrOr = Utf8String | MyStr;\n",
            "greet(name: MyStr) -> Utf8String = \"hi ${name}\";\n",
            "greet_or(name: StrOr) -> Utf8String = \"ok ${name}\";\n",
        ),
    )?;
    let entry = tmp.path().join("main.zed");
    fs::write(
        &entry,
        "import fmt_mod.{greet, greet_or};\nmain() -> int = greet(\"zed\").len + greet_or(\"ok\").len;\n",
    )?;
    let mut ws = compile_workspace_file(&entry, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "{}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let unit = ws.compiled.as_mut().ok_or("missing compiled unit")?;
    let rep = verify_unit_differential("slice_c_interp_4way", unit, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "int:11");
    assert!(rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 4. lsp_session/features.rs & cross_file.rs: @foreign("c") hover, import hover, empty/OOB offset
    let lsp_dir = TempDir::new("lsp_cov")?;
    fs::write(
        lsp_dir.path().join("zed.manifest"),
        "version = \"0.1.0\";\n",
    )?;
    let helper_p = lsp_dir.path().join("helper.zed");
    fs::write(&helper_p, "pub_add(x: int) -> int = x + 1;\n")?;
    let main_p = lsp_dir.path().join("main.zed");
    let main_src = concat!(
        "import helper.{pub_add};\n",
        "@foreign(\"c\") ext_id(x: i64) -> i64;\n",
        "main() -> int = pub_add(5);\n",
    );
    fs::write(&main_p, main_src)?;
    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    let h_uri = format!("file://{}", helper_p.display());
    let m_uri = format!("file://{}", main_p.display());
    let _ = sess.open_unit(&h_uri, "pub_add(x: int) -> int = x + 1;\n", &[])?;
    let _ = sess.open_unit(&m_uri, main_src, &[h_uri.as_str()])?;
    let _ = sess.hover(&m_uri, 0, 16);
    let _ = sess.hover(&m_uri, 1, 16);
    let _ = sess.hover(&m_uri, 99, 99);
    let _ = sess.goto_definition(&m_uri, 2, 18);
    let _ = sess.complete(&m_uri, 2, 20);
    let _ = sess.semantic_tokens(&m_uri);
    Ok(())
}

#[test]
fn slice_c_four_way_differential_parity_under_1mb_and_pmu_scaling() -> TestRes {
    // 1. 4-way differential parity + < 1 MB stripped AOT ELF
    let prog = "sum_to(n: int) -> int = if n <= 0 { 0 } else { n + sum_to(n - 1) };\nmain() -> int = sum_to(100);\n";
    let rep = verify_differential("slice_c_4way_sum", prog, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "int:5050");
    assert!(rep.aot_size_bytes > 0 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    println!(
        "[4WAY] slice_c_4way_sum: canonical={} aot_bytes={}",
        rep.kernel_canonical, rep.aot_size_bytes
    );

    // 2. Core-0 PMU 1x -> 8x scaling: dirty_cone wave propagation (64 -> 512 nodes)
    let dc_rep: ScalingReport = check_scaling_allocating(
        "slice_c_dirty_cone_wave_64_to_512",
        64,
        3,
        |n| {
            let mut nodes = Vec::with_capacity(n);
            let mut edges = Vec::with_capacity(n.saturating_sub(1));
            for i in 0..n {
                nodes.push(ConeNodeSpec {
                    id: ConeNodeId(i as u32),
                    fact_addr: {
                        let mut b = [0u8; 32];
                        b[..8].copy_from_slice(&(i as u64).to_le_bytes());
                        FactAddr::from_bytes(b)
                    },
                    rank: VersionRank::new(i as u64, 0),
                    mode: NodeMode::Monotone,
                    zir_value: None,
                });
                if i > 0 {
                    edges.push(ConeEdgeSpec {
                        src: ConeNodeId((i - 1) as u32),
                        dst: ConeNodeId(i as u32),
                    });
                }
            }
            DirtyConeGraph::new(nodes, edges).expect("graph")
        },
        |graph| {
            let mut eng = DirtyConeEngine::new(graph.clone());
            let mut heap = RtHeap::new();
            let res = eng
                .commit_wave(
                    &mut heap,
                    1,
                    vec![(ConeNodeId(0), OwnedWord::int(1))],
                    |id, ins, _h| {
                        let prev = ins.first().and_then(|w| w.as_int()).unwrap_or(0);
                        Ok(OwnedWord::int(prev.wrapping_add(i64::from(id.0))))
                    },
                )
                .expect("wave");
            let n_eval = res.evaluated_nodes.len();
            let _ = eng.release_all(&mut heap);
            assert_eq!(heap.live_objects(), 0);
            black_box(n_eval)
        },
    )?;
    dc_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    dc_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    println!(
        "[PMU] dirty_cone: work={:.2}x bytes={:?}",
        dc_rep.work_ratio, dc_rep.bytes_ratio
    );

    // 3. Core-0 PMU 1x -> 8x scaling: live_eval zero-alloc invoke (256 -> 2048 calls)
    let le_rep = check_scaling(
        "slice_c_live_eval_zero_alloc_256_to_2048",
        256,
        3,
        |n| {
            let mut tbl = LiveCodeTable::new(LiveTableConfig::default());
            let lp_cap = LivePatchCap::new(PortCaps::default(), true);
            let handle = compile_source_to_native(
                &lp_cap.to_eval_patch_cap(),
                "inc_one(x: int) -> int = x + 1;\n",
                &mut tbl,
            )
            .expect("jit");
            (tbl, handle, n)
        },
        |(tbl, handle, n)| {
            let mut rt = RtContext::new(256);
            let mut acc = 0i64;
            for i in 0..*n {
                let arg = OwnedWord::int(i as i64);
                let v =
                    run_native_handle_i64_zero_alloc(tbl, handle, &mut rt, &arg).expect("invoke");
                acc = acc.wrapping_add(v);
            }
            black_box(acc)
        },
    )?;
    le_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    le_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    println!(
        "[PMU] live_eval_zero_alloc: work={:.2}x bytes={:?}",
        le_rep.work_ratio, le_rep.bytes_ratio
    );

    // 4. Core-0 PMU 1x -> 8x scaling: live_patch ZIR spec extraction (8 -> 64 fns)
    let lp_rep = check_scaling_allocating(
        "slice_c_live_patch_extract_specs_8_to_64",
        8,
        3,
        |n| {
            let mut src = String::new();
            for i in 0..n {
                src.push_str(&format!("fn_{i}(x: int) -> int = x + {i};\n"));
            }
            src
        },
        |src| {
            let specs = extract_zed_module_fn_specs("lp_bench.zed", src).expect("extract");
            black_box(specs.len())
        },
    )?;
    lp_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    lp_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    println!(
        "[PMU] live_patch: work={:.2}x bytes={:?}",
        lp_rep.work_ratio, lp_rep.bytes_ratio
    );

    // 5. Core-0 PMU 1x -> 8x scaling: lsp_session open_unit + hover (8 -> 64 fns)
    let lsp_rep = check_scaling_allocating(
        "slice_c_lsp_session_open_8_to_64",
        8,
        3,
        |n| {
            let mut src = String::new();
            for i in 0..n {
                src.push_str(&format!("f_{i}(x: int) -> int = x + {i};\n"));
            }
            src
        },
        |src| {
            let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
            let _ = sess.open_unit("file:///bench_lsp.zed", src, &[]);
            let h = sess.hover("file:///bench_lsp.zed", 0, 1);
            black_box(h.is_some())
        },
    )?;
    lsp_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    lsp_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    println!(
        "[PMU] lsp_session: work={:.2}x bytes={:?}",
        lsp_rep.work_ratio, lsp_rep.bytes_ratio
    );

    // 6. Core-0 PMU 1x -> 8x scaling: unit_link multi-unit compile (8 -> 64 modules)
    let ul_rep = check_scaling_allocating(
        "slice_c_unit_link_8_to_64",
        8,
        3,
        |n| {
            let dir = TempDir::new(&format!("ul_{n}")).expect("tmp");
            fs::write(dir.path().join("zed.manifest"), "version = \"0.1.0\";\n").expect("m");
            let mut main_src = String::new();
            for i in 0..n {
                fs::write(
                    dir.path().join(format!("m_{i}.zed")),
                    format!("v_{i}() -> int = {i};\n"),
                )
                .expect("mod");
                main_src.push_str(&format!("import m_{i}.{{v_{i}}};\n"));
            }
            main_src.push_str("main() -> int = v_0();\n");
            let entry = dir.path().join("main.zed");
            fs::write(&entry, main_src).expect("main");
            (dir, entry)
        },
        |(_, entry)| {
            let ws = compile_workspace_file(entry, PackageConfig::default()).expect("ws");
            assert!(!ws.has_errors());
            black_box(ws.compiled.is_some())
        },
    )?;
    ul_rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    ul_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    println!(
        "[PMU] unit_link: work={:.2}x bytes={:?}",
        ul_rep.work_ratio, ul_rep.bytes_ratio
    );

    // 7. Fail-closed negative controls: quadratic work + unexpected allocation
    let quad = check_scaling(
        "slice_c_negative_control_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed, got {quad:?}"
    );
    let alloc = check_scaling(
        "slice_c_negative_control_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must fail closed on allocation"
    );
    Ok(())
}
