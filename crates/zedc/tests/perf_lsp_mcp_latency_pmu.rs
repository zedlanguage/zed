//! Core-0 hardware-PMU `1x -> 8x` scaling, BEFORE-vs-AFTER latency speedup,
//! cache-invalidation correctness, and fail-closed negative controls for
//! `zedc lsp` and `zedc mcp` (`crates/zedc/src/{lsp_*, mcp_*}`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    check_scaling,
};
use zed_driver::{SyntaxMode, hash_source_hex};
use zedc::{LspServer, serve_mcp_io_with_root};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn make_tmp_workspace(tag: &str, num_files: usize) -> Result<PathBuf, Box<dyn Error>> {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zedc-pmu-{tag}-{}-{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    for i in 0..num_files {
        let mut src = String::with_capacity(512);
        for k in 0..4 {
            src.push_str(&format!(
                "mod{i}_helper_{k}(x: int) -> int {{ x + {} }}\n",
                i * 10 + k
            ));
        }
        fs::write(dir.join(format!("m{i:02}.zed")), src)?;
    }
    Ok(dir)
}

fn build_large_zed_doc(lines: usize) -> String {
    let mut s = String::with_capacity(lines * 48);
    for i in 0..lines {
        s.push_str(&format!("compute_{i:04}(x: int) -> int {{ x + {i} }}\n"));
    }
    s
}

fn assert_linear(rep: &zed_benchkit::ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!("PMU_REPORT: {rep:?}");
    assert_eq!(
        rep.metric,
        WorkMetric::RetiredInstructions,
        "{}: expected RetiredInstructions PMU counter",
        rep.name
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work_ratio {:.2}x exceeded preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

fn run_mcp_batch(input: &[u8], root: &Path) -> usize {
    let mut out = Vec::with_capacity(input.len() * 2);
    let res = serve_mcp_io_with_root(&mut Cursor::new(input), &mut out, false, Some(root));
    assert!(
        res.is_ok(),
        "serve_mcp_io_with_root failed: {:?}",
        res.err()
    );
    out.len()
}

fn build_mcp_query_stream(first_file: &Path, queries: usize) -> Vec<u8> {
    let fpath = first_file.display().to_string();
    let mut buf = String::with_capacity(queries * 140 + 256);
    buf.push_str(r#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{}}"#);
    buf.push('\n');
    for i in 0..queries {
        let id = i + 1;
        let line = match i % 3 {
            0 => format!(
                concat!(
                    r#"{{"jsonrpc":"2.0","id":{id},"method":"tools/call","params":{{"#,
                    r#""name":"lsp_workspace_symbols","arguments":{{"query":"mod{m}_helper"}}}}}}"#,
                ),
                id = id,
                m = i % 12
            ),
            1 => format!(
                concat!(
                    r#"{{"jsonrpc":"2.0","id":{id},"method":"tools/call","params":{{"#,
                    r#""name":"lsp_diagnostics","arguments":{{"file":"{fpath}"}}}}}}"#,
                ),
                id = id,
                fpath = fpath
            ),
            _ => format!(
                concat!(
                    r#"{{"jsonrpc":"2.0","id":{id},"method":"tools/call","params":{{"#,
                    r#""name":"lsp_semantic_tokens","arguments":{{"file":"{fpath}"}}}}}}"#,
                ),
                id = id,
                fpath = fpath
            ),
        };
        buf.push_str(&line);
        buf.push('\n');
    }
    buf.into_bytes()
}

fn verify_mcp_cache_invalidation(root: &Path) -> TestRes {
    let target = root.join("m00.zed");
    let orig = fs::read_to_string(&target)?;
    let hash = hash_source_hex(&orig);
    let fpath = target.display().to_string();
    let new_fn = "zed_fresh_cache_sym(x: int) -> int { x + 777 }\n";
    let input = format!(
        concat!(
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",",
            "\"params\":{{\"name\":\"lsp_workspace_symbols\",",
            "\"arguments\":{{\"query\":\"zed_fresh_cache_sym\"}}}}}}\n",
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",",
            "\"params\":{{\"name\":\"patch_apply\",",
            "\"arguments\":{{\"file\":\"{fpath}\",\"expect_hash\":\"{hash}\",",
            "\"edits\":[{{\"start\":0,\"end\":0,\"replacement\":\"{new_fn_esc}\"}}]}} }}}}\n",
            "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"tools/call\",",
            "\"params\":{{\"name\":\"lsp_workspace_symbols\",",
            "\"arguments\":{{\"query\":\"zed_fresh_cache_sym\"}}}}}}\n"
        ),
        fpath = fpath,
        hash = hash,
        new_fn_esc = new_fn.replace('\n', "\\n"),
    );
    let mut out = Vec::new();
    let _ = serve_mcp_io_with_root(
        &mut Cursor::new(input.as_bytes()),
        &mut out,
        false,
        Some(root),
    )?;
    let text = String::from_utf8(out)?;
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 3, "expected 3 MCP responses");
    assert!(
        !lines[0].contains("zed_fresh_cache_sym") || lines[0].contains("\\\"symbols\\\":[]"),
        "symbol should not exist before patch_apply: {}",
        lines[0]
    );
    assert!(
        lines[2].contains("zed_fresh_cache_sym") && lines[2].contains("m00.zed"),
        "workspace symbol cache must invalidate after patch_apply: {}",
        lines[2]
    );
    fs::write(&target, orig)?;
    Ok(())
}

fn verify_lsp_incremental_scaling() -> TestRes {
    let doc = build_large_zed_doc(240);
    let uri = "file:///tmp/perf_lsp_large.zed";
    let open_msg = format!(
        concat!(
            r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"#,
            r#""textDocument":{{"uri":"{uri}","text":{txt}}}}}}}"#,
        ),
        uri = uri,
        txt = serde_json::to_string(&doc)?
    );
    let srv_cell = RefCell::new(LspServer::new(110, SyntaxMode::DotAssign));
    {
        let mut srv = srv_cell.borrow_mut();
        let _ = srv.handle_message(&open_msg);
        let _ = srv.drain_notifications();
    }

    // Prebuild incremental single-line didChange + hover payloads (zero setup noise in measured closure).
    let make_reqs = |n: usize| -> Vec<String> {
        let mut v = Vec::with_capacity(n * 2);
        for i in 0..n {
            let digit = (i % 9) + 1;
            let chg = format!(
                concat!(
                    "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{",
                    "\"textDocument\":{{\"uri\":\"{uri}\"}},",
                    "\"contentChanges\":[{{\"range\":{{\"start\":{{\"line\":230,\"character\":34}},",
                    "\"end\":{{\"line\":230,\"character\":35}}}},\"text\":\"{digit}\"}}]}}"
                ),
                uri = uri,
                digit = digit
            );
            let hov = format!(
                concat!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"textDocument/hover\",\"params\":{{",
                    "\"textDocument\":{{\"uri\":\"{uri}\"}},",
                    "\"position\":{{\"line\":230,\"character\":6}}}}}}"
                ),
                id = i + 10,
                uri = uri
            );
            v.push(chg);
            v.push(hov);
        }
        v
    };

    let rep = check_scaling(
        "lsp_incremental_did_change_and_hover",
        8,
        3,
        make_reqs,
        |reqs| {
            let mut srv = srv_cell.borrow_mut();
            let mut total = 0usize;
            for req in reqs {
                if let Some(resp) = srv.handle_message(req) {
                    total += resp.len();
                }
                let _ = srv.drain_notifications();
            }
            black_box(total)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn verify_mcp_scaling_and_speedup(root: &Path) -> TestRes {
    let first = root.join("m00.zed");
    let rep_warm = check_scaling(
        "mcp_cached_workspace_symbols_and_doc_tools",
        16,
        3,
        |n| build_mcp_query_stream(&first, n),
        |input| black_box(run_mcp_batch(input, root)),
    )?;
    eprintln!("PMU_REPORT: {rep_warm:?}");
    assert_eq!(
        rep_warm.metric,
        WorkMetric::RetiredInstructions,
        "{}: expected RetiredInstructions PMU counter",
        rep_warm.name
    );
    rep_warm.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_warm.assert_bytes(BytesExpectation::MustAllocate)?;

    // BEFORE (cold uncached per-query session: filesystem walk + DevSnapshot + LspServer per query)
    // vs AFTER (warm cached stateful MCP session) for 16 workspace symbol queries.
    let cold_queries: Vec<Vec<u8>> = (0..16)
        .map(|i| {
            format!(
                concat!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",",
                    "\"params\":{{\"name\":\"lsp_workspace_symbols\",",
                    "\"arguments\":{{\"query\":\"mod{}_helper\"}}}}}}\n",
                ),
                i % 12
            )
            .into_bytes()
        })
        .collect();
    let warm_stream: Vec<u8> = {
        let mut s = String::with_capacity(2048);
        for i in 0..16 {
            s.push_str(&format!(
                concat!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"tools/call\",",
                    "\"params\":{{\"name\":\"lsp_workspace_symbols\",",
                    "\"arguments\":{{\"query\":\"mod{}_helper\"}}}}}}\n",
                ),
                i + 1,
                i % 12
            ));
        }
        s.into_bytes()
    };

    let rep_before = check_scaling(
        "mcp_before_cold_per_query_baseline",
        2,
        3,
        |n| cold_queries[..n.min(cold_queries.len())].to_vec(),
        |batches| {
            let mut acc = 0usize;
            for b in batches {
                acc += run_mcp_batch(b, root);
            }
            black_box(acc)
        },
    )?;
    let rep_after = check_scaling(
        "mcp_after_warm_cached_16_queries",
        2,
        3,
        |n| {
            let mut s = String::with_capacity(n * 140);
            for i in 0..n {
                s.push_str(&format!(
                    concat!(
                        "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"tools/call\",",
                        "\"params\":{{\"name\":\"lsp_workspace_symbols\",",
                        "\"arguments\":{{\"query\":\"mod{}_helper\"}}}}}}\n",
                    ),
                    i + 1,
                    i % 12
                ));
            }
            s.into_bytes()
        },
        |input| black_box(run_mcp_batch(input, root)),
    )?;
    let _ = warm_stream;
    let speedup = rep_before.work_large as f64 / rep_after.work_large as f64;
    eprintln!(
        "PMU_MCP_SPEEDUP: before_cold_uncached={} insns -> after_warm_cached={} insns ({speedup:.2}x faster)",
        rep_before.work_large, rep_after.work_large
    );
    assert!(
        speedup >= 3.0,
        "expected >= 3.0x RetiredInstructions speedup on cached MCP workspace symbols, got {speedup:.2}x"
    );
    Ok(())
}

fn verify_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quadratic_exceeds_cap",
        128,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad.is_err(),
        "negative control: quadratic workload must fail Linear cap"
    );

    let hidden_alloc = check_scaling(
        "neg_hidden_alloc_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(
        hidden_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control: hidden allocation must fail ExpectZero"
    );

    let zero_alloc = check_scaling(
        "neg_zero_alloc_must_allocate",
        256,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(i.wrapping_mul(3));
            }
            black_box(acc)
        },
    )?;
    assert!(
        zero_alloc
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control: zero allocation must fail MustAllocate"
    );
    Ok(())
}

#[test]
fn perf_lsp_mcp_latency_and_core0_pmu() -> TestRes {
    let root = make_tmp_workspace("lsp_mcp", 12)?;
    let res = (|| -> TestRes {
        verify_mcp_cache_invalidation(&root)?;
        verify_lsp_incremental_scaling()?;
        verify_mcp_scaling_and_speedup(&root)?;
        verify_negative_controls_fail_closed()?;
        Ok(())
    })();
    let _ = fs::remove_dir_all(&root);
    res
}
