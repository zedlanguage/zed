//! Deterministic `O(n log n)` scaling verification and negative control for the JS reactive
//! playground `MinHeap` scheduler (`docs/site/runtime/bench_wave_scaling.mjs`, `P19` W5 / P1-6).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;
use std::process::Command;

use zed_benchkit::HARD_LIMIT_RATIO;

type TestRes = Result<(), Box<dyn Error>>;

struct Row {
    n: usize,
    parse_ops: f64,
    wave_ops: f64,
    eval_count: usize,
    neg_sort_ops: f64,
}

fn extract_u64(obj: &str, key: &str) -> Result<u64, Box<dyn Error>> {
    let needle = format!("\"{key}\":");
    let idx = obj
        .find(&needle)
        .ok_or_else(|| format!("missing key `{key}` in `{obj}`"))?
        + needle.len();
    let rest = &obj[idx..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    Ok(rest[..end].parse::<u64>()?)
}

#[test]
fn docs_js_wave_scheduler_nlogn_scaling_and_negative_control() -> TestRes {
    let script = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../docs/site/runtime/bench_wave_scaling.mjs");
    let out = Command::new("node").arg(&script).output()?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "bench_wave_scaling.mjs failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
    );
    let json = stdout
        .lines()
        .find_map(|l| l.strip_prefix("WAVE_SCALING_JSON="))
        .ok_or("missing WAVE_SCALING_JSON line")?;

    let mut rows = Vec::new();
    for seg in json.trim_matches(&['[', ']'][..]).split("},{") {
        let obj = seg.trim_matches(&['{', '}'][..]);
        rows.push(Row {
            n: extract_u64(obj, "n")? as usize,
            parse_ops: extract_u64(obj, "parseOps")? as f64,
            wave_ops: extract_u64(obj, "waveOps")? as f64,
            eval_count: extract_u64(obj, "evalCount")? as usize,
            neg_sort_ops: extract_u64(obj, "negSortOps")? as f64,
        });
    }
    assert_eq!(rows.len(), 4, "expected 4 scaling points");
    for r in &rows {
        assert_eq!(r.eval_count, r.n + 1, "evalCount mismatch at N={}", r.n);
    }

    let r_small = &rows[0];
    let r_large = &rows[3];
    assert_eq!((r_small.n, r_large.n), (1024, 8192));
    let nlogn_factor = 8.0 * (r_large.n as f64).log2() / (r_small.n as f64).log2();

    let parse_raw = r_large.parse_ops / r_small.parse_ops;
    let wave_raw = r_large.wave_ops / r_small.wave_ops;
    let parse_norm = parse_raw / nlogn_factor;
    let wave_norm = wave_raw / nlogn_factor;
    let neg_raw = r_large.neg_sort_ops / r_small.neg_sort_ops;
    let neg_norm = neg_raw / nlogn_factor;

    eprintln!(
        "[r9_docs_js_wave_scaling] parse={parse_raw:.2}x (norm={parse_norm:.2}) \
         wave={wave_raw:.2}x (norm={wave_norm:.2}) neg_sort={neg_raw:.2}x (norm={neg_norm:.2})"
    );
    assert!(
        parse_raw < HARD_LIMIT_RATIO && parse_norm <= 1.5,
        "parse scheduler ratio {parse_raw:.2}x (norm {parse_norm:.2}) exceeded limit"
    );
    assert!(
        wave_raw < HARD_LIMIT_RATIO && wave_norm <= 1.5,
        "wave scheduler ratio {wave_raw:.2}x (norm {wave_norm:.2}) exceeded limit"
    );
    assert!(
        neg_norm > 1.5,
        "legacy sort+shift negative control norm {neg_norm:.2} must exceed 1.5"
    );
    Ok(())
}
