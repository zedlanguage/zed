//! Hardware-PMU `1x -> 8x` scaling and negative-control suite for scoped cold-start
//! `zedc lsp` workspace discovery (`initialize` -> `didOpen` -> `hover` / `definition`),
//! proving:
//! 1. `O(1)` immunity (`<= 1.5x` `RetiredInstructions` and heap bytes) to an 8x growth in
//!    unrelated sibling `zed.manifest` packages across a monorepo;
//! 2. `O(n)` linear scaling (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`)
//!    with active package size;
//! 3. `O(1)` strictly zero-allocation (`ExpectZero`) read-only unit-count inspection;
//! 4. Negative controls proving every scaling and allocation check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_syntax::{CANON_LINE_WIDTH, SyntaxMode};
use zedc::LspServer;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
static SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_bench_dir(tag: &str) -> PathBuf {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "zed-lsp-cold-scale-{tag}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::create_dir_all(&dir);
    dir
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[lsp_fast_cold_scan_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

struct ColdFixture {
    dir: PathBuf,
    init_req: String,
    open_notif: String,
    hover_req: String,
    def_req: String,
}

impl Drop for ColdFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn build_monorepo_fixture(unrelated_pkgs: usize, active_decls: usize) -> ColdFixture {
    let dir = fresh_bench_dir("mono");
    let active = dir.join("active_pkg");
    let _ = fs::create_dir_all(&active);
    let _ = fs::write(active.join("zed.manifest"), "version = \"0.1.0\";\n");
    let _ = fs::write(
        active.join("dep.zed"),
        "struct Pair { a: int, b: int }\nsum_pair(p: Pair) -> int = p.a + p.b;\n",
    );

    let mut main_src = String::with_capacity(active_decls * 40 + 256);
    main_src.push_str("import dep.{Pair, sum_pair};\n");
    main_src.push_str("entry(p: Pair) -> int = sum_pair(p);\n");
    for i in 0..active_decls {
        let _ = writeln!(main_src, "helper_{i}(x: int) -> int = x + {i};");
    }
    let main_path = active.join("main.zed");
    let _ = fs::write(&main_path, &main_src);

    for k in 0..unrelated_pkgs {
        let sib = dir.join(format!("sib_pkg_{k}"));
        let _ = fs::create_dir_all(&sib);
        let _ = fs::write(sib.join("zed.manifest"), "version = \"0.1.0\";\n");
        let _ = fs::write(
            sib.join("mod_a.zed"),
            format!("sib_a_{k}(x: int) -> int = x + {k};\n"),
        );
        let _ = fs::write(
            sib.join("mod_b.zed"),
            format!("import mod_a.{{sib_a_{k}}};\nsib_b_{k}(x: int) -> int = sib_a_{k}(x) * 2;\n"),
        );
    }

    let root_uri = format!("file://{}", dir.display());
    let main_uri = format!("file://{}", main_path.display());
    let init_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":{}}}}}",
        json_str(&root_uri)
    );
    let open_notif = format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":{},\"languageId\":\"zed\",\"version\":1,\"text\":{}}}}}}}",
        json_str(&main_uri),
        json_str(&main_src)
    );
    let hover_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/hover\",\"params\":{{\"textDocument\":{{\"uri\":{}}},\"position\":{{\"line\":1,\"character\":6}}}}}}",
        json_str(&main_uri)
    );
    let def_req = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"textDocument/definition\",\"params\":{{\"textDocument\":{{\"uri\":{}}},\"position\":{{\"line\":1,\"character\":10}}}}}}",
        json_str(&main_uri)
    );
    ColdFixture {
        dir,
        init_req,
        open_notif,
        hover_req,
        def_req,
    }
}

fn run_cold_sequence(fx: &ColdFixture) -> usize {
    let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
    let r1 = srv.handle_message(&fx.init_req).unwrap_or_default();
    let _ = srv.handle_message(&fx.open_notif);
    let r2 = srv.handle_message(&fx.hover_req).unwrap_or_default();
    let r3 = srv.handle_message(&fx.def_req).unwrap_or_default();
    r1.len() + r2.len() + r3.len()
}

#[test]
fn scaling_lsp_cold_open_o1_in_unrelated_packages_and_linear_in_active_package() -> BenchRes {
    // 1. O(1) immunity to 8x growth in unrelated sibling packages (8 -> 64 sibling packages).
    let rep_o1 = check_scaling(
        "lsp_cold_open_o1_unrelated_sibling_pkgs_8_to_64",
        8,
        RUNS,
        |n| build_monorepo_fixture(n, 8),
        |fx| black_box(run_cold_sequence(black_box(fx))),
    )?;
    log_report(&rep_o1);
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::MustAllocate)?;
    let o1_br = rep_o1.bytes_ratio.ok_or("missing o1 bytes ratio")?;
    assert!(
        o1_br <= 1.5,
        "O(1) unrelated-packages bytes ratio {o1_br:.2}x > 1.5x"
    );

    // 2. O(n) linear scaling in active package size (32 -> 256 decls, 8x growth).
    let rep_lin = check_scaling(
        "lsp_cold_open_linear_active_pkg_decls_32_to_256",
        32,
        RUNS,
        |n| build_monorepo_fixture(4, n),
        |fx| black_box(run_cold_sequence(black_box(fx))),
    )?;
    log_report(&rep_lin);
    rep_lin.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_lin.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep_lin.work_ratio <= PREFERRED_RATIO,
        "linear active-pkg work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep_lin.work_ratio
    );
    let lin_br = rep_lin.bytes_ratio.ok_or("missing linear bytes ratio")?;
    assert!(
        lin_br <= PREFERRED_RATIO,
        "linear active-pkg bytes {:.2}x > {PREFERRED_RATIO:.2}x",
        lin_br
    );

    // 3. O(1) strictly zero-allocation unit count check on initialized server.
    let rep_zero = check_scaling(
        "lsp_zero_alloc_open_unit_count_check_8_to_64",
        8,
        RUNS,
        |n| {
            let fx = build_monorepo_fixture(n, 4);
            let mut srv = LspServer::new(CANON_LINE_WIDTH, SyntaxMode::DotAssign);
            let _ = srv.handle_message(&fx.init_req);
            (fx, srv)
        },
        |(_fx, srv)| {
            let mut acc = 0usize;
            for _ in 0..256 {
                acc += srv.session().open_unit_count();
            }
            black_box(acc)
        },
    )?;
    log_report(&rep_zero);
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_zero.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn scaling_lsp_cold_open_negative_controls() -> BenchRes {
    // 1. Quadratic work must fail Linear check.
    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Heap allocation must fail ExpectZero.
    let rep_alloc = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1u8; n * 64];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Zero-allocation work must fail MustAllocate.
    let rep_noalloc = check_scaling(
        "neg_ctrl_zero_alloc_fails_must_allocate",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n * 64 {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        rep_noalloc.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));

    // 4. Linear work must fail Sublinear { max_ratio: 1.5 }.
    assert!(matches!(
        rep_noalloc.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
