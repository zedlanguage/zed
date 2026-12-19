//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance
//! for `zed-resolve` (`scope_stack.rs`, `scope_graph.rs`, `export_hash.rs`), and
//! `zed-benchkit` hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for
//! `verify/lean/ZedVerify/ScopeStackUndoTrailSound.lean`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::SymId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

struct ScopeStackMirror {
    bindings: FastHashMap<SymId, Vec<(usize, u32)>>,
    trail: Vec<SymId>,
    scope_marks: Vec<usize>,
    next_id: u32,
}

impl ScopeStackMirror {
    fn new() -> Self {
        Self {
            bindings: FastHashMap::default(),
            trail: Vec::new(),
            scope_marks: vec![0],
            next_id: 0,
        }
    }
    #[inline]
    fn push_scope(&mut self) {
        self.scope_marks.push(self.trail.len());
    }
    fn pop_scope(&mut self) {
        if self.scope_marks.len() > 1
            && let Some(mark) = self.scope_marks.pop()
        {
            while self.trail.len() > mark {
                if let Some(sym) = self.trail.pop()
                    && let Some(stk) = self.bindings.get_mut(&sym)
                {
                    let _ = stk.pop();
                }
            }
        }
    }
    fn define(&mut self, name: SymId) -> Result<u32, SymId> {
        let depth = self.scope_marks.len();
        let stk = self.bindings.entry(name).or_default();
        if stk.last().is_some_and(|&(d, _)| d == depth) {
            return Err(name);
        }
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        stk.push((depth, id));
        self.trail.push(name);
        Ok(id)
    }
    #[inline]
    fn lookup(&self, name: SymId) -> Option<u32> {
        self.bindings
            .get(&name)
            .and_then(|s| s.last().map(|&(_, id)| id))
    }
}

#[derive(Debug, PartialEq, Eq)]
struct ForeignEntry(String, String, u32);

struct ForeignTableMirror {
    nodes: Vec<ForeignEntry>,
    order: Vec<u32>,
}

impl ForeignTableMirror {
    fn build(nodes: Vec<ForeignEntry>) -> Self {
        let mut order: Vec<u32> = (0..nodes.len())
            .filter_map(|i| u32::try_from(i).ok())
            .collect();
        order.sort_by(|&a, &b| {
            let (na, nb) = (&nodes[a as usize], &nodes[b as usize]);
            (na.0.as_str(), na.1.as_str(), a).cmp(&(nb.0.as_str(), nb.1.as_str(), b))
        });
        Self { nodes, order }
    }
    fn lookup_binary(&self, lib: &str, sym: &str) -> Option<&ForeignEntry> {
        let pos = self.order.partition_point(|&s| {
            let n = &self.nodes[s as usize];
            (n.0.as_str(), n.1.as_str()) < (lib, sym)
        });
        let node = self.nodes.get(*self.order.get(pos)? as usize)?;
        (node.0 == lib && node.1 == sym).then_some(node)
    }
    fn lookup_linear(&self, lib: &str, sym: &str) -> Option<&ForeignEntry> {
        self.order.iter().find_map(|&s| {
            let node = self.nodes.get(s as usize)?;
            (node.0 == lib && node.1 == sym).then_some(node)
        })
    }
}

#[derive(Clone)]
struct ExportItem(String, &'static str, Digest);

fn canonical_export_hash(items: &[ExportItem]) -> Digest {
    let mut sorted = items.to_vec();
    sorted.sort_by(|a, b| (&a.0, a.1, a.2).cmp(&(&b.0, b.1, b.2)));
    let mut h = Hasher::new(Domain::Module);
    h.write_tag(0xE1);
    h.write_u64(u64::try_from(sorted.len()).unwrap_or(u64::MAX));
    for item in &sorted {
        h.write_str(&item.0);
        h.write_str(item.1);
        h.write_digest(item.2);
    }
    h.finish()
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let cand = PathBuf::from(std::env::var("HOME").ok()?).join(".elan/bin/lean");
    cand.is_file().then_some(cand)
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        match (d, b[i], b.get(i + 1).copied().unwrap_or(0)) {
            (_, b'/', b'-') => (d, i) = (d + 1, i + 2),
            (n, b'-', b'/') if n > 0 => (d, i) = (n - 1, i + 2),
            (n, b'\n', _) if n > 0 => (out.push('\n'), i += 1).0,
            (n, _, _) if n > 0 => i += 1,
            (0, b'-', b'-') => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            _ => (out.push(b[i] as char), i += 1).0,
        }
    }
    out
}

fn assert_sub_report(label: &str, rep: &ScalingReport, max_ratio: f64) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    let bad_bytes = rep
        .bytes_ratio
        .is_some_and(|b| !b.is_finite() || b >= HARD_LIMIT_RATIO);
    if !rep.work_ratio.is_finite()
        || rep.work_ratio <= 0.0
        || rep.work_ratio >= HARD_LIMIT_RATIO
        || bad_bytes
    {
        return Err(format!("{label}: ratio >= {HARD_LIMIT_RATIO:.2}x").into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
fn lean_scope_stack_undo_trail_passes_zero_trust_and_hygiene_check() -> TestRes {
    let lean_path = repo_root().join("verify/lean/ZedVerify/ScopeStackUndoTrailSound.lean");
    let raw = fs::read_to_string(&lean_path)?;
    let stripped = strip_lean_comments(&raw);
    let banned = concat!(
        "sorry|admit|axiom |native_decide|sorryAx|Lean.ofReduceBool|",
        "Lean.trustCompiler|implemented_by|@[extern|unsafe |partial def"
    );
    for bad in banned.split('|') {
        assert!(!stripped.contains(bad), "forbidden Lean bypass `{bad}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        thms.len() >= 24,
        "expected >= 24 theorems, got {}",
        thms.len()
    );
    for thm in &thms {
        let guard = format!("#print axioms ZedVerify.ScopeStackUndoTrailSound.{thm}");
        assert!(raw.contains(&guard), "missing guard for `{thm}`");
    }
    let lean_bin = resolve_lean_bin().ok_or("lean binary not found")?;
    let out = Command::new(lean_bin)
        .args(["--trust=0", "-DwarningAsError=true"])
        .arg(&lean_path)
        .output()?;
    assert!(
        out.status.success(),
        "lean failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

#[test]
fn rust_mirror_scope_stack_undo_trail_and_dup_shadow_conformance() {
    let mut st = ScopeStackMirror::new();
    let mut frames: Vec<FastHashMap<SymId, u32>> = vec![FastHashMap::default()];
    let mut ref_next = 0u32;
    let ref_def = |fs: &mut [FastHashMap<SymId, u32>], nid: &mut u32, s: SymId| {
        let top = fs.last_mut().ok_or(s)?;
        if top.contains_key(&s) {
            return Err(s);
        }
        let id = *nid;
        *nid = nid.saturating_add(1);
        top.insert(s, id);
        Ok(id)
    };
    let syms: Vec<SymId> = (0usize..16).filter_map(SymId::from_index).collect();
    st.pop_scope();
    assert_eq!(st.scope_marks, vec![0]);
    for &s in &syms[..8] {
        assert_eq!(st.define(s), ref_def(&mut frames, &mut ref_next, s));
        assert_eq!(
            (st.define(s), ref_def(&mut frames, &mut ref_next, s)),
            (Err(s), Err(s))
        );
    }
    let root_snap: Vec<Option<u32>> = syms.iter().map(|&s| st.lookup(s)).collect();
    let (root_trail, root_marks) = (st.trail.clone(), st.scope_marks.clone());
    let mut seed = 0x517C_C1B7_2722_0A95u64;
    for depth in 0..48usize {
        st.push_scope();
        frames.push(FastHashMap::default());
        for step in 0..6usize {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add((depth ^ step) as u64 | 1);
            let sym = syms[(seed as usize) % syms.len()];
            assert_eq!(st.define(sym), ref_def(&mut frames, &mut ref_next, sym));
        }
        assert!(
            syms.iter()
                .all(|&s| st.lookup(s) == frames.iter().rev().find_map(|f| f.get(&s).copied()))
        );
    }
    for _ in 0..48usize {
        st.pop_scope();
        let _ = frames.pop();
        assert!(
            syms.iter()
                .all(|&s| st.lookup(s) == frames.iter().rev().find_map(|f| f.get(&s).copied()))
        );
    }
    let after_snap: Vec<Option<u32>> = syms.iter().map(|&s| st.lookup(s)).collect();
    assert_eq!(
        (after_snap, st.trail, st.scope_marks),
        (root_snap, root_trail, root_marks)
    );
}

#[test]
fn rust_mirror_foreign_binary_lookup_and_export_hash_conformance() {
    let mk = |l: &str, s: &str, id: u32| ForeignEntry(l.to_owned(), s.to_owned(), id);
    let tbl = ForeignTableMirror::build(vec![
        mk("libm", "sin", 10),
        mk("libc", "strlen", 2),
        mk("libc", "memcpy", 1),
        mk("wasi", "fd_write", 30),
        mk("libc", "memcpy", 99),
    ]);
    for (l, s) in [
        ("libc", "memcpy"),
        ("libc", "strlen"),
        ("libm", "sin"),
        ("wasi", "fd_write"),
        ("aaa", "x"),
        ("zzz", "x"),
    ] {
        assert_eq!(tbl.lookup_binary(l, s), tbl.lookup_linear(l, s));
    }
    let base: Vec<ExportItem> = (0..16u64)
        .map(|i| {
            let mut h = Hasher::new(Domain::Ast);
            h.write_u64(i.wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let kind = if i % 2 == 0 { "func" } else { "struct" };
            ExportItem(format!("sym_{i:02}"), kind, h.finish())
        })
        .collect();
    let exp = canonical_export_hash(&base);
    let (mut rev, mut rot, mut mut_b) = (base.clone(), base.clone(), base);
    rev.reverse();
    rot.rotate_left(7);
    mut_b[0].0.push_str("_v2");
    assert_eq!(
        (canonical_export_hash(&rev), canonical_export_hash(&rot)),
        (exp, exp)
    );
    assert_ne!(canonical_export_hash(&mut_b), exp);
}

fn build_foreign_bench(n: usize) -> (ForeignTableMirror, Vec<(String, String)>) {
    let nodes = (0..n)
        .map(|i| {
            let id = u32::try_from(i).unwrap_or(0);
            ForeignEntry(format!("lib_{:02}", i % 16), format!("fn_{i:06}"), id)
        })
        .collect();
    let queries = (0..256)
        .map(|q| {
            let idx = (q * 37) % n;
            (format!("lib_{:02}", idx % 16), format!("fn_{idx:06}"))
        })
        .collect();
    (ForeignTableMirror::build(nodes), queries)
}

fn build_export_bench(n: usize) -> Vec<ExportItem> {
    (0..n)
        .map(|i| {
            let mut h = Hasher::new(Domain::Ast);
            h.write_u64(i as u64);
            let name = format!("exp_{:05}", (i * 2_654_435_761) % n.max(1));
            ExportItem(name, "func", h.finish())
        })
        .collect()
}

#[test]
fn pmu_scope_stack_foreign_lookup_and_export_hash_1x_to_8x_scaling() -> TestRes {
    let trail_rep = check_scaling(
        "scope_stack_push_define_pop_1k_to_8k",
        1024,
        RUNS,
        |n| n,
        |&n| {
            let (mut st, mut acc) = (ScopeStackMirror::new(), 0u64);
            for i in 0..n {
                st.push_scope();
                if let Some(s) = SymId::from_index(i & 63) {
                    if let Ok(id) = st.define(s) {
                        acc = acc.wrapping_add(u64::from(id));
                    }
                    acc = acc.wrapping_add(u64::from(st.lookup(s).unwrap_or(0)));
                }
                st.pop_scope();
            }
            black_box(acc)
        },
    )?;
    trail_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("scope_stack_push_define_pop_1k_to_8k", &trail_rep)?;

    let lookup_rep = check_scaling(
        "scope_stack_o1_lookup_depth_64_to_512",
        64,
        RUNS,
        |n| {
            let (mut st, target) = (ScopeStackMirror::new(), SymId::from_index(7));
            if let Some(t) = target {
                let _ = st.define(t);
            }
            for d in 0..n {
                st.push_scope();
                if let Some(s) = SymId::from_index(d & 31) {
                    let _ = st.define(s);
                }
            }
            (st, target)
        },
        |(st, target)| {
            let mut acc = 0u64;
            for _ in 0..2048 {
                if let Some(t) = *target {
                    acc = acc.wrapping_add(u64::from(st.lookup(black_box(t)).unwrap_or(0)));
                }
            }
            black_box(acc)
        },
    )?;
    assert_sub_report("scope_stack_o1_lookup_depth_64_to_512", &lookup_rep, 1.5)?;

    let foreign_rep = check_scaling(
        "foreign_binary_lookup_1k_to_8k",
        1024,
        RUNS,
        build_foreign_bench,
        |(tbl, qs)| {
            black_box(
                qs.iter()
                    .filter_map(|(l, s)| tbl.lookup_binary(black_box(l), black_box(s)))
                    .fold(0u64, |a, h| a.wrapping_add(u64::from(h.2))),
            )
        },
    )?;
    assert_sub_report("foreign_binary_lookup_1k_to_8k", &foreign_rep, 2.0)?;

    let hash_rep = check_scaling(
        "canonical_export_hash_256_to_2048",
        256,
        RUNS,
        build_export_bench,
        |xs| black_box(canonical_export_hash(xs)),
    )?;
    hash_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("canonical_export_hash_256_to_2048", &hash_rep)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_lcg",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0x1234_5678_9ABC_DEF0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s
                        .wrapping_mul(6_364_136_223_846_793_005)
                        .wrapping_add((i ^ j) as u64 | 1);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u8; n]),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_rep = check_scaling(
        "neg_ctrl_linear_fails_log_bound",
        256,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0xCAFE_BABE_DEAD_BEEFu64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(i as u64 | 1);
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
