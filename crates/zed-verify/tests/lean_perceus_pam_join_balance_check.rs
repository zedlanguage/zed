//! Zero-trust Lean 4 (`--trust=0`) verification, executable Rust mirror conformance,
//! and `zed-benchkit` hardware-PMU `1x -> 8x` scaling tests for
//! `verify/lean/ZedVerify/PerceusPamJoinBalance.lean`.

#![forbid(unsafe_code)]

use std::{
    cell::RefCell,
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type SplitOut = (Option<usize>, Option<(i64, i64)>, Option<usize>);
const RUNS: usize = 5;
const WB_DELTA: usize = 3;
const WB_GAMMA: usize = 2;
const LOG_HARD_LIMIT: f64 = 2.0;

#[derive(Clone, Debug, PartialEq, Eq)]
struct ArenaNode {
    rc: usize,
    key: i64,
    val: i64,
    sz: usize,
    left: Option<usize>,
    right: Option<usize>,
}

#[derive(Clone, Debug, Default)]
struct PamArena {
    nodes: Vec<ArenaNode>,
    live_objs: usize,
    alloc_count: usize,
    reuse_count: usize,
}

impl PamArena {
    fn node_sz(&self, h: Option<usize>) -> usize {
        h.map_or(0, |i| self.nodes[i].sz)
    }
    fn weight(&self, h: Option<usize>) -> usize {
        self.node_sz(h) + 1
    }
    fn alloc(&mut self, key: i64, val: i64, left: Option<usize>, right: Option<usize>) -> usize {
        let sz = 1 + self.node_sz(left) + self.node_sz(right);
        let idx = self.nodes.len();
        let node = ArenaNode {
            rc: 1,
            key,
            val,
            sz,
            left,
            right,
        };
        self.nodes.push(node);
        self.live_objs += 1;
        self.alloc_count += 1;
        idx
    }
    fn rot_right(&mut self, y: usize, x: usize) -> usize {
        if self.nodes[y].rc == 1 && self.nodes[x].rc == 1 {
            let (xr, yr, xl) = (self.nodes[x].right, self.nodes[y].right, self.nodes[x].left);
            let y_sz = 1 + self.node_sz(xr) + self.node_sz(yr);
            (self.nodes[y].left, self.nodes[y].sz) = (xr, y_sz);
            (self.nodes[x].right, self.nodes[x].sz) = (Some(y), 1 + self.node_sz(xl) + y_sz);
            self.reuse_count += 1;
            return x;
        }
        let (yn, xn) = (self.nodes[y].clone(), self.nodes[x].clone());
        let ny = self.alloc(yn.key, yn.val, xn.right, yn.right);
        self.alloc(xn.key, xn.val, xn.left, Some(ny))
    }
    fn rot_left(&mut self, x: usize, y: usize) -> usize {
        if self.nodes[x].rc == 1 && self.nodes[y].rc == 1 {
            let (yl, xl, yr) = (self.nodes[y].left, self.nodes[x].left, self.nodes[y].right);
            let x_sz = 1 + self.node_sz(xl) + self.node_sz(yl);
            (self.nodes[x].right, self.nodes[x].sz) = (yl, x_sz);
            (self.nodes[y].left, self.nodes[y].sz) = (Some(x), 1 + x_sz + self.node_sz(yr));
            self.reuse_count += 1;
            return y;
        }
        let (xn, yn) = (self.nodes[x].clone(), self.nodes[y].clone());
        let nx = self.alloc(xn.key, xn.val, xn.left, yn.left);
        self.alloc(yn.key, yn.val, Some(nx), yn.right)
    }
    fn set_child(&mut self, p: usize, l: Option<usize>, r: Option<usize>) -> usize {
        let sz = 1 + self.node_sz(l) + self.node_sz(r);
        if self.nodes[p].rc == 1 {
            (self.nodes[p].left, self.nodes[p].right, self.nodes[p].sz) = (l, r, sz);
            self.reuse_count += 1;
            return p;
        }
        let (k, v) = (self.nodes[p].key, self.nodes[p].val);
        self.alloc(k, v, l, r)
    }
    fn wb_balance(&mut self, ptr: usize) -> usize {
        let (l, r) = (self.nodes[ptr].left, self.nodes[ptr].right);
        let (lw, rw) = (self.weight(l), self.weight(r));
        if lw > WB_DELTA * rw
            && let Some(lp) = l
        {
            let (ll, lr) = (self.nodes[lp].left, self.nodes[lp].right);
            if self.weight(lr) >= WB_GAMMA * self.weight(ll)
                && let Some(lrp) = lr
            {
                let ln = self.rot_left(lp, lrp);
                let pn = self.set_child(ptr, Some(ln), r);
                return self.rot_right(pn, ln);
            }
            return self.rot_right(ptr, lp);
        } else if rw > WB_DELTA * lw
            && let Some(rp) = r
        {
            let (rl, rr) = (self.nodes[rp].left, self.nodes[rp].right);
            if self.weight(rl) >= WB_GAMMA * self.weight(rr)
                && let Some(rlp) = rl
            {
                let rn = self.rot_right(rp, rlp);
                let pn = self.set_child(ptr, l, Some(rn));
                return self.rot_left(pn, rn);
            }
            return self.rot_left(ptr, rp);
        }
        ptr
    }
    fn join(&mut self, l: Option<usize>, k: i64, v: i64, r: Option<usize>) -> usize {
        let (lw, rw) = (self.weight(l), self.weight(r));
        if lw > WB_DELTA * rw
            && let Some(lp) = l
        {
            let (ll, lr) = (self.nodes[lp].left, self.nodes[lp].right);
            let nr = self.join(lr, k, v, r);
            let p = self.set_child(lp, ll, Some(nr));
            return self.wb_balance(p);
        } else if rw > WB_DELTA * lw
            && let Some(rp) = r
        {
            let (rl, rr) = (self.nodes[rp].left, self.nodes[rp].right);
            let nl = self.join(l, k, v, rl);
            let p = self.set_child(rp, Some(nl), rr);
            return self.wb_balance(p);
        }
        self.alloc(k, v, l, r)
    }
    fn split(&mut self, root: Option<usize>, pivot: i64) -> SplitOut {
        let Some(p) = root else {
            return (None, None, None);
        };
        let n = self.nodes[p].clone();
        if pivot == n.key {
            (n.left, Some((n.key, n.val)), n.right)
        } else if pivot < n.key {
            let (sl, fd, sr) = self.split(n.left, pivot);
            (sl, fd, Some(self.join(sr, n.key, n.val, n.right)))
        } else {
            let (sl, fd, sr) = self.split(n.right, pivot);
            (Some(self.join(n.left, n.key, n.val, sl)), fd, sr)
        }
    }
    fn to_list(&self, root: Option<usize>, out: &mut Vec<(i64, i64)>) {
        if let Some(p) = root {
            let n = &self.nodes[p];
            self.to_list(n.left, out);
            out.push((n.key, n.val));
            self.to_list(n.right, out);
        }
    }
    fn is_wb_balanced(&self, root: Option<usize>) -> bool {
        let Some(p) = root else { return true };
        let n = &self.nodes[p];
        let (lw, rw) = (self.weight(n.left), self.weight(n.right));
        n.sz == 1 + self.node_sz(n.left) + self.node_sz(n.right)
            && lw <= WB_DELTA * rw
            && rw <= WB_DELTA * lw
            && self.is_wb_balanced(n.left)
            && self.is_wb_balanced(n.right)
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
}

fn resolve_lean_bin() -> Option<PathBuf> {
    if Command::new("lean").arg("--version").output().is_ok() {
        return Some(PathBuf::from("lean"));
    }
    let env_b = |k, s| std::env::var(k).ok().map(|v| PathBuf::from(v).join(s));
    [
        env_b("ELAN_HOME", "bin/lean"),
        Some(PathBuf::from("/working_dir/.elan/bin/lean")),
        env_b("HOME", ".elan/bin/lean"),
    ]
    .into_iter()
    .flatten()
    .find(|p| p.is_file())
}

fn strip_lean_comments(src: &str) -> String {
    let (b, mut out, mut i, mut d) = (src.as_bytes(), String::with_capacity(src.len()), 0, 0usize);
    while i < b.len() {
        let pair = (b[i], b.get(i + 1).copied().unwrap_or(0));
        match (d, pair) {
            (_, (b'/', b'-')) => (d, i) = (d + 1, i + 2),
            (n, (b'-', b'/')) if n > 0 => (d, i) = (n - 1, i + 2),
            (n, (b'\n', _)) if n > 0 => {
                out.push('\n');
                i += 1;
            }
            (n, _) if n > 0 => i += 1,
            (0, (b'-', b'-')) => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            _ => {
                out.push(b[i] as char);
                i += 1;
            }
        }
    }
    out
}

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    let bad_w =
        !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO;
    let bad_b = rep
        .bytes_ratio
        .is_some_and(|br| !br.is_finite() || br >= HARD_LIMIT_RATIO);
    if bad_w || bad_b {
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
fn lean_perceus_pam_join_balance_passes_zero_trust_and_hygiene_check() -> TestRes {
    let lean_path = repo_root().join("verify/lean/ZedVerify/PerceusPamJoinBalance.lean");
    let raw = fs::read_to_string(&lean_path)?;
    let stripped = strip_lean_comments(&raw);
    const FORBIDDEN: &[&str] = &[
        "sorry",
        "admit",
        "axiom ",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
        "implemented_by",
        "partial def",
    ];
    for bad in FORBIDDEN {
        assert!(!stripped.contains(bad), "forbidden Lean bypass `{bad}`");
    }
    let thms: Vec<&str> = stripped
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("theorem "))
        .filter_map(|r| r.split_whitespace().next())
        .collect();
    assert!(
        thms.len() >= 23,
        "expected >= 23 public theorems, got {}",
        thms.len()
    );
    for thm in &thms {
        assert!(
            raw.contains(&format!(
                "#print axioms ZedVerify.PerceusPamJoinBalance.{thm}"
            )),
            "missing `{thm}`"
        );
    }
    let lean_bin = resolve_lean_bin().ok_or("lean binary not found")?;
    let mut cmd = Command::new(&lean_bin);
    if Path::new("/working_dir/.elan").is_dir() && std::env::var_os("ELAN_HOME").is_none() {
        cmd.env("ELAN_HOME", "/working_dir/.elan");
    }
    let out = cmd
        .args(["--trust=0", "-DwarningAsError=true", "-j", "1"])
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
fn rust_mirror_wb_join_split_and_perceus_reuse_conformance() -> TestRes {
    let (mut arena, mut root) = (PamArena::default(), None);
    for k in 0..128i64 {
        let (l, _, r) = arena.split(root, k);
        root = Some(arena.join(l, k, k * 10, r));
        assert!(arena.is_wb_balanced(root), "imbalanced after key={k}");
    }
    let mut got = Vec::new();
    let expected: Vec<_> = (0..128i64).map(|k| (k, k * 10)).collect();
    arena.to_list(root, &mut got);
    assert_eq!(got, expected);

    let (sl, found, sr) = arena.split(root, 64);
    assert_eq!(found, Some((64, 640)));
    assert!(arena.is_wb_balanced(sl) && arena.is_wb_balanced(sr));
    let rejoined = Some(arena.join(sl, 64, 640, sr));
    assert!(arena.is_wb_balanced(rejoined));
    got.clear();
    arena.to_list(rejoined, &mut got);
    assert_eq!(got, expected);

    let mut uniq = PamArena::default();
    let (a, b) = (uniq.alloc(1, 10, None, None), uniq.alloc(3, 30, None, None));
    let x = uniq.alloc(2, 20, Some(a), Some(b));
    let c = uniq.alloc(5, 50, None, None);
    let y = uniq.alloc(4, 40, Some(x), Some(c));
    let (ba, bl) = (uniq.alloc_count, uniq.live_objs);
    let (mut bseq, mut aseq) = (Vec::new(), Vec::new());
    uniq.to_list(Some(y), &mut bseq);
    let rot = uniq.rot_right(y, x);
    assert_eq!(
        (uniq.alloc_count, uniq.live_objs, uniq.reuse_count),
        (ba, bl, 1)
    );
    uniq.to_list(Some(rot), &mut aseq);
    assert_eq!(aseq, bseq);

    let mut shared = PamArena::default();
    let sx = shared.alloc(10, 100, None, None);
    let sy = shared.alloc(20, 200, Some(sx), None);
    shared.nodes[sy].rc = 2;
    let snap = shared.nodes.clone();
    let (mut s0, mut s1, mut s2) = (Vec::new(), Vec::new(), Vec::new());
    shared.to_list(Some(sy), &mut s0);
    let cow = shared.rot_right(sy, sx);
    assert_eq!(&shared.nodes[..snap.len()], snap.as_slice());
    shared.to_list(Some(sy), &mut s1);
    shared.to_list(Some(cow), &mut s2);
    assert_eq!(s1, s0);
    assert_eq!(s2, s0);
    Ok(())
}

fn mk_rot_fixture() -> (PamArena, usize, usize) {
    let mut a = PamArena::default();
    let (l0, r0) = (a.alloc(1, 1, None, None), a.alloc(3, 3, None, None));
    let x = a.alloc(2, 2, Some(l0), Some(r0));
    let c = a.alloc(5, 5, None, None);
    let y = a.alloc(4, 4, Some(x), Some(c));
    (a, y, x)
}

#[test]
fn pmu_perceus_pam_join_balance_1x_to_8x_scaling() -> TestRes {
    let cow_rep = check_scaling(
        "perceus_cow_rc2_path_copy_256_to_2048",
        256,
        RUNS,
        |n| n,
        |&n| {
            let (mut a, y, x) = mk_rot_fixture();
            a.nodes[y].rc = 2;
            let mut acc = 0usize;
            for _ in 0..n {
                acc ^= a.rot_right(y, x);
            }
            black_box((acc, a.alloc_count))
        },
    )?;
    cow_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear_report("perceus_cow_rc2_path_copy_256_to_2048", &cow_rep)?;

    let reuse_rep = check_scaling(
        "perceus_rc1_inplace_rot_1k_to_8k",
        1024,
        RUNS,
        |n| {
            let (a, y, x) = mk_rot_fixture();
            (RefCell::new(a), y, x, n)
        },
        |(cell, y, x, n)| {
            let mut a = cell.borrow_mut();
            let (mut ry, rx) = (*y, *x);
            for _ in 0..*n {
                let nr = a.rot_right(ry, rx);
                ry = a.rot_left(nr, ry);
            }
            black_box(a.reuse_count)
        },
    )?;
    reuse_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear_report("perceus_rc1_inplace_rot_1k_to_8k", &reuse_rep)?;

    let split_rep = check_scaling(
        "pam_wb_split_lookup_log_1k_to_8k",
        1024,
        RUNS,
        |n| {
            let (mut a, mut root) = (PamArena::default(), None);
            for k in 0..n as i64 {
                root = Some(a.join(root, k, k, None));
            }
            (a, root, n as i64)
        },
        |(a, root, n)| {
            let (mut cur, mut acc, target) = (*root, 0i64, *n / 2);
            while let Some(p) = cur {
                let nd = &a.nodes[p];
                acc = acc.wrapping_add(nd.val);
                if target == nd.key {
                    break;
                }
                cur = if target < nd.key { nd.left } else { nd.right };
            }
            black_box(acc)
        },
    )?;
    split_rep.assert_work(WorkExpectation::Sublinear {
        max_ratio: LOG_HARD_LIMIT,
    })?;
    split_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[bench] pam_wb_split_lookup_log_1k_to_8k: {:?} work={:.2}x bytes={:?}",
        split_rep.metric, split_rep.work_ratio, split_rep.bytes_ratio
    );
    Ok(())
}

#[test]
fn pmu_and_balance_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_pam",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0x9E37_79B9_7F4A_7C15u64;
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc_pam",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n]),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let mut bad = PamArena::default();
    let n1 = bad.alloc(1, 1, None, None);
    let lr = bad.alloc(2, 2, Some(n1), None);
    let l = bad.alloc(0, 0, None, Some(lr));
    let root = bad.alloc(3, 3, Some(l), None);
    assert!(!bad.is_wb_balanced(Some(root)));
    let mut single_only = bad.clone();
    let bad_rot = single_only.rot_right(root, l);
    assert!(!single_only.is_wb_balanced(Some(bad_rot)));
    let fixed = bad.wb_balance(root);
    assert!(bad.is_wb_balanced(Some(fixed)));
    Ok(())
}
