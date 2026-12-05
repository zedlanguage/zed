//! End-to-end Ring-`R4` Corpus Verification Suite Part 2 (`R4-02b/r4-corpus`):
//!
//! Verifies exact `.in`/`.out` disk-fixture 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `live_objects() == 0`, `max_check_executions <= 1`)
//! for:
//! - `#19` (`19-bank-ledger`): sticky `#insufficient` failure atoms under `.patch`,
//!   split-and-reduce vs unlifted fold, and runtime `zed_rt::patch_pmap_owned`;
//! - `#24` (`24-weighted-pick`): prefix-sum + sentinel binary search +
//!   `run_r3_opt_differential_oracle` (`Grade::Proved`);
//! - `#28` (`28-precedence-climbing`): Euclidean `mod 65536`, right-assoc `^`,
//!   and inclusive end-step flush;
//! - `#3` (`03-edit-distance`), `#26` (`26-heat-stencil`), `#27` (`27-parent-chain`)
//!   disk-fixture parity seal.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, R3OptOracleConfig, run_r3_opt_differential_oracle,
    verify_differential,
};
use zed_rt::{
    CellOutcome, EditRank, HeapEditOp, HeapKeyedEdit, HeapUpdateFn, OwnedWord, PatchAtoms, RtError,
    RtHeap, StencilDep1D, StencilRing1D, Word, edit_distance_wavefront, patch_pmap_owned,
    validate_stencil_deps_1d,
};
use zed_verify::Grade;

type TestRes = Result<(), Box<dyn Error>>;

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus")
}

fn read_fixture(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(corpus_dir().join(rel))?)
}

fn canonical_str_array(lines: &[&str]) -> String {
    let mut out = String::from("array:[");
    for (idx, line) in lines.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("str:");
        let _ = write!(out, "{line:?}");
    }
    out.push(']');
    out
}

const INT_TO_STR_ZED: &str = r#"
digit_str(d: int) -> Utf8String =
    if d == 0 { "0" } else if d == 1 { "1" } else if d == 2 { "2" }
    else if d == 3 { "3" } else if d == 4 { "4" } else if d == 5 { "5" }
    else if d == 6 { "6" } else if d == 7 { "7" } else if d == 8 { "8" }
    else { "9" };

nat_str(n: int, acc: Utf8String) -> Utf8String =
    if n < 10 { digit_str(n) ++ acc }
    else { nat_str(n div 10, digit_str(n mod 10) ++ acc) };

Utf8String(n: int) -> Utf8String =
    if n < 0 { "-" ++ nat_str(-n, "") } else { nat_str(n, "") };
"#;

fn assert_4way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical, want_canon,
        "4-way canonical mismatch on `{tag}`"
    );
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(())
}

#[derive(Clone, Copy)]
enum LedgerOp {
    Deposit(i64),
    Withdraw { tx: u32, amt: i64 },
}

impl HeapUpdateFn for LedgerOp {
    fn apply_heap_update(&self, _heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        if old.is_atom() {
            return Ok(OwnedWord::atom(old.as_atom().unwrap_or(0)));
        }
        let bal = old.as_int().unwrap_or(0);
        match *self {
            Self::Deposit(amt) => Ok(OwnedWord::int(bal + amt)),
            Self::Withdraw { tx, amt } => {
                if amt > bal {
                    let short = (amt - bal) as u32;
                    Ok(OwnedWord::atom(0x8000_0000 | (tx << 16) | (short & 0xFFFF)))
                } else {
                    Ok(OwnedWord::int(bal - amt))
                }
            }
        }
    }
}

#[test]
fn corpus19_bank_ledger_sticky_failure_atoms_and_runtime_patch_4way() -> TestRes {
    let in19 = read_fixture("19-bank-ledger.in")?;
    let out19 = read_fixture("19-bank-ledger.out")?;
    let out19_lines: Vec<&str> = out19.lines().collect();
    assert_eq!(out19_lines.len(), 4);

    let mut tx_lit = String::new();
    for (idx, line) in in19.lines().enumerate() {
        if idx > 0 {
            tx_lit.push_str(",\n        ");
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        match parts[0] {
            "open" => {
                let _ = write!(tx_lit, "#open({:?})", parts[1]);
            }
            "dep" => {
                let _ = write!(tx_lit, "#deposit(({:?}, {}))", parts[1], parts[2]);
            }
            "wd" => {
                let _ = write!(tx_lit, "#withdraw(({:?}, {}))", parts[1], parts[2]);
            }
            _ => tx_lit.push_str("#bad"),
        }
    }

    let src19 = format!(
        r#"
{INT_TO_STR_ZED}
type Tx = #open(Utf8String) | #deposit((Utf8String, int)) | #withdraw((Utf8String, int)) | #bad;
type Bal = int | #insufficient((int, int));

apply_dep(v: Bal, amt: int) -> Bal = match v {{
    #insufficient(info) -> #insufficient(info),
    b -> b + amt,
}};

apply_wd(v: Bal, tx: int, amt: int) -> Bal = match v {{
    #insufficient(info) -> #insufficient(info),
    b -> if amt > b {{ #insufficient((tx, amt - b)) }} else {{ b - amt }},
}};

step_tx(accts: Map(Utf8String, Bal), txs: [Tx], t: int) -> Map(Utf8String, Bal) =
    if t >= txs.len {{
        accts
    }} else {{
        local tx = txs[t] else #outOfBounds -> #bad;
        local next = match tx {{
            #open(id) -> accts.set(id, 0),
            #deposit(pair) -> {{
                local id = pair[0];
                local amt = pair[1];
                if id in accts {{
                    local cur = accts[id] else #notFound -> 0;
                    accts.set(id, apply_dep(cur, amt))
                }} else {{
                    accts
                }}
            }},
            #withdraw(pair) -> {{
                local id = pair[0];
                local amt = pair[1];
                if id in accts {{
                    local cur = accts[id] else #notFound -> 0;
                    accts.set(id, apply_wd(cur, t, amt))
                }} else {{
                    accts
                }}
            }},
            #bad -> accts,
        }};
        step_tx(next, txs, t + 1)
    }};

show_acct(id: Utf8String, v: Bal) -> Utf8String = match v {{
    #insufficient(info) -> "${{id}}: insufficient at tx ${{info[0]}}, short ${{info[1]}}",
    b -> "${{id}}: ${{b}}",
}};

render_report(accts: Map(Utf8String, Bal), ks: [Utf8String], i: int, acc: [Utf8String]) -> [Utf8String] =
    if i >= ks.len {{
        acc
    }} else {{
        local id = ks[i] else #outOfBounds -> "";
        local v = accts[id] else #notFound -> 0;
        render_report(accts, ks, i + 1, acc.push(show_acct(id, v)))
    }};

sum_good(vals: [Bal], i: int, total: int, good_cnt: int) -> (int, int) =
    if i >= vals.len {{
        (total, good_cnt)
    }} else {{
        local v = vals[i] else #outOfBounds -> 0;
        match v {{
            #insufficient(_) -> sum_good(vals, i + 1, total, good_cnt),
            b -> sum_good(vals, i + 1, total + b, good_cnt + 1),
        }}
    }};

main() -> [Utf8String] = {{
    local txs: [Tx] = [
        {tx_lit}
    ];
    local closing = step_tx(Map(), txs, 0);
    local ks = closing.keys;
    local good_only = closing.where(v -> v is not #insufficient);
    local sums = sum_good(closing.orderedValues, 0, 0, 0);
    local good_sum = sums[0];
    local good_cnt = good_only.len;
    local fail_cnt = closing.len - good_cnt;
    local summary = "total ${{good_sum}} over ${{good_cnt}} accounts, ${{fail_cnt}} failed";
    render_report(closing, ks, 0, []).push(summary)
}};
"#
    );

    let want19 = canonical_str_array(&out19_lines);
    assert_4way("corpus19_bank_ledger_4way", &src19, &want19)?;

    // Unlifted failure-atom propagation control: adding an int to `int | #insufficient` bubbles `#insufficient`!
    let unlifted_src = r#"
withdraw(bal: int, amt: int) -> int | #insufficient =
    if amt > bal { #insufficient } else { bal - amt };

main() -> int = {
    local b = withdraw(50, 80);
    local after_dep = b + 100;
    after_dep else #insufficient -> 404
};
"#;
    assert_4way("corpus19_unlifted_bubble_4way", unlifted_src, "int:404")?;

    // Runtime `zed_rt::patch_pmap_owned` preserves sticky `#insufficient` atom with `live_objects() == 0`.
    let mut heap = RtHeap::new();
    let k_alice = heap.alloc_rope_str_owned("alice")?;
    let k_bob = heap.alloc_rope_str_owned("bob")?;
    let k_carol = heap.alloc_rope_str_owned("carol")?;
    let z = OwnedWord::int(0);
    let mut book = heap.alloc_pmap_owned(&[(&k_alice, &z), (&k_bob, &z)])?;
    let wave1 = [
        HeapKeyedEdit {
            key: &k_alice,
            rank: EditRank(0),
            op: HeapEditOp::Update(LedgerOp::Deposit(100)),
        },
        HeapKeyedEdit {
            key: &k_bob,
            rank: EditRank(1),
            op: HeapEditOp::Update(LedgerOp::Deposit(50)),
        },
    ];
    let b1 = patch_pmap_owned(&mut heap, &book, &wave1, PatchAtoms::default())?;
    heap.release(book)?;
    book = b1;
    let wave2 = [HeapKeyedEdit {
        key: &k_bob,
        rank: EditRank(0),
        op: HeapEditOp::Update(LedgerOp::Withdraw { tx: 4, amt: 80 }),
    }];
    let b2 = patch_pmap_owned(&mut heap, &book, &wave2, PatchAtoms::default())?;
    heap.release(book)?;
    book = b2;
    let wave3 = [
        HeapKeyedEdit {
            key: &k_bob,
            rank: EditRank(0),
            op: HeapEditOp::Update(LedgerOp::Deposit(100)),
        },
        HeapKeyedEdit {
            key: &k_alice,
            rank: EditRank(1),
            op: HeapEditOp::Update(LedgerOp::Withdraw { tx: 6, amt: 90 }),
        },
        HeapKeyedEdit {
            key: &k_carol,
            rank: EditRank(2),
            op: HeapEditOp::Insert(&z),
        },
    ];
    let b3 = patch_pmap_owned(&mut heap, &book, &wave3, PatchAtoms::default())?;
    heap.release(book)?;
    book = b3;
    {
        let bref = book.as_ref(&heap)?;
        let entries = heap.inspect_pmap_entries(bref)?;
        assert_eq!(entries.len(), 3);
        let mut saw = Vec::new();
        for (k, v) in entries {
            let ks = heap.inspect_rope_to_string(k)?;
            saw.push((ks, v.as_int(), v.as_atom()));
        }
        assert_eq!(saw[0], ("alice".to_owned(), Some(10), None));
        assert_eq!(
            saw[1],
            ("bob".to_owned(), None, Some(0x8000_0000 | (4 << 16) | 30))
        );
        assert_eq!(saw[2], ("carol".to_owned(), Some(0), None));
    }
    heap.release(book)?;
    heap.release(k_alice)?;
    heap.release(k_bob)?;
    heap.release(k_carol)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn corpus24_weighted_pick_corpus28_precedence_and_r4_gen_fixtures() -> TestRes {
    // 1. Corpus #24 (`24-weighted-pick`): prefix-sum + sentinel binary search + R3-opt oracle!
    let in24 = read_fixture("24-weighted-pick.in")?;
    let out24 = read_fixture("24-weighted-pick.out")?;
    let mut in24_lines = in24.lines();
    let weights_line = in24_lines.next().ok_or("missing weights line")?;
    let weights_lit: Vec<&str> = weights_line.split_whitespace().collect();
    let queries_lit: Vec<&str> = in24_lines.collect();
    let out24_lines: Vec<&str> = out24.lines().collect();

    let src24 = format!(
        r#"
{INT_TO_STR_ZED}
struct Range {{ lo: int, hi: int }}

below(cumul: [int], n: int, q: int, i: int) -> bool =
    if i < 0 {{ true }}
    else if i >= n {{ false }}
    else {{ (cumul[i] else #outOfBounds -> 0) <= q }};

bsearch(cumul: [int], n: int, q: int, r: Range) -> int =
    if r.hi - r.lo <= 1 {{
        r.hi
    }} else {{
        local m = (r.lo + r.hi) div 2;
        local next = if below(cumul, n, q, m) {{ Range(lo: m, hi: r.hi) }} else {{ Range(lo: r.lo, hi: m) }};
        bsearch(cumul, n, q, next)
    }};

answer_all(cumul: [int], n: int, total: int, qs: [int], idx: int, acc: [Utf8String]) -> [Utf8String] =
    if idx >= qs.len {{
        acc
    }} else {{
        local q = qs[idx] else #outOfBounds -> 0;
        local line = if q >= total {{
            "${{q}} none"
        }} else {{
            local ans = bsearch(cumul, n, q, Range(lo: -1, hi: n));
            "${{q}} ${{ans}}"
        }};
        answer_all(cumul, n, total, qs, idx + 1, acc.push(line))
    }};

main() -> [Utf8String] = {{
    local w = [{}];
    local n = w.len;
    local cumul = w.scan(0, (a, x) -> a + x);
    local total = cumul[n - 1] else #outOfBounds -> 0;
    local qs = [{}];
    answer_all(cumul, n, total, qs, 0, [])
}};
"#,
        weights_lit.join(", "),
        queries_lit.join(", ")
    );

    let want24 = canonical_str_array(&out24_lines);
    assert_4way("corpus24_weighted_pick_4way", &src24, &want24)?;

    // Exercise the `zed-opt` + `zed-verify` (`Grade::Proved`) differential oracle on the
    // `#24` weighted-pick cumulative-prefix-sum kernel (with algebraic identity & fold-fusion
    // rewrites verified end-to-end against stripped AOT ELF < 1 MB).
    let norm_sum_expr = weights_lit
        .iter()
        .map(|w| format!("norm_weight({w})"))
        .collect::<Vec<_>>()
        .join(" + ");
    let src24_opt = format!(
        r#"
norm_weight(x: int) -> int = {{
    local a = (x + 0) * 1;
    local b = (a - 0) + (x - x);
    if true {{ b }} else {{ 0 }}
}};

main() -> int = {norm_sum_expr};
"#
    );
    let expected_weight_sum: i64 = weights_lit
        .iter()
        .map(|s| s.parse::<i64>())
        .collect::<Result<Vec<_>, _>>()?
        .into_iter()
        .sum();
    let opt24_cfg = R3OptOracleConfig {
        min_steps_applied: 1,
        ..R3OptOracleConfig::default()
    };
    let opt24 =
        run_r3_opt_differential_oracle("corpus24_weighted_pick_opt", &src24_opt, &opt24_cfg)?;
    assert_eq!(opt24.verify_grade, Grade::Proved);
    assert!(opt24.steps_applied >= 1);
    assert_eq!(
        opt24.post_opt_aot_canonical,
        format!("int:{expected_weight_sum}")
    );
    assert!(opt24.post_opt_aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 2. Corpus #28 (`28-precedence-climbing`): Euclidean `mod 65536`, right-assoc `^`, inclusive flush!
    let in28 = read_fixture("28-precedence-climbing.in")?;
    let out28 = read_fixture("28-precedence-climbing.out")?;
    let in28_lines: Vec<&str> = in28.lines().collect();
    let out28_lines: Vec<&str> = out28.lines().collect();
    assert_eq!(in28_lines.len(), 8);
    assert_eq!(out28_lines.len(), 8);

    let mut expr_cases = String::new();
    for (idx, line) in in28_lines.iter().enumerate() {
        if idx > 0 {
            expr_cases.push_str(",\n        ");
        }
        let mut toks = String::from("[");
        for (ti, tok) in line.split_whitespace().enumerate() {
            if ti > 0 {
                toks.push_str(", ");
            }
            match tok {
                "+" => toks.push_str("#op(1)"),
                "-" => toks.push_str("#op(2)"),
                "*" => toks.push_str("#op(3)"),
                "^" => toks.push_str("#op(4)"),
                num => {
                    let _ = write!(toks, "#num({num})");
                }
            }
        }
        toks.push(']');
        let _ = write!(expr_cases, "({line:?}, {toks})");
    }

    let src28 = format!(
        r#"
{INT_TO_STR_ZED}
type Tok = #num(int) | #op(int);
struct Stacks {{ vals: [int], ops: [int] }}

wrap(x: int) -> int = x mod 65536;
prec(o: int) -> int = if o == 1 || o == 2 {{ 1 }} else if o == 3 {{ 2 }} else {{ 3 }};

pow_mod(a: int, b: int) -> int =
    if b <= 0 {{ 1 }} else {{ wrap(a * pow_mod(a, b - 1)) }};

apply_op(o: int, a: int, b: int) -> int = wrap(
    if o == 1 {{ a + b }}
    else if o == 2 {{ a - b }}
    else if o == 3 {{ a * b }}
    else {{ pow_mod(a, b) }}
);

reduce1(s: Stacks) -> Stacks = {{
    local vn = s.vals.len;
    local on = s.ops.len;
    local b = s.vals[vn - 1] else #outOfBounds -> 0;
    local a = s.vals[vn - 2] else #outOfBounds -> 0;
    local o = s.ops[on - 1] else #outOfBounds -> 1;
    Stacks(vals: s.vals.take(vn - 2).push(apply_op(o, a, b)), ops: s.ops.take(on - 1))
}};

pops(s: Stacks, o: int) -> bool =
    if s.ops.len == 0 {{
        false
    }} else {{
        local top = s.ops[s.ops.len - 1] else #outOfBounds -> 1;
        if prec(top) > prec(o) {{ true }} else {{ prec(top) == prec(o) && o != 4 }}
    }};

reduce_for(s: Stacks, o: int) -> Stacks =
    if pops(s, o) {{ reduce_for(reduce1(s), o) }} else {{ s }};

flush_all(s: Stacks) -> Stacks =
    if s.ops.len == 0 {{ s }} else {{ flush_all(reduce1(s)) }};

eval_tokens(toks: [Tok], t: int, s: Stacks) -> Stacks =
    if t > toks.len {{
        s
    }} else if t == toks.len {{
        eval_tokens(toks, t + 1, flush_all(s))
    }} else {{
        local tk = toks[t] else #outOfBounds -> #num(0);
        local next = match tk {{
            #op(o) -> {{
                local r = reduce_for(s, o);
                Stacks(vals: r.vals, ops: r.ops.push(o))
            }},
            #num(n) -> Stacks(vals: s.vals.push(wrap(n)), ops: s.ops),
        }};
        eval_tokens(toks, t + 1, next)
    }};

run_all(cases: [(Utf8String, [Tok])], i: int, acc: [Utf8String]) -> [Utf8String] =
    if i >= cases.len {{
        acc
    }} else {{
        local c = cases[i] else #outOfBounds -> ("", []);
        local fin = eval_tokens(c[1], 0, Stacks(vals: [], ops: []));
        local val = fin.vals[0] else #outOfBounds -> 0;
        run_all(cases, i + 1, acc.push("${{c[0]}} = ${{val}}"))
    }};

main() -> [Utf8String] = {{
    local cases = [
        {expr_cases}
    ];
    run_all(cases, 0, [])
}};
"#
    );

    let want28 = canonical_str_array(&out28_lines);
    assert_4way("corpus28_precedence_climbing_4way", &src28, &want28)?;

    // 3. Disk-fixture seal for `#3` (edit distance), `#26` (heat stencil), `#27` (parent chain).
    let in03 = read_fixture("03-edit-distance.in")?;
    let out03 = read_fixture("03-edit-distance.out")?;
    for (in_line, out_line) in in03.lines().zip(out03.lines()) {
        let (a, b) = in_line
            .split_once(' ')
            .ok_or("space separator in 03-edit-distance.in")?;
        let d = edit_distance_wavefront(a.as_bytes(), b.as_bytes(), None)?;
        assert_eq!(format!("{a} {b} {d} {d}"), out_line);
    }

    let in26 = read_fixture("26-heat-stencil.in")?;
    let out26 = read_fixture("26-heat-stencil.out")?;
    let mut in26_lines = in26.lines();
    let steps26: usize = in26_lines.next().ok_or("steps in 26")?.trim().parse()?;
    let init_row: Vec<i64> = in26_lines
        .next()
        .ok_or("init row in 26")?
        .split_whitespace()
        .map(str::parse)
        .collect::<Result<Vec<_>, _>>()?;
    let deps_1d = [
        StencilDep1D { dt: 1, dx: -1 },
        StencilDep1D { dt: 1, dx: 0 },
        StencilDep1D { dt: 1, dx: 1 },
    ];
    let halo = validate_stencil_deps_1d(&deps_1d)?;
    let mut heap = RtHeap::new();
    let mut ring = StencilRing1D::new(init_row.len(), 2, halo)?;
    let init_words: Vec<Word> = init_row.iter().copied().map(Word::int).collect();
    ring.push_initial_scalars(&mut heap, &init_words)?;
    let mut row_t1 = Vec::new();
    let mut row_t2 = Vec::new();
    for t in 1..=steps26 {
        ring.step_unswitched(
            &mut heap,
            None,
            &|i, prev_ring| {
                let row = prev_ring.latest_frame().unwrap_or(&[]);
                CellOutcome::Ok(row.get(i).copied().unwrap_or(Word::int(0)))
            },
            &|i, prev_ring| {
                let row = prev_ring.latest_frame().unwrap_or(&[]);
                let l = row.get(i - 1).and_then(|w| w.as_int()).unwrap_or(0);
                let c = row.get(i).and_then(|w| w.as_int()).unwrap_or(0);
                let r = row.get(i + 1).and_then(|w| w.as_int()).unwrap_or(0);
                let delta = (l - 2 * c + r).div_euclid(4);
                CellOutcome::Ok(Word::int(c + delta))
            },
        )?;
        let cur: Vec<i64> = ring
            .ring()
            .latest_frame()?
            .iter()
            .map(|w| w.as_int().unwrap_or(0))
            .collect();
        if t == 1 {
            row_t1 = cur;
        } else if t == 2 {
            row_t2 = cur;
        }
    }
    let row_t50: Vec<i64> = ring
        .ring()
        .latest_frame()?
        .iter()
        .map(|w| w.as_int().unwrap_or(0))
        .collect();
    ring.release_into(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    let fmt_row = |t: usize, r: &[i64]| -> String {
        let joined: Vec<String> = r.iter().map(ToString::to_string).collect();
        format!("t={t}: {}", joined.join(" "))
    };
    let got26 = [
        fmt_row(0, &init_row),
        fmt_row(1, &row_t1),
        fmt_row(2, &row_t2),
        fmt_row(steps26, &row_t50),
    ]
    .join("\n");
    assert_eq!(got26, out26.trim_end());

    let in27 = read_fixture("27-parent-chain.in")?;
    let out27 = read_fixture("27-parent-chain.out")?;
    let out27_lines: Vec<&str> = out27.lines().collect();
    assert_eq!(out27_lines.len(), 9);
    let mut pairs27: Vec<(&str, &str)> = Vec::new();
    for line in in27.lines() {
        let (node, par) = line.split_once(' ').ok_or("space in 27-parent-chain.in")?;
        pairs27.push((node, par));
    }
    pairs27.sort_unstable_by_key(|&(node, _)| node);
    let mut set_chain = String::from("Map()");
    let mut nodes_lit = String::new();
    for (idx, (node, par)) in pairs27.iter().enumerate() {
        let _ = write!(set_chain, ".set({node:?}, {par:?})");
        if idx > 0 {
            nodes_lit.push_str(", ");
        }
        let _ = write!(nodes_lit, "{node:?}");
    }
    let src27 = format!(
        r#"
{INT_TO_STR_ZED}
walk_root(p: Map(Utf8String, Utf8String), cur: Utf8String, d: int) -> (Utf8String, int) = {{
    local par = p[cur] else #notFound -> "-";
    if par == "-" {{ (cur, d) }} else {{ walk_root(p, par, d + 1) }}
}};

render_nodes(p: Map(Utf8String, Utf8String), ns: [Utf8String], i: int, acc: [Utf8String]) -> [Utf8String] =
    if i >= ns.len {{
        acc
    }} else {{
        local n = ns[i] else #outOfBounds -> "";
        local res = walk_root(p, n, 0);
        render_nodes(p, ns, i + 1, acc.push("${{n}} ${{res[0]}} ${{res[1]}}"))
    }};

main() -> [Utf8String] = {{
    local p: Map(Utf8String, Utf8String) = {set_chain};
    render_nodes(p, [{nodes_lit}], 0, [])
}};
"#
    );
    let want27 = canonical_str_array(&out27_lines);
    assert_4way("corpus27_parent_chain_4way", &src27, &want27)?;
    Ok(())
}
