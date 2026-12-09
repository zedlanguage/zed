//! Differential parity, `CanonFmt` (`SyntaxMode::DotAssign`), typecheck, and 4-way `< 1 MB`
//! stripped AOT ELF verification suite for the pure-Zed port of the `crates/zed-rt` core
//! runtime modules (`zed/selfhost/rt/**`).
//!
//! Every differential case is one Zed expression paired with the value the Rust runtime
//! computes for the same inputs. The JIT tests compare each case separately; the 4-way tests
//! fold the same cases into one checksum that must agree across `zed-kernel`, pre-PE JIT,
//! post-PE JIT, and the stripped AOT binary.

#![forbid(unsafe_code)]

use zed_hash::{Hasher, SplitMix64};
use zed_rt::{
    BackoffSchedule, BinCursor, CircuitBreaker, Endian, FuelScopeStack, MainLimits, OwnedWord,
    PolicyError, RtHeap, StackGuard, Word, ZBatch, ZEntry, canonical_tree_split, decode_sleb128,
    decode_uleb128, encode_i16, encode_i64, encode_sleb128, encode_u16, encode_u32, encode_u64,
    encode_uleb128, parse_feature_mask_str, select_tier_index, zigzag_encode,
};
#[path = "r8_selfhost_port_rt_support.rs"]
pub mod support;
use support::*;
/// Renders an `i64` as a Zed literal (`i64::MIN` has no direct literal form).
fn zl(v: i64) -> String {
    if v == i64::MIN {
        "(-9223372036854775807 - 1)".to_owned()
    } else {
        v.to_string()
    }
}

/// Renders [s] as a Zed string literal, escaping all but printable ASCII as `\u{..}`.
fn zs(s: &str) -> String {
    let esc = |c: char| match c {
        ' '..='~' if c != '"' && c != '\\' => c.to_string(),
        _ => format!("\\u{{{:x}}}", c as u32),
    };
    format!("\"{}\"", s.chars().map(esc).collect::<String>())
}

fn zlist(xs: &[i64]) -> String {
    let parts: Vec<String> = xs.iter().map(|&x| zl(x)).collect();
    format!("[{}]", parts.join(", "))
}

/// Renders the Zed call `name(args...)`.
fn call(name: &str, args: &[String]) -> String {
    format!("{name}({})", args.join(", "))
}

fn i128s<T: Into<i128> + Copy>(xs: &[T]) -> Vec<i128> {
    xs.iter().map(|&x| x.into()).collect()
}

fn varint_case(u: u64, s: i64) -> Res<Case> {
    let mut ub = Vec::new();
    let ulen = encode_uleb128(u, &mut ub);
    let udec = decode_uleb128(&mut BinCursor::new(&ub)).map_or(-1, i128::from);
    let mut sb = Vec::new();
    let slen = encode_sleb128(s, &mut sb);
    let sdec = decode_sleb128(&mut BinCursor::new(&sb)).map_or(-1, i128::from);
    let mut w = vec![i128::from(zigzag_encode(s)), ulen as i128];
    w.extend(i128s(&ub));
    w.extend([udec, slen as i128]);
    w.extend(i128s(&sb));
    w.push(sdec);
    Ok(case(format!("probe_varint({u}, {})", zl(s)), w))
}

fn backoff_case(a: u64, b: u64, c: u64, n: u32) -> Case {
    let mut w = Vec::new();
    for i in 0..n {
        for sched in [
            BackoffSchedule::Constant { delay_ns: a },
            BackoffSchedule::Linear {
                base_ns: a,
                step_ns: b,
                max_ns: c,
            },
            BackoffSchedule::Exponential {
                base_ns: a,
                max_ns: c,
            },
            BackoffSchedule::DeterministicJitter {
                base_ns: a,
                max_ns: c,
                seed: b,
            },
        ] {
            w.push(i128::from(sched.delay_for_attempt(i)));
        }
    }
    case(format!("probe_backoff({a}, {b}, {c}, {n})"), w)
}

fn breaker_case(th: u32, dur: u64, script: &[(i64, u64)]) -> Case {
    let ops: Vec<i64> = script.iter().map(|p| p.0).collect();
    let ts: Vec<i64> = script.iter().map(|p| p.1 as i64).collect();
    let expr = call(
        "probe_breaker",
        &[th.to_string(), dur.to_string(), zlist(&ops), zlist(&ts)],
    );
    let Ok(mut cb) = CircuitBreaker::new(th, dur) else {
        return case(expr, vec![-9]);
    };
    let mut w = Vec::new();
    for &(op, t) in script {
        w.push(match op {
            0 => match cb.allow_request(t) {
                Ok(()) => 0,
                Err(PolicyError::BreakerOpen { retry_after_ns }) => {
                    1_000_000 + i128::from(retry_after_ns)
                }
                Err(_) => -2,
            },
            1 => {
                cb.record_failure(t);
                1
            }
            _ => {
                cb.record_success();
                2
            }
        });
    }
    case(expr, w)
}

fn fuel_case(ids: &[u32], exits: &[u32]) -> Case {
    let mut st = FuelScopeStack::new();
    let mut w: Vec<i128> = ids
        .iter()
        .enumerate()
        .map(|(i, &id)| st.enter(id, 1000 + i) as i128)
        .collect();
    for &id in exits {
        st.exit(id);
    }
    w.push(st.len() as i128);
    let to64 = |xs: &[u32]| xs.iter().map(|&x| i64::from(x)).collect::<Vec<_>>();
    let expr = format!("probe_fuel({}, {})", zlist(&to64(ids)), zlist(&to64(exits)));
    case(expr, w)
}

fn stack_case(limit: u32, n: u32, m: u32) -> Case {
    let mut g = StackGuard::new(limit);
    let bad = (0..n).filter(|_| g.enter().is_err()).count();
    for _ in 0..m {
        g.leave();
    }
    let w = vec![bad as i128, g.depth().into(), g.peak().into()];
    case(format!("probe_stack({limit}, {n}, {m})"), w)
}

/// Raw BLAKE3 of `data` equals the custom-domain `Hasher` over `[0x00] ++ le64(len) ++ data`.
fn blake3_case(data: &str, seed: u64) -> Case {
    let mut framed = vec![0u8];
    framed.extend((data.len() as u64).to_le_bytes());
    let digest: [u8; 32] = Hasher::with_domain(data).finish().into();
    let mut w = i128s(&digest);
    w.push(SplitMix64::new(seed).next_u64().into());
    let head: Vec<i64> = framed.iter().map(|&b| i64::from(b)).collect();
    let body: Vec<i64> = data.bytes().map(i64::from).collect();
    let expr = format!(
        "probe_blake3({}.concat({}), {seed})",
        zlist(&head),
        zlist(&body)
    );
    case(expr, w)
}

fn word_case(a: i64, b: i64) -> Case {
    let (wa, wb) = (Word::int(a), Word::int(b));
    let mut w = Vec::new();
    for r in [
        wa.add_i64(wb),
        wa.sub_i64(wb),
        wa.mul_i64(wb),
        wa.div_i64(wb),
        wa.neg_i64(),
    ] {
        w.extend([i128::from(r.tag()), i128::from(r.payload())]);
    }
    case(format!("probe_word_arith({}, {})", zl(a), zl(b)), w)
}

/// Masks, limit strings, and the breaker script, as `|`-separated and `a:b` text tables.
/// `U+200B` is not `White_Space`, so `str::trim` keeps it and the parse fails.
const MASKS: &str = concat!(
    "0x1F| 42 |0XFFFFFFFFFFFFFFFF|18446744073709551616|abc||0x|+5|0x+1f|007|+|-5|++5|0x+",
    "|\u{a0}0x1f\u{3000}|\u{85}+7\u{2029}|\u{200b}5|\x0c9\x0b"
);
const LIMITS: &str = concat!(
    "10ms| 7s |3m|2h|5us|9ns|512KiB|64MB|1GiB|12B|abc||18446744073709551615h|1.5s|+5s|10",
    "|4MiB|3KB|2GB|\u{a0}10ms\u{3000}|\x0c5s|5 \u{2003}ms|\u{205f}64\u{1680}KiB|\u{200b}5s"
);
const SCRIPT: &str = "0:0 1:1 0:2 1:3 0:50 0:103 1:104 0:105 0:204 2:0 0:205 1:206 1:207 0:208";

fn scalar_cases() -> Res<Vec<Case>> {
    let split = (0..70).map(|n| canonical_tree_split(n) as i128).collect();
    let mut cs = vec![case("probe_tree_split(70)".to_owned(), split)];
    let us = [0u64, 127, 128, 300, 1 << 35, u64::MAX];
    let ss = [0i64, -64, 64, -300, i64::MAX, i64::MIN];
    for (u, s) in us.into_iter().zip(ss) {
        cs.push(varint_case(u, s)?);
    }
    let (mut mask_e, mut mask_w) = (Vec::new(), Vec::new());
    for m in MASKS.split('|') {
        mask_e.push(format!("probe_mask({})", zs(m)));
        mask_w.push(parse_feature_mask_str(m).map_or(-1, i128::from));
    }
    cs.push(case(format!("[{}]", mask_e.join(", ")), mask_w));
    let hosts = [0b1011, 0, u64::MAX, 6];
    let tier_reqs: [&[u64]; 4] = [&[1, 3, 128], &[1, 2], &[7, 8, 9], &[]];
    for (host, reqs) in hosts.into_iter().zip(tier_reqs) {
        let r: Vec<i64> = reqs.iter().map(|&x| x as i64).collect();
        let want = vec![select_tier_index(host, reqs) as i128];
        cs.push(case(format!("[probe_tier({host}, {})]", zlist(&r)), want));
    }
    for t in LIMITS.split('|') {
        let n = MainLimits::nanos_from_text(t).map_or(-1, i128::from);
        let b = MainLimits::bytes_from_text(t).map_or(-1, |v| v as i128);
        let expr = format!("(n, b) = probe_limits({});\n  [n, b]", zs(t));
        cs.push(case(expr, vec![n, b]));
    }
    for (a, b, c, n) in [(100, 50, 1000, 12), (1, 7, u64::MAX, 70), (0, 0, 0, 3)] {
        cs.push(backoff_case(a, b, c, n));
    }
    let script: Vec<(i64, u64)> = SCRIPT
        .split(' ')
        .filter_map(|p| p.split_once(':'))
        .map(|(o, t)| (o.parse().unwrap_or(-1), t.parse().unwrap_or(0)))
        .collect();
    for (th, dur) in [(2, 100), (1, 1), (0, 5)] {
        cs.push(breaker_case(th, dur, &script));
    }
    cs.push(fuel_case(&[1, 2, 1, 3, 2, 7], &[2, 1, 9]));
    let ids: Vec<u32> = (1..=12).chain([3]).collect();
    cs.push(fuel_case(&ids, &[12, 3, 1, 5]));
    for (l, n, m) in [(5, 8, 3), (0, 2, 5), (3, 3, 1)] {
        cs.push(stack_case(l, n, m));
    }
    let long = "abcdefghijklmnopqrstuvwxyz".repeat(43)[..1100].to_owned();
    for (data, seed) in [("abc", 0), ("", 42), (long.as_str(), u64::MAX)] {
        cs.push(blake3_case(data, seed));
    }
    let wa = [7, -7, 5, i64::MAX, i64::MIN, -(1 << 40)];
    let wb = [3, 2, 0, 1, -1, 1 << 30];
    cs.extend(wa.into_iter().zip(wb).map(|(a, b)| word_case(a, b)));
    Ok(cs)
}

fn owned_ints(xs: &[i64]) -> Vec<OwnedWord> {
    xs.iter().map(|&x| OwnedWord::int(x)).collect()
}

/// Runs built-in collection operations through the safe JIT API backed by the Rust runtime.
fn native_items(body: &str) -> Res<Vec<i128>> {
    let src = format!("observe() -> [int] {{ {body} }}\nmain() -> int = 0;");
    let h = JitHarness::from_linked("native_collections", &src)?;
    let result = h.call0("observe")?;
    expect_items(&result)?.iter().map(expect_int).collect()
}

fn pmap_case(ks: &[i64], vs: &[i64], ins: &[i64], rem: &[i64]) -> Res<Case> {
    let mut steps = String::from("m0: Map(int,int) = Map();\n");
    let mut idx = 0;
    for (&k, &v) in ks.iter().zip(vs) {
        steps.push_str(&format!("m{} = m{idx}.set({k},{v});\n", idx + 1));
        idx += 1;
    }
    let initial = idx;
    for &k in ins {
        steps.push_str(&format!("m{} = m{idx}.set({k},{});\n", idx + 1, k * 10));
        idx += 1;
    }
    for &k in rem {
        steps.push_str(&format!("m{} = m{idx}.remove({k});\n", idx + 1));
        idx += 1;
    }
    let flat = |i| {
        format!(
            "loop j {{ initial .out: [int] = []; while j < m{i}.len; keys=m{i}.keys; k=keys[j] else #outOfBounds -> 0; out' = out.push(k).push(m{i}[k] else #notFound -> -777); }}.out"
        )
    };
    steps.push_str(&format!(
        "a={}; b={}; a.push(-1).concat(b).push(-2).push(0)",
        flat(initial),
        flat(idx)
    ));
    Ok(case(
        call(
            "probe_pmap",
            &[zlist(ks), zlist(vs), zlist(ins), zlist(rem)],
        ),
        native_items(&steps)?,
    ))
}

fn pset_case(a: &[i64], b: &[i64]) -> Res<Case> {
    let set = |xs: &[i64]| {
        format!(
            "Set({})",
            xs.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",")
        )
    };
    let body=format!("a: Set(int)={}; b: Set(int)={}; u=a.union(b); i=a.inter(b); d=a.diff(b);
        (for x in a {{x}}).push(-1).concat(for x in u {{x}}).push(-1).concat(for x in i {{x}}).push(-1)
        .concat(for x in d {{x}}).push(-1).push(0)",set(a),set(b));
    Ok(case(
        format!("probe_pset({}, {})", zlist(a), zlist(b)),
        native_items(&body)?,
    ))
}

fn pvec_case(n: i64, pushes: &[i64], sets: &[(i64, i64)], pops: usize) -> Res<Case> {
    let set_e = sets
        .iter()
        .map(|(i, v)| format!("({i},{v})"))
        .collect::<Vec<_>>()
        .join(",");
    let expr = format!("probe_pvec({n},{},[{set_e}],{pops})", zlist(pushes));
    let mut steps = format!("v0: [int] = for i in 0..<{n} {{i}};\n");
    let mut idx = 0;
    for &v in pushes {
        steps.push_str(&format!("v{}: [int] = v{idx}.push({v});\n", idx + 1));
        idx += 1;
    }
    for &(i, v) in sets {
        steps.push_str(&format!(
            "v{}: [int] = v{idx}.set({i},{v}) else #outOfBounds -> [];\n",
            idx + 1
        ));
        idx += 1;
    }
    steps.push_str(&format!(
        "s=loop j {{ initial .v: [int]=v{idx}; initial .out: [int]=[];
      while j < {pops}; (rest,x) = v.pop() else #empty -> (v,-555); v'=rest; out'=out.push(x);
      }}; s.v.push(-1).concat(s.out).push(-1).push(0)"
    ));
    Ok(case(expr, native_items(&steps)?))
}

fn rope_case(a: &str, b: &str, s: usize, e: usize) -> Res<Case> {
    let text = format!("{a}{b}");
    let mut heap = RtHeap::new();
    let r = heap.alloc_rope_str_owned(&text)?;
    assert_eq!(heap.inspect_rope_to_string(r.as_ref(&heap)?)?, text);
    heap.release(r).map_err(|e| format!("{e:?}"))?;
    let slice: String = text.chars().skip(s).take(e - s).collect();
    let (bl, cl) = (text.len() as i128, text.chars().count() as i128);
    let mut want = vec![bl, cl, 0];
    want.extend(i128s(text.as_bytes()));
    want.push(-1);
    want.extend(i128s(slice.as_bytes()));
    Ok(case(
        format!("probe_rope_ints(probe_rope(\"{a}\", \"{b}\", {s}, {e}))"),
        want,
    ))
}

/// Interval sets: normalization, set algebra, and queries all come from the Rust `RtHeap`.
fn interval_case(a: &[(i64, i64)], b: &[(i64, i64)], xs: &[i64]) -> Res<Case> {
    let mut heap = RtHeap::new();
    let wa = heap.alloc_interval_set_owned(a)?;
    let wb = heap.alloc_interval_set_owned(b)?;
    let results = [
        heap.interval_set_union_owned(&wa, &wb)?,
        heap.interval_set_intersect_owned(&wa, &wb)?,
        heap.interval_set_diff_owned(&wa, &wb)?,
    ];
    let mut w = Vec::new();
    for r in [&wa, &wb].into_iter().chain(&results) {
        for iv in heap.inspect_interval_set(r.as_ref(&heap)?)? {
            w.extend([i128::from(iv.lo), i128::from(iv.hi)]);
        }
        w.push(-1);
    }
    w.push(heap.interval_set_count_ref(wa.as_ref(&heap)?)?.into());
    w.push(heap.interval_set_total_len_ref(wa.as_ref(&heap)?)? as i128);
    for &x in xs {
        w.push(i128::from(
            heap.interval_set_contains_ref(wa.as_ref(&heap)?, x)?,
        ));
    }
    w.push(0);
    for word in results.into_iter().chain([wa, wb]) {
        heap.release(word).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(heap.live_objects(), 0);
    let flat = |ps: &[(i64, i64)]| ps.iter().flat_map(|&(l, h)| [l, h]).collect::<Vec<_>>();
    let expr = call(
        "probe_intervals",
        &[zlist(&flat(a)), zlist(&flat(b)), zlist(xs)],
    );
    Ok(case(expr, w))
}

/// Pairwise canonical comparison of ints, ropes, byte strings, and tuples via the Rust `RtHeap`.
fn cmp_case(vals: &[(i64, i64, &str, &[i64])]) -> Res<Case> {
    let mut heap = RtHeap::new();
    let mut ws = Vec::new();
    for &(kind, n, text, blob) in vals {
        ws.push(match kind {
            0 => OwnedWord::int(n),
            1 => heap.alloc_rope_str_owned(text)?,
            2 => heap.alloc_bytes_owned(&blob.iter().map(|&x| x as u8).collect::<Vec<_>>())?,
            _ => {
                let items = owned_ints(blob);
                heap.alloc_tuple_owned(&items.iter().collect::<Vec<_>>())?
            }
        });
    }
    let mut w = Vec::new();
    for a in &ws {
        for b in &ws {
            w.push(
                match heap.inspect_cmp_words(a.as_ref(&heap)?, b.as_ref(&heap)?) {
                    Ok(o) => o as i128,
                    Err(_) => 9,
                },
            );
        }
    }
    for x in ws {
        heap.release(x).map_err(|e| format!("{e:?}"))?;
    }
    w.push(heap.live_objects().into());
    let kinds: Vec<i64> = vals.iter().map(|v| v.0).collect();
    let ints: Vec<i64> = vals.iter().map(|v| v.1).collect();
    let texts: Vec<String> = vals.iter().map(|v| format!("\"{}\"", v.2)).collect();
    let blobs: Vec<String> = vals.iter().map(|v| zlist(v.3)).collect();
    let expr = format!(
        "blobs: [[int]] = [{}];\n  probe_cmp({}, {}, [{}], blobs)",
        blobs.join(", "),
        zlist(&kinds),
        zlist(&ints),
        texts.join(", ")
    );
    Ok(case(expr, w))
}

fn codec_case(v: u16, s: i16) -> Case {
    let mut out = Vec::new();
    for e in [Endian::Big, Endian::Little] {
        encode_u16(v, e, &mut out);
        encode_u32(u32::from(v), e, &mut out);
        encode_u64(u64::from(v), e, &mut out);
        encode_i16(s, e, &mut out);
        encode_i64(i64::from(s), e, &mut out);
    }
    case(format!("probe_scalar_codec({v}, {s})"), i128s(&out))
}

type RB = ZBatch<i64, i64>;

fn zflat(r: Result<RB, zed_rt::ZSetError>) -> Vec<i128> {
    let Ok(b) = r else { return vec![-7] };
    let parts = b.entries().iter().flat_map(|e| [e.key, e.val, e.weight]);
    parts.map(i128::from).collect()
}

fn zset_case(a: &[i64], b: &[i64], f: i64, k: i64, v: i64) -> Case {
    let mk = |xs: &[i64]| RB::from_unsorted(xs.chunks(3).map(|t| ZEntry::new(t[0], t[1], t[2])));
    let expr = call("probe_zset", &[zlist(a), zlist(b), zl(f), zl(k), zl(v)]);
    let (za, zb) = match (mk(a), mk(b)) {
        (Err(_), _) => return case(expr, vec![-8]),
        (_, Err(_)) => return case(expr, vec![-9]),
        (Ok(x), Ok(y)) => (x, y),
    };
    let mut w = Vec::new();
    for part in [
        zflat(Ok(za.clone())),
        zflat(za.add(&zb)),
        zflat(za.sub(&zb)),
        zflat(za.negate()),
        zflat(za.scale(f)),
        zflat(Ok(za.positive_part())),
        zflat(Ok(za.distinct_batch())),
    ] {
        w.extend(part);
        w.push(-1);
    }
    w.push(za.weight_of(&k, &v).into());
    case(expr, w)
}

fn heap_cases(family: &str) -> Res<Vec<Case>> {
    let mut cs = Vec::new();
    if family == "pmap" {
        cs.extend([
            pmap_case(&[5, 1, 9, 3], &[50, 10, 90, 30], &[4, 1, 12], &[9, 100])?,
            pmap_case(&[2, 2, 1], &[1, 2, 3], &[], &[2, 1])?,
        ]);
        let many: Vec<i64> = (3..60).map(|i| (i * 37) % 101).collect();
        let drop: Vec<i64> = (0..40).map(|i| (i * 53) % 101).collect();
        cs.push(pmap_case(&[], &[], &many, &drop)?);
    }
    if family == "pset" {
        cs.push(pset_case(&[5, 1, 9, 1, 3], &[3, 4, 5, 10])?);
        cs.push(pset_case(&[], &[1, 2])?);
        let even: Vec<i64> = (0..60).step_by(2).collect();
        let tri: Vec<i64> = (15..90).step_by(3).collect();
        cs.push(pset_case(&even, &tri)?);
    }
    if family == "pvec" {
        cs.push(pvec_case(5, &[10, 11], &[(0, 99), (6, 77)], 3)?);
        let pushes: Vec<i64> = (100..140).collect();
        cs.push(pvec_case(40, &pushes, &[(0, 1), (35, 2), (79, 3)], 5)?);
        cs.push(pvec_case(0, &[], &[], 2)?);
        cs.push(pvec_case(1100, &[7], &[(1, -1), (1024, -2)], 40)?);
    }
    if family == "rope" {
        cs.push(rope_case("héllo ", "wörld😀", 2, 8)?);
        cs.push(rope_case("", "", 0, 0)?);
        let (la, lb) = ("a".repeat(300), "ß".repeat(200));
        cs.push(rope_case(&la, &lb, 250, 420)?);
    }
    if family == "intervals" {
        let ia = [(1, 5), (10, 20), (3, 7), (30, 30), (8, 9)];
        cs.push(interval_case(
            &ia,
            &[(4, 12), (25, 40)],
            &[0, 1, 7, 8, 10, 20, 21, 30, 31],
        )?);
        cs.push(interval_case(&[], &[(0, 100)], &[0, 50])?);
        let (wide, probes) = ([(-(1 << 62), 1 << 62)], [i64::MIN, 0, 1 << 62]);
        cs.push(interval_case(&wide, &[(0, 0), (5, 9)], &probes)?);
    }
    if family == "cmp" {
        // (kind, int, text, blob): 0 int, 1 rope, 2 byte string, 3 tuple of ints.
        let (none, b12, b123): (&[i64], &[i64], &[i64]) = (&[], &[1, 2], &[1, 2, 3]);
        let (t4, t40): (&[i64], &[i64]) = (&[4], &[4, 0]);
        let mut vals = vec![(0, 5, "", none), (0, -3, "", none), (1, 0, "abc", none)];
        vals.extend([(1, 0, "abd", none), (1, 0, "", none), (2, 0, "", b12)]);
        vals.extend([(2, 0, "", b123), (3, 0, "", t4)]);
        vals.extend([(3, 0, "", t40), (3, 0, "", t4)]);
        cs.push(cmp_case(&vals)?);
    }
    if family == "scalar_codec" {
        for (v, s) in [(0xBEEF, -12345), (0, -1), (65535, 32767)] {
            cs.push(codec_case(v, s));
        }
    }
    if family == "zset" {
        let za = [1, 10, 2, 1, 10, 3, 2, 5, -1, 0, 0, 0, 3, 1, 4];
        cs.push(zset_case(&za, &[1, 10, -5, 2, 5, 1, 4, 4, 4], 3, 1, 10));
        cs.push(zset_case(&[1, 1, 1, 2, 2, -2], &[1, 1, -1], 0, 2, 2));
        cs.push(zset_case(&[1, 1, i64::MAX], &[1, 1, 1], 2, 1, 1));
        cs.push(zset_case(&[1, 1, i64::MAX, 1, 1, 1], &[], 1, 1, 1));
        cs.push(zset_case(&[], &[5, 5, 5], -1, 0, 0));
    }
    Ok(cs)
}

#[test]
fn differential_varint_chunk_boundaries() -> TestRes {
    let mut cases = Vec::new();
    let inputs: &[&[u8]] = &[
        &[],
        &[7, 128, 1, 3],
        &[1, 128],
        &[128, 0],
        &[255; 10],
        &[255, 255, 255, 255, 255, 255, 255, 255, 255, 1],
    ];
    for &bs in inputs {
        for cut in 0..=bs.len() {
            let base = if cut % 2 == 0 { 37 } else { u64::MAX };
            let mut dec = zed_rt::VarintDecoder::with_base_offset(base);
            let mut out = Vec::new();
            let mut want = Vec::new();
            for r in [
                dec.push_chunk(&bs[..cut], &mut out),
                dec.push_chunk(&bs[cut..], &mut out),
                dec.finish(),
                dec.finish(),
            ] {
                if let Err(err) = r {
                    want.extend(i128s(err.to_string().as_bytes()));
                }
                want.push(-1);
            }
            for (at, v) in out {
                want.extend([i128::from(at), i128::from(v)]);
            }
            let cursor = BinCursor::with_base_offset(bs, base);
            for r in [
                decode_uleb128(&mut cursor.clone()).map(i128::from),
                decode_sleb128(&mut cursor.clone()).map(i128::from),
            ] {
                match r {
                    Ok(v) => want.push(v),
                    Err(err) => {
                        want.extend(i128s(err.to_string().as_bytes()));
                        want.push(-1);
                    }
                }
            }
            cases.push(case(
                format!("probe_varint_stream({bs:?}, {cut}, {base})"),
                want,
            ));
        }
    }
    run_jit_cases("varint_stream", &header(&cases), &cases)
}

macro_rules! probe_tests {
    ($cases:ident; $($name:ident => $probe:literal),+ $(,)?) => {$(
        #[test]
        fn $name() -> TestRes {
            let cases = $cases()?.into_iter().filter(|c| c.expr.contains($probe)).collect::<Vec<_>>();
            four_way(stringify!($name), &cases)
        }
    )+};
}
probe_tests! { scalar_cases;
    four_way_tree_split => "probe_tree_split(",
    four_way_varint => "probe_varint(",
    four_way_mask => "probe_mask(",
    four_way_tier => "probe_tier(",
    four_way_limits => "probe_limits(",
    four_way_backoff => "probe_backoff(",
    four_way_breaker => "probe_breaker(",
    four_way_fuel => "probe_fuel(",
    four_way_stack => "probe_stack(",
    four_way_blake3 => "probe_blake3(",
    four_way_word_arith => "probe_word_arith(",
}

macro_rules! collection_tests {
    ($runner:ident; $($name:ident => $family:literal),+) => {$(
        #[test]
        fn $name() -> TestRes {
            let cases=heap_cases($family)?;
            $runner(stringify!($name),&cases)
        }
    )+};
}
fn differential(tag: &str, cases: &[Case]) -> TestRes {
    run_jit_cases(tag, &header(cases), cases)
}
collection_tests!(four_way; four_way_rope=>"rope",four_way_intervals=>"intervals",
    four_way_scalar_codec=>"scalar_codec",four_way_zset=>"zset");
collection_tests!(differential; edit_pvec=>"pvec",edit_pmap=>"pmap",edit_pset=>"pset",compare_heap_words=>"cmp");

#[test]
fn four_way_map_insert() -> TestRes {
    let expected = native_items("m=Map((3,3)).set(3,7); m.keys.concat(m.values).push(0)")?;
    four_way(
        "map_insert",
        &[case("probe_map_insert(3)".into(), expected)],
    )
}

#[test]
fn four_way_map_remove() -> TestRes {
    let expected =
        native_items("m=Map((1,7)); v=m[1] else #notFound -> -1; n=m.remove(1); [v,n.len]")?;
    four_way(
        "map_remove",
        &[case("probe_map_remove(1)".into(), expected)],
    )
}

#[test]
fn four_way_vec_read() -> TestRes {
    let mut heap = RtHeap::new();
    let mut cases = Vec::new();
    for n in [0, 1, 33, 65] {
        let vals = owned_ints(&(0..n).collect::<Vec<_>>());
        let v = heap.alloc_pvec_owned(&vals.iter().collect::<Vec<_>>())?;
        let mut expected: Vec<i128> = heap
            .inspect_pvec_items(v.as_ref(&heap)?)?
            .iter()
            .map(|r| r.as_int().map(i128::from).ok_or("invalid vector element"))
            .collect::<Result<_, _>>()?;
        heap.release(v).map_err(|e| format!("{e:?}"))?;
        expected.push(heap.live_objects().into());
        cases.push(case(format!("probe_vec_read({n})"), expected));
    }
    four_way("vec_read", &cases)
}

#[test]
fn four_way_set_read() -> TestRes {
    let mut heap = RtHeap::new();
    let vals = owned_ints(&[7, 3, 1, 3]);
    let s = heap.alloc_pset_owned(&vals.iter().collect::<Vec<_>>())?;
    let mut expected: Vec<i128> = heap
        .inspect_pset_items(s.as_ref(&heap)?)?
        .iter()
        .map(|r| r.as_int().map(i128::from).ok_or("invalid set element"))
        .collect::<Result<_, _>>()?;
    heap.release(s).map_err(|e| format!("{e:?}"))?;
    expected.push(heap.live_objects().into());
    four_way(
        "set_read",
        &[case("probe_set_read(1,3,7)".into(), expected)],
    )
}

#[test]
fn four_way_cmp_words() -> TestRes {
    let heap = RtHeap::new();
    let mut cases = Vec::new();
    for (a, b) in [(-7, 1), (1, 1), (7, 1)] {
        let (wa, wb) = (OwnedWord::int(a), OwnedWord::int(b));
        let ord = heap.inspect_cmp_words(wa.as_ref(&heap)?, wb.as_ref(&heap)?)?;
        cases.push(case(
            format!("probe_cmp_words({a},{b})"),
            vec![i128::from(ord as i8)],
        ));
    }
    four_way("cmp_words", &cases)
}

#[test]
fn differential_rope_text() -> TestRes {
    let mut cases = Vec::new();
    for text in [
        "",
        " abc ",
        "　é\u{2003}🙂　",
        "\u{a0}\u{1680}",
        r"中 e\u{301}",
    ] {
        let expr = format!("probe_rope_text(\"{text}\")");
        let mut expected = native_items(&format!("s=\"{text}\"; t=s.trim; t::codepoints"))?;
        expected.push(0);
        cases.push(case(expr, expected));
    }
    run_jit_cases("rope_text", &header(&cases), &cases)
}

#[test]
fn differential_rope_case_mapping() -> TestRes {
    let mut cases = Vec::new();
    for text in [
        "",
        "AΣ",
        "AΣ’A",
        "AΣ’",
        "Σ",
        "İß_ﬃ",
        "ᾷῒ",
        "a中😀ǅ",
        "ὈΔΥΣΣΕΎΣ",
        "𐐀𐐨",
    ] {
        for upper in [true, false] {
            let method = if upper { "upper" } else { "lower" };
            let mut expected = native_items(&format!(
                "s=\"{text}\"; x=s.{method}; for i in 0..<x.byte_len {{x.byte_at(i) else #outOfBounds -> -1}}"
            ))?;
            expected.push(0);
            cases.push(case(format!("probe_casing(\"{text}\",{upper})"), expected));
        }
    }
    run_jit_cases("rope_casing", &header(&cases), &cases)
}

#[test]
fn differential_rope_split() -> TestRes {
    let mut cases = Vec::new();
    for (text, sep) in [
        ("", ""),
        ("", ","),
        ("中🙂é", ""),
        (",,a,b,,,", ","),
        ("aaaaabaaaab", "aaab"),
        ("é☀é☀", "☀"),
    ] {
        let expected = native_items(&format!(
            "s=\"{text}\"; parts=s.split(\"{sep}\"); loop i {{initial .out:[int]=[];while i<parts.len;p=parts[i] else #outOfBounds -> \"\";out'=out.push(-1).concat(for j in 0..<p.byte_len {{p.byte_at(j) else #outOfBounds -> -1}});}}.out.push(0)"
        ))?;
        cases.push(case(
            format!("probe_rope_split(\"{text}\",\"{sep}\")"),
            expected,
        ));
    }
    run_jit_cases("rope_split", &header(&cases), &cases)
}
