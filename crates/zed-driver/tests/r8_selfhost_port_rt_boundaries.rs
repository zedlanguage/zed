//! Rust differential fixtures for the checked runtime boundaries and streaming codecs.
#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_rt_support.rs"]
pub mod support;

use std::time::Duration;
use support::{Case, Res, TestRes, case, four_way, header, run_jit_cases};
use zed_rt::{
    Base64Decoder, BinCodecError, BoundedPortQueue, DequeError, FactDomain, FactHasher,
    HeartbeatConfig, HeartbeatError, HeartbeatScheduler, HexDecoder, OverflowPolicy, PamBudget,
    PamTree, PolicyError, RtHeap, SizeOnly, decode_base64, decode_hex, encode_base64, encode_hex,
};

fn bytes(buf: &[u8]) -> Vec<i128> {
    buf.iter().copied().map(i128::from).collect()
}

fn text_case(hex: bool, raw: &[u8], cut: usize, base: u64, budget: Option<u64>) -> Case {
    let (decode, encode) = if hex {
        (decode_hex as Decode, encode_hex as Encode)
    } else {
        (decode_base64 as Decode, encode_base64 as Encode)
    };
    let heap = budget.map(RtHeap::with_memory_limit);
    let mut direct = vec![42];
    let mut want = match decode(raw, base, heap.as_ref(), &mut direct) {
        Ok(count) => {
            let mut enc = Vec::new();
            let n = encode(&direct[1..], &mut enc);
            let mut w = vec![count as i128, n as i128];
            w.extend(bytes(&direct));
            w.push(-2);
            w.extend(bytes(&enc));
            w
        }
        Err(err) => {
            assert_eq!(direct, [42]);
            let mut w = vec![-3];
            w.extend(bytes(err.to_string().as_bytes()));
            w
        }
    };
    let mut out = Vec::new();
    macro_rules! feed {
        ($decoder:expr) => {{
            let mut decoder = $decoder;
            [
                decoder.push_chunk(&raw[..cut], heap.as_ref(), &mut out),
                decoder.push_chunk(&raw[cut..], heap.as_ref(), &mut out),
                decoder.finish(),
                decoder.finish(),
            ]
        }};
    }
    let statuses = if hex {
        feed!(HexDecoder::new(base))
    } else {
        feed!(Base64Decoder::new(base))
    };
    want.push(-1);
    want.extend(bytes(&out));
    for status in statuses {
        want.push(-1);
        if let Err(err) = status {
            want.extend(bytes(err.to_string().as_bytes()));
        }
    }
    let mut dst = vec![83; cut];
    let decoded = if hex {
        zed_rt::decode_hex_into(raw, base, &mut dst)
    } else {
        zed_rt::decode_base64_into(raw, base, &mut dst)
    };
    want.push(-9);
    want.extend(bytes(&dst));
    want.push(-8);
    match decoded {
        Ok(n) => want.push(n as i128),
        Err(e) => {
            want.push(-3);
            want.extend(bytes(e.to_string().as_bytes()));
        }
    }
    let layer = if hex { "hex" } else { "base64" };
    case(
        format!(
            "probe_{layer}({raw:?}, {cut}, {base}, {})",
            budget.map_or(-1, i128::from)
        ),
        want,
    )
}
type Decode = fn(&[u8], u64, Option<&RtHeap>, &mut Vec<u8>) -> Result<usize, BinCodecError>;
type Encode = fn(&[u8], &mut Vec<u8>) -> usize;

fn stream_cases(hex: bool) -> Vec<Case> {
    let inputs: &[&[u8]] = if hex {
        &[b"", b"0123fe", b"1", b"7F", b"FF", b"af!3", b"afA"]
    } else {
        &[
            b"",
            b"YQ==",
            b"YWI=",
            b"YWJj",
            b"YWJjYQ==",
            b"QQ=A",
            b"YQ==AAAA",
            b"?AAA",
            b"A?AA",
            b"AA?A",
            b"AAA?",
            b"Zh==",
            b"Zm9=",
            b"abc",
        ]
    };
    inputs
        .iter()
        .flat_map(|raw| {
            (0..=raw.len()).map(move |cut| {
                text_case(
                    hex,
                    raw,
                    cut,
                    if cut % 2 == 0 { 19 } else { u64::MAX - 1 },
                    None,
                )
            })
        })
        .chain([text_case(hex, b"00000000", 4, 0, Some(1))])
        .collect()
}
#[test]
fn hex_chunks() -> TestRes {
    let cases = stream_cases(true);
    run_jit_cases("hex_chunks", &header(&cases), &cases)
}
#[test]
fn base64_chunks() -> TestRes {
    let cases = stream_cases(false);
    run_jit_cases("b64_chunks", &header(&cases), &cases)
}
#[test]
fn four_way_hex() -> TestRes {
    four_way(
        "hex",
        &[
            text_case(true, b"7f00", 1, u64::MAX, None),
            text_case(true, b"0A", 1, 13, None),
        ],
    )
}
#[test]
fn four_way_base64() -> TestRes {
    four_way(
        "base64",
        &[
            text_case(false, b"YWJjYQ==", 3, 17, None),
            text_case(false, b"QQ=A", 2, u64::MAX, None),
        ],
    )
}

fn duration(ns: u128) -> Res<Duration> {
    Ok(Duration::new(
        (ns / 1_000_000_000).try_into()?,
        (ns % 1_000_000_000).try_into()?,
    ))
}

#[test]
fn four_way_clock() -> TestRes {
    let max = u128::from(u64::MAX);
    let mut cases = Vec::new();
    for (interval, steps, extra) in [
        (2, vec![1, max], u64::MAX),
        (max + 1, vec![max, 1, (max + 1) * 2], 0),
        (1, vec![max * 2], 1),
    ] {
        let (_sched, c) =
            HeartbeatScheduler::new_with_clock(HeartbeatConfig::manual(1, duration(interval)?))?;
        let mut w = Vec::new();
        for &step in &steps {
            w.push(i128::from(c.advance_by(duration(step)?)));
        }
        c.pulse_n(extra);
        w.extend([
            i128::from(c.pending_credits()),
            i128::from(c.pulse_count()),
            c.mock_elapsed().as_nanos().try_into()?,
        ]);
        cases.push(case(
            format!("probe_clock({interval},{steps:?},{extra})"),
            w,
        ));
    }
    four_way("clock", &cases)
}

fn pool_case(workers: usize, initial: usize, max: usize, depth: usize) -> Res<Case> {
    let mut config = HeartbeatConfig::manual(workers, Duration::from_nanos(100));
    config.initial_deque_capacity = initial;
    config.max_deque_capacity = max;
    config.max_unfolding_depth = depth;
    let want = match HeartbeatScheduler::new(config) {
        Ok(s) => {
            s.scope(|ctx| ctx.join(|_| (), |_| ()));
            let stats = s.stats();
            vec![
                0,
                s.background_thread_count() as i128,
                stats.total_joins.into(),
                stats.inline_joins.into(),
            ]
        }
        Err(HeartbeatError::Deque(DequeError::InvalidCapacity { initial, max })) => {
            vec![2, initial as i128, max as i128]
        }
        Err(HeartbeatError::InvalidConfig { reason }) => {
            let mut w = vec![1, 0, 0];
            w.extend(bytes(reason.as_bytes()));
            w
        }
        Err(other) => return Err(other.into()),
    };
    Ok(case(
        format!("probe_pool({workers},{initial},{max},{depth})"),
        want,
    ))
}
#[test]
fn four_way_pool() -> TestRes {
    four_way(
        "pool",
        &[
            pool_case(1, 4, 4, 64)?,
            pool_case(2, 4, 8, 65536)?,
            pool_case(1, 4, 8, 65537)?,
            pool_case(1, 4, 1 << 21, 1)?,
            pool_case(1, 1, 8, 1)?,
            pool_case(0, 4, 4, 1)?,
        ],
    )
}

#[test]
fn four_way_queue() -> TestRes {
    let mut cases = Vec::new();
    for capacity in [0, 1, 3, 1_048_577, usize::MAX] {
        let want = match BoundedPortQueue::new(capacity, OverflowPolicy::DropOldest) {
            Ok(mut q) => {
                for i in 1..=5 {
                    q.push(i);
                }
                let mut w = vec![i128::from(q.dropped_count())];
                while let Some(v) = q.pop() {
                    w.push(v);
                }
                w
            }
            Err(PolicyError::InvalidConfig { detail }) => {
                let mut w = vec![-1];
                w.extend(bytes(detail.as_bytes()));
                w
            }
            Err(other) => return Err(other.into()),
        };
        cases.push(case(format!("probe_queue({capacity},[1,2,3,4,5])"), want));
    }
    four_way("queue", &cases)
}

#[test]
fn four_way_fact() -> TestRes {
    let mut cases = Vec::new();
    for standard in [false, true] {
        for input in [&[][..], &[1, 2, 255]] {
            let mut h = FactHasher::new(if standard {
                FactDomain::Value
            } else {
                FactDomain::Custom("collection")
            });
            h.write_bytes(input);
            cases.push(case(format!("probe_fact({standard},{input:?})"), {
                use std::hash::Hasher as _;
                let digest = h.finish();
                let mut chk = zed_hash::DetHasher::new();
                chk.write(digest.as_bytes());
                let mut want = bytes(digest.as_bytes());
                want.push(chk.finish().into());
                want
            }));
        }
    }
    four_way("memo_fact", &cases)
}

#[test]
fn four_way_pam() -> TestRes {
    type Tree = PamTree<i64, i64, SizeOnly>;
    let mut size_budget = PamBudget::new();
    let node = Tree::singleton_budgeted(1, 2, &mut Some(&mut size_budget))?;
    let size = size_budget.stats().live_bytes;
    drop(node);
    let mut cases = Vec::new();
    for limit in [0, size - 1, size, size + 1] {
        let mut owner = PamBudget::with_limit(limit);
        let mut other = PamBudget::new();
        let want = match Tree::singleton_budgeted(3, 4, &mut Some(&mut owner)) {
            Ok(tree) => {
                let before = owner.stats();
                let n = tree.len();
                tree.drop_budgeted(&mut other);
                let after = owner.stats();
                [
                    n,
                    before.live_nodes,
                    before.live_bytes,
                    after.live_nodes,
                    after.live_bytes,
                    after.total_frees,
                    other.stats().live_bytes,
                ]
                .into_iter()
                .map(i128::from)
                .collect()
            }
            Err(zed_rt::PamError::OutOfMemory { .. }) => vec![-1],
            Err(other) => return Err(other.into()),
        };
        cases.push(case(format!("probe_pam({size},{limit})"), want));
    }
    four_way("pam", &cases)
}

/// Constructs the Rust runtime's native PAM sequence through its safe, owned JIT calling interface.
fn native_seq(ctx: &mut zed_rt::RtContext, items: &[&zed_rt::OwnedWord]) -> Res<zed_rt::OwnedWord> {
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc};
    let mut intern = zed_intern::Interner::new();
    let atoms = zed_codegen::AtomTable::from_interner(&mut intern);
    let mut builder = ModuleBuilder::new();
    let specs = vec![ParamSpec::new(EdgeFact::typed(ZirType::Int)); items.len()];
    let span = zed_span::Span::synthetic();
    let (id, region, params) =
        builder.begin_function(intern.intern("native_seq"), &specs, true, span)?;
    builder.set_entry(id);
    let (_, value) = builder.emit_prim(
        region,
        PrimOp::SeqMake,
        &params,
        EdgeFact::typed(ZirType::Unknown),
        span,
    )?;
    builder.set_region_results(region, &[value])?;
    let m = builder.finish();
    let jit = zed_codegen::JitModule::compile(
        &m,
        &plan_module_rc(&m)?,
        zed_codegen::JitConfig {
            atoms,
            ..Default::default()
        },
    )?;
    Ok(jit.call_func_owned(id, ctx, items)?)
}

#[test]
fn four_way_nested_intervals() -> TestRes {
    let mut cases = Vec::new();
    for pam in [false, true] {
        for foreign in [false, true] {
            let mut rt = zed_rt::RtContext::default();
            let vals = [7, 2, 3, 7, 9].map(zed_rt::OwnedWord::int);
            let refs = vals.each_ref();
            let collection = if pam {
                native_seq(&mut rt, &refs)?
            } else {
                rt.heap.alloc_pvec_owned(&refs)?
            };
            let mut other = RtHeap::new();
            let marker = other.alloc_pvec_owned(&[&zed_rt::OwnedWord::int(77)])?;
            let target = if foreign { &mut other } else { &mut rt.heap };
            let w = match target.interval_set_from_words_owned(&[&collection]) {
                Ok(s) => {
                    let mut out: Vec<_> = target
                        .inspect_interval_set(s.as_ref(target)?)?
                        .iter()
                        .flat_map(|iv| [i128::from(iv.lo), i128::from(iv.hi)])
                        .collect();
                    target.release(s).map_err(|e| format!("{e:?}"))?;
                    rt.heap.release(collection).map_err(|e| format!("{e:?}"))?;
                    out.push(rt.heap.live_objects().into());
                    out
                }
                Err(zed_rt::RtError::RefCount { reason }) => {
                    rt.heap.release(collection).map_err(|e| format!("{e:?}"))?;
                    let mut out = vec![-1];
                    out.extend(bytes(reason.as_bytes()));
                    out.extend([0, 0]);
                    out
                }
                Err(e) => return Err(e.into()),
            };
            other.release(marker).map_err(|e| format!("{e:?}"))?;
            assert_eq!(other.live_objects(), 0);
            assert_eq!(rt.heap.live_objects(), 0);
            cases.push(case(
                format!("probe_nested([7,2,3,7,9],{pam},{foreign})"),
                w,
            ));
        }
    }
    four_way("nested", &cases)
}

fn policy_result(
    clock: zed_rt::ManualClock,
    result: Result<Vec<i128>, PolicyError>,
) -> Res<Vec<i128>> {
    let t = clock.reading();
    let mut w = vec![t.monotonic_ns.into(), t.wall_ns.into()];
    match result {
        Ok(v) => w.extend(v),
        Err(PolicyError::Timeout {
            deadline_ns,
            observed_ns,
        }) => w.extend([-1, i128::from(deadline_ns), i128::from(observed_ns)]),
        Err(PolicyError::Full { capacity }) => w.extend([-2, capacity as i128]),
        Err(other) => return Err(other.into()),
    }
    Ok(w)
}

#[test]
fn four_way_retry() -> TestRes {
    use zed_rt::{BackoffSchedule, CommitStrength, Deadline, PolicyClock, RetryPolicy};
    let mut cases = Vec::new();
    for (retries, limit, terminal) in [
        (0, 80, false),
        (1, 80, false),
        (3, 99, true),
        (4, 10, false),
        (2, 20, false),
        (2, 28, false),
    ] {
        let mut clock = zed_rt::ManualClock::new(10);
        let policy = RetryPolicy::new(retries, BackoffSchedule::Constant { delay_ns: 5 });
        let out = policy.execute(
            CommitStrength::Idempotent,
            &mut clock,
            Some(Deadline::at_ns(limit)),
            |n, c| {
                c.advance_ns(7);
                if terminal {
                    Err(PolicyError::Full { capacity: 3 })
                } else if n == 0 {
                    Err(PolicyError::Timeout {
                        deadline_ns: 1,
                        observed_ns: 2,
                    })
                } else {
                    Ok(9)
                }
            },
        );
        let w = policy_result(
            clock,
            out.map(|r| vec![r.value, r.attempts.into(), r.total_backoff_ns.into()]),
        )?;
        cases.push(case(
            format!("probe_retry({retries},{limit},{terminal})"),
            w,
        ));
    }
    four_way("retry", &cases)
}

#[test]
fn four_way_hedge() -> TestRes {
    use zed_rt::{CommitStrength, Deadline, HedgeLegResult, HedgePolicy, HedgeWinner};
    let mut cases = Vec::new();
    for (p, s, pf, sf, limit) in [
        (2, 1, true, false, 100),
        (2, 1, false, true, 100),
        (20, 2, false, false, 100),
        (20, 3, true, true, 100),
        (7, 4, true, true, 100),
        (20, 1, false, false, 15),
        (20, 1, false, false, 16),
        (7, 4, false, false, 100),
        (20, 3, false, true, 100),
        (20, 3, true, false, 100),
    ] {
        let mut clock = zed_rt::ManualClock::new(10);
        let out = HedgePolicy::new(5)?.execute_raced(
            CommitStrength::Idempotent,
            &mut clock,
            Some(Deadline::at_ns(limit)),
            || HedgeLegResult {
                duration_ns: p,
                outcome: if pf {
                    Err(PolicyError::Full { capacity: 1 })
                } else {
                    Ok(11)
                },
            },
            || HedgeLegResult {
                duration_ns: s,
                outcome: if sf {
                    Err(PolicyError::Full { capacity: 2 })
                } else {
                    Ok(22)
                },
            },
        );
        let w = policy_result(
            clock,
            out.map(|r| {
                vec![
                    r.value,
                    i128::from(r.winner == HedgeWinner::Secondary),
                    i128::from(r.secondary_launched),
                    i128::from(r.cancelled_loser),
                    r.elapsed_ns.into(),
                ]
            }),
        )?;
        cases.push(case(format!("probe_hedge({p},{s},{pf},{sf},{limit})"), w));
    }
    four_way("hedge", &cases)
}

fn frame_case(kind: u8, bs: &[u8], cut: usize, base: u64, budget: Option<u64>) -> Res<Case> {
    use zed_rt::codec_bin::{
        DelimitedDecoder, Endian, FixedSizeDecoder, LengthPrefixedDecoder, LengthWidth,
        decode_delimited_slice,
    };
    let mut frames = Vec::new();
    let heap = budget.map(RtHeap::with_memory_limit);
    macro_rules! feed {
        ($decoder:expr) => {{
            let mut decoder = $decoder;
            [
                decoder.push_chunk(&bs[..cut], heap.as_ref(), &mut frames),
                decoder.push_chunk(&bs[cut..], heap.as_ref(), &mut frames),
                decoder.finish(),
                decoder.finish(),
            ]
        }};
    }
    let statuses = match kind {
        0 => feed!(FixedSizeDecoder::new(3, base)?),
        1 => feed!(DelimitedDecoder::new(10, 4, base)),
        _ => feed!(LengthPrefixedDecoder::new(
            LengthWidth::W2,
            if kind == 2 {
                Endian::Little
            } else {
                Endian::Big
            },
            6,
            base
        )),
    };
    let mut w = Vec::new();
    for frame in frames {
        w.push(frame.base_offset.into());
        w.extend(bytes(&frame.payload));
        w.push(-2);
    }
    for r in statuses {
        w.push(-1);
        if let Err(e) = r {
            w.extend(bytes(e.to_string().as_bytes()));
        }
    }
    if kind == 1 {
        let mut c = zed_rt::BinCursor::with_base_offset(bs, base);
        match decode_delimited_slice(&mut c, 10, 4) {
            Ok(f) => {
                w.extend([
                    -3,
                    (bs.len() - c.remaining().len()) as i128,
                    i128::from(f.base_offset),
                ]);
                w.extend(bytes(f.bytes));
            }
            Err(e) => {
                w.push(-4);
                w.extend(bytes(e.to_string().as_bytes()));
            }
        }
    }
    Ok(case(
        format!(
            "probe_frames({kind},{bs:?},{cut},{base},{})",
            budget.map_or(-1, i128::from)
        ),
        w,
    ))
}

#[test]
fn frame_chunks() -> TestRes {
    let mut cases = Vec::new();
    for (k, bs) in [
        (0, &[1, 2, 3, 4][..]),
        (1, b"aa\nb\n"),
        (1, b"abcde!\n"),
        (1, b"abcd\n"),
        (1, b"abc"),
        (2, &[1, 0, 8, 0, 0, 3, 0, 4]),
        (2, &[7, 0]),
        (3, &[0, 2, 7, 8, 0]),
    ] {
        for cut in 0..=bs.len() {
            cases.push(frame_case(k, bs, cut, u64::MAX - 2, None)?);
        }
    }
    for k in 0..4 {
        cases.push(frame_case(k, &[0, 5, 3, 4], 2, 19, Some(1))?);
    }
    run_jit_cases("frame_chunks", &header(&cases), &cases)
}

#[test]
fn four_way_frames() -> TestRes {
    four_way(
        "frames",
        &[
            frame_case(0, b"abcdef", 2, 3, None)?,
            frame_case(1, b"12345\n", 3, 4, None)?,
            frame_case(2, &[0, 0, 2, 0, 3, 4], 3, u64::MAX, None)?,
            frame_case(3, &[0, 4, 1, 2], 1, 23, Some(3))?,
        ],
    )
}

#[test]
fn four_way_deque() -> TestRes {
    let ops = [
        0, -1, 1, 2, 3, 4, 5, 6, -1, 7, 8, 9, 10, 0, -1, 0, 0, -1, 0, -1, 0, -1,
    ];
    let mut cases = Vec::new();
    for (start, max) in [(4, 8), (4, 4), (8, 4), (3, 8), (4, 1 << 21)] {
        let mut out = Vec::new();
        match zed_rt::work_deque::<i32>(start, max) {
            Ok((worker, stealer)) => {
                for op in ops {
                    if op > 0 {
                        match worker.push(op) {
                            Ok(()) => out.push(0),
                            Err(DequeError::Full { capacity }) => {
                                out.extend([-2, capacity as i128])
                            }
                            Err(e) => return Err(e.into()),
                        }
                    } else if op == 0 {
                        out.push(worker.pop().unwrap_or(-3).into());
                    } else {
                        out.push(match stealer.steal() {
                            zed_rt::Steal::Empty => -3,
                            zed_rt::Steal::Retry => -4,
                            zed_rt::Steal::Success(x) => x.into(),
                        });
                    }
                }
            }
            Err(DequeError::InvalidCapacity { initial, max }) => {
                out.extend([-1, initial as i128, max as i128])
            }
            Err(e) => return Err(e.into()),
        }
        cases.push(case(format!("probe_deque({start},{max},{ops:?})"), out));
    }
    four_way("deque", &cases)
}

#[test]
fn differential_pam_edits_two_accounts() -> TestRes {
    let mut cases = Vec::new();
    for keys in [
        vec![],
        vec![2],
        vec![5, 3, 8, 2, 4, 7, 9, 1, 3, 5],
        (0..48).rev().collect(),
    ] {
        let mut a = PamBudget::default();
        let seed = PamTree::<i64, i64, SizeOnly>::singleton_budgeted(0, 0, &mut Some(&mut a))?;
        let node_bytes = a.stats().live_bytes;
        drop(seed);
        let mut b = PamBudget::default();
        let mut tree = PamTree::<i64, i64, SizeOnly>::new();
        for (i, &k) in keys.iter().enumerate() {
            tree = tree.insert_budgeted(k, i as i64, if i % 2 == 0 { &mut a } else { &mut b })?;
        }
        let mut want: Vec<i128> = keys
            .iter()
            .map(|k| i128::from(*tree.lookup(k).unwrap_or(&-1)))
            .collect();
        want.push(tree.len().into());
        drop(tree);
        want.extend([
            i128::from(a.stats().live_bytes),
            i128::from(b.stats().live_bytes),
        ]);
        cases.push(case(format!("probe_pam_edit({node_bytes},{keys:?})"), want));
    }
    run_jit_cases("pam_edits", &header(&cases), &cases)
}

#[test]
fn four_way_owned_intervals() -> TestRes {
    let mut cases = Vec::new();
    for op in 0..3 {
        for foreign in [false, true] {
            let mut h = RtHeap::new();
            let mut other = RtHeap::new();
            let first = h.alloc_range_owned(-8, 1, 1, true)?;
            let a = h.interval_set_from_range_owned(&first)?;
            let b = if foreign { &mut other } else { &mut h }.alloc_range_owned(0, 5, 1, false)?;
            let x = 1;
            let result = match op {
                0 => h.interval_set_union_owned(&a, &b),
                1 => h.interval_set_intersect_owned(&a, &b),
                _ => h.interval_set_diff_owned(&a, &b),
            };
            let mut want = match result {
                Ok(w) => {
                    let r = w.as_ref(&h)?;
                    let mut obs: Vec<_> = h
                        .inspect_interval_set(r)?
                        .iter()
                        .flat_map(|iv| [i128::from(iv.lo), i128::from(iv.hi)])
                        .collect();
                    obs.extend([
                        -99,
                        h.interval_set_contains_ref(r, x)?.into(),
                        h.interval_set_contains_ct_ref(r, x)?.into(),
                        h.interval_set_count_ref(r)?.into(),
                        h.interval_set_total_len_ref(r)?.try_into()?,
                    ]);
                    h.release(w).map_err(|e| format!("{e:?}"))?;
                    obs
                }
                Err(zed_rt::RtError::RefCount { reason }) => {
                    let mut obs = vec![-1];
                    obs.extend(bytes(reason.as_bytes()));
                    obs
                }
                Err(err) => return Err(err.into()),
            };
            (if foreign { &mut other } else { &mut h })
                .release(b)
                .map_err(|e| format!("{e:?}"))?;
            for w in [a, first] {
                h.release(w).map_err(|e| format!("{e:?}"))?;
            }
            assert_eq!((h.live_objects(), other.live_objects()), (0, 0));
            if !foreign {
                want.push(h.live_objects().into());
            }
            cases.push(case(
                format!("probe_interval_owned({op},{foreign},{x})"),
                want,
            ));
        }
    }
    four_way("owned_intervals", &cases)
}

#[test]
fn four_way_standard_memo_arena() -> TestRes {
    use zed_rt::{ArenaPolicy, FactAddr, MemoArena, MemoError, MemoLimits, OwnedWord};
    let key = |k| {
        let mut bytes = [0; 32];
        bytes[8] = k;
        FactAddr::from_bytes(bytes)
    };
    let mut cases = Vec::new();
    for (keys, limit) in [
        (vec![], 0),
        (vec![7, 2, 7, 1, 2], 2),
        ((1..=13).collect(), 13),
    ] {
        let mut h = RtHeap::new();
        let mut arena = MemoArena::with_config(
            MemoLimits::unbounded().with_max_entries(limit),
            ArenaPolicy::Standard,
        );
        let mut want = Vec::new();
        for (i, &k) in keys.iter().enumerate() {
            let mut digest = [0; 32];
            digest[0] = i.try_into()?;
            match arena.insert_with_digest(
                &h,
                key(k),
                OwnedWord::int(i.try_into()?),
                FactAddr::from_bytes(digest),
                i.try_into()?,
            ) {
                Ok(None) => want.push(-1),
                Ok(Some(prev)) => {
                    want.push(prev.as_ref(&h)?.as_int().ok_or("expected scalar")?.into());
                    h.release(prev).map_err(|e| format!("{e:?}"))?;
                }
                Err((v, MemoError::EntryLimitExceeded { .. })) => {
                    want.extend([
                        -12,
                        v.as_ref(&h)?
                            .as_int()
                            .ok_or("expected rejected input")?
                            .into(),
                    ]);
                    h.release(v).map_err(|e| format!("{e:?}"))?;
                }
                Err((_, err)) => return Err(err.into()),
            }
        }
        want.push(-99);
        for &k in &keys {
            match arena.get_ref(&h, key(k))? {
                None => want.push(-1),
                Some((v, m)) => want.extend([
                    v.as_int().ok_or("expected stored scalar")?.into(),
                    i128::from(m.epoch),
                    m.last_accessed_epoch.into(),
                ]),
            }
        }
        let s = arena.stats();
        let n = arena.release_all(&mut h)?;
        want.extend([
            -99,
            s.inserts.into(),
            s.capacity as i128,
            s.bytes_used as i128,
            s.resizes.into(),
            n as i128,
            arena.stats().bytes_used as i128,
            h.live_objects().into(),
        ]);
        cases.push(case(format!("probe_memo_standard({keys:?},{limit})"), want));
    }
    four_way("memo_standard", &cases)
}

#[test]
fn differential_interval_error_order() -> TestRes {
    use zed_rt::RtError;
    let mut cases = Vec::new();
    for range_first in [true, false] {
        for foreign in [true, false] {
            let mut h = RtHeap::new();
            let mut other = RtHeap::new();
            let range = h.alloc_range_owned(1, 7, 2, true)?;
            let data = h.alloc_bytes_owned(&[13; 16])?;
            let children = if range_first {
                [&range, &data]
            } else {
                [&data, &range]
            };
            let arr = h.alloc_array_owned(&children)?;
            let another = other.alloc_bytes_owned(&[1; 16])?;
            let mut args = vec![&arr];
            if foreign {
                args.push(&another);
            }
            let Err(err) = h.interval_set_from_words_owned(&args) else {
                return Err("expected invalid operand".into());
            };
            let (mut w, msg) = match err {
                RtError::InvalidRange { reason } => (vec![7, 0, 0], reason),
                RtError::RefCount { reason } => (vec![3, 0, 0], reason),
                RtError::TagMismatch { expected, actual } => {
                    (vec![2, expected as i128, actual as i128], "")
                }
                e => return Err(e.into()),
            };
            for v in [arr, data, range] {
                h.release(v).map_err(|e| format!("{e:?}"))?;
            }
            other.release(another).map_err(|e| format!("{e:?}"))?;
            w.extend(bytes(msg.as_bytes()));
            w.extend([
                i128::from(h.live_objects()),
                i128::from(other.live_objects()),
            ]);
            cases.push(case(
                format!("probe_interval_errors({range_first},{foreign})"),
                w,
            ));
        }
    }
    run_jit_cases("interval_errors", &header(&cases), &cases)
}
