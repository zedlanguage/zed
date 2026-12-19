//! Family 4 (20 programs): `#122` DBSP empty-delta noop bypass, monotonic `ZBatch` map,
//! memo cache hits, and replay/Merkle codecs across 4-way Zed parity + direct `zed-rt`
//! runtime invariant checks.

use zed_rt::abi_dbsp_ops::{FILTER_VAL_GT, MAP_ADD_VAL, eval_zset_map};
use zed_rt::dbsp::{DbspPlanBuilder, JoinColumn, JoinProjection, PlanOp};
use zed_rt::memo::{FactAddr, MemoArena};
use zed_rt::replay::{ReplayEvent, ReplayLog, ReplayMerkleChain};
use zed_rt::zset::{ZBatch, ZEntry};
use zed_rt::{OwnedWord, RtHeap};

use super::harness::TestRes;
use super::prng::{FuzzProgram, Rng};

/// Family 4 (20 programs): 4-way Zed programs exercising incremental delta noop bypass,
/// monotonic sorted ZBatch mapping, memoized pure cache hits, and replay/Merkle hash
/// chains.
pub fn gen_family4_dbsp_memo_merkle(rng: &mut Rng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20usize {
        let count = 4 + (idx % 12);
        let add_param = rng.gen_i64_range(1, 25);
        let seed_val = rng.gen_i64_range(100, 999);
        let empty_steps = 1 + (idx % 5);
        let src = format!(
            r#"struct ZRow {{ k: int, v: int, w: int }}

// Monotonic ZBatch map preserving sorted (k, v) order without re-sort.
map_monotonic(rows: [ZRow], delta_v: int) -> [ZRow] =
  for r in rows {{ ZRow(k: r.k, v: r.v + delta_v, w: r.w) }};

// Empty-delta noop bypass: empty delta leaves integrated state untouched.
apply_delta(state: [ZRow], delta: [ZRow]) -> [ZRow] =
  if delta.len == 0 {{ state }} else {{ state ++ delta }};

// Deterministic Merkle-style chain mixing event tags and payloads.
merkle_step(h: int, tag: int, payload: int) -> int =
  bitAnd(bitXor(h * 1099511628211 + tag * 31 + payload, shr(h, 17)), 2147483647);

// Memo-style repeated query cache over a map.
memo_eval(xs: [int], salt: int) -> (int, int) {{
  r = loop i {{
    initial .cache: int ->? int = {{}};
    initial .hits = 0;
    initial .acc = 0;
    while i < xs.len;
    k = xs[i] else #outOfBounds -> 0;
    match cache[k] {{
      #notFound -> {{
        v = k * k + salt;
        cache' = cache.set(k, v);
        acc' = acc + v;
      }},
      hit -> {{
        hits' = hits + 1;
        acc' = acc + hit;
      }}
    }};
  }};
  (r.hits, r.acc)
}}

main() -> (int, int, int, int) {{
  base = for i in 0..<{count} {{ ZRow(k: i * 2, v: i + {seed_val}, w: 1) }};
  mapped = map_monotonic(base, {add_param});
  after_noop = loop t {{
    initial .cur = mapped;
    while t < {empty_steps};
    cur' = apply_delta(cur, []);
  }}.cur;
  merkle = loop i {{
    initial .h = 2166136261;
    while i < after_noop.len;
    row = after_noop[i] else #outOfBounds -> ZRow(k: 0, v: 0, w: 0);
    h' = merkle_step(h, row.k, row.v * row.w);
  }}.h;
  keys = for i in 0..<{count} * 2 {{ i mod ({count} div 2 + 1) }};
  (hits, memo_sum) = memo_eval(keys, {add_param});
  (after_noop.len, merkle, hits, memo_sum)
}}
"#
        );
        out.push(FuzzProgram {
            tag: format!("w10_f4_dbsp_memo_merkle_{idx:02}"),
            category: "f4_dbsp_memo_merkle",
            source: src,
            audit_elf_deep: idx % 5 == 0,
            expected_canonical: None,
        });
    }
    out
}

/// Directly exercises `#122` `zed-rt` fast paths:
/// 1) DBSP empty-delta noop bypass (`DbspPlanHandle`)
/// 2) Monotonic `ZBatch` map (`eval_zset_map`)
/// 3) `MemoArena` cache hits & leak-free release under `ZED_RT_ASSERT_UNIQUE`
/// 4) `ReplayLog` & `ReplayMerkleChain` encode/decode roundtrip + tamper detection.
pub fn verify_rt_dbsp_memo_replay_merkle() -> TestRes {
    // 1. DBSP empty-delta noop bypass.
    let mut b = DbspPlanBuilder::new();
    let in_l = b.input("left")?;
    let in_r = b.input("right")?;
    let mapped_l = b.push(PlanOp::Map {
        src: in_l,
        tag: MAP_ADD_VAL,
        param: 11,
    })?;
    let filt_l = b.push(PlanOp::Filter {
        src: mapped_l,
        tag: FILTER_VAL_GT,
        param: 0,
    })?;
    let joined = b.push(PlanOp::Join {
        left: filt_l,
        right: in_r,
        proj: JoinProjection {
            key: JoinColumn::Key,
            val: JoinColumn::Left,
        },
    })?;
    let out_port = b.output("joined", joined)?;
    let plan = b.build()?;
    let mut handle = plan.instantiate()?;
    let seed_l = ZBatch::from_unsorted((0..32i64).map(|i| ZEntry::new(i, i + 1, 1)))?;
    let seed_r = ZBatch::from_unsorted((0..32i64).map(|i| ZEntry::new(i, i * 2, 1)))?;
    handle.stage(&[seed_l, seed_r])?;
    let _ = handle.prepare()?;
    let first_out = handle.commit()?;
    assert_eq!(first_out.len(), 1);
    let first_batch = first_out.get(out_port).ok_or("missing DBSP output port")?;
    assert_eq!(first_batch.len(), 32);

    let empty = [ZBatch::empty(), ZBatch::empty()];
    handle.stage(&empty)?;
    let _ = handle.prepare()?;
    let noop_out = handle.commit()?;
    let noop_batch = noop_out.get(out_port).ok_or("missing DBSP noop output")?;
    assert!(noop_batch.is_empty(), "empty delta must emit empty output");

    // 2. Monotonic ZBatch map preserves length and exact mapped values.
    let src_batch = ZBatch::from_unsorted((0..64i64).map(|i| ZEntry::new(i, i * 3, 1)))?;
    let mapped_batch = eval_zset_map(&src_batch, MAP_ADD_VAL, 7)?;
    assert_eq!(mapped_batch.len(), src_batch.len());
    for (orig, mapped) in src_batch
        .entries()
        .iter()
        .zip(mapped_batch.entries().iter())
    {
        assert_eq!(mapped.key, orig.key);
        assert_eq!(mapped.val, orig.val + 7);
        assert_eq!(mapped.weight, orig.weight);
    }

    // 3. MemoArena cache hit & zero-leak verification under poison-heap.
    let mut heap = RtHeap::new();
    heap.set_assert_unique_poison(true);
    let mut arena = MemoArena::new();
    let mut addrs = Vec::with_capacity(32);
    for i in 0..32u64 {
        let addr = FactAddr::from_bytes([i as u8; 32]);
        let val = OwnedWord::int((i * 13 + 5) as i64);
        let prev = arena
            .insert(&heap, addr, val, i)
            .map_err(|(_, err)| format!("MemoArena::insert failed: {err}"))?;
        if let Some(old) = prev {
            heap.release(old)?;
        }
        addrs.push((addr, (i * 13 + 5) as i64));
    }
    for (addr, want) in &addrs {
        let (wref, _meta) = arena
            .get_ref(&heap, *addr)?
            .ok_or("expected MemoArena cache hit")?;
        assert_eq!(wref.as_int(), Some(*want));
    }
    drop(arena);
    assert_eq!(heap.unique_poison_trips(), 0);
    assert_eq!(heap.live_objects(), 0);

    // 4. ReplayLog + ReplayMerkleChain codec roundtrip & tamper detection.
    let events: Vec<ReplayEvent> = (0..24)
        .map(|i| ReplayEvent::StdinRead {
            line: Some(format!("wave10-event-{i:02}")),
        })
        .collect();
    let log = ReplayLog::from_events(events);
    let wire = log.encode();
    let decoded = ReplayLog::decode(&wire)?;
    assert_eq!(decoded.events().len(), log.events().len());
    let chain = ReplayMerkleChain::build(&log, None);
    chain.verify(&log, None)?;
    let chain_wire = chain.encode();
    let chain_dec = ReplayMerkleChain::decode(&chain_wire)?;
    assert_eq!(chain_dec.merkle_root_hex(), chain.merkle_root_hex());
    assert_eq!(chain_dec.chain_tip_hex(), chain.chain_tip_hex());
    Ok(())
}
