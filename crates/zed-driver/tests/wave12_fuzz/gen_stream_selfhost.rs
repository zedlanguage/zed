//! Categories 7 & 8 (40 programs):
//! - Cat 7 (20): Multi-stage `.where`/`.whereMap`/`.map`/`.takeWhile`/`.any`/`.all`/`.find`/
//!   `.fold` pipelines (`stream_fuse` push-pull + short-circuit + open-range `(0..).takeWhile`).
//! - Cat 8 (20): `zed/selfhost/rt` DBSP monotonic maps, `CancelGroup`, `HeartbeatDeque`, and
//!   `WAL` pure-Zed parity (`#147`).

use std::error::Error;

use super::harness::load_selfhost_bundle;
use super::prng::{FuzzProgram, SeedRng, fmt_int_arr};

/// Category 7 (20 programs): Multi-stage `stream_fuse` pipelines & short-circuiting consumers.
pub fn generate_stream_fuse_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 5 {
            0 => gen_stream_where_wheremap_fold(rng, idx),
            1 => gen_stream_takewhile_map_any_all(rng, idx),
            2 => gen_stream_open_range_takewhile_find(rng, idx),
            3 => gen_stream_short_circuit_empty_edges(rng, idx),
            _ => gen_stream_composed_array_and_range(rng, idx),
        };
        out.push(FuzzProgram {
            tag: format!("w12_c7_stream_fuse_{idx:02}"),
            category: "cat7_stream_fuse_pipelines",
            source,
            audit_elf_deep: idx % 5 == 0,
        });
    }
    out
}

fn gen_stream_where_wheremap_fold(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(16, 48);
    let m1 = rng.range_i64(2, 5);
    let m2 = rng.range_i64(3, 7);
    format!(
        r#"main() -> int {{
  s1 = (0..<{n})
    .where(x -> (x mod {m1}) == 0)
    .whereMap(x -> {{
      y = x * 3 + {idx};
      if (y mod {m2}) != 0 {{ y }} else {{ #none }}
    }})
    .map(v -> v * 2 + 1)
    .fold(0, (acc, v) -> (acc + v) mod 1000003);
  s1
}}
"#
    )
}

fn gen_stream_takewhile_map_any_all(rng: &mut SeedRng, idx: usize) -> String {
    let len = rng.range_usize(8, 16);
    let arr = fmt_int_arr(&rng.int_vec(len, 1, 30));
    let cap = rng.range_i64(10, 26);
    format!(
        r#"main() -> int {{
  xs = {arr};
  tw = xs.takeWhile(x -> x < {cap});
  a1 = if tw.any(x -> (x mod 2) == 0) then 10 else 0;
  a2 = if tw.all(x -> x < {cap}) then 20 else 0;
  f = xs.where(x -> x >= 3).map(x -> x * 2).find(x -> x > {cap}) else #none -> -1;
  tw.sum + a1 + a2 + f + {idx}
}}
"#
    )
}

fn gen_stream_open_range_takewhile_find(rng: &mut SeedRng, idx: usize) -> String {
    let limit = rng.range_i64(8, 28);
    let target = rng.range_i64(4, limit);
    format!(
        r#"main() -> int {{
  tw = (0..).takeWhile(v -> v < {limit});
  hit = tw.where(v -> (v mod 2) == 0).find(v -> v >= {target}) else #none -> -1;
  s = tw.map(v -> v * v).fold(0, (a, b) -> a + b);
  hit + s + tw.len + {idx}
}}
"#
    )
}

fn gen_stream_short_circuit_empty_edges(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(6, 20);
    format!(
        r#"main() -> int {{
  emp: [int] = [];
  e_any = if emp.any(x -> x > 0) then 1 else 0;
  e_all = if emp.all(x -> x > 0) then 2 else 0;
  e_find = emp.find(x -> x > 0) else #none -> 3;
  sc_any = if (0..<{n}).where(x -> x > 1).any(x -> x == 3) then 10 else 0;
  sc_all = if (0..<{n}).map(x -> x + 1).all(x -> x < 4) then 20 else 0;
  e_any + e_all + e_find + sc_any + sc_all + {idx}
}}
"#
    )
}

fn gen_stream_composed_array_and_range(rng: &mut SeedRng, idx: usize) -> String {
    let n = rng.range_usize(12, 32);
    let cut = (n as i64) / 2 + 2;
    format!(
        r#"main() -> int {{
  xs = (0..<{n})
    .takeWhile(x -> x < {cut})
    .where(x -> (x mod 3) != 1)
    .map(x -> x * 4 + 1);
  s = xs.whereMap(v -> if v > 5 {{ v - 2 }} else {{ #none }}).fold(0, (a, x) -> a + x);
  ok = if xs.any(v -> v == 1) && xs.all(v -> v > 0) then 1 else 0;
  s + xs.len + ok + {idx}
}}
"#
    )
}

/// Category 8 (20 programs): `zed/selfhost/rt` DBSP, `CancelGroup`, `HeartbeatDeque`, and `WAL` parity (`#147`).
pub fn generate_selfhost_rt_programs(
    rng: &mut SeedRng,
) -> Result<Vec<FuzzProgram>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let source = match idx % 4 {
            0 => gen_selfhost_cancel_group(rng, idx)?,
            1 => gen_selfhost_heartbeat_deque(rng, idx)?,
            2 => gen_selfhost_wal_roundtrip(rng, idx)?,
            _ => gen_selfhost_dbsp_zbatch(rng, idx)?,
        };
        out.push(FuzzProgram {
            tag: format!("w12_c8_selfhost_rt_{idx:02}"),
            category: "cat8_selfhost_rt_dbsp_cancel_deque_wal",
            source,
            audit_elf_deep: idx % 4 == 0,
        });
    }
    Ok(out)
}

fn gen_selfhost_cancel_group(rng: &mut SeedRng, idx: usize) -> Result<String, Box<dyn Error>> {
    let lanes = rng.range_usize(3, 8);
    let cancel_lane = idx % lanes;
    let fail_at = (idx % 5) + 1;
    let driver = format!(
        r#"main() -> int {{
  g0 = cancel_group_new({lanes});
  g1 = cancel_group_cancel_lane(g0, {cancel_lane});
  g2 = cancel_group_cancel_lane(g1, 99);
  (g3, dis) = cancel_group_disarm_hook(g2, 1);
  g4 = cancel_group_cancel(g3);
  g5 = cancel_group_cancel(g4);
  a = if (g1.lane_cancelled[{cancel_lane}] else #outOfBounds -> false) then 1 else 0;
  b = if g5.root_cancelled && !dis then 2 else 0;
  c = match eval_par_bool_serial(#parAnd, 12, false, i -> #parBoolVal(i != {fail_at})) {{
    #parBoolOk(false) -> 4,
    _ -> 0,
  }};
  d = match eval_par_bool_serial(#parOr, 12, false, i -> #parBoolVal(i == {fail_at})) {{
    #parBoolOk(true) -> 8,
    _ -> 0,
  }};
  e = match eval_par_bool_serial(
    #parOr,
    8,
    false,
    i -> if i == 2 {{ #parBoolFail(77 + {idx}) }} else {{ #parBoolVal(false) }},
  ) {{
    #parBoolFailed(code) -> code,
    _ -> 0,
  }};
  a + b + c + d + e + g2.lane_cancelled.len
}}
"#
    );
    load_selfhost_bundle(&["rt/test_clock.zed", "rt/cancel_group.zed"], &driver)
}

fn gen_selfhost_heartbeat_deque(rng: &mut SeedRng, idx: usize) -> Result<String, Box<dyn Error>> {
    let pushes = rng.range_usize(6, 18);
    let driver = format!(
        r#"main() -> int {{
  match raw_work_deque_new(4, 64) {{
    #dequeErr(_) -> -1,
    dq0 -> {{
      p = loop i {{
        initial .d = dq0;
        initial .ok = true;
        while i < {pushes} && ok;
        match raw_work_deque_push(d, (i + 1) * 10 + {idx}) {{
          #dequeErr(_) -> {{ ok' = false; }},
          nd -> {{ d' = nd; }},
        }};
      }};
      if !p.ok {{ -2 }} else {{
        (d1, st) = raw_work_deque_steal(p.d);
        (d2, pp) = raw_work_deque_pop(d1);
        sv = match st {{ #success(v) -> v, _ -> -10 }};
        pv = match pp {{ #none -> -20, v -> v }};
        sv + pv + (d2.bottom - d2.top)
      }}
    }},
  }}
}}
"#
    );
    load_selfhost_bundle(&["ds/id.zed", "rt/heartbeat_deque.zed"], &driver)
}

fn gen_selfhost_wal_roundtrip(rng: &mut SeedRng, idx: usize) -> Result<String, Box<dyn Error>> {
    let v1 = rng.range_i64(1, 200);
    let v2 = rng.range_i64(1, 200);
    let driver = format!(
        r#"main() -> int {{
  sh = loop i {{
    initial .out: [int] = [];
    while i < 32;
    out' = out.push((i + {idx} + 1) mod 255);
  }}.out;
  ops: [WalEntryOp] = [
    #walPut([1, 2], [{v1}, 8]),
    #walPut([3, 4], [{v2}, 6]),
    #walDelete([1, 2]),
  ];
  match encode_wal_header(1, 0, sh) {{
    (hb, hh) -> match encode_wal_frame(1, 1, hh, ops) {{
      (fb, _fh) -> {{
        wal = loop i {{
          initial .out = hb;
          while i < fb.len;
          out' = out.push(fb[i] else #outOfBounds -> 0);
        }}.out;
        match decode_wal(wal, false) {{
          (dec is WalReplayDecoded) ->
            dec.frames.len * 100 + replay_wal_to_live_rows(dec.frames).len * 10 + hb.len,
          _ -> -3,
        }}
      }},
      _ -> -2,
    }},
    _ -> -1,
  }}
}}
"#
    );
    load_selfhost_bundle(
        &[
            "hash/blake3_compress.zed",
            "hash/blake3.zed",
            "rt/word_atoms.zed",
            "rt/memo/framing.zed",
            "rt/persist_store.zed",
        ],
        &driver,
    )
}

fn gen_selfhost_dbsp_zbatch(rng: &mut SeedRng, idx: usize) -> Result<String, Box<dyn Error>> {
    let k1 = rng.range_i64(1, 10);
    let k2 = k1 + rng.range_i64(1, 10);
    let k3 = k2 + rng.range_i64(1, 10);
    let driver = format!(
        r#"struct CanonF64 {{ bits: int }}
local canon_f64_total_order_key(x: CanonF64) -> int =
  if shr(x.bits, 63) != 0 then bitXor(bitXor(x.bits, -1), shl(1, 63))
  else bitXor(x.bits, shl(1, 63));

main() -> int {{
  b1 = zbatch_from_unsorted([
    ZEntry(key: word_int({k2}), val: word_int(20 + {idx}), weight: 1),
    ZEntry(key: word_int({k1}), val: word_int(10), weight: 1),
    ZEntry(key: word_int({k3}), val: word_int(30), weight: 2),
  ]) else _ -> zbatch_empty();
  b2 = zbatch_from_unsorted([
    ZEntry(key: word_int({k2}), val: word_int(20 + {idx}), weight: 1),
    ZEntry(key: word_int({k1}), val: word_int(10), weight: -1),
  ]) else _ -> zbatch_empty();
  added = zbatch_add(b1, b2) else _ -> zbatch_empty();
  subbed = zbatch_sub(added, b2) else _ -> zbatch_empty();
  neg = zbatch_negate(b1) else _ -> zbatch_empty();
  added.entries.len * 100 + subbed.entries.len * 10 + neg.entries.len
}}
"#
    );
    load_selfhost_bundle(
        &[
            "rt/word_atoms.zed",
            "rt/word_f64.zed",
            "rt/heap_tags.zed",
            "rt/word.zed",
            "rt/pam_types.zed",
            "rt/zset_types.zed",
            "rt/zset_order.zed",
            "rt/zset.zed",
            "rt/zset_ops.zed",
        ],
        &driver,
    )
}
