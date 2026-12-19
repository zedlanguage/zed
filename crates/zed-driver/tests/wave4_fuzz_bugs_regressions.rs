//! Minimized permanent regression tests for all real compiler, verifier,
//! kernel, and runtime bugs discovered by the Wave 4 SMT & differential
//! fuzzing campaign (`#190`), per `docs/TODO.md §9.6`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, MiddleEndLevel, OracleConfig, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, want, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{tag}: pre-PE JIT mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: AOT ELF mismatch");
    Ok(())
}

/// Bug #1 (`const_map_lower.rs`): dead `PrimOp::MapInverse` eliminated without
/// pruning `module.remaps` caused `contify_scc` ZIR validation failure.
#[test]
fn reg_bug1_const_map_lower_prunes_dead_map_inverse_remap() -> TestRes {
    assert_4way(
        "reg_bug1_bimap_inv_remap",
        r#"main() -> bool = {
  bm = { #a <-> 1, #b <-> 2 };
  bm.inv[1] == #a
};
"#,
        "bool:true",
    )
}

/// Bug #2 (`carrier_fuse/analysis.rs` + `tree_shake/demand.rs`): pruning a node
/// still referenced by `module.keypaths` caused `tree_shake` to resurrect an
/// orphan node claiming a live parent region.
#[test]
fn reg_bug2_carrier_fuse_preserves_keypath_metadata_no_orphan() -> TestRes {
    assert_4way(
        "reg_bug2_carrier_fuse_keypath_orphan",
        r#"main() -> int {
  m1 = loop i {
    initial .m: Map(int, int) = Map();
    while i < 16;
    m' = m.set(i, i * 3 + 1);
  }.m;
  m2 = loop i {
    initial .m: Map(int, int) = Map();
    while i < 16;
    m' = m.set(i + 2, i * 3 + 1);
  }.m;
  d = m1.diff(m2);
  kept = m1.where(v -> (v mod 2) == 0);
  re = kept.reindex(k -> k + 50);
  d.len + kept.len + re.len + m1.len + m2.len
}
"#,
        "int:66",
    )
}

/// Bug #3 (`zed-check/src/coll_part_win.rs`): finite `Range.takeWhile(...)`
/// was mistyped as a `Map` (`bounded_morphism`) instead of `[T]`, causing
/// `Prim::Count`/`Prim::At` mismatches against `zed-kernel` and `zed-rt`.
#[test]
fn reg_bug3_range_takewhile_where_map_array_type() -> TestRes {
    assert_4way(
        "reg_bug3_range_takewhile_array",
        r#"main() -> int {
  xs = (0..<12)
    .takeWhile(x -> x < 8)
    .where(x -> (x mod 3) != 1)
    .map(x -> x * 4 + 1);
  s = xs.whereMap(v -> if v > 5 { v - 2 } else { #none }).fold(0, (a, x) -> a + x);
  ok = if xs.any(v -> v == 1) && xs.all(v -> v > 0) then 1 else 0;
  s + xs.len + ok + 4
}
"#,
        "int:70",
    )
}

/// Bug #4 (`zed-verify/src/fuse_check/replay_vert.rs`): High-ZIR vertical
/// consumer fusion hardcoded `start_uses = 1` instead of `1 + keypath_source_uses`,
/// falsely rejecting valid `.where().map()` fusion certificates.
#[test]
fn reg_bug4_fuse_check_high_consumer_keypath_source_uses() -> TestRes {
    assert_4way(
        "reg_bug4_high_consumer_keypath_uses",
        r#"local safe_step(x: int) -> int = (1000 div (x - 3)) else #divByZero -> 5;
main() -> int {
  base = (0..<7).where(x -> (x mod 3) != 0).map(x -> x * 4 + 5);
  s1 = base.drop(2).take(4).fold(0, (acc, v) -> (acc + v) mod 1000003);
  s2 = (0..<7).takeWhile(x -> x < 5).map(x -> safe_step(x)).fold(0, (a, b) -> a + b);
  hit = (0..<7).find(x -> x >= 2 && (x mod 3) == 0) else #none -> -1;
  s1 + s2 + hit
}
"#,
        "int:-779",
    )
}

/// Bug #5 (`zed-verify/src/law_replay/incremental_commit.rs`): killing a
/// keypath-owning node in Step 0 via in-place commit left stale `use_counts`
/// on `kp.source`, causing Step 1 `DeadPruning` replay to fail.
#[test]
fn reg_bug5_incremental_law_replay_drops_keypath_before_dead_pruning() -> TestRes {
    assert_4way(
        "reg_bug5_dead_pruning_empty_keypath",
        r#"main() -> int = {
  xs: [int] = [];
  xs.where(v -> v >= 10)
    .whereMap(v -> if (v mod 2) == 0 { v * 5 + 9 } else { #none })
    .fold(0, (acc, x) -> acc + x)
};
"#,
        "int:0",
    )
}

/// Bug #7 (`zed-check/src/order/check_slice.rs`): `Range.take(n)` / `Range.drop(n)`
/// were mistyped as `[T]` instead of `Range`, causing downstream `.flatMap`/`.len`
/// to emit `ArrayGet`/`ArrayLen` on a runtime `Range` object.
#[test]
fn reg_bug7_range_take_drop_preserves_range_type_for_flatmap() -> TestRes {
    assert_4way(
        "reg_bug7_range_take_drop_flatmap",
        r#"main() -> int {
  base = (0..<29).where(x -> (x mod 2) != 0).map(x -> x * 6 + 12);
  fm = (0..<29).take(14).flatMap(x ->
    if (x mod 2) == 0 { [] } else { [x, x + 12] });
  s1 = fm.drop(4).where(v -> v > 0).fold(0, (a, v) -> (a + v) mod 1000003);
  fnd = fm.find(v -> (v mod 2) == 1) else #none -> -9;
  s1 + fnd + base.len
}
"#,
        "int:165",
    )
}

/// Bug #8 (`zed-opt/src/theta_unpack_state.rs` + `theta_unpack_with.rs`):
/// unpacking a `Theta` record slot via a `param_val`-rooted `RecordWith` chain
/// when the updated record was also read in the loop body left `RecordWith`
/// alive with the overwritten field-0 value (`FlatI64`) as its receiver.
#[test]
fn reg_bug8_theta_unpack_rejects_escaping_record_with_chain() -> TestRes {
    assert_4way(
        "reg_bug8_theta_unpack_record_with_escape",
        r#"type Boxed = { tag: int, buf: [int] };
main() -> int {
  loop i {
    initial .st: Boxed = { .tag = 1; .buf = [2, 3, 4, 5]; };
    initial .sum = 0;
    while i < 6;
    len0 = st.buf.len;
    tag0 = st.tag;
    b1 = st.buf.push(tag0 + i);
    st1 = st with { tag = tag0 + 2, buf = b1 };
    len1 = st1.buf.len;
    tag1 = st1.tag;
    st' = st1;
    sum' = sum + (len1 - len0) * 50 + (tag1 - tag0) + (st1.buf[len0] else #outOfBounds -> 0);
  }.sum
}
"#,
        "int:363",
    )
}

/// Bug #9 (`zed-codegen/src/rt_cmp.rs`): identical-pointer `Rope` equality
/// (`s::nfc == s && s::nfd == s`) must take the `O(1)` zero-allocation fast
/// path without copying into Rust `String`s or growing `VisitedPairs`.
#[test]
fn reg_bug9_rope_identity_eq_zero_alloc() -> TestRes {
    let src = r#"
check_ascii(s: Utf8String) -> int =
  if s::nfc == s && s::nfd == s then s.len else 0;
main() -> int = check_ascii("zedpl_ascii_zero_copy_fast_path_0123456789");
"#;
    let unit = compile_source_with_mode(
        "reg_bug9_rope_eq.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(!unit.has_errors(), "compile failed");
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit.interner.get("check_ascii").ok_or("missing sym")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    rt.heap.set_assert_unique_poison(true);
    let s = rt
        .heap
        .alloc_rope_str_owned("zedpl_ascii_zero_copy_fast_path_0123456789")?;
    let before_live = rt.heap.live_objects();
    let out = jit.call_by_name_owned(sym, &mut rt, &[&s])?;
    assert_eq!(out.as_int(), Some(42));
    rt.heap.release(out)?;
    assert_eq!(rt.heap.live_objects(), before_live);
    rt.heap.release(s)?;
    assert_eq!(rt.heap.live_objects(), 0);
    assert_eq!(rt.heap.unique_poison_trips(), 0);
    Ok(())
}

/// Bug #10 (`zed-check/src/elab/block_elab/ty_cache.rs`): `TypeNode::BiMap`
/// was omitted from `enter_compound_type_node`, silently pushing zero stack
/// items and corrupting `BiMap | #none` into `ZirType::Atom(#none)`
/// (`UnboxedScalar`), leaking the heap `PMap` under `--opt off`.
#[test]
fn reg_bug10_bimap_union_none_preserves_rc_no_leak() -> TestRes {
    assert_4way(
        "reg_bug10_bimap_union_none",
        r#"maybe_bimap(ok: bool) -> ((#p | #q) <-> (15 | 20)) | #none =
  if ok then { #p <-> 15, #q <-> 20 } else #none;

probe(ok: bool) -> int = match maybe_bimap(ok) {
  #none -> 79,
  bm -> {
    v = bm[#p];
    back = bm.inv[20] else #notFound -> #p;
    v + bm[back] + bm.inv.len
  },
};

main() -> int = probe(true) + probe(false);
"#,
        "int:116",
    )
}
