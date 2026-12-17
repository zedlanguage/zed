//! Regression, UMP-6 firewall forgery negative control, 4-way differential parity,
//! and Core-0 Hardware-PMU scaling tests for the `reactor_test` (`el_next_event`)
//! Perceus `DropResidual` bitmask fix and UMP static memory plan verification firewall.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation, black_box, check_scaling,
};
use zed_driver::{
    CompileConfig, OracleConfig, RunConfig, compile_source, run_jit, verify_differential,
};
use zed_verify::{build_memory_plan_cert, verify_memory_plan_cert};
use zed_zir::plan_static_memory;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const MAX_AOT_BYTES: u64 = 1_048_576;

/// Minimal reproducer matching `libzed`'s `el_next_event` nested-record tuple
/// `(State, Inner | #empty)` where `State` spans 2 flattened ownership slots (`0..2`)
/// and `Inner | #empty` sits at flattened slot `2` (`remaining_mask = 0b100`) while
/// occupying direct runtime tuple index `1`.
const NESTED_RECORD_TUPLE_SRC: &str = r#"
struct Inner { x: int }
struct Slot { q: [Inner], tag: int }
struct State { slots: [Slot], log: [Inner] }

pop_q(xs: [Inner]) -> ([Inner], Inner | #empty, bool) {
  if xs.len == 0 { (xs, #empty, false) } else { ([], Inner(x: 9), true) }
}

step_v2(st: State) -> (State, Inner | #empty) {
  el1 = st with { log = st.log.push(Inner(x: 1)) };
  match el1.slots[0] {
    #outOfBounds -> (el1, #empty),
    slot -> {
      (q2, _popped, _resumed) = pop_q(slot.q);
      slot2 = slot with { q = q2 };
      el2 = el1 with { slots = [slot2] };
      (el2, Inner(x: 2))
    },
  }
}

main() -> int {
  s0 = State(slots: [Slot(q: [Inner(x: 10)], tag: 1)], log: []);
  (s1, _ev) = step_v2(s0);
  s1.log.len
}
"#;

/// Leading-scalar tuple `(bool, [Inner])` where field 0 (`bool`) has 0 flattened RC
/// slots and field 1 (`[Inner]`) occupies flattened bit `0` (`0b1`) at direct index `1`,
/// plus a dying multi-field record dismantled via `RecordGet`.
const SCALAR_TUPLE_AND_RECORD_SRC: &str = r#"
struct Item { v: int }
struct Pair { a: [Item], b: [Item] }

mk_scalar_tup(flag: bool) -> (bool, [Item]) {
  (flag, [Item(v: 7), Item(v: 8)])
}

mk_pair() -> Pair {
  Pair(a: [Item(v: 1), Item(v: 2)], b: [Item(v: 3)])
}

main() -> int {
  (ok, _discarded) = mk_scalar_tup(true);
  p = mk_pair();
  kept = p.a;
  if ok { kept.len } else { 0 }
}
"#;

fn build_drain_loop_src(iters: usize) -> String {
    format!(
        r#"
struct Inner {{ x: int }}
struct Slot {{ q: [Inner], tag: int }}
struct State {{ slots: [Slot], log: [Inner] }}

step_drain(st: State, k: int) -> (State, Inner | #empty) {{
  el1 = st with {{ log = st.log.push(Inner(x: k)) }};
  (el1, Inner(x: k + 1))
}}

drain(st: State, rem: int) -> State {{
  if rem <= 0 {{
    st
  }} else {{
    (s2, _ev) = step_drain(st, rem);
    drain(s2, rem - 1)
  }}
}}

main() -> int {{
  s0 = State(slots: [Slot(q: [Inner(x: 1)], tag: 1)], log: []);
  sf = drain(s0, {iters});
  sf.log.len
}}
"#
    )
}

#[test]
fn nested_record_tuple_dismantle_zero_leak_4way_parity() -> TestRes {
    let rep = verify_differential(
        "nested_record_tuple_dismantle",
        NESTED_RECORD_TUPLE_SRC,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, "int:1");
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    assert!(
        rep.aot_size_bytes < MAX_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MiB",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn leading_scalar_tuple_and_record_dismantle_zero_leak_4way_parity() -> TestRes {
    let rep = verify_differential(
        "scalar_tuple_and_record_dismantle",
        SCALAR_TUPLE_AND_RECORD_SRC,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, "int:2");
    assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
    assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    assert!(
        rep.aot_size_bytes < MAX_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MiB",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn ump6_firewall_rejects_forged_plan_on_compiled_module() -> TestRes {
    let unit = compile_source(
        "ump6_firewall_driver",
        NESTED_RECORD_TUPLE_SRC,
        CompileConfig::default(),
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let zir = &res.residual_module;
    let rc = &res.residual_rc_plan;
    let plan = plan_static_memory(zir, rc)?;
    let cert = build_memory_plan_cert(zir, &unit.interner, &plan)?;

    // Valid certificate passes UMP-6 verification.
    verify_memory_plan_cert(zir, &unit.interner, rc, &plan, &cert)
        .map_err(|e| format!("valid memory plan cert rejected: {e}"))?;

    // Negative control: tampering with plan_digest must fail closed.
    let mut tampered = cert.clone();
    tampered.plan_digest = zed_hash::Digest::from_bytes([0x5Au8; 32]);
    assert!(
        verify_memory_plan_cert(zir, &unit.interner, rc, &plan, &tampered).is_err(),
        "forged StaticMemoryPlan digest must be rejected fail-closed"
    );
    Ok(())
}

#[test]
fn pmu_nested_record_tuple_dismantle_drain_loop_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "nested_record_tuple_dismantle_drain_loop",
        32768,
        5,
        |n| {
            let src = build_drain_loop_src(n);
            compile_source("drain_loop", &src, CompileConfig::default()).expect("compile")
        },
        |unit| {
            let out = run_jit(unit, &RunConfig::default(), None).expect("jit zero-leak");
            black_box(out.canonical)
        },
    )?;
    eprintln!(
        "[reactor_rc_leak_pmu] {:?} work={:.2}x ({} -> {}) bytes={:?}",
        rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio.is_finite() && rep.work_ratio > 0.0 && rep.work_ratio < HARD_LIMIT_RATIO,
        "1x->8x scaling {:.2}x exceeded {HARD_LIMIT_RATIO:.2}x",
        rep.work_ratio
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[reactor_rc_leak_pmu] note: {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}
