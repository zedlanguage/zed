//! Ring-`R4` Round-10 (`R4-R10-W1`) end-to-end 4-way differential and
//! allocation-budget fuel regressions:
//! 1. `R4-R10-U1`: Inline fueled `ParBool` (`&&&` / `|||`) lowering inside
//!    `@fuel` workers + tripped-fuel early exit in `run_par_bool_serial_fueled`
//!    for unfueled helpers called dynamically from active `@fuel` SCCs.
//!    Covers `splice` inside `&&&`/`|||` (4 variants + 4 controls), finite and
//!    infinite `loop` inside `&&&`/`|||` (`P1`, `P2`), inter-lane and intra-lane
//!    post-trip early exit (`P4a`, `P4b`), unfueled `&&&`/`|||` helpers,
//!    `FrameCallable` closures inside fueled `&&&`, `@cryptosafe` fueled `&&&`,
//!    and failure-atom short-circuiting (`live_objects() == 0`).
//! 2. `R4-R10-U2`: Un-maskable bounded allocation-budget `#1077` kills for ALL
//!    8/8 callback-invoking collection `PrimOp`s (`SeqSliceByKey`, `SeqSort`,
//!    `SeqChunkBy`, `PrefixScan`, `Discard`, `Group`, `Reindex`, `Join3`),
//!    verifying 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//!    Post-PE JIT == stripped AOT ELF < 1 MB`), `live_objects() == 0`, AND
//!    tight `RtHeap::stats().total_allocs` bounds proving `burn_alloc(128)`
//!    never executes post-trip.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    run_jit, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_stage::PublishedEndingVerdict;
use zed_zir::{NodeKind, PrimOp};

type TestRes = Result<(), Box<dyn Error>>;

const BURN_ALLOC_HELPER: &str = r#"
burn_alloc(k: int) -> int = {
    local res = loop i {
        while i < k;
        initial xs = [[0, 1]];
        xs' = xs ++ [[i, i + 1]];
    };
    res.xs.len
};
"#;

fn assert_4way(tag: &str, src: &str, want: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE JIT vs AOT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: unexpected canonical value");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source(tag, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag}: unexpected compile errors: {:?}",
        unit.diagnostics.as_slice()
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: RC leak detected");
    Ok(unit)
}

fn extract_fuel_limits(unit: &CompiledUnit) -> Result<FuelLimits, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let mut limits = FuelLimits::new();
    for (&def_id, eff) in &unit.staged.rec_effects.defs {
        let lim = match eff.ending {
            PublishedEndingVerdict::FuelBounded { fuel, .. } => Some(fuel),
            _ => unit
                .staged
                .typed
                .termination_verdict(def_id)
                .and_then(|v| v.fuel_limit),
        };
        if let Some(lim) = lim
            && let Some(&fid) = elab.func_ids.get(def_id)
        {
            limits.insert(fid, lim);
        }
    }
    if limits.is_empty() {
        return Ok(limits);
    }
    let plan = FuelSccPlan::build(&elab.module, &limits);
    Ok(limits.with_scc_plan(&plan))
}

/// Runs `unit` directly via `JitModule::compile_with_fuel` on a fresh `RtContext`
/// (both Pre-PE and Post-PE when available) and returns `(pre_allocs, post_allocs)`
/// while asserting `live_objects() == 0` on both.
fn measure_jit_total_allocs(tag: &str, unit: &CompiledUnit) -> Result<(u64, u64), Box<dyn Error>> {
    let fuel = extract_fuel_limits(unit)?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let run_one = |module: &zed_zir::ZirModule,
                   rc_plan: &zed_zir::ModuleRcPlan,
                   stage: &str|
     -> Result<u64, Box<dyn Error>> {
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = if fuel.is_empty() {
            JitModule::compile(module, rc_plan, cfg)?
        } else {
            JitModule::compile_with_fuel(module, rc_plan, cfg, &fuel)?
        };
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        let word = jit.call_entry_owned(&mut rt)?;
        rt.heap.release(word)?;
        let stats = rt.heap.stats();
        assert_eq!(
            stats.live_objects, 0,
            "{tag} ({stage}): RC leak ({} live objects)",
            stats.live_objects
        );
        Ok(stats.total_allocs)
    };
    let pre = run_one(&elab.module, &elab.rc_plan, "pre-pe")?;
    let post = if let Some(res) = unit.residual() {
        run_one(&res.residual_module, &res.residual_rc_plan, "post-pe")?
    } else {
        pre
    };
    Ok((pre, post))
}

fn assert_4way_and_alloc_bound(
    tag: &str,
    src: &str,
    want: &str,
    max_total_allocs: u64,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = assert_4way(tag, src, want)?;
    let (pre_allocs, post_allocs) = measure_jit_total_allocs(tag, &unit)?;
    assert!(
        pre_allocs <= max_total_allocs,
        "{tag}: pre-PE total_allocs={pre_allocs} exceeded bound {max_total_allocs} (post-trip code executed!)"
    );
    assert!(
        post_allocs <= max_total_allocs,
        "{tag}: post-PE total_allocs={post_allocs} exceeded bound {max_total_allocs} (post-trip code executed!)"
    );
    Ok(unit)
}

fn has_prim(unit: &CompiledUnit, op: PrimOp) -> Result<bool, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    Ok(elab
        .module
        .nodes
        .as_slice()
        .iter()
        .any(|n| matches!(n.kind, NodeKind::Prim(p) if p == op)))
}

/// `R4-R10-U1` (`splice` in `&&&`/`|||` — 4 failing variants + 4 controls):
/// Verifies all 4 `splice`-inside-`ParBool` variants and all 4 controls achieve
/// 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT`)
/// and `live_objects() == 0`. Reverting `fuel_bridge.rs:400` flips `zed-kernel`
/// from `int:0` to `int:1` on the 4 `@fuel(1)` variants and fails in `< 2 ms`.
#[test]
fn r4_r10_u1_par_bool_splice_in_fueled_fn_4way_and_controls() -> TestRes {
    let cases: &[(&str, &str, &str)] = &[
        (
            "splice_left_of_par_and_fuel_1",
            r#"
@fuel(1) sp(a: int, b: int) -> bool | #fuelExhausted =
    ((([1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] })[0] else #outOfBounds -> 0) > 0) &&& true);
main() -> int = if (sp(3, 4) else #fuelExhausted -> false) { 1 } else { 0 };
"#,
            "int:0",
        ),
        (
            "splice_left_of_par_or_fuel_1",
            r#"
@fuel(1) sp(a: int, b: int) -> bool | #fuelExhausted =
    ((([1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] })[0] else #outOfBounds -> 0) > 0) ||| false);
main() -> int = if (sp(3, 4) else #fuelExhausted -> false) { 1 } else { 0 };
"#,
            "int:0",
        ),
        (
            "splice_right_of_par_and_fuel_1",
            r#"
@fuel(1) sp(a: int, b: int) -> bool | #fuelExhausted =
    ((a > 0) &&& (([1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] })[0] else #outOfBounds -> 0) > 0));
main() -> int = if (sp(3, 4) else #fuelExhausted -> false) { 1 } else { 0 };
"#,
            "int:0",
        ),
        (
            "splice_block_operand_of_par_and_fuel_1",
            r#"
@fuel(1) sp(a: int, b: int) -> bool | #fuelExhausted =
    ({ local v = [1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] }); (v[0] else #outOfBounds -> 0) > 0 } &&& true);
main() -> int = if (sp(3, 4) else #fuelExhausted -> false) { 1 } else { 0 };
"#,
            "int:0",
        ),
        (
            "ctrl_splice_no_bool_op_fuel_1",
            r#"
@fuel(1) sp(a: int, b: int) -> bool | #fuelExhausted =
    (([1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] })[0] else #outOfBounds -> 0) > 0);
main() -> int = if (sp(3, 4) else #fuelExhausted -> false) { 1 } else { 0 };
"#,
            "int:0",
        ),
        (
            "ctrl_splice_seq_and_fuel_1",
            r#"
@fuel(1) sp(a: int, b: int) -> bool | #fuelExhausted =
    ((([1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] })[0] else #outOfBounds -> 0) > 0) && true);
main() -> int = if (sp(3, 4) else #fuelExhausted -> false) { 1 } else { 0 };
"#,
            "int:0",
        ),
        (
            "ctrl_splice_hoisted_local_before_par_and_fuel_1",
            r#"
@fuel(1) sp(a: int, b: int) -> bool | #fuelExhausted = {
    local ok = ([1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] })[0] else #outOfBounds -> 0) > 0;
    ok &&& true
};
main() -> int = if (sp(3, 4) else #fuelExhausted -> false) { 1 } else { 0 };
"#,
            "int:0",
        ),
        (
            "ctrl_splice_par_and_fuel_2_succeeds",
            r#"
@fuel(2) sp(a: int, b: int) -> bool | #fuelExhausted =
    ((([1, 2].splice({ 0 -> [#set(a)], 1 -> [#set(b)] })[0] else #outOfBounds -> 0) > 0) &&& true);
main() -> int = if (sp(3, 4) else #fuelExhausted -> false) { 1 } else { 0 };
"#,
            "int:1",
        ),
    ];

    for &(tag, src, want) in cases {
        let _ = assert_4way(tag, src, want)?;
    }
    Ok(())
}

/// `R4-R10-U1` (finite/infinite `Theta` loops inside fueled `&&&`/`|||`,
/// inter-lane and intra-lane post-trip early exits `P4a`/`P4b`, unfueled
/// `&&&`/`|||` helpers called from `@fuel` SCCs, `FrameCallable` closures inside
/// fueled `&&&`, `@cryptosafe` fueled `&&&`, and failure-atom short-circuiting).
#[test]
fn r4_r10_u1_par_bool_theta_loops_and_post_trip_4way() -> TestRes {
    // 1. P1: Finite loop inside `&&&` and `|||`: exhausts at `@fuel(3)` (also
    // kills reverting `fuel_bridge.rs:400` deterministically without hanging),
    // succeeds at `@fuel(20)`.
    let p1_and = r#"
@fuel(3) lo_and(n: int) -> bool | #fuelExhausted =
    ({
        local r = loop i { while i < n; initial s = 0; s' = s + i; };
        r.s >= 0
    } &&& true);
@fuel(20) hi_and(n: int) -> bool | #fuelExhausted =
    ({
        local r = loop i { while i < n; initial s = 0; s' = s + i; };
        r.s >= 0
    } &&& true);
main() -> int =
    (if (lo_and(10) else #fuelExhausted -> false) { 1 } else { 0 })
    + (if (hi_and(10) else #fuelExhausted -> false) { 10 } else { 0 });
"#;
    let _ = assert_4way("p1_finite_loop_in_par_and", p1_and, "int:10")?;

    let p1_or = r#"
@fuel(3) lo_or(n: int) -> bool | #fuelExhausted =
    (false ||| {
        local r = loop i { while i < n; initial s = 0; s' = s + i; };
        r.s >= 0
    });
main() -> int = if (lo_or(10) else #fuelExhausted -> false) { 1 } else { 0 };
"#;
    let _ = assert_4way("p1_finite_loop_in_par_or", p1_or, "int:0")?;

    // 2. P2: Infinite loop (`while true`) inside `&&&` and `|||` terminates via
    // `#fuelExhausted` across all 4 engines with `live_objects() == 0`.
    let p2_inf = r#"
@fuel(5) inf_and(n: int) -> bool | #fuelExhausted =
    ({
        local live = [n, n + 1];
        local r = loop i { while true; initial s = live.len; s' = s + 1; };
        r.s > 0
    } &&& true);
@fuel(5) inf_or(n: int) -> bool | #fuelExhausted =
    (false ||| {
        local live = [n, n + 2];
        local r = loop i { while true; initial s = live.len; s' = s + 1; };
        r.s > 0
    });
main() -> int =
    (if (inf_and(1) else #fuelExhausted -> false) { 1 } else { 10 })
    + (if (inf_or(2) else #fuelExhausted -> false) { 1 } else { 100 });
"#;
    let _ = assert_4way("p2_infinite_loop_in_par_bool", p2_inf, "int:110")?;

    // 3. P4a (inter-lane post-trip): Lane 0 trips fuel and catches it as non-absorbing;
    // Lane 1 (`burn_alloc(128)`) MUST NOT execute!
    let p4a_and = format!(
        r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = ((g(n - 1) else #fuelExhausted -> 1) > 0) &&& (burn_alloc(128) > 0);
        live.len
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
    );
    let _ = assert_4way_and_alloc_bound("p4a_inter_lane_par_and", &p4a_and, "int:-2", 60)?;

    let p4a_or = format!(
        r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = ((g(n - 1) else #fuelExhausted -> 0) > 0) ||| (burn_alloc(128) > 0);
        live.len
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
    );
    let _ = assert_4way_and_alloc_bound("p4a_inter_lane_par_or", &p4a_or, "int:-2", 60)?;

    // 4. P4b (intra-lane post-trip): Inside Lane 0, `g(n - 1)` trips and is caught;
    // the remainder of Lane 0 (`burn_alloc(128)`) MUST NOT execute!
    let p4b_and = format!(
        r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = ({{ local _ = (g(n - 1) else #fuelExhausted -> 0); burn_alloc(128) > 0 }} &&& true);
        live.len
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
    );
    let _ = assert_4way_and_alloc_bound("p4b_intra_lane_par_and", &p4b_and, "int:-2", 60)?;

    // 5. Unfueled helper with `&&&` and `|||` called dynamically from `@fuel(2)`:
    // Directly kills reverting `any_active_fuel_tripped` in `cancel_group_abi.rs`!
    let unfueled_and = format!(
        r#"{BURN_ALLOC_HELPER}
unfueled_and(f: (int) -> bool, n: int) -> bool = f(n) &&& (burn_alloc(128) > 0);
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = unfueled_and((x: int) -> (g(x - 1) else #fuelExhausted -> 1) > 0, n);
        live.len
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
    );
    let _ = assert_4way_and_alloc_bound(
        "unfueled_helper_par_and_post_trip",
        &unfueled_and,
        "int:-2",
        60,
    )?;

    let unfueled_or = format!(
        r#"{BURN_ALLOC_HELPER}
unfueled_or(f: (int) -> bool, n: int) -> bool = f(n) ||| (burn_alloc(128) > 0);
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = unfueled_or((x: int) -> (g(x - 1) else #fuelExhausted -> 0) > 0, n);
        live.len
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
    );
    let _ = assert_4way_and_alloc_bound(
        "unfueled_helper_par_or_post_trip",
        &unfueled_or,
        "int:-2",
        60,
    )?;

    // 6. FrameCallable closure capturing owned vector inside fueled `&&&` +
    // failure-atom short-circuiting inside fueled `&&&`/`|||` (covers both
    // `SsaVal::Bool` and `SsaVal::Word` paths in `ssa_lower_par_bool_inline.rs`).
    let frame_and_atom = r#"
@fuel(3) with_closure_and_atom(n: int) -> bool | #boom | #fuelExhausted =
    if n <= 0 { true } else {
        local live = [n, n + 1];
        local chk = (k: int) -> (live[0] else #outOfBounds -> 0) == k;
        local step = (chk(n) &&& with_closure_and_atom(n - 1));
        if n == 2 { (#boom &&& step) } else { step }
    };
@fuel(3) short_or_atom(flag: bool) -> bool | #boom | #fuelExhausted =
    (if flag { true } else { #boom }) ||| (if flag { false } else { short_or_atom(true) });
main() -> int =
    (if (with_closure_and_atom(1) else #boom -> false else #fuelExhausted -> false) { 1 } else { 0 })
    + (if (with_closure_and_atom(2) else #boom -> true else #fuelExhausted -> false) { 10 } else { 0 })
    + (if (with_closure_and_atom(5) else #boom -> false else #fuelExhausted -> true) { 100 } else { 0 })
    + (if (short_or_atom(false) else #boom -> true else #fuelExhausted -> false) { 1000 } else { 0 });
"#;
    let _ = assert_4way(
        "fueled_par_bool_frame_callable_and_atoms",
        frame_and_atom,
        "int:1111",
    )?;
    Ok(())
}

/// `R4-R10-U2`: Un-maskable bounded `#1077` post-trip kills for ALL 8/8 real
/// callback-invoking `PrimOp`s in `join_ops.rs::is_callback_join_prim`:
/// `SeqSliceByKey`, `SeqSort`, `SeqChunkBy`, `PrefixScan`, `Discard`, `Group`,
/// `Reindex`, and `Join3`.
///
/// Reverting `join_ops.rs:245` globally or removing ANY ONE of the 8 arms from
/// `is_callback_join_prim` causes `burn_alloc(128)` to execute post-trip,
/// raising `total_allocs` from `<= 80` to `>= 250` and failing deterministically
/// in `< 5 ms` without hanging.
#[test]
fn r4_r10_u2_all_8_callback_join_prims_unmaskable_post_trip_kills() -> TestRes {
    // Positive sanity control proving `burn_alloc(128)` actually allocates >= 128
    // fresh heap objects (cannot be DCE'd or recycled to 1 object by Perceus).
    let ctrl_src = format!("{BURN_ALLOC_HELPER}\nmain() -> int = burn_alloc(128);\n");
    let ctrl_unit = assert_4way("ctrl_burn_alloc_128", &ctrl_src, "int:129")?;
    let (ctrl_pre, ctrl_post) = measure_jit_total_allocs("ctrl_burn_alloc_128", &ctrl_unit)?;
    assert!(
        ctrl_pre >= 128 && ctrl_post >= 128,
        "burn_alloc(128) control allocated too few objects: pre={ctrl_pre}, post={ctrl_post}"
    );

    let cases: &[(&str, PrimOp, String)] = &[
        (
            "u2_seq_slice_by_key_post_trip_kill",
            PrimOp::SeqSliceByKey,
            format!(
                r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = Seq(n - 1).sliceByKey((x: int) -> (g(x) else #fuelExhausted -> live[0]), 0..=100);
        if n > 2 {{ burn_alloc(128) + live.len }} else {{ live.len }}
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
            ),
        ),
        (
            "u2_seq_sort_post_trip_kill",
            PrimOp::SeqSort,
            format!(
                r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1, n + 2];
        local _ = Seq(n - 1, n).sortBy((x: int) -> (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0));
        if n > 2 {{ burn_alloc(128) + live.len }} else {{ live.len }}
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
            ),
        ),
        (
            "u2_seq_chunk_by_post_trip_kill",
            PrimOp::SeqChunkBy,
            format!(
                r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = Seq(n - 1, n).chunkBy((x: int) -> (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0));
        if n > 2 {{ burn_alloc(128) + live.len }} else {{ live.len }}
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
            ),
        ),
        (
            "u2_prefix_scan_post_trip_kill",
            PrimOp::PrefixScan,
            format!(
                r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = [n - 1, n].scan(0, (a: int, x: int) -> a + (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0), #sequential);
        if n > 2 {{ burn_alloc(128) + live.len }} else {{ live.len }}
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
            ),
        ),
        (
            "u2_discard_post_trip_kill",
            PrimOp::Discard,
            format!(
                r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = Set(n - 1, n).discardTopDown((x: int) -> (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0) >= 0).len;
        if n > 2 {{ burn_alloc(128) + live.len }} else {{ live.len }}
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
            ),
        ),
        (
            "u2_group_post_trip_kill",
            PrimOp::Group,
            format!(
                r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local _ = [n - 1, n].group((x: int) -> (g(x) else #fuelExhausted -> live[0] else #outOfBounds -> 0));
        if n > 2 {{ burn_alloc(128) + live.len }} else {{ live.len }}
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
            ),
        ),
        (
            "u2_reindex_post_trip_kill",
            PrimOp::Reindex,
            format!(
                r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local src = Map((n - 1, n));
        local _ = reindex(src, k -> k + 10, (_k, v) -> (g(v - 1) else #fuelExhausted -> live[0])).len;
        if n > 2 {{ burn_alloc(128) + live.len }} else {{ live.len }}
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
            ),
        ),
        (
            "u2_join3_post_trip_kill",
            PrimOp::Join3,
            format!(
                r#"{BURN_ALLOC_HELPER}
@fuel(2) g(n: int) -> int | #fuelExhausted =
    if n <= 0 {{ 0 }} else {{
        local live = [n, n + 1];
        local lhs = Map((1, n - 1));
        local rhs = Map((1, n));
        local _ = lhs.join3(
            rhs, #keep, #keep, #keep,
            (va: int) -> va,
            (_k: int, va: int, _vb: int) -> (g(va) else #fuelExhausted -> live[0]),
            (vb: int) -> vb
        );
        if n > 2 {{ burn_alloc(128) + live.len }} else {{ live.len }}
    }};
main() -> int = g(5) else #fuelExhausted -> -2;
"#
            ),
        ),
    ];

    for (tag, prim, src) in cases {
        let unit = assert_4way_and_alloc_bound(tag, src, "int:-2", 90)?;
        assert!(
            has_prim(&unit, *prim)?,
            "{tag}: expected elaborated ZIR to contain {prim:?}"
        );
    }
    Ok(())
}

/// `R4-R11-U1` (`#1077` for `FuelRcLedger::track_owned_word` in
/// `emit_par_bool_full_scan`): `@cryptosafe` + `taint(#secret)` lowers
/// `NodeKind::ParBool { full_scan: true, .. }` inline inside `@fuel(2)`
/// workers. Completed earlier branch results (`#badVec([..])`, both fresh and
/// forwarded from an outer owned binding/parameter) must be tracked on
/// `FuelRcLedger` until `zed_rt_par_bool_combine_full_scan` consumes them so
/// fuel exhaustion in a later branch (recursive or `Theta`-loop) exits with
/// `live_objects() == 0` and zero double-free.
#[test]
fn r4_r11_u1_cryptosafe_full_scan_fueled_heap_payload_zero_leak() -> TestRes {
    let rec_exhaust = r#"
@cryptosafe
@fuel(2) f(n: int, s: bool with taint(#secret)) -> bool | #badVec([int]) | #fuelExhausted =
    if n <= 0 { s } else {
        (if n == 5 { #badVec([n, n + 1, n + 2]) } else { s }) &&& f(n - 1, s)
    };
main() -> int = match (f(5, true) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
    true -> 1,
    false -> 0,
    k -> k,
};
"#;
    let loop_exhaust = r#"
@cryptosafe
@fuel(2) g(s: bool with taint(#secret)) -> bool | #badVec([int]) | #fuelExhausted =
    (#badVec([1, 2, 3]) &&& (if s { true } else { false }) &&& ({
        local r = loop i { while i < 10; initial acc = 0; acc' = acc + i; };
        r.acc >= 0
    }));
main() -> int = match (g(true) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
    true -> 1,
    false -> 0,
    k -> k,
};
"#;
    let forwarded_outer = r#"
@cryptosafe
@fuel(2) fwd_param(n: int, s: bool with taint(#secret), outer: bool | #badVec([int])) -> bool | #badVec([int]) | #fuelExhausted =
    if n <= 0 { s } else {
        outer &&& fwd_param(n - 1, s, outer)
    };
@cryptosafe
@fuel(2) fwd_local(n: int, s: bool with taint(#secret)) -> bool | #badVec([int]) | #fuelExhausted =
    if n <= 0 { s } else {
        local box_v: bool | #badVec([int]) = #badVec([n, n + 1, n + 2]);
        box_v &&& fwd_local(n - 1, s)
    };
main() -> (int, int, int, int) = (
    match (fwd_param(1, true, #badVec([7, 8, 9])) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
        true -> 1,
        false -> 0,
        k -> k,
    },
    match (fwd_param(5, true, #badVec([7, 8, 9])) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
        true -> 1,
        false -> 0,
        k -> k,
    },
    match (fwd_local(1, true) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
        true -> 1,
        false -> 0,
        k -> k,
    },
    match (fwd_local(5, true) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
        true -> 1,
        false -> 0,
        k -> k,
    },
);
"#;
    let unboxed_bool_fast = r#"
@cryptosafe
@fuel(5) both_ok(n: int, s: bool with taint(#secret)) -> bool | #fuelExhausted =
    if n <= 0 { s } else {
        local _ = (s &&& !s);
        s ||| both_ok(n - 1, s)
    };
main() -> int = if (both_ok(2, true) else #fuelExhausted -> false) { 1 } else { 0 };
"#;

    for (tag, src, want) in [
        ("u1_full_scan_rec_exhaust", rec_exhaust, "int:-1"),
        ("u1_full_scan_theta_exhaust", loop_exhaust, "int:-1"),
        (
            "u1_full_scan_forwarded_outer_owned",
            forwarded_outer,
            "tuple:(int:3,int:-1,int:3,int:-1)",
        ),
        ("u1_full_scan_unboxed_bool", unboxed_bool_fast, "int:1"),
    ] {
        let unit = assert_4way(tag, src, want)?;
        let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
        assert!(
            elab.module.nodes.as_slice().iter().any(|n| matches!(
                n.kind,
                NodeKind::ParBool {
                    full_scan: true,
                    ..
                }
            )),
            "{tag}: expected elaborated ZIR to contain NodeKind::ParBool {{ full_scan: true }}"
        );
    }
    Ok(())
}

/// `R4-R11-U2` (`#1077` for `LowerExtState::prepare_root`): a closure *defined
/// inside* an inline fueled `&&&` / `|||` lane captures an owned vector, so its
/// frame slot must be prepared by `prepare_for_root(.., inline_par_bool = true, ..)`.
/// Reverting `prepare_root` to `inline_par_bool = false` leaks 6 heap objects and
/// fails the `live_objects() == 0` check here.
#[test]
fn r4_r10_u1_frame_callable_defined_inside_inline_par_bool_lane() -> TestRes {
    let src = r#"
@fuel(6) f(n: int) -> bool | #fuelExhausted =
    if n <= 0 { false } else {
        local live = [n, n + 1];
        f(n - 1) &&& { local chk = (k: int) -> (live[0] else #outOfBounds -> 0) == k; chk(n) }
    };
@fuel(6) h(n: int) -> bool | #fuelExhausted =
    if n <= 0 { false } else {
        local live = [n, n + 1];
        h(n - 1) ||| { local chk = (k: int) -> (live[0] else #outOfBounds -> 0) == k + 100; chk(n) }
    };
main() -> int =
    (if (f(3) else #fuelExhausted -> true) { 1 } else { 0 })
    + (if (h(3) else #fuelExhausted -> true) { 10 } else { 0 })
    + (if (h(9) else #fuelExhausted -> true) { 100 } else { 0 });
"#;
    let unit = assert_4way("u1_frame_callable_defined_inside_lane", src, "int:100")?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    assert!(
        elab.module
            .nodes
            .as_slice()
            .iter()
            .any(|n| matches!(n.kind, NodeKind::ParBool { .. })),
        "expected elaborated ZIR to contain a ParBool node"
    );
    Ok(())
}

/// `R4-R12` (`#1077` for the `FuelRcLedger::push_scope` / `pop_scope` pair in
/// `emit_par_bool_full_scan`): tracked full-scan branch words must stop being
/// tracked once `zed_rt_par_bool_combine_full_scan` (or the unboxed-bool fold)
/// has consumed them, and a nested full scan must not truncate the tracking
/// of its enclosing full scan. Removing the `pop_scope` after the combine call
/// double-releases in `completes_then_rec_exhaust`; removing the `push_scope`
/// leaks 3 objects in `nested_two_payloads_theta_exhaust`; removing the
/// `pop_scope` on the unboxed-bool path breaks `unboxed_in_branch_then_exhaust`.
#[test]
fn r4_r12_u1_full_scan_ledger_scope_released_after_combine() -> TestRes {
    let completes_then_rec_exhaust = r#"
@cryptosafe
@fuel(2) f(n: int, s: bool with taint(#secret)) -> bool | #badVec([int]) | #fuelExhausted =
    if n <= 0 { s } else {
        local a = (#badVec([n, n + 1, n + 2]) &&& s);
        local b = f(n - 1, s);
        a &&& b
    };
main() -> (int, int) = (
    match (f(1, true) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
        true -> 1,
        false -> 0,
        k -> k,
    },
    match (f(5, true) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
        true -> 1,
        false -> 0,
        k -> k,
    },
);
"#;
    let nested_two_payloads_theta_exhaust = r#"
@cryptosafe
@fuel(2) g(s: bool with taint(#secret)) -> bool | #badVec([int]) | #fuelExhausted =
    (#badVec([1, 2, 3]) &&& (#badVec([4, 5]) &&& s) &&& ({
        local r = loop i { while i < 10; initial acc = 0; acc' = acc + i; };
        r.acc >= 0
    }));
main() -> int = match (g(true) else #badVec(xs) -> xs.len else #fuelExhausted -> -1) {
    true -> 1,
    false -> 0,
    k -> k,
};
"#;
    let unboxed_in_branch_then_exhaust = r#"
@cryptosafe
@fuel(2) f(n: int, s: bool with taint(#secret)) -> bool | #fuelExhausted =
    if n <= 0 { s } else {
        local live = [n, n + 1];
        local q = if n > 1 { local tmp = [n, n]; (s &&& !s) ||| (tmp.len > 5) } else { s };
        local r = f(n - 1, s);
        (q ||| r) &&& (live.len > 0)
    };
main() -> (int, int) = (
    if (f(1, true) else #fuelExhausted -> false) { 1 } else { 0 },
    if (f(5, true) else #fuelExhausted -> false) { 1 } else { 0 },
);
"#;

    for (tag, src, want) in [
        (
            "u1_full_scan_completes_then_rec_exhaust",
            completes_then_rec_exhaust,
            "tuple:(int:3,int:-1)",
        ),
        (
            "u1_full_scan_nested_two_payloads_theta_exhaust",
            nested_two_payloads_theta_exhaust,
            "int:-1",
        ),
        (
            "u1_full_scan_unboxed_in_branch_then_exhaust",
            unboxed_in_branch_then_exhaust,
            "tuple:(int:1,int:0)",
        ),
    ] {
        let unit = assert_4way(tag, src, want)?;
        let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
        assert!(
            elab.module.nodes.as_slice().iter().any(|n| matches!(
                n.kind,
                NodeKind::ParBool {
                    full_scan: true,
                    ..
                }
            )),
            "{tag}: expected elaborated ZIR to contain NodeKind::ParBool {{ full_scan: true }}"
        );
    }
    Ok(())
}
