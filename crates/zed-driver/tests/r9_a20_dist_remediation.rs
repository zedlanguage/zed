//! Regression tests for distributed execution remediation:
//! - Aligned-block device partitioning and order-sensitive reduction controls
//!   in `dist_exec.zed` and `frontier_sched.zed`.
//! - Fail-closed warm-hit capability, secrecy, ABI contract, and unmasked
//!   capability bounds in `dist_exec.zed` and `session_verify.zed`.
//! - Sender `target_hint` spoofing and ABI mismatch rejection in `dist_worker_install_frame`.
//! - Malformed CSR / out-of-range root & edge rejection in `ship_want_missing_ids`.
//! - Full 3-field key verification and `#tableFull` rejection in `UnitFlatTable`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(path)?)
}

fn verify_four_way(tag_name: &str, src: &str) -> TestRes {
    let unit = compile_source(&format!("{tag_name}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{tag_name}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, "int:1", "[{tag_name}] kernel");
    assert_eq!(rep.jit_pre_pe_canonical, "int:1", "[{tag_name}] pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, "int:1", "[{tag_name}] post-PE");
    assert_eq!(rep.aot_canonical, "int:1", "[{tag_name}] AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] AOT {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn dist_partition_invariance_real_device_blocks_and_controls() -> TestRes {
    let dist_src = read_zed_file("zed/backend/dist_exec.zed")?;
    let sched_src = read_zed_file("zed/backend/dist_exec/frontier_sched.zed")?;
    let src = format!(
        r#"{dist_src}
{sched_src}

main() -> int = {{
    local payloads = [3, 1, 4, 1, 5, 9, 2, 6, 5, 3];
    local offsets = [0, 8, 10];
    local wv = loop {{
        initial pos = 0;
        initial out: [int] = [];
        while pos < 8;
        local v = payloads[pos] else #outOfBounds -> 0;
        out' = out.push(bitAnd((pos + 1) * 257 + v * 31 + 7, 2147483647) + 1);
        pos' = pos + 1;
    }}.out;
    local p4 = dist_wave_device_partials(wv, 4);
    local p2 = dist_wave_device_partials(wv, 2);
    local lfold = dist_combine(
        dist_combine(
            dist_combine(p4[0] else #outOfBounds -> 0, p4[1] else #outOfBounds -> 0),
            p4[2] else #outOfBounds -> 0,
        ),
        p4[3] else #outOfBounds -> 0,
    );
    local tree4 = dist_tree_reduce(p4);
    local dist_ok = p4.len == 4
        && p2.len == 2
        && tree4 == dist_tree_reduce(wv)
        && lfold != tree4
        && match dist_verify_partition_invariance(payloads, offsets) {{ #partitionDivergence -> false, d -> d > 0 }}
        && match dist_verify_partition_invariance(payloads, [0, 11]) {{ #partitionDivergence -> true, _ -> false }};

    // Scheduler wave partitioning with 4 devices and 8-task wave.
    local tasks = loop {{
        initial i = 0;
        initial out: [WaveTask] = [];
        while i < 8;
        local pv = payloads[i] else #outOfBounds -> 0;
        out' = out.push(WaveTask(task_id: i, epoch: 0, loop_iter: 0, rank: 0, payload_val: pv, cert_verified: true));
        i' = i + 1;
    }}.out;
    local sp4 = sched_wave_device_partials(wv, 4);
    local sp2 = sched_wave_device_partials(wv, 2);
    local slfold = sched_combine(
        sched_combine(
            sched_combine(sp4[0] else #outOfBounds -> 0, sp4[1] else #outOfBounds -> 0),
            sp4[2] else #outOfBounds -> 0,
        ),
        sp4[3] else #outOfBounds -> 0,
    );
    local stree4 = sched_tree_reduce(sp4);
    local s1 = match sched_build_wave_schedule(tasks, [], [], 1) {{
        #unverifiedBarrier -> -1, #frontierRegression -> -1, #invalidDeviceCount -> -1, #invalidTaskGraph -> -1,
        s -> sched_execute_partition_invariant(s, tasks),
    }};
    local s4 = match sched_build_wave_schedule(tasks, [], [], 4) {{
        #unverifiedBarrier -> -2, #frontierRegression -> -2, #invalidDeviceCount -> -2, #invalidTaskGraph -> -2,
        s -> sched_execute_partition_invariant(s, tasks),
    }};
    local s8 = match sched_build_wave_schedule(tasks, [], [], 8) {{
        #unverifiedBarrier -> -3, #frontierRegression -> -3, #invalidDeviceCount -> -3, #invalidTaskGraph -> -3,
        s -> sched_execute_partition_invariant(s, tasks),
    }};
    local sched_ok = sp4.len == 4 && sp2.len == 2 && stree4 == sched_tree_reduce(wv) && slfold != stree4 && s1 > 0 && s1 == s4 && s4 == s8;

    if dist_ok && sched_ok {{ 1 }} else {{ 0 }}
}};
"#
    );
    verify_four_way("r9_a20_dist_partition", &src)
}

const DIST_SESSION_MAIN: &str = r#"
main() -> int = {
    // 1. Unmasked capability bounds on dist_worker_new.
    local bad_caps_neg = match dist_worker_new(1, 1, 7, -1) { #invalidCaps -> true, _ -> false };
    local bad_caps_hi = match dist_worker_new(1, 1, 7, 64) { #invalidCaps -> true, _ -> false };

    // 2. Verified install + warm-hit policy/ABI enforcement.
    local fallback_w = DistWorkerState(
        worker_id: -1, target_profile_id: 1, rt_abi_hash: 0, allowed_caps: 0,
        cached_sizes: Map(), cached_count: 0, total_bytes_received: 0,
        warm_hits: 0, cold_misses: 0, gc_evictions: 0,
    );
    local w_init = match dist_worker_new(7, 10, 4242, 8) {
        #invalidTarget -> fallback_w,
        #invalidCaps -> fallback_w,
        st -> st,
    };
    local ok_frame = ship_encode_closure_frame(
        8, false, false, 10, 4242, 3,
        [0, 0, 1, 9], [0, 0, 0, 0], [-1, -1, 0, 2], [-1, -1, 1, -1],
        2, [2, 1, 2, 1, 1, 0],
    );
    local h = ship_closure_key(dist_blake3_u8(ok_frame.slice(44, ok_frame.len)));
    local installed = dist_worker_install_frame(w_init, ok_frame);
    local w1 = match installed { (w, _) -> w, _ -> w_init };
    local install_ok = w1.cached_count == 1;

    local warm_esc = match dist_worker_dispatch_session(w1, [h], [16], [63], [false], [false], 4242) {
        #grantEscalationDenied -> true, _ -> false,
    };
    local warm_sec = match dist_worker_dispatch_session(w1, [h], [16], [8], [false], [true], 4242) {
        #secretExportDenied -> true, _ -> false,
    };
    local warm_abi = match dist_worker_dispatch_session(w1, [h], [16], [8], [false], [false], 9999) {
        #contractMismatch -> true, _ -> false,
    };
    local mixed_esc = match dist_worker_dispatch_session(w1, [h, h + 1], [16, 16], [63, 8], [false, false], [false, false], 4242) {
        #grantEscalationDenied -> true, _ -> false,
    };
    local warm_pos = match dist_worker_dispatch_session(w1, [h], [16], [8], [false], [false], 4242) {
        (_, s) -> s.warm_hit && s.bytes_shipped == 0,
        _ -> false,
    };

    // 3. Sender target_hint spoof and ABI mismatch in dist_worker_install_frame.
    local w_gpu = match dist_worker_new(7, 10, 4242, 48) {
        #invalidTarget -> fallback_w,
        #invalidCaps -> fallback_w,
        st -> st,
    };
    local spoof_frame = ship_encode_closure_frame(
        16, true, false, 1, 4242, 3,
        [0, 0, 1, 9], [0, 0, 0, 0], [-1, -1, 0, 2], [-1, -1, 1, -1],
        2, [2, 1, 2, 1, 1, 0],
    );
    local gpu_cs_frame = ship_encode_closure_frame(
        16, true, false, 10, 4242, 3,
        [0, 0, 1, 9], [0, 0, 0, 0], [-1, -1, 0, 2], [-1, -1, 1, -1],
        2, [2, 1, 2, 1, 1, 0],
    );
    local bad_abi_frame = ship_encode_closure_frame(
        16, false, false, 10, 4243, 3,
        [0, 0, 1, 9], [0, 0, 0, 0], [-1, -1, 0, 2], [-1, -1, 1, -1],
        2, [2, 1, 2, 1, 1, 0],
    );
    local spoof_rej = match dist_worker_install_frame(w_gpu, spoof_frame) { #contractMismatch -> true, _ -> false };
    local gpu_cs_rej = match dist_worker_install_frame(w_gpu, gpu_cs_frame) { #secretExportDenied -> true, _ -> false };
    local abi_frame_rej = match dist_worker_install_frame(w_gpu, bad_abi_frame) { #contractMismatch -> true, _ -> false };

    // 4. Malformed CSR / out-of-range root & dep target in ship_want_missing_ids.
    local bad_root = match ship_want_missing_ids([5], [11, 22], [0, 0, 0], [], []) {
        #malformedClosureGraph -> true, _ -> false,
    };
    local bad_dep = match ship_want_missing_ids([0], [11, 22], [0, 1, 1], [7], []) {
        #malformedClosureGraph -> true, _ -> false,
    };
    local csr_pos = match ship_want_missing_ids([0], [11, 22], [0, 1, 1], [1], []) {
        #malformedClosureGraph -> false,
        ms -> ms.len == 2 && (ms[0] else #outOfBounds -> -1) == 0 && (ms[1] else #outOfBounds -> -1) == 1,
    };

    // 5. UnitFlatTable 3-field collision immunity and #tableFull fail-closed.
    local flat_ok = match unit_flat_table_build_keys(4, [5], [10], [9001]) {
        #tableFull -> false,
        tbl -> unit_flat_table_lookup_o1(tbl, 5 + 4398046511104, 10, 9001) == -1
            && unit_flat_table_lookup_o1(tbl, 5, 10, 9001) == 1,
    };
    local flat_full = match unit_flat_table_build_keys(2, [1, 2, 3], [10, 10, 10], [9, 9, 9]) {
        #tableFull -> true, _ -> false,
    };

    if bad_caps_neg && bad_caps_hi && install_ok
        && warm_esc && warm_sec && warm_abi && mixed_esc && warm_pos
        && spoof_rej && gpu_cs_rej && abi_frame_rej
        && bad_root && bad_dep && csr_pos && flat_ok && flat_full
    { 1 } else { 0 }
};
"#;

#[test]
fn dist_session_warm_policy_target_spoof_csr_and_flat_table() -> TestRes {
    let uc = read_zed_file("zed/backend/dist_exec/unit_cache.zed")?;
    let cs = read_zed_file("zed/backend/dist_exec/closure_ship.zed")?;
    let vp = read_zed_file("zed/backend/dist_exec/verify_pipe.zed")?;
    let de = read_zed_file("zed/backend/dist_exec.zed")?;
    let sv = read_zed_file("zed/backend/dist_exec/session_verify.zed")?;
    let src = format!("{uc}\n{cs}\n{vp}\n{de}\n{sv}\n{DIST_SESSION_MAIN}");
    verify_four_way("r9_a20_dist_session_and_cache", &src)
}
