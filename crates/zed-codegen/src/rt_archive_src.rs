//! Generated `Cargo.toml` and `src/lib.rs` templates for the standalone AOT
//! runtime static archive (`libzed_aot_rt.a`).

use crate::rt_archive_abi::ARCHIVE_ABI_PREFIX;
use std::fmt::Write as _;
use std::path::Path;

/// Canonical list of `zed-codegen` runtime shim modules embedded into
/// `libzed_aot_rt.a` and hashed into its content-addressed cache key.
pub const ARCHIVE_RT_MODULES: &[&str] = &[
    "rt_shims",
    "rt_atoms",
    "rt_atoms_hole",
    "rt_cli",
    "rt_arith",
    "rt_cmp",
    "rt_coll",
    "rt_coll_seq",
    "rt_coll_map",
    "rt_discard",
    "rt_restitute",
    "rt_join_seq",
    "rt_join_seq_ops",
    "rt_join_seq_slice",
    "rt_join_summary",
    "rt_join_scan",
    "rt_join_scan_par",
    "rt_join_scan_par_tuple",
    "rt_join_ops",
    "rt_join_nway",
    "rt_remap",
    "rt_remap_nested",
    "rt_str",
    "rt_cast_str",
    "rt_low_float",
    "rt_par_fold",
    "rt_type_test_ops",
    "rt_type_test",
    "rt_linalg_buf",
    "rt_linalg",
];

pub(crate) fn render_archive_cargo_toml(ws_root: &Path) -> String {
    let rt_dir = ws_root.join("crates/zed-rt");
    let num_dir = ws_root.join("crates/zed-num");
    format!(
        r#"[workspace]

[package]
name = "zed-aot-rt"
version = "0.1.0"
edition = "2024"

[lib]
crate-type = ["staticlib"]
path = "src/lib.rs"

[dependencies]
num-bigint = "0.4.8"
zed-num = {{ path = {:?} }}
zed-rt = {{ path = {:?} }}

[profile.release]
opt-level = "z"
lto = "fat"
codegen-units = 1
panic = "abort"

[lints.rust]
unsafe_code = "deny"
"#,
        num_dir.display().to_string(),
        rt_dir.display().to_string(),
    )
}

pub(crate) fn render_archive_lib_rs(ws_root: &Path) -> String {
    let cg_src = ws_root.join("crates/zed-codegen/src");
    let mut out = String::from(ARCHIVE_ABI_PREFIX);
    out.push('\n');
    for name in ARCHIVE_RT_MODULES {
        let path = cg_src.join(format!("{name}.rs"));
        let _ = writeln!(
            out,
            "#[path = {:?}]\nmod {name};",
            path.display().to_string()
        );
    }
    out.push_str(ARCHIVE_SHIMS_SUFFIX);
    out
}

const ARCHIVE_SHIMS_SUFFIX: &str = r#"
use zed_rt::{RtContext, Word, abi};
use abi_map::AtomTable;

#[expect(unsafe_code, reason = "retaining zed-rt C-ABI symbols in staticlib archive")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_aot_rt_anchor(idx: usize) -> usize {
    match idx {
        0 => abi::zed_rt_inc_rc as *const () as usize,
        1 => abi::zed_rt_dec_rc as *const () as usize,
        2 => abi::zed_rt_stack_enter as *const () as usize,
        3 => abi::zed_rt_stack_leave as *const () as usize,
        4 => abi::zed_rt_str_new as *const () as usize,
        5 => abi::zed_rt_str_concat as *const () as usize,
        6 => abi::zed_rt_closure_fn_ptr as *const () as usize,
        7 => abi::zed_rt_closure_capture as *const () as usize,
        8 => abi::zed_rt_port_stdout_write as *const () as usize,
        9 => abi::zed_rt_port_stderr_write as *const () as usize,
        10 => abi::zed_rt_port_stdin_read_line as *const () as usize,
        11 => abi::zed_rt_port_clock_monotonic_ns as *const () as usize,
        12 => abi::zed_rt_record_new as *const () as usize,
        13 => abi::zed_rt_record_get as *const () as usize,
        14 => abi::zed_rt_record_with as *const () as usize,
        15 => abi::zed_rt_promote_rc_atomic as *const () as usize,
        16 => abi::zed_rt_inc_rc_atomic as *const () as usize,
        17 => abi::zed_rt_dec_rc_atomic as *const () as usize,
        18 => abi::zed_rt_fuel_enter as *const () as usize,
        19 => abi::zed_rt_fuel_exit as *const () as usize,
        20 => abi::zed_rt_par_bool_run as *const () as usize,
        21 => abi::zed_rt_par_bool_combine_full_scan as *const () as usize,
        22 => abi::zed_rt_ctx_is_cancelled as *const () as usize,
        23 => abi::zed_rt_par_fork_all as *const () as usize,
        24 => abi::zed_rt_par_fork_spec_select as *const () as usize,
        25 => abi::zed_rt_dag_schedule_run as *const () as usize,
        26 => abi::zed_rt_cpu_features_mask as *const () as usize,
        27 => abi::zed_rt_str_from_codepoint as *const () as usize,
        28 => abi::zed_rt_str_char_at as *const () as usize,
        29 => abi::zed_rt_str_slice as *const () as usize,
        30 => abi::zed_rt_str_to_bytes as *const () as usize,
        31 => abi::zed_rt_str_from_bytes as *const () as usize,
        32 => abi::zed_rt_str_codepoints as *const () as usize,
        33 => abi::zed_rt_str_split_sep as *const () as usize,
        34 => abi::zed_rt_str_lower as *const () as usize,
        35 => abi::zed_rt_str_upper as *const () as usize,
        36 => abi::zed_rt_str_trim as *const () as usize,
        37 => abi::zed_rt_port_file_read as *const () as usize,
        38 => abi::zed_rt_port_file_write as *const () as usize,
        39 => abi::zed_rt_port_clock_now as *const () as usize,
        40 => abi::zed_rt_port_clock_wall_ns as *const () as usize,
        41 => abi::zed_rt_check_limits as *const () as usize,
        42 => abi::zed_rt_ctx_new_with_limits as *const () as usize,
        43 => abi::zed_rt_codec_apply as *const () as usize,
        44 => abi::zed_rt_par_fold_set_workers as *const () as usize,
        45 => abi::zed_rt_par_fold_f64_canonical as *const () as usize,
        46 => abi::zed_rt_par_fold_f64_compensated as *const () as usize,
        47 => abi::zed_rt_par_fold_f64_exact as *const () as usize,
        48 => abi::zed_rt_par_fold_canonical_tree as *const () as usize,
        49 => abi::zed_rt_par_fold_seq_canonical as *const () as usize,
        50 => abi::zed_rt_par_fold_seq_f64_canonical as *const () as usize,
        51 => abi::zed_rt_par_fold_seq_f64_compensated as *const () as usize,
        52 => abi::zed_rt_par_fold_seq_f64_exact as *const () as usize,
        53 => abi::zed_rt_par_fold_pam_cached as *const () as usize,
        54 => abi::zed_rt_tls_match_hostname as *const () as usize,
        55 => abi::zed_rt_tls_verify_chain as *const () as usize,
        56 => abi::zed_rt_tls_seal_record as *const () as usize,
        57 => abi::zed_rt_port_stdin_read_bytes as *const () as usize,
        58 => abi::zed_rt_port_file_exists as *const () as usize,
        59 => abi::zed_rt_port_file_list as *const () as usize,
        60 => abi::zed_rt_port_log_write as *const () as usize,
        61 => abi::zed_rt_port_proc_run as *const () as usize,
        62 => abi::zed_rt_port_net_tcp_listen as *const () as usize,
        63 => abi::zed_rt_port_net_tcp_connect as *const () as usize,
        64 => abi::zed_rt_port_net_tcp_accept as *const () as usize,
        65 => abi::zed_rt_port_net_tcp_send as *const () as usize,
        66 => abi::zed_rt_port_net_tcp_recv as *const () as usize,
        67 => abi::zed_rt_port_net_local_addr as *const () as usize,
        68 => abi::zed_rt_port_net_udp_bind as *const () as usize,
        69 => abi::zed_rt_port_net_udp_send_to as *const () as usize,
        70 => abi::zed_rt_port_net_udp_recv_from as *const () as usize,
        71 => abi::zed_rt_port_net_close as *const () as usize,
        72 => abi::zed_rt_port_store_new as *const () as usize,
        73 => abi::zed_rt_port_store_begin as *const () as usize,
        74 => abi::zed_rt_port_store_get as *const () as usize,
        75 => abi::zed_rt_port_store_put as *const () as usize,
        76 => abi::zed_rt_port_store_delete as *const () as usize,
        77 => abi::zed_rt_port_store_commit as *const () as usize,
        78 => abi::zed_rt_port_store_rollback as *const () as usize,
        79 => abi::zed_rt_port_store_gen as *const () as usize,
        80 => abi::zed_rt_port_policy_timeout as *const () as usize,
        81 => abi::zed_rt_port_policy_retry as *const () as usize,
        82 => abi::zed_rt_port_policy_hedge as *const () as usize,
        83 => abi::zed_rt_port_policy_breaker_new as *const () as usize,
        84 => abi::zed_rt_port_policy_breaker_call as *const () as usize,
        85 => abi::zed_rt_port_policy_rate_new as *const () as usize,
        86 => abi::zed_rt_port_policy_rate_allow as *const () as usize,
        87 => abi::zed_rt_port_policy_bound_new as *const () as usize,
        88 => abi::zed_rt_port_policy_bound_push as *const () as usize,
        89 => abi::zed_rt_port_policy_bound_pop as *const () as usize,
        90 => abi::zed_rt_pmu_open as *const () as usize,
        91 => abi::zed_rt_pmu_start as *const () as usize,
        92 => abi::zed_rt_pmu_stop_read as *const () as usize,
        93 => abi::zed_rt_pmu_close as *const () as usize,
        94 => abi::zed_rt_heap_alloc_bytes as *const () as usize,
        95 => abi::zed_rt_heap_live_objects as *const () as usize,
        96 => abi::zed_rt_ffi_call_direct as *const () as usize,
        97 => abi::zed_rt_ffi_call_isolated as *const () as usize,
        98 => abi::zed_rt_export_invoke as *const () as usize,
        99 => abi::zed_rt_reactive_lut_index as *const () as usize,
        100 => abi::zed_rt_reactive_memo_new as *const () as usize,
        101 => abi::zed_rt_reactive_memo_free as *const () as usize,
        102 => abi::zed_rt_reactive_memo_lookup as *const () as usize,
        103 => abi::zed_rt_reactive_memo_store as *const () as usize,
        104 => abi::zed_rt_retained_port_new as *const () as usize,
        105 => abi::zed_rt_retained_port_retain as *const () as usize,
        106 => abi::zed_rt_retained_port_wave as *const () as usize,
        107 => abi::zed_rt_retained_port_submit_imm as *const () as usize,
        108 => abi::zed_rt_retained_port_release as *const () as usize,
        109 => abi::zed_rt_retained_port_live_handles as *const () as usize,
        110 => abi::zed_rt_retained_port_free as *const () as usize,
        111..=146 => zed_aot_rt_anchor_dbsp(idx - 67),
        147..=160 => zed_aot_rt_anchor_memo(idx - 103),
        161 => abi::zed_rt_rpc_frame_encode as *const () as usize,
        162 => abi::zed_rt_rpc_frame_decode as *const () as usize,
        163 => abi::zed_rt_rpc_call as *const () as usize,
        164 => abi::zed_rt_resource_acquire as *const () as usize,
        165 => abi::zed_rt_resource_close as *const () as usize,
        166 => abi::zed_rt_resource_on_error as *const () as usize,
        167 => abi::zed_rt_resource_is_closed as *const () as usize,
        168 => abi::zed_rt_resource_stats as *const () as usize,
        169..=189 => zed_aot_rt_anchor_gen(idx - 169),
        190 => abi::zed_rt_keypath_show as *const () as usize,
        191 => abi::zed_rt_keypath_origin as *const () as usize,
        192 => abi::zed_rt_keypath_origin_show as *const () as usize,
        193 => abi::zed_rt_keypath_shard as *const () as usize,
        194 => abi::zed_rt_keypath_entries as *const () as usize,
        195 => abi::zed_rt_compile_bind as *const () as usize,
        196 => abi::zed_rt_user_grammar_parse as *const () as usize,
        197 => abi::zed_rt_user_grammar_serialize as *const () as usize,
        198 => abi::zed_rt_user_grammar_parse_recover as *const () as usize,
        199 => abi::zed_rt_persist_store_op as *const () as usize,
        200 => abi::zed_rt_port_file_read_bytes as *const () as usize,
        201 => abi::zed_rt_port_file_write_bytes as *const () as usize,
        _ => 0,
    }
}

fn zed_aot_rt_anchor_gen(idx: usize) -> usize {
    match idx {
        0 => abi::zed_rt_frame_ring_new as *const () as usize,
        1 => abi::zed_rt_frame_ring_push as *const () as usize,
        2 => abi::zed_rt_frame_ring_push_sentinel as *const () as usize,
        3 => abi::zed_rt_frame_ring_get_rel as *const () as usize,
        4 => abi::zed_rt_frame_ring_get_abs as *const () as usize,
        5 => abi::zed_rt_frame_ring_len as *const () as usize,
        6 => abi::zed_rt_frame_ring_retained as *const () as usize,
        7 => abi::zed_rt_frame_ring_snapshot as *const () as usize,
        8 => abi::zed_rt_frame_ring_free as *const () as usize,
        9 => abi::zed_rt_frame_bank_new as *const () as usize,
        10 => abi::zed_rt_frame_bank_push as *const () as usize,
        11 => abi::zed_rt_frame_bank_get_rel as *const () as usize,
        12 => abi::zed_rt_frame_bank_get_abs as *const () as usize,
        13 => abi::zed_rt_frame_bank_free as *const () as usize,
        14 => abi::zed_rt_pvec_patch as *const () as usize,
        15 => abi::zed_rt_pvec_splice as *const () as usize,
        16 => abi::zed_rt_pmap_patch as *const () as usize,
        17 => abi::zed_rt_wavefront_hyperplane_run as *const () as usize,
        18 => abi::zed_rt_wavefront_grid_2d_run as *const () as usize,
        19 => abi::zed_rt_wavefront_stencil_1d_run as *const () as usize,
        20 => abi::zed_rt_wavefront_edit_distance as *const () as usize,
        _ => 0,
    }
}

fn zed_aot_rt_anchor_memo(idx: usize) -> usize {
    match idx {
        44 => abi::zed_rt_memo_scope_enter as *const () as usize,
        45 => abi::zed_rt_memo_scope_exit as *const () as usize,
        46 => abi::zed_rt_memo_ctx_lookup as *const () as usize,
        47 => abi::zed_rt_memo_ctx_insert as *const () as usize,
        48 => abi::zed_rt_memo_arena_new as *const () as usize,
        49 => abi::zed_rt_memo_arena_free as *const () as usize,
        50 => abi::zed_rt_memo_lookup as *const () as usize,
        51 => abi::zed_rt_memo_insert as *const () as usize,
        52 => abi::zed_rt_memo_cutoff_update as *const () as usize,
        53 => abi::zed_rt_memo_arena_stats as *const () as usize,
        54 => abi::zed_rt_concurrent_memo_new as *const () as usize,
        55 => abi::zed_rt_concurrent_memo_free as *const () as usize,
        56 => abi::zed_rt_concurrent_memo_lookup as *const () as usize,
        57 => abi::zed_rt_concurrent_memo_insert as *const () as usize,
        _ => 0,
    }
}

fn zed_aot_rt_anchor_dbsp(idx: usize) -> usize {
    match idx {
        44 => abi::zed_rt_dbsp_apply as *const () as usize,
        45 => abi::zed_rt_dbsp_live_handles as *const () as usize,
        46 => abi::zed_rt_dbsp_handle_free as *const () as usize,
        47 => abi::zed_rt_zset_new as *const () as usize,
        48 => abi::zed_rt_zset_insert as *const () as usize,
        49 => abi::zed_rt_zset_insert_batch as *const () as usize,
        50 => abi::zed_rt_zset_add as *const () as usize,
        51 => abi::zed_rt_zset_negate as *const () as usize,
        52 => abi::zed_rt_zset_filter as *const () as usize,
        53 => abi::zed_rt_zset_map as *const () as usize,
        54 => abi::zed_rt_zset_join as *const () as usize,
        55 => abi::zed_rt_zset_distinct as *const () as usize,
        56 => abi::zed_rt_zset_count as *const () as usize,
        57 => abi::zed_rt_zset_len as *const () as usize,
        58 => abi::zed_rt_zset_weight_of as *const () as usize,
        59 => abi::zed_rt_dbsp_delay_new as *const () as usize,
        60 => abi::zed_rt_dbsp_delay_step as *const () as usize,
        61 => abi::zed_rt_dbsp_integrator_new as *const () as usize,
        62 => abi::zed_rt_dbsp_integrator_step as *const () as usize,
        63 => abi::zed_rt_dbsp_integrator_len as *const () as usize,
        64 => abi::zed_rt_dbsp_integrator_weight_of as *const () as usize,
        65 => abi::zed_rt_dbsp_differentiator_new as *const () as usize,
        66 => abi::zed_rt_dbsp_differentiator_step as *const () as usize,
        67 => abi::zed_rt_dbsp_window_new as *const () as usize,
        68 => abi::zed_rt_dbsp_window_push as *const () as usize,
        69 => abi::zed_rt_dbsp_window_active as *const () as usize,
        70 => abi::zed_rt_dbsp_sliding_window_new as *const () as usize,
        71 => abi::zed_rt_dbsp_sliding_window_push as *const () as usize,
        72 => abi::zed_rt_dbsp_wave_new as *const () as usize,
        73 => abi::zed_rt_dbsp_wave_enter_scope as *const () as usize,
        74 => abi::zed_rt_dbsp_wave_leave_scope as *const () as usize,
        75 => abi::zed_rt_dbsp_wave_advance as *const () as usize,
        76 => abi::zed_rt_dbsp_wave_depth as *const () as usize,
        77 => abi::zed_rt_dbsp_wave_validate_graph as *const () as usize,
        78 => abi::zed_rt_dbsp_fix_new as *const () as usize,
        79 => abi::zed_rt_dbsp_fix_step_reach as *const () as usize,
        _ => 0,
    }
}

macro_rules! export_shim {
    ($name:ident => $target:path : ($($arg:ident : $ty:ty),*) -> $ret:ty) => {
        #[expect(unsafe_code, reason = "exporting unmangled C-ABI AOT runtime shim")]
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name($($arg: $ty),*) -> $ret {
            // SAFETY: Forwarding AOT-compiled C-ABI call to validated runtime helper.
            unsafe { $target($($arg),*) }
        }
    };
}

export_shim!(zed_jit_tuple_new_owned => rt_shims::zed_jit_tuple_new_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_tuple_reuse_owned => rt_shims::zed_jit_tuple_reuse_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_tuple_get_owned => rt_shims::zed_jit_tuple_get_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, i: usize) -> Word);
export_shim!(zed_jit_array_new_owned => rt_shims::zed_jit_array_new_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_array_reuse_owned => rt_shims::zed_jit_array_reuse_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_array_get_owned => rt_shims::zed_jit_array_get_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, it: u64, ip: u64) -> Word);
export_shim!(zed_jit_array_get_unchecked_owned => rt_shims::zed_jit_array_get_unchecked_owned : (c: *mut RtContext, at: u64, ap: u64, i: i64) -> Word);
export_shim!(zed_jit_array_slice_owned => rt_shims::zed_jit_array_slice_owned : (c: *mut RtContext, a: *const AtomTable, at: u64, ap: u64, st: u64, sp: u64, et: u64, ep: u64) -> Word);
export_shim!(zed_jit_len => rt_shims::zed_jit_len : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_atom_wrap_owned => rt_atoms::zed_jit_atom_wrap_owned : (c: *mut RtContext, a: *const AtomTable, id: u32, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_atom_wrap_reuse_owned => rt_atoms::zed_jit_atom_wrap_reuse_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, id: u32, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_atom_tag => rt_atoms::zed_jit_atom_tag : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_atom_payload_owned => rt_atoms::zed_jit_atom_payload_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_atom_is => rt_atoms::zed_jit_atom_is : (c: *mut RtContext, wt: u64, wp: u64, id: u32) -> u8);
export_shim!(zed_jit_user_atom_id => rt_atoms::zed_jit_user_atom_id : (c: *mut RtContext, wt: u64, wp: u64) -> i64);
export_shim!(zed_jit_translate_port_word => rt_atoms::zed_jit_translate_port_word : (a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_write_hole_slot_owned => rt_atoms_hole::zed_jit_write_hole_slot_owned : (c: *mut RtContext, a: *const AtomTable, ht: u64, hp: u64, it: u64, ip: u64, vt: u64, vp: u64) -> Word);
export_shim!(zed_jit_record_make_owned => rt_atoms::zed_jit_record_make_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_record_make_reuse_owned => rt_atoms::zed_jit_record_make_reuse_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_record_get_owned => rt_atoms::zed_jit_record_get_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, f: u32) -> Word);
export_shim!(zed_jit_record_with_owned => rt_atoms::zed_jit_record_with_owned : (c: *mut RtContext, a: *const AtomTable, bt: u64, bp: u64, f: u32, vt: u64, vp: u64) -> Word);
export_shim!(zed_jit_closure_new_owned => rt_atoms::zed_jit_closure_new_owned : (c: *mut RtContext, a: *const AtomTable, fp: usize, ar: u16, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_closure_reuse_owned => rt_atoms::zed_jit_closure_reuse_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, fp: usize, ar: u16, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_drop_words => rt_atoms::zed_jit_drop_words : (c: *mut RtContext, p: *const Word, l: usize) -> ());
export_shim!(zed_jit_const_str => rt_atoms::zed_jit_const_str : (c: *mut RtContext, a: *const AtomTable, p: *const u8, l: usize) -> Word);
export_shim!(zed_jit_const_bytes => rt_atoms::zed_jit_const_bytes : (c: *mut RtContext, a: *const AtomTable, p: *const u8, l: usize) -> Word);
export_shim!(zed_jit_const_bigint => rt_arith::zed_jit_const_bigint : (c: *mut RtContext, a: *const AtomTable, s: i8, p: *const u8, l: usize) -> Word);
export_shim!(zed_jit_const_rat => rt_arith::zed_jit_const_rat : (c: *mut RtContext, a: *const AtomTable, p: *const u8, l: usize) -> Word);
export_shim!(zed_jit_prim_unary => rt_arith::zed_jit_prim_unary : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64) -> Word);
export_shim!(zed_jit_prim_binary => rt_arith::zed_jit_prim_binary : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_pvec_push_owned => rt_coll::zed_jit_pvec_push_owned : (c: *mut RtContext, a: *const AtomTable, at: u64, ap: u64, vt: u64, vp: u64) -> Word);
export_shim!(zed_jit_pvec_pop_owned => rt_coll::zed_jit_pvec_pop_owned : (c: *mut RtContext, a: *const AtomTable, at: u64, ap: u64) -> Word);
export_shim!(zed_jit_pvec_set_owned => rt_coll::zed_jit_pvec_set_owned : (c: *mut RtContext, a: *const AtomTable, at: u64, ap: u64, it: u64, ip: u64, vt: u64, vp: u64) -> Word);
export_shim!(zed_jit_pvec_concat_owned => rt_coll::zed_jit_pvec_concat_owned : (c: *mut RtContext, a: *const AtomTable, lt: u64, lp: u64, rt: u64, rp: u64) -> Word);
export_shim!(zed_jit_pmap_make_owned => rt_coll_map::zed_jit_pmap_make_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_pmap_get_owned => rt_coll_map::zed_jit_pmap_get_owned : (c: *mut RtContext, a: *const AtomTable, mt: u64, mp: u64, kt: u64, kp: u64) -> Word);
export_shim!(zed_jit_pmap_set_owned => rt_coll_map::zed_jit_pmap_set_owned : (c: *mut RtContext, a: *const AtomTable, mt: u64, mp: u64, kt: u64, kp: u64, vt: u64, vp: u64) -> Word);
export_shim!(zed_jit_pmap_remove_owned => rt_coll_map::zed_jit_pmap_remove_owned : (c: *mut RtContext, a: *const AtomTable, mt: u64, mp: u64, kt: u64, kp: u64) -> Word);
export_shim!(zed_jit_pmap_contains => rt_coll_map::zed_jit_pmap_contains : (c: *mut RtContext, a: *const AtomTable, mt: u64, mp: u64, kt: u64, kp: u64) -> Word);
export_shim!(zed_jit_pmap_extract_owned => rt_coll_map::zed_jit_pmap_extract_owned : (c: *mut RtContext, a: *const AtomTable, mt: u64, mp: u64, v: u8) -> Word);
export_shim!(zed_jit_pset_make_owned => rt_coll_map::zed_jit_pset_make_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_pset_insert_owned => rt_coll_map::zed_jit_pset_insert_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, et: u64, ep: u64) -> Word);
export_shim!(zed_jit_pset_remove_owned => rt_coll_map::zed_jit_pset_remove_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, et: u64, ep: u64) -> Word);
export_shim!(zed_jit_pset_binary_owned => rt_coll_map::zed_jit_pset_binary_owned : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_bytes_make_owned => rt_coll_seq::zed_jit_bytes_make_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_bytes_get => rt_coll_seq::zed_jit_bytes_get : (c: *mut RtContext, a: *const AtomTable, bt: u64, bp: u64, it: u64, ip: u64) -> Word);
export_shim!(zed_jit_bytes_slice_owned => rt_coll_seq::zed_jit_bytes_slice_owned : (c: *mut RtContext, a: *const AtomTable, bt: u64, bp: u64, st: u64, sp: u64, et: u64, ep: u64) -> Word);
export_shim!(zed_jit_bytes_concat_owned => rt_coll_seq::zed_jit_bytes_concat_owned : (c: *mut RtContext, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_range_make_owned => rt_coll_seq::zed_jit_range_make_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, et: u64, ep: u64, i: u8) -> Word);
export_shim!(zed_jit_range_make_open_owned => rt_coll_seq::zed_jit_range_make_open_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_range_get => rt_coll_seq::zed_jit_range_get : (c: *mut RtContext, a: *const AtomTable, rt: u64, rp: u64, it: u64, ip: u64) -> Word);
export_shim!(zed_jit_range_contains => rt_coll_seq::zed_jit_range_contains : (c: *mut RtContext, a: *const AtomTable, rt: u64, rp: u64, vt: u64, vp: u64) -> Word);
export_shim!(zed_jit_range_slice_owned => rt_coll_seq::zed_jit_range_slice_owned : (c: *mut RtContext, a: *const AtomTable, rt: u64, rp: u64, st: u64, sp: u64, et: u64, ep: u64) -> Word);
export_shim!(zed_jit_record_take_owned => rt_restitute::zed_jit_record_take_owned : (c: *mut RtContext, a: *const AtomTable, rt: u64, rp: u64, f: u32) -> Word);
export_shim!(zed_jit_tuple_take_owned => rt_restitute::zed_jit_tuple_take_owned : (c: *mut RtContext, a: *const AtomTable, tt: u64, tp: u64, i: usize) -> Word);
export_shim!(zed_jit_record_refill_owned => rt_restitute::zed_jit_record_refill_owned : (c: *mut RtContext, rt: u64, rp: u64, f: u32, vt: u64, vp: u64) -> ());
export_shim!(zed_jit_tuple_refill_owned => rt_restitute::zed_jit_tuple_refill_owned : (c: *mut RtContext, tt: u64, tp: u64, i: usize, vt: u64, vp: u64) -> ());
export_shim!(zed_jit_pvec_set_restitute => rt_restitute::zed_jit_pvec_set_restitute : (c: *mut RtContext, a: *const AtomTable, m: u64, at: u64, ap: u64, it: u64, ip: u64, vt: u64, vp: u64) -> Word);
export_shim!(zed_jit_pvec_pop_restitute => rt_restitute::zed_jit_pvec_pop_restitute : (c: *mut RtContext, a: *const AtomTable, m: u64, at: u64, ap: u64) -> Word);
export_shim!(zed_jit_seq_make_owned => rt_join_seq::zed_jit_seq_make_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_seq_concat_owned => rt_join_seq::zed_jit_seq_concat_owned : (c: *mut RtContext, a: *const AtomTable, lt: u64, lp: u64, rt: u64, rp: u64) -> Word);
export_shim!(zed_jit_seq_slice_owned => rt_join_seq::zed_jit_seq_slice_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, a1t: u64, a1p: u64, a2t: u64, a2p: u64) -> Word);
export_shim!(zed_jit_seq_slice_by_key_owned => rt_join_seq::zed_jit_seq_slice_by_key_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_seq_sort_owned => rt_join_seq::zed_jit_seq_sort_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_seq_chunk_by_owned => rt_join_seq::zed_jit_seq_chunk_by_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, ft: u64, fp: u64) -> Word);
export_shim!(zed_jit_seq_range_summary_hinted_owned => rt_join_summary::zed_jit_seq_range_summary_hinted_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, a1t: u64, a1p: u64, a2t: u64, a2p: u64, h: u8) -> Word);
export_shim!(zed_jit_seq_ordered_values_owned => rt_join_seq::zed_jit_seq_ordered_values_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64) -> Word);
export_shim!(zed_jit_discard_owned => rt_discard::zed_jit_discard_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, ft: u64, fp: u64, fl: u8) -> Word);
export_shim!(zed_jit_prefix_scan_owned => rt_join_scan::zed_jit_prefix_scan_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_join3_owned => rt_join_ops::zed_jit_join3_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_join_diff_owned => rt_join_ops::zed_jit_join_diff_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, nt: u64, np: u64, mt: u64, mp: u64) -> Word);
export_shim!(zed_jit_join_nway_owned => rt_join_ops::zed_jit_join_nway_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_reindex_owned => rt_remap::zed_jit_reindex_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_reindex_nested_owned => rt_remap_nested::zed_jit_reindex_nested_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize, id: u32, od: u32) -> Word);
export_shim!(zed_jit_group_owned => rt_remap::zed_jit_group_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, ft: u64, fp: u64) -> Word);
export_shim!(zed_jit_map_inverse_owned => rt_remap::zed_jit_map_inverse_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64) -> Word);
export_shim!(zed_jit_map_image_owned => rt_remap::zed_jit_map_image_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64) -> Word);
export_shim!(zed_jit_classes_owned => rt_remap::zed_jit_classes_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, m: u8) -> Word);
export_shim!(zed_jit_str_from_codepoint_owned => rt_str::zed_jit_str_from_codepoint_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64) -> Word);
export_shim!(zed_jit_str_char_at_owned => rt_str::zed_jit_str_char_at_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, it: u64, ip: u64) -> Word);
export_shim!(zed_jit_str_slice_owned => rt_str::zed_jit_str_slice_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, lot: u64, lop: u64, hit: u64, hip: u64) -> Word);
export_shim!(zed_jit_str_byte_at => rt_str::zed_jit_str_byte_at : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, it: u64, ip: u64) -> Word);
export_shim!(zed_jit_str_len => rt_str::zed_jit_str_len : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_byte_len => rt_str::zed_jit_str_byte_len : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_bytes_owned => rt_str::zed_jit_str_bytes_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_from_bytes_owned => rt_str::zed_jit_str_from_bytes_owned : (c: *mut RtContext, a: *const AtomTable, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_cast_to_int_owned => rt_cast_str::zed_jit_cast_to_int_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_cast_to_f64 => rt_cast_str::zed_jit_cast_to_f64 : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_cast_to_f32 => rt_cast_str::zed_jit_cast_to_f32 : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_cast_float_format => rt_low_float::zed_jit_cast_float_format : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, ft: u64, fp: u64) -> Word);
export_shim!(zed_jit_cast_to_str_owned => rt_cast_str::zed_jit_cast_to_str_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, f: u8) -> Word);
export_shim!(zed_jit_str_codepoints_owned => rt_cast_str::zed_jit_str_codepoints_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_split_owned => rt_cast_str::zed_jit_str_split_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, dt: u64, dp: u64) -> Word);
export_shim!(zed_jit_str_lower_owned => rt_cast_str::zed_jit_str_lower_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_upper_owned => rt_cast_str::zed_jit_str_upper_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_trim_owned => rt_cast_str::zed_jit_str_trim_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_par_fold_bigint_fallback => rt_par_fold::zed_jit_par_fold_bigint_fallback : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, op: u8, ea: u8) -> Word);
export_shim!(zed_jit_type_test => rt_type_test::zed_jit_type_test : (c: *const RtContext, p: *const u8, l: usize, wt: u64, wp: u64) -> u8);
export_shim!(zed_jit_linalg_dyn_f64 => rt_linalg::zed_jit_linalg_dyn_f64 : (c: *mut RtContext, a: *const AtomTable, kf: usize, op: u32, da: u32, sa: u32, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_linalg_tiled_gemm_f64 => rt_linalg::zed_jit_linalg_tiled_gemm_f64 : (c: *mut RtContext, a: *const AtomTable, kf: usize, sf: usize, m: i64, k: i64, n: i64, da: u32, at: u64, ap: u64, bt: u64, bp: u64) -> Word);

#[expect(unsafe_code, reason = "exporting unmangled C-ABI AOT arithmetic helper")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_jit_i64_div_euclid(a: i64, b: i64) -> i64 {
    rt_arith::zed_jit_i64_div_euclid(a, b)
}

#[expect(unsafe_code, reason = "exporting unmangled C-ABI AOT arithmetic helper")]
#[unsafe(no_mangle)]
pub extern "C" fn zed_jit_i64_rem_pos(a: i64, b: i64) -> i64 {
    rt_arith::zed_jit_i64_rem_pos(a, b)
}

#[expect(unsafe_code, reason = "exporting C-ABI AOT entrypoint driver invoked by generated main")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_aot_run(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    caps_bits: i32,
    output_mode: i32,
    cli_spec: *const rt_cli::AotCliSpec,
    argc: i32,
    argv: *const *const u8,
) -> i32 {
    // SAFETY: Forwarding Cranelift-generated `main(argc, argv)` arguments to `rt_cli::run_aot_entry`.
    unsafe { rt_cli::run_aot_entry(entry, stack_limit, caps_bits, output_mode, cli_spec, argc, argv) }
}

#[expect(unsafe_code, reason = "exporting C-ABI entrypoint for scalar-grant AOT programs")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_aot_run_scalar(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    caps_bits: i32,
    output_mode: i32,
    cli_spec: *const rt_cli::AotCliSpec,
    argc: i32,
    argv: *const *const u8,
) -> i32 {
    // SAFETY: Generated main passes a null or live descriptor.
    let spec = unsafe { cli_spec.as_ref() };
    if spec.is_some_and(|spec| spec.reserved != 0) {
        return 2;
    }
    let caps = rt_cli::scalar_port_caps(caps_bits);
    let limits = zed_rt::MainLimits {
        max_stack_depth: Some(stack_limit),
        ..zed_rt::MainLimits::unbounded()
    };
    // SAFETY: Generated main supplies the matching entry wrapper and valid C argv.
    unsafe { rt_cli::run_aot_with_host(entry, Box::new(zed_rt::ScalarStdPortHost::new(caps)), limits, output_mode, spec, argc, argv) }
}
"#;
