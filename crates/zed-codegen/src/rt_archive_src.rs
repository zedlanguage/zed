//! Generated `Cargo.toml` and `src/lib.rs` templates for the standalone AOT
//! runtime static archive (`libzed_aot_rt.a`).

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
    "rt_str",
    "rt_cast_str",
    "rt_par_fold",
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
lto = "thin"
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

const ARCHIVE_ABI_PREFIX: &str = r#"//! Generated standalone AOT runtime archive crate (zero compiler/kernel deps).

pub mod abi_map {
    pub const INTERNAL_RAT_TAG: u32 = u32::MAX - 1;
    pub const INTERNAL_BYTES_TAG: u32 = u32::MAX - 2;
    pub const INTERNAL_MULTI_PAYLOAD_TAG: u32 = u32::MAX - 3;
    pub const INTERNAL_INTERVAL_SET_TAG: u32 = u32::MAX - 4;
    pub const F32_OP_FLAG: u32 = 1 << 8;

    #[repr(C)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct AtomTable {
        pub div_by_zero: u32,
        pub int_overflow: u32,
        pub out_of_bounds: u32,
        pub invalid: u32,
        pub stack_overflow: u32,
        pub type_mismatch: u32,
        pub arity_mismatch: u32,
        pub alloc_failed: u32,
        pub errs: u32,
        pub stderr_port: u32,
        pub not_found: u32,
        pub empty: u32,
        pub invalid_utf8: u32,
        pub timeout: u32,
        pub permission_denied: u32,
        pub io_error: u32,
        pub replay_mismatch: u32,
        pub invalid_limit: u32,
        pub stdout_port: u32,
        pub stdin_port: u32,
        pub stdio_port: u32,
        pub clock_port: u32,
        pub assert_empty: u32,
        pub none: u32,
        pub left: u32,
        pub right: u32,
        pub removed: u32,
        pub changed: u32,
        pub added: u32,
        pub collision: u32,
        pub boundary: u32,
        pub fuel_exhausted: u32,
        pub bad_encoding: u32,
        pub not_finite: u32,
    }
}
"#;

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
        43 => abi::zed_rt_codec_apply as *const () as usize,
        42 => abi::zed_rt_ctx_new_with_limits as *const () as usize,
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
export_shim!(zed_jit_cast_to_str_owned => rt_cast_str::zed_jit_cast_to_str_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, f: u8) -> Word);
export_shim!(zed_jit_str_codepoints_owned => rt_cast_str::zed_jit_str_codepoints_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_split_owned => rt_cast_str::zed_jit_str_split_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, dt: u64, dp: u64) -> Word);
export_shim!(zed_jit_str_lower_owned => rt_cast_str::zed_jit_str_lower_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_upper_owned => rt_cast_str::zed_jit_str_upper_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_trim_owned => rt_cast_str::zed_jit_str_trim_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_par_fold_bigint_fallback => rt_par_fold::zed_jit_par_fold_bigint_fallback : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, op: u8, ea: u8) -> Word);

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
    // SAFETY: Generated main supplies the matching entry wrapper and valid C argv.
    unsafe { rt_cli::run_aot_with_caps(entry, stack_limit, caps, output_mode, spec, argc, argv) }
}
"#;
