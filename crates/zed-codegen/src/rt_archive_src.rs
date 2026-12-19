//! Generated `Cargo.toml` and `src/lib.rs` templates for the standalone AOT
//! runtime static archive (`libzed_aot_rt.a`).

use crate::rt_archive_abi::ARCHIVE_ABI_PREFIX;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// Minimum host total RAM (KiB) required for monolithic `lto = "fat"` archive builds.
const FAT_LTO_MIN_TOTAL_KIB: u64 = 12 * 1024 * 1024;
/// Minimum host available RAM (KiB) required for monolithic `lto = "fat"` archive builds.
const FAT_LTO_MIN_AVAIL_KIB: u64 = 3 * 1024 * 1024;

/// Returns `true` when `ZED_AOT_RT_LOW_MEM` is enabled or host RAM is constrained
/// (`< 12 GiB` total or `< 3 GiB` available on Linux `/proc/meminfo`), switching
/// `libzed_aot_rt.a` from monolithic `lto = "fat"` / `cgu = 1` to `lto = "thin"` /
/// `cgu = 4` so nested archive builds fit comfortably inside 8 GiB / 0-swap VMs.
pub(crate) fn low_mem_archive_mode() -> bool {
    if let Ok(val) = std::env::var("ZED_AOT_RT_LOW_MEM") {
        let v = val.trim();
        if v == "1" || v.eq_ignore_ascii_case("true") {
            return true;
        }
        if v == "0" || v.eq_ignore_ascii_case("false") {
            return false;
        }
    }
    let Ok(meminfo) = std::fs::read_to_string("/proc/meminfo") else {
        return false;
    };
    let mut total_kib: Option<u64> = None;
    let mut avail_kib: Option<u64> = None;
    for line in meminfo.lines() {
        if let Some(rest) = line.strip_prefix("MemTotal:") {
            total_kib = rest.split_whitespace().next().and_then(|s| s.parse().ok());
        } else if let Some(rest) = line.strip_prefix("MemAvailable:") {
            avail_kib = rest.split_whitespace().next().and_then(|s| s.parse().ok());
        }
    }
    total_kib.is_some_and(|t| t < FAT_LTO_MIN_TOTAL_KIB)
        || avail_kib.is_some_and(|a| a < FAT_LTO_MIN_AVAIL_KIB)
}

/// Resolves the default `libzed_aot_rt.a` cache directory, honoring `ZED_AOT_RT_CACHE_DIR`
/// so multiple sibling workers on one VM can share a single cached archive.
pub(crate) fn env_archive_cache_dir(ws_root: &Path) -> PathBuf {
    if let Some(val) = std::env::var_os("ZED_AOT_RT_CACHE_DIR")
        && !val.is_empty()
    {
        return PathBuf::from(val);
    }
    ws_root.join("build/cargo/zed-aot-rt")
}

/// Canonical list of `zed-codegen` runtime shim modules embedded into
/// `libzed_aot_rt.a` and hashed into its content-addressed cache key.
pub const ARCHIVE_RT_MODULES: &[&str] = &[
    "rt_shims",
    "rt_pair",
    "rt_atoms",
    "rt_atoms_hole",
    "rt_cli",
    "rt_cli_pure",
    "rt_arith",
    "rt_arith_fast",
    "rt_arith_slim",
    "rt_cmp",
    "rt_coll",
    "rt_coll_seq",
    "rt_coll_map",
    "rt_coll_part_win",
    "rt_coll_part_win_dedup",
    "rt_coll_part_win_seq",
    "rt_discard",
    "rt_restitute",
    "rt_ump_fast_shims",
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
    "rt_str_eq",
    "rt_cast_str",
    "rt_cast_str_norm",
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
    let (lto_mode, cgu) = if low_mem_archive_mode() {
        ("thin", 4u32)
    } else {
        ("fat", 1u32)
    };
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
lto = "{lto_mode}"
codegen-units = {cgu}
panic = "abort"
strip = "debuginfo"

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
use zed_rt::{RtContext, Word};
use abi_map::AtomTable;

// Every `zed_rt_*` C-ABI entrypoint is a `#[no_mangle] pub extern "C"` item of
// `zed-rt`, which a `staticlib` exports without any retention table. Fat LTO
// keeps them as per-function sections, and `ld.lld --gc-sections` strips every
// runtime symbol the linked object does not reference.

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
export_shim!(zed_jit_tuple_pair_new_owned => rt_pair::zed_jit_tuple_pair_new_owned : (c: *mut RtContext, a: *const AtomTable, t0: u64, p0: u64, t1: u64, p1: u64) -> Word);
export_shim!(zed_jit_niched_pair_alloc => rt_pair::zed_jit_niched_pair_alloc : (c: *mut RtContext, l: u64, r: u64) -> u64);
export_shim!(zed_jit_niched_pair_reuse => rt_pair::zed_jit_niched_pair_reuse : (c: *mut RtContext, o: u64, l: u64, r: u64) -> u64);
export_shim!(zed_jit_niched_pair_drop => rt_pair::zed_jit_niched_pair_drop : (c: *mut RtContext, r: u64) -> ());
export_shim!(zed_jit_niched_pair_to_word => rt_pair::zed_jit_niched_pair_to_word : (c: *mut RtContext, a: *const AtomTable, r: u64, s: u32) -> Word);
export_shim!(zed_jit_word_to_niched_pair => rt_pair::zed_jit_word_to_niched_pair : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, s: u32) -> u64);
export_shim!(zed_jit_tuple_reuse_owned => rt_shims::zed_jit_tuple_reuse_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_tuple_get_owned => rt_shims::zed_jit_tuple_get_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, i: usize) -> Word);
export_shim!(zed_jit_array_new_owned => rt_shims::zed_jit_array_new_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_array_with_capacity_owned => rt_coll_seq::zed_jit_array_with_capacity_owned : (c: *mut RtContext, a: *const AtomTable, k: i64, cap: i64) -> Word);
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
export_shim!(zed_jit_prim_str_concat => rt_arith_slim::zed_jit_prim_str_concat : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_prim_int_addsub => rt_arith_slim::zed_jit_prim_int_addsub : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_prim_int_mul => rt_arith_slim::zed_jit_prim_int_mul : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_prim_int_divmod => rt_arith_slim::zed_jit_prim_int_divmod : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_prim_f64_bin => rt_arith_slim::zed_jit_prim_f64_bin : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_prim_eq => rt_arith_slim::zed_jit_prim_eq : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_prim_ord => rt_arith_slim::zed_jit_prim_ord : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_prim_int_ord => rt_arith_slim::zed_jit_prim_int_ord : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_prim_f64_ord => rt_arith_slim::zed_jit_prim_f64_ord : (c: *mut RtContext, op: u32, a: *const AtomTable, at: u64, ap: u64, bt: u64, bp: u64) -> Word);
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
export_shim!(zed_jit_tuple_reuse_unique_owned => rt_ump_fast_shims::zed_jit_tuple_reuse_unique_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_record_make_reuse_unique_owned => rt_ump_fast_shims::zed_jit_record_make_reuse_unique_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_atom_wrap_reuse_unique_owned => rt_ump_fast_shims::zed_jit_atom_wrap_reuse_unique_owned : (c: *mut RtContext, a: *const AtomTable, ot: u64, op: u64, id: u32, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_tuple_take_unique_owned => rt_ump_fast_shims::zed_jit_tuple_take_unique_owned : (c: *mut RtContext, a: *const AtomTable, tt: u64, tp: u64, i: usize) -> Word);
export_shim!(zed_jit_record_take_unique_owned => rt_ump_fast_shims::zed_jit_record_take_unique_owned : (c: *mut RtContext, a: *const AtomTable, rt: u64, rp: u64, f: u32) -> Word);
export_shim!(zed_jit_drop_residual_unique_owned => rt_ump_fast_shims::zed_jit_drop_residual_unique_owned : (c: *mut RtContext, at: u64, ap: u64, m: u64) -> ());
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
export_shim!(zed_jit_coll_part_win_owned => rt_coll_part_win::zed_jit_coll_part_win_owned : (c: *mut RtContext, a: *const AtomTable, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_str_from_codepoint_owned => rt_str::zed_jit_str_from_codepoint_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64) -> Word);
export_shim!(zed_jit_str_char_at_owned => rt_str::zed_jit_str_char_at_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, it: u64, ip: u64) -> Word);
export_shim!(zed_jit_str_slice_owned => rt_str::zed_jit_str_slice_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, lot: u64, lop: u64, hit: u64, hip: u64) -> Word);
export_shim!(zed_jit_str_byte_at => rt_str::zed_jit_str_byte_at : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, it: u64, ip: u64) -> Word);
export_shim!(zed_jit_str_len => rt_str::zed_jit_str_len : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_byte_len => rt_str::zed_jit_str_byte_len : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_bytes_owned => rt_str::zed_jit_str_bytes_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_from_bytes_owned => rt_str::zed_jit_str_from_bytes_owned : (c: *mut RtContext, a: *const AtomTable, bt: u64, bp: u64) -> Word);
export_shim!(zed_jit_str_eq_static => rt_str_eq::zed_jit_str_eq_static : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, p: *const u8, l: usize) -> Word);
export_shim!(zed_jit_cast_to_int_owned => rt_cast_str::zed_jit_cast_to_int_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_cast_to_f64 => rt_cast_str::zed_jit_cast_to_f64 : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_cast_to_f32 => rt_cast_str::zed_jit_cast_to_f32 : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_cast_float_format => rt_low_float::zed_jit_cast_float_format : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, ft: u64, fp: u64) -> Word);
export_shim!(zed_jit_cast_to_str_owned => rt_cast_str::zed_jit_cast_to_str_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, f: u8) -> Word);
export_shim!(zed_jit_str_codepoints_owned => rt_cast_str::zed_jit_str_codepoints_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_split_owned => rt_cast_str::zed_jit_str_split_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64, dt: u64, dp: u64) -> Word);
export_shim!(zed_jit_str_join_owned => rt_cast_str::zed_jit_str_join_owned : (c: *mut RtContext, a: *const AtomTable, at: u64, ap: u64, dt: u64, dp: u64) -> Word);
export_shim!(zed_jit_str_lower_owned => rt_cast_str::zed_jit_str_lower_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_upper_owned => rt_cast_str::zed_jit_str_upper_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_trim_owned => rt_cast_str::zed_jit_str_trim_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_nfc_owned => rt_cast_str_norm::zed_jit_str_nfc_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_nfd_owned => rt_cast_str_norm::zed_jit_str_nfd_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_nfkc_owned => rt_cast_str_norm::zed_jit_str_nfkc_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_str_nfkd_owned => rt_cast_str_norm::zed_jit_str_nfkd_owned : (c: *mut RtContext, a: *const AtomTable, st: u64, sp: u64) -> Word);
export_shim!(zed_jit_par_fold_bigint_fallback => rt_par_fold::zed_jit_par_fold_bigint_fallback : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, op: u8, ea: u8) -> Word);
export_shim!(zed_jit_fold_bigint_fallback_serial => rt_par_fold::zed_jit_fold_bigint_fallback_serial : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, op: u8, ea: u8) -> Word);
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

#[expect(unsafe_code, reason = "exporting C-ABI entrypoint for pure 0-arg AOT programs")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_aot_run_pure(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    _caps_bits: i32,
    output_mode: i32,
    _cli_spec: *const rt_cli::AotCliSpec,
    _argc: i32,
    _argv: *const *const u8,
) -> i32 {
    // SAFETY: Generated main supplies a valid 0-arg entry wrapper for a pure program.
    unsafe { rt_cli_pure::run_aot_pure(entry, stack_limit, output_mode) }
}

#[expect(unsafe_code, reason = "exporting C-ABI entrypoint for stdout/CLI scalar-return AOT programs")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_aot_run_stdout_imm(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    caps_bits: i32,
    output_mode: i32,
    cli_spec: *const rt_cli::AotCliSpec,
    argc: i32,
    argv: *const *const u8,
) -> i32 {
    // SAFETY: Generated main supplies a valid entry wrapper, optional AotCliSpec, and C argv.
    unsafe { rt_cli_pure::run_aot_stdout_imm(entry, stack_limit, caps_bits, output_mode, cli_spec, argc, argv) }
}

#[expect(unsafe_code, reason = "exporting C-ABI entrypoint for pure scalar-return AOT programs")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_aot_run_pure_imm(
    entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word,
    stack_limit: u32,
    _caps_bits: i32,
    output_mode: i32,
    _cli_spec: *const rt_cli::AotCliSpec,
    _argc: i32,
    _argv: *const *const u8,
) -> i32 {
    // SAFETY: Generated main supplies a valid 0-arg entry wrapper with slim scalar return.
    unsafe { rt_cli_pure::run_aot_pure_imm(entry, stack_limit, output_mode) }
}
"#;
