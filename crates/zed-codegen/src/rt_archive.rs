//! Minimal standalone static runtime archive (`libzed_aot_rt.a`) builder and
//! content-addressed cache (`R1-08b` `rt-archive`).
//!
//! Bundles ONLY `zed-rt`, `zed-num`, `num-bigint`, and the shared C-ABI runtime
//! helpers (`rt_shims`, `rt_atoms`, `rt_arith`, `rt_cmp`) plus `zed_aot_run` —
//! ZERO compiler, kernel, ZIR, or Cranelift crates are linked.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_hash::{Domain, Hasher};

use crate::{CodegenError, io_err, link_err};

static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Configuration for locating or building the standalone static runtime archive.
#[derive(Clone, Debug, Default)]
pub struct RuntimeArchiveConfig {
    /// Directory storing cached `zed-aot-rt-<hash>/libzed_aot_rt.a` artifacts.
    pub cache_dir: Option<PathBuf>,
    /// Workspace root containing `Cargo.lock` and `crates/{zed-rt,zed-num,zed-codegen}`.
    pub workspace_root: Option<PathBuf>,
}

/// Handle to a verified standalone `libzed_aot_rt.a` static archive.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeArchive {
    /// Absolute path to the cached `libzed_aot_rt.a` static archive.
    pub archive_path: PathBuf,
    /// Hex BLAKE3 cache key over runtime sources and toolchain version.
    pub cache_key: String,
    /// `true` when reused from cache without invoking `cargo`.
    pub cached_hit: bool,
}

/// Ensures the minimal standalone `libzed_aot_rt.a` archive exists and matches
/// the current runtime sources and `rustc` version, building it offline on miss.
pub fn ensure_runtime_archive(
    config: &RuntimeArchiveConfig,
) -> Result<RuntimeArchive, CodegenError> {
    let ws_root = match &config.workspace_root {
        Some(p) => p.clone(),
        None => default_workspace_root(),
    };
    let cache_root = match &config.cache_dir {
        Some(p) => p.clone(),
        None => ws_root.join("build/cargo/zed-aot-rt"),
    };
    let cargo_toml = render_archive_cargo_toml(&ws_root);
    let lib_rs = render_archive_lib_rs(&ws_root);
    let cache_key = compute_archive_key(&ws_root, &cargo_toml, &lib_rs)?;

    let final_dir = cache_root.join(format!("zed-aot-rt-{}", &cache_key[..16]));
    let final_path = final_dir.join("libzed_aot_rt.a");
    if is_nonempty_file(&final_path) {
        return Ok(RuntimeArchive {
            archive_path: final_path,
            cache_key,
            cached_hit: true,
        });
    }

    build_archive_into(
        &ws_root,
        &cache_root,
        &final_dir,
        &final_path,
        &cargo_toml,
        &lib_rs,
    )?;
    Ok(RuntimeArchive {
        archive_path: final_path,
        cache_key,
        cached_hit: false,
    })
}

fn default_workspace_root() -> PathBuf {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .unwrap_or(manifest_dir)
        .to_path_buf()
}

fn is_nonempty_file(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|m| m.is_file() && m.len() > 0)
}

fn compute_archive_key(
    ws_root: &Path,
    cargo_toml: &str,
    lib_rs: &str,
) -> Result<String, CodegenError> {
    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_str("zed-aot-rt-v1");
    let rustc_ver = Command::new("rustc")
        .arg("--version")
        .output()
        .map_err(io_err)?;
    hasher.write_bytes(&rustc_ver.stdout);
    hasher.write_str(cargo_toml);
    hasher.write_str(lib_rs);

    let dirs = [
        ws_root.join("crates/zed-rt/src"),
        ws_root.join("crates/zed-num/src"),
    ];
    for dir in &dirs {
        hash_sorted_rs_dir(&mut hasher, dir)?;
    }
    for rel in [
        "crates/zed-codegen/src/rt_shims.rs",
        "crates/zed-codegen/src/rt_atoms.rs",
        "crates/zed-codegen/src/rt_arith.rs",
        "crates/zed-codegen/src/rt_cmp.rs",
        "crates/zed-codegen/src/rt_coll.rs",
        "crates/zed-codegen/src/rt_coll_seq.rs",
        "crates/zed-codegen/src/rt_coll_map.rs",
        "crates/zed-codegen/src/rt_restitute.rs",
    ] {
        let p = ws_root.join(rel);
        let bytes = fs::read(&p).map_err(io_err)?;
        hasher.write_str(rel);
        hasher.write_bytes(&bytes);
    }
    Ok(hasher.finish().to_hex())
}

fn hash_sorted_rs_dir(hasher: &mut Hasher, dir: &Path) -> Result<(), CodegenError> {
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(dir).map_err(io_err)? {
        let p = entry.map_err(io_err)?.path();
        if p.extension().is_some_and(|e| e == "rs") {
            paths.push(p);
        }
    }
    paths.sort();
    for p in paths {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or_default();
        let bytes = fs::read(&p).map_err(io_err)?;
        hasher.write_str(name);
        hasher.write_bytes(&bytes);
    }
    Ok(())
}

fn build_archive_into(
    ws_root: &Path,
    cache_root: &Path,
    final_dir: &Path,
    final_path: &Path,
    cargo_toml: &str,
    lib_rs: &str,
) -> Result<(), CodegenError> {
    let pid = std::process::id();
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let stage = cache_root.join(format!("stage-{pid}-{seq}"));
    let _ = fs::remove_dir_all(&stage);
    fs::create_dir_all(stage.join("src")).map_err(io_err)?;
    for (rel, body) in [("Cargo.toml", cargo_toml), ("src/lib.rs", lib_rs)] {
        fs::write(stage.join(rel), body).map_err(io_err)?;
    }
    fs::copy(ws_root.join("Cargo.lock"), stage.join("Cargo.lock")).map_err(io_err)?;

    let target_dir = stage.join("target");
    let out = Command::new("cargo")
        .args(["build", "--offline", "--release", "--lib"])
        .current_dir(&stage)
        .env("CARGO_TARGET_DIR", &target_dir)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("LLVM_PROFILE_FILE")
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .output()
        .map_err(link_err)?;

    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let _ = fs::remove_dir_all(&stage);
        return Err(link_err(format!("runtime archive build failed:\n{stderr}")));
    }

    let built = target_dir.join("release/libzed_aot_rt.a");
    fs::create_dir_all(final_dir).map_err(io_err)?;
    let tmp_dst = final_dir.join(format!("libzed_aot_rt.a.tmp.{pid}.{seq}"));
    fs::copy(&built, &tmp_dst).map_err(io_err)?;
    fs::rename(&tmp_dst, final_path).map_err(io_err)?;
    let _ = fs::remove_dir_all(&stage);
    Ok(())
}

fn render_archive_cargo_toml(ws_root: &Path) -> String {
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
opt-level = "s"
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

const ARCHIVE_ABI_PREFIX: &str = r#"//! Generated standalone AOT runtime archive crate (zero compiler/kernel deps).

pub mod abi_map {
    pub const INTERNAL_RAT_TAG: u32 = u32::MAX - 1;
    pub const INTERNAL_BYTES_TAG: u32 = u32::MAX - 2;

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
    }
}
"#;

const ARCHIVE_SHIMS_SUFFIX: &str = r#"
use std::io::Write as _;
use zed_rt::{PortCaps, RtContext, StdPortHost, Word, abi};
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

export_shim!(zed_jit_tuple_new_owned => rt_shims::zed_jit_tuple_new_owned : (c: *mut RtContext, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_tuple_reuse_owned => rt_shims::zed_jit_tuple_reuse_owned : (c: *mut RtContext, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_tuple_get_owned => rt_shims::zed_jit_tuple_get_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, i: usize) -> Word);
export_shim!(zed_jit_array_new_owned => rt_shims::zed_jit_array_new_owned : (c: *mut RtContext, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_array_reuse_owned => rt_shims::zed_jit_array_reuse_owned : (c: *mut RtContext, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_array_get_owned => rt_shims::zed_jit_array_get_owned : (c: *mut RtContext, a: *const AtomTable, ct: u64, cp: u64, it: u64, ip: u64) -> Word);
export_shim!(zed_jit_array_get_unchecked_owned => rt_shims::zed_jit_array_get_unchecked_owned : (c: *mut RtContext, at: u64, ap: u64, i: i64) -> Word);
export_shim!(zed_jit_array_slice_owned => rt_shims::zed_jit_array_slice_owned : (c: *mut RtContext, a: *const AtomTable, at: u64, ap: u64, st: u64, sp: u64, et: u64, ep: u64) -> Word);
export_shim!(zed_jit_len => rt_shims::zed_jit_len : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_atom_wrap_owned => rt_atoms::zed_jit_atom_wrap_owned : (c: *mut RtContext, id: u32, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_atom_wrap_reuse_owned => rt_atoms::zed_jit_atom_wrap_reuse_owned : (c: *mut RtContext, ot: u64, op: u64, id: u32, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_atom_tag => rt_atoms::zed_jit_atom_tag : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_atom_payload_owned => rt_atoms::zed_jit_atom_payload_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64) -> Word);
export_shim!(zed_jit_atom_is => rt_atoms::zed_jit_atom_is : (c: *mut RtContext, wt: u64, wp: u64, id: u32) -> u8);
export_shim!(zed_jit_user_atom_id => rt_atoms::zed_jit_user_atom_id : (c: *mut RtContext, wt: u64, wp: u64) -> i64);
export_shim!(zed_jit_record_make_owned => rt_atoms::zed_jit_record_make_owned : (c: *mut RtContext, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_record_make_reuse_owned => rt_atoms::zed_jit_record_make_reuse_owned : (c: *mut RtContext, ot: u64, op: u64, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_record_get_owned => rt_atoms::zed_jit_record_get_owned : (c: *mut RtContext, a: *const AtomTable, wt: u64, wp: u64, f: u32) -> Word);
export_shim!(zed_jit_record_with_owned => rt_atoms::zed_jit_record_with_owned : (c: *mut RtContext, a: *const AtomTable, bt: u64, bp: u64, f: u32, vt: u64, vp: u64) -> Word);
export_shim!(zed_jit_closure_new_owned => rt_atoms::zed_jit_closure_new_owned : (c: *mut RtContext, fp: usize, ar: u16, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_closure_reuse_owned => rt_atoms::zed_jit_closure_reuse_owned : (c: *mut RtContext, ot: u64, op: u64, fp: usize, ar: u16, p: *const Word, l: usize) -> Word);
export_shim!(zed_jit_drop_words => rt_atoms::zed_jit_drop_words : (c: *mut RtContext, p: *const Word, l: usize) -> ());
export_shim!(zed_jit_const_bytes => rt_atoms::zed_jit_const_bytes : (c: *mut RtContext, p: *const u8, l: usize) -> Word);
export_shim!(zed_jit_const_bigint => rt_arith::zed_jit_const_bigint : (c: *mut RtContext, s: i8, p: *const u8, l: usize) -> Word);
export_shim!(zed_jit_const_rat => rt_arith::zed_jit_const_rat : (c: *mut RtContext, p: *const u8, l: usize) -> Word);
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
) -> i32 {
    let caps = PortCaps {
        stdin: (caps_bits & 1) != 0,
        stdout: (caps_bits & 2) != 0,
        stderr: (caps_bits & 4) != 0,
        clock: (caps_bits & 8) != 0,
        ..PortCaps::default()
    };
    let mut ctx = RtContext::new(stack_limit).with_ports(Box::new(StdPortHost::new(caps)));
    // SAFETY: `entry` is the Cranelift-emitted `zed_entry_*` C-ABI wrapper in the linked executable.
    let ret = unsafe { entry(&raw mut ctx, std::ptr::null(), 0) };
    let mut exit_code: i32 = 0;
    if output_mode == 1 {
        let formatted = rt_cmp::format_word_canonical(&ctx, ret);
        let _ = writeln!(std::io::stdout(), "{formatted}");
    } else if output_mode == 2 {
        if let Some(n) = ret.as_int() {
            exit_code = n as i32;
        } else if rt_shims::user_atom_id_of(&ctx, ret).is_some() {
            exit_code = 1;
        }
    }
    let _ = ctx.heap.dec_rc(ret);
    if ctx.heap.live_objects() != 0 {
        return 2;
    }
    exit_code
}
"#;

fn render_archive_lib_rs(ws_root: &Path) -> String {
    let cg_src = ws_root.join("crates/zed-codegen/src");
    let shims = cg_src.join("rt_shims.rs");
    let atoms = cg_src.join("rt_atoms.rs");
    let arith = cg_src.join("rt_arith.rs");
    let cmp = cg_src.join("rt_cmp.rs");
    let coll = cg_src.join("rt_coll.rs");
    let coll_seq = cg_src.join("rt_coll_seq.rs");
    let coll_map = cg_src.join("rt_coll_map.rs");
    let restitute = cg_src.join("rt_restitute.rs");
    format!(
        "{ARCHIVE_ABI_PREFIX}\n#[path = {:?}]\nmod rt_shims;\n#[path = {:?}]\nmod rt_atoms;\n#[path = {:?}]\nmod rt_arith;\n#[path = {:?}]\nmod rt_cmp;\n#[path = {:?}]\nmod rt_coll;\n#[path = {:?}]\nmod rt_coll_seq;\n#[path = {:?}]\nmod rt_coll_map;\n#[path = {:?}]\nmod rt_restitute;\n{ARCHIVE_SHIMS_SUFFIX}",
        shims.display().to_string(),
        atoms.display().to_string(),
        arith.display().to_string(),
        cmp.display().to_string(),
        coll.display().to_string(),
        coll_seq.display().to_string(),
        coll_map.display().to_string(),
        restitute.display().to_string(),
    )
}
