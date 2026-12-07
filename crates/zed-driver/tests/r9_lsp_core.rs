//! End-to-end verification suite for `R9-01a/lsp-core`:
//! Self-hosted incremental dirty-cone LSP server (`zed/tooling/lsp_core.zed`),
//! Adapton dirty-cone `CompileDag` (`zed/tooling/lsp_core/dag.zed`), and
//! Patchable `UnitImage` + Prelinked-Host Fast Dev Link (`zed/tooling/lsp_core/unit_image.zed`).
//!
//! Verifies:
//! 1. All 3 `.zed` modules parse with zero errors, round-trip idempotently through
//!    `format_source`, and pass `zed-check` under default `CheckConfig::UNIFORM_BLOCKS`;
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE Residual JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols across defined and undefined ELF
//!    symbols, `0` host rpaths, `live_objects() == 0`) on each module AND their full
//!    end-to-end composition;
//! 3. Live native JIT oracle verification matching all 20 `zed_rt_*` runtime symbols
//!    and arities against `crates/zed-codegen/src/rt_symbols.rs`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    compile_source, format_source, format_word_surface, inspect_elf64, verify_differential,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const LSP_MODULES: &[&str] = &[
    "zed/tooling/lsp_core/dag.zed",
    "zed/tooling/lsp_core/unit_image.zed",
    "zed/tooling/lsp_core.zed",
];

const EXPECTED_RT_SYMBOLS: &[(&str, i64)] = &[
    ("zed_rt_inc_rc", 3),
    ("zed_rt_dec_rc", 3),
    ("zed_rt_promote_rc_atomic", 3),
    ("zed_rt_inc_rc_atomic", 3),
    ("zed_rt_dec_rc_atomic", 3),
    ("zed_rt_stack_enter", 1),
    ("zed_rt_stack_leave", 1),
    ("zed_rt_fuel_enter", 3),
    ("zed_rt_fuel_exit", 2),
    ("zed_rt_str_new", 3),
    ("zed_rt_str_concat", 5),
    ("zed_rt_closure_fn_ptr", 3),
    ("zed_rt_closure_capture", 4),
    ("zed_rt_port_stdout_write", 3),
    ("zed_rt_port_stderr_write", 3),
    ("zed_rt_port_stdin_read_line", 1),
    ("zed_rt_port_clock_monotonic_ns", 1),
    ("zed_rt_par_bool_run", 6),
    ("zed_rt_par_bool_combine_full_scan", 4),
    ("zed_rt_ctx_is_cancelled", 1),
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_lsp_core_{tag_name}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn bytes_lit(raw: &[u8]) -> String {
    let mut s = String::from("Bytes(");
    for (i, &b) in raw.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&b.to_string());
    }
    s.push(')');
    s
}

fn compile_checked_default(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "zed-check errors in `{name}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn assert_4way_and_elf_audit(tag: &str, full_src: &str, expected: &str) -> TestRes {
    let unit = compile_checked_default(&format!("{tag}.zed"), full_src)?;
    let rep = verify_differential(tag, full_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    eprintln!(
        "[r9_lsp_core] {tag}: 4-way + ELF audit PASS canonical={} aot_bytes={}",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(())
}

#[test]
fn r9_lsp_core_all_3_modules_parse_format_and_check_cleanly() -> TestRes {
    for (idx, &rel) in LSP_MODULES.iter().enumerate() {
        let src = read_zed_file(rel)?;
        assert!(!src.is_empty(), "empty module {rel}");
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(idx as u32 + 1), &src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "parse errors in `{rel}`: {:?}",
            parsed.errors
        );
        let fmt1 = format_source(rel, &src)?;
        let fmt2 = format_source(rel, &fmt1.formatted)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not idempotent on `{rel}`"
        );
        let with_stub = format!("{src}\n\nmain() -> int = 0;\n");
        let _ = compile_checked_default(rel, &with_stub)?;
    }
    Ok(())
}

const DAG_DRIVER_MAIN: &str = r#"
main() -> (int, int, int, int, int, bool) = {
    local ws0 = dag_build_workspace_linear(16);
    local v0 = dag_validate(ws0);

    // 1. No-op edit (identical body & iface) -> 0 evaluated, 1 cutoff.
    local e_noop = dag_apply_edit(ws0, 0, 11, 101, dom_all());
    // 2. Body-only private edit -> Adapton early cutoff at unit 0 (1 evaluated, 0 downstream).
    local e_body = dag_apply_edit(e_noop.dag, 0, 999, 101, dom_all());
    // 3. Domain-layer isolated edit (congruence=4 only): skips interval-only node 1, evaluates {0,2,3}.
    local e_dom = dag_apply_edit(e_body.dag, 0, 1001, 555, dom_congruence());
    local n1_after_dom = dag_lookup_eval_count(e_dom.dag, 1);
    local n2_after_dom = dag_lookup_eval_count(e_dom.dag, 2);
    // 4. Full diamond interface edit (dom_all=31): evaluates {0,1,2,3}, node 3 once, unrelated 4..15 untouched.
    local e_full = dag_apply_edit(e_dom.dag, 0, 1002, 777, dom_all());
    local n3_evals = dag_lookup_eval_count(e_full.dag, 3);
    local unrel_evals = dag_lookup_eval_count(e_full.dag, 4) + dag_lookup_eval_count(e_full.dag, 15);
    local unrel_dirty = dag_lookup_dirty_flag(e_full.dag, 4) + dag_lookup_dirty_flag(e_full.dag, 15);

    // 5. Downstream encapsulation early cutoff: nodes 1 & 2 keep export_mask=0 -> node 3 skipped.
    local enc_dag = LspDag(
        node_count: ws0.node_count, edge_count: ws0.edge_count, epoch: ws0.epoch,
        ranks: ws0.ranks, succ_off: ws0.succ_off, succ_dst: ws0.succ_dst,
        succ_dom_mask: ws0.succ_dom_mask,
        export_mask: dag_set(dag_set(ws0.export_mask, 1, 0), 2, 0),
        body_hash: ws0.body_hash, iface_hash: ws0.iface_hash, val_hash: ws0.val_hash,
        dirty_stamp: ws0.dirty_stamp, queued_stamp: ws0.queued_stamp,
        pending_stamp: ws0.pending_stamp, pending_xor: ws0.pending_xor,
        eval_count: ws0.eval_count, memo_refcount: ws0.memo_refcount, memo_live: ws0.memo_live,
    );
    local e_enc = dag_apply_edit(enc_dag, 0, 12, 999, dom_all());

    // 6. Refcounted zero-threshold memo eviction & negative validation checks.
    local r1 = dag_retain_unit(e_full.dag, 8);
    local r2 = dag_release_unit(r1.dag, 8);
    local r3 = dag_release_unit(r2.dag, 8);
    local r4 = dag_release_unit(r3.dag, 8);
    local bad_cyc = LspDag(
        node_count: 2, edge_count: 1, epoch: 0, ranks: [1, 1], succ_off: [0, 1, 1],
        succ_dst: [1], succ_dom_mask: [1], export_mask: [1, 0],
        body_hash: [1, 2], iface_hash: [1, 2], val_hash: [1, 2],
        dirty_stamp: [0, 0], queued_stamp: [0, 0], pending_stamp: [0, 0], pending_xor: [0, 0],
        eval_count: [0, 0], memo_refcount: [1, 1], memo_live: [1, 1],
    );
    local bad_memo = LspDag(
        node_count: 1, edge_count: 0, epoch: 0, ranks: [0], succ_off: [0, 0],
        succ_dst: [], succ_dom_mask: [], export_mask: [0],
        body_hash: [1], iface_hash: [1], val_hash: [1],
        dirty_stamp: [0], queued_stamp: [0], pending_stamp: [0], pending_xor: [0],
        eval_count: [0], memo_refcount: [0], memo_live: [1],
    );
    local flags = v0 == dag_ok()
        && e_noop.ok && e_noop.evaluated == 0 && e_noop.cutoffs == 1
        && e_body.ok && e_body.evaluated == 1 && e_body.cutoffs == 1
        && e_dom.ok && n1_after_dom == 0 && n2_after_dom == 1
        && e_full.ok && n3_evals == 2 && unrel_evals == 0 && unrel_dirty == 0
        && e_enc.ok && e_enc.evaluated == 3 && e_enc.cutoffs == 2 && dag_lookup_eval_count(e_enc.dag, 3) == 0
        && r1.ok && r2.ok && !r2.evicted && r3.ok && r3.evicted && !r4.ok && r4.err == dag_err_ref_underflow()
        && dag_validate(r3.dag) == dag_ok()
        && dag_validate(bad_cyc) == dag_err_cycle_or_rank()
        && dag_validate(bad_memo) == dag_err_bad_memo()
        && !dag_apply_edit(ws0, 99, 1, 2, dom_all()).ok;
    (e_body.evaluated, e_dom.evaluated, e_full.evaluated, e_enc.cutoffs, dag_lookup_dirty_flag(e_full.dag, 3), flags)
};
"#;

#[test]
fn r9_lsp_core_dag_adapton_early_cutoff_and_eviction_4way_parity() -> TestRes {
    let dag_src = read_zed_file("zed/tooling/lsp_core/dag.zed")?;
    let full = format!("{dag_src}\n\n{DAG_DRIVER_MAIN}\n");
    assert_4way_and_elf_audit(
        "r9_lsp_dag",
        &full,
        "tuple:(int:1,int:3,int:4,int:2,int:1,bool:true)",
    )
}

const UIMG_DRIVER_MAIN: &str = r#"
main() -> (int, int, int, int, bool) = {
    local host = host_base_default();
    local img0 = unit_image_build_table(8);
    local link0 = fast_dev_link_manifest(img0, host);

    // Out-of-hash CodeLocations invariance: changing source line/col leaves content_hash unchanged.
    local h0 = unit_image_content_hash(img0);
    local img_loc = unit_image_update_code_loc(img0, 3, 999, 42);
    local h_loc = unit_image_content_hash(img_loc);

    // Single-function hot-patch of atom 2 (zero LLD, untouched sibling epochs remain 1).
    local p_ok = unit_image_hot_patch(img_loc, host, 2, 52, 123456, 7);
    local sib_epoch_ok = uimg_get(p_ok.img.atom_epoch, 0, 0) == 1
        && uimg_get(p_ok.img.atom_epoch, 2, 0) == 7
        && uimg_get(p_ok.img.atom_epoch, 7, 0) == 1;
    local link1 = fast_dev_link_manifest(p_ok.img, host);

    // Fail-closed negative controls: slot overflow, reloc OOB after shrink, OOB atom,
    // host compiler symbol leak, ABI mismatch, overlapping atom layout, bad reloc target, unaligned CALL26.
    local p_ovf = unit_image_hot_patch(img0, host, 2, 65, 1, 2);
    local p_shrink = unit_image_hot_patch(img0, host, 2, 10, 1, 2);
    local p_oob = unit_image_hot_patch(img0, host, 99, 48, 1, 2);
    local bad_host = HostBaseImage(
        magic: host.magic, abi_version: host.abi_version, rt_sym_count: 20,
        base_addr: host.base_addr, code_region_size: host.code_region_size,
        data_region_size: host.data_region_size, compiler_sym_count: 1,
    );
    local bad_overlap = UnitImage(
        magic: uimg_magic(), abi_version: uimg_abi_v1(), unit_id: 0, atom_count: 2, reloc_count: 0,
        atom_offset: [0, 32], atom_size: [48, 32], atom_cap: [64, 64], atom_kind: [1, 1],
        atom_hash: [1, 2], atom_epoch: [1, 1], loc_line: [1, 2], loc_col: [1, 1],
        atom_reloc_off: [0, 0, 0], reloc_offset: [], reloc_kind: [],
        reloc_target_kind: [], reloc_target_id: [], reloc_addend: [],
    );
    local bad_rt_tgt = UnitImage(
        magic: uimg_magic(), abi_version: uimg_abi_v1(), unit_id: 0, atom_count: 1, reloc_count: 1,
        atom_offset: [0], atom_size: [32], atom_cap: [64], atom_kind: [1],
        atom_hash: [1], atom_epoch: [1], loc_line: [1], loc_col: [1],
        atom_reloc_off: [0, 1], reloc_offset: [4], reloc_kind: [reloc_x86_pc32()],
        reloc_target_kind: [target_host_rt()], reloc_target_id: [25], reloc_addend: [0],
    );
    local bad_arm = UnitImage(
        magic: uimg_magic(), abi_version: uimg_abi_v1(), unit_id: 0, atom_count: 1, reloc_count: 1,
        atom_offset: [0], atom_size: [32], atom_cap: [64], atom_kind: [1],
        atom_hash: [1], atom_epoch: [1], loc_line: [1], loc_col: [1],
        atom_reloc_off: [0, 1], reloc_offset: [5], reloc_kind: [reloc_arm_call26()],
        reloc_target_kind: [target_host_rt()], reloc_target_id: [0], reloc_addend: [0],
    );

    local flags = link0.ok && link0.lld_invocations == 0 && link0.compiler_syms == 0
        && h0 == h_loc
        && p_ok.ok && p_ok.lld_invocations == 0 && sib_epoch_ok
        && link1.ok && link1.image_digest != link0.image_digest
        && !p_ovf.ok && p_ovf.err == uimg_err_slot_overflow()
        && !p_shrink.ok && p_shrink.err == uimg_err_reloc_bounds()
        && !p_oob.ok && p_oob.err == uimg_err_oob_atom()
        && unit_image_validate(img0, bad_host) == uimg_err_host()
        && unit_image_validate(bad_overlap, host) == uimg_err_atom_overlap()
        && unit_image_validate(bad_rt_tgt, host) == uimg_err_reloc_target()
        && unit_image_validate(bad_arm, host) == uimg_err_reloc_range()
        && unit_image_lookup_atom_addr(img0, host, 2) == host.base_addr + 4096 + 128;
    (link0.linked_atoms, link0.resolved_relocs, p_ok.patched_relocs, link0.lld_invocations, flags)
};
"#;

#[test]
fn r9_lsp_core_unit_image_hot_patch_and_fast_dev_link_4way_parity() -> TestRes {
    let uimg_src = read_zed_file("zed/tooling/lsp_core/unit_image.zed")?;
    let full = format!("{uimg_src}\n\n{UIMG_DRIVER_MAIN}\n");
    assert_4way_and_elf_audit(
        "r9_lsp_unit_image",
        &full,
        "tuple:(int:8,int:16,int:2,int:0,bool:true)",
    )
}

const ENV_BYTES_EQ_HELPER: &str = r#"
local env_bytes_eq(a: Bytes, b: Bytes) -> bool =
    if a.len != b.len { false } else {
        loop i {
            while i < a.len; initial eq = true;
            eq' = eq && (a[i] else #outOfBounds -> -1) == (b[i] else #outOfBounds -> -2);
        }.eq
    };
"#;

#[test]
fn r9_lsp_core_jsonrpc_lifecycle_and_diag_diff_4way_parity() -> TestRes {
    let lsp_src = read_zed_file("zed/tooling/lsp_core.zed")?;
    let bad_extra_byte = bytes_lit(b"Content-Length: 16\r\n\r\n{\"jsonrpc\":\"2.0\"}");
    let ok_exact = bytes_lit(b"Content-Length: 17\r\n\r\n{\"jsonrpc\":\"2.0\"}");
    let bad_zero = bytes_lit(b"Content-Length: 0\r\n\r\n");
    let bad_trunc = bytes_lit(b"Content-Length: 20\r\n\r\n{\"id\":1}");
    let bad_hdr = bytes_lit(b"X-Wrong: 8\r\n\r\n{\"id\":1}");

    let body = "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":{\"published\":3,\"patched\":2}}";
    let want_env_raw = format!("Content-Length: {}\r\n\r\n{body}", body.len());
    let want_env_lit = bytes_lit(want_env_raw.as_bytes());
    let body_len = body.len();

    let driver = format!(
        r#"
main() -> (int, int, int, bool, int) = {{
    local f_ok = lsp_parse_frame_header({ok_exact});
    local f_bad_len = lsp_parse_frame_header({bad_extra_byte});
    local f_zero = lsp_parse_frame_header({bad_zero});
    local f_trunc = lsp_parse_frame_header({bad_trunc});
    local f_hdr = lsp_parse_frame_header({bad_hdr});

    local s0 = lsp_server_new(0, 9, 0, 8);
    local pre_open = lsp_handle_did_open(s0, 0, 1, 10, 20, 0, 0);
    local bad_ver = lsp_handle_initialize(s0, 0, 8, 0);
    local init_ok = lsp_handle_initialize(s0, 0, 9, 2);
    local open_ok = lsp_handle_did_open(init_ok.srv, 0, 1, 100, 200, 1, 77);
    // Body-only edit with identical diag snapshot -> suppresses publishDiagnostics, requests hot-patch!
    local ch1 = lsp_handle_did_change(open_ok.srv, 0, 2, 101, 200, 1, 77);
    // Stale document version rejected fail-closed!
    local ch_stale = lsp_handle_did_change(ch1.srv, 0, 2, 102, 200, 0, 0);
    // Diagnostic-changing edit publishes!
    local ch2 = lsp_handle_did_change(ch1.srv, 0, 3, 103, 205, 0, 0);
    local close_ok = lsp_handle_did_close(ch2.srv, 0);
    local shut_ok = lsp_handle_shutdown(close_ok.srv);
    local post_shut = lsp_handle_did_open(shut_ok.srv, 1, 1, 1, 1, 0, 0);

    // Keyed virtual-DOM diagnostic diff + unsorted fail-closed check.
    local dd = lsp_diff_diag_keys([10, 20, 30], [1, 2, 3], [10, 20, 40], [1, 99, 4]);
    local dd_bad = lsp_diff_diag_keys([20, 10], [1, 2], [10], [1]);

    local env_b = lsp_frame_envelope(lsp_format_jsonrpc_ok_bytes(1, shut_ok.srv.published_events, shut_ok.srv.hot_patch_requests));
    local env_rt = lsp_parse_frame_header(env_b);
    local flags = f_ok.ok && f_ok.declared_len == 17
        && !f_bad_len.ok && !f_zero.ok && !f_trunc.ok && !f_hdr.ok
        && !pre_open.ok && pre_open.err_code == lsp_err_not_initialized()
        && !bad_ver.ok && bad_ver.err_code == lsp_err_version_mismatch()
        && init_ok.ok && open_ok.ok && open_ok.published_diags
        && ch1.ok && !ch1.published_diags && !ch1.needs_iface_recheck && ch1.needs_hot_patch
        && !ch_stale.ok && ch_stale.err_code == lsp_err_stale_version()
        && ch2.ok && ch2.published_diags && ch2.needs_iface_recheck
        && close_ok.ok && close_ok.evicted_memo && lsp_lookup_doc_open(close_ok.srv, 0) == 0
        && shut_ok.ok && !post_shut.ok && post_shut.err_code == jsonrpc_invalid_request()
        && dd.ok && dd.added == 1 && dd.removed == 1 && dd.updated == 1 && dd.unchanged == 1
        && !dd_bad.ok
        && env_rt.ok && env_rt.declared_len == {body_len}
        && env_bytes_eq(env_b, {want_env_lit});
    (shut_ok.srv.published_events, shut_ok.srv.hot_patch_requests, shut_ok.srv.evicted_docs, flags, env_b.len)
}};
"#
    );
    let full = format!("{lsp_src}\n{ENV_BYTES_EQ_HELPER}\n{driver}\n");
    let expected = format!(
        "tuple:(int:3,int:2,int:1,bool:true,int:{})",
        want_env_raw.len()
    );
    assert_4way_and_elf_audit("r9_lsp_protocol", &full, &expected)
}

const COMPOSED_DRIVER_MAIN: &str = r#"
main() -> (int, int, int, bool) = {
    local srv0 = lsp_server_new(0, 9, 0, 16);
    local s_init = lsp_handle_initialize(srv0, 0, 9, 0);
    local dag0 = dag_build_workspace_linear(16);
    local host = host_base_default();
    local img0 = unit_image_build_table(16);
    local s_open = lsp_handle_did_open(s_init.srv, 0, 1, 11, 101, 0, 0);
    // Edit unit 0 body only -> Adapton early cutoff + single-function UnitImage hot-patch (0 LLD).
    local s_ch1 = lsp_handle_did_change(s_open.srv, 0, 2, 500, 101, 0, 0);
    local d_ch1 = dag_apply_edit(dag0, 0, 500, 101, dom_all());
    local p_ch1 = unit_image_hot_patch(img0, host, 0, 52, 500, d_ch1.dag.epoch);
    // Edit unit 0 interface -> propagates 4-node diamond, unrelated 12 units untouched.
    local s_ch2 = lsp_handle_did_change(s_ch1.srv, 0, 3, 600, 909, 1, 42);
    local d_ch2 = dag_apply_edit(d_ch1.dag, 0, 600, 909, dom_all());
    local p_ch2 = unit_image_hot_patch(p_ch1.img, host, 0, 56, 600, d_ch2.dag.epoch);
    local fl = fast_dev_link_manifest(p_ch2.img, host);
    // Close doc 0 -> deterministic zero-threshold memo eviction.
    local s_close = lsp_handle_did_close(s_ch2.srv, 0);
    local d_ev = dag_release_unit(d_ch2.dag, 0);
    local ok_all = s_init.ok && s_open.ok && s_ch1.ok && d_ch1.ok && p_ch1.ok
        && s_ch2.ok && d_ch2.ok && p_ch2.ok && fl.ok && fl.lld_invocations == 0
        && s_close.ok && d_ev.ok && d_ev.evicted
        && dag_lookup_eval_count(d_ev.dag, 4) == 0;
    (d_ch1.evaluated, d_ch2.evaluated, p_ch2.patched_relocs, ok_all)
};
"#;

#[test]
fn r9_lsp_core_composed_session_4way_parity_and_rt_manifest_check() -> TestRes {
    let dag_src = read_zed_file("zed/tooling/lsp_core/dag.zed")?;
    let uimg_src = read_zed_file("zed/tooling/lsp_core/unit_image.zed")?;
    let lsp_src = read_zed_file("zed/tooling/lsp_core.zed")?;
    let composed = format!("{dag_src}\n\n{uimg_src}\n\n{lsp_src}\n\n{COMPOSED_DRIVER_MAIN}\n");
    assert_4way_and_elf_audit(
        "r9_lsp_composed",
        &composed,
        "tuple:(int:1,int:4,int:2,bool:true)",
    )?;

    // Live native JIT check: verify all 20 zed_rt_* runtime symbols & arities match Rust.
    let uimg_unit = compile_checked_default(
        "unit_image_rt_check.zed",
        &format!("{uimg_src}\n\nmain() -> int = 0;\n"),
    )?;
    let elab = uimg_unit.elaborated().ok_or("missing elaborated unit")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: uimg_unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym_name = uimg_unit
        .interner
        .get("host_rt_sym_name")
        .ok_or("missing host_rt_sym_name")?;
    let sym_arity = uimg_unit
        .interner
        .get("host_rt_sym_arity")
        .ok_or("missing host_rt_sym_arity")?;
    let mut ctx = RtContext::default();
    for (id, &(want_name, want_arity)) in EXPECTED_RT_SYMBOLS.iter().enumerate() {
        let arg = OwnedWord::int(id as i64);
        let out_n = jit.call_by_name_owned(sym_name, &mut ctx, &[&arg])?;
        let got_n = format_word_surface(&ctx, out_n.as_ref(&ctx.heap)?, &uimg_unit.interner);
        ctx.heap.release(out_n)?;
        assert_eq!(got_n, format!("\"{want_name}\""));
        let out_a = jit.call_by_name_owned(sym_arity, &mut ctx, &[&arg])?;
        assert_eq!(out_a.as_int(), Some(want_arity));
        ctx.heap.release(out_a)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    let bad_arg = OwnedWord::int(20);
    let out_oob = jit.call_by_name_owned(sym_arity, &mut ctx, &[&bad_arg])?;
    assert_eq!(out_oob.as_int(), Some(-1));
    ctx.heap.release(out_oob)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
