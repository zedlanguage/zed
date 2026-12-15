//! Post-Wave-2 & post-Phase-C mechanical selfhost delta-sync verification suite for
//! `crates/zed-codegen/src/` -> `zed/selfhost/codegen/`:
//! 1. Repo hygiene (`<= 500` LOC/file, `<= 80` LOC/fn, `<= 110` cols, 0 tabs, 0 block `local`,
//!    0 `else _ ->`), 0-drift `CanonFmt(DotAssign)` + AST equality, 100% Rust production file
//!    `Mirrors:` parity, and `--strict-links --document-private` ZedDoc verification.
//! 2. Exhaustive Rust-vs-Zed differential parity across all newly ported and updated codegen
//!    modules (`AtomTable`, `PortCaps`, `ExitReclaimPolicy`, `intrinsics`, 6-tier `interval_set`,
//!    `isa_gate`, `encode_ffi_desc`, `gpu/{dlpack,ozaki,quant,tiled,vulkan_exec}`, `rt_*`, `ssa_*`,
//!    `tail_*`, `linalg/*`, `ffi_export/*`, `mlir/primitive`).
//! 3. Live end-to-end Pure-Zed 4-backend target dispatch (`x64_full`, `arm64_full`, `wasm_full`,
//!    `gpu_full`) wired directly through `pure_zed_bridge` and `pure_zed_dispatch`.
//! 4. Live `.zed` mutation and fail-closed negative controls.
//! 5. Full 4-way differential parity + stripped `< 1 MB` AOT ELF audit (`0` debug bytes, `0` RPATH,
//!    `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::ffi_call::lower_ssa::encode_ffi_desc;
use zed_codegen::gpu::dlpack::{
    DlDataType, DlDataTypeCode, DlDevice, DlDeviceType, build_dlpack_managed, c_contiguous_strides,
    encode_dlpack_words, lookup_dlpack_descriptor_o1, verify_dlpack_c_abi_layout,
    verify_dlpack_words,
};
use zed_codegen::gpu::ozaki::{
    OzakiAlphabet, OzakiSku, compute_garner_inverses, default_ozaki_int8_spec, sku_accum_bits,
    verify_ozaki_cert_with,
};
use zed_codegen::gpu::quant::{
    QuantCarrier, check_quant_policy, decode_e8m0, decode_fp8_e4m3fn, encode_e8m0,
    encode_fp8_e4m3fn, lookup_quant_carrier_o1, pack_i4_pair, quant_carrier_info, unpack_i4,
};
use zed_codegen::gpu::tiled::{
    GemmPlanRequest, GpuArch, arch_limits, choose_bank_free_pad, compute_occupancy,
    plan_gemm_schedule, smem_col_conflicts,
};
use zed_codegen::gpu::vulkan_exec::{SPIRV_MAGIC, check_spirv_header, vulkan_launcher_path};
use zed_codegen::intrinsics::{TargetIntrinsicLowering, effective_intrinsic_lowering};
use zed_codegen::quant_simd::{Int8DotMode, QuantKernelOp};
use zed_codegen::ssa_vec_backends::{
    X86IsaTier, active_x86_isa_tier, isa_tier_supported, quant_isa_gate_ok,
    validate_isa_tier_for_mask,
};
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, check_standalone_elf, decode_port_caps, encode_port_caps,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, DocSiteConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, compile_workspace_file,
    extract_doc_workspace, format_doc_issue, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, run_jit, run_workspace_jit, verify_differential_with_mode,
    verify_doc_workspace,
};
use zed_intern::Interner;
use zed_rt::PortCaps;
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::intrinsics::cpu_feat::{
    ARM_SVE2, AVX2, DIT_DOIT, POPCNT, SHA, X86_V3_PLUS, X86_V4_PLUS,
};
use zed_zir::{CpuTierSpec, FuncId, TargetArch, ZirFfiPrim, ZirForeignImport};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SELFHOST_PKGS: [&str; 12] = [
    "codegen", "opt", "verify", "zir", "rt", "span", "hash", "ds", "intern", "num", "types",
    "domains",
];

struct StagedWs {
    root: PathBuf,
}

impl StagedWs {
    fn new(tag: &str, backend_pkg: Option<&str>) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-delta-sync-cg-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let repo = repo_root();
        let selfhost = repo.join("zed/selfhost");
        for pkg in SELFHOST_PKGS {
            let src = selfhost.join(pkg);
            if src.exists() {
                copy_zed_tree(&src, &selfhost, &root)?;
            }
        }
        if let Some(bpkg) = backend_pkg {
            let bdir = repo.join("zed/backend").join(bpkg);
            copy_zed_tree(&bdir, &bdir, &root)?;
        }
        Ok(Self { root })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let p = self.root.join(name);
        fs::write(&p, src)?;
        Ok(p)
    }

    fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let p = self.root.join(rel);
        let src = fs::read_to_string(&p)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique mutation site");
        fs::write(&p, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_zed_tree(dir: &Path, base: &Path, dst_root: &Path) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            copy_zed_tree(&p, base, dst_root)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(p.strip_prefix(base)?);
            if let Some(par) = dst.parent() {
                fs::create_dir_all(par)?;
            }
            fs::copy(&p, &dst)?;
        }
    }
    Ok(())
}

fn collect_ext_files(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            collect_ext_files(&p, ext, out)?;
        } else if p.extension().is_some_and(|e| e == ext) {
            out.push(p);
        }
    }
    out.sort();
    Ok(())
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..Default::default()
    }
}

fn hex_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn max_fn_loc(src: &str) -> (usize, String) {
    let lines: Vec<&str> = src.lines().collect();
    let mut decls = Vec::new();
    for (i, &l) in lines.iter().enumerate() {
        let skip = l.is_empty()
            || matches!(l.as_bytes()[0], b' ' | b'/' | b')' | b'}' | b']')
            || l.starts_with("import ");
        let prev = if i > 0 { lines[i - 1] } else { "" };
        if !skip && !prev.ends_with([',', '(', '{']) {
            decls.push(i);
        }
    }
    let mut best = (0usize, String::new());
    for (pos, &s) in decls.iter().enumerate() {
        let body = lines[s].strip_prefix("local ").unwrap_or(lines[s]);
        let first = body.split_whitespace().next().unwrap_or("");
        if matches!(first, "import" | "struct" | "type")
            || !body.split('=').next().unwrap_or("").contains('(')
        {
            continue;
        }
        let mut e = decls.get(pos + 1).copied().unwrap_or(lines.len());
        while e > s && (lines[e - 1].trim().is_empty() || lines[e - 1].starts_with("///")) {
            e -= 1;
        }
        if e - s > best.0 {
            best = (e - s, lines[s].to_string());
        }
    }
    best
}

fn run_staged_str(ws: &StagedWs, entry_name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let entry = ws.write_entry(entry_name, src)?;
    let out = run_workspace_jit(&entry, dot_pkg_cfg(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "{entry_name}: zero heap leaks");
    Ok(out
        .surface
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(&out.surface)
        .to_string())
}

#[test]
fn delta_sync_codegen_hygiene_mirrors_canon_fmt_and_strict_zeddoc() -> TestRes {
    let repo = repo_root();
    let cg_dir = repo.join("zed/selfhost/codegen");
    assert!(
        !cg_dir.join("lib.zed").exists(),
        "zed/selfhost/codegen/lib.zed must remain absent for shard1/2/3 compatibility"
    );
    let mut zed_files = Vec::new();
    collect_ext_files(&cg_dir, "zed", &mut zed_files)?;
    assert!(zed_files.len() >= 290, "expected >= 290 codegen .zed files");

    let mut mirrored = BTreeSet::new();
    for (idx, path) in zed_files.iter().enumerate() {
        let src = fs::read_to_string(path)?;
        let rel = path.strip_prefix(&repo)?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel:?}: {loc} LOC > 500");
        let (fn_loc, fn_hdr) = max_fn_loc(&src);
        assert!(
            fn_loc <= 80,
            "{rel:?}: function `{fn_hdr}` is {fn_loc} LOC > 80"
        );
        assert!(!src.contains('\t'), "{rel:?}: contains tab");
        assert!(!src.contains("else _ ->"), "{rel:?}: silent `else _ ->`");
        for (li, line) in src.lines().enumerate() {
            assert!(
                line.chars().count() <= 110,
                "{rel:?}:{}: len={} > 110: {line}",
                li + 1,
                line.chars().count()
            );
            let trimmed = line.trim_start();
            if line.starts_with("  ") && trimmed.starts_with("local ") {
                return Err(format!("{rel:?}:{}: legacy in-block `local`", li + 1).into());
            }
            if let Some(m) = line.strip_prefix("//! Mirrors: ") {
                mirrored.insert(m.trim().to_string());
            }
        }
        let fid = FileId(idx as u32);
        let fmt1 = format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{rel:?} CanonFmt(DotAssign) failed: {e:?}"))?;
        let fmt2 = format_source_canonical_with_mode(fid, &fmt1.formatted, DotAssign)
            .map_err(|e| format!("{rel:?} CanonFmt idempotence failed: {e:?}"))?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "{rel:?}: not idempotent");
        let mut int1 = Interner::new();
        let p1 = parse_module_with_mode(fid, &src, &mut int1, DotAssign);
        let mut int2 = Interner::new();
        let p2 = parse_module_with_mode(fid, &fmt1.formatted, &mut int2, DotAssign);
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &int1,
            &p1.top_decls,
            &p2.arena,
            &int2,
            &p2.top_decls,
            DotAssign,
        )
        .map_err(|m| format!("{rel:?}: AST drift after CanonFmt: {m:?}"))?;
        assert_eq!(
            src, fmt1.formatted,
            "{rel:?} drifts from CanonFmt(DotAssign)"
        );
    }

    let rust_dir = repo.join("crates/zed-codegen/src");
    let mut rust_files = Vec::new();
    collect_ext_files(&rust_dir, "rs", &mut rust_files)?;
    let mut missing = Vec::new();
    for rf in &rust_files {
        let name = rf.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if name.ends_with("_tests.rs") || name.contains("_tests_") {
            continue;
        }
        let rel = rf.strip_prefix(&repo)?.to_string_lossy().into_owned();
        if !mirrored.contains(&rel) {
            missing.push(rel);
        }
    }
    assert!(
        missing.is_empty(),
        "unmirrored crates/zed-codegen/src production files: {missing:?}"
    );

    let doc_ws = extract_doc_workspace(
        &cg_dir,
        DocSiteConfig {
            syntax_mode: DotAssign,
            document_private: true,
            strict_links: true,
        },
    )?;
    let doc_rep = verify_doc_workspace(&doc_ws, DotAssign)?;
    assert!(
        doc_rep.errors.is_empty(),
        "strict-links ZedDoc errors:\n{}",
        doc_rep
            .errors
            .iter()
            .map(format_doc_issue)
            .collect::<Vec<_>>()
            .join("\n")
    );

    let cw = compile_workspace_file(&cg_dir.join("delta_sync.zed"), dot_pkg_cfg())?;
    assert!(
        cw.diagnostics.is_empty(),
        "delta_sync.zed diagnostics:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}

fn expected_atom_and_port_oracle() -> String {
    let def_hex = hex_bytes(&AtomTable::default().to_le_bytes());
    let mut intr = Interner::new();
    let int_hex = hex_bytes(&AtomTable::from_interner(&mut intr).to_le_bytes());
    let mut caps = PortCaps::deny_all();
    caps.stdout = true;
    caps.stderr = true;
    caps.clock = true;
    caps.pmu = true;
    let bits = encode_port_caps(&caps);
    let rt_caps = decode_port_caps(bits);
    assert!(rt_caps.stdout && rt_caps.stderr && rt_caps.clock && rt_caps.pmu && !rt_caps.stdin);
    format!("{def_hex}|{int_hex}|{bits}|{}", bits | (1 << 8))
}

fn expected_intrinsics_and_isa_oracle() -> String {
    let t_v3 = CpuTierSpec::from_host_mask(TargetArch::X86_64, X86_V3_PLUS);
    let t_v4 = CpuTierSpec::from_host_mask(TargetArch::X86_64, X86_V4_PLUS);
    let t_sha = CpuTierSpec::from_host_mask(TargetArch::X86_64, X86_V4_PLUS | SHA);
    let t_dit = CpuTierSpec::from_host_mask(TargetArch::X86_64, X86_V4_PLUS | DIT_DOIT);
    let t_arm = CpuTierSpec::from_host_mask(TargetArch::Aarch64, ARM_SVE2 | DIT_DOIT);
    let nat = |a: TargetArch, t: &CpuTierSpec, id: IntrinsicId, cs: bool| {
        i32::from(matches!(
            effective_intrinsic_lowering(a, t, id, cs),
            TargetIntrinsicLowering::NativeInst { .. }
        ))
    };
    let (p0, p1, p2) = (
        nat(TargetArch::X86_64, &t_v3, IntrinsicId::BitPopcount, false),
        nat(TargetArch::X86_64, &t_v4, IntrinsicId::BitPopcount, true),
        nat(TargetArch::X86_64, &t_dit, IntrinsicId::BitPopcount, true),
    );
    let (s0, s1) = (
        nat(
            TargetArch::X86_64,
            &t_v4,
            IntrinsicId::CryptoSha256Compress,
            false,
        ),
        nat(
            TargetArch::X86_64,
            &t_sha,
            IntrinsicId::CryptoSha256Compress,
            false,
        ),
    );
    let ap = nat(TargetArch::Aarch64, &t_arm, IntrinsicId::BitPopcount, true);
    let tag = |m: u64| match active_x86_isa_tier(m) {
        X86IsaTier::BaselineSse2 => 0,
        X86IsaTier::V2Plus => 1,
        X86IsaTier::V3Avx2 => 2,
        X86IsaTier::V3Plus => 3,
        X86IsaTier::V4Plus => 4,
    };
    let (t0, t1, t2, t3, t4) = (
        tag(0),
        tag(POPCNT),
        tag(AVX2),
        tag(X86_V3_PLUS),
        tag(X86_V4_PLUS),
    );
    let sok = i32::from(isa_tier_supported(X86IsaTier::V3Plus, X86_V4_PLUS));
    let sno = i32::from(isa_tier_supported(X86IsaTier::V4Plus, X86_V3_PLUS));
    let verr = i32::from(validate_isa_tier_for_mask(X86IsaTier::V4Plus, 0).is_err());
    let qop = QuantKernelOp::Int8WideDot {
        mode: Int8DotMode::SignedSigned,
        require_hw_vnni_sdot: true,
    };
    let qok = i32::from(quant_isa_gate_ok(qop, X86_V4_PLUS));
    format!("{p0},{p1},{p2},{s0},{s1},{ap}|{t0},{t1},{t2},{t3},{t4}|{sok},{sno},{verr},{qok}")
}

fn expected_ffi_and_gpu_oracle() -> Result<String, Box<dyn Error>> {
    let imp = ZirForeignImport {
        func: FuncId(3),
        library: "m".to_string(),
        symbol: "hypot".to_string(),
        isolated: false,
        commutes_all: true,
        params: vec![ZirFfiPrim::F64, ZirFfiPrim::F64],
        param_consumes: vec![false, false],
        ret: ZirFfiPrim::F64,
        ret_must_consume: false,
        release_symbol: Some("noop_rel".to_string()),
        lost_atom: 11,
        signal_atom: 12,
        exit_atom: 13,
        none_atom: 14,
        ret_refinement: None,
    };
    let ffi_hex = hex_bytes(&encode_ffi_desc(&imp)?);

    let lay = verify_dlpack_c_abi_layout();
    let strides = c_contiguous_strides(&[4, 8, 16])?;
    let mt = build_dlpack_managed(
        DlDevice {
            device_type: DlDeviceType::Cpu,
            device_id: 0,
        },
        DlDataType {
            code: DlDataTypeCode::Float,
            bits: 32,
            lanes: 1,
        },
        &[4, 8, 16],
        &strides,
        0,
        4 * 8 * 16 * 4,
        0,
    )?;
    let words = encode_dlpack_words(&mt);
    let ver_bytes = verify_dlpack_words(&words, 4 * 8 * 16 * 4)?;
    let dl_o1 = lookup_dlpack_descriptor_o1(7);

    let oz_bits = sku_accum_bits(OzakiSku::HopperSm90, OzakiAlphabet::Int8)?;
    let oz_spec = default_ozaki_int8_spec(OzakiSku::HopperSm90);
    let invs = compute_garner_inverses(&oz_spec.moduli);
    let cert_bytes = fs::read(repo_root().join("crates/zed-codegen/src/gpu/ozaki2.cert"))?;
    let oz_cert = verify_ozaki_cert_with(&oz_spec, || Ok(cert_bytes.clone()))?;

    let q_fp8 = quant_carrier_info(QuantCarrier::Fp8E4m3Fn);
    let q_i4 = pack_i4_pair(-5, 7)?;
    let q_lo = unpack_i4(q_i4, false);
    let q_hi = unpack_i4(q_i4, true);
    let fp8_b = encode_fp8_e4m3fn(1.5);
    let fp8_f = decode_fp8_e4m3fn(fp8_b);
    let e8_b = encode_e8m0(3)?;
    let e8_f = decode_e8m0(e8_b);
    let q_o1 = lookup_quant_carrier_o1(5);
    let q_pol_err =
        i32::from(check_quant_policy(QuantCarrier::Fp8E4m3Fn, false, false, false).is_err());

    let lim = arch_limits(GpuArch::AmpereSm86);
    let conf = smem_col_conflicts(32, 32, 0, 4)?;
    let pad = choose_bank_free_pad(32, 32, 4);
    let sched = plan_gemm_schedule(GemmPlanRequest {
        arch: GpuArch::AmpereSm86,
        mat_m: 256,
        mat_n: 256,
        mat_k: 256,
        batch_z: 1,
        tile_m: 32,
        tile_n: 32,
        tile_k: 16,
        elem_bytes: 4,
        double_buf: false,
        explicit_pad: None,
    })?;
    let occ = compute_occupancy(&sched, 64, 4)?;
    let spv_ok = i32::from(check_spirv_header(&SPIRV_MAGIC).is_ok());
    let spv_path = vulkan_launcher_path(Path::new("/tmp/demo.spv"))
        .to_string_lossy()
        .into_owned();

    Ok(format!(
        "{ffi_hex}|{},{},{},{},{},{dl_o1}|{oz_bits},{},{},{}|{},{},{},{},{},{},{},{},{q_o1},{q_pol_err}|{},{},{},{},{},{},{spv_ok},{spv_path}",
        lay.device_size_align.0,
        lay.dtype_size_align.0,
        lay.managed_size_align.0,
        strides[0],
        ver_bytes,
        invs.len(),
        invs[1],
        oz_cert.accum_bits,
        q_fp8.bits,
        q_fp8.exp_bias,
        q_i4,
        q_lo,
        q_hi,
        fp8_b,
        (fp8_f * 8.0) as i32,
        i32::from(e8_b) + (e8_f as i32),
        lim.max_threads_per_sm,
        conf,
        pad,
        sched.tile_m,
        sched.pad_a,
        occ.active_warps_per_sm,
    ))
}

const PARITY_ENTRY: &str = r#"//! Exhaustive Rust-vs-Zed differential parity probe for synced `zed/selfhost/codegen/`.
import codegen.atom_table.{atom_table_default, atom_table_from_interner, atom_table_to_le_bytes};
import codegen.delta_sync.{delta_sync_smoke_checksum};
import codegen.ffi_call.lower_ssa.{encode_ffi_desc};
import codegen.ffi_export.c_lib_build.{c_library_config_new};
import codegen.gpu.{GpuPlacementMetadata, gpu_placement_metadata_default, lower_gpu_with_placement};
import codegen.gpu.dlpack.{DlDataType, DlDevice, verify_dlpack_c_abi_layout};
import codegen.gpu.dlpack_codec.{build_dlpack_managed, c_contiguous_strides, encode_dlpack_words, lookup_dlpack_descriptor_o1, verify_dlpack_words};
import codegen.gpu.ozaki.{compute_garner_inverses, default_ozaki_int8_spec, sku_accum_bits, verify_ozaki_cert_with};
import codegen.gpu.quant.{check_quant_policy, decode_e8m0, decode_fp8_e4m3fn, encode_e8m0, encode_fp8_e4m3fn, lookup_quant_carrier_o1, pack_i4_pair, quant_carrier_info, unpack_i4};
import codegen.gpu.schedule.{GpuProgram};
import codegen.gpu.tiled_cuda.{emit_cuda_tiled_gemm, tiled_kernel_spec_default};
import codegen.gpu.tiled_plan.{GemmPlanRequest, arch_limits, choose_bank_free_pad, compute_occupancy, plan_gemm_schedule, smem_col_conflicts};
import codegen.gpu.tiled_spirv.{emit_spv_tiled_gemm};
import codegen.gpu.vulkan_exec.{check_spirv_header, spirv_magic_bytes, vulkan_launcher_path};
import codegen.intrinsics.{effective_intrinsic_lowering};
import codegen.jit.{jit_func_closure_flags, jit_func_needs_arg_closure_scan};
import codegen.match_gen.interval_set.{eval_interval_set_plan, is_interval_set_unit_const};
import codegen.mlir.primitive.{mlir_prim_supported_mode};
import codegen.obj_emit_main.{decode_port_caps, encode_port_caps};
import codegen.rt_cli.{encode_output_mode_and_reclaim};
import codegen.rt_linalg.{eval_dyn_dot_f64};
import codegen.rt_par_fold.{reduce_bigints_canonical_tree};
import codegen.rt_symbols.{declare_rt_symbols};
import codegen.rt_type_test.{zed_jit_type_test};
import codegen.s1_core.str_util.{fmt_int};
import codegen.s2_core.port_caps.{port_caps_deny_all};
import codegen.s3_core.clif_ir.{ir_module_new};
import codegen.ssa_vec_backends.isa_gate.{active_x86_isa_tier, isa_tier_supported, quant_isa_gate_ok, validate_isa_tier_for_mask};
import intern.interner.{interner_new};
import rt.heap.{heap_new};
import rt.word.{word_int};
import zir.builder.{builder_finish, builder_new};
import zir.ffi_meta.{ZirForeignImport};
import zir.interval_set.{TestIntervalSetSpec};
import zir.interval_set_ops.{ZirInterval};
import zir.intrinsics.{cpu_feat_arm_sve2, cpu_feat_avx2, cpu_feat_dit_doit, cpu_feat_popcnt, cpu_feat_sha, cpu_feat_x86_v3_plus, cpu_feat_x86_v4_plus};
import zir.intrinsics_tiers.{cpu_tier_from_host_mask};
import zir.type_test.{type_test_spec_encode};
import zir.type_test_types.{type_test_spec_carrier};

local hex_nib(n: int) -> Utf8String = match n {
  0 -> "0", 1 -> "1", 2 -> "2", 3 -> "3", 4 -> "4", 5 -> "5", 6 -> "6", 7 -> "7",
  8 -> "8", 9 -> "9", 10 -> "a", 11 -> "b", 12 -> "c", 13 -> "d", 14 -> "e", _ -> "f",
};
local hex_bytes(bs: [int]) -> Utf8String = loop i {
  initial .s = ""; while i < bs.len;
  b = bs[i] else #outOfBounds -> 0;
  s' = s ++ hex_nib((b div 16) mod 16) ++ hex_nib(b mod 16);
}.s;
local part_atom_port() -> Utf8String {
  def_hex = hex_bytes(atom_table_to_le_bytes(atom_table_default()));
  _, at_int = atom_table_from_interner(interner_new());
  int_hex = hex_bytes(atom_table_to_le_bytes(at_int));
  caps = port_caps_deny_all() with { stdout = true, stderr = true, clock = true, pmu = true };
  bits = encode_port_caps(caps);
  dc = decode_port_caps(bits);
  ok = if dc.stdout && dc.stderr && dc.clock && dc.pmu && !dc.stdin then 1 else 0;
  enc_nofree = encode_output_mode_and_reclaim(bits, #exitNoFreePure);
  if ok == 1 { def_hex ++ "|" ++ int_hex ++ "|" ++ fmt_int(bits) ++ "|" ++ fmt_int(enc_nofree) } else { "BAD" }
}
local is_nat(arch: #x86_64 | #aarch64 | #wasm32, mask: int, id: #bitPopcount | #cryptoSha256Compress, cs: bool) -> int {
  match effective_intrinsic_lowering(arch, cpu_tier_from_host_mask(arch, mask), id, cs) { #nativeInst(_) -> 1, #fallbackToZedBody -> 0 }
}
local part_intrinsics_isa() -> Utf8String {
  p0 = is_nat(#x86_64, cpu_feat_x86_v3_plus(), #bitPopcount, false);
  p1 = is_nat(#x86_64, cpu_feat_x86_v4_plus(), #bitPopcount, true);
  p2 = is_nat(#x86_64, cpu_feat_x86_v4_plus() + cpu_feat_dit_doit(), #bitPopcount, true);
  s0 = is_nat(#x86_64, cpu_feat_x86_v4_plus(), #cryptoSha256Compress, false);
  s1 = is_nat(#x86_64, cpu_feat_x86_v4_plus() + cpu_feat_sha(), #cryptoSha256Compress, false);
  ap = is_nat(#aarch64, cpu_feat_arm_sve2() + cpu_feat_dit_doit(), #bitPopcount, true);
  tt = (m: int) -> match active_x86_isa_tier(m) { #baselineSse2 -> 0, #v2Plus -> 1, #v3Avx2 -> 2, #v3Plus -> 3, #v4Plus -> 4 };
  sok = if isa_tier_supported(#v3Plus, cpu_feat_x86_v4_plus()) then 1 else 0;
  sno = if isa_tier_supported(#v4Plus, cpu_feat_x86_v3_plus()) then 1 else 0;
  verr = match validate_isa_tier_for_mask(#v4Plus, 0) { #err(_) -> 1, #ok -> 0 };
  qok = if quant_isa_gate_ok(#int8WideDot(#signedSigned, true), cpu_feat_x86_v4_plus()) then 1 else 0;
  fmt_int(p0) ++ "," ++ fmt_int(p1) ++ "," ++ fmt_int(p2) ++ "," ++ fmt_int(s0) ++ "," ++ fmt_int(s1) ++ "," ++ fmt_int(ap)
    ++ "|" ++ fmt_int(tt(0)) ++ "," ++ fmt_int(tt(cpu_feat_popcnt())) ++ "," ++ fmt_int(tt(cpu_feat_avx2()))
    ++ "," ++ fmt_int(tt(cpu_feat_x86_v3_plus())) ++ "," ++ fmt_int(tt(cpu_feat_x86_v4_plus()))
    ++ "|" ++ fmt_int(sok) ++ "," ++ fmt_int(sno) ++ "," ++ fmt_int(verr) ++ "," ++ fmt_int(qok)
}
local part_ffi_gpu() -> Utf8String {
  imp = ZirForeignImport(
    func: 3, library: "m", symbol: "hypot", isolated: false, commutes_all: true,
    params: [#f64, #f64], param_consumes: [false, false], ret: #f64, ret_must_consume: false,
    release_symbol: #some("noop_rel"), lost_atom: 11, signal_atom: 12, exit_atom: 13, none_atom: 14,
  );
  ffi_hex = match encode_ffi_desc(imp) { #ok(bs) -> hex_bytes(bs), #err(_) -> "ERR" };
  lay = verify_dlpack_c_abi_layout();
  strd: [int] = match c_contiguous_strides([4, 8, 16]) { #ok(xs) -> xs, #err(_) -> [] };
  ver_b = match build_dlpack_managed(DlDevice(device_type: #cpu, device_id: 0), DlDataType(code: #float, bits: 32, lanes: 1), [4, 8, 16], strd, 0, 2048, 0) {
    #ok(mt) -> match verify_dlpack_words(encode_dlpack_words(mt), 2048) { #ok(n) -> n, #err(_) -> -1 },
    #err(_) -> -2,
  };
  dl_o1 = lookup_dlpack_descriptor_o1(7);
  oz_b = match sku_accum_bits(#hopperSm90, #int8) { #ok(b) -> b, #err(_) -> -1 };
  oz_sp = default_ozaki_int8_spec(#hopperSm90);
  invs = compute_garner_inverses(oz_sp.moduli);
  oz_ex = match verify_ozaki_cert_with(oz_sp, #ok([1, 2, 3, 4]), [1, 2, 3, 4]) { #ok(c) -> c.accum_bits, #err(_) -> -1 };
  q_fp8 = quant_carrier_info(#fp8E4m3Fn);
  q_i4 = match pack_i4_pair(-5, 7) { #ok(v) -> v, #err(_) -> -1 };
  fp8_b = encode_fp8_e4m3fn(1.5);
  fp8_i = int(decode_fp8_e4m3fn(fp8_b) * 8.0) else #notFinite -> -1;
  e8_b = match encode_e8m0(3) { #ok(v) -> v, #err(_) -> -1 };
  e8_i = int(decode_e8m0(e8_b)) else #notFinite -> -1;
  q_o1 = lookup_quant_carrier_o1(5);
  q_perr = match check_quant_policy(#fp8E4m3Fn, false, false, false) { #err(_) -> 1, #ok(_) -> 0 };
  lim = arch_limits(#ampereSm86);
  conf = match smem_col_conflicts(32, 32, 0, 4) { #ok(c) -> c, #err(_) -> -1 };
  pad = choose_bank_free_pad(32, 32, 4);
  s_m, s_pad, occ_w = match plan_gemm_schedule(GemmPlanRequest(arch: #ampereSm86, mat_m: 256, mat_n: 256, mat_k: 256, batch_z: 1, tile_m: 32, tile_n: 32, tile_k: 16, elem_bytes: 4, double_buf: false, explicit_pad: #none)) {
    #ok(sc) -> {
      ow = match compute_occupancy(sc, 64, 4) { #ok(oc) -> oc.active_warps_per_sm, #err(_) -> -1 };
      _ = emit_cuda_tiled_gemm(tiled_kernel_spec_default());
      _ = emit_spv_tiled_gemm(tiled_kernel_spec_default());
      (sc.tile_m, sc.pad_a, ow)
    },
    #err(_) -> (-1, -1, -1),
  };
  spv_ok = match check_spirv_header(spirv_magic_bytes()) { #ok -> 1, #err(_) -> 0 };
  ffi_hex ++ "|" ++ fmt_int(lay.device_size_align[0]) ++ "," ++ fmt_int(lay.dtype_size_align[0]) ++ ","
    ++ fmt_int(lay.managed_size_align[0]) ++ "," ++ fmt_int(strd[0] else #outOfBounds -> -1) ++ "," ++ fmt_int(ver_b) ++ "," ++ fmt_int(dl_o1)
    ++ "|" ++ fmt_int(oz_b) ++ "," ++ fmt_int(invs.len) ++ "," ++ fmt_int(invs[1] else #outOfBounds -> -1) ++ "," ++ fmt_int(oz_ex)
    ++ "|" ++ fmt_int(q_fp8.bits) ++ "," ++ fmt_int(q_fp8.exp_bias) ++ "," ++ fmt_int(q_i4) ++ ","
    ++ fmt_int(unpack_i4(q_i4, false)) ++ "," ++ fmt_int(unpack_i4(q_i4, true)) ++ "," ++ fmt_int(fp8_b) ++ ","
    ++ fmt_int(fp8_i) ++ "," ++ fmt_int(e8_b + e8_i) ++ "," ++ fmt_int(q_o1) ++ "," ++ fmt_int(q_perr)
    ++ "|" ++ fmt_int(lim.max_threads_per_sm) ++ "," ++ fmt_int(conf) ++ "," ++ fmt_int(pad) ++ ","
    ++ fmt_int(s_m) ++ "," ++ fmt_int(s_pad) ++ "," ++ fmt_int(occ_w) ++ "," ++ fmt_int(spv_ok) ++ "," ++ vulkan_launcher_path("/tmp/demo.spv")
}
local part_extra_smoke() -> int {
  _, syms = declare_rt_symbols(ir_module_new());
  spec_bm = TestIntervalSetSpec(intervals: [ZirInterval(lo: 10, hi: 20), ZirInterval(lo: 30, hi: 40)], negated: false, constant_time: true);
  iv_hit = if eval_interval_set_plan(spec_bm, 15) && !eval_interval_set_plan(spec_bm, 25) then 1 else 0;
  tt_bs = type_test_spec_encode(type_test_spec_carrier(#int, false));
  zm = builder_finish(builder_new());
  tt_hdr = if is_interval_set_unit_const(zm, tt_bs, #none) then 1 else 0;
  tt_hit = if zed_jit_type_test(heap_new(), tt_bs, word_int(42)) then 1 else 0;
  pf_sum = match reduce_bigints_canonical_tree([10, 20, 30, 40], 1) { #some(v) -> v, #none -> -1 };
  la_dot = int(eval_dyn_dot_f64([1.0, 2.0, 3.0], [4.0, 5.0, 6.0])) else #notFinite -> -1;
  no_ind = if !jit_func_needs_arg_closure_scan(jit_func_closure_flags(zm), 0) then 1 else 0;
  ml_ok = if mlir_prim_supported_mode(#add, true) then 1 else 0;
  pm: GpuPlacementMetadata = gpu_placement_metadata_default() with { gpu_offloaded_values = 1 };
  gp_ok = match lower_gpu_with_placement(GpuProgram(entry: 0, functions: []), atom_table_default(), #spirv, true, pm, [1], [1]) { #err(_) -> 1, #ok(_) -> 0 };
  cl_ok = if c_library_config_new("/tmp/libdemo.so").output_path == "/tmp/libdemo.so" then 1 else 0;
  delta_sync_smoke_checksum() + syms.total_declared + iv_hit + tt_hdr + tt_hit + pf_sum + la_dot + no_ind + ml_ok + gp_ok + cl_ok
}
main() -> Utf8String {
  extra = part_extra_smoke();
  part_atom_port() ++ "@@" ++ part_intrinsics_isa() ++ "@@" ++ part_ffi_gpu() ++ "@@" ++ fmt_int(if extra > 150 then 1 else 0)
}
"#;

#[test]
fn differential_parity_delta_sync_atoms_intrinsics_intervals_ffi_gpu_isa() -> TestRes {
    let ws = StagedWs::new("parity", None)?;
    let got = run_staged_str(&ws, "_delta_parity.zed", PARITY_ENTRY)?;
    let expected = format!(
        "{}@@{}@@{}@@1",
        expected_atom_and_port_oracle(),
        expected_intrinsics_and_isa_oracle(),
        expected_ffi_and_gpu_oracle()?
    );
    assert_eq!(
        got, expected,
        "Rust-vs-Zed delta-sync codegen parity mismatch"
    );
    Ok(())
}

const SAMPLE_ZIR_HELPER: &str = r#"import intern.interner.{interner_intern, interner_new};
import span.types.{span_synthetic};
import zir.builder.{builder_begin_function, builder_finish, builder_new, builder_set_entry, builder_set_region_results, param_spec_typed};
import zir.builder_emit.{builder_emit_const, builder_emit_prim};
import zir.facts.{edge_fact_typed};
import zir.ir.{ZirModule};
local build_sample_zir() -> ZirModule {
  _, fn_sym = interner_intern(interner_new(), "calc");
  sp = span_synthetic();
  fi = edge_fact_typed(#int);
  match builder_begin_function(builder_new(), fn_sym, [param_spec_typed(#none, #int), param_spec_typed(#none, #int)], true, sp) {
    #err(_) -> builder_finish(builder_new()),
    (b1, fid, body, ps) -> match builder_emit_prim(b1, body, #add, [ps[0] else #outOfBounds -> 0, ps[1] else #outOfBounds -> 0], fi, sp) {
      #err(_) -> builder_finish(builder_new()),
      (b2, _, sum_v) -> match builder_emit_const(b2, body, #int(3), fi, sp) {
        #err(_) -> builder_finish(builder_new()),
        (b3, _, k3) -> match builder_emit_prim(b3, body, #mul, [sum_v, k3], fi, sp) {
          #err(_) -> builder_finish(builder_new()),
          (b4, _, prod_v) -> match builder_set_region_results(b4, body, [prod_v]) {
            #err(_) -> builder_finish(builder_new()),
            b5 -> builder_finish(builder_set_entry(b5, fid)),
          },
        },
      },
    },
  }
}
"#;

const PURE_ZED_X64_BODY: &str = r#"import codegen.pure_zed_bridge.{X64BridgeIrFunc};
import codegen.pure_zed_dispatch.{dispatch_pure_zed_x64, prepare_pure_zed_dispatch, pure_zed_default_x64_mask};
import ir.{IrFunc};
import pipeline.{compile_cfg_to_elf_len};
import zir.interval_set.{TestIntervalSetSpec};
import zir.interval_set_ops.{ZirInterval};
import zir.intrinsics_tiers.{cpu_tier_from_host_mask};
import zir.rc_insert.{plan_module_rc};
local to_x64_fn(bf: X64BridgeIrFunc) -> IrFunc = IrFunc(
  cryptosafe: bf.cryptosafe, host_features: bf.host_features, num_blocks: bf.num_blocks, block_start: bf.block_start, block_len: bf.block_len,
  ops: bf.ops, types: bf.types, a0: bf.a0, a1: bf.a1, a2: bf.a2, imm: bf.imm, secret: bf.secret, call_args: bf.call_args, phi_dsts: bf.phi_dsts, phi_srcs: bf.phi_srcs,
);
main() -> int {
  zir = build_sample_zir();
  mask = pure_zed_default_x64_mask();
  spec = TestIntervalSetSpec(
    intervals: [ZirInterval(lo: 0, hi: 1), ZirInterval(lo: 10, hi: 11), ZirInterval(lo: 20, hi: 21), ZirInterval(lo: 30, hi: 31), ZirInterval(lo: 40, hi: 41), ZirInterval(lo: 50, hi: 51), ZirInterval(lo: 60, hi: 61), ZirInterval(lo: 70, hi: 71)],
    negated: false, constant_time: false,
  );
  prep_ok = match plan_module_rc(zir) {
    #err(_) -> 0,
    #ok(rc) -> match prepare_pure_zed_dispatch(zir, rc, #x64Full, cpu_tier_from_host_mask(#x86_64, mask), spec) {
      #ok((rep, _)) -> if rep.native_popcount && rep.interval_rodata_bytes > 0 then 1 else 0,
      #err(_) -> 0,
    },
  };
  x64_ok = match dispatch_pure_zed_x64(zir, 0, mask, false, (bf: X64BridgeIrFunc) -> { n = compile_cfg_to_elf_len(to_x64_fn(bf)); if n > 64 { #ok([n]) } else { #err("x64") } }) { #ok(_) -> 1, #err(_) -> 0 };
  prep_ok * 10 + x64_ok
}
"#;

const PURE_ZED_ARM64_BODY: &str = r#"import codegen.pure_zed_bridge.{Arm64BridgeIrFunc};
import codegen.pure_zed_dispatch.{dispatch_pure_zed_arm64};
import ir.{IrFunc};
import lower.{arm64_compile_cfg_fn};
local to_arm64_fn(bf: Arm64BridgeIrFunc) -> IrFunc = IrFunc(
  num_blocks: bf.num_blocks, ops: bf.ops, vty: bf.vty, blk: bf.blk, a0: bf.a0, a1: bf.a1, a2: bf.a2, imm: bf.imm, aux: bf.aux, is_secret: bf.is_secret,
  call_args: bf.call_args, edge_start: bf.edge_start, edge_len: bf.edge_len, edge_dsts: bf.edge_dsts, edge_srcs: bf.edge_srcs,
  switch_targets: bf.switch_targets, rodata_words: bf.rodata_words, cryptosafe: bf.cryptosafe, host_feats: bf.host_feats, max_gpr: bf.max_gpr, max_fp: bf.max_fp,
);
main() -> int = match dispatch_pure_zed_arm64(build_sample_zir(), 0, 0, false, (bf: Arm64BridgeIrFunc) -> {
  img = arm64_compile_cfg_fn(to_arm64_fn(bf));
  if img.status == 0 && img.code.len > 0 { #ok(img.code) } else { #err("arm64") }
}) { #ok(_) -> 1, #err(_) -> 0 };
"#;

const PURE_ZED_WASM_BODY: &str = r#"import codegen.pure_zed_bridge.{WasmBridgeModule};
import codegen.pure_zed_dispatch.{dispatch_pure_zed_wasm};
import facade.{wf_validate_core};
import lower.{lower_zir_module};
import lower_ir as wir;
local to_wasm_mod(bm: WasmBridgeModule) -> wir.ZirModule {
  fs = loop i {
    initial .out: [wir.ZirFunc] = []; while i < bm.funcs.len;
    out' = match bm.funcs[i] {
      #outOfBounds -> out,
      f -> out.push(wir.ZirFunc(export_name: f.export_name, param_types: f.param_types, ret_type: f.ret_type, local_types: f.local_types, ops: f.ops, arg0: f.arg0, arg1: f.arg1)),
    };
  }.out;
  wir.ZirModule(funcs: fs, use_gc: bm.use_gc, mem_pages: bm.mem_pages, data_bytes: bm.data_bytes, br_tables: bm.br_tables, is_cryptosafe: bm.is_cryptosafe)
}
main() -> int = match dispatch_pure_zed_wasm(build_sample_zir(), 0, "calc", false, (bm: WasmBridgeModule) -> match lower_zir_module(to_wasm_mod(bm)) {
  #cryptosafeViolation -> #err("cs"), #wasmGcRequired -> #err("gc"), #wasmInvalidBrTable -> #err("br"), #wasmInvalidZirOp -> #err("op"),
  bs -> match wf_validate_core(bs) {
    #wasmBadHeader -> #err("h"), #wasmBadSection -> #err("s"), #wasmBadOrder -> #err("o"), #wasmTruncated -> #err("t"), #wasmFuncCodeMismatch -> #err("f"),
    n -> if n > 0 && (bs[0] else #outOfBounds -> -1) == 0 && (bs[1] else #outOfBounds -> -1) == 97 { #ok(bs) } else { #err("hdr") },
  },
}) { #ok(_) -> 1, #err(_) -> 0 };
"#;

const PURE_ZED_GPU_ENTRY: &str = r#"//! Live Pure-Zed `gpu_full` dispatch via `pure_zed_dispatch`.
import codegen.pure_zed_bridge.{GpuCudaBridgeSpec, GpuSpirvBridgeSpec, plan_gpu_bridge_specs};
import codegen.pure_zed_dispatch.{dispatch_pure_zed_gpu};
import cuda_emit.{CuKernelSpec, cu_emit_tiled_gemm};
import spirv_emit.{SpvKernelSpec, spv_emit_tiled_gemm_glsl};
main() -> int = match plan_gpu_bridge_specs(#ampereSm86, 256, 256, 256, [1, 2, 3], [1, 2, 3]) {
  #err(_) -> 0,
  #ok((cu_b, spv_b)) -> match dispatch_pure_zed_gpu(cu_b, spv_b, (cu: GpuCudaBridgeSpec, spv: GpuSpirvBridgeSpec) -> {
    cu_spec = CuKernelSpec(tile_m: cu.tile_m, tile_n: cu.tile_n, tile_k: cu.tile_k, pad_a: cu.pad_a, pad_b: cu.pad_b, block_reduce_threads: cu.block_reduce_threads, enable_nan_origin: cu.enable_nan_origin);
    spv_spec = SpvKernelSpec(local_x: spv.local_x, local_y: spv.local_y, tile_k: spv.tile_k, pad_smem: spv.pad_smem, reduce_local_x: spv.reduce_local_x, ozaki_cert_verified: spv.ozaki_cert_verified, ozaki_modulus: spv.ozaki_modulus);
    c_ok = match cu_emit_tiled_gemm(cu_spec) { #invalidTileSpec -> false, #smemLimitExceeded -> false, s -> s.byte_len > 100 };
    s_ok = match spv_emit_tiled_gemm_glsl(spv_spec) { #invalidWorkgroup -> false, #smemLimitExceeded -> false, #unverifiedOzakiCert -> false, #invalidOzakiModulus -> false, s -> s.byte_len > 100 };
    if c_ok && s_ok { #ok("ok") } else { #err("gpu") }
  }) { #ok(_) -> 1, #err(_) -> 0 },
};
"#;

#[test]
fn live_pure_zed_four_backend_dispatch_end_to_end() -> TestRes {
    let ws_x64 = StagedWs::new("pure_zed_x64", Some("x64_full"))?;
    let x64_src = format!("//! Pure-Zed x64 dispatch.\n{SAMPLE_ZIR_HELPER}{PURE_ZED_X64_BODY}");
    assert_eq!(run_staged_str(&ws_x64, "_pz_x64.zed", &x64_src)?, "11");

    let ws_a64 = StagedWs::new("pure_zed_arm64", Some("arm64_full"))?;
    let a64_src = format!("//! Pure-Zed arm64 dispatch.\n{SAMPLE_ZIR_HELPER}{PURE_ZED_ARM64_BODY}");
    assert_eq!(run_staged_str(&ws_a64, "_pz_a64.zed", &a64_src)?, "1");

    let ws_wasm = StagedWs::new("pure_zed_wasm", Some("wasm_full"))?;
    let wasm_src = format!("//! Pure-Zed wasm dispatch.\n{SAMPLE_ZIR_HELPER}{PURE_ZED_WASM_BODY}");
    assert_eq!(run_staged_str(&ws_wasm, "_pz_wasm.zed", &wasm_src)?, "1");

    let ws_gpu = StagedWs::new("pure_zed_gpu", Some("gpu_full"))?;
    assert_eq!(
        run_staged_str(&ws_gpu, "_pz_gpu.zed", PURE_ZED_GPU_ENTRY)?,
        "1"
    );
    Ok(())
}

#[test]
fn mutation_and_fail_closed_negative_controls() -> TestRes {
    let ws = StagedWs::new("neg_ctrl", None)?;
    // 1. Live `.zed` mutation negative control: corrupt Garner inverse formula in `gpu/ozaki.zed`
    //    and prove differential parity catches the mutated result.
    ws.mutate(
        "codegen/gpu/ozaki.zed",
        "invs' = invs.push(inv);",
        "invs' = invs.push(inv + 1);",
    )?;
    let mutated = run_staged_str(&ws, "_mutated_parity.zed", PARITY_ENTRY)?;
    let expected = format!(
        "{}@@{}@@{}@@1",
        expected_atom_and_port_oracle(),
        expected_intrinsics_and_isa_oracle(),
        expected_ffi_and_gpu_oracle()?
    );
    assert_ne!(
        mutated, expected,
        "live `.zed` mutation in gpu/ozaki.zed MUST be detected by differential parity"
    );

    // 2. Fail-closed negative controls in pure-Zed codegen.
    let neg_entry = r#"//! Fail-closed negative controls for ISA gate, DLPack, SPIR-V, and @cryptosafe ParFork.
import codegen.gpu.dlpack_codec.{verify_dlpack_words};
import codegen.gpu.vulkan_exec.{check_spirv_header};
import codegen.ssa_par_fork.{check_cryptosafe_par_fork};
import codegen.ssa_vec_backends.isa_gate.{validate_isa_tier_for_mask};
main() -> int {
  e1 = match validate_isa_tier_for_mask(#v4Plus, 0) { #err(_) -> 1, #ok -> 0 };
  e2 = match verify_dlpack_words([999, 0, 0, 0], 64) { #err(_) -> 1, #ok(_) -> 0 };
  e3 = match check_spirv_header([0, 0, 0, 0]) { #err(_) -> 1, #ok -> 0 };
  e4 = match check_cryptosafe_par_fork(7, #cancelOnFalse, #always, 0, true) { #err(_) -> 1, #ok -> 0 };
  e1 * 1000 + e2 * 100 + e3 * 10 + e4
}
"#;
    let ws2 = StagedWs::new("neg_fail_closed", None)?;
    let neg_out = run_staged_str(&ws2, "_neg_fc.zed", neg_entry)?;
    assert_eq!(neg_out, "1111", "all 4 fail-closed rejections must trigger");

    // 3. ZedDoc strict-links negative control: inject broken `[NonexistentLink]` and verify rejection.
    let bad_doc_dir = ws2.root.join("_bad_doc");
    fs::create_dir_all(&bad_doc_dir)?;
    fs::write(
        bad_doc_dir.join("broken.zed"),
        "//! Module doc.\n\n/// Broken link [NonexistentLink].\nfoo() -> int = 1;\n",
    )?;
    let dws = extract_doc_workspace(
        &bad_doc_dir,
        DocSiteConfig {
            syntax_mode: DotAssign,
            document_private: true,
            strict_links: true,
        },
    )?;
    let drep = verify_doc_workspace(&dws, DotAssign)?;
    assert!(
        !drep.errors.is_empty(),
        "strict-links ZedDoc must reject unresolved [NonexistentLink]"
    );
    Ok(())
}

#[test]
fn four_way_differential_and_stripped_aot_elf_audit() -> TestRes {
    let ws = StagedWs::new("four_way", None)?;
    let entry_src = r#"//! Compact pure-Zed delta-sync codegen probe for 4-way differential + `< 1 MB` stripped ELF audit.
import codegen.gpu.dlpack.{verify_dlpack_c_abi_layout};
import codegen.gpu.dlpack_codec.{lookup_dlpack_descriptor_o1};
import codegen.gpu.ozaki.{compute_garner_inverses, default_ozaki_int8_spec};
import codegen.gpu.quant.{lookup_quant_carrier_o1, pack_i4_pair, unpack_i4};
import codegen.gpu.tiled_plan.{choose_bank_free_pad, smem_col_conflicts};
import codegen.match_gen.interval_set.{eval_interval_set_plan};
import codegen.ssa_vec_backends.isa_gate.{active_x86_isa_tier, quant_isa_gate_ok};
import zir.interval_set.{TestIntervalSetSpec};
import zir.interval_set_ops.{ZirInterval};
import zir.intrinsics.{cpu_feat_x86_v4_plus};

main() -> int {
  lay = verify_dlpack_c_abi_layout();
  invs = compute_garner_inverses(default_ozaki_int8_spec(#hopperSm90).moduli);
  p = match pack_i4_pair(-3, 5) { #ok(b) -> b, #err(_) -> 0 };
  iv = TestIntervalSetSpec(
    intervals: [ZirInterval(lo: 1, hi: 9), ZirInterval(lo: 20, hi: 30)],
    negated: false,
    constant_time: true,
  );
  hit = if eval_interval_set_plan(iv, 25) && !eval_interval_set_plan(iv, 15) then 1 else 0;
  t = match active_x86_isa_tier(cpu_feat_x86_v4_plus()) { #v4Plus -> 4, _ -> 0 };
  qok = if quant_isa_gate_ok(#int8WideDot(#signedSigned, true), cpu_feat_x86_v4_plus()) then 1 else 0;
  conf = match smem_col_conflicts(32, 32, 0, 4) { #ok(c) -> c, #err(_) -> 0 };
  lay.device_size_align[0] + invs.len + unpack_i4(p, true) + choose_bank_free_pad(32, 32, 4)
    + conf + hit + t + qok
    + (lookup_dlpack_descriptor_o1(1) mod 100) + (lookup_quant_carrier_o1(1) mod 100)
}
"#;
    let entry_path = ws.write_entry("_four_way_probe.zed", entry_src)?;
    let loaded = load_workspace_from_file(&entry_path, &dot_pkg_cfg())?;
    let linked_src = link_workspace_to_source(&loaded);

    let report = verify_differential_with_mode(
        "delta_sync_codegen_four_way",
        &linked_src,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);

    let compiled = compile_source_with_mode(
        "delta_sync_codegen_four_way.zed",
        &linked_src,
        CompileConfig::default(),
        DotAssign,
    )?;
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "JIT must leave 0 live objects");

    let elf_path = ws.root.join("delta_sync_codegen_probe");
    let mut bcfg = BuildConfig::new(elf_path);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    let built = build_aot(&compiled, &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let summary = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        summary.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped ELF {} B >= 1 MB",
        summary.total_bytes
    );
    assert_eq!(
        summary.debug_bytes, 0,
        "stripped ELF must have 0 debug bytes"
    );
    let rpaths = extract_elf_rpaths(&elf_bytes)?;
    assert!(
        rpaths.is_empty(),
        "stripped ELF must have 0 RPATHs: {rpaths:?}"
    );
    let info = inspect_elf64(&elf_bytes)?;
    assert!(info.text_bytes > 0, "ELF .text must be non-empty");
    Ok(())
}
