//! Soundness, security, and boundary regression suite for `crates/zed-driver/src/`
//! Slice B (`agent_*`, `rpc_split/**`, `rpc_split_wire.rs`, `rt_compile_jit/**`,
//! `skills.rs`, `ad_lower.rs`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::agent_query_sem::alpha_hash_ast_decl_iter;
use zed_driver::rpc_split::{
    MAX_RPC_WIRE_FRAME_BYTES, RPC_WIRE_HEADER_BYTES, RPC_WIRE_MAGIC, RPC_WIRE_VERSION,
    RpcFrameKind, RpcRouteBinding, RpcSplitError, RpcSplitRequest, RpcWireFrame,
    RpcWireSchemaDigest, build_corpus_30_split_plan, build_rpc_split_plan, decode_wire_frame,
    decode_wire_frame_bounded, encode_wire_frame, validate_corpus_30_store_schema,
};
use zed_driver::{EditOp, EditOptions, edit_file, hash_source_hex, inspect_elf64, is_elf_magic};
use zed_intern::Interner;
use zed_opt::rpc_cut::{AuthorityPin, RpcEdge, RpcGraph};
use zed_span::FileId;
use zed_stage::StageLimits;
use zed_syntax::user_grammar::CORPUS_RPC_GRAMMAR_SOURCE;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed_slice_b_soundness_{prefix}_{}_{id}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[cfg(unix)]
#[test]
fn edit_package_file_rejects_symlink_escaping_package_root() -> TestRes {
    use std::os::unix::fs::symlink;
    let tmp = TempDir::new("symlink_escape")?;
    let pkg = tmp.path.join("pkg");
    let outside = tmp.path.join("outside");
    fs::create_dir_all(&pkg)?;
    fs::create_dir_all(&outside)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let secret = outside.join("secret.zed");
    let secret_src = "secret_fn(x: int) -> int = x + 1;\n";
    fs::write(&secret, secret_src)?;
    let link_path = pkg.join("evil.zed");
    symlink(&secret, &link_path)?;
    let opts = EditOptions {
        op: EditOp::Rename {
            old: "secret_fn".to_owned(),
            new: "pwned_fn".to_owned(),
        },
        expect_hash: hash_source_hex(secret_src),
        dry_run: false,
        force: true,
    };
    let err = edit_file(&link_path, &opts)
        .err()
        .ok_or("expected symlink escape outside package root to be rejected")?;
    assert!(
        (err.to_string().contains("symlink") || err.to_string().contains("outside package root")),
        "unexpected error: {err}"
    );
    assert_eq!(fs::read_to_string(&secret)?, secret_src);
    Ok(())
}

#[test]
fn alpha_hash_ast_decl_iter_preserves_debruijn_shadowing_and_alpha_equivalence() -> TestRes {
    let src = r#"
f1(a: int, b: int) -> int {
  x = a + b;
  {
    a = x * 2;
    a + b
  } + a
}
f2(p: int, q: int) -> int {
  y = p + q;
  {
    p = y * 2;
    p + q
  } + p
}
f3(a: int, b: int) -> int {
  x = a + b;
  {
    a = x * 2;
    b + a
  } + a
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let h1 = alpha_hash_ast_decl_iter(&parsed.arena, parsed.top_decls[0], &interner);
    let h2 = alpha_hash_ast_decl_iter(&parsed.arena, parsed.top_decls[1], &interner);
    let h3 = alpha_hash_ast_decl_iter(&parsed.arena, parsed.top_decls[2], &interner);
    assert_eq!(h1, h2, "alpha-equivalent shadowed decls must hash equally");
    assert_ne!(h1, h3, "distinct variable references must hash differently");
    Ok(())
}

#[test]
fn agent_elf_rejects_section_header_overflow_and_sht_nobits_strtab() -> TestRes {
    let mut hdr = vec![0u8; 64];
    hdr[0..4].copy_from_slice(b"\x7fELF");
    hdr[4] = 2; // ELFCLASS64
    hdr[5] = 1; // ELFDATA2LSB
    hdr[40..48].copy_from_slice(&64u64.to_le_bytes()); // e_shoff
    hdr[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    hdr[60..62].copy_from_slice(&u16::MAX.to_le_bytes()); // e_shnum
    assert!(is_elf_magic(&hdr));
    assert!(zed_driver::parse_explicit_release_triple("cpu").is_none());
    let cg_def =
        zed_codegen::strategy::TargetSpec::new(zed_codegen::strategy::TargetKind::X86_64Avx2);
    assert!(
        zed_driver::ReleaseTargetTriple::X86_64Linux
            .target_spec()
            .with_codegen_spec(cg_def)
            .to_codegen_target_spec()
            .threads_allowed()
    );
    let cg = zed_codegen::strategy::TargetSpec::new(zed_codegen::strategy::TargetKind::X86_64Avx2)
        .single_core()
        .no_threads()
        .freestanding();
    assert!(
        !zed_driver::ReleaseTargetTriple::X86_64Linux
            .target_spec()
            .with_codegen_spec(cg)
            .to_codegen_target_spec()
            .threads_allowed()
    );
    assert!(inspect_elf64(&hdr).is_err());
    let mut img = vec![0u8; 64 + 3 * 64 + 24];
    img[0..4].copy_from_slice(b"\x7fELF");
    img[4] = 2;
    img[5] = 1;
    img[40..48].copy_from_slice(&64u64.to_le_bytes()); // e_shoff = 64
    img[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize = 64
    img[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum = 3
    img[62..64].copy_from_slice(&0u16.to_le_bytes()); // e_shstrndx = 0 (SHT_NULL)
    let s1 = 64 + 64;
    img[s1 + 4..s1 + 8].copy_from_slice(&2u32.to_le_bytes());
    img[s1 + 24..s1 + 32].copy_from_slice(&(64u64 + 3 * 64).to_le_bytes());
    img[s1 + 32..s1 + 40].copy_from_slice(&24u64.to_le_bytes());
    img[s1 + 40..s1 + 44].copy_from_slice(&2u32.to_le_bytes());
    img[s1 + 56..s1 + 64].copy_from_slice(&24u64.to_le_bytes());
    let s2 = 64 + 2 * 64;
    img[s2 + 4..s2 + 8].copy_from_slice(&8u32.to_le_bytes());
    img[s2 + 24..s2 + 32].copy_from_slice(&0u64.to_le_bytes());
    img[s2 + 32..s2 + 40].copy_from_slice(&16u64.to_le_bytes());
    assert!(
        inspect_elf64(&img).is_err(),
        "SHT_NOBITS strtab must fail closed"
    );
    Ok(())
}

#[test]
fn rpc_split_wire_frame_and_spec_reject_overflow_truncation_and_oversized_cap() -> TestRes {
    let mut g = RpcGraph::new();
    let c = g.add_node("client", AuthorityPin::ClientOnly, false, false);
    let s = g.add_node("server", AuthorityPin::ServerOnly, false, false);
    g.add_edge(RpcEdge {
        src: c,
        dst: s,
        keypath: "api.req".to_owned(),
        schema_tag: "Req".to_owned(),
        wire_cost: 8,
        grammar_serializable: true,
        secret_payload: false,
    });
    g.add_edge(RpcEdge {
        src: s,
        dst: c,
        keypath: "api.resp".to_owned(),
        schema_tag: "Resp".to_owned(),
        wire_cost: 8,
        grammar_serializable: true,
        secret_payload: false,
    });
    let req = RpcSplitRequest {
        service_name: "svc".to_owned(),
        graph: g,
        store_pins: Vec::new(),
        client_capabilities: vec!["ui:read".to_owned()],
        server_capabilities: vec!["cap:srv".to_owned()],
        grammar_source: CORPUS_RPC_GRAMMAR_SOURCE.to_owned(),
        routes: vec![RpcRouteBinding {
            route_id: "api.op".to_owned(),
            request_keypath: "api.req".to_owned(),
            response_keypath: "api.resp".to_owned(),
            request_rule: "Request".to_owned(),
            response_rule: "Response".to_owned(),
            required_server_cap: "cap:srv".to_owned(),
            max_payload_bytes: MAX_RPC_WIRE_FRAME_BYTES + 1,
        }],
        stage_limits: StageLimits::default(),
    };
    assert!(matches!(
        build_rpc_split_plan(&req),
        Err(RpcSplitError::InvalidSpec { .. })
    ));
    assert!(matches!(
        decode_wire_frame(&[0u8; RPC_WIRE_HEADER_BYTES - 1]),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    let mut overflow_hdr = vec![0u8; RPC_WIRE_HEADER_BYTES + 4];
    overflow_hdr[0..4].copy_from_slice(&RPC_WIRE_MAGIC);
    overflow_hdr[4] = RPC_WIRE_VERSION;
    overflow_hdr[5] = 1; // Request
    overflow_hdr[6] = 1; // TextGrammar
    overflow_hdr[48..50].copy_from_slice(&1u16.to_le_bytes()); // route_len = 1
    overflow_hdr[50..54].copy_from_slice(&u32::MAX.to_le_bytes()); // payload_len = u32::MAX
    assert!(matches!(
        decode_wire_frame_bounded(&overflow_hdr, 1024),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    let setup = validate_corpus_30_store_schema()?;
    let plan = build_corpus_30_split_plan(&setup.validated_schema, &setup.interner)?;
    let frame = RpcWireFrame {
        kind: RpcFrameKind::Request,
        schema_digest: plan.wire_schema_digest,
        nonce: 1,
        route_id: "api.answer".to_owned(),
        payload: b"get apple".to_vec(),
    };
    let mut encoded = encode_wire_frame(&frame)?;
    let decoded = decode_wire_frame_bounded(&encoded, 1024)?;
    assert_eq!(decoded, frame);
    let last = encoded.len() - 1;
    encoded[last] ^= 0xFF;
    assert!(matches!(
        decode_wire_frame_bounded(&encoded, 1024),
        Err(RpcSplitError::FrameMalformed { .. })
    ));
    assert_eq!(RpcWireSchemaDigest([0u8; 32]).to_hex().len(), 64);
    Ok(())
}

#[test]
fn agent_targets_triples_and_elf_edge_coverage() -> TestRes {
    use zed_codegen::strategy::{TargetKind, TargetSpec as CodegenTargetSpec};
    use zed_driver::{
        ALL_RELEASE_TARGET_TRIPLES, BuildEnv, ReleaseTargetTriple, parse_explicit_release_triple,
        validate_release_triple_request,
    };
    assert!(ReleaseTargetTriple::from_index(99).is_none());
    assert!(parse_explicit_release_triple("host").is_none());
    for (idx, &t) in ALL_RELEASE_TARGET_TRIPLES.iter().enumerate() {
        let idx_u8 = u8::try_from(idx)?;
        assert_eq!(ReleaseTargetTriple::from_index(idx_u8), Some(t));
        assert!(!t.bin_format().is_empty());
        assert!(!t.abi_profile().is_empty());
        assert!(t.ptr_bits() == 32 || t.ptr_bits() == 64);
        let cg = CodegenTargetSpec::new(TargetKind::X86_64Avx2)
            .single_core()
            .freestanding()
            .no_threads();
        let spec = t.target_spec().with_codegen_spec(cg);
        let back = spec.to_codegen_target_spec();
        assert!(!back.threads_allowed());
        let env = BuildEnv::for_triple(t);
        assert!(env.is_hermetic());
        let env_cg = env.with_codegen_spec(cg);
        assert!(!env_cg.target.has_threads);
        let injected = env
            .inject_s0_constants("f() -> int = ZED_TARGET_PTR_BITS")
            .ok_or("expected ZED_TARGET_PTR_BITS injection")?;
        assert!(injected.contains("ZED_TARGET_PTR_BITS ="));
        assert!(
            env.inject_s0_constants(
                "ZED_TARGET_PTR_BITS = 64;\nf() -> int = ZED_TARGET_PTR_BITS;\n"
            )
            .is_none()
        );
        assert!(
            env.inject_s0_constants("f() -> int = NOT_ZED_TARGET_PTR_BITS_X;\n")
                .is_none()
        );
    }
    let err = validate_release_triple_request(ReleaseTargetTriple::X86_64Linux, Some("cranelift"))
        .err()
        .ok_or("expected non-pure-zed release cross-target to fail")?;
    assert!(err.unsupported_feature.contains("pure-zed"));
    assert!(inspect_elf64(b"not an elf").is_err());
    let mut bad_shstr = vec![0u8; 64 + 64];
    bad_shstr[0..4].copy_from_slice(b"\x7fELF");
    bad_shstr[4] = 2;
    bad_shstr[5] = 1;
    bad_shstr[40..48].copy_from_slice(&64u64.to_le_bytes());
    bad_shstr[58..60].copy_from_slice(&64u16.to_le_bytes());
    bad_shstr[60..62].copy_from_slice(&1u16.to_le_bytes());
    bad_shstr[62..64].copy_from_slice(&5u16.to_le_bytes());
    assert!(inspect_elf64(&bad_shstr).is_err());
    let mut bad_sym = vec![0u8; 64 + 2 * 64 + 16];
    bad_sym[0..4].copy_from_slice(b"\x7fELF");
    bad_sym[4] = 2;
    bad_sym[5] = 1;
    bad_sym[40..48].copy_from_slice(&64u64.to_le_bytes());
    bad_sym[58..60].copy_from_slice(&64u16.to_le_bytes());
    bad_sym[60..62].copy_from_slice(&2u16.to_le_bytes());
    let s1 = 64 + 64;
    bad_sym[s1 + 4..s1 + 8].copy_from_slice(&2u32.to_le_bytes()); // SHT_SYMTAB
    bad_sym[s1 + 24..s1 + 32].copy_from_slice(&(64u64 + 2 * 64).to_le_bytes());
    bad_sym[s1 + 32..s1 + 40].copy_from_slice(&16u64.to_le_bytes()); // not multiple of 24
    bad_sym[s1 + 40..s1 + 44].copy_from_slice(&0u32.to_le_bytes()); // link=0 (SHT_NULL)
    assert!(inspect_elf64(&bad_sym).is_err());
    Ok(())
}

#[test]
fn agent_dev_mem_and_size_workspace_coverage() -> TestRes {
    use zed_driver::{dev_snapshot_file, mem_report_source, size_source};
    let tmp = TempDir::new("dev_mem_size")?;
    let pkg = tmp.path.join("pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(pkg.join("lib.zed"), "helper(x: int) -> int = x + 1;\n")?;
    let main_path = pkg.join("main.zed");
    let main_src =
        "import lib;\nextra(y: int) -> int = y + 2;\nmain() -> int = lib.helper(extra(39));\n";
    fs::write(&main_path, main_src)?;
    let snap = dev_snapshot_file(&main_path)?;
    assert!(!snap.unit_hash.is_empty());
    let solo = tmp.path.join("solo.zed");
    fs::write(&solo, "f(x: int) -> int = x + 1;\n")?;
    assert!(!dev_snapshot_file(&solo)?.unit_hash.is_empty());
    let mem_src = "dup(xs: [int]) -> [[int]] = [xs, xs];\nmain() -> int = len(dup([1, 2]));\n";
    let mem = mem_report_source("mem.zed", mem_src)?;
    assert!(!mem.functions.is_empty());
    let size_src =
        "calc(a: int, b: int) -> int = a / b else #divByZero -> 0;\nmain() -> int = calc(10, 2);\n";
    let sz = size_source("sz.zed", size_src)?;
    assert!(!sz.items.is_empty());
    Ok(())
}

#[test]
fn agent_edit_member_param_and_workspace_rename_coverage() -> TestRes {
    use zed_driver::{QueryMode, edit_source, query_file};
    let src = r#"struct Pt { x: int, y: int }
Pt.sum(k: int) -> int = k;
use_pt(p: Pt) -> int {
  x = 1;
  q = Pt(x:, y: p.y);
  r = Pt(x: 2, y: 3);
  s = q with { x = 4 };
  match s {
    Pt(x:, y: _) -> x + r.x + p.sum(1)
  }
}
zero_fn() -> int = 1;
"#;
    let ro = |op| EditOptions {
        op,
        expect_hash: hash_source_hex(src),
        dry_run: true,
        force: false,
    };
    let field_out = edit_source(
        "pt.zed",
        src,
        &ro(EditOp::Rename {
            old: "Pt.x".into(),
            new: "px".into(),
        }),
    )?;
    assert!(field_out.formatted.contains("px: int") && field_out.formatted.contains("r.px"));
    assert!(field_out.formatted.contains("px: x"));
    assert!(
        edit_source(
            "pt.zed",
            src,
            &ro(EditOp::Rename {
                old: "x".into(),
                new: "xx".into()
            })
        )?
        .formatted
        .contains("x: xx")
    );
    let meth_out = edit_source(
        "pt.zed",
        src,
        &ro(EditOp::Rename {
            old: "Pt.sum".into(),
            new: "total".into(),
        }),
    )?;
    assert!(meth_out.formatted.contains("p.total(1)"));
    let add_out = edit_source(
        "pt.zed",
        src,
        &ro(EditOp::AddParam {
            func: "zero_fn".into(),
            param_name: "k".into(),
            param_type: "int".into(),
            default_expr: "0".into(),
        }),
    )?;
    assert!(add_out.formatted.contains("zero_fn(k: int)"));
    for bad_op in [
        EditOp::AddParam {
            func: "missing_fn".into(),
            param_name: "k".into(),
            param_type: "int".into(),
            default_expr: "0".into(),
        },
        EditOp::Rename {
            old: "missing".into(),
            new: "o".into(),
        },
        EditOp::ReplaceDecl {
            name: "zero_fn".into(),
            body: "   ".into(),
        },
    ] {
        assert!(edit_source("pt.zed", src, &ro(bad_op)).is_err());
    }
    let fsrc = "@foreign(\"c\", \"strlen\")\nc_strlen(n: int) -> int = n;\n";
    let fopt = EditOptions {
        op: EditOp::Rename {
            old: "c_strlen".into(),
            new: "my_strlen".into(),
        },
        expect_hash: hash_source_hex(fsrc),
        dry_run: true,
        force: false,
    };
    assert!(edit_source("f.zed", fsrc, &fopt).is_err());
    let tmp = TempDir::new("ws_edit_query")?;
    let pkg = tmp.path.join("pkg");
    fs::create_dir_all(&pkg)?;
    fs::write(pkg.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let lib_path = pkg.join("lib.zed");
    let lib_src = "bump(x: int) -> int = x + 1;\n";
    fs::write(&lib_path, lib_src)?;
    let main_path = pkg.join("main.zed");
    fs::write(&main_path, "import lib;\nmain() -> int = lib.bump(41);\n")?;
    let q_refs = query_file(&lib_path, &QueryMode::Refs("bump".to_owned()))?;
    assert!(!q_refs.hits.is_empty());
    let q_callers = query_file(&main_path, &QueryMode::Calls("main".to_owned()))?;
    assert!(!q_callers.hits.is_empty());
    let _ = query_file(&main_path, &QueryMode::Duplicates)?;
    let _ = query_file(&main_path, &QueryMode::UsesPort("io".to_owned()))?;
    let solo_q = tmp.path.join("solo_q.zed");
    fs::write(&solo_q, "f(x: int) -> int = x + 1;\n")?;
    assert!(
        !query_file(&solo_q, &QueryMode::Refs("f".to_owned()))?
            .hits
            .is_empty()
    );
    let ws_opts = EditOptions {
        op: EditOp::Rename {
            old: "bump".to_owned(),
            new: "inc".to_owned(),
        },
        expect_hash: hash_source_hex(lib_src),
        dry_run: false,
        force: false,
    };
    let ws_out = edit_file(&lib_path, &ws_opts)?;
    assert!(ws_out.formatted.contains("inc("));
    assert!(fs::read_to_string(&main_path)?.contains("lib.inc(41)"));
    Ok(())
}
