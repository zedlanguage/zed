//! Smoke and Slice-D coverage closure unit tests for top-level [`super`] driver entrypoints.

use std::collections::BTreeMap;
use std::fs;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, IntRange, Value};
use zed_num::{CanonF64, Int, Rat};
use zed_resolve::{
    ByteEntryKind, ManifestError, Namespace, PackageByteEntry, PinFile, ResolveError,
    TypoSuggestion, UnitId,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{BytePos, FileId, Span};
use zed_stage::{CompileNodeId, CycleWitness};
use zed_syntax::SyntaxMode;
use zed_zir::{NodeId, ZirNode, ZirOp, ZirRegion};

use super::*;

#[test]
fn driver_checks_source_and_runs_verified_jit_pipeline() {
    let summary = check_source("x = 20 + 22;\n").unwrap();
    assert_eq!(summary.token_count, 6);
    assert!(summary.diagnostics.is_empty());

    let graph = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![
                ZirNode {
                    op: ZirOp::ConstI64(20),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::ConstI64(22),
                    inputs: vec![],
                },
                ZirNode {
                    op: ZirOp::AddI64,
                    inputs: vec![NodeId(0), NodeId(1)],
                },
            ],
            result: Some(NodeId(2)),
        }],
    };
    let run = optimize_verify_and_run_i64(&graph, OptLevel::Fast).unwrap();
    assert_eq!(run.grade, Grade::Proved);
    assert_eq!(run.result, 42);

    assert!(matches!(
        check_source("x = @;\n"),
        Err(DriverError::Syntax(_))
    ));
    assert!(optimize_verify_and_run_i64(&ZirGraph { regions: vec![] }, OptLevel::Fast).is_err());
    let bad_op_graph = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::MakeTuple,
                inputs: vec![],
            }],
            result: Some(NodeId(0)),
        }],
    };
    assert!(optimize_verify_and_run_i64(&bad_op_graph, OptLevel::Fast).is_err());

    let mut rt = zed_rt::RtContext::default();
    assert_eq!(check_zero_leaks(&rt), Ok(0));
    let w = rt
        .heap
        .alloc_rope_str_owned("probe-heap-leak-object")
        .unwrap();
    assert_eq!(
        check_zero_leaks(&rt),
        Err(DriverError::HeapLeak { live_objects: 1 })
    );
    rt.heap.release(w).unwrap();
    assert!(matches!(rt_err("r"), DriverError::Runtime(_)));
    assert!(matches!(io_err("i"), DriverError::Io(_)));
}

#[test]
fn slice_d_cov_value_codec_and_typed_edges() {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut interner = Interner::new();
    let tag_ok = interner.intern("ok");
    let k_x = interner.intern("x");
    let k_y = interner.intern("y");

    let mut rec = BTreeMap::new();
    rec.insert(k_x, Value::Int(Int::from(7)));
    rec.insert(k_y, Value::Bool(true));
    let mut fam = BTreeMap::new();
    fam.insert(Value::Int(Int::from(1)), Value::Str("one".to_owned()));
    fam.insert(Value::Int(Int::from(2)), Value::Str("two".to_owned()));

    let samples = vec![
        Value::Unit,
        Value::Bool(false),
        Value::Int(Int::from(-42)),
        Value::Rat(Rat::new(Int::from(3), Int::from(4)).unwrap()),
        Value::F64(CanonF64::new(1.5)),
        Value::Str("hello-world-longer-rope-string-0123456789".to_owned()),
        Value::Bytes(vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
        Value::Range(IntRange::open(Int::from(3))),
        Value::Range(IntRange::closed(Int::from(1), Int::from(5))),
        Value::Range(IntRange::half_open(Int::from(1), Int::from(5))),
        Value::IntervalSet(vec![(1, 3), (7, 9)]),
        Value::Atom {
            name: tag_ok,
            payload: vec![],
        },
        Value::Atom {
            name: tag_ok,
            payload: vec![Value::Int(Int::from(9)), Value::Bool(true)],
        },
        Value::Tuple(vec![Value::Int(Int::from(1)), Value::Str("a".to_owned())]),
        Value::Record(BTreeMap::new()),
        Value::Record(rec.clone()),
        Value::Family(fam.clone()),
    ];
    for v in &samples {
        let w = kernel_to_word(&mut ctx, v).expect("kernel_to_word");
        let wref = w.as_ref(&ctx.heap).expect("wref");
        let back = word_to_kernel(&ctx, wref).expect("word_to_kernel");
        assert!(
            values_bit_identical(v, &back),
            "mismatch for {v:?} vs {back:?}"
        );
        let surf = format_word_surface(&ctx, wref, &interner);
        assert!(!surf.is_empty());
        let canon = crate::value_codec::format_owned_canonical(&ctx, &w);
        assert!(!canon.is_empty());
        let (eq, s1, s2) = crate::value_codec::surface_eq_and_format_owned(&ctx, &w, &w, &interner);
        assert!(eq && s1 == s2);
        ctx.heap.release(w).unwrap();
    }

    // Stepped range formatting and decode error + PSet decode/format.
    let stepped = ctx.heap.alloc_range_owned(0, 10, 2, true).unwrap();
    let sref = stepped.as_ref(&ctx.heap).unwrap();
    assert!(format_word_surface(&ctx, sref, &interner).contains("by 2"));
    assert!(word_to_kernel(&ctx, sref).is_err());
    ctx.heap.release(stepped).unwrap();

    let w1 = OwnedWord::int(1);
    let w2 = OwnedWord::int(2);
    let pset = ctx.heap.alloc_pset_owned(&[&w1, &w2]).unwrap();
    let pref = pset.as_ref(&ctx.heap).unwrap();
    assert!(format_word_surface(&ctx, pref, &interner).starts_with("Set("));
    assert!(matches!(word_to_kernel(&ctx, pref), Ok(Value::Family(_))));
    ctx.heap.release(pset).unwrap();
    ctx.heap.release(w1).unwrap();
    ctx.heap.release(w2).unwrap();

    // Range out-of-i64 error & values_bit_identical negative edges.
    let huge = Int::from(i128::MAX);
    assert!(kernel_to_word(&mut ctx, &Value::Range(IntRange::open(huge.clone()))).is_err());
    assert!(
        kernel_to_word(
            &mut ctx,
            &Value::Range(IntRange::half_open(Int::from(0), huge))
        )
        .is_err()
    );
    assert!(!values_bit_identical(
        &Value::F64(CanonF64::new(-0.0)),
        &Value::F64(CanonF64::new(0.0))
    ));
    assert!(!values_bit_identical(
        &Value::Tuple(vec![Value::Unit]),
        &Value::Tuple(vec![])
    ));
    assert!(!values_bit_identical(
        &Value::Atom {
            name: tag_ok,
            payload: vec![Value::Unit]
        },
        &Value::Atom {
            name: tag_ok,
            payload: vec![]
        },
    ));
    let mut rec2 = BTreeMap::new();
    rec2.insert(k_y, Value::Bool(true));
    assert!(!values_bit_identical(
        &Value::Record(rec),
        &Value::Record(rec2)
    ));
    assert!(values_bit_identical(
        &Value::Family(fam.clone()),
        &Value::Family(fam)
    ));
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn slice_d_cov_codec_eval_and_diag_bridge_and_workspace_diags() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    // codec_eval: atom pass-through, invalid param, depth > 3, huge int, bad_encoding, f64/bytes/str/tuple.
    assert_eq!(
        crate::codec_eval::apply(1, 0, Value::atom(atoms.invalid), atoms),
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        crate::codec_eval::apply(9999, 0, Value::Int(Int::from(1)), atoms),
        Value::atom(atoms.invalid)
    );
    let deep = Value::Tuple(vec![Value::Tuple(vec![Value::Tuple(vec![Value::Tuple(
        vec![Value::Tuple(vec![])],
    )])])]);
    assert_eq!(
        crate::codec_eval::apply(34, 0, deep, atoms),
        Value::atom(atoms.invalid)
    );
    let huge = Value::Int(Int::from(i128::MAX));
    assert_eq!(
        crate::codec_eval::apply(1, 0, huge, atoms),
        Value::atom(atoms.invalid)
    );
    assert_eq!(
        crate::codec_eval::apply(1, 0, Value::Unit, atoms),
        Value::atom(atoms.invalid)
    );
    let _ = crate::codec_eval::apply(1, 0, Value::F64(CanonF64::new(1.25)), atoms);
    let _ = crate::codec_eval::apply(1, 0, Value::Bytes(vec![0xff, 0xfe]), atoms);
    let _ = crate::codec_eval::apply(1, 0, Value::Str("abc".to_owned()), atoms);

    // diag_bridge: cycle_witnesses_to_docs + resolve_error variants + foreign keyword hints.
    let cw = CycleWitness {
        once_node: CompileNodeId(1),
        cycle_nodes: vec![CompileNodeId(1), CompileNodeId(2), CompileNodeId(1)],
    };
    let cdocs = crate::diag_bridge::cycle_witnesses_to_docs(&[cw]);
    assert_eq!(cdocs.len(), 1);
    assert_eq!(cdocs[0].code, "E_STAGE_CYCLE");

    let sp = Span::new(FileId(0), BytePos(0), BytePos(3));
    let s_fn = interner.intern("fn");
    let s_let = interner.intern("let");
    let s_a = interner.intern("alpha");
    let s_u = interner.intern("mod_u");
    let resolve_errs = vec![
        ResolveError::UnresolvedName {
            name: s_fn,
            namespace: Namespace::Value,
            span: sp,
            suggestions: vec![],
        },
        ResolveError::UnresolvedName {
            name: s_let,
            namespace: Namespace::Value,
            span: sp,
            suggestions: vec![],
        },
        ResolveError::DuplicateDef {
            name: s_a,
            namespace: Namespace::Value,
            first: sp,
            second: sp,
        },
        ResolveError::AmbiguousName {
            name: s_a,
            span: sp,
            candidates: vec![],
        },
        ResolveError::InvalidThis { span: sp },
        ResolveError::UnusedBinding {
            name: s_a,
            span: sp,
        },
        ResolveError::PrivateItem {
            name: s_a,
            unit: s_u,
            span: sp,
        },
        ResolveError::UnknownUnit {
            path: vec![s_u, s_a],
            span: sp,
        },
        ResolveError::UnknownImportItem {
            unit: s_u,
            item: s_a,
            span: sp,
            suggestions: vec![TypoSuggestion {
                name: s_a,
                distance: 1,
            }],
        },
        ResolveError::UnitImportCycle {
            cycle: vec![UnitId(0), UnitId(1)],
            names: vec![s_u, s_a],
        },
        ResolveError::MissingCapability {
            capability: s_a,
            span: sp,
            unit: UnitId(0),
        },
        ResolveError::DuplicateBinding(s_a),
        ResolveError::UnboundName(s_a),
        ResolveError::ImportCycle(s_a),
    ];
    let rdocs = crate::diag_bridge::resolve_errors_to_docs(&resolve_errs, &interner);
    assert_eq!(rdocs.len(), resolve_errs.len());

    // workspace_diags: all ManifestError variants + missing_unit_file_doc + local strip edits.
    let m_errs = vec![
        ManifestError::Syntax {
            message: "bad".to_owned(),
            span: sp,
        },
        ManifestError::NonBindDecl { span: sp },
        ManifestError::UnknownKey {
            key: "nam".to_owned(),
            span: sp,
            suggestion: Some("name".to_owned()),
        },
        ManifestError::DuplicateKey {
            key: "name".to_owned(),
            first: sp,
            second: sp,
        },
        ManifestError::NonStringLiteral {
            key: "name".to_owned(),
            span: sp,
        },
        ManifestError::InvalidGrant {
            detail: "bad".to_owned(),
            span: sp,
        },
        ManifestError::InvalidPrelude {
            value: "bad".to_owned(),
            span: sp,
        },
        ManifestError::InvalidOption {
            detail: "bad".to_owned(),
            span: sp,
        },
        ManifestError::InvalidCprefix {
            value: "BAD".to_owned(),
            span: sp,
        },
        ManifestError::InvalidLibrary {
            detail: "bad".to_owned(),
            span: sp,
        },
    ];
    for e in &m_errs {
        assert!(
            crate::workspace_diags::manifest_error_to_doc(e)
                .code
                .0
                .starts_with("E_MANIFEST_")
        );
    }
    let mdoc =
        crate::workspace_diags::missing_unit_file_doc("utl", "utl.zed", sp, &["util".to_owned()]);
    assert!(!mdoc.repairs.is_empty());
    let strip_src = "f(x: int) -> int {\n  local y = x + 1;\n  y\n}\n";
    let parsed =
        zed_syntax::parse_module_with_mode(FileId(0), strip_src, &mut interner, SyntaxMode::Legacy);
    let mut strip_edits = Vec::new();
    crate::workspace_diags::collect_legacy_block_local_strip_edits(
        strip_src,
        &parsed.arena,
        &mut strip_edits,
    );
}

#[test]
fn slice_d_cov_diamond_format_tree_zedi_cache_and_targets() {
    let tmp = crate::oracle::TempDirGuard::new("slice_d_cov").unwrap();
    // pin_ops_diamond_model: from_entries, from_dir, DiamondPinIndex::{len, is_empty, verify_digest_fast}, DepPurity.
    let dep_dir = tmp.dir.join("dep_pkg");
    fs::create_dir_all(&dep_dir).unwrap();
    fs::write(dep_dir.join("mod.zed"), "f() -> int = 1;\n").unwrap();
    let spec_dir = DiamondDepSpec::from_dir("dep", &dep_dir, DepPurity::Pure).unwrap();
    let spec_mem = DiamondDepSpec::from_entries(
        "dep",
        &[PackageByteEntry {
            rel_path: "mod.zed".to_owned(),
            kind: ByteEntryKind::File,
            content: b"f() -> int = 1;\n".to_vec(),
        }],
        DepPurity::Pure,
    );
    assert_eq!(spec_dir.digest, spec_mem.digest);
    let mut pur = DepPurity::Pure;
    pur.merge(&DepPurity::AmbientCapabilities {
        grants: vec![],
        has_ffi_libraries: false,
    });
    assert_eq!(pur.capability_labels(), vec!["ambient".to_owned()]);
    assert!(DepPurity::Pure.capability_labels().is_empty());
    let empty_idx = DiamondPinIndex::from_pin_file(&PinFile::new());
    assert!(empty_idx.is_empty());
    assert_eq!(empty_idx.len(), 0);
    assert!(!empty_idx.verify_digest_fast("dep", spec_dir.digest));

    // format_tree: discover_zed_files skipping .git/target/build, format_path_with, is_clean, format_source_verified_with_mode.
    fs::create_dir_all(tmp.dir.join(".git")).unwrap();
    fs::create_dir_all(tmp.dir.join("target")).unwrap();
    fs::create_dir_all(tmp.dir.join("build")).unwrap();
    fs::write(tmp.dir.join(".git/skip.zed"), "a() -> int = 1;\n").unwrap();
    fs::write(tmp.dir.join("target/skip.zed"), "a() -> int = 1;\n").unwrap();
    let zfile = tmp.dir.join("ok.zed");
    fs::write(&zfile, "a(x:int)->int=x+1;\n").unwrap();
    let discovered = discover_zed_files(&tmp.dir).unwrap();
    assert!(discovered.iter().any(|p| p == &zfile));
    assert!(
        !discovered
            .iter()
            .any(|p| p.to_string_lossy().contains("skip.zed"))
    );
    let rep_chk = format_path(&tmp.dir, true).unwrap();
    assert!(!rep_chk.is_clean(true));
    assert!(rep_chk.is_clean(false));
    let rep_bad = format_path_with(&zfile, false, |_n, _s| {
        Ok(FormatOutput {
            formatted: "a(x: int) -> int = x + 999;\n".to_owned(),
            changed: true,
        })
    })
    .unwrap();
    assert_eq!(rep_bad.failed, 1);
    let _ = format_source_verified_with_mode(
        "ok.zed",
        "a(x: int) -> int = x + 1;\n",
        SyntaxMode::DotAssign,
    )
    .unwrap();

    // zedi_cache: from_env, stale tmp cleanup, corrupt/oversized/bypassed, max_entries == 0.
    let _env_cfg = ZediCacheConfig::from_env(false);
    let cache_root = tmp.dir.join("zedi_root");
    let store_dir = cache_root.join(ZEDI_SUBDIR);
    fs::create_dir_all(&store_dir).unwrap();
    fs::write(store_dir.join(".tmp-zedi-stale-1"), b"junk").unwrap();
    let mut cfg = ZediCacheConfig::with_root(cache_root.clone(), false);
    cfg.max_entries = 2;
    let mut cache = ZediDiskCache::open(cfg).unwrap();
    let key = Digest::from_bytes([1u8; 32]);
    let sum = build_zedi_summary(&ZediUnitInput {
        unit_path: "m".to_owned(),
        abi_tag: "x86_64".to_owned(),
        exports: vec![],
        deps: vec![],
        private_body: "1".to_owned(),
        s0_payload: vec![],
    });
    let _ = cache.put(key, &sum).unwrap();
    // Corrupt the on-disk file and verify fail-closed eviction.
    fs::write(cache.path_for(key), b"corrupt-frame").unwrap();
    assert!(matches!(
        cache.get(key),
        ZediCacheLookup::Miss(ZediMissReason::Corrupt(_))
    ));
    let mut zero_cfg = ZediCacheConfig::with_root(cache_root, false);
    zero_cfg.max_entries = 0;
    let mut zero_cache = ZediDiskCache::open(zero_cfg).unwrap();
    assert_eq!(zero_cache.put(key, &sum).unwrap().entry_count, 0);

    // agent_targets: TargetSpec::allows_threads + render_targets_plain + check_host_tools.
    for spec in crate::agent_targets::SEVEN_TARGETS {
        let _ = spec.allows_threads();
    }
    let _ = crate::agent_targets::render_targets_report(false);

    // test_runner: zero-arg test_*, method tests, failing test, empty file.
    let src_tests = "struct Box { v: int }\nBox.inc() -> int = this.v + 1\ntest { Box(v: 2) -> 3 }\nBox.add(n: int) -> int = this.v + n\ntest { (Box(v: 2), 5) -> 7 }\ntest_ok() -> bool = true;\ntest_fail() -> bool = false;\n";
    let trep = run_tests_source_with_mode(
        "t.zed",
        src_tests,
        &RunConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    assert_eq!(trep.passed, 3);
    assert_eq!(trep.failed, 1);
    let empty_rep = run_tests_source_with_mode(
        "e.zed",
        "f(x: int) -> int = x;\n",
        &RunConfig::default(),
        SyntaxMode::DotAssign,
    )
    .unwrap();
    assert_eq!(empty_rep.passed, 0);
}
