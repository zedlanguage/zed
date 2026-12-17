//! Unit tests for `dbsp_eval` covering atom passthrough, value codec depth/type
//! limits, all `DbspFail` mappings (`Invalid`, `Overflow`, `FuelExhausted`), and
//! all `DbspVal` write variants (`Unit`, `Bool`, `Int`, `Tuple`, `List`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Value};
use zed_rt::abi_dbsp_word::{DbspVal, dbsp_op};

use super::{apply, read, write};

fn mk_atoms() -> BuiltinAtoms {
    let mut interner = Interner::new();
    BuiltinAtoms::from_interner(&mut interner)
}

fn triple(k: i64, v: i64, w: i64) -> Value {
    Value::Tuple(vec![
        Value::Int(k.into()),
        Value::Int(v.into()),
        Value::Int(w.into()),
    ])
}

#[test]
fn dbsp_eval_atom_passthrough_and_invalid_codecs() {
    let atoms = mk_atoms();

    // Atom in a, b, or c short-circuits immediately.
    let err_a = Value::atom(atoms.not_found);
    assert_eq!(
        apply(
            dbsp_op::ZSET_NEW,
            err_a.clone(),
            Value::Unit,
            Value::Unit,
            atoms
        ),
        err_a
    );
    let err_b = Value::atom(atoms.empty);
    assert_eq!(
        apply(
            dbsp_op::ZSET_NEW,
            Value::Unit,
            err_b.clone(),
            Value::Unit,
            atoms
        ),
        err_b
    );
    let err_c = Value::atom(atoms.div_by_zero);
    assert_eq!(
        apply(
            dbsp_op::ZSET_NEW,
            Value::Unit,
            Value::Unit,
            err_c.clone(),
            atoms
        ),
        err_c
    );

    // Unsupported carrier value (Str) maps to atoms.invalid.
    let bad_str = apply(
        dbsp_op::ZSET_NEW,
        Value::Str("unsupported".to_owned()),
        Value::Unit,
        Value::Unit,
        atoms,
    );
    assert_eq!(bad_str, Value::atom(atoms.invalid));

    // Nested unsupported carrier inside Tuple triggers `?` in `read`.
    let nested_bad = Value::Tuple(vec![Value::Bool(true), Value::Str("nope".to_owned())]);
    assert_eq!(
        apply(
            dbsp_op::ZSET_NEW,
            nested_bad,
            Value::Unit,
            Value::Unit,
            atoms
        ),
        Value::atom(atoms.invalid)
    );

    // Depth > 5 nesting returns None in `read` -> atoms.invalid.
    let mut deep = Value::Int(1.into());
    for _ in 0..7 {
        deep = Value::Tuple(vec![deep]);
    }
    assert_eq!(read(&deep, 0), None);
    assert_eq!(
        apply(dbsp_op::ZSET_NEW, deep, Value::Unit, Value::Unit, atoms),
        Value::atom(atoms.invalid)
    );

    // Bool read & write round-trip plus Unit write.
    assert_eq!(read(&Value::Bool(true), 0), Some(DbspVal::Bool(true)));
    assert_eq!(read(&Value::Unit, 0), Some(DbspVal::Unit));
    assert_eq!(write(DbspVal::Unit), Value::Unit);
    assert_eq!(write(DbspVal::Bool(false)), Value::Bool(false));
    assert_eq!(write(DbspVal::Int(42)), Value::Int(42.into()));
    assert_eq!(
        write(DbspVal::Tuple(vec![DbspVal::Bool(true), DbspVal::Unit])),
        Value::Tuple(vec![Value::Bool(true), Value::Unit])
    );
}

#[test]
fn dbsp_eval_valid_and_all_failure_mappings() {
    let atoms = mk_atoms();

    // Valid ZSET_COUNT -> Int.
    let z1 = Value::Tuple(vec![triple(1, 10, 3), triple(2, 20, 4)]);
    let cnt = apply(dbsp_op::ZSET_COUNT, z1, Value::Unit, Value::Unit, atoms);
    assert_eq!(cnt, Value::Int(7.into()));

    // Unknown opcode -> DbspFail::Invalid -> atoms.invalid.
    let bad_op = apply(999, Value::Unit, Value::Unit, Value::Unit, atoms);
    assert_eq!(bad_op, Value::atom(atoms.invalid));

    // Weight overflow in ZSET_ADD -> DbspFail::Overflow -> atoms.out_of_bounds.
    let max_z = Value::Tuple(vec![triple(1, 1, i64::MAX)]);
    let one_z = Value::Tuple(vec![triple(1, 1, 1)]);
    let ovf = apply(dbsp_op::ZSET_ADD, max_z, one_z, Value::Unit, atoms);
    assert_eq!(ovf, Value::atom(atoms.out_of_bounds));

    // Nested fixpoint with chain 0->1->2->3 and fuel max_steps=1 -> FuelExhausted -> atoms.boundary.
    let edges = Value::Tuple(vec![triple(0, 1, 1), triple(1, 2, 1), triple(2, 3, 1)]);
    let seed_waves = Value::Tuple(vec![Value::Tuple(vec![triple(0, 0, 1)])]);
    let exhausted = apply(
        dbsp_op::STREAM_NESTED_FIX,
        edges,
        seed_waves,
        Value::Int(1.into()),
        atoms,
    );
    assert_eq!(exhausted, Value::atom(atoms.boundary));

    // Valid WAVE_VALIDATE_GRAPH returns Bool through `write(DbspVal::Bool(..))`.
    let depths = Value::Tuple(vec![Value::Int(0.into()), Value::Int(0.into())]);
    let g_edges = Value::Tuple(vec![Value::Tuple(vec![
        Value::Int(0.into()),
        Value::Int(1.into()),
        Value::Int(0.into()),
        Value::Int(0.into()),
        Value::Int(0.into()),
    ])]);
    let valid_g = apply(
        dbsp_op::WAVE_VALIDATE_GRAPH,
        depths,
        g_edges,
        Value::Unit,
        atoms,
    );
    assert_eq!(valid_g, Value::Bool(true));
}

#[test]
fn slice_d_cov_final_closure_batch_c() {
    use zed_intern::Interner;
    use zed_kernel::{BuiltinAtoms, PortHost, Value};
    use zed_num::Int;
    use zed_resolve::GrantViolation;
    use zed_rt::{MainLimits, OwnedWord, PortCaps, RtContext, RtHeap, Word};
    use zed_span::Span;
    use zed_zir::port_ops::{OP_FS_READ_BYTES, OP_FS_WRITE_BYTES, OP_STDIN_READ_BYTES};

    let tmp = std::env::temp_dir().join(format!("zed_slice_d_c_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    // 1. r7_wire_eval: Some(&interner) exercises permissionDenied closure (L230).
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let _ = interner.intern("permissionDenied");
    let mut store_state: Option<Box<dyn std::any::Any>> = None;
    let empty_syms = [b'Z', b'S', b'T', b'1', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let _ = crate::r7_wire_eval::eval_store(
        &mut store_state,
        1,
        &empty_syms,
        vec![],
        atoms,
        Some(&interner),
    );

    // 2. ddg_emit: missing trace_order_cert / residual / elaborated paths.
    let mut unit = crate::compile_source(
        "ddg_c.zed",
        "main() -> int = 1 + 2;\n",
        crate::CompileConfig::default(),
    )
    .unwrap();
    unit.trace_order_cert = None;
    unit.pre_spec_trace_order_cert = None;
    assert!(crate::ddg_emit::verify_compiled_trace_order(&unit, true).is_err());
    assert!(crate::ddg_emit::verify_compiled_trace_order(&unit, false).is_err());
    unit.staged.residual = None;
    unit.staged.elaborated = None;
    assert!(crate::ddg_emit::verify_compiled_trace_order(&unit, true).is_err());
    assert!(crate::ddg_emit::verify_compiled_trace_order(&unit, false).is_err());
    let (pre_c, res_c) = crate::ddg_emit::attach_compiled_ddg_certs(
        &mut unit.staged,
        &unit.diagnostics,
        &unit.interner,
    )
    .unwrap();
    assert!(pre_c.is_none() && res_c.is_none());

    // 3. kernel_port_bridge: OP_FS_WRITE_BYTES, OP_FS_READ_BYTES, and negative arg_max_bytes.
    let mut caps = PortCaps::default();
    caps.read_paths.insert(tmp.to_string_lossy().into_owned());
    caps.write_paths.insert(tmp.to_string_lossy().into_owned());
    caps.stdin = true;
    let mut bridge = crate::kernel_port_bridge::KernelRtPortBridge::new(
        caps,
        MainLimits::unbounded(),
        unit.atoms,
        &mut interner,
    );
    let fs_sym = interner.intern("fs");
    let fpath = tmp.join("b.bin").to_string_lossy().into_owned();
    let missing_path = tmp.join("nope.bin").to_string_lossy().into_owned();
    let _ = bridge.sync(
        fs_sym,
        OP_FS_WRITE_BYTES,
        &[Value::Str(fpath.clone()), Value::Bytes(b"abc".to_vec())],
        &[],
        atoms,
    );
    let _ = bridge.sync(
        fs_sym,
        OP_FS_WRITE_BYTES,
        &[
            Value::Str("/nonexistent_dir_xyz/nope".into()),
            Value::Bytes(b"x".to_vec()),
        ],
        &[],
        atoms,
    );
    let _ = bridge.sync(fs_sym, OP_FS_READ_BYTES, &[Value::Str(fpath)], &[], atoms);
    let _ = bridge.sync(
        fs_sym,
        OP_FS_READ_BYTES,
        &[Value::Str(missing_path)],
        &[],
        atoms,
    );
    let stdin_sym = interner.intern("stdin");
    let _ = bridge.sync(
        stdin_sym,
        OP_STDIN_READ_BYTES,
        &[Value::Int(Int::from(-1i64))],
        &[],
        atoms,
    );

    // 4. workspace_diags: E_RES_RESERVED + denying_package grant violation.
    let mut p_int = Interner::new();
    let mut p_diags = zed_diag::DiagBag::new();
    let parsed = zed_syntax::parser::parse_module(
        zed_span::FileId(0),
        "__zed_forbidden() -> int = 1;\n__zed_test_ok() -> int = 2;\n",
        &mut p_int,
    );
    crate::workspace_diags::check_reserved_user_decls(
        &parsed.arena,
        &parsed.top_decls,
        &p_int,
        true,
        &mut p_diags,
    );
    assert!(p_diags.has_errors());
    let gv = GrantViolation {
        unit: zed_resolve::UnitId(0),
        unit_path: "a.b".into(),
        decl_name: "f".into(),
        capability: zed_resolve::Capability::Named("fs".into()),
        call_chain: vec!["main".into(), "f".into()],
        span: Span::synthetic(),
        suggested_grant_line: "grant fs.read".into(),
        denying_package: Some("mid_pkg".into()),
    };
    let gdoc = crate::workspace_diags::grant_violation_to_doc(&gv, None, None, None);
    assert!(gdoc.headline.contains("mid_pkg"));
    let leg_src = "f() = { let x = 1; y = 2; initial z = 3; };\n";
    let leg_parsed = zed_syntax::parser::parse_module(zed_span::FileId(0), leg_src, &mut p_int);
    let mut leg_edits = Vec::new();
    crate::workspace_diags::collect_legacy_block_local_strip_edits(
        leg_src,
        &leg_parsed.arena,
        &mut leg_edits,
    );

    // 5. value_codec: uninterned atom (#id), Closure format (<fn>) & decode error, tiny-heap alloc errors.
    let mut ctx = RtContext::new(64);
    let uninterned_atom = OwnedWord::from_scalar(Word::atom(999_999)).unwrap();
    let surf_atom = crate::value_codec::format_word_surface(
        &ctx,
        uninterned_atom.as_ref(&ctx.heap).unwrap(),
        &interner,
    );
    assert_eq!(surf_atom, "#999999");
    let clos_owned = ctx.heap.alloc_closure_owned(0, 1, &[]).unwrap();
    let clos_ref = clos_owned.as_ref(&ctx.heap).unwrap();
    assert_eq!(
        crate::value_codec::format_word_surface(&ctx, clos_ref, &interner),
        "<fn>"
    );
    assert!(crate::value_codec::word_to_kernel(&ctx, clos_ref).is_err());
    ctx.heap.release(clos_owned).unwrap();
    let mut tiny = RtContext::new(64);
    tiny.heap = RtHeap::with_memory_limit(1);
    let _ = crate::value_codec::kernel_to_word(&mut tiny, &Value::Int(Int::from(1i128 << 100)));
    let _ = crate::value_codec::kernel_to_word(
        &mut tiny,
        &Value::Rat(zed_num::Rat::new(Int::from(1i64), Int::from(3i64)).unwrap()),
    );
    let _ = crate::value_codec::kernel_to_word(&mut tiny, &Value::Str("a".repeat(200)));
    let _ = crate::value_codec::kernel_to_word(&mut tiny, &Value::Bytes(vec![1u8; 200]));
    let _ = crate::value_codec::kernel_to_word(&mut tiny, &Value::IntervalSet(vec![(1, 5)]));
    let _ = crate::value_codec::kernel_to_word(
        &mut tiny,
        &Value::Tuple(vec![Value::Int(Int::from(1i64))]),
    );
    let mut other_ctx = RtContext::new(64);
    let foreign = other_ctx
        .heap
        .alloc_rope_str_owned(&"a".repeat(200))
        .unwrap();
    assert_eq!(
        crate::value_codec::format_owned_canonical(&ctx, &foreign),
        "<invalid-heap-word>"
    );
    let (eq_bad, l_bad, r_bad) =
        crate::value_codec::surface_eq_and_format_owned(&ctx, &foreign, &foreign, &interner);
    assert!(!eq_bad && l_bad == "<invalid-heap-word>" && r_bad == "<invalid-heap-word>");
    let foreign_ref = foreign.as_ref(&other_ctx.heap).unwrap();
    assert!(crate::value_codec::word_to_kernel(&ctx, foreign_ref).is_err());
    assert_eq!(
        crate::value_codec::format_word_canonical(&ctx, foreign_ref),
        "<invalid-heap-word>"
    );
    let _ = crate::value_codec::format_word_surface(&ctx, foreign_ref, &interner);
    other_ctx.heap.release(foreign).unwrap();
    let _ = std::fs::remove_dir_all(&tmp);
}
