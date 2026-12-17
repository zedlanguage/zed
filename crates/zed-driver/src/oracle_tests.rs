use std::path::Path;

use super::*;

#[test]
fn oracle_helpers_diagnose_mismatch_and_bad_binary() {
    let v1 = zed_kernel::Value::Int(1.into());
    let v2 = zed_kernel::Value::Int(2.into());
    assert!(verify_oracle_invariants(1, Some(&v1), Some(&v1), "1", "1", "1").is_ok());
    assert!(verify_oracle_invariants(1, None, None, "1", "1", "1").is_ok());
    assert!(verify_oracle_invariants(2, None, None, "1", "1", "1").is_err());
    assert!(verify_oracle_invariants(1, None, None, "1", "2", "1").is_err());
    assert!(verify_oracle_invariants(1, None, None, "1", "1", "2").is_err());
    assert!(verify_oracle_invariants(1, Some(&v1), Some(&v2), "1", "1", "1").is_err());
    assert!(verify_oracle_invariants(1, Some(&v1), None, "1", "1", "1").is_err());
    assert_eq!(
        normalize_any_canon("set:{int:1,int:2}"),
        "map:{int:1=>int:1,int:2=>int:2}"
    );
    let got_set = verify_kernel_wire_parity(
        9,
        "atom:9(map:{atom:1=>atom:1})",
        "atom:9(set:{atom:1})",
        false,
    );
    assert_eq!(got_set.ok().as_deref(), Some("atom:9(set:{atom:1})"));
    let got_arr = verify_kernel_wire_parity(9, "tuple:(int:1)", "array:[int:1]", false);
    assert_eq!(got_arr.ok().as_deref(), Some("array:[int:1]"));
    assert!(verify_kernel_wire_parity(9, "tuple:(int:1)", "array:[int:1]", true).is_err());
    assert_eq!(decode_utf8_trimmed(b"ok\n".to_vec()), Ok("ok".to_owned()));
    assert!(decode_utf8_trimmed(vec![0xFF]).is_err());
    assert!(exec_aot_stdout(Path::new("/nonexistent/zed_bin")).is_err());
    assert!(exec_aot_raw(Path::new("/bin/false")).is_err());
    assert!(TempDirGuard::new("elf_check").is_ok_and(|tmp| {
        let pid = std::process::id();
        let seq = ORACLE_TMP_SEQ.load(Ordering::Relaxed);
        assert!(fs::create_dir(tmp.dir.join(format!("zed-oracle-c-{pid}-{seq}"))).is_ok());
        assert!(TempDirGuard::in_base("c", &tmp.dir, 2).is_ok());
        assert!(TempDirGuard::in_base("c", &tmp.dir, 0).is_err());
        let bogus = tmp.dir.join("bogus.bin");
        assert!(fs::write(&bogus, b"x").is_ok());
        assert!(TempDirGuard::in_base("ro", &bogus, 1).is_err());
        true
    }));
    assert!(TempDirGuard::new("bad\0tag").is_err());
}

#[test]
fn slice_d_cov_codec_eval_value_codec_and_intrinsics() {
    use std::collections::BTreeMap;
    use zed_intern::Interner;
    use zed_kernel::{BuiltinAtoms, Value};
    use zed_num::{CanonF64, Int, Rat};
    use zed_rt::RtContext;

    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    // codec_eval: Float encode/decode (op 12/-12), atom passthrough, bad param, depth>3, Unit, huge int, Tuple/List ops.
    let f_enc = crate::codec_eval::apply(12, 0, Value::F64(CanonF64::new(1.5)), atoms);
    if let Value::Bytes(ref b) = f_enc {
        let f_dec = crate::codec_eval::apply(-12, 0, Value::Bytes(b.clone()), atoms);
        assert!(matches!(f_dec, Value::F64(_)));
    }
    assert!(crate::codec_eval::apply(16, 0, Value::atom(atoms.invalid), atoms).is_atom());
    assert!(crate::codec_eval::apply(16, 999, Value::Bytes(vec![1]), atoms).is_atom());
    assert!(crate::codec_eval::apply(16, 0, Value::Unit, atoms).is_atom());
    let huge = Value::Int(Int::from(u128::MAX));
    assert!(crate::codec_eval::apply(1, 0, huge, atoms).is_atom());
    let deep = Value::Tuple(vec![Value::Tuple(vec![Value::Tuple(vec![Value::Tuple(
        vec![Value::Tuple(vec![Value::Int(1.into())])],
    )])])]);
    assert!(crate::codec_eval::apply(34, 0, deep, atoms).is_atom());
    let tup = Value::Tuple(vec![Value::Tuple(vec![Value::Int(1.into())])]);
    let _ = crate::codec_eval::apply(34, 0, tup.clone(), atoms);
    let _ = crate::codec_eval::apply(37, 0, tup, atoms);
    let _ = crate::codec_eval::apply(18, 0, Value::Str("hi".into()), atoms);

    // value_codec: roundtrip Int, Rat, Str, Bytes, IntervalSet, Atom w/ payload, Record, Family.
    let mut rt = RtContext::new(256);
    let tag = interner.intern("my_tag");
    let fk = interner.intern("f1");
    let mut rec = BTreeMap::new();
    rec.insert(fk, Value::Int(7.into()));
    let mut fam = BTreeMap::new();
    fam.insert(Value::Int(1.into()), Value::Str("one".into()));
    let samples = vec![
        Value::Int(Int::from(42)),
        Value::Rat(Rat::from_f64(0.75).unwrap()),
        Value::Str("hello".into()),
        Value::Bytes(vec![1, 2, 3]),
        Value::IntervalSet(Default::default()),
        Value::Atom {
            name: tag,
            payload: vec![Value::Int(9.into())],
        },
        Value::Record(rec),
        Value::Family(fam),
    ];
    for val in &samples {
        let w = crate::value_codec::kernel_to_word(&mut rt, val).unwrap();
        let wref = w.as_ref(&rt.heap).unwrap();
        let back = crate::value_codec::word_to_kernel(&rt, wref).unwrap();
        assert_eq!(&back, val);
        let _ = w;
    }

    // intrinsics_driver: inspect_source_with_cpu_tiers + inspect_file_with_cpu_tiers.
    let tiers = crate::intrinsics_driver::parse_cpu_tiers_flag("baseline").unwrap();
    let infos = crate::intrinsics_driver::inspect_source_with_cpu_tiers(
        "t_cpu.zed",
        "main() -> int = 1 + 2;
",
        &tiers,
        Some("main"),
        &crate::InspectConfig::default(),
    )
    .unwrap();
    assert!(!infos.is_empty());
    let tmp = TempDirGuard::new("intr_file").unwrap();
    let fpath = tmp.dir.join("m.zed");
    fs::write(
        &fpath,
        "main() -> int = 3 + 4;
",
    )
    .unwrap();
    let infos2 = crate::intrinsics_driver::inspect_file_with_cpu_tiers(
        &fpath,
        &tiers,
        None,
        &crate::InspectConfig::default(),
    )
    .unwrap();
    assert!(!infos2.is_empty());

    // pipeline_aot: refuse symlink output path + build_aot_consuming.
    let unit = crate::compile_source(
        "aot_c.zed",
        "main() -> int = 7;
",
        crate::CompileConfig::default(),
    )
    .unwrap();
    let out_bin = tmp.dir.join("out_bin");
    let link_bin = tmp.dir.join("link_bin");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&out_bin, &link_bin).unwrap();
        let mut bad_cfg = crate::BuildConfig::new(link_bin);
        bad_cfg.strip = false;
        assert!(crate::build_aot(&unit, &bad_cfg).is_err());
    }
    let mut ok_cfg = crate::BuildConfig::new(out_bin);
    ok_cfg.strip = false;
    assert!(crate::build_aot_consuming(unit, &ok_cfg).is_ok());
}

#[test]
fn slice_d_cov_codec_write_port_bridge_and_r7_wire() {
    use zed_intern::Interner;
    use zed_kernel::{BuiltinAtoms, Value};
    use zed_num::{CanonF64, Int};
    use zed_rt::codec_value::CodecValue;

    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    // codec_eval: hit Ok(out) => write(...) across Bytes, Float, Int, Text, List/Tuple.
    let hex_enc = crate::codec_eval::apply(16, 0, Value::Bytes(vec![0xAB, 0xCD]), atoms);
    assert!(matches!(hex_enc, Value::Bytes(_)));
    let f_bytes = crate::codec_eval::apply(12, 1, Value::F64(CanonF64::new(2.25)), atoms);
    if let Value::Bytes(ref b) = f_bytes {
        let f_back = crate::codec_eval::apply(-12, 1, Value::Bytes(b.clone()), atoms);
        assert!(matches!(f_back, Value::F64(_)));
    }
    let i_bytes = crate::codec_eval::apply(1, 1, Value::Int(Int::from(7)), atoms);
    if let Value::Bytes(ref b) = i_bytes {
        let i_back = crate::codec_eval::apply(-1, 1, Value::Bytes(b.clone()), atoms);
        assert!(matches!(i_back, Value::Int(_)));
    }
    let txt_bytes = crate::codec_eval::apply(18, 0, Value::Str("hello".into()), atoms);
    if let Value::Bytes(ref b) = txt_bytes {
        let txt_back = crate::codec_eval::apply(-18, 0, Value::Bytes(b.clone()), atoms);
        assert!(matches!(txt_back, Value::Str(_)));
    }
    let _ = CodecValue::Int(1);

    // intrinsics_driver: error path on bad syntax + multi-tier baseline,v3.
    let tiers_multi = crate::intrinsics_driver::parse_cpu_tiers_flag("baseline,v3").unwrap();
    let bad_cpu = crate::intrinsics_driver::compile_source_with_cpu_tiers(
        "bad_cpu.zed",
        "main( -> int = ;",
        &tiers_multi,
        crate::CompileConfig::default(),
    )
    .unwrap();
    assert!(bad_cpu.unit.has_errors());
    let ok_multi = crate::intrinsics_driver::compile_source_with_cpu_tiers(
        "ok_cpu.zed",
        "main() -> int = 1 + 2;
",
        &tiers_multi,
        crate::CompileConfig::default(),
    )
    .unwrap();
    assert!(!ok_multi.tiers.is_empty());

    // r7_wire_eval: invalid blob, invalid op, missing args, bad arg types for eval_grammar.
    assert!(crate::r7_wire_eval::eval_grammar(0, &[], 0, vec![], atoms).is_atom());
    assert!(crate::r7_wire_eval::eval_grammar(99, &[0; 4], 0, vec![], atoms).is_atom());

    // pipeline: run_jit on compile error / missing entry.
    let no_main = crate::compile_source(
        "nomain.zed",
        "helper(x: int) -> int = x + 1;
",
        crate::CompileConfig::default(),
    )
    .unwrap();
    assert!(crate::run_jit(&no_main, &crate::RunConfig::default(), None).is_err());
}

#[test]
fn slice_d_cov_final_closure_batch_b() {
    use std::collections::BTreeMap;
    use zed_intern::Interner;
    use zed_kernel::{BuiltinAtoms, PortHost, Value};
    use zed_num::{Int, Rat};
    use zed_rt::{MainLimits, PortCaps, RtContext, StdPortHost, ZUG1_MAGIC};

    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    // 9. r7_wire_eval: text + binary ZUG1 parse/serialize/recover (hits closures & Binary arms).
    let make_zug1 = |mode: u8| -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(ZUG1_MAGIC);
        b.push(mode);
        for sym in [10u32, 11, 12, atoms.none.0] {
            b.extend_from_slice(&sym.to_le_bytes());
        }
        b.extend_from_slice(&1u32.to_le_bytes());
        b.extend_from_slice(&1u16.to_le_bytes());
        b.push(b'T');
        b.push(2);
        b.push(0);
        b.extend_from_slice(&0u32.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes());
        b.extend_from_slice(&1u32.to_le_bytes());
        b.push(0);
        b.extend_from_slice(&2u16.to_le_bytes());
        b.extend_from_slice(b"ok");
        b.extend_from_slice(&0u32.to_le_bytes());
        b.extend_from_slice(&0u32.to_le_bytes());
        b
    };
    let text_blob = make_zug1(0);
    let bin_blob = make_zug1(1);
    let _ =
        crate::r7_wire_eval::eval_grammar(0, &text_blob, 0, vec![Value::Str("ok".into())], atoms);
    let _ =
        crate::r7_wire_eval::eval_grammar(0, &text_blob, 0, vec![Value::Str("no".into())], atoms);
    let _ = crate::r7_wire_eval::eval_grammar(
        0,
        &bin_blob,
        0,
        vec![Value::Bytes(b"ok".to_vec())],
        atoms,
    );
    let _ =
        crate::r7_wire_eval::eval_grammar(1, &bin_blob, 0, vec![Value::Str("ok".into())], atoms);
    let rec = crate::r7_wire_eval::eval_grammar(
        2,
        &text_blob,
        0,
        vec![Value::Str("ok;no".into()), Value::Str(";".into())],
        atoms,
    );
    assert!(matches!(rec, Value::Tuple(_)));

    // 10. value_codec: Unit, Rat, Record, Family, Bytes, Tuple roundtrip.
    let mut ctx = RtContext::new(4096);
    let k_sym = interner.intern("k");
    let mut rec_map = BTreeMap::new();
    rec_map.insert(k_sym, Value::Int(Int::from(7)));
    let mut fam = BTreeMap::new();
    fam.insert(Value::Int(Int::from(1)), Value::Int(Int::from(2)));
    for v in [
        Value::Unit,
        Value::Rat(Rat::new(Int::from(3), Int::from(2)).unwrap()),
        Value::Record(rec_map),
        Value::Family(fam),
        Value::Bytes(vec![1, 2, 3]),
        Value::Tuple(vec![Value::Bool(true), Value::Str("hi".into())]),
    ] {
        let w = crate::value_codec::kernel_to_word(&mut ctx, &v).unwrap();
        let _back = crate::value_codec::word_to_kernel(&ctx, w.as_ref(&ctx.heap).unwrap()).unwrap();
        let _ = w;
    }

    // 11. ddg_emit: verify_compiled_trace_order (residual + pre-spec).
    let unit = crate::compile_source(
        "ddg_ok.zed",
        "main() -> int = 40 + 2;\n",
        crate::CompileConfig::default(),
    )
    .unwrap();
    crate::ddg_emit::verify_compiled_trace_order(&unit, true).unwrap();
    crate::ddg_emit::verify_compiled_trace_order(&unit, false).unwrap();

    // 12. pipeline: run_jit_recorded + replay_jit.
    let run_cfg = crate::RunConfig::default();
    let (out_rec, log) =
        crate::run_jit_recorded(&unit, &run_cfg, StdPortHost::new(PortCaps::default())).unwrap();
    assert_eq!(out_rec.canonical, "int:42");
    let rep = crate::replay_jit(&unit, log, &run_cfg).unwrap();
    assert_eq!(rep.run.canonical, "int:42");

    // 13. oracle_cli: non-CLI entry + CLI atom exit + compile error.
    let cli_non =
        crate::oracle_cli::run_jit_with_cli_args(&unit, &run_cfg, &["prog"], None).unwrap();
    assert!(!cli_non.cli_entry);
    let atom_unit = crate::compile_source(
        "cli_atom.zed",
        "main(m: MainArgs) -> int | #fail = #fail;\n",
        crate::CompileConfig::default(),
    )
    .unwrap();
    let cli_atom =
        crate::oracle_cli::run_jit_with_cli_args(&atom_unit, &run_cfg, &["prog"], None).unwrap();
    assert_eq!(cli_atom.exit_code, 1);
    let bad_unit = crate::compile_source(
        "cli_bad.zed",
        "main() -> int = \"oops\";\n",
        crate::CompileConfig::default(),
    )
    .unwrap();
    assert!(
        crate::oracle_cli::run_jit_with_cli_args(&bad_unit, &run_cfg, &["prog"], None).is_err()
    );

    // 14. kernel_port_bridge: denied caps, invalid arg helpers, tx methods.
    let mut bridge = crate::kernel_port_bridge::KernelRtPortBridge::new(
        PortCaps::default(),
        MainLimits::unbounded(),
        unit.atoms,
        &mut interner,
    );
    let p_sym = interner.intern("stdout");
    let _ = bridge.commutes(p_sym);
    let _ = bridge.is_log(p_sym);
    let mark = bridge.begin_tx();
    bridge.rollback_tx(mark);
    let mark2 = bridge.begin_tx();
    assert!(bridge.take_tx(mark2).is_empty());
    for op in 1u32..=25 {
        let _ = bridge.sync(p_sym, op, &[], &[], atoms);
    }
}
