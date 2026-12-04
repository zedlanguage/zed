use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use zed_codegen::{AotObject, DwarfSummary, OptStats};
use zed_diag::{DiagDoc, RepairOption};
use zed_intern::SymId;
use zed_kernel::{Closure, Value};
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::{BytePos, FileId, Span};
use zed_zir::FuncId;

use crate::agent_elf::inspect_elf64;
use crate::agent_size::{classify_binary_sym, classify_object_sym};
use crate::oracle::{TempDirGuard, verify_oracle_invariants};
use crate::oracle_port::{verify_port_replay_outputs, verify_print_stdout_tail};
use crate::pipeline::{BuildConfig, CompileConfig, compile_source, link_aot_object};
use crate::unit_link_map::{LinkedSegment, LinkedSpanMap, demangle_linker_text};
use crate::value_codec_typed::kernel_to_word_typed;
use crate::workspace_fs::{acquire_path_lock, atomic_write_file};

fn param_ty(unit: &crate::CompiledUnit, name: &str) -> Option<zed_types::TypeId> {
    let sym = unit.interner.get(name)?;
    for (did, info) in unit.staged.resolved.defs.iter_enumerated() {
        if info.name == sym {
            return unit.staged.typed.def_type(did);
        }
    }
    None
}

fn bad_closure_val() -> Value {
    Value::Closure(Closure {
        params: Vec::new(),
        body: zed_kernel::TermId(0),
        captures: BTreeMap::new(),
    })
}

#[test]
fn value_codec_typed_covers_unions_atoms_records_and_error_cleanup() {
    let src = "\
f(\
  u_arr_same: [int] | [int], \
  u_arr_diff: [int] | [bool], \
  u_tup_same: (int, int) | (int, int), \
  u_tup_diff: (int, int) | (bool, bool), \
  u_seq_amb: [int] | (int, int), \
  u_any: Any, \
  u_set_same: Set(int) | Set(int), \
  u_set_diff: Set(int) | Set(bool), \
  u_map_same: Map(int, int) | Map(int, int), \
  u_map_diff: Map(int, int) | Map(bool, bool), \
  u_fam_amb: Set(int) | Map(int, int), \
  u_rec_same: { a: int } | { a: int }, \
  u_rec_diff: { a: int } | { a: bool }, \
  u_atom_same: #tag([int]) | #tag([int]), \
  u_atom_diff: #tag(int) | #tag(bool), \
  u_atom_multi: #pair(([int], Set(int))), \
  u_atom_other: int\
) -> int = 0;
";
    let unit = compile_source("typed_cov.zed", src, CompileConfig::default()).unwrap();
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(crate::DiagFormat::Plain)
    );
    let arena = &unit.staged.typed.arena;
    let mut rt = RtContext::default();

    let seq = Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]);
    for (pname, exp_exact) in [
        ("u_arr_same", true),
        ("u_arr_diff", true),
        ("u_tup_same", true),
        ("u_tup_diff", true),
        ("u_seq_amb", false),
        ("u_any", false),
    ] {
        let (w, exact) =
            kernel_to_word_typed(&mut rt, &seq, param_ty(&unit, pname), arena).unwrap();
        assert_eq!(exact, exp_exact, "seq {pname}");
        rt.heap.release(w).unwrap();
    }
    let (w, exact) = kernel_to_word_typed(&mut rt, &seq, None, arena).unwrap();
    assert!(!exact);
    rt.heap.release(w).unwrap();

    let mut fam = BTreeMap::new();
    fam.insert(Value::Int(Int::from(1)), Value::Int(Int::from(1)));
    let fam_v = Value::Family(fam);
    for (pname, exp_exact) in [
        ("u_set_same", true),
        ("u_set_diff", true),
        ("u_map_same", true),
        ("u_map_diff", true),
        ("u_fam_amb", false),
        ("u_any", false),
    ] {
        let (w, exact) =
            kernel_to_word_typed(&mut rt, &fam_v, param_ty(&unit, pname), arena).unwrap();
        assert_eq!(exact, exp_exact, "fam {pname}");
        rt.heap.release(w).unwrap();
    }
    let (w, exact) = kernel_to_word_typed(&mut rt, &fam_v, None, arena).unwrap();
    assert!(!exact);
    rt.heap.release(w).unwrap();

    let sym_a = unit.interner.get("a").unwrap();
    let mut rec = BTreeMap::new();
    rec.insert(sym_a, Value::Int(Int::from(7)));
    let rec_v = Value::Record(rec);
    for pname in ["u_rec_same", "u_rec_diff", "u_atom_other"] {
        let (w, _) = kernel_to_word_typed(&mut rt, &rec_v, param_ty(&unit, pname), arena).unwrap();
        rt.heap.release(w).unwrap();
    }

    let sym_tag = unit.interner.get("tag").unwrap();
    let sym_pair = unit.interner.get("pair").unwrap();
    let bare = Value::Atom {
        name: sym_tag,
        payload: Vec::new(),
    };
    let (w, _) =
        kernel_to_word_typed(&mut rt, &bare, param_ty(&unit, "u_atom_same"), arena).unwrap();
    rt.heap.release(w).unwrap();
    let single_arr = Value::Atom {
        name: sym_tag,
        payload: vec![seq.clone()],
    };
    let (w, ex) =
        kernel_to_word_typed(&mut rt, &single_arr, param_ty(&unit, "u_atom_same"), arena).unwrap();
    assert!(ex);
    rt.heap.release(w).unwrap();
    let single_int = Value::Atom {
        name: sym_tag,
        payload: vec![Value::Int(Int::from(3))],
    };
    for pname in ["u_atom_diff", "u_atom_other"] {
        let (w, _) =
            kernel_to_word_typed(&mut rt, &single_int, param_ty(&unit, pname), arena).unwrap();
        rt.heap.release(w).unwrap();
    }
    let multi = Value::Atom {
        name: sym_pair,
        payload: vec![seq.clone(), fam_v.clone()],
    };
    let (w, _) =
        kernel_to_word_typed(&mut rt, &multi, param_ty(&unit, "u_atom_multi"), arena).unwrap();
    rt.heap.release(w).unwrap();
    let (w, _) = kernel_to_word_typed(&mut rt, &multi, None, arena).unwrap();
    rt.heap.release(w).unwrap();

    // Error cleanup paths (release_words / release_pairs on unencodable closure value).
    let bad = bad_closure_val();
    let bad_seq = Value::Tuple(vec![Value::Int(Int::from(1)), bad.clone()]);
    assert!(kernel_to_word_typed(&mut rt, &bad_seq, param_ty(&unit, "u_arr_same"), arena).is_err());
    let mut bad_set = BTreeMap::new();
    bad_set.insert(bad.clone(), bad.clone());
    assert!(
        kernel_to_word_typed(
            &mut rt,
            &Value::Family(bad_set),
            param_ty(&unit, "u_set_same"),
            arena
        )
        .is_err()
    );
    let mut bad_map_k = BTreeMap::new();
    bad_map_k.insert(bad.clone(), Value::Int(Int::from(1)));
    assert!(
        kernel_to_word_typed(
            &mut rt,
            &Value::Family(bad_map_k),
            param_ty(&unit, "u_map_same"),
            arena
        )
        .is_err()
    );
    let mut bad_map_v = BTreeMap::new();
    bad_map_v.insert(Value::Int(Int::from(1)), bad.clone());
    assert!(
        kernel_to_word_typed(
            &mut rt,
            &Value::Family(bad_map_v),
            param_ty(&unit, "u_map_same"),
            arena
        )
        .is_err()
    );
    let mut bad_rec = BTreeMap::new();
    let sym_b = unit.interner.get("u_atom_other").unwrap();
    bad_rec.insert(sym_a, Value::Int(Int::from(1)));
    bad_rec.insert(sym_b, bad.clone());
    assert!(
        kernel_to_word_typed(
            &mut rt,
            &Value::Record(bad_rec),
            param_ty(&unit, "u_rec_same"),
            arena,
        )
        .is_err()
    );
    let mut rec_extra = BTreeMap::new();
    rec_extra.insert(sym_a, Value::Int(Int::from(2)));
    rec_extra.insert(sym_b, Value::Int(Int::from(3)));
    let (w, _) = kernel_to_word_typed(
        &mut rt,
        &Value::Record(rec_extra),
        param_ty(&unit, "u_rec_same"),
        arena,
    )
    .unwrap();
    rt.heap.release(w).unwrap();
    let bad_atom = Value::Atom {
        name: sym_tag,
        payload: vec![Value::Int(Int::from(1)), bad],
    };
    assert!(kernel_to_word_typed(&mut rt, &bad_atom, None, arena).is_err());
    assert_eq!(crate::check_zero_leaks(&rt).unwrap(), 0);
}

#[test]
fn link_map_oracle_size_elf_fs_and_pipeline_edges() {
    // 1. LinkedSpanMap default, zero-len span, cross-segment fallback, diag notes/repairs, demangle.
    let mut map = LinkedSpanMap::default();
    map.push_segment(LinkedSegment {
        linked_start: 10,
        linked_end: 20,
        orig_file: FileId(1),
        orig_start: 0,
        orig_end: 10,
        is_edit: false,
    });
    map.push_segment(LinkedSegment {
        linked_start: 20,
        linked_end: 30,
        orig_file: FileId(2),
        orig_start: 0,
        orig_end: 10,
        is_edit: false,
    });
    let zero_sp = Span::new(FileId(0), BytePos(12), BytePos(12));
    assert_eq!(
        map.remap_span(zero_sp, FileId(0)),
        Some(Span::new(FileId(1), BytePos(2), BytePos(2)))
    );
    let cross_sp = Span::new(FileId(0), BytePos(12), BytePos(25));
    assert_eq!(
        map.remap_span(cross_sp, FileId(0)),
        Some(Span::new(FileId(1), BytePos(2), BytePos(10)))
    );
    let mut doc = DiagDoc::error(
        "E_TEST",
        Span::new(FileId(0), BytePos(10), BytePos(15)),
        "err __zed_ov0_f and __zed_u1_loc_g and __zed_uX",
    );
    doc.notes.push("see __zed_ov12_bar".to_owned());
    doc.repairs.push(RepairOption::single(
        Span::new(FileId(0), BytePos(10), BytePos(15)),
        "__zed_u0_pub_bad".to_owned(),
        "bad repair".to_owned(),
    ));
    let remapped = map.remap_diag(&doc, FileId(0));
    assert!(remapped.repairs.is_empty());
    assert_eq!(remapped.notes[0], "see bar");
    assert_eq!(
        demangle_linker_text("__zed_ov0_a __zed_u2_loc_b __zed_uX __zed_ovX"),
        "a b __zed_uX __zed_ovX"
    );

    // 2. Oracle & oracle_port mismatch branches + TempDirGuard empty-tag fallback.
    assert!(verify_oracle_invariants(1, Some(&Value::Unit), None, "unit", "unit", "unit").is_err());
    assert!(verify_port_replay_outputs("int:1", "int:1", b"a", b"b", b"", b"").is_err());
    assert!(verify_print_stdout_tail(b"wrong", b"expected", "int:1", true).is_err());
    assert!(verify_print_stdout_tail(b"hi\nint:42\n", b"hi\n", "int:99", false).is_ok());
    let tmp = TempDirGuard::new("").unwrap();
    assert_eq!(tmp.safe_tag, "unit");

    // 3. agent_size binary & object symbol classifiers (including `_rest` companion).
    assert_eq!(
        classify_binary_sym("zed_rt_alloc", ".text").0,
        "runtime_helper"
    );
    assert_eq!(classify_binary_sym("zed_fn_0", ".text").0, "user_fn");
    let u = compile_source("sz.zed", "main() -> int = 1;\n", CompileConfig::default()).unwrap();
    let module = &u.residual().unwrap().residual_module;
    let rest_item = classify_object_sym("zed_fn_0_rest", 16, module, &u.interner, &BTreeMap::new());
    assert!(rest_item.display_name.ends_with("(restitute)"));
    assert!(rest_item.retention_reason.contains("restitution companion"));

    // 4. agent_elf edge cases: bad magic, shstrndx=0, OOB shoff, entsize=0, bad symtab size, OOB cstr, equal-size sort.
    let mut bad_magic = vec![0u8; 64];
    bad_magic[0..4].copy_from_slice(b"XXXX");
    assert!(inspect_elf64(&bad_magic).is_err());
    let mut no_shstr = vec![0u8; 64];
    no_shstr[0..4].copy_from_slice(b"\x7fELF");
    no_shstr[4] = 2;
    no_shstr[5] = 1;
    assert!(inspect_elf64(&no_shstr).is_ok());
    let mut oob_sh = no_shstr.clone();
    oob_sh[40..48].copy_from_slice(&9999u64.to_le_bytes());
    oob_sh[58..60].copy_from_slice(&64u16.to_le_bytes());
    oob_sh[60..62].copy_from_slice(&1u16.to_le_bytes());
    assert!(inspect_elf64(&oob_sh).is_err());

    let mut bad_ents = no_shstr.clone();
    let strtab = b"\0.a\0.b\0foo\0";
    bad_ents.extend_from_slice(strtab);
    bad_ents.extend_from_slice(&[0u8; 25]); // 25 bytes % 24 != 0 when entsize=0 defaults to 24
    let shoff = bad_ents.len() as u64;
    bad_ents[40..48].copy_from_slice(&shoff.to_le_bytes());
    bad_ents[58..60].copy_from_slice(&64u16.to_le_bytes());
    bad_ents[60..62].copy_from_slice(&3u16.to_le_bytes());
    bad_ents[62..64].copy_from_slice(&1u16.to_le_bytes());
    let push_s = |b: &mut Vec<u8>, h: (u32, u32, u64), sp: (u64, u64, u32, u64)| {
        b.extend_from_slice(&h.0.to_le_bytes());
        b.extend_from_slice(&h.1.to_le_bytes());
        b.extend_from_slice(&h.2.to_le_bytes());
        b.extend_from_slice(&0u64.to_le_bytes());
        b.extend_from_slice(&sp.0.to_le_bytes());
        b.extend_from_slice(&sp.1.to_le_bytes());
        b.extend_from_slice(&sp.2.to_le_bytes());
        b.extend_from_slice(&0u32.to_le_bytes());
        b.extend_from_slice(&1u64.to_le_bytes());
        b.extend_from_slice(&sp.3.to_le_bytes());
    };
    push_s(&mut bad_ents, (0, 0, 0), (0, 0, 0, 0));
    push_s(&mut bad_ents, (1, 3, 0), (64, strtab.len() as u64, 0, 0));
    push_s(
        &mut bad_ents,
        (1, 2, 0),
        (64 + strtab.len() as u64, 25, 1, 0),
    );
    assert!(inspect_elf64(&bad_ents).is_err());

    // Equal-size symbols with same name in `.a` vs `.b` plus OOB name offset in `read_cstr`.
    let mut eq_img = no_shstr.clone();
    eq_img.extend_from_slice(strtab);
    let sym_off = eq_img.len() as u64;
    for (name_off, shndx) in [(7u32, 2u16), (7u32, 3u16), (999u32, 2u16)] {
        let mut ent = [0u8; 24];
        ent[0..4].copy_from_slice(&name_off.to_le_bytes());
        ent[4] = 0x12;
        ent[6..8].copy_from_slice(&shndx.to_le_bytes());
        ent[16..24].copy_from_slice(&16u64.to_le_bytes());
        eq_img.extend_from_slice(&ent);
    }
    let shoff2 = eq_img.len() as u64;
    eq_img[40..48].copy_from_slice(&shoff2.to_le_bytes());
    eq_img[58..60].copy_from_slice(&64u16.to_le_bytes());
    eq_img[60..62].copy_from_slice(&5u16.to_le_bytes());
    eq_img[62..64].copy_from_slice(&1u16.to_le_bytes());
    push_s(&mut eq_img, (0, 0, 0), (0, 0, 0, 0));
    push_s(&mut eq_img, (1, 3, 0), (64, strtab.len() as u64, 0, 0));
    push_s(&mut eq_img, (1, 1, 0x6), (64, 8, 0, 0));
    push_s(&mut eq_img, (4, 1, 0x6), (64, 8, 0, 0));
    push_s(&mut eq_img, (1, 2, 0), (sym_off, 72, 1, 24));
    let parsed_eq = inspect_elf64(&eq_img).unwrap();
    assert_eq!(parsed_eq.defined.len(), 2);

    // 5. workspace_fs lock keys on nonexistent paths & atomic_write_file rename-onto-dir cleanup.
    let _g1 = acquire_path_lock(&PathBuf::from("/nonexistent_zed_dir_abc/sub/file.zed")).unwrap();
    let _g2 = acquire_path_lock(&PathBuf::from("nonexistent_rel_dir_abc/file.zed")).unwrap();
    let dir_target = tmp.dir.join("existing_dir");
    fs::create_dir_all(&dir_target).unwrap();
    assert!(atomic_write_file(&dir_target, b"fail").is_err());

    // 6. pipeline::link_aot_object hygiene cleanup path when an object leaks compiler symbol.
    let u2 = compile_source("hyg.zed", "main() -> int = 1;\n", CompileConfig::default()).unwrap();
    let mut bad_obj =
        crate::pipeline::emit_aot_object(&u2, &BuildConfig::new(tmp.dir.join("hyg_bin"))).unwrap();
    // Patch a defined symbol in the object's `.strtab` to a forbidden compiler prefix so LLD links
    // cleanly and `verify_standalone_aot_hygiene` triggers `link_aot_object` removal & error.
    let needle = b"zed_entry_";
    let pos = bad_obj
        .bytes
        .windows(needle.len())
        .position(|w| w == needle)
        .expect("expected zed_entry_ symbol in emitted AOT object");
    bad_obj.bytes[pos..pos + needle.len()].copy_from_slice(b"zed_kernel");
    let mut bcfg = BuildConfig::new(tmp.dir.join("hyg_bin"));
    bcfg.strip = false;
    let fake_obj = AotObject {
        bytes: bad_obj.bytes,
        opt_stats: OptStats::default(),
        debug_summary: DwarfSummary::default(),
        share_stats: Default::default(),
    };
    let hyg_err = link_aot_object(&fake_obj, &bcfg).expect_err("must reject zed_kernel symbol");
    let hyg_msg = hyg_err.to_string();
    assert!(
        hyg_msg.contains("disallowed symbols linked into standalone ELF")
            && hyg_msg.contains("zed_kernel"),
        "expected compiler-symbol hygiene rejection, got: {hyg_msg}"
    );
    assert!(
        !bcfg.output_path.exists(),
        "failed hygiene check must remove linked binary at {:?}",
        bcfg.output_path
    );

    // Verify `oracle::verify_kernel_wire_parity` positive & negative controls for exact `#errs` maps vs `Any` strings.
    assert_eq!(
        crate::oracle::verify_kernel_wire_parity(
            8,
            "atom:8(map:{atom:35=>atom:35})",
            "atom:8(map:{atom:35=>atom:35})",
            true,
        )
        .unwrap(),
        "atom:8(map:{atom:35=>atom:35})"
    );
    assert!(
        crate::oracle::verify_kernel_wire_parity(
            8,
            "atom:8(map:{atom:35=>atom:35})",
            "atom:8(set:{atom:35})",
            true,
        )
        .is_err(),
        "exact_wire_tags must reject rewriting `#errs(Map(#a, #a))` to a set"
    );
    assert!(
        crate::oracle::verify_kernel_wire_parity(
            8,
            "tuple:(tuple:(int:1),str:\"atom:8(map:{atom:1=>atom:1})\")",
            "tuple:(array:[int:1],str:\"atom:8(set:{atom:1})\")",
            false,
        )
        .is_err(),
        "string literal differences must never be masked by `#errs` or `Any` normalization"
    );
    assert!(
        crate::oracle::verify_kernel_wire_parity(
            8,
            "tuple:(atom:8(map:{atom:35=>atom:35}),str:\"map:{\")",
            "tuple:(atom:8(set:{atom:36}),str:\"map:{\")",
            false,
        )
        .is_err(),
        "mismatched `#errs` atom elements alongside `map:{{` text must be rejected"
    );

    // 7. Extra internal edges: ELF shoff overflow, unit_link_shims prelude/collision/empty,
    // agent_size unknown zed_fn, agent_edit_verify map_orig_span, workspace_fs error, oracle_port err.
    let mut ovf_sh = no_shstr.clone();
    ovf_sh[40..48].copy_from_slice(&(u64::MAX - 8).to_le_bytes());
    ovf_sh[58..60].copy_from_slice(&64u16.to_le_bytes());
    ovf_sh[60..62].copy_from_slice(&2u16.to_le_bytes());
    assert!(inspect_elf64(&ovf_sh).is_err());

    let prel =
        crate::unit_link_shims::emit_prelude_shims("__zed_ov0_clamp", "clamp", "__zed_prel_clamp");
    assert_eq!(prel.len(), 2);
    assert!(prel.iter().all(|s| s.contains("__zed_prel_clamp")));
    assert!(
        crate::unit_link_shims::emit_prelude_shims("__zed_ov0_x", "no_such_prel", "t").is_empty()
    );
    let mut reg = crate::unit_link_shims::OverloadShimRegistry::default();
    let mut used = std::collections::BTreeSet::from(["__zed_ov0_f".to_owned()]);
    let shim_nm = reg.intern("f", &[zed_resolve::DefId(0)], &mut used);
    assert_eq!(shim_nm, "__zed_ov1_f");
    let empty_reg = crate::unit_link_shims::OverloadShimRegistry::default();
    let empty_ws = crate::workspace_loader::load_workspace_from_file(
        &tmp.dir.join("nonexistent_ws.zed"),
        &crate::PackageConfig::default(),
    );
    assert!(empty_ws.is_err());
    let _ = empty_reg;

    let unk_item = classify_object_sym("zed_fn_999", 8, module, &u.interner, &BTreeMap::new());
    assert_eq!(unk_item.category, "other");
    assert_eq!(crate::agent_edit_verify::map_orig_span(&[], 5, 8), (5, 8));
    let runs = vec![(0, 10, 0, 10, false), (10, 12, 10, 15, true)];
    assert_eq!(crate::agent_edit_verify::map_orig_span(&runs, 3, 7), (3, 7));
    assert_eq!(
        crate::agent_edit_verify::map_orig_span(&runs, 99, 100).0,
        99
    );

    let reg_file = tmp.dir.join("regular_file");
    fs::write(&reg_file, b"x").unwrap();
    assert!(atomic_write_file(&reg_file.join("child.zed"), b"y").is_err());
    assert_eq!(crate::workspace_fs::find_ident_offset("abc", "xyz"), None);

    let no_main = compile_source(
        "nomain.zed",
        "f(x: int) -> int = x;\n",
        CompileConfig::default(),
    )
    .unwrap();
    let res_nm = no_main.residual().unwrap();
    assert!(
        crate::oracle_port::verify_port_replay_parity(
            "nm",
            &res_nm.residual_module,
            &res_nm.residual_rc_plan,
            no_main.atoms,
            &no_main.interner,
            zed_rt::PortCaps::stdio(),
        )
        .is_err()
    );

    let sib_alone = tmp.dir.join("alone.zed");
    fs::write(&sib_alone, "a() -> int = 1;\n").unwrap();
    assert!(
        crate::agent_edit_sib::plan_sibling_rename(&sib_alone, "base", "x", "y")
            .unwrap()
            .is_empty()
    );
    assert!(
        crate::agent_edit_sib::plan_sibling_add_param(&sib_alone, "base", "x", None, "0")
            .unwrap()
            .is_empty()
    );

    let _ = SymId(0);
    let _ = FuncId(0);
}

#[test]
fn value_codec_owned_helpers_cross_heap_surface_and_temp_dir_sanitization() {
    let mut rt_a = RtContext::default();
    let mut rt_b = RtContext::default();
    let sa = rt_a.heap.alloc_rope_str_owned("hello").unwrap();
    let sb = rt_b.heap.alloc_rope_str_owned("foreign").unwrap();

    // Cross-heap `WordRef` and `OwnedWord` fall back cleanly to `"<invalid-heap-word>"`.
    let rb = sb.as_ref(&rt_b.heap).unwrap();
    assert_eq!(
        crate::value_codec::format_word_canonical(&rt_a, rb),
        "<invalid-heap-word>"
    );
    assert_eq!(
        crate::value_codec::format_owned_canonical(&rt_a, &sb),
        "<invalid-heap-word>"
    );
    assert_eq!(
        crate::value_codec::format_owned_canonical(&rt_a, &sa),
        "str:\"hello\""
    );

    // `surface_eq_and_format_owned` covers matching, non-matching, and cross-heap lhs/rhs.
    let interner = zed_intern::Interner::new();
    let i1 = zed_rt::OwnedWord::int(1);
    let (ok, a_s, e_s) =
        crate::value_codec::surface_eq_and_format_owned(&rt_a, &sa, &sa, &interner);
    assert!(ok && a_s == "\"hello\"" && e_s == "\"hello\"");
    assert!(!crate::value_codec::surface_eq_and_format_owned(&rt_a, &sb, &sa, &interner).0);
    assert!(!crate::value_codec::surface_eq_and_format_owned(&rt_a, &sa, &sb, &interner).0);

    // Unresolved record field name falls back to `f<id>` in surface formatting.
    let rec = rt_a.heap.alloc_record_owned(&[(999_999, &i1)]).unwrap();
    assert_eq!(
        crate::value_codec::format_word_surface(&rt_a, rec.as_ref(&rt_a.heap).unwrap(), &interner),
        "{ f999999: 1 }"
    );

    // `TempDirGuard` tag sanitization for punctuation and empty tags, plus standalone `run_tests_file`.
    let g1 = TempDirGuard::new("a/b").unwrap();
    assert!(g1.safe_tag.contains('_'));
    let g2 = TempDirGuard::new("").unwrap();
    assert_eq!(g2.safe_tag, "unit");
    let solo = g2.dir.join("solo.zed");
    fs::write(&solo, "inc(x: int) -> int = x + 1\ntest { 1 -> 2 }\n").unwrap();
    let rep = crate::run_tests_file(&solo, &crate::RunConfig::default()).unwrap();
    assert_eq!((rep.passed, rep.failed), (1, 0));
    assert!(
        crate::run_tests_file(&g2.dir.join("missing.zed"), &crate::RunConfig::default()).is_err()
    );
    let no_nl = crate::run_tests_source(
        "no_nl.zed",
        "id(x: int) -> int = x\ntest { 1 -> 1 }",
        &crate::RunConfig::default(),
    )
    .unwrap();
    assert_eq!((no_nl.passed, no_nl.failed), (1, 0));
    assert!(
        crate::run_tests_source(
            "bad_test.zed",
            "id(x: int) -> int = x\ntest { \"a\" -> 1 }\n",
            &crate::RunConfig::default(),
        )
        .is_err()
    );
    let ws_dir = g2.dir.join("ws_empty_tests");
    fs::create_dir_all(ws_dir.join("src")).unwrap();
    fs::write(ws_dir.join("zed.manifest"), "version = \"0.1.0\";\n").unwrap();
    let ws_main = ws_dir.join("src/main.zed");
    fs::write(&ws_main, "main() -> int = 1;\n").unwrap();
    let ws_rep = crate::run_tests_file(&ws_main, &crate::RunConfig::default()).unwrap();
    assert_eq!((ws_rep.passed, ws_rep.failed), (0, 0));

    rt_a.heap.release(rec).unwrap();
    rt_a.heap.release(sa).unwrap();
    rt_b.heap.release(sb).unwrap();
    assert_eq!(rt_a.heap.live_objects(), 0);
    assert_eq!(rt_b.heap.live_objects(), 0);
}

#[test]
fn oracle_internal_helpers_diagnose_mismatch_and_bad_binary() {
    use std::path::Path;

    use crate::agent_elf::verify_standalone_aot_hygiene;
    use crate::oracle::{
        decode_utf8_trimmed, eval_kernel_value, exec_aot_raw, exec_aot_stdout,
        verify_oracle_invariants,
    };
    use crate::oracle_port::verify_port_replay_outputs;

    let v1 = zed_kernel::Value::Int(1.into());
    let v2 = zed_kernel::Value::Int(2.into());
    assert!(verify_oracle_invariants(1, Some(&v1), Some(&v1), "1", "1", "1").is_ok());
    assert!(verify_oracle_invariants(1, None, None, "1", "1", "1").is_ok());
    assert!(verify_oracle_invariants(2, None, None, "1", "1", "1").is_err());
    assert!(verify_oracle_invariants(1, None, None, "1", "2", "1").is_err());
    assert!(verify_oracle_invariants(1, None, None, "1", "1", "2").is_err());
    assert!(verify_oracle_invariants(1, Some(&v1), Some(&v2), "1", "1", "1").is_err());
    assert!(verify_oracle_invariants(1, Some(&v1), None, "1", "1", "1").is_err());
    assert!(verify_port_replay_outputs("1", "1", b"a", b"a", b"b", b"b").is_ok());
    assert!(verify_port_replay_outputs("1", "2", b"a", b"a", b"b", b"b").is_err());
    assert!(verify_port_replay_outputs("1", "1", b"a", b"x", b"b", b"b").is_err());
    assert!(verify_port_replay_outputs("1", "1", b"a", b"a", b"b", b"y").is_err());
    assert_eq!(decode_utf8_trimmed(b"ok\n".to_vec()).unwrap(), "ok");
    assert!(decode_utf8_trimmed(vec![0xFF]).is_err());
    assert!(exec_aot_stdout(Path::new("/nonexistent/zed_bin")).is_err());
    assert!(exec_aot_raw(Path::new("/bin/false")).is_err());
    let cfg = CompileConfig::default();
    let mut ok_u = compile_source("a.zed", "main() -> int = 1;\n", cfg).unwrap();
    assert!(eval_kernel_value(&mut ok_u).is_ok());
    for s in [
        "x = 1;\n",
        "main(x: int) -> int = x;\n",
        "main() -> bool = 1;\n",
    ] {
        assert!(eval_kernel_value(&mut compile_source("e.zed", s, cfg).unwrap()).is_err());
    }
    let obj =
        crate::pipeline::emit_aot_object(&ok_u, &BuildConfig::new("/tmp/unused_aot")).unwrap();
    let tmp = TempDirGuard::new("elf_check").unwrap();
    let bogus = tmp.dir.join("bogus.bin");
    fs::write(&bogus, b"not-an-elf").unwrap();
    for (bytes, path) in [
        (&b"not-an-elf"[..], &bogus),
        (&obj.bytes, &tmp.dir.join("missing")),
        (&obj.bytes, &bogus),
    ] {
        assert!(verify_standalone_aot_hygiene(bytes, path, true).is_err());
    }
    assert!(TempDirGuard::new("bad\0tag").is_err());
}
