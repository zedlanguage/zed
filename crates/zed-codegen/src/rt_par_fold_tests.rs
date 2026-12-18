use super::*;
use zed_num::Int;
use zed_rt::{RtContext, Word, builtin_atom, par_fold_op};

use crate::abi_map::AtomTable;

fn test_atoms() -> AtomTable {
    AtomTable {
        div_by_zero: builtin_atom::DIV_BY_ZERO,
        out_of_bounds: builtin_atom::OUT_OF_BOUNDS,
        not_found: builtin_atom::NOT_FOUND,
        empty: 901,
        type_mismatch: builtin_atom::TYPE_MISMATCH,
        alloc_failed: builtin_atom::ALLOC_FAILED,
        int_overflow: builtin_atom::INT_OVERFLOW,
        ..AtomTable::default()
    }
}

#[test]
#[expect(unsafe_code, reason = "unit test exercises C-ABI BigInt ParFold shim")]
fn rt_par_fold_bigint_covers_all_ops_empty_and_error_paths() {
    let atoms = test_atoms();
    let atoms_ptr: *const AtomTable = &atoms;
    let mut rt = RtContext::new(64);
    let ctx_ptr: *mut RtContext = &mut rt;

    // SAFETY: `rt` is exclusively owned for the entire test and all words belong to `rt.heap`.
    unsafe {
        // 1. Null context fails closed with TYPE_MISMATCH.
        let null_res = zed_jit_par_fold_bigint_fallback(
            std::ptr::null_mut(),
            atoms_ptr,
            0,
            0,
            par_fold_op::ADD,
            0,
        );
        assert_eq!(null_res, Word::atom(builtin_atom::TYPE_MISMATCH));

        // 2. Non-sequence input fails closed with type_mismatch.
        let scalar = Word::int(7);
        let non_seq = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            scalar.tag(),
            scalar.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        assert_eq!(non_seq, Word::atom(atoms.type_mismatch));

        // 3. Fast empty paths: Array, PamSeq, Range + all ops + empty_returns_atom=0/1.
        let empty_arr = (*ctx_ptr).heap.alloc_array(&[]).expect("empty arr");
        let empty_pam = (*ctx_ptr).heap.alloc_pam_seq(&[]).expect("empty pam");
        let empty_rng = (*ctx_ptr)
            .heap
            .alloc_range(5, 5, 1, false)
            .expect("empty range");

        for (coll, expected_empty) in [(empty_arr, true), (empty_pam, true), (empty_rng, true)] {
            assert_eq!(is_fast_empty_coll(&*ctx_ptr, coll), expected_empty);
            let r_atom = zed_jit_par_fold_bigint_fallback(
                ctx_ptr,
                atoms_ptr,
                coll.tag(),
                coll.payload_bits(),
                par_fold_op::ADD,
                1,
            );
            assert_eq!(r_atom, Word::atom(atoms.empty));
        }

        for (op, expected) in [
            (par_fold_op::ADD, Word::int(0)),
            (par_fold_op::BIT_OR, Word::int(0)),
            (par_fold_op::BIT_XOR, Word::int(0)),
            (par_fold_op::MUL, Word::int(1)),
            (par_fold_op::BIT_AND, Word::int(-1)),
            (par_fold_op::MIN, Word::atom(atoms.empty)),
            (par_fold_op::MAX, Word::atom(atoms.empty)),
            (99, Word::atom(atoms.type_mismatch)),
        ] {
            let out = zed_jit_par_fold_bigint_fallback(
                ctx_ptr,
                atoms_ptr,
                empty_arr.tag(),
                empty_arr.payload_bits(),
                op,
                0,
            );
            assert_eq!(out, expected, "empty op={op}");
        }

        // 4. Empty Set hits post-extract `words.is_empty()` branch (not fast-empty).
        let empty_set = (*ctx_ptr).heap.alloc_pset(&[]).expect("empty set");
        assert!(!is_fast_empty_coll(&*ctx_ptr, empty_set));
        let r_set = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            empty_set.tag(),
            empty_set.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        assert_eq!(r_set, Word::int(0));

        // 5. Non-int element in array fails closed with type_mismatch.
        let bad_arr = (*ctx_ptr)
            .heap
            .alloc_array(&[Word::bool(true)])
            .expect("bad arr");
        let r_bad = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            bad_arr.tag(),
            bad_arr.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        assert_eq!(r_bad, Word::atom(atoms.type_mismatch));

        // 6. Non-empty BigInt array across ALL 7 valid ops + unknown op 99.
        let big_a = Int::pow2(80);
        let big_b = Int::pow2(81);
        let w_a = int_to_word_with_atom(&mut *ctx_ptr, &big_a, builtin_atom::ALLOC_FAILED);
        let w_b = int_to_word_with_atom(&mut *ctx_ptr, &big_b, builtin_atom::ALLOC_FAILED);
        let big_arr = (*ctx_ptr).heap.alloc_array(&[w_a, w_b]).expect("big arr");

        for op in [
            par_fold_op::ADD,
            par_fold_op::MUL,
            par_fold_op::MIN,
            par_fold_op::MAX,
            par_fold_op::BIT_AND,
            par_fold_op::BIT_OR,
            par_fold_op::BIT_XOR,
        ] {
            let out = zed_jit_par_fold_bigint_fallback(
                ctx_ptr,
                atoms_ptr,
                big_arr.tag(),
                big_arr.payload_bits(),
                op,
                0,
            );
            assert!(
                word_to_int(&*ctx_ptr, out).is_some(),
                "op={op} should return Int word"
            );
            let _ = (*ctx_ptr).heap.dec_rc(out);
        }

        let r_inv = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            big_arr.tag(),
            big_arr.payload_bits(),
            99,
            0,
        );
        assert_eq!(r_inv, Word::atom(atoms.type_mismatch));

        for w in [
            empty_arr, empty_pam, empty_rng, empty_set, bad_arr, big_arr, w_a, w_b,
        ] {
            let _ = (*ctx_ptr).heap.dec_rc(w);
        }
    }
    assert_eq!(rt.heap.live_objects(), 0);
}

#[test]
#[expect(unsafe_code, reason = "unit test exercises pooled BigInt ParFold shim")]
fn rt_par_fold_bigint_pooled_and_serial_super_quantum_parity() {
    let atoms = test_atoms();
    let atoms_ptr: *const AtomTable = &atoms;
    let mut rt = RtContext::new(64);
    rt.set_par_fold_workers(Some(2));
    let ctx_ptr: *mut RtContext = &mut rt;

    let n = 8_200i64;
    let words: Vec<Word> = (1..=n).map(Word::int).collect();
    // SAFETY: `rt` is exclusively owned and `words` holds only scalar integer words.
    unsafe {
        let arr = (*ctx_ptr).heap.alloc_array(&words).expect("8200 arr");
        let pooled = zed_jit_par_fold_bigint_fallback(
            ctx_ptr,
            atoms_ptr,
            arr.tag(),
            arr.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        let serial = zed_jit_fold_bigint_fallback_serial(
            ctx_ptr,
            atoms_ptr,
            arr.tag(),
            arr.payload_bits(),
            par_fold_op::ADD,
            0,
        );
        let expected = Word::int(n * (n + 1) / 2);
        assert_eq!(pooled, expected);
        assert_eq!(serial, expected);
        let _ = (*ctx_ptr).heap.dec_rc(arr);
    }
    assert_eq!(rt.heap.live_objects(), 0);
}

#[test]
fn join_ops_all_prims_and_carrier_hints_compile() {
    use crate::{JitConfig, JitModule, OptLevel};
    use zed_intern::{Interner, SymId};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
        ParamSpec, PrimOp, RemapMoveKind, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
        ZirClassesMode, ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType,
        ZirWitnessDetail, plan_module_rc,
    };
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let u_f = EdgeFact::typed(ZirType::Unknown);
    let mut b = ModuleBuilder::new();
    let ps_spec = [
        ParamSpec::new(u_f.clone()),
        ParamSpec::new(u_f.clone()),
        ParamSpec::new(u_f.clone()),
    ];
    let (fid, reg, ps) = b
        .begin_function(interner.intern("join_ops_cov"), &ps_spec, true, sp)
        .expect("fn");
    b.set_entry(fid);
    let (a, bv, c) = (ps[0], ps[1], ps[2]);
    for (op, args) in [
        (PrimOp::SeqMake, &[a][..]),
        (PrimOp::SeqConcat, &[a, bv][..]),
        (PrimOp::SeqSlice, &[a, bv, c][..]),
        (PrimOp::SeqSliceByKey, &[a, bv, c][..]),
        (PrimOp::SeqSort, &[a, bv][..]),
        (PrimOp::SeqChunkBy, &[a, bv][..]),
        (PrimOp::SeqOrderedValues, &[a][..]),
        (PrimOp::PrefixScan, &[a, bv, c][..]),
        (PrimOp::Join3, &[a, bv, c][..]),
        (PrimOp::JoinDiff, &[a, bv, c][..]),
        (PrimOp::JoinNWay, &[a, bv, c][..]),
        (PrimOp::CollPartWin, &[a, bv][..]),
    ] {
        let _ = b.emit_prim(reg, op, args, u_f.clone(), sp).expect("prim");
    }
    let mk = |node, op, policy| NodeRemapInfo {
        node,
        op,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: policy,
        may_collide: false,
    };
    let (gn, _) = b
        .emit_prim(reg, PrimOp::Group, &[a, bv], u_f.clone(), sp)
        .expect("g");
    b.attach_remap(mk(gn, ZirRemapOp::Group, EmptyLevelPolicy::PreserveEmpty))
        .expect("rg");
    let (in_n, _) = b
        .emit_prim(reg, PrimOp::MapInverse, &[a], u_f.clone(), sp)
        .expect("inv");
    b.attach_remap(mk(
        in_n,
        ZirRemapOp::Inverse,
        EmptyLevelPolicy::PreserveEmpty,
    ))
    .expect("ri");
    let (im_n, _) = b
        .emit_prim(reg, PrimOp::MapImage, &[a], u_f.clone(), sp)
        .expect("img");
    b.attach_remap(mk(im_n, ZirRemapOp::Image, EmptyLevelPolicy::PreserveEmpty))
        .expect("rim");
    let (rn, _) = b
        .emit_prim(reg, PrimOp::Reindex, &[a, bv], u_f.clone(), sp)
        .expect("rx");
    let cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    let mut rx_info = mk(
        rn,
        ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        EmptyLevelPolicy::PreserveEmpty,
    );
    rx_info.cert = Some(cert);
    b.attach_remap(rx_info).expect("rrx");
    let (dn, _) = b
        .emit_prim(reg, PrimOp::Discard, &[a, bv], u_f.clone(), sp)
        .expect("d");
    b.attach_remap(mk(
        dn,
        ZirRemapOp::Discard { top_down: true },
        EmptyLevelPolicy::DropExplicit,
    ))
    .expect("rd");
    for m in [
        ZirClassesMode::PairSeq,
        ZirClassesMode::PairSet,
        ZirClassesMode::LinkMap,
        ZirClassesMode::AdjMap,
    ] {
        let (cn, _) = b
            .emit_prim(reg, PrimOp::Classes, &[a], u_f.clone(), sp)
            .expect("cl");
        b.attach_remap(mk(
            cn,
            ZirRemapOp::Classes(m),
            EmptyLevelPolicy::PreserveEmpty,
        ))
        .expect("rc");
    }
    let atom_ty = ZirType::Atom(Some(SymId(1)));
    let hint_cases = [
        (ZirType::Array(Box::new(ZirType::Int)), ZirType::Unknown),
        (ZirType::Set(Box::new(ZirType::F64)), ZirType::Unknown),
        (
            ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Rat)),
            ZirType::Unknown,
        ),
        (
            ZirType::Union(vec![
                ZirType::Range(Box::new(ZirType::Int)),
                atom_ty.clone(),
            ]),
            ZirType::Unknown,
        ),
        (
            ZirType::Union(vec![
                ZirType::Array(Box::new(ZirType::Int)),
                ZirType::Array(Box::new(ZirType::F64)),
            ]),
            ZirType::Union(vec![ZirType::Int, atom_ty]),
        ),
        (
            ZirType::Unknown,
            ZirType::Union(vec![ZirType::Int, ZirType::F64]),
        ),
        (ZirType::Unknown, ZirType::Str),
    ];
    for (in_ty, out_ty) in hint_cases {
        let (_, tmp_in) = b
            .emit_const(reg, ConstVal::Unit, EdgeFact::typed(in_ty), sp)
            .expect("c");
        let _ = b
            .emit_prim(
                reg,
                PrimOp::SeqRangeSummary,
                &[tmp_in, bv, c],
                EdgeFact::typed(out_ty),
                sp,
            )
            .expect("rs");
    }
    b.set_region_results(reg, &[a]).expect("r");
    let zir = b.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let _jit = JitModule::compile(&zir, &rc, cfg).expect("compile");
}

#[test]
fn for_each_tainted_dag_result_walks_nested_unions() {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DagChunkMeta, DagScheduleEmitSpec, EdgeFact, ModuleBuilder, NodeKind, RegionKind,
        ZirType,
    };
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, reg, _) = b
        .begin_function(interner.intern("dag_taint"), &[], true, sp)
        .expect("fn");
    b.set_entry(fid);
    let (dc, _) = b.create_region(RegionKind::DagChunk, &[]).expect("dc");
    let (_, v0) = b
        .emit_const(dc, ConstVal::Unit, EdgeFact::typed(ZirType::Int), sp)
        .expect("v0");
    let nested_taint = ZirType::Union(vec![
        ZirType::Int,
        ZirType::Union(vec![ZirType::Bool, ZirType::Atom(None)]),
    ]);
    let (_, v1) = b
        .emit_const(dc, ConstVal::Unit, EdgeFact::typed(nested_taint), sp)
        .expect("v1");
    let clean_union = ZirType::Union(vec![ZirType::Int, ZirType::Bool]);
    let (_, v2) = b
        .emit_const(dc, ConstVal::Unit, EdgeFact::typed(clean_union), sp)
        .expect("v2");
    let (_, v3) = b
        .emit_const(dc, ConstVal::Unit, EdgeFact::typed(ZirType::Unknown), sp)
        .expect("v3");
    b.set_region_results(dc, &[v0, v1, v2, v3]).expect("res");
    let chunk = DagChunkMeta {
        region: dc,
        quantum: zed_zir::WorkQuantum::constant(1, 1, 0),
        heft_rank: 0,
        lpt_rank: 0,
        heft_lane: 0,
        input_sources: vec![],
        result_count: 4,
    };
    let out_f = EdgeFact::typed(ZirType::Int);
    let (ds_nid, outs) = b
        .emit_dag_schedule(
            reg,
            DagScheduleEmitSpec {
                fork_mode: zed_zir::ForkMode::Always,
                guard: None,
                outer_inputs: &[],
                chunks: vec![chunk],
                edges: vec![],
                output_sources: vec![(0, 0)],
                out_facts: std::slice::from_ref(&out_f),
            },
            sp,
        )
        .expect("dag");
    b.set_region_results(reg, &outs).expect("rres");
    let zir = b.finish();
    let chunks = match zir.nodes.get(ds_nid).expect("node").kind {
        NodeKind::DagSchedule { chunks, .. } => chunks,
        other => unreachable!("expected DagSchedule, got {other:?}"),
    };
    let mut found = Vec::new();
    crate::par_fork::for_each_tainted_dag_result(&zir, chunks, |v| found.push(v));
    assert_eq!(found, vec![v1, v3]);
}
