//! Hardware-PMU `1x -> 8x` scaling benchmarks and runtime/codegen edge-case
//! coverage for:
//! - `O(1)` (`<= 1.5x`, `ExpectZero`) `empty_pam_seq_identity` over all-atom
//!   `PamSeq` (both hinted `carrier_hint != 0` and unhinted `carrier_hint == 0`
//!   via `PamSeqNodeBody::carrier_mask`), plus `O(log n)` (`<= 2.0x`) single-pass
//!   `pam_seq_first_non_atom` on trailing `Rat`,
//! - `O(log n)` (`<= 2.0x`) `PVecRoot.sliceByKey`, `O(1)` (`<= 1.5x`) finite
//!   `Range.sliceByKey`, and `O(log n)` (`<= 2.0x`) `PMap.sliceByKey((k, _v) -> k, ...)`,
//! - `RtHeap` `pam_seq_carrier_mask` & `pam_seq_first_non_atom` unit tests across
//!   every carrier bit (`Int`/`BigInt`, `F64`, internal `Rat`/`Bytes`/`MultiPayload`
//!   vs user `AtomPayload`, non-numeric `Rope`, left/mid/right subtrees, and
//!   tag-mismatch errors) with `live_objects() == 0`.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, black_box, check_scaling,
    check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::{RtContext, RtError, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SLICE_FLAG_DESC: i64 = 1;
const SLICE_FLAG_HAS_KEY_FN: i64 = 2;
const SLICE_FLAG_RANGE_ARG: i64 = 4;
const SLICE_FLAG_INCLUSIVE_HI: i64 = 8;
const SLICE_FLAG_KEY_FN_MAY_FAIL: i64 = 16;
const SLICE_FLAG_KEY_PROJ_IDENTITY: i64 = 32;

struct OwnedJitBatch {
    rt: RtContext,
    inputs: Vec<Word>,
    outputs: Vec<Word>,
}

impl Drop for OwnedJitBatch {
    #[expect(
        unsafe_code,
        reason = "Drop releases owned RtHeap words outside the PMU measurement window"
    )]
    fn drop(&mut self) {
        // SAFETY: `outputs` and `inputs` were allocated on `self.rt.heap`.
        unsafe {
            for w in self.outputs.drain(..) {
                let _ = self.rt.heap.dec_rc(w);
            }
            for w in self.inputs.drain(..) {
                let _ = self.rt.heap.dec_rc(w);
            }
        }
        assert_eq!(self.rt.heap.live_objects(), 0);
    }
}

fn compile_zir(
    m: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
) -> Result<JitModule, Box<dyn Error>> {
    Ok(JitModule::compile(
        m,
        rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?)
}

fn build_prim_fn(
    name: &str,
    op: PrimOp,
    param_tys: &[ZirType],
    const_args: &[(usize, ConstVal, ZirType)],
    ret_ty: ZirType,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let specs: Vec<ParamSpec> = param_tys
        .iter()
        .cloned()
        .map(|t| ParamSpec::new(EdgeFact::typed(t)))
        .collect();
    let (fid, root, params) = b.begin_function(interner.intern(name), &specs, true, sp)?;
    b.set_entry(fid);
    let total = params.len() + const_args.len();
    let mut inputs = vec![zed_zir::ValueId(0); total];
    let mut p_idx = 0usize;
    for (slot, dst) in inputs.iter_mut().enumerate() {
        if let Some((_, cv, ty)) = const_args.iter().find(|(pos, _, _)| *pos == slot) {
            let (_, cid) = b.emit_const(root, cv.clone(), EdgeFact::typed(ty.clone()), sp)?;
            *dst = cid;
        } else {
            *dst = params[p_idx];
            p_idx += 1;
        }
    }
    let (_, out) = b.emit_prim(root, op, &inputs, EdgeFact::typed(ret_ty), sp)?;
    b.set_region_results(root, &[out])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

fn build_slice_with_key_proj_fn(
    flags: i64,
    two_arg: bool,
    div_by_elem: bool,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, root, params) = b.begin_function(
        interner.intern("slice_kf"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let lam_specs = if two_arg {
        vec![
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
        ]
    } else {
        vec![ParamSpec::new(EdgeFact::typed(ZirType::Int))]
    };
    let arity = u32::try_from(lam_specs.len()).unwrap_or(1);
    let (lam_reg, lam_p) = b.create_region(RegionKind::Lambda, &lam_specs)?;
    let key_res = if div_by_elem {
        let (_, c100) = b.emit_const(
            lam_reg,
            ConstVal::Int(Int::from(100)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, q) = b.emit_prim(
            lam_reg,
            PrimOp::Div,
            &[c100, lam_p[0]],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )?;
        q
    } else {
        lam_p[0]
    };
    b.set_region_results(lam_reg, &[key_res])?;
    let (_, clo) = b.emit_lambda(root, lam_reg, arity, 1, &[], EdgeFact::unknown(), sp)?;
    let (_, fv) = b.emit_const(
        root,
        ConstVal::Int(Int::from(flags)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::SeqSliceByKey,
        &[params[0], fv, params[1], params[2], clo],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    b.set_region_results(root, &[out])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

fn assert_sublinear(rep: &ScalingReport, max_work: f64, bytes_exp: BytesExpectation, max_b: f64) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.assert_bytes(bytes_exp).is_ok(),
        "{} failed bytes expectation {bytes_exp:?}: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "{} work ratio {:.2}x > {:.2}x: {rep:?}",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_b,
            "{} bytes ratio {:.2}x > {:.2}x: {rep:?}",
            rep.name,
            br,
            max_b
        );
    }
}

#[test]
fn seq_summary_and_slice_scaling_and_runtime_edges() -> TestRes {
    pam_seq_carrier_mask_and_slice_by_key_runtime_edges_inner()?;
    empty_pam_seq_identity_and_slice_by_key_pmu_scaling_inner()
}

#[expect(
    unsafe_code,
    reason = "PMU scaling suite exercises raw-Word RtHeap and JIT entrypoints"
)]
#[expect(
    clippy::expect_used,
    reason = "PMU scaling closures fail fast on unexpected test harness error"
)]
fn empty_pam_seq_identity_and_slice_by_key_pmu_scaling_inner() -> TestRes {
    // SAFETY: All `Word` handles belong to their owning `RtContext` and are released cleanly.
    unsafe {
        let fid = FuncId(0);

        // 1a. `empty_pam_seq_identity` on all-atom `PamSeq` (`4_096 -> 32_768`) with
        //     `carrier_hint = 2` (`ZirType::F64` return): `O(1)` `<= 1.5x`, `ExpectZero`!
        let (m_f64, rc_f64, at_f64) = build_prim_fn(
            "sum_empty_f64_hint",
            PrimOp::SeqRangeSummary,
            &[ZirType::Array(Box::new(ZirType::F64))],
            &[
                (1, ConstVal::Int(Int::from(0)), ZirType::Int),
                (2, ConstVal::Int(Int::from(0)), ZirType::Int),
            ],
            ZirType::F64,
        )?;
        let jit_f64 = compile_zir(&m_f64, &rc_f64, at_f64)?;
        let mut rt_s = RtContext::new(32);
        let mut rt_l = RtContext::new(32);
        let atom_s = rt_s.heap.alloc_pam_seq(&vec![Word::atom(77); 4_096])?;
        let atom_l = rt_l.heap.alloc_pam_seq(&vec![Word::atom(77); 32_768])?;
        let rep_hint = check_scaling(
            "empty_pam_seq_identity_all_atom_hinted_o1",
            4_096,
            3,
            |n| n,
            |&n| {
                let (rt, seq) = if n == 4_096 {
                    (&mut rt_s, atom_s)
                } else {
                    (&mut rt_l, atom_l)
                };
                let mut bits_acc = 0u64;
                for _ in 0..2_000 {
                    // Unboxed f64 return (`-0.0`): zero heap allocations, zero dec_rc!
                    let w = jit_f64.call_func(fid, rt, &[seq]).expect("sum_empty_f64");
                    bits_acc = bits_acc.wrapping_add(w.as_f64().unwrap_or(1.0).to_bits());
                }
                black_box(bits_acc)
            },
        )?;
        assert_sublinear(&rep_hint, 1.5, BytesExpectation::ExpectZero, 1.5);

        // 1b. `empty_pam_seq_identity` on the SAME all-atom `PamSeq` with `carrier_hint = 0`
        //     (`ZirType::Unknown` return -> `pam_seq_carrier_mask == 0` -> `O(1)` `int(0)`!):
        let (m_any, rc_any, at_any) = build_prim_fn(
            "sum_empty_unhinted",
            PrimOp::SeqRangeSummary,
            &[ZirType::Unknown],
            &[
                (1, ConstVal::Int(Int::from(0)), ZirType::Int),
                (2, ConstVal::Int(Int::from(0)), ZirType::Int),
            ],
            ZirType::Unknown,
        )?;
        let jit_any = compile_zir(&m_any, &rc_any, at_any)?;
        let rep_unhint = check_scaling(
            "empty_pam_seq_identity_all_atom_unhinted_o1",
            4_096,
            3,
            |n| n,
            |&n| {
                let (rt, seq) = if n == 4_096 {
                    (&mut rt_s, atom_s)
                } else {
                    (&mut rt_l, atom_l)
                };
                let mut sum = 0i64;
                for _ in 0..2_000 {
                    let w = jit_any.call_func(fid, rt, &[seq]).expect("sum_unhinted");
                    sum = sum.wrapping_add(w.as_int().unwrap_or(-1));
                }
                black_box(sum)
            },
        )?;
        assert_sublinear(&rep_unhint, 1.5, BytesExpectation::ExpectZero, 1.5);
        rt_s.heap.dec_rc(atom_s)?;
        rt_l.heap.dec_rc(atom_l)?;
        assert_eq!(rt_s.heap.live_objects(), 0);
        assert_eq!(rt_l.heap.live_objects(), 0);

        // 1c. Trailing-`Rat` `(n - 1)`-atoms + `1` `Rat` with `carrier_hint = 0`
        //     (`pam_seq_carrier_mask == 4` -> `O(log n)` single-pass descent `<= 2.0x`):
        let sample_rat = Rat::new(3.into(), 2.into())?;
        let rep_rat = check_scaling_fresh(
            "empty_pam_seq_identity_trailing_rat_ologn",
            4_096,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let rat_owned =
                    rt_owned::try_rat_to_owned_word(&mut rt, &sample_rat).expect("alloc rat");
                let mut items = vec![Word::atom(77); n - 1];
                items.push(rat_owned.as_raw_word());
                let seq = rt.heap.alloc_pam_seq(&items).expect("alloc pam_seq");
                rt.heap.release(rat_owned).expect("release rat");
                OwnedJitBatch {
                    rt,
                    inputs: vec![seq],
                    outputs: Vec::with_capacity(256),
                }
            },
            |mut batch| {
                let seq = batch.inputs[0];
                for _ in 0..256 {
                    let w = jit_any
                        .call_func(fid, &mut batch.rt, &[seq])
                        .expect("rat identity");
                    batch.outputs.push(w);
                }
                black_box(batch)
            },
        )?;
        assert_sublinear(&rep_rat, 2.0, BytesExpectation::MustAllocate, 2.0);

        // 2a. `O(log n)` `PVecRoot.sliceByKey` (`4_096 -> 32_768`, 8-element window, `<= 2.0x`):
        let (m_sbk, rc_sbk, at_sbk) = build_prim_fn(
            "slice_by_key_bounds",
            PrimOp::SeqSliceByKey,
            &[ZirType::Unknown, ZirType::Int, ZirType::Int],
            &[(
                1,
                ConstVal::Int(Int::from(SLICE_FLAG_INCLUSIVE_HI)),
                ZirType::Int,
            )],
            ZirType::Unknown,
        )?;
        let jit_sbk = compile_zir(&m_sbk, &rc_sbk, at_sbk)?;
        let rep_pvec = check_scaling_fresh(
            "pvec_slice_by_key_bsearch_ologn",
            4_096,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let elems: Vec<Word> = (0..n as i64).map(|i| Word::int(i * 2)).collect();
                let pv = rt.heap.alloc_pvec(&elems).expect("alloc pvec");
                OwnedJitBatch {
                    rt,
                    inputs: vec![pv],
                    outputs: Vec::with_capacity(256),
                }
            },
            |mut batch| {
                let pv = batch.inputs[0];
                let mid = (batch.rt.heap.pvec_len(pv).unwrap_or(0) as i64) & !1;
                for q in 0..256i64 {
                    let lo = Word::int(mid + (q & 15));
                    let hi = Word::int(mid + (q & 15) + 14);
                    let w = jit_sbk
                        .call_func(fid, &mut batch.rt, &[pv, lo, hi])
                        .expect("pvec sliceByKey");
                    batch.outputs.push(w);
                }
                black_box(batch)
            },
        )?;
        assert_sublinear(&rep_pvec, 2.0, BytesExpectation::MustAllocate, 2.0);

        // 2b. `O(1)` finite `Range.sliceByKey` (`4_096 -> 32_768`, `<= 1.5x` work & bytes):
        let rep_rng = check_scaling_fresh(
            "range_slice_by_key_endpoint_clamp_o1",
            4_096,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let rng = rt.heap.alloc_range(0, n as i64, 1, false).expect("range");
                OwnedJitBatch {
                    rt,
                    inputs: vec![rng],
                    outputs: Vec::with_capacity(256),
                }
            },
            |mut batch| {
                let rng = batch.inputs[0];
                for q in 0..256i64 {
                    let lo = Word::int(1_000 + (q & 15));
                    let hi = Word::int(1_000 + (q & 15) + 7);
                    let w = jit_sbk
                        .call_func(fid, &mut batch.rt, &[rng, lo, hi])
                        .expect("range sliceByKey");
                    batch.outputs.push(w);
                }
                black_box(batch)
            },
        )?;
        assert_sublinear(&rep_rng, 1.5, BytesExpectation::MustAllocate, 1.5);

        // 2c. `O(log n)` `PMap.sliceByKey((k, _v) -> k, lo, hi)` via `KEY_PROJ_IDENTITY`:
        let (m_kp, rc_kp, at_kp) = build_slice_with_key_proj_fn(
            SLICE_FLAG_HAS_KEY_FN | SLICE_FLAG_INCLUSIVE_HI | SLICE_FLAG_KEY_PROJ_IDENTITY,
            true,
            false,
        )?;
        let jit_kp = compile_zir(&m_kp, &rc_kp, at_kp)?;
        let rep_map_kp = check_scaling_fresh(
            "pmap_slice_by_key_identity_key_proj_ologn",
            4_096,
            3,
            |n| {
                let mut rt = RtContext::new(32);
                let pairs: Vec<(Word, Word)> = (0..n as i64)
                    .map(|k| (Word::int(k * 2), Word::int(k)))
                    .collect();
                let mp = rt.heap.alloc_pmap(&pairs).expect("alloc pmap");
                OwnedJitBatch {
                    rt,
                    inputs: vec![mp],
                    outputs: Vec::with_capacity(256),
                }
            },
            |mut batch| {
                let mp = batch.inputs[0];
                for q in 0..256i64 {
                    let lo = Word::int(2_000 + (q & 15));
                    let hi = Word::int(2_000 + (q & 15) + 12);
                    let w = jit_kp
                        .call_func(fid, &mut batch.rt, &[mp, lo, hi])
                        .expect("pmap key_proj sliceByKey");
                    batch.outputs.push(w);
                }
                black_box(batch)
            },
        )?;
        assert_sublinear(&rep_map_kp, 2.0, BytesExpectation::MustAllocate, 2.0);

        // 3. Negative controls proving `ExpectZero` and sublinear bounds reject violations!
        let alloc_neg = check_scaling(
            "expect_zero_negative_control",
            64,
            3,
            |n| n,
            |&n| black_box(vec![n as u64; 8]),
        )?;
        assert!(
            matches!(
                alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
                Err(BenchError::UnexpectedAllocation { .. })
            ),
            "expected ExpectZero negative control to fail, got {alloc_neg:?}"
        );
        let quad_neg = check_scaling(
            "slice_quadratic_negative_control",
            64,
            3,
            |n| (0..n as u64).collect::<Vec<u64>>(),
            |xs| {
                let mut acc = 0u64;
                for &a in xs {
                    for &b in xs {
                        acc = acc.wrapping_add(a ^ b);
                    }
                }
                black_box(acc)
            },
        );
        assert!(matches!(
            quad_neg,
            Err(BenchError::WorkLimitExceeded { .. })
        ));
        Ok(())
    }
}

#[expect(
    unsafe_code,
    reason = "unit test exercises unsafe RtHeap PamSeq carrier-mask and JIT slice edge cases"
)]
fn pam_seq_carrier_mask_and_slice_by_key_runtime_edges_inner() -> TestRes {
    // SAFETY: All `Word` handles belong to `rt.heap` and are released with `live_objects == 0`.
    unsafe {
        let mut rt = RtContext::new(32);

        // 1. Empty PamSeq, non-PamSeq tag error, all-bare-atom, user AtomPayload (`mask == 0`).
        let empty = rt.heap.alloc_pam_seq_empty()?;
        assert_eq!(rt.heap.pam_seq_carrier_mask(empty)?, 0);
        assert_eq!(rt.heap.pam_seq_first_non_atom(empty)?, None);
        assert!(matches!(
            rt.heap.pam_seq_carrier_mask(Word::int(5)),
            Err(RtError::NotHeapPtr { .. })
        ));
        let non_pam = rt.heap.alloc_pvec_empty()?;
        assert!(matches!(
            rt.heap.pam_seq_carrier_mask(non_pam),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            rt.heap.pam_seq_first_non_atom(non_pam),
            Err(RtError::TagMismatch { .. })
        ));
        rt.heap.dec_rc(non_pam)?;

        let user_pay = rt.heap.alloc_atom_payload(42, Word::int(9))?;
        let only_atoms = rt.heap.alloc_pam_seq(&[Word::atom(7), user_pay])?;
        assert_eq!(rt.heap.pam_seq_carrier_mask(only_atoms)?, 0);
        assert_eq!(rt.heap.pam_seq_first_non_atom(only_atoms)?, None);

        // 2. Int, BigInt (`mask == 1`), F64 (`mask == 2`), internal Rat (`mask == 4`),
        //    and RopeLeaf (`mask == 8`) placed in left, root, and right subtrees!
        let big =
            rt_owned::try_int_to_owned_word(&mut rt, &(Int::from(i64::MAX).add(&Int::from(99))))?;
        let s_int = rt
            .heap
            .alloc_pam_seq(&[Word::atom(1), Word::int(11), big.as_raw_word()])?;
        assert_eq!(rt.heap.pam_seq_carrier_mask(s_int)?, 1);
        assert_eq!(rt.heap.pam_seq_first_non_atom(s_int)?, Some(Word::int(11)));

        let s_f64 = rt
            .heap
            .alloc_pam_seq(&[Word::atom(1), Word::f64(2.5), Word::atom(2)])?;
        assert_eq!(rt.heap.pam_seq_carrier_mask(s_f64)?, 2);
        assert_eq!(rt.heap.pam_seq_first_non_atom(s_f64)?, Some(Word::f64(2.5)));

        let rat_val = Rat::new(5.into(), 3.into())?;
        let rat_o = rt_owned::try_rat_to_owned_word(&mut rt, &rat_val)?;
        let rat_w = rat_o.as_raw_word();
        let s_rat_left =
            rt.heap
                .alloc_pam_seq(&[rat_w, Word::atom(1), Word::atom(2), Word::atom(3)])?;
        let s_rat_right =
            rt.heap
                .alloc_pam_seq(&[Word::atom(1), Word::atom(2), Word::atom(3), rat_w])?;
        assert_eq!(rt.heap.pam_seq_carrier_mask(s_rat_left)?, 4);
        assert_eq!(rt.heap.pam_seq_first_non_atom(s_rat_left)?, Some(rat_w));
        assert_eq!(rt.heap.pam_seq_carrier_mask(s_rat_right)?, 4);
        assert_eq!(rt.heap.pam_seq_first_non_atom(s_rat_right)?, Some(rat_w));

        let rope = rt.heap.alloc_rope_str("txt")?;
        let s_rope = rt.heap.alloc_pam_seq(&[Word::atom(1), rope])?;
        assert_eq!(rt.heap.pam_seq_carrier_mask(s_rope)?, 8);
        assert_eq!(rt.heap.pam_seq_first_non_atom(s_rope)?, Some(rope));

        // Non-numeric carrier (`Rope`) in empty `SeqRangeSummary` returns `type_mismatch` atom.
        let (m_any, rc_any, at_any) = build_prim_fn(
            "sum_empty_rope",
            PrimOp::SeqRangeSummary,
            &[ZirType::Unknown],
            &[
                (1, ConstVal::Int(Int::from(0)), ZirType::Int),
                (2, ConstVal::Int(Int::from(0)), ZirType::Int),
            ],
            ZirType::Unknown,
        )?;
        let expected_tm = at_any.type_mismatch;
        let jit_any = compile_zir(&m_any, &rc_any, at_any)?;
        let bad_id = jit_any.call_func(FuncId(0), &mut rt, &[s_rope])?;
        assert_eq!(bad_id, Word::atom(expected_tm));

        // 3. Exercise `sliceByKey` runtime branches: descending PVecRoot, empty PVecRoot/Range,
        //    Range with key_fn, Tuple scan, PSet/PMap scan with fallible key_fn, and memory limit!
        let (m_desc, rc_desc, at_desc) = build_prim_fn(
            "slice_desc_rng",
            PrimOp::SeqSliceByKey,
            &[ZirType::Unknown, ZirType::Unknown],
            &[(
                1,
                ConstVal::Int(Int::from(SLICE_FLAG_DESC | SLICE_FLAG_RANGE_ARG)),
                ZirType::Int,
            )],
            ZirType::Unknown,
        )?;
        let jit_desc = compile_zir(&m_desc, &rc_desc, at_desc)?;
        let pv_empty = rt.heap.alloc_pvec_empty()?;
        let pv_desc = rt.heap.alloc_pvec(&[
            Word::int(50),
            Word::int(40),
            Word::int(30),
            Word::int(20),
            Word::int(10),
        ])?;
        let bnd_open = rt.heap.alloc_range_open(25, 1)?;
        let bnd_closed = rt.heap.alloc_range(20, 40, 1, true)?;
        let rng_empty = rt.heap.alloc_range(10, 5, 1, false)?;
        let tup_asc = rt
            .heap
            .alloc_tuple(&[Word::int(10), Word::int(25), Word::int(45)])?;

        let r_pv_emp = jit_desc.call_func(FuncId(0), &mut rt, &[pv_empty, bnd_closed])?;
        assert_eq!(rt.heap.pvec_len(r_pv_emp)?, 0);
        let r_pv_open = jit_desc.call_func(FuncId(0), &mut rt, &[pv_desc, bnd_open])?;
        assert_eq!(rt.heap.pvec_len(r_pv_open)?, 3); // 50, 40, 30
        let r_pv_cl = jit_desc.call_func(FuncId(0), &mut rt, &[pv_desc, bnd_closed])?;
        assert_eq!(rt.heap.pvec_len(r_pv_cl)?, 3); // 40, 30, 20
        let r_rng_emp = jit_desc.call_func(FuncId(0), &mut rt, &[rng_empty, bnd_closed])?;
        assert_eq!(rt.heap.pam_seq_len(r_rng_emp)?, 0);

        // Descending & empty PamSeq + open Range receiver / non-Range bound / scalar receiver errors:
        let pam_desc = rt.heap.alloc_pam_seq(&[
            Word::int(50),
            Word::int(40),
            Word::int(30),
            Word::int(20),
            Word::int(10),
        ])?;
        let r_pam_emp = jit_desc.call_func(FuncId(0), &mut rt, &[empty, bnd_closed])?;
        assert_eq!(rt.heap.pam_seq_len(r_pam_emp)?, 0);
        let r_pam_open = jit_desc.call_func(FuncId(0), &mut rt, &[pam_desc, bnd_open])?;
        assert_eq!(rt.heap.pam_seq_len(r_pam_open)?, 3);
        let r_pam_cl = jit_desc.call_func(FuncId(0), &mut rt, &[pam_desc, bnd_closed])?;
        assert_eq!(rt.heap.pam_seq_len(r_pam_cl)?, 3);
        assert_eq!(
            jit_desc.call_func(FuncId(0), &mut rt, &[bnd_open, bnd_closed])?,
            Word::atom(expected_tm)
        );
        assert_eq!(
            jit_desc.call_func(FuncId(0), &mut rt, &[pam_desc, Word::int(1)])?,
            Word::atom(expected_tm)
        );
        assert_eq!(
            jit_desc.call_func(FuncId(0), &mut rt, &[Word::int(1), bnd_closed])?,
            Word::atom(expected_tm)
        );
        // Ascending Range with open upper bound (`hi_opt == None`):
        let (m_asc_rng, rc_asc_rng, at_asc_rng) = build_prim_fn(
            "slice_asc_rng",
            PrimOp::SeqSliceByKey,
            &[ZirType::Unknown, ZirType::Unknown],
            &[(
                1,
                ConstVal::Int(Int::from(SLICE_FLAG_RANGE_ARG)),
                ZirType::Int,
            )],
            ZirType::Unknown,
        )?;
        let jit_asc_rng = compile_zir(&m_asc_rng, &rc_asc_rng, at_asc_rng)?;
        let rng_30 = rt.heap.alloc_range(0, 30, 1, false)?;
        let r_rng_open_hi = jit_asc_rng.call_func(FuncId(0), &mut rt, &[rng_30, bnd_open])?;
        assert_eq!(rt.heap.pam_seq_len(r_rng_open_hi)?, 5);

        // Tuple scan + Range with key_fn + fallible PSet/PMap scan:
        let (m_fail, rc_fail, at_fail) = build_slice_with_key_proj_fn(
            SLICE_FLAG_HAS_KEY_FN | SLICE_FLAG_INCLUSIVE_HI | SLICE_FLAG_KEY_FN_MAY_FAIL,
            false,
            true,
        )?;
        let div0_id = at_fail.div_by_zero;
        let jit_fail = compile_zir(&m_fail, &rc_fail, at_fail)?;
        let pset_zero = rt
            .heap
            .alloc_pset(&[Word::int(5), Word::int(0), Word::int(2)])?;
        let r_pset_fail = jit_fail.call_func(
            FuncId(0),
            &mut rt,
            &[pset_zero, Word::int(1), Word::int(50)],
        )?;
        assert_eq!(r_pset_fail, Word::atom(div0_id));
        let pset_ok = rt
            .heap
            .alloc_pset(&[Word::int(2), Word::int(5), Word::int(20)])?;
        let r_pset_ok =
            jit_fail.call_func(FuncId(0), &mut rt, &[pset_ok, Word::int(10), Word::int(60)])?;
        assert_eq!(rt.heap.pset_len(r_pset_ok)?, 2); // 100/2=50, 100/5=20

        // PamSeq of length 8 where binary descent (`mid >= 4`) would never visit index 0 (`0`),
        // proving `SLICE_FLAG_KEY_FN_MAY_FAIL` forces linear scan and bubbles `#divByZero`!
        let pam_skip0 = rt.heap.alloc_pam_seq(&[
            Word::int(0),
            Word::int(10),
            Word::int(20),
            Word::int(30),
            Word::int(40),
            Word::int(50),
            Word::int(60),
            Word::int(70),
        ])?;
        let r_pam_fail = jit_fail.call_func(
            FuncId(0),
            &mut rt,
            &[pam_skip0, Word::int(10), Word::int(20)],
        )?;
        assert_eq!(r_pam_fail, Word::atom(div0_id));

        let (m_rng_kf, rc_rng_kf, at_rng_kf) = build_slice_with_key_proj_fn(
            SLICE_FLAG_HAS_KEY_FN | SLICE_FLAG_INCLUSIVE_HI,
            false,
            false,
        )?;
        let alloc_fail_id = at_rng_kf.alloc_failed;
        let jit_rng_kf = compile_zir(&m_rng_kf, &rc_rng_kf, at_rng_kf)?;
        let rng_10 = rt.heap.alloc_range(0, 10, 1, false)?;
        let r_rng_kf =
            jit_rng_kf.call_func(FuncId(0), &mut rt, &[rng_10, Word::int(3), Word::int(6)])?;
        assert_eq!(rt.heap.pam_seq_len(r_rng_kf)?, 4);
        let r_tup_kf =
            jit_rng_kf.call_func(FuncId(0), &mut rt, &[tup_asc, Word::int(20), Word::int(30)])?;
        assert_eq!(rt.heap.pam_seq_len(r_tup_kf)?, 1);
        let pv_asc = rt
            .heap
            .alloc_pvec(&[Word::int(10), Word::int(25), Word::int(45)])?;
        let r_pv_kf =
            jit_rng_kf.call_func(FuncId(0), &mut rt, &[pv_asc, Word::int(20), Word::int(30)])?;
        assert_eq!(rt.heap.pvec_len(r_pv_kf)?, 1);

        // `bsearch_partition` atom bailout on PVec/Range when `MAY_FAIL` is unset, plus
        // `key_in_bounds` open-upper-bound (`hi_opt == None`) in `scan_entries_by_key`:
        let (m_bs_fail, rc_bs_fail, at_bs_fail) =
            build_slice_with_key_proj_fn(SLICE_FLAG_HAS_KEY_FN, false, true)?;
        let bs_div0 = at_bs_fail.div_by_zero;
        let jit_bs_fail = compile_zir(&m_bs_fail, &rc_bs_fail, at_bs_fail)?;
        let pv_zero = rt.heap.alloc_pvec(&[Word::int(0), Word::int(0)])?;
        let rng_zero = rt.heap.alloc_range(0, 3, 1, false)?;
        assert_eq!(
            jit_bs_fail.call_func(FuncId(0), &mut rt, &[pv_zero, Word::int(1), Word::int(10)])?,
            Word::atom(bs_div0)
        );
        assert_eq!(
            jit_bs_fail.call_func(FuncId(0), &mut rt, &[rng_zero, Word::int(1), Word::int(10)])?,
            Word::atom(bs_div0)
        );
        let r_tup_open = jit_asc_rng.call_func(FuncId(0), &mut rt, &[tup_asc, bnd_open])?;
        assert_eq!(rt.heap.pam_seq_len(r_tup_open)?, 2);

        // Tight memory limit triggers `alloc_failed` cleanly without leaking in `alloc_clamped_int_seq`:
        let (m_o1, rc_o1, at_o1) = build_prim_fn(
            "slice_o1_lim",
            PrimOp::SeqSliceByKey,
            &[ZirType::Unknown, ZirType::Int, ZirType::Int],
            &[(
                1,
                ConstVal::Int(Int::from(SLICE_FLAG_INCLUSIVE_HI)),
                ZirType::Int,
            )],
            ZirType::Unknown,
        )?;
        let jit_o1 = compile_zir(&m_o1, &rc_o1, at_o1)?;
        let mut rt_lim = RtContext::with_limits(32, 256);
        let rng_big = rt_lim.heap.alloc_range(0, 10_000, 1, false)?;
        let r_lim = jit_o1.call_func(
            FuncId(0),
            &mut rt_lim,
            &[rng_big, Word::int(0), Word::int(5_000)],
        )?;
        assert_eq!(r_lim, Word::atom(alloc_fail_id));
        rt_lim.heap.dec_rc(rng_big)?;
        assert_eq!(rt_lim.heap.live_objects(), 0);

        // Release all test handles and assert zero heap leaks!
        rt.heap.release(big)?;
        rt.heap.release(rat_o)?;
        for w in [
            empty,
            user_pay,
            only_atoms,
            s_int,
            s_f64,
            s_rat_left,
            s_rat_right,
            rope,
            s_rope,
            pv_empty,
            pv_desc,
            bnd_open,
            bnd_closed,
            rng_empty,
            tup_asc,
            r_pv_emp,
            r_pv_open,
            r_pv_cl,
            r_rng_emp,
            pam_desc,
            r_pam_emp,
            r_pam_open,
            r_pam_cl,
            rng_30,
            r_rng_open_hi,
            pset_zero,
            pset_ok,
            r_pset_ok,
            pam_skip0,
            rng_10,
            r_rng_kf,
            r_tup_kf,
            pv_asc,
            r_pv_kf,
            pv_zero,
            rng_zero,
            r_tup_open,
        ] {
            rt.heap.dec_rc(w)?;
        }
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}
