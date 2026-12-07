//! Non-vacuous audit regression tests for `BF-6b-CG-CLI`:
//! - `A6-02`: `Owned` parameter retain-rollback on later argument validation failure (`jit.rs:342-346`),
//! - `R3-01`: data-atom `PrefixScan` (`allow_atom_acc = true`) across canonical-tree & linear
//!   inclusive/exclusive scans over all 5 fixed sites in `rt_join_scan.rs`,
//! - `S6-20`: dismantled-aggregate self-tail-call with `DropResidual` (`tail_lower.rs:321`),
//! - `C6-15`: unboxed `ValRepr::UnboxedI64` and single-`i64` CLIF return signature for pure
//!   self-tail-recursive scalar callees (`proof_taint.rs:56-57`).

use std::error::Error;

use zed_codegen::{
    AtomTable, CodegenError, JitConfig, JitModule, OptLevel, ValRepr, analyze_module_opts,
    dump_module_clif,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, OwnershipMode,
    ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn a6_02_owned_param_retain_rolls_back_when_later_arg_fails_validation() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let sp = Span::synthetic();
        let str_f = EdgeFact::typed(ZirType::Str);

        let mut b = ModuleBuilder::new();
        let (fid, rid, pv) = b.begin_function(
            interner.intern("consume_str_and_check_int"),
            &[
                ParamSpec::new(str_f.clone()),
                ParamSpec::new(bounded_i64(0, 10)),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid);
        // Storing `pv[0]` into a returned heap tuple forces `OwnershipMode::Owned`.
        let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Int]));
        let (_, tup) = b.emit_prim(rid, PrimOp::TupleMake, &[pv[0], pv[1]], tup_f, sp)?;
        b.set_region_results(rid, &[tup])?;

        let m = b.finish();
        validate_module(&m)?;
        let rc = plan_module_rc(&m)?;
        let modes = rc.func_params(fid);
        assert_eq!(
            modes[0],
            OwnershipMode::Owned,
            "pv[0] MUST be Owned so jit.rs:342-346 retain-rollback is genuinely exercised"
        );

        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms,
            },
        )?;
        let mut rt = RtContext::default();
        let s = rt.heap.alloc_rope_str("owned-rollback-test")?;
        assert_eq!(rt.heap.live_objects(), 1);
        assert_eq!(
            rt.heap
                .header(s)?
                .refcount
                .load(std::sync::atomic::Ordering::Relaxed),
            1
        );

        // Out-of-domain int on arg 1 must fail validation AND roll back arg 0's retain.
        let err_dom = jit.call_func(fid, &mut rt, &[s, Word::int(99)]);
        assert!(
            matches!(err_dom, Err(CodegenError::Runtime(_))),
            "expected domain validation Runtime error, got {err_dom:?}"
        );
        assert_eq!(
            rt.heap
                .header(s)?
                .refcount
                .load(std::sync::atomic::Ordering::Relaxed),
            1,
            "retain on Owned pv[0] must roll back on arg 1 domain failure"
        );

        // Wrong tag (bool) on arg 1 must likewise roll back arg 0's retain.
        let err_ty = jit.call_func(fid, &mut rt, &[s, Word::bool(true)]);
        assert!(
            matches!(err_ty, Err(CodegenError::Runtime(_))),
            "expected type validation Runtime error, got {err_ty:?}"
        );
        assert_eq!(
            rt.heap
                .header(s)?
                .refcount
                .load(std::sync::atomic::Ordering::Relaxed),
            1,
            "retain on Owned pv[0] must roll back on arg 1 type failure"
        );

        // Positive control: valid args succeed and return `(s, 5)`.
        let ok = jit.call_func(fid, &mut rt, &[s, Word::int(5)])?;
        assert_eq!(
            rt.heap.rope_to_string(rt.heap.tuple_get(ok, 0)?)?,
            "owned-rollback-test"
        );
        assert_eq!(rt.heap.tuple_get(ok, 1)?, Word::int(5));
        rt.heap.dec_rc(ok)?;
        rt.heap.dec_rc(s)?;
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

/// Maps 4 data atoms `#a=0, #b=1, #c=2, #d=3` via a non-trivial associative-friendly
/// lookup `(l, r) -> (l + 2*r + 1) mod 4`, returning an atom distinct from both
/// inputs for almost every pair so short-circuiting any atom check immediately
/// produces a wrong atom or early scalar exit.
fn build_atom_prefix_scan_module(
    interner: &mut Interner,
    tags: [SymId; 4],
) -> Result<(zed_zir::ZirModule, zed_zir::ModuleRcPlan, zed_zir::FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();

    // Helper: decode atom `#a..#d` -> int `0..3` (else 99).
    let emit_decode = |b: &mut ModuleBuilder,
                       rid: zed_zir::RegionId,
                       v: zed_zir::ValueId|
     -> Result<zed_zir::ValueId, Box<dyn Error>> {
        let mut chain = Vec::new();
        let mut cur = rid;
        for (idx, &sym) in tags.iter().enumerate() {
            let (_, is_s) = b.emit_prim(cur, PrimOp::AtomIs(sym), &[v], bool_f.clone(), sp)?;
            let (th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, cv) =
                b.emit_const(th, ConstVal::Int(Int::from(idx as i64)), unk.clone(), sp)?;
            b.set_region_results(th, &[cv])?;
            let (el, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            chain.push((cur, is_s, el, th));
            cur = el;
        }
        let (_, def) = b.emit_const(cur, ConstVal::Int(Int::from(99)), unk.clone(), sp)?;
        b.set_region_results(cur, &[def])?;
        let mut res = def;
        while let Some((ow, pred, el, th)) = chain.pop() {
            b.set_region_results(el, &[res])?;
            res = b
                .emit_gamma(ow, pred, &[], &[el, th], std::slice::from_ref(&unk), sp)?
                .1[0];
        }
        Ok(res)
    };

    // Helper: encode int `0..3` -> atom `#a..#d`.
    let emit_encode = |b: &mut ModuleBuilder,
                       rid: zed_zir::RegionId,
                       v: zed_zir::ValueId|
     -> Result<zed_zir::ValueId, Box<dyn Error>> {
        let mut chain = Vec::new();
        let mut cur = rid;
        for (idx, &sym) in tags[..3].iter().enumerate() {
            let (_, k) =
                b.emit_const(cur, ConstVal::Int(Int::from(idx as i64)), unk.clone(), sp)?;
            let (_, eq) = b.emit_prim(cur, PrimOp::Eq, &[v, k], bool_f.clone(), sp)?;
            let (th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, av) = b.emit_const(th, ConstVal::Atom(sym), unk.clone(), sp)?;
            b.set_region_results(th, &[av])?;
            let (el, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            chain.push((cur, eq, el, th));
            cur = el;
        }
        let (_, d3) = b.emit_const(cur, ConstVal::Atom(tags[3]), unk.clone(), sp)?;
        b.set_region_results(cur, &[d3])?;
        let mut res = d3;
        while let Some((ow, pred, el, th)) = chain.pop() {
            b.set_region_results(el, &[res])?;
            res = b
                .emit_gamma(ow, pred, &[], &[el, th], std::slice::from_ref(&unk), sp)?
                .1[0];
        }
        Ok(res)
    };

    // Lambda `(lhs, rhs) -> encode((decode(lhs) + 2*decode(rhs) + 1) mod 4)`
    let (lam_rid, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    let dl = emit_decode(&mut b, lam_rid, lp[0])?;
    let dr = emit_decode(&mut b, lam_rid, lp[1])?;
    let (_, c1) = b.emit_const(lam_rid, ConstVal::Int(Int::from(1)), unk.clone(), sp)?;
    let (_, c2) = b.emit_const(lam_rid, ConstVal::Int(Int::from(2)), unk.clone(), sp)?;
    let (_, c4) = b.emit_const(lam_rid, ConstVal::Int(Int::from(4)), unk.clone(), sp)?;
    let (_, r2) = b.emit_prim(lam_rid, PrimOp::Mul, &[dr, c2], unk.clone(), sp)?;
    let (_, s1) = b.emit_prim(lam_rid, PrimOp::Add, &[dl, r2], unk.clone(), sp)?;
    let (_, s2) = b.emit_prim(lam_rid, PrimOp::Add, &[s1, c1], unk.clone(), sp)?;
    let (_, code) = b.emit_prim(lam_rid, PrimOp::Mod, &[s2, c4], unk.clone(), sp)?;
    let out_atom = emit_encode(&mut b, lam_rid, code)?;
    b.set_region_results(lam_rid, &[out_atom])?;

    // Main `(coll, flags, init) -> PrefixScan(coll, flags, lam, init)` (and 3-arg variant via flags)
    let (fid, root, pm) = b.begin_function(
        interner.intern("run_atom_scan"),
        &[
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
            ParamSpec::new(unk.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, clo) = b.emit_lambda(root, lam_rid, 2, 1, &[], unk.clone(), sp)?;
    let (_, res) = b.emit_prim(
        root,
        PrimOp::PrefixScan,
        &[pm[0], pm[1], clo, pm[2]],
        unk,
        sp,
    )?;
    b.set_region_results(root, &[res])?;

    let m = b.finish();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, fid))
}

fn ref_combine(l: usize, r: usize) -> usize {
    (l + 2 * r + 1) % 4
}

fn ref_canonical_tree(elems: &[usize], init: Option<usize>, exclusive: bool) -> Vec<usize> {
    let mut blocks: Vec<(u32, usize)> = Vec::new();
    let mut out = Vec::with_capacity(elems.len());
    let finish = |blocks: &[(u32, usize)]| -> usize {
        let mut it = blocks.iter().rev().map(|&(_, v)| v);
        let mut acc = it.next().unwrap_or(0);
        for left in it {
            acc = ref_combine(left, acc);
        }
        if let Some(iv) = init {
            ref_combine(iv, acc)
        } else {
            acc
        }
    };
    let push_block = |blocks: &mut Vec<(u32, usize)>, elem: usize| {
        let mut cur = elem;
        let mut h = 0u32;
        while let Some((_, left)) = blocks.pop_if(|(th, _)| *th == h) {
            cur = ref_combine(left, cur);
            h += 1;
        }
        blocks.push((h, cur));
    };
    for (idx, &e) in elems.iter().enumerate() {
        if exclusive {
            let cur = if idx == 0 {
                init.unwrap_or(0)
            } else {
                finish(&blocks)
            };
            out.push(cur);
            if idx + 1 < elems.len() {
                push_block(&mut blocks, e);
            }
        } else {
            push_block(&mut blocks, e);
            out.push(finish(&blocks));
        }
    }
    out
}

fn ref_linear(elems: &[usize], init: Option<usize>, exclusive: bool) -> Vec<usize> {
    let mut acc = init;
    let mut out = Vec::with_capacity(elems.len());
    for &e in elems {
        if exclusive {
            let cur = acc.unwrap_or(0);
            out.push(cur);
            acc = Some(ref_combine(cur, e));
        } else {
            let next = match acc {
                None => e,
                Some(prev) => ref_combine(prev, e),
            };
            out.push(next);
            acc = Some(next);
        }
    }
    out
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn r3_01_data_atom_prefix_scans_cover_all_five_sites_in_tree_and_linear_modes() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let tags = [
            interner.intern("da"),
            interner.intern("db"),
            interner.intern("dc"),
            interner.intern("dd"),
        ];
        let atoms = AtomTable::from_interner(&mut interner);
        let (m, rc, fid) = build_atom_prefix_scan_module(&mut interner, tags)?;
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms,
            },
        )?;

        let mut rt = RtContext::default();
        // 6 elements exercise height-0, height-1, and height-2 merges in `push_tree_block`
        // AND multi-block right-to-left folds in `finish_tree_prefix_word`.
        let input_idx = [0usize, 1, 2, 3, 1, 0];
        let input_words: Vec<Word> = input_idx.iter().map(|&i| Word::atom(tags[i].0)).collect();
        let seq = rt.heap.alloc_pam_seq(&input_words)?;
        let init_word = Word::atom(tags[2].0); // `#dc`

        const ALLOW_ATOM: i64 = 1024;
        const HAS_INIT: i64 = 16;
        const CANON_TREE: i64 = 1 << 2;
        const EXCLUSIVE: i64 = 1;

        for (label, flags, expected_idx) in [
            (
                "canonical_tree_inclusive_with_init",
                CANON_TREE | HAS_INIT | ALLOW_ATOM,
                ref_canonical_tree(&input_idx, Some(2), false),
            ),
            (
                "canonical_tree_inclusive_no_init",
                CANON_TREE | ALLOW_ATOM,
                ref_canonical_tree(&input_idx, None, false),
            ),
            (
                "canonical_tree_exclusive_with_init",
                EXCLUSIVE | CANON_TREE | HAS_INIT | ALLOW_ATOM,
                ref_canonical_tree(&input_idx, Some(2), true),
            ),
            (
                "linear_inclusive_with_init",
                HAS_INIT | ALLOW_ATOM,
                ref_linear(&input_idx, Some(2), false),
            ),
            (
                "linear_inclusive_no_init",
                ALLOW_ATOM,
                ref_linear(&input_idx, None, false),
            ),
            (
                "linear_exclusive_with_init",
                EXCLUSIVE | HAS_INIT | ALLOW_ATOM,
                ref_linear(&input_idx, Some(2), true),
            ),
        ] {
            let out = jit.call_func(fid, &mut rt, &[seq, Word::int(flags), init_word])?;
            let got = rt.heap.pam_seq_to_vec(out)?;
            let want: Vec<Word> = expected_idx
                .iter()
                .map(|&i| Word::atom(tags[i].0))
                .collect();
            assert_eq!(got, want, "data-atom scan mismatch for {label}");
            rt.heap.dec_rc(out)?;
        }

        // Negative control: when `allow_atom_acc = false`, atom elements MUST bubble as scalar failure.
        for flags in [
            CANON_TREE,
            EXCLUSIVE | CANON_TREE | HAS_INIT,
            0,
            EXCLUSIVE | HAS_INIT,
        ] {
            let bubbled = jit.call_func(fid, &mut rt, &[seq, Word::int(flags), Word::int(0)])?;
            assert_eq!(
                bubbled,
                Word::atom(tags[0].0),
                "expected failure-atom bubbling when allow_atom_acc=false (flags={flags})"
            );
        }

        rt.heap.dec_rc(seq)?;
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn s6_20_tail_call_with_drop_residual_transfers_ownership_cleanly() -> TestRes {
    // Self-tail-recursive function with dismantled local tuple (`DropResidual`) executes
    // cleanly under tight `stack_limit = 32` with `live_objects() == 0`.
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let int_f = bounded_i64(0, 100_000);
    let str_f = EdgeFact::typed(ZirType::Str);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Int]));
    let mut b_tr = ModuleBuilder::new();
    let (fid, root, ps) = b_tr.begin_function(
        interner.intern("tail_dismantle"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        sp,
    )?;
    b_tr.set_entry(fid);
    let (_, z) = b_tr.emit_const(root, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, one) = b_tr.emit_const(root, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, done) = b_tr.emit_prim(
        root,
        PrimOp::Le,
        &[ps[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (br_rec, _) = b_tr.create_region(RegionKind::GammaBranch, &[])?;
    let (_, local_tup) = b_tr.emit_prim(br_rec, PrimOp::TupleMake, &[ps[1], ps[0]], tup_f, sp)?;
    let (_, taken_s) =
        b_tr.emit_prim(br_rec, PrimOp::TupleGet(0), &[local_tup], str_f.clone(), sp)?;
    let (_, next_n) = b_tr.emit_prim(br_rec, PrimOp::Sub, &[ps[0], one], int_f, sp)?;
    let (_, tail) = b_tr.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[next_n, taken_s],
        std::slice::from_ref(&str_f),
        sp,
    )?;
    b_tr.set_region_results(br_rec, &[tail[0]])?;

    let (br_base, _) = b_tr.create_region(RegionKind::GammaBranch, &[])?;
    b_tr.set_region_results(br_base, &[ps[1]])?;
    let (_, g) = b_tr.emit_gamma(root, done, &[], &[br_rec, br_base], &[str_f], sp)?;
    b_tr.set_region_results(root, &[g[0]])?;

    let m_tr = b_tr.finish();
    validate_module(&m_tr)?;
    let rc_tr = plan_module_rc(&m_tr)?;
    assert!(
        rc_tr.drop_residual_count() >= 1,
        "expected DropResidual on dismantled local tuple before self-tail-call"
    );
    let jit = JitModule::compile(
        &m_tr,
        &rc_tr,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    assert_eq!(jit.opt_stats().tail_calls_lowered, 1);

    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut rt = RtContext::new(32);
        let init_s = rt.heap.alloc_rope_str("keep")?;
        let out = jit.call_func(fid, &mut rt, &[Word::int(500), init_s])?;
        assert_eq!(rt.heap.rope_to_string(out)?, "keep");
        rt.heap.dec_rc(out)?;
        rt.heap.dec_rc(init_s)?;
        assert_eq!(rt.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn c6_15_pure_self_tail_scalar_callee_uses_unboxed_i64_repr_and_single_i64_clif_sig() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();

    // Pure self-tail-recursive scalar callee `sum_tail(n, acc) -> i64`.
    let (f_sum, r_sum, ps) = b.begin_function(
        interner.intern("sum_tail"),
        &[
            ParamSpec::new(bounded_i64(0, 10_000)),
            ParamSpec::new(bounded_i64(0, 100_000_000)),
        ],
        false,
        sp,
    )?;
    let (_, z) = b.emit_const(r_sum, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, one) = b.emit_const(r_sum, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, done) = b.emit_prim(r_sum, PrimOp::Le, &[ps[0], z], bool_f, sp)?;
    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, n1) = b.emit_prim(
        br_rec,
        PrimOp::Sub,
        &[ps[0], one],
        bounded_i64(-1, 10_000),
        sp,
    )?;
    let (_, a1) = b.emit_prim(
        br_rec,
        PrimOp::Add,
        &[ps[1], ps[0]],
        bounded_i64(0, 100_000_000),
        sp,
    )?;
    let (_, tc) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(f_sum),
        &[n1, a1],
        &[bounded_i64(0, 100_000_000)],
        sp,
    )?;
    b.set_region_results(br_rec, &[tc[0]])?;
    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[ps[1]])?;
    let (_, g) = b.emit_gamma(
        r_sum,
        done,
        &[],
        &[br_rec, br_base],
        &[bounded_i64(0, 100_000_000)],
        sp,
    )?;
    b.set_region_results(r_sum, &[g[0]])?;

    // Caller `driver(k) -> sum_tail(k, 0) + 1` (keeps `call_res[0]` as an intermediate
    // value distinct from `driver`'s own guarded return slot so `call_res[0]` stays unboxed i64!).
    let (f_drv, r_drv, pd) = b.begin_function(
        interner.intern("driver"),
        &[ParamSpec::new(bounded_i64(0, 10_000))],
        true,
        sp,
    )?;
    b.set_entry(f_drv);
    let (_, d0) = b.emit_const(r_drv, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, d1) = b.emit_const(r_drv, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, call_res) = b.emit_apply(
        r_drv,
        ApplyTarget::Direct(f_sum),
        &[pd[0], d0],
        &[bounded_i64(0, 100_000_000)],
        sp,
    )?;
    let (_, drv_out) = b.emit_prim(
        r_drv,
        PrimOp::Add,
        &[call_res[0], d1],
        bounded_i64(1, 100_000_001),
        sp,
    )?;
    b.set_region_results(r_drv, &[drv_out])?;

    let m = b.finish();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);

    // Reverting `proof_taint.rs:56-57` marks `sum_tail` as needing a stack guard,
    // which taints both `g[0]` and `call_res[0]` as `ValRepr::BoxedWord`!
    assert_eq!(
        opt.val_reprs.get(g[0]),
        Some(&ValRepr::UnboxedI64),
        "pure self-tail scalar callee return must be ValRepr::UnboxedI64"
    );
    assert_eq!(
        opt.val_reprs.get(call_res[0]),
        Some(&ValRepr::UnboxedI64),
        "caller receiving pure self-tail scalar callee must be ValRepr::UnboxedI64"
    );

    let clif = dump_module_clif(&m, &rc, atoms, OptLevel::Speed, true)?;
    let sum_hdr = format!("; zed_fn_{} clif=", f_sum.0);
    let sum_start = clif
        .find(&sum_hdr)
        .ok_or("missing internal zed_fn_0 header in CLIF dump")?;
    let sum_block = &clif[sum_start..];
    let sum_end = sum_block[sum_hdr.len()..]
        .find("\n; zed_fn_")
        .map_or(sum_block.len(), |off| sum_hdr.len() + off);
    let sum_clif = &sum_block[..sum_end];
    let sum_sig_line = sum_clif
        .lines()
        .find(|l| l.starts_with("function "))
        .ok_or("missing Cranelift `function` signature line for zed_fn_0")?;
    assert!(
        sum_sig_line.contains("-> i64 ") && !sum_sig_line.contains("-> i64, i64"),
        "pure self-tail scalar callee must have single-i64 return signature, got:\n{sum_sig_line}"
    );
    assert!(
        !sum_clif.contains("zed_rt_stack_enter"),
        "pure self-tail scalar callee must not emit stack_enter:\n{sum_clif}"
    );

    // Execute end-to-end verifying exact scalar result and zero heap allocations.
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut rt = RtContext::new(32);
        assert_eq!(
            jit.call_func(f_drv, &mut rt, &[Word::int(100)])?,
            Word::int(5051)
        );
        assert_eq!(rt.heap.live_objects(), 0);
    }
    Ok(())
}
