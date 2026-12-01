//! Standalone tests for `chunkBy` order-certificate synthesis, static
//! sort-pruning discharge (`ElideNoOp` / `ReverseOnly` / `StableSort`), and
//! `sliceByKey` order-requirement checking + verified repair synthesis (`R3-02b2`).

use std::error::Error;

use zed_check::{
    ChunkByGrouping, E_UNPROVED_KEY_ORDER, Monotonicity, OrderDir, OrderKeyId, OrderRelation,
    RangeSliceKind, RangeSlicePlan, SeqOrderFact, SliceByKeyCheck, SliceByKeyDiagCtx,
    SortPruningDecision, SortRequest, check_slice_by_key_requirement, discharge_sort_pruning,
    synthesize_chunk_by_cert,
};
use zed_span::{BytePos, FileId, Span};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn chunk_by_cert_distinguishes_global_unique_vs_contiguous_only() {
    let k_user = OrderKeyId::field_path(&["userId"]);
    let k_ts = OrderKeyId::field_path(&["ts"]);
    let k_bucket = OrderKeyId::from_canonical("div(field:ts,60)");
    let k_neg = OrderKeyId::from_canonical("int_lin(-1*field:ts+0)");
    let k_const = OrderKeyId::from_canonical("int:0");

    // 1. Trivial input -> GlobalUniqueKeys (no hash grouping).
    let c_triv = synthesize_chunk_by_cert(&SeqOrderFact::Trivial, &k_user, None);
    assert!(c_triv.is_global_unique());
    assert_eq!(
        c_triv.grouping,
        ChunkByGrouping::GlobalUniqueKeys {
            chunk_order_dir: None,
            hash_group_elided: true,
        }
    );
    assert_eq!(c_triv.output_order, SeqOrderFact::Trivial);
    assert!(c_triv.verify_digest());

    // 2. Exact key match (Asc or Desc, non-strict) -> GlobalUniqueKeys!
    let ord_user_asc = SeqOrderFact::Ordered(OrderRelation::stable_asc(k_user.clone()));
    let c_match = synthesize_chunk_by_cert(&ord_user_asc, &k_user, None);
    assert!(c_match.is_global_unique());
    assert_eq!(
        c_match.grouping,
        ChunkByGrouping::GlobalUniqueKeys {
            chunk_order_dir: Some(OrderDir::Asc),
            hash_group_elided: true,
        }
    );
    assert_eq!(
        c_match.output_order,
        SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::chunk_key(&k_user)))
    );
    assert!(c_match.verify_digest());

    // 3. Monotone bucket derivation (`ts div 60` on `ts`-ordered input) -> GlobalUniqueKeys!
    let ord_ts_asc = SeqOrderFact::Ordered(OrderRelation::stable_asc(k_ts.clone()));
    let c_bucket = synthesize_chunk_by_cert(
        &ord_ts_asc,
        &k_bucket,
        Some((&k_ts, Monotonicity::WeakIncreasing)),
    );
    assert!(c_bucket.is_global_unique());
    assert_eq!(
        c_bucket.monotonicity_witness,
        Some(Monotonicity::WeakIncreasing)
    );
    assert_eq!(
        c_bucket.grouping,
        ChunkByGrouping::GlobalUniqueKeys {
            chunk_order_dir: Some(OrderDir::Asc),
            hash_group_elided: true,
        }
    );
    assert!(c_bucket.verify_digest());

    // 4. Decreasing monotone derivation flips chunk order direction!
    let c_neg = synthesize_chunk_by_cert(
        &ord_ts_asc,
        &k_neg,
        Some((&k_ts, Monotonicity::StrictDecreasing)),
    );
    assert!(c_neg.is_global_unique());
    assert_eq!(
        c_neg.grouping,
        ChunkByGrouping::GlobalUniqueKeys {
            chunk_order_dir: Some(OrderDir::Desc),
            hash_group_elided: true,
        }
    );
    assert!(c_neg.verify_digest());

    // 5. Constant chunk key on Unknown or Ordered input -> GlobalUniqueKeys!
    let c_const_unk = synthesize_chunk_by_cert(
        &SeqOrderFact::Unknown,
        &k_const,
        Some((&OrderKeyId::identity(), Monotonicity::Constant)),
    );
    assert!(c_const_unk.is_global_unique());
    assert!(c_const_unk.verify_digest());

    let c_const_ord =
        synthesize_chunk_by_cert(&ord_ts_asc, &k_const, Some((&k_ts, Monotonicity::Constant)));
    assert!(c_const_ord.is_global_unique());
    assert!(c_const_ord.verify_digest());

    // 6. Mismatched key or Unknown input -> ContiguousRunsOnly!
    let c_mismatch = synthesize_chunk_by_cert(&ord_ts_asc, &k_user, None);
    assert!(!c_mismatch.is_global_unique());
    assert_eq!(c_mismatch.grouping, ChunkByGrouping::ContiguousRunsOnly);
    assert_eq!(c_mismatch.output_order, SeqOrderFact::Unknown);
    assert!(c_mismatch.verify_digest());

    let c_unk = synthesize_chunk_by_cert(&SeqOrderFact::Unknown, &k_user, None);
    assert!(!c_unk.is_global_unique());
    assert_eq!(c_unk.grouping, ChunkByGrouping::ContiguousRunsOnly);
    assert!(c_unk.verify_digest());
    assert_ne!(c_match.digest, c_unk.digest);
}

#[test]
fn sort_pruning_discharge_enforces_sort_stability_and_monotone_elision() {
    let k = OrderKeyId::field_path(&["score"]);
    let other_k = OrderKeyId::field_path(&["name"]);
    let neg_k = OrderKeyId::from_canonical("int_lin(-1*field:score+0)");
    let div_k = OrderKeyId::from_canonical("div(field:score,10)");
    let neg_div_k = OrderKeyId::from_canonical("div(int_lin(-1*field:score+0),10)");

    // 1. Trivial -> ElideNoOp.
    let p_triv = discharge_sort_pruning(
        &SeqOrderFact::Trivial,
        &SortRequest::stable(k.clone(), OrderDir::Asc),
    );
    assert_eq!(p_triv.decision, SortPruningDecision::ElideNoOp);
    assert_eq!(p_triv.output_order, SeqOrderFact::Trivial);
    assert!(p_triv.verify_digest());

    // 2. Unknown -> StableSort.
    let p_unk = discharge_sort_pruning(
        &SeqOrderFact::Unknown,
        &SortRequest::stable(k.clone(), OrderDir::Asc),
    );
    assert_eq!(p_unk.decision, SortPruningDecision::StableSort);
    assert_eq!(
        p_unk.output_order,
        SeqOrderFact::Ordered(OrderRelation::stable_asc(k.clone()))
    );
    assert!(p_unk.verify_digest());

    // 3. Matching key & same dir (non-strict AND strict) -> ElideNoOp (preserving strictness!).
    let ord_strict_asc = SeqOrderFact::Ordered(OrderRelation::strict_asc(k.clone()));
    let ord_non_strict_asc = SeqOrderFact::Ordered(OrderRelation::stable_asc(k.clone()));
    let p_same_strict = discharge_sort_pruning(
        &ord_strict_asc,
        &SortRequest::stable(k.clone(), OrderDir::Asc),
    );
    assert_eq!(p_same_strict.decision, SortPruningDecision::ElideNoOp);
    assert_eq!(p_same_strict.output_order, ord_strict_asc);
    assert!(p_same_strict.verify_digest());

    let p_same_weak = discharge_sort_pruning(
        &ord_non_strict_asc,
        &SortRequest::stable(k.clone(), OrderDir::Asc),
    );
    assert_eq!(p_same_weak.decision, SortPruningDecision::ElideNoOp);
    assert_eq!(p_same_weak.output_order, ord_non_strict_asc);
    assert!(p_same_weak.verify_digest());

    // 4. Opposite dir + strict -> ReverseOnly!
    let p_rev_strict = discharge_sort_pruning(
        &ord_strict_asc,
        &SortRequest::stable(k.clone(), OrderDir::Desc),
    );
    assert_eq!(p_rev_strict.decision, SortPruningDecision::ReverseOnly);
    assert_eq!(
        p_rev_strict.output_order,
        SeqOrderFact::Ordered(OrderRelation::strict_desc(k.clone()))
    );
    assert!(p_rev_strict.verify_digest());

    // 5. SOUNDNESS CRITICAL: Opposite dir + non-strict + require_stable=true -> MUST be StableSort!
    let p_opp_stable = discharge_sort_pruning(
        &ord_non_strict_asc,
        &SortRequest::stable(k.clone(), OrderDir::Desc),
    );
    assert_eq!(
        p_opp_stable.decision,
        SortPruningDecision::StableSort,
        "reversing non-strict order would break equal-key stability!"
    );
    assert!(p_opp_stable.rationale.contains("equal-key ties"));
    assert!(p_opp_stable.verify_digest());

    // 6. Opposite dir + non-strict + require_stable=false -> ReverseOnly allowed!
    let p_opp_unstable = discharge_sort_pruning(
        &ord_non_strict_asc,
        &SortRequest::stable(k.clone(), OrderDir::Desc).with_require_stable(false),
    );
    assert_eq!(p_opp_unstable.decision, SortPruningDecision::ReverseOnly);
    assert!(p_opp_unstable.verify_digest());

    // 7. Derived monotone keys:
    //    - `sortBy(-score, #desc)` on `Asc(score)` -> already Desc on `-score` -> ElideNoOp!
    let req_neg_desc = SortRequest::stable(neg_k.clone(), OrderDir::Desc)
        .with_derivation(k.clone(), Monotonicity::StrictDecreasing);
    let p_neg_desc = discharge_sort_pruning(&ord_strict_asc, &req_neg_desc);
    assert_eq!(p_neg_desc.decision, SortPruningDecision::ElideNoOp);
    assert_eq!(
        p_neg_desc.monotonicity_witness,
        Some(Monotonicity::StrictDecreasing)
    );
    assert!(p_neg_desc.verify_digest());

    //    - `sortBy(-score, #asc)` on strict `Asc(score)` -> ReverseOnly!
    let req_neg_asc = SortRequest::stable(neg_k, OrderDir::Asc)
        .with_derivation(k.clone(), Monotonicity::StrictDecreasing);
    assert_eq!(
        discharge_sort_pruning(&ord_strict_asc, &req_neg_asc).decision,
        SortPruningDecision::ReverseOnly
    );

    //    - `sortBy(score div 10, #asc)` on `Asc(score)` -> WeakIncreasing -> ElideNoOp!
    let req_div_asc = SortRequest::stable(div_k, OrderDir::Asc)
        .with_derivation(k.clone(), Monotonicity::WeakIncreasing);
    assert_eq!(
        discharge_sort_pruning(&ord_strict_asc, &req_div_asc).decision,
        SortPruningDecision::ElideNoOp
    );

    //    - `sortBy(-(score div 10), #asc)` on strict `Asc(score)` -> WeakDecreasing loses strictness -> StableSort!
    let req_neg_div_asc = SortRequest::stable(neg_div_k, OrderDir::Asc)
        .with_derivation(k.clone(), Monotonicity::WeakDecreasing);
    assert_eq!(
        discharge_sort_pruning(&ord_strict_asc, &req_neg_div_asc).decision,
        SortPruningDecision::StableSort
    );

    //    - Constant sort key on Unknown -> ElideNoOp!
    let req_const = SortRequest::stable(OrderKeyId::from_canonical("int:0"), OrderDir::Asc)
        .with_derivation(OrderKeyId::identity(), Monotonicity::Constant);
    assert_eq!(
        discharge_sort_pruning(&SeqOrderFact::Unknown, &req_const).decision,
        SortPruningDecision::ElideNoOp
    );

    //    - Mismatched key -> StableSort!
    assert_eq!(
        discharge_sort_pruning(
            &ord_strict_asc,
            &SortRequest::stable(other_k, OrderDir::Asc)
        )
        .decision,
        SortPruningDecision::StableSort
    );
}

#[test]
fn slice_by_key_requirement_and_verified_repairs() -> TestRes {
    let src = "f(xs: [int]) = xs.sliceByKey(10..=20);\n";
    let recv_start = src.find("xs.sliceByKey").unwrap_or(0) as u32;
    let recv_span = Span::new(FileId(0), BytePos(recv_start), BytePos(recv_start + 2));
    let call_end = src.find(';').unwrap_or(src.len()) as u32;
    let call_span = Span::new(FileId(0), BytePos(recv_start), BytePos(call_end));

    // 1. Unknown input -> Rejected with E_UNPROVED_KEY_ORDER + 2 verified repairs.
    let ctx = SliceByKeyDiagCtx {
        call_span,
        receiver_span: recv_span,
        source: Some(src),
        explicit_key_text: None,
        offer_positional_slice_hint: true,
    };
    let check = check_slice_by_key_requirement(&SeqOrderFact::Unknown, None, false, ctx);
    let SliceByKeyCheck::Rejected { plan, diag } = check else {
        return Err("expected Rejected for Unknown input".into());
    };
    assert!(!plan.order_proven);
    assert!(plan.verify_digest());
    assert_eq!(diag.code.as_str(), E_UNPROVED_KEY_ORDER);
    assert_eq!(diag.repairs.len(), 2);

    let patched_sort = diag.repairs[0].apply(src, FileId(0))?;
    assert!(patched_sort.contains("xs.sortBy(x -> x).sliceByKey(10..=20)"));
    let patched_pos = diag.repairs[1].apply(src, FileId(0))?;
    assert!(patched_pos.contains("xs.slice(10..=20)"));

    // 2. Proven ordered input -> Proven with KeyOrdered kind and verified digest.
    let ord = SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()));
    let ok = check_slice_by_key_requirement(&ord, Some(&OrderKeyId::identity()), false, ctx);
    let SliceByKeyCheck::Proven(ok_plan) = ok else {
        return Err("expected Proven for matching key order".into());
    };
    assert!(ok_plan.order_proven);
    assert!(ok_plan.verify_digest());
    assert_eq!(
        ok_plan.kind,
        RangeSliceKind::KeyOrdered {
            key_id: OrderKeyId::identity(),
            dir: Some(OrderDir::Asc),
        }
    );

    // 3. Trivial input -> Proven vacuously.
    let triv_ok = check_slice_by_key_requirement(&SeqOrderFact::Trivial, None, true, ctx);
    assert!(matches!(triv_ok, SliceByKeyCheck::Proven(p) if p.order_proven && p.verify_digest()));

    // 4. Positional plan helper & synthetic span skips unverified repair edits.
    let pos_plan = RangeSlicePlan::positional(&ord, true, "singleton slice");
    assert!(pos_plan.order_proven);
    assert_eq!(pos_plan.output_order, SeqOrderFact::Trivial);
    assert!(pos_plan.verify_digest());

    let synth_ctx = SliceByKeyDiagCtx {
        call_span: Span::synthetic(),
        receiver_span: Span::synthetic(),
        source: Some(src),
        explicit_key_text: Some("x -> x.ts"),
        offer_positional_slice_hint: false,
    };
    let rej_synth = check_slice_by_key_requirement(
        &ord,
        Some(&OrderKeyId::field_path(&["ts"])),
        false,
        synth_ctx,
    );
    let SliceByKeyCheck::Rejected { diag: sd, .. } = rej_synth else {
        return Err("expected Rejected on mismatched key".into());
    };
    assert!(sd.repairs.is_empty());
    Ok(())
}
