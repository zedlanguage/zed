//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! facet and reduction operations (`design/04-04 §2`):
//! 1. `FacetRegistry` registration + content-addressed `ReductionId` ordering (`<= 9.0x`, `MustAllocate`).
//! 2. `FacetSet` attachment + curried function-result forwarding + `without` (`<= 9.0x`, `MustAllocate`).
//! 3. Steady-state registry & `FacetSet` lookup (`<= 9.0x`, `ExpectZero` `0 -> 0 B`).
//! 4. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{AttachmentResolution, apply_without_checked, attach_checked};
use zed_span::Span;
use zed_types::{
    FacetArg, FacetAttachment, FacetDef, FacetDefInput, FacetId, FacetKind, FacetOrigin,
    FacetRegistry, FacetSet, FacetTarget, FiniteLattice, PrintedForm, ReductionDef,
    ReductionDefInput, TransferClass, TypeArena, TypeChangeKind,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn build_chain_facet(idx: usize, removable: bool) -> Result<FacetDef, Box<dyn Error>> {
    let lat = FiniteLattice::chain(vec!["lo".to_owned(), "hi".to_owned()])?;
    let def = FacetDef::new(FacetDefInput {
        name: format!("user_facet_{idx}"),
        kind: FacetKind::Hint,
        transfer_class: TransferClass::EvidenceHint,
        lattice: lat,
        has_holds: false,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE.union(FacetTarget::TYPE),
        type_change: TypeChangeKind::Identity,
        removable,
        repeatable: false,
    })?;
    Ok(def)
}

#[test]
fn r6_facet_core_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `FacetRegistry` registration + content-addressed reduction ordering (256 -> 2,048).
    let reg_rep = check_scaling_fresh(
        "r6_facet_registry_register_and_order_256_to_2048",
        256,
        3,
        |n| {
            let reg = FacetRegistry::with_prelude();
            let defs: Vec<FacetDef> = (0..n)
                .filter_map(|i| build_chain_facet(i, true).ok())
                .collect();
            let reds: Vec<ReductionDef> = (0..n)
                .filter_map(|i| {
                    let of = defs[i].id;
                    let from = defs[(i + 1) % n].id;
                    ReductionDef::new(ReductionDefInput {
                        name: format!("red_{i}"),
                        of,
                        from,
                        of_len: 2,
                        from_len: 2,
                        table: vec![0, 0, 0, 1],
                    })
                    .ok()
                })
                .collect();
            (reg, defs, reds)
        },
        |(mut reg, defs, reds)| {
            for def in defs {
                let _ = reg.register_facet(def);
            }
            for red in reds {
                let _ = reg.register_reduction(red);
            }
            let mut count = 0usize;
            for r in reg.ordered_reductions() {
                count = count.wrapping_add(usize::from(r.of_len));
            }
            black_box((reg, count))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        reg_rep.name,
        reg_rep.metric,
        reg_rep.work_ratio,
        reg_rep.work_small,
        reg_rep.work_large,
        reg_rep.bytes_ratio,
        reg_rep.bytes_small,
        reg_rep.bytes_large
    );
    assert_linear(&reg_rep, BytesExpectation::MustAllocate)?;

    // 2. `FacetSet` attachment + curried function-result forwarding + `without` (256 -> 2,048).
    let set_rep = check_scaling(
        "r6_facet_set_attach_forward_without_256_to_2048",
        256,
        3,
        |n| {
            let mut reg = FacetRegistry::with_prelude();
            let mut ids = Vec::with_capacity(n);
            for i in 0..n {
                if let Ok(def) = build_chain_facet(i, true)
                    && let Ok(id) = reg.register_facet(def)
                {
                    ids.push(id);
                }
            }
            let mut arena = TypeArena::new();
            let f1 = arena.func([arena.int_ty], arena.f64_ty);
            let f2 = arena.func([arena.int_ty], f1);
            (reg, arena, f2, ids)
        },
        |(reg, arena, curried_fn, ids)| {
            let mut set = FacetSet::new();
            let span = Span::synthetic();
            let mut forwarded = 0usize;
            for (idx, &fid) in ids.iter().enumerate() {
                let arg = FacetArg::LatticeElem(0);
                if let Ok((AttachmentResolution::ForwardedToResult { curried_depth, .. }, _)) =
                    attach_checked(
                        reg,
                        arena,
                        &mut set,
                        FacetAttachment {
                            facet_id: fid,
                            arg: arg.clone(),
                            origin: FacetOrigin::Written,
                            site: Some(idx as u32),
                        },
                        FacetTarget::FUNCTION,
                        Some(*curried_fn),
                        span,
                    )
                {
                    forwarded += curried_depth;
                }
            }
            for &fid in ids {
                let _ = apply_without_checked(
                    reg,
                    &mut set,
                    fid,
                    &FacetArg::LatticeElem(0),
                    false,
                    span,
                );
            }
            black_box((set, forwarded))
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        set_rep.name,
        set_rep.metric,
        set_rep.work_ratio,
        set_rep.work_small,
        set_rep.work_large,
        set_rep.bytes_ratio,
        set_rep.bytes_small,
        set_rep.bytes_large
    );
    assert_linear(&set_rep, BytesExpectation::MustAllocate)?;

    // 3. Steady-state lookup (`ExpectZero` `0 -> 0 B`, 1,024 -> 8,192).
    let lookup_rep = check_scaling(
        "r6_facet_steady_state_lookup_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| {
            let mut reg = FacetRegistry::with_prelude();
            let mut set = FacetSet::new();
            let mut keys: Vec<(FacetId, String)> = Vec::with_capacity(n);
            for i in 0..n {
                let name = format!("user_facet_{i}");
                if let Ok(def) = build_chain_facet(i, false)
                    && let Ok(id) = reg.register_facet(def)
                {
                    let _ = set.attach(
                        &reg,
                        FacetAttachment {
                            facet_id: id,
                            arg: FacetArg::LatticeElem(0),
                            origin: FacetOrigin::Written,
                            site: None,
                        },
                        None,
                    );
                    keys.push((id, name));
                }
            }
            (reg, set, keys)
        },
        |(reg, set, keys)| {
            let mut acc = 0usize;
            for (fid, name) in keys {
                if let Some(def) = reg.get_by_id(*fid) {
                    acc = acc.wrapping_add(def.lattice.len());
                }
                if let Some(def) = reg.get_by_name(name) {
                    acc = acc.wrapping_add(usize::from(def.lattice.top()));
                }
                if let Some(att) = set.get(*fid)
                    && let FacetArg::LatticeElem(e) = att.arg
                {
                    acc = acc.wrapping_add(usize::from(e));
                }
                if let Some(lf) = reg.lookup_lang_fact("export") {
                    acc = acc.wrapping_add(usize::from(lf.repeatable));
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        lookup_rep.name,
        lookup_rep.metric,
        lookup_rep.work_ratio,
        lookup_rep.work_small,
        lookup_rep.work_large,
        lookup_rep.bytes_ratio,
        lookup_rep.bytes_small,
        lookup_rep.bytes_large
    );
    assert_linear(&lookup_rep, BytesExpectation::ExpectZero)?;

    // 4a. Negative control: quadratic O(N^2) loop MUST be rejected by `check_scaling`.
    let quad_res = check_scaling(
        "r6_facet_neg_control_quadratic",
        128,
        2,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    sum = sum.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(sum)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[scaling] quadratic negative control rejected at {ratio:.2}x");
        }
        Ok(rep) => {
            return Err(format!(
                "quadratic negative control unexpectedly passed at {:.2}x",
                rep.work_ratio
            )
            .into());
        }
        Err(other) => return Err(other.into()),
    }

    // 4b. Negative control: allocating inside an `ExpectZero` check MUST be rejected.
    let alloc_rep = check_scaling(
        "r6_facet_neg_control_expect_zero_alloc",
        128,
        2,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v)
        },
    )?;
    if alloc_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok() {
        return Err("ExpectZero negative control unexpectedly passed with allocations".into());
    }
    Ok(())
}
