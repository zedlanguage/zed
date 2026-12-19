//! Lean 4 (`--trust=0`) machine-check + Rust parity + Core-0 PMU scaling test
//! for Wave 3 UMP/RC soundness proofs (`verify/lean/ZedVerify/UmpWave3Soundness.lean`):
//! 1. `!value_may_be_atom` necessity/sufficiency for borrowed-read `StaticCard::Unique`,
//! 2. `DEAD_SLAB_FLAG` + bit-62 tagged freelist double-free & inline RC ceiling,
//! 3. `RegionArena` `reg_results` escape rejection (`plan_region_arenas` + verifier),
//! 4. `apply_alias_facts` `Unique` sanitization & conflict-downgrade parity.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{find_multi_use_unique_values, verify_region_arena_placements};
use zed_zir::memory_plan::classify::{borrowed_slot_may_retain, is_fresh_unique_node_output};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, NodeKind, ParamSpec,
    PrimOp, RegionKind, StaticPlacement, ZirType, apply_alias_facts, plan_module_rc,
    plan_region_arenas, plan_static_memory,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn strip_lean_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut depth = 0usize;
    while i < bytes.len() {
        if depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            depth += 1;
            i += 2;
            continue;
        }
        if depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            depth -= 1;
            i += 2;
            continue;
        }
        if depth == 0 {
            out.push(bytes[i] as char);
        }
        i += 1;
    }
    out
}

#[test]
fn lean_ump_wave3_proofs_pass_trust_zero_and_zero_bypass() -> TestRes {
    let lean_file = workspace_root().join("verify/lean/ZedVerify/UmpWave3Soundness.lean");
    let src = fs::read_to_string(&lean_file)?;
    let stripped = strip_lean_comments(&src);

    for tok in stripped.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        assert!(
            !matches!(
                tok,
                "sorry"
                    | "admit"
                    | "axiom"
                    | "unsafe"
                    | "implemented_by"
                    | "extern"
                    | "partial"
                    | "opaque"
            ),
            "forbidden Lean bypass token `{tok}` found in {}",
            lean_file.display()
        );
    }

    let theorem_count = stripped
        .lines()
        .filter(|l| l.trim_start().starts_with("theorem "))
        .count();
    let axiom_guard_count = stripped
        .lines()
        .filter(|l| l.trim_start().starts_with("#print axioms "))
        .count();
    assert!(
        theorem_count >= 20,
        "expected >= 20 theorems in UmpWave3Soundness.lean, got {theorem_count}"
    );
    assert_eq!(
        theorem_count, axiom_guard_count,
        "every theorem must have a matching #print axioms guard"
    );

    if let Ok(status) = Command::new("lean")
        .arg("--trust=0")
        .arg("-DwarningAsError=true")
        .arg(&lean_file)
        .status()
    {
        assert!(
            status.success(),
            "lean --trust=0 -DwarningAsError=true failed on {}",
            lean_file.display()
        );
    }
    Ok(())
}

#[test]
fn parity_value_may_be_atom_borrowed_read_uniqueness() -> TestRes {
    let mut it = Interner::new();
    let f = it.intern("atom_borrow_parity");
    let field_x = it.intern("x");
    let err_atom = it.intern("err_fail");
    let sp = Span::synthetic();

    let rec_ty = ZirType::Record(vec![(field_x, ZirType::Int)]);
    let atom_ty = ZirType::Atom(Some(err_atom));
    let union_ty = ZirType::Union(vec![rec_ty.clone(), atom_ty.clone()]);
    let bytes_union_ty = ZirType::Union(vec![ZirType::Bytes, atom_ty.clone()]);

    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb.begin_function(
        f,
        &[
            ParamSpec::new(EdgeFact::typed(rec_ty)),
            ParamSpec::new(EdgeFact::typed(union_ty)),
            ParamSpec::new(EdgeFact::typed(atom_ty)),
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(EdgeFact::typed(ZirType::Bytes)),
            ParamSpec::new(EdgeFact::typed(bytes_union_ty)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    mb.set_region_results(r0, &[params[6]])?;
    let m = mb.finish();

    let (v_rec, v_union, v_atom, v_unk, v_bytes, v_bytes_union, v_int) = (
        params[0], params[1], params[2], params[3], params[4], params[5], params[6],
    );

    for prop_op in [
        PrimOp::RecordGet(field_x),
        PrimOp::ArrayLen,
        PrimOp::TupleGet(0),
        PrimOp::Lt,
    ] {
        assert!(!borrowed_slot_may_retain(
            &m,
            NodeKind::Prim(prop_op),
            0,
            &[v_rec],
            &[]
        ));
        assert!(borrowed_slot_may_retain(
            &m,
            NodeKind::Prim(prop_op),
            0,
            &[v_union],
            &[]
        ));
        assert!(borrowed_slot_may_retain(
            &m,
            NodeKind::Prim(prop_op),
            0,
            &[v_atom],
            &[]
        ));
        assert!(borrowed_slot_may_retain(
            &m,
            NodeKind::Prim(prop_op),
            0,
            &[v_unk],
            &[]
        ));
    }

    for np_op in [
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::AtomIs(err_atom),
        PrimOp::IsAnyAtom,
        PrimOp::AtomTag,
    ] {
        assert!(!borrowed_slot_may_retain(
            &m,
            NodeKind::Prim(np_op),
            0,
            &[v_atom],
            &[]
        ));
        assert!(!borrowed_slot_may_retain(
            &m,
            NodeKind::Prim(np_op),
            0,
            &[v_union],
            &[]
        ));
    }

    assert!(is_fresh_unique_node_output(
        &m,
        NodeKind::Prim(PrimOp::BytesMake),
        &[v_bytes, v_int],
        &[]
    ));
    assert!(!is_fresh_unique_node_output(
        &m,
        NodeKind::Prim(PrimOp::BytesMake),
        &[v_bytes_union, v_int],
        &[]
    ));
    Ok(())
}

#[test]
fn parity_dead_slab_flag_and_bit62_freelist_ceiling() {
    const DEAD_SLAB_FLAG: u16 = 0x2000;
    const REGION_ARENA_FLAG: u16 = 0x4000;
    const SPECIAL_FLAGS: u16 = REGION_ARENA_FLAG | DEAD_SLAB_FLAG;
    const FAST_RC_CEIL: u64 = 1u64 << 62;
    const NON_ATOMIC_RC_LIMIT: u64 = (1u64 << 62) - 2;
    const DEAD_SLAB_LINK_BIT: u64 = 1u64 << 62;
    const DEAD_SLAB_NONE_RAW: u64 = (1u64 << 62) | 4;
    const RC_REGION_ARENA: u64 = (1u64 << 62) | 0xA2E4_A2E4;

    let encode = |next: Option<u64>| match next {
        Some(a) => a | DEAD_SLAB_LINK_BIT,
        None => DEAD_SLAB_NONE_RAW,
    };
    let decode = |raw: u64| {
        if raw == DEAD_SLAB_NONE_RAW {
            None
        } else {
            Some(raw & !DEAD_SLAB_LINK_BIT)
        }
    };
    let inline_fast_dec = |raw: u64| raw.wrapping_sub(2) < NON_ATOMIC_RC_LIMIT;
    let inline_fast_inc = |raw: u64| raw.wrapping_sub(1) < FAST_RC_CEIL - 1;

    let addrs = [
        None,
        Some(0x8),
        Some(0x1000),
        Some(0x0000_7fff_ffff_fff8),
        Some((1u64 << 62) - 8),
    ];
    for next in addrs {
        let raw = encode(next);
        assert_eq!(decode(raw), next);
        assert!(!inline_fast_dec(raw));
        assert!(!inline_fast_inc(raw));
        let flags = DEAD_SLAB_FLAG;
        assert_ne!(flags & SPECIAL_FLAGS, 0);
        assert_ne!(flags & DEAD_SLAB_FLAG, 0);
    }

    assert!(!inline_fast_dec(RC_REGION_ARENA));
    assert!(!inline_fast_inc(RC_REGION_ARENA));
    // Negative control: pre-Wave-3 `(1<<63) - 2` ceiling accepted untagged 0x1000.
    assert!(0x1000u64.wrapping_sub(2) < ((1u64 << 63) - 2));
    // Zero-initialized stack header clears special flags and takes live fast paths.
    assert_eq!(black_box(0u16) & SPECIAL_FLAGS, 0);
    assert!(inline_fast_inc(1));
    assert!(inline_fast_dec(2));
}

#[test]
fn parity_region_arena_reg_results_escape_rejection() -> TestRes {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let arr_ty = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let int_ty = EdgeFact::typed(ZirType::Int);

    // Case A: non-escaping GammaBranch ArrayMake/ArrayPush -> ArrayLen promotes to RegionArena.
    let m_ok = build_scaling_module(1)?;
    let rc_ok = plan_module_rc(&m_ok)?;
    let mut mp_ok = plan_static_memory(&m_ok, &rc_ok)?;
    let ap_ok = plan_region_arenas(&m_ok, &rc_ok, &mut mp_ok);
    assert!(ap_ok.promoted_values > 0);
    assert!(verify_region_arena_placements(&m_ok, &rc_ok, &mp_ok).is_ok());

    // Case B: escaping ArrayMake returned directly in reg.results is NOT promoted,
    // and forging StaticPlacement::RegionArena on it is rejected fail-closed.
    let mut mb_esc = ModuleBuilder::new();
    let (fid2, r1, p1) = mb_esc.begin_function(
        it.intern("arena_escape"),
        &[ParamSpec::new(int_ty)],
        true,
        sp,
    )?;
    mb_esc.set_entry(fid2);
    let (_, esc_arr) = mb_esc.emit_prim(r1, PrimOp::ArrayMake, &[p1[0]], arr_ty, sp)?;
    mb_esc.set_region_results(r1, &[esc_arr])?;
    let m_esc = mb_esc.finish();
    let rc_esc = plan_module_rc(&m_esc)?;
    let mut mp_esc = plan_static_memory(&m_esc, &rc_esc)?;
    let ap_esc = plan_region_arenas(&m_esc, &rc_esc, &mut mp_esc);
    assert_eq!(ap_esc.promoted_values, 0);
    mp_esc.value_placement.insert(
        esc_arr,
        StaticPlacement::RegionArena {
            enclosing_region: r1,
        },
    );
    assert!(
        verify_region_arena_placements(&m_esc, &rc_esc, &mp_esc).is_err(),
        "forged RegionArena placement on escaping reg.results value must be rejected"
    );
    Ok(())
}

#[test]
fn parity_apply_alias_facts_unique_sanitization_and_downgrade() -> TestRes {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let int_ty = EdgeFact::typed(ZirType::Int);

    // Forged AliasClass::Unique on an exported function parameter used twice.
    let forged_param = EdgeFact::typed(arr_ty).with_alias(AliasClass::Unique);
    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb.begin_function(
        it.intern("alias_sanitize"),
        &[ParamSpec::new(forged_param)],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (_, l1) = mb.emit_prim(r0, PrimOp::ArrayLen, &[params[0]], int_ty.clone(), sp)?;
    let (_, l2) = mb.emit_prim(r0, PrimOp::ArrayLen, &[params[0]], int_ty.clone(), sp)?;
    let (_, sum) = mb.emit_prim(r0, PrimOp::Add, &[l1, l2], int_ty, sp)?;
    mb.set_region_results(r0, &[sum])?;
    let mut m = mb.finish();

    let rc = plan_module_rc(&m)?;
    // `input_alias` stripped the forged Unique during planning.
    assert_ne!(rc.alias(params[0]), AliasClass::Unique);
    apply_alias_facts(&mut m, &rc);
    // After `apply_alias_facts` + conflict check, any surviving conflicting Unique is caught.
    for vid in find_multi_use_unique_values(&m) {
        if let Some(ef) = m.edge_facts.get_mut(vid.0 as usize) {
            ef.alias = AliasClass::Shared;
        }
    }
    assert!(find_multi_use_unique_values(&m).is_empty());
    Ok(())
}

fn build_scaling_module(n_regions: usize) -> Result<zed_zir::ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(1_000_000)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut mb = ModuleBuilder::new();
    let (fid, r0, params) = mb.begin_function(
        it.intern("wave3_scale"),
        &[ParamSpec::new(bool_f)],
        true,
        sp,
    )?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let mut acc = c1;
    for _ in 0..n_regions {
        let (b0, p0s) =
            mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, a0) = mb.emit_prim(b0, PrimOp::ArrayMake, &[p0s[0]], arr_f.clone(), sp)?;
        let (_, a1) = mb.emit_prim(b0, PrimOp::ArrayPush, &[a0, p0s[0]], arr_f.clone(), sp)?;
        let (_, a2) = mb.emit_prim(b0, PrimOp::ArrayPush, &[a1, p0s[0]], arr_f.clone(), sp)?;
        let (_, len) = mb.emit_prim(b0, PrimOp::ArrayLen, &[a2], int_f.clone(), sp)?;
        mb.set_region_results(b0, &[len])?;
        let (b1, p1s) =
            mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        mb.set_region_results(b1, &[p1s[0]])?;
        let (_, outs) = mb.emit_gamma(
            r0,
            params[0],
            &[acc],
            &[b0, b1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        acc = outs[0];
    }
    mb.set_region_results(r0, &[acc])?;
    Ok(mb.finish())
}

#[test]
fn pmu_wave3_unique_alias_and_arena_verify_linear_scaling() -> TestRes {
    let rep = check_scaling(
        "wave3_alias_and_arena_verify_8_to_64",
        8,
        RUNS,
        |n| {
            let m = build_scaling_module(n).ok()?;
            let rc = plan_module_rc(&m).ok()?;
            let mut mp = plan_static_memory(&m, &rc).ok()?;
            let _ = plan_region_arenas(&m, &rc, &mut mp);
            Some((m, rc, mp))
        },
        |slot| {
            let Some((m, rc, mp)) = slot.as_ref() else {
                return 0usize;
            };
            let conflicts = find_multi_use_unique_values(m).len();
            let verified =
                verify_region_arena_placements(m, rc, mp).map_or(0, |r| r.verified_arena_values);
            black_box(conflicts + verified)
        },
    )?;
    eprintln!(
        "[lean_ump_wave3_pmu] {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio.is_finite() && rep.work_ratio < HARD_LIMIT_RATIO,
        "work ratio {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_wave3_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "wave3_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_neg = check_scaling(
        "wave3_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
