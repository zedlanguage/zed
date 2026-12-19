//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), Rust-vs-Selfhost lockstep
//! oracle parity, and Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) +
//! fail-closed negative controls for `zed/selfhost/rt/patch_seq/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{
    DEFAULT_STACK_LIMIT, EditOp, EditRank, FoldSlot, FunctionPatchOverlay, KeyedEdit, OrderTag,
    OwnedWord, PATCH_ATOM_EXISTS, PATCH_ATOM_MISSING, PATCH_ATOM_OUT_OF_BOUNDS, PatchAtoms,
    PatchValue, RtContext, Seq, SortStrategy, SplicePosSummary, UpdateFn, compute_splice_shifts,
    decide_sort_strategy, fold_ranked_edits,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy)]
struct AddDelta(i64);
impl UpdateFn<i64> for AddDelta {
    fn apply_update(&self, current: &i64) -> PatchValue<i64> {
        PatchValue::Ok(current + self.0)
    }
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_selfhost_rt_patch_seq_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn strip_imports(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_import = false;
    for line in src.lines() {
        let t = line.trim();
        if in_import {
            if t.ends_with(';') {
                in_import = false;
            }
            continue;
        }
        if t.starts_with("import ") {
            in_import = !t.ends_with(';');
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn load_patch_seq_bundle(mods: &str, driver: &str) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/rt/patch_seq");
    let mut combined = String::new();
    for m in mods.split_whitespace() {
        let p = root.join(format!("{m}.zed"));
        combined.push_str(&strip_imports(&fs::read_to_string(p)?));
        combined.push('\n');
    }
    combined.push_str(driver);
    Ok(combined)
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [want, want, want, want]
    );

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[selfhost_rt_patch_seq_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[selfhost_rt_patch_seq_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    let work_exp = if max_work <= 2.0 {
        WorkExpectation::Sublinear {
            max_ratio: max_work,
        }
    } else {
        assert!(
            rep.work_ratio <= max_work,
            "work ratio {:.2}x > {max_work:.2}x: {rep:?}",
            rep.work_ratio
        );
        WorkExpectation::Linear { min_ratio: 4.0 }
    };
    assert!(rep.assert_work(work_exp).is_ok(), "work gate: {rep:?}");
    assert!(rep.assert_bytes(bytes).is_ok(), "bytes gate: {rep:?}");
    if matches!(bytes, BytesExpectation::MustAllocate)
        && let Some(r) = rep.bytes_ratio
    {
        assert!(r <= max_bytes, "bytes ratio {r:.2}x > {max_bytes:.2}x");
    }
}

#[test]
fn test_selfhost_rt_seq_4way_and_oracle_parity() -> TestRes {
    let rust_seq = Seq::<i64, zed_rt::SizeOnly>::from_iter_with_trusted_order_budgeted(
        vec![50i64, 10, 40, 20, 30, 20],
        OrderTag::Unordered,
        &mut None,
    )?;
    let rev_vec: Vec<i64> = rust_seq.sort_asc()?.reverse()?.iter().copied().collect();
    assert_eq!(rev_vec, vec![50, 40, 30, 20, 20, 10]);
    assert_eq!(
        decide_sort_strategy(OrderTag::Descending, OrderTag::Ascending, 6),
        SortStrategy::ReverseStableRuns
    );
    let oracle_sum: i64 = rev_vec.iter().sum();
    let oracle_checksum = oracle_sum * 100 + (rev_vec[0] - rev_vec[5]) + rev_vec.len() as i64;

    let driver = r#"
main() -> int {
  match seq_from_array(seq_arena_new(), [50, 10, 40, 20, 30, 20]) {
    #seqErr(_) -> -1,
    (a1, s0) -> match seq_sort_asc(a1, s0) {
      #seqErr(_) -> -2,
      (a2, s1, _strat) -> match seq_reverse(a2, s1) {
        #seqErr(_) -> -3,
        (a3, s2) -> {
          arr = seq_to_array(a3, s2);
          sm = seq_summary(a3, s2);
          first = arr[0] else #outOfBounds -> 0;
          last = arr[5] else #outOfBounds -> 0;
          ln = seq_len(a3, s2);
          strat_ok = decide_sort_strategy(#descending, #ascending, 6) == #reverseStableRuns;
          a4 = seq_drop(a3, s2);
          if strat_ok && a4.live == 0 then sm.sum * 100 + (first - last) + ln else -4
        },
      },
    },
  }
}
"#;
    let src = load_patch_seq_bundle(
        "seq_order seq_tree seq_core seq_iter seq_slice seq_range seq_bounds seq_ops seq_rev seq_sort seq_chunk",
        driver,
    )?;
    audit_4way_and_stripped_elf("seq_full_pipeline", &src, &format!("int:{oracle_checksum}"))
}

#[test]
fn test_selfhost_rt_patch_4way_and_oracle_parity() -> TestRes {
    let atoms = PatchAtoms::default();
    let mut ranked = [
        (EditRank(2), EditOp::Set(42i64)),
        (EditRank(0), EditOp::Insert(10i64)),
        (EditRank(1), EditOp::Update(AddDelta(5))),
    ];
    ranked.sort_by_key(|(r, _)| *r);
    let edit_refs: Vec<&EditOp<i64, AddDelta>> = ranked.iter().map(|(_, op)| op).collect();
    let folded_val = match fold_ranked_edits(FoldSlot::Absent, &edit_refs, atoms) {
        FoldSlot::Present(v) => v,
        _ => return Err("expected FoldSlot::Present(42)".into()),
    };
    let (new_len, shifts) = compute_splice_shifts(
        4,
        &[
            SplicePosSummary {
                old_pos: 1,
                insert_count: 2,
                deleted: false,
            },
            SplicePosSummary {
                old_pos: 3,
                insert_count: 0,
                deleted: true,
            },
        ],
    );
    assert!(!shifts.is_empty());
    let shift_after_entry = (new_len as i64) - 4;
    let ov = FunctionPatchOverlay::<i64, i64, AddDelta>::new(atoms).patch(&[
        KeyedEdit {
            key: 2,
            rank: EditRank(0),
            op: EditOp::Update(AddDelta(5)),
        },
        KeyedEdit {
            key: 3,
            rank: EditRank(0),
            op: EditOp::Set(99),
        },
    ])?;
    let ov2 = match ov.eval_at(&2, |k| Some(PatchValue::Ok(k * 10))) {
        Some(PatchValue::Ok(v)) => v,
        _ => return Err("expected ov(2) = 25".into()),
    };
    let mut base_called = false;
    let ov3 = match ov.eval_at(&3, |_| {
        base_called = true;
        None
    }) {
        Some(PatchValue::Ok(v)) => v,
        _ => return Err("expected ov(3) = 99".into()),
    };
    assert!(!base_called, "eager override must never call base");
    let oracle_out = folded_val * 1000
        + ov2 * 10
        + ov3
        + shift_after_entry
        + (PATCH_ATOM_EXISTS as i64)
        + (PATCH_ATOM_MISSING as i64)
        + (PATCH_ATOM_OUT_OF_BOUNDS as i64);

    let driver_fold = r#"
local oracle_base(k: int) -> PatchValue = #val(v: k * 10);

main() -> int {
  atoms = patch_atoms_canonical();
  r1 = fold_ranked_edits(#none, [
    RankedEdit(rank: 2, op: #update(val: 42)),
    RankedEdit(rank: 0, op: #insert(val: 10)),
    RankedEdit(rank: 1, op: #modify(delta: 5)),
  ], atoms);
  fval = match r1 { #present(val:) -> val, _ -> -1000 };
  shifts = compute_splice_shifts([
    SplicePosSummary(pos: 1, gap_inserts: 2, entry_deleted: false),
    SplicePosSummary(pos: 3, gap_inserts: 0, entry_deleted: true),
  ]);
  sh_after = (shifts[1] else #outOfBounds -> SpliceShiftEntry(pos: 0, shift_before_entry: 0, shift_after_entry: 0)).shift_after_entry;
  ov_sum = match fn_overlay_patch(fn_overlay_new(), [
    KeyedEdit(key: 2, rank: 0, op: #modify(delta: 5)),
    KeyedEdit(key: 3, rank: 0, op: #put(val: 99)),
  ], atoms) {
    #patchErr(_) -> -1000,
    ov -> {
      v2 = match fn_overlay_eval_at(ov, 2, oracle_base, atoms) { #val(v:) -> v, _ -> -1000 };
      v3 = match fn_overlay_eval_at(ov, 3, oracle_base, atoms) { #val(v:) -> v, _ -> -1000 };
      v2 * 10 + v3
    },
  };
  fval * 1000 + ov_sum + sh_after + atoms.exists + atoms.missing + atoms.out_of_bounds
}
"#;
    let src_fold = load_patch_seq_bundle(
        "seq_order seq_tree seq_core seq_slice patch_core order_key patch_map_tree patch_map patch_fn",
        driver_fold,
    )?;
    audit_4way_and_stripped_elf(
        "patch_fold_overlay",
        &src_fold,
        &format!("int:{oracle_out}"),
    )?;

    let driver_origin = r#"
main() -> int {
  atoms = patch_atoms_canonical();
  s0 = origin_seq_from_entries([(10, 100), (20, 200), (30, 300)]);
  match origin_seq_splice(
    s0,
    [OriginSpliceOp(rank: 1, edit_rank: 0, is_gap_insert: true, new_origin: 15, op: #insert(val: 150))],
    atoms,
  ) {
    #patchErr(_) -> -1,
    (s1, _sh) -> if origin_seq_len(s1) == 4 && origin_seq_rank_of_origin(s1, 15) == 1 && origin_seq_verify_wb_invariants(s1) then 1 else -2,
  }
}
"#;
    let src_origin = load_patch_seq_bundle(
        "patch_core order_key patch_map_tree patch_map patch_origin_plan patch_origin_tree patch_origin_seq patch_origin_apply",
        driver_origin,
    )?;
    audit_4way_and_stripped_elf("patch_origin_seq", &src_origin, "int:1")
}

#[test]
fn test_selfhost_rt_patch_seq_pmu_scaling_and_negative_controls() -> TestRes {
    let driver = r#"
bench_seq_build_and_rev(n: int) -> int {
  arr = loop {
    initial .out: [int] = [];
    initial i = 0;
    while i < n;
    out' = out.push(i * 3 + 1);
    i' = i + 1;
  }.out;
  match seq_from_array(seq_arena_new(), arr) {
    #seqErr(_) -> -1,
    (a1, s0) -> match seq_reverse(a1, s0) {
      #seqErr(_) -> -2,
      (a2, s1) -> {
        sm = seq_summary(a2, s1);
        a3 = seq_drop(a2, s1);
        if a3.live == 0 then sm.sum else -3
      },
    },
  }
}
main() -> int = bench_seq_build_and_rev(16);
"#;
    let src = load_patch_seq_bundle(
        "seq_order seq_tree seq_core seq_iter seq_slice seq_rev",
        driver,
    )?;
    let unit = compile_source_with_mode(
        "pmu_patch_seq_jit",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual module")?;
    let fn_sym = unit
        .interner
        .get("bench_seq_build_and_rev")
        .ok_or("missing bench_seq_build_and_rev")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_seq = check_scaling_fresh(
        "selfhost_rt_seq_build_rev_64_to_512",
        64,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let ok = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(ok);
                keep(&ok);
            }
        },
    )?;
    assert_scaling(
        &rep_seq,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    let rep_zero = check_scaling(
        "selfhost_rt_order_tag_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                let tag = if (n + i) & 1 == 0 {
                    OrderTag::Ascending
                } else {
                    OrderTag::Descending
                };
                if decide_sort_strategy(tag, tag.reversed(), 64) == SortStrategy::ReverseStableRuns
                {
                    acc = acc.wrapping_add(1);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    let quad = check_scaling(
        "selfhost_rt_patch_seq_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));

    let alloc_trap = check_scaling_allocating(
        "selfhost_rt_patch_seq_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_trap.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let sub_trap = check_scaling(
        "selfhost_rt_patch_seq_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        sub_trap.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
