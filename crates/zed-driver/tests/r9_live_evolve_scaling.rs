//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for unified live binary evolution
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles `zed/tooling/live_evolve.zed` once via Cranelift JIT outside measured closures,
//! uses `check_scaling_fresh` + `Drop` leak checks (`live_objects() == 0`, zero interior mutability), and proves:
//! 1. `O(1)` single-function live swap + LSP/REPL status sync (`128 -> 1,024`, `<= 1.5x`, `MustAllocate`);
//! 2. `O(1)` zero-alloc slot/alpha lookup (`1,088 -> 8,704`, `<= 1.5x`, `0 -> 0 B` `ExpectZero`);
//! 3. Linear `1x -> 8x` multi-wave interface-cone + Perceus reconciliation + 4-mode batch (`64 -> 512`,
//!    `<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`);
//! 4. All 3 negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::live_patch::{
    ChangeCheckpoint, CodeTier, Epoch, FieldTypeTag, FnPatchSpec, FnSlotId, HandleId,
    IrreversibleEffectPolicy, LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError,
    LiveStackSnapshot, LocalBinding, OsrTargetSpec, PatchRequest, PortReplayEntry,
    PreservedIdempotentWrites, RecoveryTier, RetainedHandleEntry, ValId, compute_body_alpha_hash,
    compute_sig_hash,
};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
use zed_hash::Digest;
use zed_rt::{OwnedWord, PortCaps, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
type BenchRes = Result<(), Box<dyn Error>>;
static EMPTY_CAPS: BTreeMap<FnSlotId, Digest> = BTreeMap::new();
static EMPTY_HD: BTreeMap<HandleId, Digest> = BTreeMap::new();
static EMPTY_OSR: BTreeMap<FnSlotId, OsrTargetSpec> = BTreeMap::new();
static EMPTY_IDEM: PreservedIdempotentWrites = BTreeMap::new();

struct Harness {
    jit: JitModule,
    fns: [FuncId; 5],
}
struct OwnedCoord {
    ctx: RtContext,
    coord: Option<OwnedWord>,
}
impl Drop for OwnedCoord {
    fn drop(&mut self) {
        if let Some(w) = self.coord.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "OwnedCoord leaked RtHeap");
    }
}

struct PatchFixture {
    cap: LivePatchCap,
    eng: LivePatchEngine,
    rt: RtContext,
    stack: LiveStackSnapshot,
    edits: Vec<(FnSlotId, FnPatchSpec)>,
    replay: Vec<PortReplayEntry>,
    zed: OwnedCoord,
    arg0: OwnedWord,
    arg1: OwnedWord,
    n: usize,
}

impl Drop for PatchFixture {
    fn drop(&mut self) {
        let res = self
            .eng
            .shutdown_and_verify_zero_leaks(&mut self.rt.heap, &mut self.stack);
        assert!(res.is_ok(), "PatchFixture leaked: {res:?}");
        assert_eq!(self.eng.code.retired_page_count(), 0);
    }
}

fn compile_harness() -> Result<Harness, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut src = fs::read_to_string(root.join("zed/tooling/live_evolve.zed"))?;
    src.push_str(
        "b_build(n: int) -> LevCoord = lev_build_coord(n, lev_cap_eval() + lev_cap_live_patch(), 2);\n\
         b_swap(c: LevCoord, sid: int, na: int) -> int = lev_bench_swap_sync_o1(c, sid, na);\n\
         b_lookup(c: LevCoord, sid: int, a: int, s: int) -> int = lev_bench_lookup_zero_alloc_o1(c, sid, a, s);\n\
         b_linear(c: LevCoord) -> int = lev_bench_multiwave_linear(c);\n\
         b_neg(c: LevCoord) -> int = lev_bench_linear_scan_neg(c);\n\
         main() -> int = 0;\n",
    );
    let mut unit = compile_source("r9_live_evolve_scaling", &src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let mut fns = [FuncId(0); 5];
    for (slot, name) in fns
        .iter_mut()
        .zip(["b_build", "b_swap", "b_lookup", "b_linear", "b_neg"])
    {
        let sym = unit.interner.get(name).ok_or("missing sym")?;
        *slot = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| f.name == sym)
            .map(|(id, _)| id)
            .ok_or("missing fn")?;
    }
    let (m, rc) = (res.residual_module.clone(), res.residual_rc_plan.clone());
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(&mut unit.interner),
    };
    Ok(Harness {
        jit: JitModule::compile(&m, &rc, cfg)?,
        fns,
    })
}

fn fn_spec(name: &str, sig: &str, body: &[u8], callees: Vec<FnSlotId>) -> FnPatchSpec {
    let caps = PortCaps::deny_all();
    let alpha = compute_body_alpha_hash(body);
    FnPatchSpec {
        name: name.to_owned(),
        sig_hash: compute_sig_hash(sig, false, false, &caps),
        alpha_hash: alpha,
        verified_zir_digest: alpha,
        tier: CodeTier::NativeCodePage,
        required_caps: caps,
        reads_external: false,
        writes_external: false,
        code_bytes: 128,
        callees,
    }
}

fn mk_req<'a>(
    cap: &'a LivePatchCap,
    edits: &'a [(FnSlotId, FnPatchSpec)],
    replay_log: &'a [PortReplayEntry],
) -> PatchRequest<'a> {
    PatchRequest {
        cap,
        edits,
        removed_slots: &[],
        schema_migrations: &[],
        new_capture_layouts: &EMPTY_CAPS,
        new_handle_descriptors: &EMPTY_HD,
        osr_targets: &EMPTY_OSR,
        preserved_idempotent_writes: &EMPTY_IDEM,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log,
        wind_forward: Some(&|_, entries| Ok(entries.len())),
        osr_init: None,
        speculative_groups: &[],
    }
}

fn build_coord(h: &Harness, n: i64) -> OwnedCoord {
    let mut ctx = RtContext::default();
    let w = h
        .jit
        .call_func_owned(h.fns[0], &mut ctx, &[&OwnedWord::int(n)]);
    assert!(w.is_ok(), "b_build({n}) failed: {w:?}");
    OwnedCoord { ctx, coord: w.ok() }
}

fn call_i64(jit: &JitModule, func: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let before = ctx.heap.live_objects();
    let out = jit.call_func_owned(func, ctx, args).ok();
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    assert!(val > 0 && ctx.heap.live_objects() == before);
    val
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[r9_live_evolve_scaling] {}: work={:.2}x ({}->{}) bytes={:?}",
        r.name, r.work_ratio, r.work_small, r.work_large, r.bytes_ratio
    );
}

fn rope(rt: &mut RtContext, s: &str) -> OwnedWord {
    rt.heap
        .alloc_rope_str_owned(s)
        .unwrap_or_else(|_| OwnedWord::int(0))
}

fn build_fixture(h: &Harness, n: usize, linear: bool) -> PatchFixture {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let mut rt = RtContext::default();
    let mut stack = LiveStackSnapshot::default();
    let arg_d = compute_body_alpha_hash(b"arg");
    let mut slots = Vec::with_capacity(n);
    let mut prev = None;
    for i in 0..n {
        let cs = if linear && i > 0 {
            vec![slots[i - 1]]
        } else {
            vec![]
        };
        let spec = fn_spec(
            &format!("f_{i}"),
            "int->int",
            format!("b_{i}").as_bytes(),
            cs,
        );
        let (sig, alpha) = (spec.sig_hash, spec.alpha_hash);
        let slot = eng.code.live_add_fn(&cap, spec).unwrap_or(FnSlotId(0));
        slots.push(slot);
        let w = rope(&mut rt, &format!("v_{i}"));
        let vid = eng
            .values
            .insert_memo_cell(&rt.heap, slot, alpha, arg_d, w)
            .unwrap_or(ValId(0));
        if linear {
            if let Some(up) = prev {
                assert!(eng.values.add_cell_dependency(up, vid));
            }
            prev = Some(vid);
            let ep = eng.code.get(slot).map_or(Epoch(0), |s| s.epoch);
            let lb = LocalBinding {
                ty: FieldTypeTag::Str,
                slice_hash: alpha,
                value: rope(&mut rt, &format!("l_{i}")),
            };
            stack.frames.push(LiveFrame {
                fn_slot: slot,
                fn_alpha_hash: alpha,
                pinned_epoch: ep,
                zir_pc: 2,
                region_skeleton_hash: alpha,
                prefix_effects_hash: arg_d,
                entry_args: Vec::new(),
                live_locals: BTreeMap::from([("v".to_owned(), lb)]),
                must_consume_handles: BTreeSet::new(),
                has_committed_external_write: false,
                committed_external_writes: Vec::new(),
                has_uncommitted_txn: false,
                port_log_cursor: 0,
                wave_epoch: 1,
                active_closures: BTreeSet::new(),
                incompatible_schemas: BTreeSet::new(),
            });
        } else {
            let _ = eng.values.insert_closure(slot, sig, arg_d, vec![]);
            eng.values.insert_handle(RetainedHandleEntry {
                handle_id: HandleId(i as u64),
                owner_slot: slot,
                descriptor_digest: arg_d,
                diffable: true,
                active: true,
            });
        }
    }
    stack.port_log_cursor = usize::from(linear);
    let sig = if linear { "int->str" } else { "int->int" };
    let zed = build_coord(h, n as i64);
    let replay = if linear {
        vec![PortReplayEntry {
            port_key: "stdin".to_owned(),
            recorded_value: 7,
        }]
    } else {
        vec![]
    };
    PatchFixture {
        cap,
        eng,
        rt,
        stack,
        edits: vec![(slots[0], fn_spec("f_0", sig, b"b_0_v2", vec![]))],
        replay,
        zed,
        arg0: OwnedWord::int(if linear { n as i64 } else { 0 }),
        arg1: OwnedWord::int(7777),
        n,
    }
}

fn build_lookup_eng(n: usize) -> (LivePatchEngine, FnSlotId, Digest, Digest) {
    let cap = LivePatchCap::new(PortCaps::stdio(), true);
    let mut eng = LivePatchEngine::new();
    let mut target = FnSlotId(0);
    for i in 0..n {
        let b = format!("qb_{i}");
        let s = eng
            .code
            .live_add_fn(&cap, fn_spec(&b, "int->int", b.as_bytes(), vec![]))
            .unwrap_or(FnSlotId(0));
        if i == n / 2 {
            target = s;
        }
    }
    let (sh, ah) = eng
        .code
        .get(target)
        .map_or((Digest::ZERO, Digest::ZERO), |x| (x.sig_hash, x.alpha_hash));
    (eng, target, sh, ah)
}

#[test]
fn r9_live_evolve_pmu_scaling_and_negative_controls() -> BenchRes {
    let h = compile_harness()?;

    // 1. O(1) single-function live swap + LSP/REPL status sync (`128 -> 1,024`).
    let swap_rep = check_scaling_fresh(
        "r9_live_evolve_o1_swap_and_status_sync_128_to_1024",
        128,
        6,
        |n| build_fixture(&h, n, false),
        |mut f| {
            let req = mk_req(&f.cap, &f.edits, &[]);
            let res = f.eng.apply_patch_transaction(
                &mut f.rt.heap,
                &mut f.stack,
                &req,
                &|_, s| Some(s.alpha_hash),
                &|_, _, hp| {
                    hp.alloc_rope_str_owned("upd")
                        .map_err(|e| LivePatchError::HeapError(e.to_string()))
                },
            );
            let r_sc = res.map_or(0, |r| {
                assert!(
                    r.checkpoint == ChangeCheckpoint::BodyOnlyCutoff
                        && r.recompiled_count == 1
                        && r.values_reused_o1 == f.n - 1
                );
                r.recompiled_count as i64
            });
            let z_sc = f.zed.coord.as_ref().map_or(0, |c| {
                call_i64(&h.jit, h.fns[1], &mut f.zed.ctx, &[c, &f.arg0, &f.arg1])
            });
            assert!(r_sc > 0 && z_sc > 0);
            (black_box(r_sc + z_sc), f)
        },
    )?;
    log_rep(&swap_rep);
    swap_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    swap_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(swap_rep.bytes_ratio.is_some_and(|r| r <= 1.5));

    // 2. O(1) zero-alloc slot/alpha lookup (`1,088 -> 8,704`, `0 -> 0 B` `ExpectZero`).
    let (mut sm, mut lg) = (build_coord(&h, 1088), build_coord(&h, 8704));
    let (es, ss, shs, ahs) = build_lookup_eng(1088);
    let (el, sl, shl, ahl) = build_lookup_eng(8704);
    let lookup_rep = check_scaling(
        "r9_live_evolve_o1_zero_alloc_slot_alpha_lookup_1088_to_8704",
        1088,
        8,
        |n| {
            let sid = (n / 2) as i64;
            (
                n > 1088,
                OwnedWord::int(sid),
                OwnedWord::int(2000 + sid),
                OwnedWord::int(1000 + sid),
            )
        },
        |(is_l, sid, a, s)| {
            let (eng, rs, sh, ah) = if *is_l {
                (&el, sl, shl, ahl)
            } else {
                (&es, ss, shs, ahs)
            };
            let r_hit = i64::from(eng.barrier.poll_safepoint_o1())
                + eng
                    .code
                    .get(rs)
                    .map_or(0, |x| i64::from(x.sig_hash == sh && x.alpha_hash == ah));
            let p = if *is_l { &mut lg } else { &mut sm };
            let z_hit = p.coord.as_ref().map_or(0, |c| {
                call_i64(&h.jit, h.fns[2], &mut p.ctx, &[c, sid, a, s])
            });
            black_box(r_hit + z_hit)
        },
    )?;
    log_rep(&lookup_rep);
    lookup_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    lookup_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. Linear `1x -> 8x` multi-wave interface-cone + Perceus reconciliation + 4-mode batch (`64 -> 512`).
    let lin_rep = check_scaling_fresh(
        "r9_live_evolve_linear_multiwave_cone_reconcile_64_to_512",
        64,
        5,
        |n| build_fixture(&h, n, true),
        |mut f| {
            let req = mk_req(&f.cap, &f.edits, &f.replay);
            let res = f.eng.apply_patch_transaction(
                &mut f.rt.heap,
                &mut f.stack,
                &req,
                &|sl, _| Some(compute_body_alpha_hash(format!("rc_{}", sl.0).as_bytes())),
                &|sl, _, hp| {
                    hp.alloc_rope_str_owned(&format!("nw_{}", sl.0))
                        .map_err(|e| LivePatchError::HeapError(e.to_string()))
                },
            );
            let r_sc = res.map_or(0, |r| {
                assert!(
                    r.checkpoint == ChangeCheckpoint::InterfaceDirtyCone
                        && r.selected_tier == RecoveryTier::Tier2PureRewindReplay
                        && r.recompiled_count == f.n
                );
                (r.recompiled_count + r.frames_unwound) as i64
            });
            let z_sc = f
                .zed
                .coord
                .as_ref()
                .map_or(0, |c| call_i64(&h.jit, h.fns[3], &mut f.zed.ctx, &[c]));
            assert!(r_sc > 0 && z_sc > 0);
            (black_box(r_sc + z_sc), f)
        },
    )?;
    log_rep(&lin_rep);
    lin_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(lin_rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(lin_rep.bytes_ratio.is_some_and(|r| r < HARD_LIMIT_RATIO));

    // 4. All 3 negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_live_evolve",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_expect_zero_r9_live_evolve",
        64,
        8,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().iter().sum::<u64>()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let (mut ns_s, mut ns_l) = (build_coord(&h, 128), build_coord(&h, 1024));
    let neg_sub = check_scaling(
        "neg_ctrl_linear_scan_r9_live_evolve",
        128,
        8,
        |n| n > 128,
        |&is_l| {
            let p = if is_l { &mut ns_l } else { &mut ns_s };
            black_box(
                p.coord
                    .as_ref()
                    .map_or(0, |c| call_i64(&h.jit, h.fns[4], &mut p.ctx, &[c])),
            )
        },
    )?;
    log_rep(&neg_sub);
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
