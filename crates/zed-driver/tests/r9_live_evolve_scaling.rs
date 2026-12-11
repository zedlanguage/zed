//! Pinned hardware-PMU `1x -> 8x` scaling suite for unified live binary evolution
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//! Covers `O(1)` swap/status sync, `O(1)` interface cone + CSR roots, `O(1)` zero-alloc lookup,
//! linear `1x -> 8x` multi-wave reconciliation, and all 3 negative controls.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::{error::Error, fs, hint::black_box, path::Path};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::live_patch::{
    ChangeCheckpoint, CodeTier, Epoch, FieldTypeTag, FnPatchSpec, FnSlotId, HandleId,
    IrreversibleEffectPolicy, LiveFrame, LivePatchCap, LivePatchEngine, LivePatchError,
    LiveStackSnapshot, LocalBinding, PatchRequest, PortReplayEntry, RecoveryTier,
    RetainedHandleEntry, ValId, compute_body_alpha_hash, compute_sig_hash,
};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_hash::Digest;
use zed_rt::{OwnedWord, PortCaps, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
type BenchRes = Result<(), Box<dyn Error>>;

struct Harness {
    jit: JitModule,
    fns: [FuncId; 6],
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
    n: usize,
}
impl Drop for PatchFixture {
    fn drop(&mut self) {
        let res = self
            .eng
            .shutdown_and_verify_zero_leaks(&mut self.rt.heap, &mut self.stack);
        assert!(
            res.is_ok() && self.eng.code.retired_page_count() == 0,
            "leak: {res:?}"
        );
    }
}

fn compile_harness() -> Result<Harness, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut src = String::new();
    for rel in [
        "zed/tooling/repl/futamura_zir.zed",
        "zed/tooling/repl/futamura_zir_wx.zed",
        "zed/tooling/live_evolve/recovery.zed",
        "zed/tooling/live_evolve.zed",
        "zed/tooling/live_evolve/ops.zed",
        "zed/tooling/live_evolve/wave.zed",
    ] {
        src.push_str(&fs::read_to_string(root.join(rel))?);
        src.push('\n');
    }
    src.push_str(concat!(
        "b_build(n: int) -> LevCoord = lev_build_coord(n, lev_cap_eval() + lev_cap_live_patch(), 2);\n",
        "b_swap(c: LevCoord, sid: int, na: int) -> int = lev_bench_swap_sync_o1(c, sid, na);\n",
        "b_lookup(c: LevCoord, sid: int, a: int, s: int) -> int = lev_bench_lookup_zero_alloc_o1(c, sid, a, s);\n",
        "b_linear(c: LevCoord) -> int = lev_bench_multiwave_linear(c);\n",
        "b_neg(c: LevCoord) -> int = lev_bench_linear_scan_neg(c);\n",
        "b_iface(c: LevCoord, sid: int) -> int = lev_bench_iface_cone_o1(c, sid);\n",
        "main() -> int = 0;\n"
    ));
    let u = compile_source_with_mode(
        "r9_live_evolve_scaling",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !u.has_errors(),
        "{}",
        u.render_diagnostics(DiagFormat::Plain)
    );
    let res = u.residual().ok_or("missing residual")?;
    let mut fns = [FuncId(0); 6];
    let names = [
        "b_build", "b_swap", "b_lookup", "b_linear", "b_neg", "b_iface",
    ];
    for (slot, name) in fns.iter_mut().zip(names) {
        let sym = u.interner.get(name).ok_or("missing sym")?;
        *slot = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| f.name == sym)
            .ok_or("missing fn")?
            .0;
    }
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: u.atoms,
    };
    Ok(Harness {
        jit: JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?,
        fns,
    })
}

fn fn_spec(name: &str, sig: &str, body: &[u8], callees: Vec<FnSlotId>) -> FnPatchSpec {
    let (caps, alpha) = (PortCaps::deny_all(), compute_body_alpha_hash(body));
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

impl Harness {
    fn coord(&self, n: i64) -> OwnedCoord {
        let mut ctx = RtContext::default();
        let w = self
            .jit
            .call_func_owned(self.fns[0], &mut ctx, &[&OwnedWord::int(n)]);
        assert!(w.is_ok(), "b_build({n}) failed: {w:?}");
        OwnedCoord { ctx, coord: w.ok() }
    }
    fn call_coord(&self, idx: usize, oc: &mut OwnedCoord, extra: &[&OwnedWord]) -> i64 {
        let Some(c) = oc.coord.as_ref() else { return 0 };
        let mut buf = [c; 4];
        for (slot, &a) in buf[1..].iter_mut().zip(extra.iter()) {
            *slot = a;
        }
        let before = oc.ctx.heap.live_objects();
        let out = self
            .jit
            .call_func_owned(self.fns[idx], &mut oc.ctx, &buf[..=extra.len()])
            .ok();
        let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
        if let Some(w) = out {
            let _ = oc.ctx.heap.release(w);
        }
        assert!(val > 0 && oc.ctx.heap.live_objects() == before);
        val
    }
}

fn log_rep(r: &ScalingReport) {
    eprintln!(
        "[live_evolve] {}: w={:.2}x ({}->{}) b={:?}",
        r.name, r.work_ratio, r.work_small, r.work_large, r.bytes_ratio
    );
}

fn mk_frame(
    slot: FnSlotId,
    alpha: Digest,
    ep: Epoch,
    arg_d: Digest,
    value: OwnedWord,
) -> LiveFrame {
    LiveFrame {
        fn_slot: slot,
        fn_alpha_hash: alpha,
        pinned_epoch: ep,
        zir_pc: 2,
        region_skeleton_hash: alpha,
        prefix_effects_hash: arg_d,
        entry_args: Vec::new(),
        live_locals: BTreeMap::from([(
            "v".to_owned(),
            LocalBinding {
                ty: FieldTypeTag::Str,
                slice_hash: alpha,
                value,
            },
        )]),
        must_consume_handles: BTreeSet::new(),
        has_committed_external_write: false,
        committed_external_writes: Vec::new(),
        has_uncommitted_txn: false,
        port_log_cursor: 0,
        wave_epoch: 1,
        active_closures: BTreeSet::new(),
        incompatible_schemas: BTreeSet::new(),
    }
}

fn build_fixture(h: &Harness, n: usize, linear: bool) -> PatchFixture {
    let (cap, mut eng) = (
        LivePatchCap::new(PortCaps::stdio(), true),
        LivePatchEngine::new(),
    );
    let (mut rt, mut stack) = (RtContext::default(), LiveStackSnapshot::default());
    let (arg_d, mut slots, mut prev) =
        (compute_body_alpha_hash(b"arg"), Vec::with_capacity(n), None);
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
        let w = rt
            .heap
            .alloc_rope_str_owned(&format!("v_{i}"))
            .unwrap_or(OwnedWord::int(0));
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
            let lv = rt
                .heap
                .alloc_rope_str_owned(&format!("l_{i}"))
                .unwrap_or(OwnedWord::int(0));
            stack.frames.push(mk_frame(slot, alpha, ep, arg_d, lv));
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
    let (sig, replay) = if linear {
        (
            "int->str",
            vec![PortReplayEntry {
                port_key: "stdin".to_owned(),
                recorded_value: 7,
            }],
        )
    } else {
        ("int->int", vec![])
    };
    PatchFixture {
        cap,
        eng,
        rt,
        stack,
        edits: vec![(slots[0], fn_spec("f_0", sig, b"b_0_v2", vec![]))],
        replay,
        zed: h.coord(n as i64),
        n,
    }
}

fn build_lookup_eng(n: usize) -> (LivePatchEngine, FnSlotId, Digest, Digest) {
    let (cap, mut eng, mut tgt) = (
        LivePatchCap::new(PortCaps::stdio(), true),
        LivePatchEngine::new(),
        FnSlotId(0),
    );
    for i in 0..n {
        let b = format!("qb_{i}");
        let s = eng
            .code
            .live_add_fn(&cap, fn_spec(&b, "int->int", b.as_bytes(), vec![]))
            .unwrap_or(FnSlotId(0));
        if i == n / 2 {
            tgt = s;
        }
    }
    let (sh, ah) = eng
        .code
        .get(tgt)
        .map_or((Digest::ZERO, Digest::ZERO), |x| (x.sig_hash, x.alpha_hash));
    (eng, tgt, sh, ah)
}

fn run_patch(f: &mut PatchFixture, linear: bool) -> i64 {
    let (ec, eh, eo, ei) = Default::default();
    let req = PatchRequest {
        cap: &f.cap,
        edits: &f.edits,
        removed_slots: &[],
        schema_migrations: &[],
        new_capture_layouts: &ec,
        new_handle_descriptors: &eh,
        osr_targets: &eo,
        preserved_idempotent_writes: &ei,
        effect_policy: IrreversibleEffectPolicy::DeferToSafepointBoundary,
        wave_checkpoint: None,
        policy_b_sandbox: None,
        replay_log: &f.replay,
        wind_forward: Some(&|_, entries| Ok(entries.len())),
        osr_init: None,
        speculative_groups: &[],
    };
    let res = f.eng.apply_patch_transaction(
        &mut f.rt.heap,
        &mut f.stack,
        &req,
        &|sl, s| {
            Some(if linear {
                compute_body_alpha_hash(format!("rc_{}", sl.0).as_bytes())
            } else {
                s.alpha_hash
            })
        },
        &|sl, _, hp| {
            let s = if linear {
                format!("nw_{}", sl.0)
            } else {
                "upd".to_owned()
            };
            hp.alloc_rope_str_owned(&s)
                .map_err(|e| LivePatchError::HeapError(e.to_string()))
        },
    );
    res.map_or(0, |r| {
        if linear {
            assert!(
                r.checkpoint == ChangeCheckpoint::InterfaceDirtyCone
                    && r.selected_tier == RecoveryTier::Tier2PureRewindReplay
                    && r.recompiled_count == f.n
            );
            (r.recompiled_count + r.frames_unwound) as i64
        } else {
            assert!(
                r.checkpoint == ChangeCheckpoint::BodyOnlyCutoff
                    && r.recompiled_count == 1
                    && r.values_reused_o1 == f.n - 1
            );
            r.recompiled_count as i64
        }
    })
}

fn assert_o1_alloc(r: &ScalingReport) -> BenchRes {
    log_rep(r);
    r.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(r.bytes_ratio.is_some_and(|x| x <= 1.5));
    Ok(())
}

#[test]
fn r9_live_evolve_o1_swap_and_iface_cone_pmu() -> BenchRes {
    let (h, arg0, arg1) = (compile_harness()?, OwnedWord::int(0), OwnedWord::int(7777));
    let swap_rep = check_scaling_fresh(
        "r9_live_evolve_o1_swap_and_status_sync_128_to_1024",
        128,
        6,
        |n| build_fixture(&h, n, false),
        |mut f| {
            let (r_sc, z_sc) = (
                run_patch(&mut f, false),
                h.call_coord(1, &mut f.zed, &[&arg0, &arg1]),
            );
            assert!(r_sc > 0 && z_sc > 0);
            (black_box(r_sc + z_sc), f)
        },
    )?;
    assert_o1_alloc(&swap_rep)?;
    let iface_rep = check_scaling_fresh(
        "r9_live_evolve_o1_iface_cone_64_to_512",
        64,
        6,
        |n| h.coord(n as i64),
        |mut oc| (black_box(h.call_coord(5, &mut oc, &[&arg0])), oc),
    )?;
    assert_o1_alloc(&iface_rep)
}

#[test]
fn r9_live_evolve_o1_zero_alloc_lookup_pmu() -> BenchRes {
    let h = compile_harness()?;
    let (mut sm, mut lg) = (h.coord(1088), h.coord(8704));
    let (es, el) = (build_lookup_eng(1088), build_lookup_eng(8704));
    let rep = check_scaling(
        "r9_live_evolve_o1_zero_alloc_slot_alpha_lookup_1088_to_8704",
        1088,
        8,
        |n| {
            let s = (n / 2) as i64;
            (
                n > 1088,
                OwnedWord::int(s),
                OwnedWord::int(2000 + s),
                OwnedWord::int(1000 + s),
            )
        },
        |(is_l, sid, a, s)| {
            let (eng, rs, sh, ah) = if *is_l { &el } else { &es };
            let r_hit = i64::from(eng.barrier.poll_safepoint_o1())
                + eng
                    .code
                    .get(*rs)
                    .map_or(0, |x| i64::from(x.sig_hash == *sh && x.alpha_hash == *ah));
            black_box(r_hit + h.call_coord(2, if *is_l { &mut lg } else { &mut sm }, &[sid, a, s]))
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(rep.assert_bytes(BytesExpectation::ExpectZero)?)
}

#[test]
fn r9_live_evolve_linear_multiwave_pmu() -> BenchRes {
    let h = compile_harness()?;
    let rep = check_scaling_fresh(
        "r9_live_evolve_linear_multiwave_cone_reconcile_64_to_512",
        64,
        5,
        |n| build_fixture(&h, n, true),
        |mut f| {
            let (r_sc, z_sc) = (run_patch(&mut f, true), h.call_coord(3, &mut f.zed, &[]));
            assert!(r_sc > 0 && z_sc > 0);
            (black_box(r_sc + z_sc), f)
        },
    )?;
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
    Ok(())
}

#[test]
fn r9_live_evolve_negative_controls_pmu() -> BenchRes {
    let h = compile_harness()?;
    let nq = check_scaling(
        "neg_ctrl_quadratic_r9_live_evolve",
        64,
        8,
        |n| n,
        |&n| {
            black_box((0..n).fold(0u64, |a, i| {
                (0..n).fold(a, |b, j| b.wrapping_add(((i ^ j) & 31) as u64))
            }))
        },
    );
    let na = check_scaling(
        "neg_ctrl_alloc_expect_zero_r9_live_evolve",
        64,
        8,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().iter().sum::<u64>()),
    )?;
    let (mut ns_s, mut ns_l) = (h.coord(128), h.coord(1024));
    let ns = check_scaling(
        "neg_ctrl_linear_scan_r9_live_evolve",
        128,
        8,
        |n| n > 128,
        |&l| black_box(h.call_coord(4, if l { &mut ns_l } else { &mut ns_s }, &[])),
    )?;
    log_rep(&ns);
    assert!(
        matches!(nq, Err(BenchError::WorkLimitExceeded { .. }))
            && matches!(
                na.assert_bytes(BytesExpectation::ExpectZero),
                Err(BenchError::UnexpectedAllocation { .. })
            )
            && matches!(
                ns.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
                Err(BenchError::SublinearLimitExceeded { .. })
            )
    );
    Ok(())
}
