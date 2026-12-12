//! Hardware-PMU `1x -> 8x` scaling benchmarks for P24 reactive DAG, live_patch, inventory, and retained_port:
//! - `P0-3`: `reactive_dag` memo-hit exact-tuple lookup (O(1) `<= 1.5x`);
//! - `P1-11`: `live_patch` pinned-page drain (`256 -> 2,048` pinned pages, linear `<= 9.0x` + quadratic rebuild negative control);
//! - `P1-3`: `inventory` high-load (`0.875`) open-addressed lookup (`ExpectZero` `0 -> 0 B`, `<= 1.5x`);
//! - `NEW-P1-3`: `retained_port` `rport_dom_retain` linear (`~8x`) negative control failing `Sublinear`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    Ok(fs::read_to_string(p)?)
}

fn strip_main(src: &str) -> String {
    match src.rfind("\nmain(") {
        Some(idx) => src[..idx].to_owned(),
        None => src.to_owned(),
    }
}

struct JitBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitBench {
    fn compile(tag: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let mut unit =
            compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "{tag}:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated")?;
        let module = elab.module.clone();
        let rc_plan = elab.rc_plan.clone();
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &module,
            &rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn call_i64_args(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let out = jit.call_by_name_owned(sym, ctx, args).ok();
    let v = out
        .as_ref()
        .and_then(|w| w.as_ref(&ctx.heap).ok())
        .and_then(|r| r.as_int())
        .unwrap_or(-1);
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    black_box(v)
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_port_reactive_regress_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
}

fn bench_pinned_drain(ctx: &mut RtContext) -> BenchRes {
    let lp_src = format!(
        "{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/compiler/live_patch.zed")?),
        r#"
bench_lp_pinned_drain(n: int) -> int = {
    cap = LpCap(granted_mask: 255, allow_splice: true);
    s0 = lp_compute_sig_hash(1, 1, 0, 0, 0, 0);
    a0 = lp_table_add_fn(cap, lp_table_new(), s0, 1, 0, []);
    t_pin = lp_pin_epoch(a0[2], 1);
    built = loop i {
        initial .t = t_pin;
        while i < n;
        sw = lp_apply_reactive_diff(cap, t, [LpEditSpec(slot_id: 0, sig_hash: s0, alpha_hash: i + 2, required_caps: 0)]);
        t' = lp_drain_retired_pages(sw.table)[0];
    };
    lp_drain_retired_pages(lp_unpin_epoch(built.t, 1))[1]
};
main() -> int = 0;
"#
    );
    let lp_b = JitBench::compile("p24_lp_drain_scale.zed", &lp_src)?;
    let sym_lp = lp_b.sym("bench_lp_pinned_drain")?;
    let r_lp = check_scaling(
        "p24_live_patch_pinned_drain_256_to_2048",
        256,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| call_i64_args(&lp_b.jit, sym_lp, ctx, &[arg]),
    )?;
    log_rep(&r_lp);
    assert!(matches!(r_lp.metric, WorkMetric::RetiredInstructions));
    r_lp.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    r_lp.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(r_lp.work_ratio <= LINEAR_CAP);
    Ok(())
}

fn bench_inventory_high_load(ctx: &mut RtContext) -> BenchRes {
    let inv_src = format!(
        "{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/inventory.zed")?),
        r#"
inv_build_high_load_keys(cap: int, cnt: int) -> [int] = inv_hash_table_build(cap, cnt)[0];
inv_build_high_load_vals(cap: int, cnt: int) -> [int] = inv_hash_table_build(cap, cnt)[1];
inv_probe_high_load(ks: [int], vs: [int], mask: int, cnt: int) -> int =
    inv_bench_o1_lookup_batch(ks, vs, mask, cnt);
main() -> int = 0;
"#
    );
    let inv_b = JitBench::compile("p24_inv_hl_scale.zed", &inv_src)?;
    let (sk, sv, sp) = (
        inv_b.sym("inv_build_high_load_keys")?,
        inv_b.sym("inv_build_high_load_vals")?,
        inv_b.sym("inv_probe_high_load")?,
    );
    let build_hl =
        |c: &mut RtContext, cap: i64| -> Result<(OwnedWord, OwnedWord, i64, i64), Box<dyn Error>> {
            let cnt = (cap * 7) / 8;
            let (cw, nw) = (
                OwnedWord::from_scalar(Word::int(cap))?,
                OwnedWord::from_scalar(Word::int(cnt))?,
            );
            let ks = inv_b.jit.call_by_name_owned(sk, c, &[&cw, &nw])?;
            let vs = inv_b.jit.call_by_name_owned(sv, c, &[&cw, &nw])?;
            Ok((ks, vs, cap - 1, cnt))
        };
    let (k_sm, v_sm, m_sm, n_sm) = build_hl(ctx, 1024)?;
    let (k_lg, v_lg, m_lg, n_lg) = build_hl(ctx, 8192)?;
    let (mw_sm, nw_sm) = (OwnedWord::int(m_sm), OwnedWord::int(n_sm));
    let (mw_lg, nw_lg) = (OwnedWord::int(m_lg), OwnedWord::int(n_lg));
    let r_inv = check_scaling(
        "p24_inventory_high_load_0875_o1_lookup_1024_to_8192",
        1024,
        3,
        |n| n == 1024,
        |&is_sm| {
            if is_sm {
                call_i64_args(&inv_b.jit, sp, ctx, &[&k_sm, &v_sm, &mw_sm, &nw_sm])
            } else {
                call_i64_args(&inv_b.jit, sp, ctx, &[&k_lg, &v_lg, &mw_lg, &nw_lg])
            }
        },
    )?;
    for w in [k_sm, v_sm, k_lg, v_lg] {
        ctx.heap.release(w)?;
    }
    log_rep(&r_inv);
    r_inv.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_inv.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn bench_rdag_memo_hit_o1(ctx: &mut RtContext) -> BenchRes {
    let rdag_src = format!(
        "{}\n{}\n{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/rt/reactive_dag/memo.zed")?),
        strip_main(&load_zed("zed/bootstrap_full/rt/reactive_dag/topo.zed")?),
        strip_main(&load_zed("zed/bootstrap_full/rt/reactive_dag.zed")?),
        r#"
struct MemoHitFx { m: RdagMemo, sp_in: Vec(int), ct: Vec(int), cd: Vec(int), hs: Vec(int) }
build_memo_hit_fx(n: int) -> MemoHitFx = {
    m = loop i {
        initial .cur = rdag_memo_new(4);
        while i < n;
        k = bitAnd(bitXor(1 * 1000003, i * 2654435761) + 17, 4398046511103);
        cur' = rdag_memo_insert_bounded(cur, 1, k, [1, i], RdagVal(tag: 1, data: i * 3), 0, 16384, 80, 4194304, 16384)[0];
    }.cur;
    sp_in = loop i { initial .o: Vec(int) = []; while i < 64; o' = o.push(i); }.o;
    ct = loop i { initial .o: Vec(int) = []; while i < 64; o' = o.push(1); }.o;
    cd = loop i { initial .o: Vec(int) = []; while i < 64; o' = o.push(i); }.o;
    hs = loop i { initial .o: Vec(int) = []; while i < 64; o' = o.push(bitAnd(bitXor(1 * 1000003, i * 2654435761) + 17, 4398046511103)); }.o;
    MemoHitFx(m: m, sp_in: sp_in, ct: ct, cd: cd, hs: hs)
};
local probe_memo_hit_tail(fx: MemoHitFx, i: int, acc: int) -> int =
    if i >= 64 { acc } else {
        k = fx.hs[i] else #outOfBounds -> 0;
        idx = rdag_ht_find_inputs(fx.m, 1, k, fx.sp_in, i, 1, fx.ct, fx.cd);
        v = if idx >= 0 { fx.m.data[idx] else #outOfBounds -> 0 } else { -1 };
        probe_memo_hit_tail(fx, i + 1, acc + v)
    };
probe_memo_hit_o1(fx: MemoHitFx) -> int = probe_memo_hit_tail(fx, 0, 0);
main() -> int = 0;
"#
    );
    let b = JitBench::compile("p24_rdag_hit_o1.zed", &rdag_src)?;
    let (sb, sp) = (b.sym("build_memo_hit_fx")?, b.sym("probe_memo_hit_o1")?);
    let (n_sm, n_lg) = (OwnedWord::int(256), OwnedWord::int(2048));
    let (m_sm, m_lg) = (
        b.jit.call_by_name_owned(sb, ctx, &[&n_sm])?,
        b.jit.call_by_name_owned(sb, ctx, &[&n_lg])?,
    );
    let rep = check_scaling(
        "p24_rdag_memo_hit_exact_tuple_o1_256_to_2048",
        256,
        3,
        |n| n == 256,
        |&is_sm| {
            let m = if is_sm { &m_sm } else { &m_lg };
            call_i64_args(&b.jit, sp, ctx, &[m])
        },
    )?;
    ctx.heap.release(m_sm)?;
    ctx.heap.release(m_lg)?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn verify_reactive_neg_controls(ctx: &mut RtContext) -> BenchRes {
    let rp_src = format!(
        "{}\n{}",
        strip_main(&load_zed("zed/bootstrap_full/rt/retained_port.zed")?),
        r#"
bench_rport_retain_linear(n: int) -> int = rport_build_o1_fixture(n).dom.node_count;
main() -> int = 0;
"#
    );
    let rp_b = JitBench::compile("p24_rport_neg.zed", &rp_src)?;
    let sym_rp = rp_b.sym("bench_rport_retain_linear")?;
    let r_ret = check_scaling(
        "p24_rport_dom_retain_neg_ctrl_sublinear",
        256,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| call_i64_args(&rp_b.jit, sym_rp, ctx, &[arg]),
    )?;
    log_rep(&r_ret);
    assert!(matches!(
        r_ret.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    let neg_quad = check_scaling(
        "p24_reactive_neg_ctrl_quadratic",
        96,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i.wrapping_mul(31) ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn p24_memo_hit_pinned_drain_inventory_high_load_and_retain_neg_ctrl() -> BenchRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    bench_pinned_drain(&mut ctx)?;
    bench_inventory_high_load(&mut ctx)?;
    bench_rdag_memo_hit_o1(&mut ctx)?;
    verify_reactive_neg_controls(&mut ctx)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
