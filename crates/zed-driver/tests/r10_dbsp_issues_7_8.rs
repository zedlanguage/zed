//! `ZedPL/zedc#7` / `ZedPL/zedc#8` lockstep verification: Rust-vs-Zed selfhost differential
//! parity (`zed/selfhost/rt/{dbsp,dbsp_fix,dbsp_fix_runner,dbsp_fix_reach,dbsp_plan,
//! dbsp_plan_spec,dbsp_plan_ops,dbsp_plan_exec,zset_trace}.zed`), 4-way stripped AOT parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF < 1 MB`, `live_objects() == 0`), and
//! surface `nested_fix` with per-wave signed edge deltas in both syntax modes.

#![forbid(unsafe_code)]

#[path = "r8_selfhost_port_rt_support.rs"]
pub mod support;

use support::{Res, TestRes, case, four_way, run_jit_cases};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, verify_differential_with_mode,
};
use zed_rt::dbsp::{
    CompiledDbspPlan, DbspPlanBuilder, DbspPlanHandle, FixTerminationWitness, JoinColumn,
    JoinProjection, MutableReach, PlanOp, StepControl, decode_plan_spec, fact_map_change_delta,
};
use zed_rt::{DbspError, FixConfig, WaveStamp, ZArrangement, ZBatch, ZEntry};

type Batch = ZBatch<i64, i64>;

fn zb(xs: &[(i64, i64, i64)]) -> Res<Batch> {
    Ok(ZBatch::from_unsorted(
        xs.iter().map(|&(k, v, w)| ZEntry::new(k, v, w)),
    )?)
}

fn flat(b: &Batch) -> Res<Vec<i128>> {
    let mut out = vec![i128::try_from(b.len())?];
    for e in b.entries() {
        out.extend([i128::from(e.key), i128::from(e.val), i128::from(e.weight)]);
    }
    Ok(out)
}

fn code(e: &DbspError) -> i128 {
    match e {
        DbspError::ZSet(_) => 1,
        DbspError::InvalidDelayDepth { .. } => 2,
        DbspError::InvalidWaveOrder { .. } => 3,
        DbspError::FixFuelExhausted { .. } => 4,
        DbspError::InvalidPlan { .. } => 5,
        DbspError::PlanPhase { .. } => 6,
        DbspError::StepAborted { node } => 100 + i128::try_from(*node).unwrap_or(0),
        DbspError::InvalidWindowConfig { .. }
        | DbspError::WindowTimeOverflow
        | DbspError::LateRejected { .. } => 99,
    }
}

fn fuel(n: usize) -> Result<FixConfig, DbspError> {
    FixConfig::with_witness(n, FixTerminationWitness::ExplicitFuel { fuel: n })
}

fn wave(r: &mut MutableReach<i64, i64>, epoch: u64, ds: &Batch, de: &Batch) -> Res<Vec<i128>> {
    Ok(match r.step(WaveStamp::root(epoch), ds, de) {
        Ok(o) => {
            let mut v = flat(&o.delta_out)?;
            v.push(i128::try_from(o.iterations)?);
            v
        }
        Err(e) => vec![-code(&e)],
    })
}

fn oracle_reach() -> Res<Vec<i128>> {
    let mut r = MutableReach::new(&ZBatch::empty(), fuel(16)?)?;
    let mut out = wave(
        &mut r,
        0,
        &zb(&[(1, 0, 1)])?,
        &zb(&[(1, 2, 1), (2, 3, 1), (3, 2, 1)])?,
    )?;
    out.extend(wave(&mut r, 1, &zb(&[])?, &zb(&[(1, 2, -1)])?)?);
    out.extend(wave(&mut r, 2, &zb(&[])?, &zb(&[(1, 2, 1)])?)?);
    let (ds4, de4) = (zb(&[(1, 0, -1), (4, 0, 1)])?, zb(&[(1, 2, -1), (4, 3, 1)])?);
    out.extend(wave(&mut r, 3, &ds4, &de4)?);
    out.extend(wave(&mut r, 3, &zb(&[(9, 0, 1)])?, &zb(&[])?)?);
    out.extend(flat(&r.distinct_snapshot())?);
    out.extend(flat(&r.edges().to_batch())?);
    Ok(out)
}

fn oracle_payload() -> Res<Vec<i128>> {
    let mut ra = MutableReach::new(&ZBatch::empty(), fuel(32)?)?;
    let mut rb = MutableReach::new(&ZBatch::empty(), fuel(4)?)?;
    let e = zb(&[(1, 2, 1), (2, 3, 1), (3, 2, 1), (4, 3, 1)])?;
    let mut out = wave(&mut ra, 0, &zb(&[(1, 10, 1), (4, 20, 1)])?, &e)?;
    out.extend(wave(&mut ra, 1, &zb(&[])?, &zb(&[(4, 3, -1)])?)?);
    out.extend(wave(&mut rb, 0, &zb(&[(1, 0, 1)])?, &zb(&[(1, 2, 1)])?)?);
    let before = (rb.edges().to_batch(), rb.distinct_snapshot());
    let chain = zb(&[(2, 3, 1), (3, 4, 1), (4, 5, 1), (5, 6, 1), (6, 7, 1)])?;
    out.extend(wave(&mut rb, 1, &zb(&[])?, &chain)?);
    let after = (rb.edges().to_batch(), rb.distinct_snapshot());
    out.push(i128::from(before == after));
    Ok(out)
}

fn oracle_fact_map_and_witness() -> Res<Vec<i128>> {
    let a0 = ZArrangement::from_batch(&zb(&[(1, 10, 1), (2, 20, 1), (3, 30, 2)])?)?;
    let da = zb(&[(2, 20, -1), (4, 40, 1)])?;
    let e1 = ZArrangement::from_batch(&zb(&[(1, 100, 1), (2, 200, 1), (3, 301, 1), (4, 400, 1)])?)?;
    let de = zb(&[(3, 300, -1), (3, 301, 1), (4, 400, 1)])?;
    let mut out = flat(&fact_map_change_delta(&a0, &da, &e1, &de)?)?;
    let mut digest = [0u8; 32];
    digest[..3].copy_from_slice(&[1, 2, 3]);
    let bound = |w: FixTerminationWitness| w.step_bound().map_or(-1, |b| b as i128);
    out.extend([
        bound(FixTerminationWitness::Unverified),
        bound(FixTerminationWitness::FiniteLattice {
            max_height: 8,
            monotone_proved: true,
            cert_digest: digest,
        }),
        bound(FixTerminationWitness::FiniteLattice {
            max_height: 8,
            monotone_proved: true,
            cert_digest: [0; 32],
        }),
        bound(FixTerminationWitness::WellFoundedRank {
            max_rank: 10,
            min_decrease: 3,
            monotone_proved: true,
            cert_digest: digest,
        }),
        bound(FixTerminationWitness::StrictContraction {
            initial_diameter: 9,
            min_step: 2,
            cert_digest: digest,
        }),
        bound(FixTerminationWitness::ExplicitFuel { fuel: 0 }),
        FixConfig::with_witness(0, FixTerminationWitness::ExplicitFuel { fuel: 4 })
            .map_or_else(|e| code(&e), |_| 0),
    ]);
    Ok(out)
}

fn rezono_plan() -> Result<CompiledDbspPlan, DbspError> {
    let mut b = DbspPlanBuilder::new();
    let l = b.input("L")?;
    let r = b.input("R")?;
    let proj = JoinProjection {
        key: JoinColumn::Const(7),
        val: JoinColumn::Key,
    };
    let w = b.push(PlanOp::Join {
        left: l,
        right: r,
        proj,
    })?;
    let p = b.push(PlanOp::Map {
        src: w,
        tag: 2,
        param: 0,
    })?;
    let a = b.push(PlanOp::Distinct { src: p })?;
    let _ = b.output("witness", w)?;
    let _ = b.output("answer", a)?;
    b.build()
}

fn call(h: &mut DbspPlanHandle, inputs: &[Batch]) -> Res<Vec<i128>> {
    let mut out = Vec::new();
    match h.step(inputs) {
        Ok(outputs) => {
            for b in outputs.iter() {
                out.extend(flat(b)?);
            }
        }
        Err(e) => out.push(-code(&e)),
    }
    Ok(out)
}

fn oracle_rezono() -> Res<Vec<i128>> {
    let mut h = rezono_plan()?.instantiate()?;
    let call2 = [
        zb(&[(100, 0, -1), (200, 0, 1)])?,
        zb(&[(100, 0, -1), (200, 0, 1)])?,
    ];
    let mut out = call(&mut h, &[zb(&[(100, 0, 1)])?, zb(&[(100, 0, 1)])?])?;
    let before = h.snapshot_state();
    h.stage(&call2)?;
    let res = h.prepare_with(&mut |n| {
        if n.index() == 2 {
            StepControl::Abort
        } else {
            StepControl::Continue
        }
    });
    out.push(res.err().map_or(0, |e| code(&e)));
    out.push(i128::from(h.snapshot_state() == before));
    out.extend(call(&mut h, &call2)?);
    out.extend(call(&mut h, &[zb(&[])?, zb(&[(200, 0, -1)])?])?);
    out.push(h.commit().err().map_or(0, |e| code(&e)));
    out.push(h.stage(&[zb(&[])?]).err().map_or(0, |e| code(&e)));
    out.push(i128::from(h.epoch()));
    // Foreign ports: input index 5 and output index 7 do not exist on this 2-in/2-out plan.
    let mut wide = vec![0i64; 7 * 6];
    for _ in 0..8 {
        wide.extend_from_slice(&[10, 0, 0, 0, 0, 0, 0]);
    }
    let wide = decode_plan_spec(&wide)?;
    let far_in = wide.input_port("in5").ok_or("in5")?;
    let far_out = wide.output_port("out7").ok_or("out7")?;
    out.push(
        h.stage_port(far_in, &zb(&[])?)
            .err()
            .map_or(0, |e| code(&e)),
    );
    let r_port = h.plan().input_port("R").ok_or("R")?;
    out.push(match h.stage_port(r_port, &zb(&[(9, 0, 1)])?) {
        Ok(()) => i128::try_from(h.plan().input_count())?,
        Err(e) => -code(&e),
    });
    let w_port = h.plan().output_port("witness").ok_or("witness")?;
    out.extend(flat(&h.output_snapshot(w_port).ok_or("witness integral")?)?);
    out.push(i128::from(h.output_snapshot(far_out).is_none()));
    Ok(out)
}

const SINK_RECORDS: [&[i64]; 26] = [
    &[0],
    &[0],
    &[0],
    &[5, 0, 1, 3, 7],
    &[1, 3, 2],
    &[6, 4],
    &[2, 0, 4, 4],
    &[3, 6, 1],
    &[4, 7],
    &[7, 7, 2],
    &[8, 0, 3],
    &[9, 2, 0, 64],
    &[5, 11, 1, 0, 0, 2],
    &[6, 12],
    &[1, 0, 5, 2],
    &[6, 14],
    &[5, 1, 1, 1, 0, 2],
    &[10, 3],
    &[10, 5],
    &[10, 8],
    &[10, 9],
    &[10, 10],
    &[10, 11],
    &[10, 13],
    &[10, 15],
    &[10, 16],
];

fn oracle_sink() -> Res<Vec<i128>> {
    let mut words = Vec::new();
    for rec in SINK_RECORDS {
        words.extend_from_slice(rec);
        words.resize(words.len() + 7 - rec.len(), 0);
    }
    let mut h = decode_plan_spec(&words)?.instantiate()?;
    let calls = [
        [
            zb(&[(1, 0, 1), (2, 0, 1), (5, 1, 1)])?,
            zb(&[(1, 0, 1), (2, 0, 1)])?,
            zb(&[(1, 2, 1), (2, 3, 1)])?,
        ],
        [
            zb(&[(2, 0, -1), (3, 1, 1)])?,
            zb(&[(3, 0, 1)])?,
            zb(&[(3, 1, 1)])?,
        ],
        [zb(&[])?, zb(&[(1, 0, -1)])?, zb(&[(1, 2, -1)])?],
        [zb(&[(4, 0, 1)])?, zb(&[])?, zb(&[(4, 1, 1)])?],
    ];
    let mut out = Vec::new();
    for inputs in &calls {
        out.extend(call(&mut h, inputs)?);
    }
    let bad: [&[i64]; 5] = [
        &[0, 0, 0],
        &[42, 0, 0, 0, 0, 0, 0],
        &[0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 9, 0, 0, 0],
        &[0, 0, 0, 0, 0, 0, 0, 7, 0, -1, 0, 0, 0, 0],
        &[
            0, 0, 0, 0, 0, 0, 0, 7, 0, 65537, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 0,
        ],
    ];
    for spec in bad {
        out.push(decode_plan_spec(spec).err().map_or(0, |e| code(&e)));
    }
    Ok(out)
}

fn oracle_dbsp_issues_vec() -> Res<Vec<i128>> {
    let mut out = oracle_reach()?;
    out.extend(oracle_payload()?);
    out.extend(oracle_fact_map_and_witness()?);
    out.extend(oracle_rezono()?);
    out.extend(oracle_sink()?);
    Ok(out)
}

#[test]
fn differential_jit_dbsp_issues_7_8_rust_vs_selfhost() -> TestRes {
    let cases = vec![case(
        "probe_dbsp_issues()".to_owned(),
        oracle_dbsp_issues_vec()?,
    )];
    run_jit_cases("dbsp_issues_7_8_jit", &support::header(&cases), &cases)
}

#[test]
fn four_way_dbsp_issues_7_8_stripped_aot_parity() -> TestRes {
    four_way(
        "dbsp_issues_7_8_4way",
        &[case(
            "probe_dbsp_issues()".to_owned(),
            oracle_dbsp_issues_vec()?,
        )],
    )
}

const NESTED_FIX_EDGE_WAVES: &str = r"
main() -> Stream(ZSet(int, int)) {
    edges = [
        zset([(1, 2, 1), (2, 3, 1), (3, 2, 1)]),
        zset([(1, 2, -1)]),
        zset([(1, 2, 1)]),
        zset([(1, 2, -1), (4, 3, 1)]),
    ];
    seeds = [zset([(1, 0, 1)]), zset([]), zset([]), zset([(1, 0, -1), (4, 0, 1)])];
    nested_fix(edges, seeds, 16) else #boundary -> []
}
";

#[test]
fn surface_nested_fix_edge_waves_issue8_table_4way_parity() -> TestRes {
    let dot = NESTED_FIX_EDGE_WAVES;
    let legacy = dot
        .replace(
            "main() -> Stream(ZSet(int, int)) {",
            "main() -> Stream(ZSet(int, int)) = {",
        )
        .replace("    edges =", "    local edges =")
        .replace("    seeds =", "    local seeds =")
        .replace("[]\n}\n", "[]\n};\n");
    let want = concat!(
        "array:[",
        "array:[tuple:(int:1,int:0,int:1),tuple:(int:2,int:0,int:1),tuple:(int:3,int:0,int:1)],",
        "array:[tuple:(int:2,int:0,int:-1),tuple:(int:3,int:0,int:-1)],",
        "array:[tuple:(int:2,int:0,int:1),tuple:(int:3,int:0,int:1)],",
        "array:[tuple:(int:1,int:0,int:-1),tuple:(int:4,int:0,int:1)]]",
    );
    let cfg = OracleConfig::default();
    for (mode, suffix, src) in [
        (SyntaxMode::Legacy, "legacy", legacy.as_str()),
        (SyntaxMode::DotAssign, "dot", dot),
    ] {
        let tag = format!("dbsp_issue8_surface_{suffix}");
        let rep = verify_differential_with_mode(&tag, src, &cfg, mode)?;
        let outs = [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical,
        ];
        assert!(outs.iter().all(|o| o.as_str() == want), "[{tag}] {outs:?}");
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{tag}] AOT >= 1 MB"
        );
    }
    Ok(())
}
