//! Rust reference-execution helpers for live Rust-vs-Zed `ReactiveDag` parity.

use std::error::Error;

use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, ReactiveDagError, RtAction as RA, RtNodeId, RtNodeSpec,
    RtOp as RO, RtStratum as RS,
};
use zed_rt::{OwnedWord, RtHeap, builtin_atom};

fn mk_spec(id: u32, stratum: RS, action: RA, op: RO, inputs: &[u32]) -> RtNodeSpec {
    RtNodeSpec {
        id: RtNodeId(id),
        stratum,
        action,
        op,
        inputs: inputs.iter().map(|&x| RtNodeId(x)).collect(),
        is_untrusted: false,
        is_secret: false,
    }
}

fn w_spec(id: u32, op: RO, inputs: &[u32]) -> RtNodeSpec {
    mk_spec(id, RS::WaveReactive, RA::InlineRecompute, op, inputs)
}

pub(super) fn rust_reactive_dag_trace() -> Result<(Vec<i64>, Vec<i64>), Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let lut = RO::StaticLutLookup {
        table: vec![100, 200, 300, 900],
    };
    let cp = RA::MemoCheckpoint { max_entries: 16 };
    let specs = vec![
        mk_spec(0, RS::Static, RA::FoldStatic, RO::ConstInt(10), &[]),
        mk_spec(1, RS::Static, RA::FoldStatic, RO::ConstInt(5), &[]),
        mk_spec(2, RS::Static, RA::FoldStatic, RO::Mul, &[0, 1]),
        mk_spec(3, RS::InitOnce, RA::HoistInitOnce, RO::InputSlot(0), &[]),
        mk_spec(4, RS::InitOnce, RA::HoistInitOnce, RO::Add, &[3, 2]),
        w_spec(5, RO::InputSlot(1), &[]),
        mk_spec(6, RS::WaveReactive, RA::StaticLut, lut, &[5]),
        w_spec(7, RO::Add, &[4, 6]),
        mk_spec(8, RS::WaveReactive, cp, RO::ThresholdGt(500), &[7]),
        w_spec(9, RO::Select, &[8, 2, 0]),
    ];
    let mut dag = ReactiveDag::compile(
        &mut heap,
        specs,
        vec![RtNodeId(7), RtNodeId(9)],
        ReactiveDagConfig::balanced(),
    )?;
    let mut rust_seq = Vec::new();
    let waves = [
        vec![(0, OwnedWord::int(7)), (1, OwnedWord::int(0))],
        vec![(1, OwnedWord::int(1))],
        vec![(1, OwnedWord::int(3))],
    ];
    for chg in waves {
        let (outs, t) = dag.eval_wave(&mut heap, chg)?;
        let v0 = outs[0].as_ref(&heap)?.as_word().as_int().ok_or("i")?;
        let v1 = outs[1].as_ref(&heap)?.as_word().as_int().ok_or("i")?;
        rust_seq.extend([
            v0,
            v1,
            t.static_folded as i64,
            t.init_once_computed as i64,
            t.init_once_reused as i64,
            t.hot_path_visited as i64,
            t.early_cutoffs as i64,
            t.recomputed as i64,
        ]);
        for w in outs {
            heap.release(w)?;
        }
    }
    assert!(matches!(
        dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(99))]),
        Err(ReactiveDagError::InitOnceAlreadyBound { slot: 0 })
    ));
    dag.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);

    let mut rust_euc = Vec::new();
    for &(x, y) in &[(-7i64, 3i64), (-7, -3), (7, -3), (7, 0), (-6, -3), (13, 5)] {
        let mut h2 = RtHeap::new();
        let es = vec![
            w_spec(0, RO::ConstInt(x), &[]),
            w_spec(1, RO::ConstInt(y), &[]),
            w_spec(2, RO::Div, &[0, 1]),
            w_spec(3, RO::Mod, &[0, 1]),
        ];
        let mut d2 = ReactiveDag::compile(
            &mut h2,
            es,
            vec![RtNodeId(2), RtNodeId(3)],
            ReactiveDagConfig::tiny(),
        )?;
        let (eo, _) = d2.eval_wave(&mut h2, vec![])?;
        for w in eo {
            let rw = w.as_ref(&h2)?.as_word();
            if let Some(v) = rw.as_int() {
                rust_euc.extend([1, v]);
            } else if rw.as_atom() == Some(builtin_atom::DIV_BY_ZERO) {
                rust_euc.extend([3, 1]);
            } else {
                return Err("unexpected word".into());
            }
            h2.release(w)?;
        }
        d2.release_all(&mut h2)?;
        assert_eq!(h2.live_objects(), 0);
    }
    Ok((rust_seq, rust_euc))
}

pub(super) fn rust_rdag_edge_parity() -> Result<Vec<i64>, Box<dyn Error>> {
    let mut h = RtHeap::new();
    let specs = vec![
        mk_spec(0, RS::InitOnce, RA::HoistInitOnce, RO::InputSlot(100), &[]),
        w_spec(1, RO::InputSlot(40), &[]),
        w_spec(2, RO::InputSlot(40), &[]),
        w_spec(3, RO::Add, &[1, 2]),
        w_spec(4, RO::Add, &[3, 0]),
    ];
    let mut d = ReactiveDag::compile(
        &mut h,
        specs,
        vec![RtNodeId(4)],
        ReactiveDagConfig::balanced(),
    )?;
    let (o0, _) = d.eval_wave(
        &mut h,
        vec![(100, OwnedWord::int(5)), (40, OwnedWord::int(10))],
    )?;
    let (o1, _) = d.eval_wave(&mut h, vec![(40, OwnedWord::int(12))])?;
    let v0 = o0[0].as_ref(&h)?.as_word().as_int().ok_or("i")?;
    let v1 = o1[0].as_ref(&h)?.as_word().as_int().ok_or("i")?;
    for w in o0.into_iter().chain(o1) {
        h.release(w)?;
    }
    let io_err = i64::from(matches!(
        d.eval_wave(&mut h, vec![(100, OwnedWord::int(9))]),
        Err(ReactiveDagError::InitOnceAlreadyBound { slot: 100 })
    ));
    d.release_all(&mut h)?;
    assert_eq!(h.live_objects(), 0);

    // Trusted-before-#untrusted eviction order under 2-entry budget (`160 B`, `ov = 80 B`):
    // wave 0: trusted(0)=10 cached, untrusted(1)=20 cached (2/2 full).
    // wave 1: trusted(0)=11 evicts untrusted(1)=20 (keeping trusted(0)=10).
    // wave 2: replay trusted(0)=10 -> HIT (memo_hits==1); untrusted(1)=20 -> MISS.
    let mut hm = RtHeap::new();
    let mut u_cp = mk_spec(
        3,
        RS::WaveReactive,
        RA::MemoCheckpoint { max_entries: 4 },
        RO::Add,
        &[1, 2],
    );
    u_cp.is_untrusted = true;
    let ms = vec![
        w_spec(0, RO::InputSlot(40), &[]),
        w_spec(1, RO::InputSlot(41), &[]),
        mk_spec(
            2,
            RS::WaveReactive,
            RA::MemoCheckpoint { max_entries: 4 },
            RO::Add,
            &[0, 0],
        ),
        u_cp,
    ];
    let cfg = ReactiveDagConfig {
        memo_budget_bytes: 160,
        max_untrusted_entries: 4,
        entry_overhead_bytes: 80,
    };
    let mut dm = ReactiveDag::compile(&mut hm, ms, vec![RtNodeId(2), RtNodeId(3)], cfg)?;
    let (m0, _) = dm.eval_wave(
        &mut hm,
        vec![(40, OwnedWord::int(10)), (41, OwnedWord::int(20))],
    )?;
    let (m1, t1) = dm.eval_wave(&mut hm, vec![(40, OwnedWord::int(11))])?;
    let (m2, t2) = dm.eval_wave(&mut hm, vec![(40, OwnedWord::int(10))])?;
    assert_eq!(t1.memo_evictions, 1);
    assert_eq!(t2.memo_hits, 1);
    for w in m0.into_iter().chain(m1).chain(m2) {
        hm.release(w)?;
    }
    dm.release_all(&mut hm)?;
    assert_eq!(hm.live_objects(), 0);
    Ok(vec![
        v0,
        v1,
        io_err,
        t1.memo_evictions as i64,
        t2.memo_hits as i64,
    ])
}
