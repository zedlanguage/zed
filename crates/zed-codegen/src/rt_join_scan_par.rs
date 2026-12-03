//! Parallel Blelloch up-sweep / down-sweep fast path for `#parallel`
//! associative prefix scans over `zed_rt::par_fold::try_par_scan_canonical`:
//! direct scalar monoids, exact semiring-affine pair summaries (`AddMul`,
//! `MaxAdd`, `MinAdd`, `OrAnd`), and finite-state transition tables (`|S| <= 64`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::collections::BTreeMap;

use zed_rt::heartbeat::{HeartbeatConfig, HeartbeatScheduler, HeartbeatStats};
use zed_rt::par_fold::{ScanKind, par_scan_canonical, try_par_scan_canonical};
use zed_rt::{RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_coll::or_rt_err;
use crate::rt_join_scan::{
    FAST_OP_BOOL_AND, FAST_OP_BOOL_OR, FAST_OP_BOOL_XOR, FAST_OP_F64_MAX, FAST_OP_F64_MIN,
    FAST_OP_INT_ADD, FAST_OP_INT_BIT_AND, FAST_OP_INT_BIT_OR, FAST_OP_INT_BIT_XOR, FAST_OP_INT_MAX,
    FAST_OP_INT_MIN, FAST_OP_INT_MUL, ScanCfg, ieee_max_f64, ieee_min_f64,
};
use crate::rt_join_seq::invoke_closure_borrowed;
use crate::rt_shims::user_atom_id_of;

// OUTPUT-EQUIVALENCE PROOF (`RUST_STANDARDS.md §4` internal crossover):
// Every scan routed here executes a statically proved associative monoid `(M, ⊕, e)`
// over `elems[0..n]` (`i64` Add/Mul/Min/Max/BitOps, `bool` And/Or/Xor, IEEE `f64`
// Min/Max, semiring-affine `(a2, b2) ∘ (a1, b1)`, or FSM transition composition
// `T2[T1[s]]`). Both `len < PAR_SCAN_MIN_ELEMS` (`worker_count = 1`) and
// `len >= PAR_SCAN_MIN_ELEMS` (`worker_count ∈ 2..=4`) invoke the exact same
// `O(n)` Blelloch tree (`try_par_scan_canonical`, `split = max 2^k < m`), whose
// evaluation tree depends strictly on `len` and never on worker count. Associativity
// guarantees `M_k ∘ ... ∘ M_0` matches sequential left-to-right evaluation for every
// `k ∈ 0..n` in both `Inclusive` and `Exclusive` modes; overflow or non-inline values
// return `None` on both sides and fall back to arbitrary-precision `eval_linear_scan`.
// Hence both sides produce bit-for-bit identical `PamSeq` outputs for every input.
const PAR_SCAN_MIN_ELEMS: usize = 65;

const PAR_SUMMARY_AFFINE_ADD_MUL: i64 = 1;
const PAR_SUMMARY_AFFINE_MAX_ADD: i64 = 2;
const PAR_SUMMARY_AFFINE_MIN_ADD: i64 = 3;
const PAR_SUMMARY_AFFINE_OR_AND: i64 = 4;
const PAR_SUMMARY_FSM_TABLE: i64 = 5;
const MAX_FSM_STATES: usize = 64;
const TROPICAL_PROBE_M: i64 = 1i64 << 45;
const TROPICAL_SAFE_BOUND: i64 = 1i64 << 40;

struct ProbeCtx<'a> {
    c: &'a mut RtContext,
    at: &'a AtomTable,
    step_fn: Word,
    allow_atom: bool,
    require_bool: bool,
}

impl ProbeCtx<'_> {
    #[expect(unsafe_code, reason = "probing pure int scan closure")]
    unsafe fn int_step(&mut self, state: i64, elem: Word) -> Option<i64> {
        // SAFETY: Caller guarantees `step_fn` and `elem` are live in `c.heap`.
        unsafe {
            let w =
                invoke_closure_borrowed(self.c, self.at, self.step_fn, &[Word::int(state), elem]);
            let val = w.as_int();
            let _ = self.c.heap.dec_rc(w);
            val
        }
    }

    #[expect(unsafe_code, reason = "probing pure scalar scan closure")]
    unsafe fn scalar_step(&mut self, state: Word, elem: Word) -> Option<Word> {
        // SAFETY: Caller guarantees `step_fn`, `state`, and `elem` are live in `c.heap`.
        unsafe {
            let w = invoke_closure_borrowed(self.c, self.at, self.step_fn, &[state, elem]);
            let ok = if self.require_bool {
                w.as_bool().is_some()
            } else {
                w.is_scalar() && (self.allow_atom || user_atom_id_of(self.c, w).is_none())
            };
            if !ok {
                let _ = self.c.heap.dec_rc(w);
                return None;
            }
            Some(w)
        }
    }
}

/// Selects a single-worker scheduler for small scans and a deterministic
/// multi-worker (`2..=4`) heartbeat scheduler for multi-block parallel scans.
#[must_use]
pub(crate) fn scan_scheduler_config(len: usize) -> HeartbeatConfig {
    if len < PAR_SCAN_MIN_ELEMS {
        return HeartbeatConfig::default();
    }
    let workers = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(2)
        .clamp(2, 4);
    HeartbeatConfig::deterministic(workers, 1)
}

fn make_scan_scheduler(len: usize) -> Option<HeartbeatScheduler> {
    HeartbeatScheduler::new(scan_scheduler_config(len)).ok()
}

/// Executes `#parallel` Blelloch prefix scan for unboxed inline associative monoids.
#[expect(unsafe_code, reason = "allocating Blelloch output PamSeq")]
pub(crate) unsafe fn try_blelloch_fast_scan(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    init_opt: Option<Word>,
    cfg: ScanCfg,
) -> Option<Word> {
    // SAFETY: Caller guarantees every word in `elems` and `init_opt` is live in `c.heap`.
    unsafe { try_blelloch_fast_scan_with_stats(c, at, elems, init_opt, cfg).map(|(w, _)| w) }
}

/// Executes `#parallel` Blelloch prefix scan and returns `(result_word, HeartbeatStats)`.
#[expect(unsafe_code, reason = "allocating Blelloch output PamSeq")]
pub(crate) unsafe fn try_blelloch_fast_scan_with_stats(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    init_opt: Option<Word>,
    cfg: ScanCfg,
) -> Option<(Word, HeartbeatStats)> {
    // SAFETY: Caller guarantees every word in `elems` and `init_opt` is live in `c.heap`.
    unsafe {
        if elems.iter().any(|&w| user_atom_id_of(c, w).is_some()) {
            return None;
        }
        let sched = make_scan_scheduler(elems.len())?;
        let inp = DirectInput {
            elems,
            init_opt,
            cfg,
        };
        let words_opt = match cfg.fast_op {
            FAST_OP_INT_ADD | FAST_OP_INT_MUL | FAST_OP_INT_MIN | FAST_OP_INT_MAX
            | FAST_OP_INT_BIT_AND | FAST_OP_INT_BIT_OR | FAST_OP_INT_BIT_XOR => {
                blelloch_i64_scan(&sched, inp)
            }
            FAST_OP_BOOL_AND | FAST_OP_BOOL_OR | FAST_OP_BOOL_XOR => {
                let (id, f): (bool, fn(bool, bool) -> bool) = match cfg.fast_op {
                    FAST_OP_BOOL_AND => (true, |a, b| a && b),
                    FAST_OP_BOOL_OR => (false, |a, b| a || b),
                    _ => (false, |a, b| a ^ b),
                };
                run_direct(&sched, inp, id, (Word::as_bool, Word::bool), |a, b| {
                    Ok(f(a, b))
                })
            }
            FAST_OP_F64_MIN | FAST_OP_F64_MAX => {
                let (id, f): (f64, fn(f64, f64) -> f64) = if cfg.fast_op == FAST_OP_F64_MIN {
                    (f64::INFINITY, ieee_min_f64)
                } else {
                    (f64::NEG_INFINITY, ieee_max_f64)
                };
                run_direct(&sched, inp, id, (Word::as_f64, Word::f64), |a, b| {
                    Ok(f(a, b))
                })
            }
            _ => None,
        };
        let stats = sched.stats();
        sched.shutdown();
        Some((or_rt_err(at, c.heap.alloc_pam_seq(&words_opt?)), stats))
    }
}

/// Executes `#parallel` Blelloch prefix scan for semiring-affine recurrences
/// (`AddMul`, `MaxAdd`, `MinAdd`, `OrAnd`) and finite-state transition tables
/// (`|S| <= 64`), returning `None` on overflow or non-scalar states.
#[expect(unsafe_code, reason = "probing scan closure and allocating PamSeq")]
pub(crate) unsafe fn try_blelloch_summary_scan(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    step_fn: Word,
    init_opt: Option<Word>,
    cfg: ScanCfg,
    par_summary: i64,
) -> Option<Word> {
    // SAFETY: Caller guarantees `elems`, `step_fn`, and `init_opt` are live in `c.heap`.
    unsafe {
        let init = init_opt.filter(|_| cfg.has_init)?;
        if !cfg.allow_atom_acc && elems.iter().any(|&w| user_atom_id_of(c, w).is_some()) {
            return None;
        }
        let kind = scan_kind(cfg);
        let sched = make_scan_scheduler(elems.len())?;
        let mut probe = ProbeCtx {
            c,
            at,
            step_fn,
            allow_atom: cfg.allow_atom_acc,
            require_bool: (par_summary & 0xF) == PAR_SUMMARY_AFFINE_OR_AND,
        };
        let words_opt = match par_summary & 0xF {
            PAR_SUMMARY_AFFINE_ADD_MUL => {
                blelloch_affine_add_mul(&mut probe, &sched, elems, init, kind)
            }
            PAR_SUMMARY_AFFINE_MAX_ADD => {
                blelloch_affine_tropical(&mut probe, &sched, elems, init, kind, true)
            }
            PAR_SUMMARY_AFFINE_MIN_ADD => {
                blelloch_affine_tropical(&mut probe, &sched, elems, init, kind, false)
            }
            PAR_SUMMARY_AFFINE_OR_AND => {
                init.as_bool()?;
                blelloch_fsm_scan(&mut probe, &sched, elems, init, kind, 2)
            }
            PAR_SUMMARY_FSM_TABLE => {
                let max_s = usize::from(((par_summary >> 4) & 0x7F) as u8);
                blelloch_fsm_scan(&mut probe, &sched, elems, init, kind, max_s)
            }
            _ => None,
        };
        sched.shutdown();
        Some(or_rt_err(at, probe.c.heap.alloc_pam_seq(&words_opt?)))
    }
}

const fn scan_kind(cfg: ScanCfg) -> ScanKind {
    if cfg.exclusive {
        ScanKind::Exclusive
    } else {
        ScanKind::Inclusive
    }
}

type WordCodec<T> = (fn(Word) -> Option<T>, fn(T) -> Word);
type FsmTable = [u8; MAX_FSM_STATES];
type FsmTables = (Vec<Word>, Vec<FsmTable>, Vec<usize>);

#[derive(Clone, Copy)]
struct DirectInput<'a> {
    elems: &'a [Word],
    init_opt: Option<Word>,
    cfg: ScanCfg,
}

fn run_direct<T: Copy + Send + Sync>(
    sched: &HeartbeatScheduler,
    inp: DirectInput<'_>,
    id_val: T,
    codec: WordCodec<T>,
    combine: impl Fn(T, T) -> Result<T, ()> + Sync,
) -> Option<Vec<Word>> {
    let (extract, pack) = codec;
    let vals: Vec<T> = inp
        .elems
        .iter()
        .map(|&w| extract(w))
        .collect::<Option<_>>()?;
    let init_v = if inp.cfg.has_init {
        Some(inp.init_opt.and_then(extract)?)
    } else {
        None
    };
    let kind = scan_kind(inp.cfg);
    let (mut prefixes, _) =
        try_par_scan_canonical(sched, &vals, kind, &|| id_val, &|&x| Ok(x), &combine).ok()?;
    if let Some(z) = init_v {
        match kind {
            ScanKind::Exclusive => {
                prefixes[0] = z;
                for slot in &mut prefixes[1..] {
                    *slot = combine(z, *slot).ok()?;
                }
            }
            ScanKind::Inclusive => {
                for slot in &mut prefixes {
                    *slot = combine(z, *slot).ok()?;
                }
            }
        }
    }
    Some(prefixes.into_iter().map(pack).collect())
}

fn blelloch_i64_scan(sched: &HeartbeatScheduler, inp: DirectInput<'_>) -> Option<Vec<Word>> {
    let op = inp.cfg.fast_op;
    let id_val = match op {
        FAST_OP_INT_MUL => 1i64,
        FAST_OP_INT_BIT_AND => -1i64,
        FAST_OP_INT_MIN => i64::MAX,
        FAST_OP_INT_MAX => i64::MIN,
        _ => 0i64,
    };
    run_direct(
        sched,
        inp,
        id_val,
        (Word::as_int, Word::int),
        |a, b| match op {
            FAST_OP_INT_ADD => a.checked_add(b).ok_or(()),
            FAST_OP_INT_MUL => a.checked_mul(b).ok_or(()),
            FAST_OP_INT_MIN => Ok(a.min(b)),
            FAST_OP_INT_MAX => Ok(a.max(b)),
            FAST_OP_INT_BIT_AND => Ok(a & b),
            FAST_OP_INT_BIT_OR => Ok(a | b),
            _ => Ok(a ^ b),
        },
    )
}

#[expect(unsafe_code, reason = "probing AddMul affine coefficients")]
unsafe fn blelloch_affine_add_mul(
    probe: &mut ProbeCtx<'_>,
    sched: &HeartbeatScheduler,
    elems: &[Word],
    init: Word,
    kind: ScanKind,
) -> Option<Vec<Word>> {
    let s0 = init.as_int()?;
    let mut ops = Vec::with_capacity(elems.len());
    for &elem in elems {
        // SAFETY: `probe.step_fn` and `elem` are live in `probe.c.heap`.
        let b = unsafe { probe.int_step(0, elem)? };
        // SAFETY: `probe.step_fn` and `elem` are live in `probe.c.heap`.
        let f1 = unsafe { probe.int_step(1, elem)? };
        ops.push((f1.checked_sub(b)?, b));
    }
    let combine = |(a1, b1): (i64, i64), (a2, b2): (i64, i64)| -> Result<(i64, i64), ()> {
        let a = a2.checked_mul(a1).ok_or(())?;
        let b = a2
            .checked_mul(b1)
            .and_then(|t| t.checked_add(b2))
            .ok_or(())?;
        Ok((a, b))
    };
    let (prefixes, _) =
        try_par_scan_canonical(sched, &ops, kind, &|| (1i64, 0i64), &|&p| Ok(p), &combine).ok()?;
    prefixes
        .into_iter()
        .map(|(a, b)| a.checked_mul(s0)?.checked_add(b).map(Word::int))
        .collect()
}

#[expect(unsafe_code, reason = "probing tropical MaxAdd/MinAdd operators")]
unsafe fn blelloch_affine_tropical(
    probe: &mut ProbeCtx<'_>,
    sched: &HeartbeatScheduler,
    elems: &[Word],
    init: Word,
    kind: ScanKind,
    is_max: bool,
) -> Option<Vec<Word>> {
    let s0 = init.as_int()?;
    let id_b = if is_max { i64::MIN } else { i64::MAX };
    let mut ops: Vec<(i64, i64)> = Vec::with_capacity(elems.len());
    for &elem in elems {
        // SAFETY: `probe.step_fn` and `elem` are live in `probe.c.heap`.
        let y_lo = unsafe { probe.int_step(-TROPICAL_PROBE_M, elem)? };
        // SAFETY: `probe.step_fn` and `elem` are live in `probe.c.heap`.
        let y_hi = unsafe { probe.int_step(TROPICAL_PROBE_M, elem)? };
        let (a, b) = if is_max {
            (y_hi.checked_sub(TROPICAL_PROBE_M)?, y_lo)
        } else {
            (y_lo.checked_add(TROPICAL_PROBE_M)?, y_hi)
        };
        if a.abs() >= TROPICAL_SAFE_BOUND || b.abs() >= TROPICAL_SAFE_BOUND {
            return None;
        }
        ops.push((a, b));
    }
    let trop = |x: i64, y: i64| if is_max { x.max(y) } else { x.min(y) };
    let combine = |(a1, b1): (i64, i64), (a2, b2): (i64, i64)| -> Result<(i64, i64), ()> {
        let a = a1.checked_add(a2).ok_or(())?;
        let shifted = b1.checked_add(a2).ok_or(())?;
        Ok((a, trop(shifted, b2)))
    };
    let (prefixes, _) =
        try_par_scan_canonical(sched, &ops, kind, &|| (0i64, id_b), &|&p| Ok(p), &combine).ok()?;
    prefixes
        .into_iter()
        .map(|(a, b)| Some(Word::int(trop(s0.checked_add(a)?, b))))
        .collect()
}

fn intern_fsm_state(
    states: &mut Vec<Word>,
    state_ids: &mut BTreeMap<(u64, u64), u8>,
    w: Word,
    max_states: usize,
) -> Option<u8> {
    let key = (w.tag(), w.payload());
    if let Some(&id) = state_ids.get(&key) {
        return Some(id);
    }
    if states.len() >= max_states {
        return None;
    }
    let id = states.len() as u8;
    states.push(w);
    state_ids.insert(key, id);
    Some(id)
}

#[expect(unsafe_code, reason = "probing pure FSM transition tables")]
unsafe fn build_fsm_tables(
    probe: &mut ProbeCtx<'_>,
    elems: &[Word],
    init: Word,
    max_states: usize,
) -> Option<FsmTables> {
    // SAFETY: Caller guarantees `init` is live in `probe.c.heap`.
    let init_bad_atom = !probe.allow_atom && unsafe { user_atom_id_of(probe.c, init).is_some() };
    if !init.is_scalar() || init_bad_atom || max_states == 0 || max_states > MAX_FSM_STATES {
        return None;
    }
    let mut states = vec![init];
    let mut state_ids = BTreeMap::from([((init.tag(), init.payload()), 0u8)]);
    let mut expanded = 1usize;
    let (mut sym_words, mut sym_tables) = (Vec::new(), Vec::new());
    let mut sym_ids: BTreeMap<(u64, u64), usize> = BTreeMap::new();
    let mut elem_sym_ids = Vec::with_capacity(elems.len());
    for &elem in elems {
        if elem.is_scalar()
            && let Some(&sid) = sym_ids.get(&(elem.tag(), elem.payload()))
        {
            elem_sym_ids.push(sid);
            continue;
        }
        let sid = sym_tables.len();
        sym_words.push(elem);
        sym_tables.push([0u8; MAX_FSM_STATES]);
        if elem.is_scalar() {
            sym_ids.insert((elem.tag(), elem.payload()), sid);
        }
        let mut s = 0usize;
        while s < states.len() {
            // SAFETY: `probe.step_fn`, `states[s]`, and `elem` are live in `probe.c.heap`.
            let nw = unsafe { probe.scalar_step(states[s], elem)? };
            sym_tables[sid][s] = intern_fsm_state(&mut states, &mut state_ids, nw, max_states)?;
            s += 1;
        }
        while expanded < states.len() {
            let st = expanded;
            expanded += 1;
            let sw = states[st];
            for prev in 0..sym_tables.len() {
                // SAFETY: `probe.step_fn`, `sw`, and `sym_words[prev]` are live in `probe.c.heap`.
                let nw = unsafe { probe.scalar_step(sw, sym_words[prev])? };
                sym_tables[prev][st] =
                    intern_fsm_state(&mut states, &mut state_ids, nw, max_states)?;
            }
        }
        elem_sym_ids.push(sid);
    }
    Some((states, sym_tables, elem_sym_ids))
}

#[expect(unsafe_code, reason = "probing FSM tables before Blelloch scan")]
unsafe fn blelloch_fsm_scan(
    probe: &mut ProbeCtx<'_>,
    sched: &HeartbeatScheduler,
    elems: &[Word],
    init: Word,
    kind: ScanKind,
    max_states: usize,
) -> Option<Vec<Word>> {
    // SAFETY: Caller guarantees `elems`, `probe.step_fn`, and `init` are live in `probe.c.heap`.
    let (states, sym_tables, elem_sym_ids) =
        unsafe { build_fsm_tables(probe, elems, init, max_states)? };
    let n_states = states.len();
    let mut id_table = [0u8; MAX_FSM_STATES];
    for (s, slot) in id_table.iter_mut().take(n_states).enumerate() {
        *slot = s as u8;
    }
    let combine = |l: FsmTable, r: FsmTable| -> FsmTable {
        let mut out = [0u8; MAX_FSM_STATES];
        for s in 0..n_states {
            out[s] = r[usize::from(l[s])];
        }
        out
    };
    let prefixes = par_scan_canonical(
        sched,
        &elem_sym_ids,
        kind,
        &|| id_table,
        &|&sid| sym_tables[sid],
        &combine,
    );
    Some(
        prefixes
            .into_iter()
            .map(|t| states[usize::from(t[0])])
            .collect(),
    )
}
