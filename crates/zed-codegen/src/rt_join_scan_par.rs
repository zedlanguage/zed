//! Parallel Blelloch up-sweep / down-sweep fast path for `#parallel`
//! associative prefix scans over `zed_rt::par_fold::try_par_scan_canonical`.
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::heartbeat::{HeartbeatConfig, HeartbeatScheduler};
use zed_rt::par_fold::{ScanKind, try_par_scan_canonical};
use zed_rt::{RtContext, Word};

use crate::abi_map::AtomTable;
use crate::rt_coll::or_rt_err;
use crate::rt_join_scan::{
    FAST_OP_BOOL_AND, FAST_OP_BOOL_OR, FAST_OP_BOOL_XOR, FAST_OP_F64_MAX, FAST_OP_F64_MIN,
    FAST_OP_INT_ADD, FAST_OP_INT_BIT_AND, FAST_OP_INT_BIT_OR, FAST_OP_INT_BIT_XOR, FAST_OP_INT_MAX,
    FAST_OP_INT_MIN, FAST_OP_INT_MUL, ScanCfg, ieee_max_f64, ieee_min_f64,
};
use crate::rt_shims::user_atom_id_of;

/// Executes `#parallel` Blelloch prefix scan via `zed_rt::par_fold::try_par_scan_canonical`
/// for unboxed inline associative monoids (`i64`, `bool`, IEEE `f64` min/max).
#[expect(
    unsafe_code,
    reason = "allocating Blelloch scan output PamSeq in RtHeap"
)]
pub(crate) unsafe fn try_blelloch_fast_scan(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    init_opt: Option<Word>,
    cfg: ScanCfg,
) -> Option<Word> {
    // SAFETY: Caller guarantees every word in `elems` and `init_opt` is live in `c.heap`.
    unsafe {
        if elems.iter().any(|&w| user_atom_id_of(c, w).is_some()) {
            return None;
        }
        let kind = if cfg.exclusive {
            ScanKind::Exclusive
        } else {
            ScanKind::Inclusive
        };
        let sched = HeartbeatScheduler::new(HeartbeatConfig::default()).ok()?;
        let words: Vec<Word> = match cfg.fast_op {
            FAST_OP_INT_ADD | FAST_OP_INT_MUL | FAST_OP_INT_MIN | FAST_OP_INT_MAX
            | FAST_OP_INT_BIT_AND | FAST_OP_INT_BIT_OR | FAST_OP_INT_BIT_XOR => {
                blelloch_i64_scan(&sched, elems, init_opt, cfg, kind)?
            }
            FAST_OP_BOOL_AND | FAST_OP_BOOL_OR | FAST_OP_BOOL_XOR => {
                blelloch_bool_scan(&sched, elems, init_opt, cfg, kind)?
            }
            FAST_OP_F64_MIN | FAST_OP_F64_MAX => {
                blelloch_f64_minmax_scan(&sched, elems, init_opt, cfg, kind)?
            }
            _ => return None,
        };
        Some(or_rt_err(at, c.heap.alloc_pam_seq(&words)))
    }
}

fn apply_init_prefix<T: Copy>(
    prefixes: &mut [T],
    init_v: Option<T>,
    kind: ScanKind,
    combine: impl Fn(T, T) -> Result<T, ()>,
) -> Option<()> {
    let Some(z) = init_v else {
        return Some(());
    };
    match kind {
        ScanKind::Exclusive => {
            prefixes[0] = z;
            for slot in &mut prefixes[1..] {
                *slot = combine(z, *slot).ok()?;
            }
        }
        ScanKind::Inclusive => {
            for slot in prefixes {
                *slot = combine(z, *slot).ok()?;
            }
        }
    }
    Some(())
}

fn blelloch_i64_scan(
    sched: &HeartbeatScheduler,
    elems: &[Word],
    init_opt: Option<Word>,
    cfg: ScanCfg,
    kind: ScanKind,
) -> Option<Vec<Word>> {
    let mut nums = Vec::with_capacity(elems.len());
    for &w in elems {
        nums.push(w.as_int()?);
    }
    let init_v = if cfg.has_init {
        Some(init_opt?.as_int()?)
    } else {
        None
    };
    let op = cfg.fast_op;
    let id_val = match op {
        FAST_OP_INT_MUL => 1i64,
        FAST_OP_INT_BIT_AND => -1i64,
        FAST_OP_INT_MIN => i64::MAX,
        FAST_OP_INT_MAX => i64::MIN,
        _ => 0i64,
    };
    let combine = |a: i64, b: i64| -> Result<i64, ()> {
        match op {
            FAST_OP_INT_ADD => a.checked_add(b).ok_or(()),
            FAST_OP_INT_MUL => a.checked_mul(b).ok_or(()),
            FAST_OP_INT_MIN => Ok(a.min(b)),
            FAST_OP_INT_MAX => Ok(a.max(b)),
            FAST_OP_INT_BIT_AND => Ok(a & b),
            FAST_OP_INT_BIT_OR => Ok(a | b),
            _ => Ok(a ^ b),
        }
    };
    let (mut prefixes, _) =
        try_par_scan_canonical(sched, &nums, kind, &|| id_val, &|&x| Ok(x), &combine).ok()?;
    apply_init_prefix(&mut prefixes, init_v, kind, combine)?;
    Some(prefixes.into_iter().map(Word::int).collect())
}

fn blelloch_bool_scan(
    sched: &HeartbeatScheduler,
    elems: &[Word],
    init_opt: Option<Word>,
    cfg: ScanCfg,
    kind: ScanKind,
) -> Option<Vec<Word>> {
    let mut vals = Vec::with_capacity(elems.len());
    for &w in elems {
        vals.push(w.as_bool()?);
    }
    let init_v = if cfg.has_init {
        Some(init_opt?.as_bool()?)
    } else {
        None
    };
    let op = cfg.fast_op;
    let id_val = op == FAST_OP_BOOL_AND;
    let combine = |a: bool, b: bool| -> Result<bool, ()> {
        match op {
            FAST_OP_BOOL_AND => Ok(a && b),
            FAST_OP_BOOL_OR => Ok(a || b),
            _ => Ok(a ^ b),
        }
    };
    let (mut prefixes, _) =
        try_par_scan_canonical(sched, &vals, kind, &|| id_val, &|&x| Ok(x), &combine).ok()?;
    apply_init_prefix(&mut prefixes, init_v, kind, combine)?;
    Some(prefixes.into_iter().map(Word::bool).collect())
}

fn blelloch_f64_minmax_scan(
    sched: &HeartbeatScheduler,
    elems: &[Word],
    init_opt: Option<Word>,
    cfg: ScanCfg,
    kind: ScanKind,
) -> Option<Vec<Word>> {
    let mut vals = Vec::with_capacity(elems.len());
    for &w in elems {
        vals.push(w.as_f64()?);
    }
    let init_v = if cfg.has_init {
        Some(init_opt?.as_f64()?)
    } else {
        None
    };
    let is_min = cfg.fast_op == FAST_OP_F64_MIN;
    let id_val = if is_min {
        f64::INFINITY
    } else {
        f64::NEG_INFINITY
    };
    let combine = |a: f64, b: f64| -> Result<f64, ()> {
        Ok(if is_min {
            ieee_min_f64(a, b)
        } else {
            ieee_max_f64(a, b)
        })
    };
    let (mut prefixes, _) =
        try_par_scan_canonical(sched, &vals, kind, &|| id_val, &|&x| Ok(x), &combine).ok()?;
    apply_init_prefix(&mut prefixes, init_v, kind, combine)?;
    Some(prefixes.into_iter().map(Word::f64).collect())
}
