//! C-ABI (`extern "C"`) runtime entrypoints for cross-port `RetainedPort`
//! (`retain` / `patch` / `invoke` / `release` / `submit_imm`) backed by
//! [`crate::retained_port::RetainedHandlePool`] with deterministic zero-leak teardown.

use crate::retained_port::{
    HandleId, PortId, PortRetentionAction, PortRetentionProfile, PortSafety, RetainedHandlePool,
    RetainedKey, RetainedPortAdapter, RetainedPortError, WaveDispatchKind, hash_port_payload,
};

const ABI_PORT_STATIC_TAG: &[u8] = b"zed.rt.abi_retained.static.v1";
const ABI_PORT_DYN_TAG: &[u8] = b"zed.rt.abi_retained.dyn.v1";

#[derive(Clone, Copy)]
struct AbiStaticPayload {
    key_lo: u64,
    key_hi: u64,
    cost: u64,
}

#[derive(Clone, Copy)]
struct AbiDynPayload {
    hash_lo: u64,
    hash_hi: u64,
    dyn_val: i64,
}

struct AbiPortSlot {
    static_mix: i64,
    dyn_val: i64,
    active: bool,
}

struct AbiRetainedAdapter {
    port_id: PortId,
    slots: Vec<AbiPortSlot>,
    live: usize,
}

impl AbiRetainedAdapter {
    fn new(port_id: PortId) -> Self {
        Self {
            port_id,
            slots: Vec::new(),
            live: 0,
        }
    }

    const fn static_mix(s: AbiStaticPayload) -> i64 {
        (s.key_lo ^ s.key_hi.rotate_left(17)) as i64
    }

    const fn eval_commutation(static_mix: i64, dyn_val: i64, hot_arg: i64) -> i64 {
        static_mix
            .wrapping_add(dyn_val.wrapping_mul(31))
            .wrapping_add(hot_arg)
    }
}

impl RetainedPortAdapter for AbiRetainedAdapter {
    type StaticPayload = AbiStaticPayload;
    type DynamicPayload = AbiDynPayload;
    type HotPayload = i64;
    type Output = i64;

    fn port_id(&self) -> PortId {
        self.port_id
    }

    fn is_verified(&self) -> bool {
        true
    }

    fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32] {
        let mut buf = [0u8; 16];
        buf[..8].copy_from_slice(&s.key_lo.to_le_bytes());
        buf[8..].copy_from_slice(&s.key_hi.to_le_bytes());
        hash_port_payload(ABI_PORT_STATIC_TAG, &buf)
    }

    fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32] {
        let mut buf = [0u8; 24];
        buf[..8].copy_from_slice(&d.hash_lo.to_le_bytes());
        buf[8..16].copy_from_slice(&d.hash_hi.to_le_bytes());
        buf[16..].copy_from_slice(&d.dyn_val.to_le_bytes());
        hash_port_payload(ABI_PORT_DYN_TAG, &buf)
    }

    fn resource_cost(&self, s: &Self::StaticPayload) -> u64 {
        s.cost.max(1)
    }

    fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError> {
        let idx = self.slots.len() as u64;
        self.slots.push(AbiPortSlot {
            static_mix: Self::static_mix(*s),
            dyn_val: 0,
            active: true,
        });
        self.live += 1;
        Ok(HandleId(idx + 1))
    }

    fn patch(&mut self, h: HandleId, d: &Self::DynamicPayload) -> Result<(), RetainedPortError> {
        let Some(slot) =
            h.0.checked_sub(1)
                .and_then(|i| self.slots.get_mut(i as usize))
        else {
            return Err(RetainedPortError::UnknownHandle(h));
        };
        if !slot.active {
            return Err(RetainedPortError::HandleAlreadyReleased(h));
        }
        slot.dyn_val = d.dyn_val;
        Ok(())
    }

    fn invoke(&mut self, h: HandleId, hot: &Self::HotPayload) -> Result<i64, RetainedPortError> {
        let Some(slot) = h.0.checked_sub(1).and_then(|i| self.slots.get(i as usize)) else {
            return Err(RetainedPortError::UnknownHandle(h));
        };
        if !slot.active {
            return Err(RetainedPortError::HandleAlreadyReleased(h));
        }
        Ok(Self::eval_commutation(slot.static_mix, slot.dyn_val, *hot))
    }

    fn release(&mut self, h: HandleId) -> Result<(), RetainedPortError> {
        let Some(slot) =
            h.0.checked_sub(1)
                .and_then(|i| self.slots.get_mut(i as usize))
        else {
            return Err(RetainedPortError::UnknownHandle(h));
        };
        if !slot.active {
            return Err(RetainedPortError::HandleAlreadyReleased(h));
        }
        slot.active = false;
        self.live = self.live.saturating_sub(1);
        Ok(())
    }

    fn submit_immediate(
        &mut self,
        s: &Self::StaticPayload,
        d: &Self::DynamicPayload,
        hot: &Self::HotPayload,
    ) -> Result<i64, RetainedPortError> {
        Ok(Self::eval_commutation(
            Self::static_mix(*s),
            d.dyn_val,
            *hot,
        ))
    }

    fn live_handles(&self) -> usize {
        self.live
    }
}

/// Explicit per-port retained-handle pool exposed across C-ABI (zero global state).
pub struct RtRetainedPortPool {
    pool: RetainedHandlePool<AbiRetainedAdapter>,
    /// Direct `O(1)` dense table indexed by `handle_token - 1` (zero tree allocations).
    by_handle: Vec<Option<RetainedKey>>,
}

impl RtRetainedPortPool {
    fn new(port_id: u32, budget: u64, mem_weight: u64, max_untrusted: usize) -> Self {
        let profile = PortRetentionProfile::custom(budget, mem_weight, max_untrusted);
        Self {
            pool: RetainedHandlePool::new(AbiRetainedAdapter::new(PortId(port_id)), profile),
            by_handle: Vec::new(),
        }
    }
}

/// Allocates a bounded cross-port [`RtRetainedPortPool`] for `port_id`.
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI retained-port pool constructor"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_retained_port_new(
    port_id: u32,
    resource_budget: u64,
    mem_weight: u64,
    max_untrusted: usize,
) -> *mut RtRetainedPortPool {
    Box::into_raw(Box::new(RtRetainedPortPool::new(
        port_id,
        resource_budget,
        mem_weight,
        max_untrusted,
    )))
}

/// Retains a lower-stratum static payload (`safety`: `0=Clean`, `1=Untrusted`, `2=Secret`).
/// Returns a positive handle token on success, or `0` on secret refusal / budget spill.
///
/// # Safety
/// `pool` must be null or an exclusively borrowed pointer from [`zed_rt_retained_port_new`].
#[expect(unsafe_code, reason = "C-ABI retained-port retain entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_retained_port_retain(
    pool: *mut RtRetainedPortPool,
    static_key_lo: u64,
    static_key_hi: u64,
    resource_cost: u64,
    safety: u8,
) -> u64 {
    // SAFETY: Caller guarantees exclusive borrow of `pool`.
    let Some(p) = (unsafe { pool.as_mut() }) else {
        return 0;
    };
    let port_safety = match safety {
        0 => PortSafety::Clean,
        1 => PortSafety::Untrusted,
        _ => PortSafety::SecretOrCryptosafe,
    };
    let payload = AbiStaticPayload {
        key_lo: static_key_lo,
        key_hi: static_key_hi,
        cost: resource_cost.max(1),
    };
    match p.pool.retain_init_once(&payload, port_safety) {
        Ok(Some(key)) => {
            p.by_handle.push(Some(key));
            p.by_handle.len() as u64
        }
        Ok(None) | Err(_) => 0,
    }
}

/// Patches and invokes a retained handle token in one `O(1)` wave dispatch.
///
/// Writes dispatch code to `out_kind` (`0=Immediate/Error`, `1=Patched`, `2=EarlyCutoff`).
///
/// # Safety
/// `pool` must be null or exclusively borrowed; `out_kind` must be null or writable.
#[expect(
    unsafe_code,
    reason = "C-ABI retained-port patch+invoke wave entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_retained_port_wave(
    pool: *mut RtRetainedPortPool,
    handle_token: u64,
    dyn_hash_lo: u64,
    dyn_hash_hi: u64,
    dyn_val: i64,
    hot_arg: i64,
    out_kind: *mut u8,
) -> i64 {
    // SAFETY: `out_kind` is checked for null before writing.
    let write_kind = |k: u8| {
        if !out_kind.is_null() {
            // SAFETY: caller verified `out_kind` is a valid non-null aligned out-pointer.
            unsafe { *out_kind = k };
        }
    };
    write_kind(0);
    // SAFETY: Caller guarantees exclusive borrow of `pool`.
    let Some(p) = (unsafe { pool.as_mut() }) else {
        return 0;
    };
    let Some(&Some(key)) = handle_token
        .checked_sub(1)
        .and_then(|i| p.by_handle.get(i as usize))
    else {
        return 0;
    };
    let d = AbiDynPayload {
        hash_lo: dyn_hash_lo,
        hash_hi: dyn_hash_hi,
        dyn_val,
    };
    match p.pool.dispatch_retained_key(key, &d, &hot_arg) {
        Ok(Some(out)) => {
            let code = match out.kind {
                WaveDispatchKind::RetainedHitEarlyCutoff => 2,
                WaveDispatchKind::RetainedHitPatched | WaveDispatchKind::RetainedMiss => 1,
                WaveDispatchKind::Immediate => 0,
            };
            write_kind(code);
            out.output
        }
        Ok(None) | Err(_) => 0,
    }
}

/// Immediate-mode oracle matching [`zed_rt_retained_port_wave`] bit-for-bit (Commutation Law).
///
/// # Safety
/// `pool` must be null or exclusively borrowed.
#[expect(
    unsafe_code,
    reason = "C-ABI retained-port immediate fallback entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_retained_port_submit_imm(
    pool: *mut RtRetainedPortPool,
    static_key_lo: u64,
    static_key_hi: u64,
    dyn_hash_lo: u64,
    dyn_hash_hi: u64,
    dyn_val: i64,
    hot_arg: i64,
) -> i64 {
    // SAFETY: Caller guarantees exclusive borrow of `pool`.
    let Some(p) = (unsafe { pool.as_mut() }) else {
        return 0;
    };
    let s = AbiStaticPayload {
        key_lo: static_key_lo,
        key_hi: static_key_hi,
        cost: 1,
    };
    let d = AbiDynPayload {
        hash_lo: dyn_hash_lo,
        hash_hi: dyn_hash_hi,
        dyn_val,
    };
    p.pool
        .dispatch_wave(
            &s,
            &d,
            &hot_arg,
            PortSafety::Clean,
            PortRetentionAction::SubmitImmediate,
        )
        .map_or(0, |o| o.output)
}

/// Releases a single retained handle token (`1` = released, `0` = unknown/already released).
///
/// # Safety
/// `pool` must be null or exclusively borrowed.
#[expect(unsafe_code, reason = "C-ABI retained-port release entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_retained_port_release(
    pool: *mut RtRetainedPortPool,
    handle_token: u64,
) -> u8 {
    // SAFETY: Caller guarantees exclusive borrow of `pool`.
    let Some(p) = (unsafe { pool.as_mut() }) else {
        return 0;
    };
    let Some(key) = handle_token
        .checked_sub(1)
        .and_then(|i| p.by_handle.get_mut(i as usize))
        .and_then(Option::take)
    else {
        return 0;
    };
    u8::from(p.pool.invalidate_key(key).unwrap_or(false))
}

/// Returns the number of live external handles owned by `pool` (`0` if null).
///
/// # Safety
/// `pool` must be null or a valid live pointer from [`zed_rt_retained_port_new`].
#[expect(unsafe_code, reason = "C-ABI retained-port live handle count query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_retained_port_live_handles(
    pool: *const RtRetainedPortPool,
) -> usize {
    // SAFETY: Caller guarantees `pool` is null or live.
    unsafe { pool.as_ref() }.map_or(0, |p| p.pool.live_handles())
}

/// Drains and releases all remaining retained handles and frees `pool` (`0` handles remain).
///
/// # Safety
/// `pool` must be null or a live pointer from [`zed_rt_retained_port_new`] freed once.
#[expect(unsafe_code, reason = "C-ABI retained-port pool teardown")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_retained_port_free(pool: *mut RtRetainedPortPool) -> usize {
    if pool.is_null() {
        return 0;
    }
    // SAFETY: `pool` was returned by `zed_rt_retained_port_new` and is freed once.
    let mut boxed = unsafe { Box::from_raw(pool) };
    boxed.by_handle.clear();
    boxed.pool.release_all().unwrap_or(0)
}
