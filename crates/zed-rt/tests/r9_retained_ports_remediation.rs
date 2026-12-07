//! Audit-18 remediation regression suite for `zed_rt::retained_port`:
//! - Moved fault-propagation & unconditional `Drop` spy test (keeps `r9_retained_ports.rs < 1,000` LOC)
//! - `P1-10`: failed adapter `release` during eviction is queued and retried in `release_all` / `Drop`
//! - `P1-11`: `RetainedPortAdapter::is_verified` has no default `true`; unverified adapters fail closed

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::error::Error;
use std::rc::Rc;

use zed_rt::retained_port::{
    DomDynamicAttrs, DomHotCursor, DomPortAdapter, DomRenderOutput, DomStaticNode, DomTemplate,
    GpuPortAdapter, HandleId, PortId, PortRetentionAction, PortRetentionProfile, PortSafety,
    RetainedHandlePool, RetainedPortAdapter, RetainedPortError, SqlPortAdapter, WaveDispatchKind,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_dom_template(template_id: u32, node_count: usize) -> DomTemplate {
    let static_nodes = (0..node_count)
        .map(|i| DomStaticNode {
            tag_id: (i % 7) as u32 + 1,
            base_width: 100 + (i as i64 * 4),
            base_height: 24 + (i as i64 * 2),
            style_hash: 0x1234_5678 ^ (i as u64),
        })
        .collect();
    DomTemplate {
        template_id,
        static_nodes,
    }
}

struct DropSpyAdapter {
    inner: DomPortAdapter,
    live_mirror: Rc<Cell<usize>>,
    verified: Rc<Cell<bool>>,
    fail_op: Rc<Cell<u8>>,
}

impl RetainedPortAdapter for DropSpyAdapter {
    type StaticPayload = DomTemplate;
    type DynamicPayload = DomDynamicAttrs;
    type HotPayload = DomHotCursor;
    type Output = DomRenderOutput;

    fn port_id(&self) -> PortId {
        self.inner.port_id()
    }
    fn is_verified(&self) -> bool {
        self.verified.get()
    }
    fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32] {
        self.inner.static_digest(s)
    }
    fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32] {
        self.inner.dynamic_digest(d)
    }
    fn resource_cost(&self, s: &Self::StaticPayload) -> u64 {
        self.inner.resource_cost(s)
    }
    fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError> {
        if self.fail_op.get() == 1 {
            return Err(RetainedPortError::UnknownHandle(HandleId(1)));
        }
        let id = self.inner.retain(s)?;
        self.live_mirror.set(self.inner.live_handles());
        Ok(id)
    }
    fn patch(&mut self, h: HandleId, d: &DomDynamicAttrs) -> Result<(), RetainedPortError> {
        if self.fail_op.get() == 2 {
            return Err(RetainedPortError::UnknownHandle(h));
        }
        self.inner.patch(h, d)
    }
    fn invoke(
        &mut self,
        h: HandleId,
        hot: &DomHotCursor,
    ) -> Result<Self::Output, RetainedPortError> {
        if self.fail_op.get() == 3 {
            return Err(RetainedPortError::UnknownHandle(h));
        }
        self.inner.invoke(h, hot)
    }
    fn release(&mut self, h: HandleId) -> Result<(), RetainedPortError> {
        self.inner.release(h)?;
        self.live_mirror.set(self.inner.live_handles());
        let code = self.fail_op.get();
        if code == 4 || code == 6 {
            if code == 6 {
                self.fail_op.set(0);
            }
            return Err(RetainedPortError::UnknownHandle(h));
        }
        Ok(())
    }
    fn submit_immediate(
        &mut self,
        s: &DomTemplate,
        d: &DomDynamicAttrs,
        hot: &DomHotCursor,
    ) -> Result<Self::Output, RetainedPortError> {
        if self.fail_op.get() == 5 {
            return Err(RetainedPortError::UnknownHandle(HandleId(5)));
        }
        self.inner.submit_immediate(s, d, hot)
    }
    fn live_handles(&self) -> usize {
        self.inner.live_handles()
    }
}

struct FlakyReleaseAdapter {
    inner: DomPortAdapter,
    fail_next_release: bool,
    live_mirror: Rc<Cell<usize>>,
}

impl RetainedPortAdapter for FlakyReleaseAdapter {
    type StaticPayload = DomTemplate;
    type DynamicPayload = DomDynamicAttrs;
    type HotPayload = DomHotCursor;
    type Output = DomRenderOutput;

    fn port_id(&self) -> PortId {
        self.inner.port_id()
    }
    fn is_verified(&self) -> bool {
        true
    }
    fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32] {
        self.inner.static_digest(s)
    }
    fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32] {
        self.inner.dynamic_digest(d)
    }
    fn resource_cost(&self, s: &Self::StaticPayload) -> u64 {
        self.inner.resource_cost(s)
    }
    fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError> {
        let h = self.inner.retain(s)?;
        self.live_mirror.set(self.inner.live_handles());
        Ok(h)
    }
    fn patch(&mut self, h: HandleId, d: &DomDynamicAttrs) -> Result<(), RetainedPortError> {
        self.inner.patch(h, d)
    }
    fn invoke(
        &mut self,
        h: HandleId,
        hot: &DomHotCursor,
    ) -> Result<Self::Output, RetainedPortError> {
        self.inner.invoke(h, hot)
    }
    fn release(&mut self, h: HandleId) -> Result<(), RetainedPortError> {
        if self.fail_next_release {
            self.fail_next_release = false;
            return Err(RetainedPortError::UnknownHandle(h));
        }
        self.inner.release(h)?;
        self.live_mirror.set(self.inner.live_handles());
        Ok(())
    }
    fn submit_immediate(
        &mut self,
        s: &DomTemplate,
        d: &DomDynamicAttrs,
        hot: &DomHotCursor,
    ) -> Result<Self::Output, RetainedPortError> {
        self.inner.submit_immediate(s, d, hot)
    }
    fn live_handles(&self) -> usize {
        self.inner.live_handles()
    }
}

struct UnverifiedAdapter(DomPortAdapter);

impl RetainedPortAdapter for UnverifiedAdapter {
    type StaticPayload = DomTemplate;
    type DynamicPayload = DomDynamicAttrs;
    type HotPayload = DomHotCursor;
    type Output = DomRenderOutput;

    fn port_id(&self) -> PortId {
        self.0.port_id()
    }
    fn is_verified(&self) -> bool {
        false
    }
    fn static_digest(&self, s: &Self::StaticPayload) -> [u8; 32] {
        self.0.static_digest(s)
    }
    fn dynamic_digest(&self, d: &Self::DynamicPayload) -> [u8; 32] {
        self.0.dynamic_digest(d)
    }
    fn resource_cost(&self, s: &Self::StaticPayload) -> u64 {
        self.0.resource_cost(s)
    }
    fn retain(&mut self, s: &Self::StaticPayload) -> Result<HandleId, RetainedPortError> {
        self.0.retain(s)
    }
    fn patch(&mut self, h: HandleId, d: &DomDynamicAttrs) -> Result<(), RetainedPortError> {
        self.0.patch(h, d)
    }
    fn invoke(
        &mut self,
        h: HandleId,
        hot: &DomHotCursor,
    ) -> Result<Self::Output, RetainedPortError> {
        self.0.invoke(h, hot)
    }
    fn release(&mut self, h: HandleId) -> Result<(), RetainedPortError> {
        self.0.release(h)
    }
    fn submit_immediate(
        &mut self,
        s: &DomTemplate,
        d: &DomDynamicAttrs,
        hot: &DomHotCursor,
    ) -> Result<Self::Output, RetainedPortError> {
        self.0.submit_immediate(s, d, hot)
    }
    fn live_handles(&self) -> usize {
        self.0.live_handles()
    }
}

fn run_spy_fault_phase_one(
    dp: &mut RetainedHandlePool<DropSpyAdapter>,
    spy_fail: &Cell<u8>,
    tpls: [&DomTemplate; 3],
    d1: &DomDynamicAttrs,
    d2: &DomDynamicAttrs,
    hot: &DomHotCursor,
) -> Result<zed_rt::retained_port::RetainedKey, Box<dyn Error>> {
    let [t1, u1, u2] = tpls;
    let k_spy = dp.retain_init_once(t1, PortSafety::Clean)?.ok_or("k")?;
    assert_eq!(dp.retain_init_once(t1, PortSafety::Clean)?, Some(k_spy));
    let _ = dp.retain_init_once(u1, PortSafety::Untrusted)?;
    let wave = |p: &mut RetainedHandlePool<DropSpyAdapter>, s, saf| {
        p.dispatch_wave(s, d1, hot, saf, PortRetentionAction::RetainPortInitOnce)
    };
    spy_fail.set(1);
    assert!(dp.retain_init_once(u2, PortSafety::Untrusted).is_err());
    spy_fail.set(0);
    let _ = dp.retain_init_once(u1, PortSafety::Untrusted)?;
    spy_fail.set(1);
    assert!(wave(dp, u2, PortSafety::Untrusted).is_err());
    spy_fail.set(2);
    assert!(dp.dispatch_retained_key(k_spy, d2, hot).is_err());
    spy_fail.set(0);
    assert!(dp.dispatch_retained_key(k_spy, d1, hot)?.is_some());
    spy_fail.set(3);
    assert!(dp.dispatch_retained_key(k_spy, d1, hot).is_err());
    spy_fail.set(5);
    assert!(wave(dp, t1, PortSafety::SecretOrCryptosafe).is_err());
    spy_fail.set(0);
    let _ = dp.retain_init_once(u1, PortSafety::Untrusted)?;
    spy_fail.set(4);
    assert!(dp.retain_init_once(u2, PortSafety::Untrusted).is_err());
    spy_fail.set(0);
    let _ = dp.retain_init_once(u1, PortSafety::Untrusted)?;
    spy_fail.set(4);
    assert!(wave(dp, u2, PortSafety::Untrusted).is_err());
    assert!(dp.invalidate_key(k_spy).is_err());
    spy_fail.set(0);
    Ok(k_spy)
}

#[test]
fn drop_spy_fault_propagation_and_unconditional_drop_teardown() -> TestRes {
    let (t1, u1, u2, huge) = (
        build_dom_template(1, 4),
        build_dom_template(100, 4),
        build_dom_template(101, 4),
        build_dom_template(500, 64),
    );
    let d1 = DomDynamicAttrs {
        theme_scale: 1,
        scroll_offset: 0,
        visible_flags: 1,
    };
    let d2 = DomDynamicAttrs {
        theme_scale: 2,
        scroll_offset: 8,
        visible_flags: 3,
    };
    let hot = DomHotCursor {
        cursor_x: 1,
        cursor_y: 2,
        hover_slot: 0,
    };
    let (spy_live, spy_verified, spy_fail) = (
        Rc::new(Cell::new(0usize)),
        Rc::new(Cell::new(false)),
        Rc::new(Cell::new(0u8)),
    );
    {
        let mut dp = RetainedHandlePool::new(
            DropSpyAdapter {
                inner: DomPortAdapter::new(PortId(55)),
                live_mirror: Rc::clone(&spy_live),
                verified: Rc::clone(&spy_verified),
                fail_op: Rc::clone(&spy_fail),
            },
            PortRetentionProfile::custom(256, 1, 2),
        );
        assert_eq!(dp.retain_init_once(&t1, PortSafety::Clean)?, None);
        spy_verified.set(true);
        assert_eq!(
            dp.retain_init_once(&t1, PortSafety::SecretOrCryptosafe),
            Err(RetainedPortError::SecretRetentionForbidden)
        );
        assert_eq!(dp.retain_init_once(&huge, PortSafety::Clean)?, None);
        let _ = run_spy_fault_phase_one(&mut dp, &spy_fail, [&t1, &u1, &u2], &d1, &d2, &hot)?;
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        let _ = dp.retain_init_once(&u2, PortSafety::Untrusted)?;
        spy_fail.set(4);
        assert!(
            dp.set_profile(PortRetentionProfile::custom(128, 1, 1))
                .is_err()
        );
        spy_fail.set(0);
        dp.set_profile(PortRetentionProfile::custom(256, 1, 2))?;
        let _ = dp.retain_init_once(&t1, PortSafety::Clean)?;
        assert_eq!(spy_live.get(), 2);
        spy_fail.set(6);
        assert!(dp.release_all().is_err());
        assert_eq!((dp.live_handles(), spy_live.get()), (0, 0));
        let _ = dp.retain_init_once(&t1, PortSafety::Clean)?;
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        spy_fail.set(4);
        assert!(dp.release_all().is_err());
        assert_eq!(spy_live.get(), 0);
        spy_fail.set(0);
        let _ = dp.retain_init_once(&t1, PortSafety::Clean)?;
        let _ = dp.retain_init_once(&u1, PortSafety::Untrusted)?;
        assert_eq!(spy_live.get(), 2);
        spy_fail.set(6);
    }
    assert_eq!(spy_live.get(), 0);
    Ok(())
}

#[test]
fn p1_10_failed_release_queued_and_retried_in_release_all_and_drop() -> TestRes {
    let (t1, t2) = (build_dom_template(1, 4), build_dom_template(2, 4));
    let live_mirror = Rc::new(Cell::new(0usize));
    let mut pool = RetainedHandlePool::new(
        FlakyReleaseAdapter {
            inner: DomPortAdapter::new(PortId(77)),
            fail_next_release: true,
            live_mirror: Rc::clone(&live_mirror),
        },
        PortRetentionProfile::custom(128, 1, 2),
    );
    let _ = pool.retain_init_once(&t1, PortSafety::Clean)?.ok_or("t1")?;
    assert_eq!(live_mirror.get(), 1);
    assert!(pool.retain_init_once(&t2, PortSafety::Clean).is_err());
    assert_eq!(live_mirror.get(), 1);
    let _ = pool.release_all()?;
    assert_eq!(live_mirror.get(), 0);
    assert_eq!(pool.adapter().live_handles(), 0);
    Ok(())
}

#[test]
fn p1_11_unverified_adapter_fails_closed_and_builtins_explicitly_verified() -> TestRes {
    assert!(DomPortAdapter::new(PortId(1)).is_verified());
    assert!(GpuPortAdapter::new(PortId(2)).is_verified());
    assert!(SqlPortAdapter::new(PortId(3)).is_verified());

    let mut pool = RetainedHandlePool::new(
        UnverifiedAdapter(DomPortAdapter::new(PortId(88))),
        PortRetentionProfile::balanced(),
    );
    let tpl = build_dom_template(1, 4);
    let attrs = DomDynamicAttrs {
        theme_scale: 1,
        scroll_offset: 0,
        visible_flags: 1,
    };
    let hot = DomHotCursor {
        cursor_x: 0,
        cursor_y: 0,
        hover_slot: 0,
    };
    assert_eq!(pool.retain_init_once(&tpl, PortSafety::Clean)?, None);
    let res = pool.dispatch_wave(
        &tpl,
        &attrs,
        &hot,
        PortSafety::Clean,
        PortRetentionAction::RetainPortInitOnce,
    )?;
    assert_eq!(res.kind, WaveDispatchKind::Immediate);
    assert_eq!(pool.live_handles(), 0);
    Ok(())
}
