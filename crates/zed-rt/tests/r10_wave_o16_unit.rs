//! Wave O16 unit tests for `zed-rt`: binary TCP socket C-ABI (`netTcpSendBytes` /
//! `netTcpRecvBytes`), stack-allocated/move-owned record allocation (`alloc_record_sorted_owned`),
//! small-record linear lookup (`record_get_inner`), and unit-stride range length (`exact_finite_len`).

#![expect(unsafe_code, reason = "exercises unsafe C-ABI and RtHeap APIs")]

use std::ptr;

use zed_rt::abi::{
    zed_rt_port_net_close, zed_rt_port_net_local_addr, zed_rt_port_net_tcp_accept,
    zed_rt_port_net_tcp_connect, zed_rt_port_net_tcp_listen, zed_rt_port_net_tcp_recv_bytes,
    zed_rt_port_net_tcp_send_bytes,
};
use zed_rt::port_net::{NetGrant, PortRange};
use zed_rt::{
    DEFAULT_STACK_LIMIT, MemoryPortHost, PortCaps, RtContext, RtError, RtHeap, Word, builtin_atom,
};

fn net_caps() -> PortCaps {
    PortCaps::deny_all()
        .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
        .allow_net_connect(NetGrant::loopback_v4(PortRange::any()))
}

#[test]
fn tcp_bytes_cabi_happy_path_raw_gzip_and_fail_closed_controls() {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let pd = Word::atom(builtin_atom::PERMISSION_DENIED);
    let nf = Word::atom(builtin_atom::NOT_FOUND);
    let lim = Word::atom(builtin_atom::INVALID_LIMIT);
    let u = Word::unit();

    // 1. Null context fails closed.
    // SAFETY: test exclusively owns RtContext/RtHeap and live Words.
    unsafe {
        assert_eq!(zed_rt_port_net_tcp_send_bytes(ptr::null_mut(), u, u), tm);
        assert_eq!(zed_rt_port_net_tcp_recv_bytes(ptr::null_mut(), u, u), tm);
    }

    // 2. Denied caps fail closed with #permissionDenied.
    let mut denied = RtContext::new(DEFAULT_STACK_LIMIT)
        .with_ports(Box::new(MemoryPortHost::new(PortCaps::deny_all())));
    let sample = denied
        .heap
        .alloc_bytes(&[0x1F, 0x8B, 0x08, 0x00, 0xFF])
        .expect("alloc sample");
    // SAFETY: test exclusively owns RtContext/RtHeap and live Words.
    unsafe {
        assert_eq!(zed_rt_port_net_tcp_send_bytes(&mut denied, u, sample), pd);
        assert_eq!(
            zed_rt_port_net_tcp_recv_bytes(&mut denied, u, Word::int(16)),
            pd
        );
        denied.heap.dec_rc(sample).expect("dec sample");
    }
    assert_eq!(denied.heap.live_objects(), 0);

    // 3. Allowed caps: bad args, raw non-UTF-8 RFC 1952 GZIP roundtrip, and unknown handle.
    let mut ctx =
        RtContext::new(DEFAULT_STACK_LIMIT).with_ports(Box::new(MemoryPortHost::new(net_caps())));
    let gzip_payload: [u8; 10] = [0x1F, 0x8B, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xFF];
    let payload_w = ctx.heap.alloc_bytes(&gzip_payload).expect("alloc payload");
    let bind_addr = ctx.heap.alloc_rope_str("127.0.0.1:0").expect("alloc addr");
    let huge = Word::int(-1);

    // SAFETY: test exclusively owns RtContext/RtHeap and live Words.
    unsafe {
        // Bad handle / non-Bytes / bad max_bytes.
        assert_eq!(
            zed_rt_port_net_tcp_send_bytes(&mut ctx, Word::int(-1), payload_w),
            lim
        );
        assert_eq!(
            zed_rt_port_net_tcp_send_bytes(&mut ctx, Word::int(1), u),
            tm
        );
        assert_eq!(
            zed_rt_port_net_tcp_recv_bytes(&mut ctx, Word::int(-1), Word::int(8)),
            lim
        );
        assert_eq!(
            zed_rt_port_net_tcp_recv_bytes(&mut ctx, Word::int(1), huge),
            lim
        );

        // Full loopback TCP binary roundtrip.
        let lis = zed_rt_port_net_tcp_listen(&mut ctx, bind_addr);
        assert!(lis.as_int().is_some());
        let addr = zed_rt_port_net_local_addr(&mut ctx, lis);
        let cli = zed_rt_port_net_tcp_connect(&mut ctx, addr);
        let srv = zed_rt_port_net_tcp_accept(&mut ctx, lis);
        assert_eq!(
            zed_rt_port_net_tcp_send_bytes(&mut ctx, cli, payload_w),
            Word::int(gzip_payload.len() as i64)
        );
        let got = zed_rt_port_net_tcp_recv_bytes(&mut ctx, srv, Word::int(64));
        assert_eq!(
            ctx.heap.bytes_as_slice(got).expect("bytes"),
            &gzip_payload[..]
        );

        // Unknown handle fails closed with #notFound.
        assert_eq!(
            zed_rt_port_net_tcp_send_bytes(&mut ctx, Word::int(999), payload_w),
            nf
        );
        assert_eq!(
            zed_rt_port_net_tcp_recv_bytes(&mut ctx, Word::int(999), Word::int(8)),
            nf
        );

        let _ = zed_rt_port_net_close(&mut ctx, cli);
        let _ = zed_rt_port_net_close(&mut ctx, srv);
        let _ = zed_rt_port_net_close(&mut ctx, lis);

        ctx.heap.dec_rc(got).expect("dec got");
        ctx.heap.dec_rc(addr).expect("dec addr");
        ctx.heap.dec_rc(payload_w).expect("dec payload");
        ctx.heap.dec_rc(bind_addr).expect("dec bind_addr");
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    // 4. Budget exceeded on send_bytes & recv_bytes OOM.
    let mut oom_ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 512)
        .with_ports(Box::new(MemoryPortHost::new(net_caps())));
    let big_bytes = oom_ctx.heap.alloc_bytes(&[0xAB; 240]).expect("big");
    let addr_w = oom_ctx.heap.alloc_rope_str("127.0.0.1:0").expect("addr");
    // SAFETY: test exclusively owns RtContext/RtHeap and live Words.
    unsafe {
        let lis = zed_rt_port_net_tcp_listen(&mut oom_ctx, addr_w);
        let bound = zed_rt_port_net_local_addr(&mut oom_ctx, lis);
        let cli = zed_rt_port_net_tcp_connect(&mut oom_ctx, bound);
        let srv = zed_rt_port_net_tcp_accept(&mut oom_ctx, lis);
        assert_eq!(
            zed_rt_port_net_tcp_send_bytes(&mut oom_ctx, cli, big_bytes),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
        // Small send fits budget, then recv OOMs when another allocation fills budget.
        let small = oom_ctx.heap.alloc_bytes(&[1, 2, 3, 4]).expect("small");
        assert_eq!(
            zed_rt_port_net_tcp_send_bytes(&mut oom_ctx, cli, small),
            Word::int(4)
        );
        let filler = oom_ctx.heap.alloc_bytes(&[0; 16]).expect("filler");
        let r = zed_rt_port_net_tcp_recv_bytes(&mut oom_ctx, srv, Word::int(64));
        if r.is_heap_ptr() {
            oom_ctx.heap.dec_rc(r).expect("dec r");
        }
        let _ = zed_rt_port_net_close(&mut oom_ctx, cli);
        let _ = zed_rt_port_net_close(&mut oom_ctx, srv);
        let _ = zed_rt_port_net_close(&mut oom_ctx, lis);
        oom_ctx.heap.dec_rc(filler).expect("dec filler");
        oom_ctx.heap.dec_rc(small).expect("dec small");
        oom_ctx.heap.dec_rc(bound).expect("dec bound");
        oom_ctx.heap.dec_rc(addr_w).expect("dec addr_w");
        oom_ctx.heap.dec_rc(big_bytes).expect("dec big_bytes");
    }
    assert_eq!(oom_ctx.heap.live_objects(), 0);
}

#[test]
fn alloc_record_sorted_owned_and_small_vs_large_lookup_cover_all_branches() {
    let mut heap = RtHeap::new();

    // SAFETY: test exclusively owns RtContext/RtHeap and live Words.
    unsafe {
        // 1. Odd slice & non-atom key -> TagMismatch.
        assert!(matches!(
            heap.alloc_record_sorted_owned(&[Word::atom(1)]),
            Err(RtError::TagMismatch { .. })
        ));
        assert!(matches!(
            heap.alloc_record_sorted_owned(&[Word::int(1), Word::int(2)]),
            Err(RtError::TagMismatch { .. })
        ));

        // 2. Strictly ascending unique keys with heap value (direct move-owned).
        let s1 = heap.alloc_rope_str("alpha").expect("s1");
        let rec_sorted = heap
            .alloc_record_sorted_owned(&[Word::atom(2), s1, Word::atom(5), Word::int(99)])
            .expect("sorted ok")
            .expect("some sorted");
        assert_eq!(
            heap.record_get(rec_sorted, 5).expect("get 5"),
            Word::int(99)
        );
        assert!(matches!(
            heap.record_get(rec_sorted, 7),
            Err(RtError::OutOfBounds { .. })
        ));
        heap.dec_rc(rec_sorted).expect("dec sorted");

        // 3. Unsorted unique keys (<= 16 fields) -> stack insertion sort move-owned.
        let s2 = heap.alloc_rope_str("beta").expect("s2");
        let rec_unsorted = heap
            .alloc_record_sorted_owned(&[
                Word::atom(30),
                Word::int(3),
                Word::atom(10),
                s2,
                Word::atom(20),
                Word::int(2),
            ])
            .expect("unsorted ok")
            .expect("some unsorted");
        assert_eq!(
            heap.record_get(rec_unsorted, 20).expect("get 20"),
            Word::int(2)
        );
        assert_eq!(
            heap.record_get(rec_unsorted, 30).expect("get 30"),
            Word::int(3)
        );
        heap.dec_rc(rec_unsorted).expect("dec unsorted");

        // 4. Duplicate key in unsorted <= 16 -> Ok(None) fallback without consuming values.
        let dup = heap
            .alloc_record_sorted_owned(&[
                Word::atom(10),
                Word::int(1),
                Word::atom(5),
                Word::int(2),
                Word::atom(10),
                Word::int(3),
            ])
            .expect("dup ok");
        assert!(dup.is_none());

        // 5. > 16 unsorted fields -> Ok(None) fallback, plus > 8 fields binary search hit & miss.
        let mut big_unsorted = Vec::new();
        let mut big_pairs = Vec::new();
        for i in (0..18u32).rev() {
            big_unsorted.push(Word::atom(i + 1));
            big_unsorted.push(Word::int(i64::from(i) * 10));
            big_pairs.push((i + 1, Word::int(i64::from(i) * 10)));
        }
        let big_none = heap
            .alloc_record_sorted_owned(&big_unsorted)
            .expect("big none");
        assert!(big_none.is_none());
        let big_rec = heap.alloc_record(&big_pairs).expect("alloc big rec");
        assert_eq!(
            heap.record_get(big_rec, 12).expect("get 12"),
            Word::int(110)
        );
        assert!(matches!(
            heap.record_get(big_rec, 999),
            Err(RtError::OutOfBounds { .. })
        ));
        heap.dec_rc(big_rec).expect("dec big rec");

        // 6. > 16 strictly sorted fields + duplicate-key override in general alloc_record.
        let big_sorted: Vec<(u32, Word)> =
            (1..=18u32).map(|i| (i, Word::int(i64::from(i)))).collect();
        let big_srec = heap.alloc_record(&big_sorted).expect("big sorted rec");
        assert_eq!(
            heap.record_get(big_srec, 18).expect("get 18"),
            Word::int(18)
        );
        heap.dec_rc(big_srec).expect("dec big_srec");
        let dup_rec = heap
            .alloc_record(&[(2, Word::int(10)), (1, Word::int(20)), (2, Word::int(30))])
            .expect("dup rec");
        assert_eq!(
            heap.record_get(dup_rec, 2).expect("get dup 2"),
            Word::int(30)
        );
        heap.dec_rc(dup_rec).expect("dec dup_rec");
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn range_unit_stride_and_general_stride_exact_len_and_get() {
    let mut heap = RtHeap::new();
    let r1 = heap.alloc_range(0, 10, 1, false).expect("r1");
    let r2 = heap.alloc_range(10, 5, 1, false).expect("r2");
    let r3 = heap.alloc_range(5, 5, 1, true).expect("r3");
    let r4 = heap.alloc_range(0, 10, 3, false).expect("r4");
    let r5 = heap.alloc_range(10, 5, 1, true).expect("r5");
    let r6 = heap.alloc_range(10, 5, 2, true).expect("r6");
    let r7 = heap.alloc_range(10, 5, 2, false).expect("r7");
    let r8 = heap.alloc_range(0, 10, -2, true).expect("r8");
    let r9 = heap.alloc_range(0, 10, -2, false).expect("r9");
    // SAFETY: test exclusively owns RtContext/RtHeap and live Words.
    unsafe {
        assert_eq!(heap.range_len(r1).expect("len r1"), Some(10));
        assert_eq!(heap.range_get(r1, 0).expect("r1[0]"), 0);
        assert_eq!(heap.range_get(r1, 9).expect("r1[9]"), 9);
        assert_eq!(heap.range_len(r2).expect("len r2"), Some(0));
        assert_eq!(heap.range_len(r3).expect("len r3"), Some(1));
        assert_eq!(heap.range_len(r4).expect("len r4"), Some(4));
        for r in [r5, r6, r7, r8, r9] {
            assert_eq!(heap.range_len(r).expect("len empty"), Some(0));
        }
        for r in [r1, r2, r3, r4, r5, r6, r7, r8, r9] {
            heap.dec_rc(r).expect("dec range");
        }
    }
    assert_eq!(heap.live_objects(), 0);
}
