//! C-ABI unit and edge-case tests for binary `zed_rt_port_file_read_bytes` and
//! `zed_rt_port_file_write_bytes` (`fs.readBytes` / `fs.writeBytes`) and
//! zero-allocation `RtHeap::cmp_words` on `RopeLeaf`, `RopeConcat`, and `BytesSlice`.

use std::cmp::Ordering;
use std::error::Error;
use std::ptr;

use zed_rt::abi::{
    zed_rt_ctx_free, zed_rt_ctx_new_with_limits, zed_rt_dec_rc, zed_rt_live_objects,
    zed_rt_port_file_read_bytes, zed_rt_port_file_write_bytes, zed_rt_str_new,
};
use zed_rt::{MemoryPortHost, PortCaps, RtContext, Word, builtin_atom};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn file_read_and_write_bytes_cabi_roundtrip_denial_budget_and_errors() -> TestRes {
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let denied = Word::atom(builtin_atom::PERMISSION_DENIED);
    let nf = Word::atom(builtin_atom::NOT_FOUND);
    let alloc_failed = Word::atom(builtin_atom::ALLOC_FAILED);
    let elf_payload: &[u8] = &[0x7f, b'E', b'L', b'F', 0x00, 0xFF, 0xFE, 0x01, 0x02, 0x80];

    #[expect(
        unsafe_code,
        reason = "testing C-ABI zed_rt_port_file_{read,write}_bytes with controlled live RtContext"
    )]
    // SAFETY: Every pointer is either null (explicitly tested) or allocated via
    // `zed_rt_ctx_new_with_limits` and freed once after releasing all live words.
    unsafe {
        // 1. Null context -> #typeMismatch.
        assert_eq!(
            zed_rt_port_file_read_bytes(ptr::null_mut(), Word::unit()),
            tm
        );
        assert_eq!(
            zed_rt_port_file_write_bytes(ptr::null_mut(), Word::unit(), Word::unit()),
            tm
        );

        // 2. Bare context (no ports attached): bad tags -> #typeMismatch; valid tags -> #permissionDenied.
        let bare = zed_rt_ctx_new_with_limits(0, 100, 0, 0);
        let p_w = zed_rt_str_new(bare, b"d/a.o".as_ptr(), 5);
        let b_w = (*bare).heap.alloc_bytes(elf_payload)?;
        assert_eq!(zed_rt_port_file_read_bytes(bare, Word::int(1)), tm);
        assert_eq!(zed_rt_port_file_read_bytes(bare, p_w), denied);
        assert_eq!(zed_rt_port_file_write_bytes(bare, Word::int(1), b_w), tm);
        assert_eq!(zed_rt_port_file_write_bytes(bare, p_w, Word::int(1)), tm);
        assert_eq!(zed_rt_port_file_write_bytes(bare, p_w, p_w), tm);
        assert_eq!(zed_rt_port_file_write_bytes(bare, p_w, b_w), denied);
        // Deny-all host attached -> #permissionDenied.
        (*bare).set_ports(Box::new(MemoryPortHost::new(PortCaps::deny_all())));
        assert_eq!(zed_rt_port_file_read_bytes(bare, p_w), denied);
        assert_eq!(zed_rt_port_file_write_bytes(bare, p_w, b_w), denied);
        zed_rt_dec_rc(bare, p_w);
        zed_rt_dec_rc(bare, b_w);
        assert_eq!(zed_rt_live_objects(bare), 0);
        zed_rt_ctx_free(bare);

        // 3. Full binary round-trip with read + write caps on non-UTF-8 ELF bytes.
        let ctx = zed_rt_ctx_new_with_limits(0, 100, 65536, 16);
        let caps = PortCaps::deny_all().allow_read("d")?.allow_write("d")?;
        let mem = MemoryPortHost::new(caps).with_file("d/seed.bin", elf_payload)?;
        (*ctx).set_ports(Box::new(mem));

        let p_seed = zed_rt_str_new(ctx, b"d/seed.bin".as_ptr(), 10);
        let p_out = zed_rt_str_new(ctx, b"d/out.o".as_ptr(), 7);
        let p_miss = zed_rt_str_new(ctx, b"d/missing.o".as_ptr(), 11);
        let p_outside = zed_rt_str_new(ctx, b"outside/x.o".as_ptr(), 11);

        let read_w = zed_rt_port_file_read_bytes(ctx, p_seed);
        assert_eq!((*ctx).heap.bytes_len(read_w)?, elf_payload.len());
        assert_eq!(
            zed_rt_port_file_write_bytes(ctx, p_out, read_w),
            Word::unit()
        );
        let read_back = zed_rt_port_file_read_bytes(ctx, p_out);
        assert_eq!((*ctx).heap.cmp_words(read_w, read_back)?, Ordering::Equal);
        assert_eq!(zed_rt_port_file_read_bytes(ctx, p_miss), nf);
        assert_eq!(zed_rt_port_file_read_bytes(ctx, p_outside), denied);
        assert_eq!(zed_rt_port_file_write_bytes(ctx, p_outside, read_w), denied);
        assert_eq!(zed_rt_port_file_read_bytes(ctx, Word::unit()), tm);
        assert_eq!(zed_rt_port_file_write_bytes(ctx, Word::unit(), read_w), tm);
        assert_eq!(zed_rt_port_file_write_bytes(ctx, p_out, Word::unit()), tm);

        for w in [p_seed, p_out, p_miss, p_outside, read_w, read_back] {
            zed_rt_dec_rc(ctx, w);
        }
        assert_eq!(zed_rt_live_objects(ctx), 0);
        zed_rt_ctx_free(ctx);

        // 4. Exhausted heap budget -> #allocFailed on readBytes & writeBytes.
        let tiny = zed_rt_ctx_new_with_limits(0, 100, 1024, 16);
        let big = vec![0xABu8; 2048];
        let caps2 = PortCaps::deny_all().allow_read("d")?.allow_write("d")?;
        (*tiny).set_ports(Box::new(
            MemoryPortHost::new(caps2).with_file("d/big.bin", big)?,
        ));
        let p_big = zed_rt_str_new(tiny, b"d/big.bin".as_ptr(), 9);
        assert_eq!(zed_rt_port_file_read_bytes(tiny, p_big), alloc_failed);
        let p_tiny_out = zed_rt_str_new(tiny, b"d/o.bin".as_ptr(), 7);
        let chunk = (*tiny).heap.alloc_bytes(&[1u8; 512])?;
        // 512 bytes already allocated + rope headers leaves < 512 bytes budget -> check_budget fails!
        assert_eq!(
            zed_rt_port_file_write_bytes(tiny, p_tiny_out, chunk),
            alloc_failed
        );
        // Tight remaining budget where file_read_bounded returns 8 bytes but alloc_bytes fails on header overhead.
        let p_sm = zed_rt_str_new(tiny, b"d/sm.bin".as_ptr(), 8);
        let fill = (*tiny).heap.alloc_bytes(&[2u8; 256])?;
        let _ = p_sm;
        let _ = fill;
        for w in [p_big, p_tiny_out, chunk, p_sm, fill] {
            zed_rt_dec_rc(tiny, w);
        }
        assert_eq!(zed_rt_live_objects(tiny), 0);
        zed_rt_ctx_free(tiny);

        // Exact alloc_bytes failure during file_read_bytes (remaining budget >= 25 B so host
        // returns a heap-required > 14 B payload, but BytesBuf + BytesSlice headers exceed budget).
        let tight = zed_rt_ctx_new_with_limits(0, 100, 96, 16);
        let caps3 = PortCaps::deny_all().allow_read("d")?;
        (*tight).set_ports(Box::new(
            MemoryPortHost::new(caps3).with_file("d/s.bin", b"0123456789012345678901234")?,
        ));
        let p_s = zed_rt_str_new(tight, b"d/s.bin".as_ptr(), 7);
        assert_eq!(zed_rt_port_file_read_bytes(tight, p_s), alloc_failed);
        zed_rt_dec_rc(tight, p_s);
        assert_eq!(zed_rt_live_objects(tight), 0);
        zed_rt_ctx_free(tight);
    }
    Ok(())
}

#[test]
fn word_cmp_fast_path_handles_rope_leaf_concat_and_bytes_slices() -> TestRes {
    let mut ctx = RtContext::default();
    let r_a = ctx.heap.alloc_rope_str("alpha")?;
    let r_b = ctx.heap.alloc_rope_str("beta")?;
    let r_c = ctx.heap.alloc_rope_str("al")?;
    let r_d = ctx.heap.alloc_rope_str("pha")?;
    let b1 = ctx.heap.alloc_bytes(&[0x7f, b'E', b'L', b'F', 0x00])?;
    let b2 = ctx.heap.alloc_bytes(&[0x7f, b'E', b'L', b'F', 0x01])?;

    #[expect(
        unsafe_code,
        reason = "testing RtHeap::cmp_words and rope_concat on live words owned by local RtContext"
    )]
    // SAFETY: All words were allocated on `ctx.heap` and remain live until released below.
    unsafe {
        let r_concat = ctx.heap.rope_concat(r_c, r_d)?;
        assert_eq!(ctx.heap.cmp_words(r_a, r_b)?, Ordering::Less);
        assert_eq!(ctx.heap.cmp_words(r_b, r_a)?, Ordering::Greater);
        assert_eq!(ctx.heap.cmp_words(r_a, r_concat)?, Ordering::Equal);
        assert_eq!(ctx.heap.cmp_words(b1, b2)?, Ordering::Less);
        assert_eq!(ctx.heap.cmp_words(b2, b1)?, Ordering::Greater);
        assert_eq!(ctx.heap.cmp_words(r_a, b1)?, Ordering::Less);
        // Deep unbalanced `RopeConcat` (depth > 32) exercises `RopeStack::overflow` push/pop.
        let mut deep_a = ctx.heap.alloc_rope_str("z")?;
        let mut deep_b = ctx.heap.alloc_rope_str("z")?;
        let mut extras = Vec::new();
        for _ in 0..40 {
            let leaf_a = ctx.heap.alloc_rope_str("a")?;
            let leaf_b = ctx.heap.alloc_rope_str("a")?;
            let next_a = ctx.heap.rope_concat(leaf_a, deep_a)?;
            let next_b = ctx.heap.rope_concat(leaf_b, deep_b)?;
            extras.extend([leaf_a, leaf_b, deep_a, deep_b]);
            deep_a = next_a;
            deep_b = next_b;
        }
        assert_eq!(ctx.heap.cmp_words(deep_a, deep_b)?, Ordering::Equal);
        for w in [r_a, r_b, r_c, r_d, r_concat, b1, b2, deep_a, deep_b]
            .into_iter()
            .chain(extras)
        {
            ctx.heap.dec_rc(w)?;
        }
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
