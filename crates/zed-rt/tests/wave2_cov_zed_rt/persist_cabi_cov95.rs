//! C-ABI coverage tests for [`zed_rt::abi_persist_store::zed_rt_persist_store_op`]
//! exercising heap-allocated `ObjTag::BytesSlice`/`BytesBuf` (> 14 bytes) and
//! `ObjTag::RopeConcat` (> 1024 bytes) values across `read_store_scalar`,
//! `read_store_word`, `write_store_scalar`, and `write_store_val` with strict
//! Perceus `live_objects() == 0` accounting.

use std::error::Error;

use zed_rt::abi_persist_store::zed_rt_persist_store_op;
use zed_rt::{OwnedWord, RtContext, Word, ZST1_MAGIC, builtin_atom};

type TestRes = Result<(), Box<dyn Error>>;

const NONE_ATOM: u32 = 0x5555;
const CUSTOM_PERM_DENIED: u32 = 0x5556;

fn encode_zst1_cov(entries: &[(u32, &str)]) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(ZST1_MAGIC);
    buf.extend_from_slice(&builtin_atom::OK.to_le_bytes());
    buf.extend_from_slice(&builtin_atom::CONTRACT_MISMATCH.to_le_bytes());
    buf.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for &(id, name) in entries {
        buf.extend_from_slice(&id.to_le_bytes());
        buf.extend_from_slice(&(name.len() as u16).to_le_bytes());
        buf.extend_from_slice(name.as_bytes());
    }
    buf
}

#[expect(
    unsafe_code,
    reason = "C-ABI helper forwarding valid RtContext and Word slice to zed_rt_persist_store_op"
)]
unsafe fn invoke_cabi_store(ctx: *mut RtContext, args: &[Word]) -> Word {
    let p0 = u64::from(builtin_atom::NOT_FOUND) | (u64::from(builtin_atom::COLLISION) << 32);
    let p1 = u64::from(builtin_atom::IO_ERROR) | (u64::from(builtin_atom::INVALID_LIMIT) << 32);
    let p2 = u64::from(NONE_ATOM) | (u64::from(builtin_atom::ALLOC_FAILED) << 32);
    let p3 = u64::from(CUSTOM_PERM_DENIED);
    // SAFETY: Caller guarantees `ctx` is exclusively borrowed and `args` words are live in `ctx`.
    unsafe { zed_rt_persist_store_op(ctx, p0, p1, p2, p3, args.as_ptr(), args.len()) }
}

#[test]
#[expect(
    unsafe_code,
    reason = "exercising unmangled C-ABI entrypoint zed_rt_persist_store_op with heap BytesSlice and RopeConcat"
)]
fn cabi_persist_store_roundtrips_heap_bytes_slice_and_rope_concat() -> TestRes {
    let mut ctx = RtContext::new(256);
    let ctx_ptr = std::ptr::from_mut(&mut ctx);

    let sym_bytes = encode_zst1_cov(&[(1, "id"), (2, "blob"), (3, "text")]);
    let sym_w = ctx.heap.alloc_bytes_owned(&sym_bytes)?;
    let schema_w = ctx
        .heap
        .alloc_rope_str_owned("v1:cabi_cov:file:transactional:id=int!pk,blob=bytes,text=str")?;
    let mem_w = ctx.heap.alloc_rope_str_owned(":memory:")?;

    // > 14 bytes -> heap `ObjTag::BytesSlice` backed by `ObjTag::BytesBuf` (not inline SmallBytes).
    let big_bytes = [0x5Au8; 48];
    let big_bytes_w = ctx.heap.alloc_bytes_owned(&big_bytes)?;
    assert!(!big_bytes_w.as_raw_word().is_small_bytes());

    // > 1024 bytes (`MAX_ROPE_LEAF_BYTES`) -> heap `ObjTag::RopeConcat` tree (not SmallStr/RopeLeaf).
    let big_text = "r".repeat(2048);
    let big_rope_w = ctx.heap.alloc_rope_str_owned(&big_text)?;
    assert!(!big_rope_w.as_raw_word().is_small_str());

    // Top-level scalar decoding of heap `BytesSlice` and `RopeConcat` arguments.
    let probe_args = [
        Word::int(8),
        sym_w.as_raw_word(),
        big_bytes_w.as_raw_word(),
        big_rope_w.as_raw_word(),
    ];
    // SAFETY: `ctx_ptr` and `probe_args` are valid and live in `ctx`.
    let probe_res = unsafe { invoke_cabi_store(ctx_ptr, &probe_args) };
    assert_eq!(probe_res.as_atom(), Some(builtin_atom::INVALID_LIMIT));

    // Open in-memory store, Put + Commit + Get a record containing `BytesSlice` and `RopeConcat`.
    let open_args = [
        Word::int(1),
        sym_w.as_raw_word(),
        schema_w.as_raw_word(),
        mem_w.as_raw_word(),
    ];
    // SAFETY: `ctx_ptr` and `open_args` are valid and live in `ctx`.
    let sid = unsafe { invoke_cabi_store(ctx_ptr, &open_args) };
    assert_eq!(sid.as_int(), Some(0));

    let begin_args = [Word::int(2), sym_w.as_raw_word(), sid];
    // SAFETY: `ctx_ptr` and `begin_args` are valid and live in `ctx`.
    let tok = unsafe { invoke_cabi_store(ctx_ptr, &begin_args) };
    assert!(tok.as_int().is_some());

    let id_w = OwnedWord::int(7);
    let rec_w = ctx
        .heap
        .alloc_record_owned(&[(3, &big_rope_w), (1, &id_w), (2, &big_bytes_w)])?;
    let key_w = ctx.heap.alloc_rope_str_owned("k_big")?;

    let put_args = [
        Word::int(3),
        sym_w.as_raw_word(),
        tok,
        key_w.as_raw_word(),
        rec_w.as_raw_word(),
    ];
    // SAFETY: `ctx_ptr` and `put_args` are valid and live in `ctx`.
    assert_eq!(unsafe { invoke_cabi_store(ctx_ptr, &put_args) }, tok);

    let commit_args = [Word::int(6), sym_w.as_raw_word(), tok];
    // SAFETY: `ctx_ptr` and `commit_args` are valid and live in `ctx`.
    let commit_res = unsafe { invoke_cabi_store(ctx_ptr, &commit_args) };
    assert_eq!(commit_res.as_int(), Some(1));

    let get_args = [Word::int(8), sym_w.as_raw_word(), sid, key_w.as_raw_word()];
    // SAFETY: `ctx_ptr` and `get_args` are valid and live in `ctx`.
    let got_raw = unsafe { invoke_cabi_store(ctx_ptr, &get_args) };
    assert!(got_raw.is_heap_ptr());
    // SAFETY: `got_raw` is a freshly owned heap word returned by `zed_rt_persist_store_op`.
    let got_ow = unsafe { OwnedWord::from_raw_word(&ctx.heap, got_raw)? };
    ctx.heap.release(got_ow)?;

    // Custom non-zero `p3` `PERMISSION_DENIED` atom unpacking when ungranted path is opened.
    let deny_path = ctx.heap.alloc_rope_str_owned("/ungranted_cabi_cov_dir")?;
    let deny_args = [
        Word::int(1),
        sym_w.as_raw_word(),
        schema_w.as_raw_word(),
        deny_path.as_raw_word(),
    ];
    // SAFETY: `ctx_ptr` and `deny_args` are valid and live in `ctx`.
    let deny_res = unsafe { invoke_cabi_store(ctx_ptr, &deny_args) };
    assert_eq!(deny_res.as_atom(), Some(CUSTOM_PERM_DENIED));

    let close_args = [Word::int(11), sym_w.as_raw_word(), sid];
    // SAFETY: `ctx_ptr` and `close_args` are valid and live in `ctx`.
    let close_res = unsafe { invoke_cabi_store(ctx_ptr, &close_args) };
    assert_eq!(close_res.as_int(), Some(1));

    ctx.heap.release(deny_path)?;
    ctx.heap.release(key_w)?;
    ctx.heap.release(rec_w)?;
    ctx.heap.release(big_rope_w)?;
    ctx.heap.release(big_bytes_w)?;
    ctx.heap.release(mem_w)?;
    ctx.heap.release(schema_w)?;
    ctx.heap.release(sym_w)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
