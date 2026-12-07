//! Regression tests for DLPack `CopiedImmutable` import truthfulness,
//! generational slot-table reuse, and oversized-rope pre-flatten rejection.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::RtHeap;
use zed_rt::ffi_arena::{
    DLDataType, DLDevice, DLManagedTensorVersioned, DLPACK_FLAG_BITMASK_READ_ONLY, DLPackVersion,
    DLTensorDescriptor, DlPackError, DlPackImportMode, FfiArenaError, FfiArenaLimits,
    HeldTensorRegistry, encode_dag_arena,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn dlpack_import_always_reports_copied_immutable_when_copying() -> TestRes {
    let mut heap = RtHeap::new();
    let reg = HeldTensorRegistry::new();
    let raw = vec![0u8; 16];
    let cap = DLManagedTensorVersioned {
        version: DLPackVersion::V1_0,
        capsule_id: 1,
        holder_id: 1,
        flags: DLPACK_FLAG_BITMASK_READ_ONLY,
        tensor: DLTensorDescriptor {
            byte_offset: 0,
            device: DLDevice::CPU,
            ndim: 1,
            dtype: DLDataType::F32,
            shape: vec![4],
            strides: vec![1],
            required_bytes: 16,
        },
    };
    let (owned, mode) = reg.import_tensor(&mut heap, &cap, &raw, true)?;
    assert_eq!(mode, DlPackImportMode::CopiedImmutable);
    heap.release(owned)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn dlpack_registry_reuses_slots_and_rejects_stale_generation_ids() -> TestRes {
    let mut heap = RtHeap::new();
    let mut reg = HeldTensorRegistry::new();
    let buf = heap.alloc_bytes_owned(&[1u8; 32])?;

    let first = reg.export_tensor(
        &mut heap,
        &buf,
        42,
        DLDevice::CPU,
        DLDataType::F32,
        &[8],
        None,
        0,
    )?;
    let stale_id = first.capsule_id;
    reg.invoke_deleter(&mut heap, stale_id)?;
    // Double-delete before reuse returns DoubleDelete.
    assert_eq!(
        reg.invoke_deleter(&mut heap, stale_id),
        Err(DlPackError::DoubleDelete(stale_id))
    );

    // 10,000 export/delete cycles must reuse slot 0 with slot_table_len() == 1.
    for _ in 0..10_000 {
        let cap = reg.export_tensor(
            &mut heap,
            &buf,
            42,
            DLDevice::CPU,
            DLDataType::F32,
            &[8],
            None,
            0,
        )?;
        reg.invoke_deleter(&mut heap, cap.capsule_id)?;
    }
    assert_eq!(reg.slot_table_len(), 1);
    assert_eq!(reg.active_count(), 0);

    // Reusing slot 0 rejects the stale ID with UnknownCapsule while leaving the new capsule live.
    let live = reg.export_tensor(
        &mut heap,
        &buf,
        42,
        DLDevice::CPU,
        DLDataType::F32,
        &[8],
        None,
        0,
    )?;
    assert_ne!(live.capsule_id, stale_id);
    assert_eq!(
        reg.invoke_deleter(&mut heap, stale_id),
        Err(DlPackError::UnknownCapsule(stale_id))
    );
    assert_eq!(reg.active_count(), 1);
    assert_eq!(reg.drops_held_for_holder(&mut heap, 42)?, 1);
    heap.release(buf)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn oversized_rope_fails_before_flattening() -> TestRes {
    let mut heap = RtHeap::new();
    let big = "a".repeat(256 * 1024);
    let w = heap.alloc_rope_str_owned(&big)?;
    let tight = FfiArenaLimits {
        max_bytes: 4096,
        ..FfiArenaLimits::DEFAULT
    };
    assert!(matches!(
        encode_dag_arena(&heap, w.as_ref(&heap)?, &tight),
        Err(FfiArenaError::LimitExceeded {
            kind: "max_bytes",
            ..
        })
    ));
    heap.release(w)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
