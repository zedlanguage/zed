//! `DLPack` v1.0 `held(by:)` refcount-pin registry and lent-argument boundary
//! validation tests for `zed_rt::ffi_arena` (`R7-03a/dag-export`).

#![forbid(unsafe_code)]

use zed_rt::ffi_arena::{
    DLDataType, DLDataTypeCode, DLDevice, DLDeviceType, DLManagedTensorVersioned,
    DLPACK_FLAG_BITMASK_IS_COPIED, DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED,
    DLPACK_FLAG_BITMASK_READ_ONLY, DLPackVersion, DLTensorDescriptor, DlPackError,
    DlPackImportMode, HeldTensorRegistry, InvalidArgReason, LentSliceDesc, LentStrDesc,
    MAX_DLPACK_RANK, compute_checked_tensor_span, validate_ascending_keys, validate_lent_slice,
    validate_lent_str, validate_union_tag,
};
use zed_rt::{ObjTag, OwnedWord, RtHeap};

#[test]
fn dlpack_v1_export_deleter_drops_held_and_import() {
    let mut heap = RtHeap::new();
    let mut other_heap = RtHeap::new();
    let mut reg = HeldTensorRegistry::default();
    assert_eq!(reg.active_count(), 0);

    // 2x3 f32 tensor = 24 bytes, plus 8-byte prefix offset = 32 bytes.
    let raw: Vec<u8> = (0u8..32).collect();
    let backing = heap.alloc_bytes_owned(&raw).expect("bytes");
    let cap = reg
        .export_tensor(
            &mut heap,
            &backing,
            10,
            DLDevice::CPU,
            DLDataType::F32,
            &[2, 3],
            None,
            8,
        )
        .expect("export f32");
    assert_eq!(cap.version, DLPackVersion::V1_0);
    assert!(cap.is_read_only());
    assert_eq!(cap.tensor.strides, vec![3, 1]);
    assert_eq!(cap.tensor.required_bytes, 32);
    assert_eq!(reg.active_count(), 1);
    assert_eq!(reg.active_for_holder(10), 1);
    assert!(!reg.is_released(cap.capsule_id));

    // Export scalar 0-D and zero-dim tensors too.
    let cap_scalar = reg
        .export_tensor(
            &mut heap,
            &backing,
            10,
            DLDevice::CPU,
            DLDataType::F64,
            &[],
            None,
            0,
        )
        .expect("scalar");
    assert_eq!(cap_scalar.tensor.required_bytes, 8);
    let cap_zero = reg
        .export_tensor(
            &mut heap,
            &backing,
            20,
            DLDevice {
                device_type: DLDeviceType::Cuda,
                device_id: 0,
            },
            DLDataType::U8,
            &[0, 4],
            Some(&[4, 1]),
            4,
        )
        .expect("zero dim");
    assert_eq!(cap_zero.tensor.required_bytes, 4);

    // Reject mutable view on read-only capsule AND on forged flags=0 capsule referencing active ID.
    assert_eq!(
        reg.request_mutable_view(&cap),
        Err(DlPackError::MutableAliasRejected(cap.capsule_id))
    );
    let mut forged = cap.clone();
    forged.flags = 0;
    assert_eq!(
        reg.request_mutable_view(&forged),
        Err(DlPackError::MutableAliasRejected(cap.capsule_id))
    );

    // Cross-heap export_tensor fails closed.
    assert!(matches!(
        reg.export_tensor(
            &mut other_heap,
            &backing,
            10,
            DLDevice::CPU,
            DLDataType::F32,
            &[2, 3],
            None,
            8,
        ),
        Err(DlPackError::Runtime(_))
    ));

    // Release caller handle early: backing stays alive strictly because capsules hold RC pins!
    let pinned_live = heap.live_objects();
    assert!(pinned_live > 0);
    heap.release(backing).expect("release caller handle");
    assert_eq!(heap.live_objects(), pinned_live);

    // Cross-heap deleter & drops_held fail closed without leaking.
    assert_eq!(
        reg.invoke_deleter(&mut other_heap, cap.capsule_id),
        Err(DlPackError::HeapMismatch(cap.capsule_id))
    );
    assert_eq!(
        reg.drops_held_for_holder(&mut other_heap, 10),
        Err(DlPackError::HeapMismatch(cap_scalar.capsule_id))
    );
    assert_eq!(reg.drops_held_for_holder(&mut heap, 999), Ok(0));
    assert_eq!(
        reg.invoke_deleter(&mut heap, 0),
        Err(DlPackError::UnknownCapsule(0))
    );
    assert_eq!(
        reg.invoke_deleter(&mut heap, 9999),
        Err(DlPackError::UnknownCapsule(9999))
    );

    // Release holder 10 (2 capsules) via drops_held, then holder 20 via invoke_deleter.
    assert_eq!(reg.drops_held_for_holder(&mut heap, 10).expect("drops"), 2);
    assert_eq!(reg.active_for_holder(10), 0);
    assert!(reg.is_released(cap.capsule_id));
    // Stale/released capsule mutable-alias request with flags=0 must fail closed (P0-2).
    assert_eq!(
        reg.request_mutable_view(&forged),
        Err(DlPackError::DoubleDelete(cap.capsule_id))
    );
    assert_eq!(
        reg.invoke_deleter(&mut heap, cap.capsule_id),
        Err(DlPackError::DoubleDelete(cap.capsule_id))
    );
    assert_eq!(heap.live_objects(), pinned_live);
    reg.invoke_deleter(&mut heap, cap_zero.capsule_id)
        .expect("deleter");
    assert_eq!(reg.active_count(), 0);
    assert_eq!(heap.live_objects(), 0);

    // Intrusive doubly-linked list unlinking: export 3 under holder 0, delete middle, head, tail.
    let b3 = heap.alloc_bytes_owned(&[0u8; 16]).expect("b3");
    let c1 = reg
        .export_tensor(
            &mut heap,
            &b3,
            0,
            DLDevice::CPU,
            DLDataType::U8,
            &[4],
            None,
            0,
        )
        .expect("c1");
    let c2 = reg
        .export_tensor(
            &mut heap,
            &b3,
            0,
            DLDevice::CPU,
            DLDataType::U8,
            &[4],
            None,
            0,
        )
        .expect("c2");
    let c3 = reg
        .export_tensor(
            &mut heap,
            &b3,
            0,
            DLDevice::CPU,
            DLDataType::U8,
            &[4],
            None,
            0,
        )
        .expect("c3");
    assert_eq!(reg.active_for_holder(0), 3);
    reg.invoke_deleter(&mut heap, c2.capsule_id)
        .expect("del mid");
    assert_eq!(reg.active_for_holder(0), 2);
    reg.invoke_deleter(&mut heap, c3.capsule_id)
        .expect("del head");
    assert_eq!(reg.active_for_holder(0), 1);
    reg.invoke_deleter(&mut heap, c1.capsule_id)
        .expect("del tail");
    assert_eq!(reg.active_for_holder(0), 0);
    heap.release(b3).expect("rel b3");
    assert_eq!(heap.live_objects(), 0);

    // Error paths: scalar, non-BytesSlice backing, bad geometry, BufferTooSmall, invalid dtype.
    let scalar_w = OwnedWord::int(7);
    assert!(matches!(
        reg.export_tensor(
            &mut heap,
            &scalar_w,
            1,
            DLDevice::CPU,
            DLDataType::I32,
            &[1],
            None,
            0
        ),
        Err(DlPackError::Runtime(_))
    ));
    let tup = heap.alloc_tuple_owned(&[&OwnedWord::int(1)]).expect("tup");
    assert_eq!(
        reg.export_tensor(
            &mut heap,
            &tup,
            1,
            DLDevice::CPU,
            DLDataType::I32,
            &[1],
            None,
            0
        ),
        Err(DlPackError::UnsupportedBackingTag(ObjTag::Tuple))
    );
    heap.release(tup).expect("rel tup");

    let small = heap.alloc_bytes_owned(&[1, 2]).expect("small");
    assert!(matches!(
        reg.export_tensor(
            &mut heap,
            &small,
            1,
            DLDevice::CPU,
            DLDataType::I64,
            &[-1],
            None,
            0
        ),
        Err(DlPackError::InvalidGeometry(_))
    ));
    assert!(matches!(
        reg.export_tensor(
            &mut heap,
            &small,
            1,
            DLDevice::CPU,
            DLDataType::I64,
            &[1],
            None,
            0
        ),
        Err(DlPackError::BufferTooSmall {
            needed: 8,
            actual: 2
        })
    ));
    heap.release(small).expect("rel small");

    assert!(matches!(
        compute_checked_tensor_span(
            DLDataType {
                code: DLDataTypeCode::Float,
                bits: 12,
                lanes: 1
            },
            &[1],
            None,
            0
        ),
        Err(DlPackError::InvalidDataType { bits: 12, lanes: 1 })
    ));
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::F32, &[-1], None, 0),
        Err(DlPackError::InvalidGeometry(_))
    ));
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::F32, &[2, 2], Some(&[1]), 0),
        Err(DlPackError::InvalidGeometry(_))
    ));
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::F32, &[2], Some(&[-1]), 0),
        Err(DlPackError::InvalidGeometry(_))
    ));
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::F64, &[2, i64::MAX, 2], None, 0),
        Err(DlPackError::InvalidGeometry(_))
    ));
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::F64, &[i64::MAX], Some(&[i64::MAX]), 0),
        Err(DlPackError::InvalidGeometry(_))
    ));
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::F64, &[2, 2], Some(&[i64::MAX, i64::MAX]), 0),
        Err(DlPackError::InvalidGeometry(_))
    ));
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::F64, &[2], Some(&[i64::MAX]), 0),
        Err(DlPackError::InvalidGeometry(_))
    ));
    // Rank > MAX_DLPACK_RANK fails closed (P0-2).
    let over_rank = vec![1i64; MAX_DLPACK_RANK + 1];
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::U8, &over_rank, None, 0),
        Err(DlPackError::InvalidGeometry(_))
    ));
    assert!(matches!(
        compute_checked_tensor_span(DLDataType::F64, &[1], Some(&[1]), u64::MAX),
        Err(DlPackError::InvalidGeometry(_))
    ));

    // Import tensor: ZeroCopyReadOnlyTransfer vs CopiedImmutable + error rejections.
    let foreign_ro = DLManagedTensorVersioned {
        version: DLPackVersion::V1_0,
        capsule_id: 500,
        holder_id: 0,
        flags: DLPACK_FLAG_BITMASK_READ_ONLY
            | DLPACK_FLAG_BITMASK_IS_COPIED
            | DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED,
        tensor: DLTensorDescriptor {
            byte_offset: 0,
            device: DLDevice::CPU,
            ndim: 1,
            dtype: DLDataType::I32,
            shape: vec![2],
            strides: vec![1],
            required_bytes: 8,
        },
    };
    let (imp_zc, m_zc) = reg
        .import_tensor(&mut heap, &foreign_ro, &[1, 2, 3, 4, 5, 6, 7, 8], true)
        .expect("import zc");
    assert_eq!(m_zc, DlPackImportMode::ZeroCopyReadOnlyTransfer);
    let (imp_cp, m_cp) = reg
        .import_tensor(&mut heap, &foreign_ro, &[1, 2, 3, 4, 5, 6, 7, 8], false)
        .expect("import copy");
    assert_eq!(m_cp, DlPackImportMode::CopiedImmutable);

    let mut foreign_mut = foreign_ro.clone();
    foreign_mut.flags = 0;
    // Unknown capsule ID must be rejected fail-closed by request_mutable_view (P0-2).
    assert_eq!(
        reg.request_mutable_view(&foreign_mut),
        Err(DlPackError::UnknownCapsule(foreign_mut.capsule_id))
    );
    let (imp_m, m_m) = reg
        .import_tensor(&mut heap, &foreign_mut, &[1, 2, 3, 4, 5, 6, 7, 8], true)
        .expect("import mut");
    assert_eq!(m_m, DlPackImportMode::CopiedImmutable);

    assert!(matches!(
        reg.import_tensor(&mut heap, &foreign_ro, &[1, 2], true),
        Err(DlPackError::BufferTooSmall { .. })
    ));
    let mut bad_ndim = foreign_ro.clone();
    bad_ndim.tensor.ndim = 99;
    assert!(matches!(
        reg.import_tensor(&mut heap, &bad_ndim, &[0; 8], true),
        Err(DlPackError::InvalidGeometry(_))
    ));
    let mut bad_req = foreign_ro.clone();
    bad_req.tensor.required_bytes = 4;
    assert!(matches!(
        reg.import_tensor(&mut heap, &bad_req, &[0; 8], true),
        Err(DlPackError::InvalidGeometry(_))
    ));
    let mut bad_geom = foreign_ro.clone();
    bad_geom.tensor.shape = vec![-1];
    assert!(matches!(
        reg.import_tensor(&mut heap, &bad_geom, &[0; 8], true),
        Err(DlPackError::InvalidGeometry(_))
    ));
    let mut bad_ver = foreign_ro;
    bad_ver.version.major = 2;
    assert_eq!(
        reg.import_tensor(&mut heap, &bad_ver, &[0; 8], true)
            .unwrap_err(),
        DlPackError::UnsupportedVersion { major: 2, minor: 0 }
    );

    for w in [imp_zc, imp_cp, imp_m] {
        heap.release(w).expect("release imp");
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn lent_argument_boundary_validators() {
    assert!(
        validate_lent_slice(
            0,
            LentSliceDesc {
                len: 0,
                is_null: true
            }
        )
        .is_ok()
    );
    assert!(
        validate_lent_slice(
            0,
            LentSliceDesc {
                len: 3,
                is_null: false
            }
        )
        .is_ok()
    );
    let rep = validate_lent_slice(
        1,
        LentSliceDesc {
            len: 3,
            is_null: true,
        },
    )
    .unwrap_err();
    assert_eq!(rep.param_index, 1);
    assert_eq!(rep.reason, InvalidArgReason::NullPointerWithNonZeroLen);

    assert_eq!(
        validate_lent_str(
            0,
            LentStrDesc {
                len: 0,
                is_null: true,
                raw_with_nul: &[],
            }
        ),
        Ok("")
    );
    assert_eq!(
        validate_lent_str(
            0,
            LentStrDesc {
                len: 5,
                is_null: false,
                raw_with_nul: b"a\0b\0c\0",
            }
        ),
        Ok("a\0b\0c")
    );
    assert_eq!(
        validate_lent_str(
            0,
            LentStrDesc {
                len: 2,
                is_null: true,
                raw_with_nul: b"hi\0",
            }
        )
        .unwrap_err()
        .reason,
        InvalidArgReason::NullPointerWithNonZeroLen
    );
    assert_eq!(
        validate_lent_str(
            0,
            LentStrDesc {
                len: 2,
                is_null: false,
                raw_with_nul: b"hi!",
            }
        )
        .unwrap_err()
        .reason,
        InvalidArgReason::MissingTrailingNul
    );
    assert_eq!(
        validate_lent_str(
            0,
            LentStrDesc {
                len: 4,
                is_null: false,
                raw_with_nul: b"hi",
            }
        )
        .unwrap_err()
        .reason,
        InvalidArgReason::MissingTrailingNul
    );
    assert_eq!(
        validate_lent_str(
            0,
            LentStrDesc {
                len: 2,
                is_null: false,
                raw_with_nul: &[0xFF, 0xFE, 0],
            }
        )
        .unwrap_err()
        .reason,
        InvalidArgReason::InvalidUtf8
    );

    assert!(validate_ascending_keys(0, &[1i64, 2, 5], Ord::cmp).is_ok());
    assert!(validate_ascending_keys::<i64, _>(0, &[], Ord::cmp).is_ok());
    assert_eq!(
        validate_ascending_keys(2, &[1, 2, 2], Ord::cmp)
            .unwrap_err()
            .reason,
        InvalidArgReason::UnsortedOrDuplicateKeys
    );
    assert_eq!(
        validate_ascending_keys(2, &[1, 5, 3], Ord::cmp)
            .unwrap_err()
            .reason,
        InvalidArgReason::UnsortedOrDuplicateKeys
    );

    assert!(validate_union_tag(3, 2, &[0, 1, 2]).is_ok());
    assert_eq!(
        validate_union_tag(3, 9, &[0, 1, 2]).unwrap_err().reason,
        InvalidArgReason::InvalidUnionTag
    );
}
