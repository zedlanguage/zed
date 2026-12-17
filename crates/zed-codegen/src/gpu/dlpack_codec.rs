//! DLPack v1.0 descriptor validation, stride/contiguity calculation, wire codec, and `O(1)` lookup.
#![forbid(unsafe_code)]

use super::dlpack::{
    DLPACK_FLAG_IS_COPIED, DLPACK_FLAG_READ_ONLY, DLPACK_MAJOR_VERSION, DLPACK_MAX_NDIM,
    DLPACK_MINOR_VERSION, DlDataType, DlDataTypeCode, DlDevice, DlDeviceType, DlManagedTensorDesc,
    DlPackError, DlTensorDesc,
};

/// Validates a [`DlDataType`] against its bit-width rules and target [`DlDeviceType`].
pub fn validate_dtype(device: DlDeviceType, dtype: DlDataType) -> Result<(), DlPackError> {
    let valid_bits = match dtype.code {
        DlDataTypeCode::Int | DlDataTypeCode::UInt => {
            matches!(dtype.bits, 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128)
        }
        DlDataTypeCode::Float => matches!(dtype.bits, 16 | 32 | 64),
        DlDataTypeCode::OpaqueHandle => dtype.bits == 64,
        DlDataTypeCode::Bfloat => dtype.bits == 16,
        DlDataTypeCode::Complex => matches!(dtype.bits, 64 | 128),
        DlDataTypeCode::Bool
        | DlDataTypeCode::Float8E3m4
        | DlDataTypeCode::Float8E4m3
        | DlDataTypeCode::Float8E4m3b11fnuz
        | DlDataTypeCode::Float8E4m3fn
        | DlDataTypeCode::Float8E4m3fnuz
        | DlDataTypeCode::Float8E5m2 => dtype.bits == 8,
        DlDataTypeCode::Float4E2m1fn => dtype.bits == 4,
        DlDataTypeCode::Float6E2m3fn | DlDataTypeCode::Float6E3m2fn => dtype.bits == 6,
    };
    if !valid_bits || dtype.lanes == 0 || dtype.lanes > 64 {
        return Err(DlPackError::InvalidDtype {
            code: dtype.code.code(),
            bits: dtype.bits,
            lanes: dtype.lanes,
        });
    }
    let metal_f64 = device == DlDeviceType::Metal
        && ((dtype.code == DlDataTypeCode::Float && dtype.bits == 64)
            || (dtype.code == DlDataTypeCode::Complex && dtype.bits == 128));
    let gpu_i128 = matches!(device, DlDeviceType::Vulkan | DlDeviceType::Metal)
        && matches!(dtype.code, DlDataTypeCode::Int | DlDataTypeCode::UInt)
        && dtype.bits == 128;
    if metal_f64 || gpu_i128 {
        return Err(DlPackError::UnsupportedDeviceDtype { device, dtype });
    }
    Ok(())
}

/// Computes canonical C row-major element strides for `shape`.
pub fn c_contiguous_strides(shape: &[i64]) -> Result<Vec<i64>, DlPackError> {
    if shape.len() > DLPACK_MAX_NDIM || shape.iter().any(|&d| d < 0) {
        return Err(DlPackError::InvalidShape);
    }
    let mut strides = vec![0i64; shape.len()];
    let mut acc = 1i64;
    for (idx, &d) in shape.iter().enumerate().rev() {
        strides[idx] = acc;
        let factor = if d == 0 { 1 } else { d };
        acc = acc.checked_mul(factor).ok_or(DlPackError::Overflow)?;
    }
    Ok(strides)
}

/// Returns `true` when `(shape, strides)` is C row-major contiguous.
#[must_use]
pub fn is_c_contiguous(shape: &[i64], strides: &[i64]) -> bool {
    if shape.len() != strides.len() {
        return false;
    }
    let mut expected = 1i64;
    for (&d, &s) in shape.iter().zip(strides.iter()).rev() {
        if d < 0 || s < 0 {
            return false;
        }
        if d > 1 {
            if s != expected {
                return false;
            }
            let Some(next) = expected.checked_mul(d) else {
                return false;
            };
            expected = next;
        }
    }
    true
}

/// Returns `true` when `(shape, strides)` is Fortran column-major contiguous.
#[must_use]
pub fn is_f_contiguous(shape: &[i64], strides: &[i64]) -> bool {
    if shape.len() != strides.len() {
        return false;
    }
    let mut expected = 1i64;
    for (&d, &s) in shape.iter().zip(strides.iter()) {
        if d < 0 || s < 0 {
            return false;
        }
        if d > 1 {
            if s != expected {
                return false;
            }
            let Some(next) = expected.checked_mul(d) else {
                return false;
            };
            expected = next;
        }
    }
    true
}

/// Validates and constructs a zero-copy [`DlManagedTensorDesc`] (`strides_in.is_empty()` infers C strides).
pub fn build_dlpack_managed(
    device: DlDevice,
    dtype: DlDataType,
    shape: &[i64],
    strides_in: &[i64],
    byte_offset: u64,
    backing_bytes: u64,
    flags: u64,
) -> Result<DlManagedTensorDesc, DlPackError> {
    if device.device_id < 0 {
        return Err(DlPackError::InvalidDeviceId(device.device_id));
    }
    validate_dtype(device.device_type, dtype)?;
    if shape.len() > DLPACK_MAX_NDIM || shape.iter().any(|&d| d < 0) {
        return Err(DlPackError::InvalidShape);
    }
    let strides = if strides_in.is_empty() {
        c_contiguous_strides(shape)?
    } else if strides_in.len() != shape.len() || strides_in.iter().any(|&s| s < 0) {
        return Err(DlPackError::InvalidStride);
    } else {
        strides_in.to_vec()
    };
    let item_bits = u64::from(dtype.bits) * u64::from(dtype.lanes);
    let align = (item_bits / 8).max(1);
    if !byte_offset.is_multiple_of(align) {
        return Err(DlPackError::UnalignedByteOffset { byte_offset, align });
    }
    let (required_bytes, total_elems) =
        compute_span_and_elems(item_bits, shape, &strides, byte_offset)?;
    if backing_bytes < required_bytes {
        return Err(DlPackError::BufferTooSmall {
            backing: backing_bytes,
            required: required_bytes,
        });
    }
    let read_only = (flags & DLPACK_FLAG_READ_ONLY) != 0;
    let copied = (flags & DLPACK_FLAG_IS_COPIED) != 0;
    let aliased = shape.iter().zip(&strides).any(|(&d, &s)| d > 1 && s == 0);
    if aliased && !read_only {
        return Err(DlPackError::MutableBroadcastAlias);
    }
    let is_c = is_c_contiguous(shape, &strides);
    let is_f = is_f_contiguous(shape, &strides);
    Ok(DlManagedTensorDesc {
        version_major: DLPACK_MAJOR_VERSION,
        version_minor: DLPACK_MINOR_VERSION,
        flags,
        tensor: DlTensorDesc {
            device,
            ndim: shape.len() as u32,
            dtype,
            shape: shape.to_vec(),
            strides,
            byte_offset,
        },
        is_c_contiguous: is_c,
        is_f_contiguous: is_f,
        is_zero_copy: !copied && (read_only || !aliased),
        required_bytes,
        total_elems,
    })
}

fn compute_span_and_elems(
    item_bits: u64,
    shape: &[i64],
    strides: &[i64],
    byte_offset: u64,
) -> Result<(u64, u64), DlPackError> {
    let mut elems = 1u64;
    let mut max_idx = 0u64;
    let mut has_zero = false;
    for (&d, &s) in shape.iter().zip(strides) {
        if d == 0 {
            has_zero = true;
            elems = 0;
        } else {
            elems = elems.checked_mul(d as u64).ok_or(DlPackError::Overflow)?;
            let delta = ((d - 1) as u64)
                .checked_mul(s as u64)
                .ok_or(DlPackError::Overflow)?;
            max_idx = max_idx.checked_add(delta).ok_or(DlPackError::Overflow)?;
        }
    }
    if has_zero {
        return Ok((byte_offset, 0));
    }
    let span_elems = if shape.is_empty() {
        1
    } else {
        max_idx.checked_add(1).ok_or(DlPackError::Overflow)?
    };
    let total_bits = span_elems
        .checked_mul(item_bits)
        .ok_or(DlPackError::Overflow)?;
    let payload = total_bits.div_ceil(8);
    let required = byte_offset
        .checked_add(payload)
        .ok_or(DlPackError::Overflow)?;
    Ok((required, elems))
}

/// Encodes a [`DlManagedTensorDesc`] into canonical 64-bit DLPack v1.0 wire words (`11 + 2 * ndim`).
#[must_use]
pub fn encode_dlpack_words(mt: &DlManagedTensorDesc) -> Vec<u64> {
    let t = &mt.tensor;
    let mut words = Vec::with_capacity(11 + 2 * t.shape.len());
    words.extend_from_slice(&[
        u64::from(mt.version_major),
        u64::from(mt.version_minor),
        mt.flags,
        u64::from(t.device.device_type.code()),
        t.device.device_id as u64,
        u64::from(t.dtype.code.code()),
        u64::from(t.dtype.bits),
        u64::from(t.dtype.lanes),
        u64::from(t.ndim),
        t.byte_offset,
        mt.required_bytes,
    ]);
    words.extend(t.shape.iter().map(|&d| d as u64));
    words.extend(t.strides.iter().map(|&s| s as u64));
    words
}

/// Decodes and re-verifies canonical DLPack wire `words` against `backing_bytes`; fails closed on tamper.
pub fn verify_dlpack_words(words: &[u64], backing_bytes: u64) -> Result<u64, DlPackError> {
    if words.len() < 11 {
        return Err(DlPackError::InvalidHeader);
    }
    let ndim = usize::try_from(words[8]).map_err(|_| DlPackError::InvalidHeader)?;
    if words[0] != u64::from(DLPACK_MAJOR_VERSION)
        || words[1] != u64::from(DLPACK_MINOR_VERSION)
        || ndim > DLPACK_MAX_NDIM
        || words.len() != 11 + 2 * ndim
    {
        return Err(DlPackError::InvalidHeader);
    }
    let dev_code = u32::try_from(words[3]).map_err(|_| DlPackError::InvalidHeader)?;
    let dev_id = i32::try_from(words[4]).map_err(|_| DlPackError::InvalidDeviceId(-1))?;
    let dt_code = u8::try_from(words[5]).map_err(|_| DlPackError::InvalidHeader)?;
    let bits = u8::try_from(words[6]).map_err(|_| DlPackError::InvalidHeader)?;
    let lanes = u16::try_from(words[7]).map_err(|_| DlPackError::InvalidHeader)?;
    let device = DlDevice {
        device_type: DlDeviceType::try_from_code(dev_code)?,
        device_id: dev_id,
    };
    let dtype = DlDataType {
        code: DlDataTypeCode::try_from_code(dt_code)?,
        bits,
        lanes,
    };
    let shape: Vec<i64> = words[11..11 + ndim].iter().map(|&w| w as i64).collect();
    let strides: Vec<i64> = words[11 + ndim..11 + 2 * ndim]
        .iter()
        .map(|&w| w as i64)
        .collect();
    let built = build_dlpack_managed(
        device,
        dtype,
        &shape,
        &strides,
        words[9],
        backing_bytes,
        words[2],
    )?;
    if built.required_bytes != words[10] {
        return Err(DlPackError::InvalidHeader);
    }
    Ok(built.required_bytes)
}

/// Zero-allocation `O(1)` DLPack device + dtype descriptor lookup (`ExpectZero` PMU fast path).
#[inline(never)]
#[must_use]
pub fn lookup_dlpack_descriptor_o1(seed: u64) -> u64 {
    const DEVS: [DlDeviceType; 4] = [
        DlDeviceType::Cpu,
        DlDeviceType::Cuda,
        DlDeviceType::Vulkan,
        DlDeviceType::Rocm,
    ];
    let dev = DEVS[(seed & 3) as usize];
    let code_raw = (seed & 15) as u8;
    let bits: u8 = match code_raw {
        0..=2 => 32,
        3 | 5 => 64,
        4 => 16,
        13 => 4,
        14 | 15 => 6,
        _ => 8,
    };
    let ok = DlDataTypeCode::try_from_code(code_raw)
        .and_then(|code| {
            validate_dtype(
                dev,
                DlDataType {
                    code,
                    bits,
                    lanes: 1,
                },
            )
        })
        .is_ok();
    u64::from(dev.code()) * 100 + u64::from(code_raw) * 10 + u64::from(bits) + u64::from(ok)
}
