//! Safe-Rust `DLPack` v1.0 (`DLManagedTensorVersioned`) read-only tensor
//! exchange and `held(by:)` refcount-pinned deleter capsules
//! (`design/05-06 §§3, 9.5`).

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::heap::{ObjTag, RtError};

pub use super::dlpack_registry::HeldTensorRegistry;

/// DLPack v1.0 major protocol version.
pub const DLPACK_MAJOR_VERSION: u32 = 1;
/// DLPack v1.0 minor protocol version.
pub const DLPACK_MINOR_VERSION: u32 = 0;
/// Bitmask flag indicating the tensor buffer is strictly read-only (`1 << 0`).
pub const DLPACK_FLAG_BITMASK_READ_ONLY: u64 = 1 << 0;
/// Bitmask flag indicating the producer copied the tensor buffer (`1 << 1`).
pub const DLPACK_FLAG_BITMASK_IS_COPIED: u64 = 1 << 1;
/// Bitmask flag indicating sub-byte elements are padded (`1 << 2`).
pub const DLPACK_FLAG_BITMASK_IS_SUBBYTE_TYPE_PADDED: u64 = 1 << 2;
/// Maximum tensor rank supported by Zed `DLPack` v1.0 descriptors (`design/05-06 §9.5`).
pub const MAX_DLPACK_RANK: usize = 32;

/// DLPack protocol version tuple (`DLPackVersion`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DLPackVersion {
    /// Major ABI version (must be `1`).
    pub major: u32,
    /// Minor ABI version (`0` for DLPack v1.0).
    pub minor: u32,
}

impl DLPackVersion {
    /// Standard DLPack v1.0 version constant.
    pub const V1_0: Self = Self {
        major: DLPACK_MAJOR_VERSION,
        minor: DLPACK_MINOR_VERSION,
    };
}

/// Standard DLPack v1.0 device type discriminant (`DLDeviceType`).
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DLDeviceType {
    /// Host CPU memory (`kDLCPU = 1`).
    Cpu = 1,
    /// NVIDIA CUDA device memory (`kDLCUDA = 2`).
    Cuda = 2,
    /// Pinned CUDA host memory (`kDLCUDAHost = 3`).
    CudaHost = 3,
    /// OpenCL device memory (`kDLOpenCL = 4`).
    OpenCl = 4,
    /// Vulkan buffer memory (`kDLVulkan = 7`).
    Vulkan = 7,
    /// Apple Metal device memory (`kDLMetal = 8`).
    Metal = 8,
    /// AMD ROCm device memory (`kDLROCM = 10`).
    Rocm = 10,
    /// WebGPU device memory (`kDLWebGPU = 15`).
    WebGpu = 15,
}

/// Device descriptor (`DLDevice`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DLDevice {
    /// Target memory device kind.
    pub device_type: DLDeviceType,
    /// Zero-based device ordinal (`0` for host CPU).
    pub device_id: i32,
}

impl DLDevice {
    /// Default host CPU device `(kDLCPU, 0)`.
    pub const CPU: Self = Self {
        device_type: DLDeviceType::Cpu,
        device_id: 0,
    };
}

/// Standard DLPack element type code (`DLDataTypeCode`).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DLDataTypeCode {
    /// Signed integer (`kDLInt = 0`).
    Int = 0,
    /// Unsigned integer (`kDLUInt = 1`).
    UInt = 1,
    /// IEEE-754 floating-point (`kDLFloat = 2`).
    Float = 2,
    /// Opaque handle (`kDLOpaqueHandle = 3`).
    OpaqueHandle = 3,
    /// Brain floating-point (`kDLBfloat = 4`).
    BFloat = 4,
    /// Complex floating-point pair (`kDLComplex = 5`).
    Complex = 5,
    /// Boolean (`kDLBool = 6`).
    Bool = 6,
}

/// Element data type descriptor (`DLDataType`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DLDataType {
    /// Type family discriminant.
    pub code: DLDataTypeCode,
    /// Element scalar bit width (e.g., `8`, `16`, `32`, `64`).
    pub bits: u8,
    /// SIMD vector lane count (`1` for scalar elements).
    pub lanes: u16,
}

impl DLDataType {
    /// Standard scalar IEEE-754 `f32`.
    pub const F32: Self = Self {
        code: DLDataTypeCode::Float,
        bits: 32,
        lanes: 1,
    };
    /// Standard scalar IEEE-754 `f64`.
    pub const F64: Self = Self {
        code: DLDataTypeCode::Float,
        bits: 64,
        lanes: 1,
    };
    /// Standard scalar signed `i32`.
    pub const I32: Self = Self {
        code: DLDataTypeCode::Int,
        bits: 32,
        lanes: 1,
    };
    /// Standard scalar signed `i64`.
    pub const I64: Self = Self {
        code: DLDataTypeCode::Int,
        bits: 64,
        lanes: 1,
    };
    /// Standard scalar unsigned `u8`.
    pub const U8: Self = Self {
        code: DLDataTypeCode::UInt,
        bits: 8,
        lanes: 1,
    };

    /// Returns exact element stride size in bytes, failing closed on zero or non-byte-aligned bit widths.
    pub fn item_bytes(self) -> Result<usize, DlPackError> {
        if self.bits == 0 || self.lanes == 0 || !self.bits.is_multiple_of(8) {
            return Err(DlPackError::InvalidDataType {
                bits: self.bits,
                lanes: self.lanes,
            });
        }
        let elem_bits = u32::from(self.bits).saturating_mul(u32::from(self.lanes));
        Ok((elem_bits / 8) as usize)
    }
}

/// Safe descriptor corresponding to `DLTensor`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DLTensorDescriptor {
    /// Byte offset from the start of the pinned backing buffer.
    pub byte_offset: u64,
    /// Memory device hosting this tensor.
    pub device: DLDevice,
    /// Tensor rank (`shape.len()`).
    pub ndim: u32,
    /// Element scalar/vector data type.
    pub dtype: DLDataType,
    /// Non-negative extent along each dimension.
    pub shape: Vec<i64>,
    /// Element strides along each dimension (explicit C row-major when defaulted).
    pub strides: Vec<i64>,
    /// Verified minimum backing byte length required to cover all addressed elements.
    pub required_bytes: usize,
}

/// Safe descriptor corresponding to `DLManagedTensorVersioned` (`DLPack` v1.0).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DLManagedTensorVersioned {
    /// DLPack ABI version (`1.0`).
    pub version: DLPackVersion,
    /// Unique monotonic capsule handle owned by [`HeldTensorRegistry`].
    pub capsule_id: u64,
    /// Logical `held(by: holder_id)` holder identifier.
    pub holder_id: u64,
    /// DLPack v1.0 bitmask flags (always includes [`DLPACK_FLAG_BITMASK_READ_ONLY`] on Zed export).
    pub flags: u64,
    /// Underlying tensor geometry, data type, device, and offset descriptor.
    pub tensor: DLTensorDescriptor,
}

impl DLManagedTensorVersioned {
    /// Returns `true` iff [`DLPACK_FLAG_BITMASK_READ_ONLY`] is set.
    #[must_use]
    pub const fn is_read_only(&self) -> bool {
        (self.flags & DLPACK_FLAG_BITMASK_READ_ONLY) != 0
    }
}

/// Policy outcome returned by [`HeldTensorRegistry::import_tensor`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DlPackImportMode {
    /// Incoming capsule was read-only with exclusive immutable transfer (zero-copy ownership handoff).
    ZeroCopyReadOnlyTransfer,
    /// Incoming capsule was mutable or non-exclusive; copied once into a fresh immutable Zed buffer.
    CopiedImmutable,
}

/// Fail-closed error returned by `DLPack` v1.0 capsule operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DlPackError {
    /// Unsupported DLPack version (only major version `1` is accepted).
    #[error("unsupported DLPack version {major}.{minor}")]
    UnsupportedVersion {
        /// Major version.
        major: u32,
        /// Minor version.
        minor: u32,
    },
    /// Invalid element bit width or lane count.
    #[error("invalid DLDataType: bits={bits}, lanes={lanes}")]
    InvalidDataType {
        /// Declared bit width.
        bits: u8,
        /// Declared lane count.
        lanes: u16,
    },
    /// Negative dimension, negative stride, mismatched rank, or checked arithmetic overflow.
    #[error("invalid tensor shape or strides: {0}")]
    InvalidGeometry(&'static str),
    /// Backing buffer is not a `BytesSlice` or is too small for the addressed tensor span.
    #[error("tensor buffer too small: needed {needed} bytes, backing has {actual} bytes")]
    BufferTooSmall {
        /// Minimum required backing byte length.
        needed: usize,
        /// Actual backing byte length.
        actual: usize,
    },
    /// Backing runtime object is not a raw contiguous `BytesSlice`.
    #[error("expected BytesSlice backing object for DLPack tensor, got {0:?}")]
    UnsupportedBackingTag(ObjTag),
    /// Deleter was invoked on an unknown capsule ID.
    #[error("unknown DLPack capsule id {0}")]
    UnknownCapsule(u64),
    /// Capsule slot table reached `u32::MAX - 1` capacity.
    #[error("DLPack capsule slot table full")]
    CapsuleTableFull,
    /// Deleter was invoked more than once on the same capsule (double-delete rejected).
    #[error("double delete rejected for DLPack capsule id {0}")]
    DoubleDelete(u64),
    /// Deleter was invoked against a different [`crate::RtHeap`] than the capsule's owner.
    #[error("heap mismatch releasing DLPack capsule id {0}")]
    HeapMismatch(u64),
    /// Caller attempted to obtain a mutable view over a read-only or shared Zed tensor.
    #[error("mutable aliasing rejected for read-only/shared DLPack capsule id {0}")]
    MutableAliasRejected(u64),
    /// Underlying runtime heap error.
    #[error("runtime heap error in DLPack operation: {0}")]
    Runtime(#[from] RtError),
}

/// Computes canonical row-major strides (when `strides` is `None`) and the
/// exact checked minimum byte length required to cover every element of the
/// affine tensor layout without overflow (`design/05-06 §9.5`).
pub fn compute_checked_tensor_span(
    dtype: DLDataType,
    shape: &[i64],
    strides: Option<&[i64]>,
    byte_offset: u64,
) -> Result<(Vec<i64>, usize), DlPackError> {
    if shape.len() > MAX_DLPACK_RANK {
        return Err(DlPackError::InvalidGeometry(
            "tensor rank exceeds MAX_DLPACK_RANK",
        ));
    }
    let item_bytes = dtype.item_bytes()? as u64;
    for &dim in shape {
        if dim < 0 {
            return Err(DlPackError::InvalidGeometry("negative tensor dimension"));
        }
    }
    let resolved_strides = if let Some(st) = strides {
        if st.len() != shape.len() {
            return Err(DlPackError::InvalidGeometry(
                "strides length does not match shape rank",
            ));
        }
        for &s in st {
            if s < 0 {
                return Err(DlPackError::InvalidGeometry(
                    "negative stride not supported for immutable zero-copy slice",
                ));
            }
        }
        st.to_vec()
    } else {
        let mut out = vec![0i64; shape.len()];
        let mut stride: i64 = 1;
        for i in (0..shape.len()).rev() {
            out[i] = stride;
            let dim = shape[i].max(1);
            if i > 0 {
                let Some(next) = stride.checked_mul(dim) else {
                    return Err(DlPackError::InvalidGeometry("row-major stride overflow"));
                };
                stride = next;
            }
        }
        out
    };

    let required_u64 = if shape.contains(&0) {
        byte_offset
    } else {
        let mut max_elem_idx: u64 = 0;
        for (&dim, &st) in shape.iter().zip(resolved_strides.iter()) {
            let Some(span) = ((dim - 1) as u64).checked_mul(st as u64) else {
                return Err(DlPackError::InvalidGeometry("tensor index span overflow"));
            };
            let Some(next) = max_elem_idx.checked_add(span) else {
                return Err(DlPackError::InvalidGeometry("tensor index span overflow"));
            };
            max_elem_idx = next;
        }
        let Some(elem_end) = max_elem_idx
            .checked_add(1)
            .and_then(|n| n.checked_mul(item_bytes))
        else {
            return Err(DlPackError::InvalidGeometry("tensor byte span overflow"));
        };
        let Some(total) = byte_offset.checked_add(elem_end) else {
            return Err(DlPackError::InvalidGeometry("tensor byte offset overflow"));
        };
        total
    };
    #[cfg(target_pointer_width = "32")]
    if required_u64 > usize::MAX as u64 {
        return Err(DlPackError::InvalidGeometry(
            "tensor span exceeds addressable memory",
        ));
    }
    Ok((resolved_strides, required_u64 as usize))
}
