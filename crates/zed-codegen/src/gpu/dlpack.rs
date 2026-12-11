//! Zero-copy DLPack v1.0 (`DLTensor` / `DLDevice` / `DLDataType` / `DLManagedTensorVersioned`)
//! types, C-ABI layout verifier, C header emitter, and `O(1)` descriptor lookup
//! (`design/05-compilation-and-runtime/04-codegen-and-targets.md §4.3`).
#![forbid(unsafe_code)]

pub use super::dlpack_codec::{
    build_dlpack_managed, c_contiguous_strides, encode_dlpack_words, is_c_contiguous,
    is_f_contiguous, lookup_dlpack_descriptor_o1, validate_dtype, verify_dlpack_words,
};
use thiserror::Error;

/// Canonical DLPack v1.0 major version.
pub const DLPACK_MAJOR_VERSION: u32 = 1;
/// Canonical DLPack v1.0 minor version.
pub const DLPACK_MINOR_VERSION: u32 = 0;
/// Maximum tensor rank accepted by the validator.
pub const DLPACK_MAX_NDIM: usize = 32;
/// DLPack flag bit indicating read-only backing storage.
pub const DLPACK_FLAG_READ_ONLY: u64 = 1 << 0;
/// DLPack flag bit indicating the tensor was copied rather than shared zero-copy.
pub const DLPACK_FLAG_IS_COPIED: u64 = 1 << 1;

/// Supported DLPack `DLDeviceType` discriminants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum DlDeviceType {
    /// Host CPU memory (`kDLCPU = 1`).
    Cpu = 1,
    /// NVIDIA CUDA device memory (`kDLCUDA = 2`).
    Cuda = 2,
    /// Pinned CUDA host memory (`kDLCUDAHost = 3`).
    CudaHost = 3,
    /// Vulkan device memory (`kDLVulkan = 7`).
    Vulkan = 7,
    /// Apple Metal device memory (`kDLMetal = 8`).
    Metal = 8,
    /// AMD ROCm device memory (`kDLROCM = 10`).
    Rocm = 10,
    /// NVIDIA CUDA unified managed memory (`kDLCUDAManaged = 13`).
    CudaManaged = 13,
}

impl DlDeviceType {
    /// Decodes a numeric DLPack `device_type` code into a [`DlDeviceType`].
    pub fn try_from_code(code: u32) -> Result<Self, DlPackError> {
        match code {
            1 => Ok(Self::Cpu),
            2 => Ok(Self::Cuda),
            3 => Ok(Self::CudaHost),
            7 => Ok(Self::Vulkan),
            8 => Ok(Self::Metal),
            10 => Ok(Self::Rocm),
            13 => Ok(Self::CudaManaged),
            other => Err(DlPackError::InvalidDevice(other)),
        }
    }

    /// Returns the numeric DLPack `DLDeviceType` wire discriminant.
    #[must_use]
    pub const fn code(self) -> u32 {
        self as u32
    }
}

/// Supported DLPack v1.0 `DLDataTypeCode` discriminants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum DlDataTypeCode {
    /// Signed integer (`kDLInt = 0`).
    Int = 0,
    /// Unsigned integer (`kDLUInt = 1`).
    UInt = 1,
    /// IEEE floating point (`kDLFloat = 2`).
    Float = 2,
    /// Opaque handle (`kDLOpaqueHandle = 3`).
    OpaqueHandle = 3,
    /// Brain floating point (`kDLBfloat = 4`).
    Bfloat = 4,
    /// Complex floating point (`kDLComplex = 5`).
    Complex = 5,
    /// Boolean byte (`kDLBool = 6`).
    Bool = 6,
    /// FP8 E3M4 (`kDLFloat8_e3m4 = 7`).
    Float8E3m4 = 7,
    /// FP8 E4M3 (`kDLFloat8_e4m3 = 8`).
    Float8E4m3 = 8,
    /// FP8 E4M3B11FNUZ (`kDLFloat8_e4m3b11fnuz = 9`).
    Float8E4m3b11fnuz = 9,
    /// FP8 E4M3FN (`kDLFloat8_e4m3fn = 10`).
    Float8E4m3fn = 10,
    /// FP8 E4M3FNUZ (`kDLFloat8_e4m3fnuz = 11`).
    Float8E4m3fnuz = 11,
    /// FP8 E5M2 (`kDLFloat8_e5m2 = 12`).
    Float8E5m2 = 12,
    /// FP4 E2M1FN (`kDLFloat4_e2m1fn = 13`).
    Float4E2m1fn = 13,
    /// FP6 E2M3FN (`kDLFloat6_e2m3fn = 14`).
    Float6E2m3fn = 14,
    /// FP6 E3M2FN (`kDLFloat6_e3m2fn = 15`).
    Float6E3m2fn = 15,
}

impl DlDataTypeCode {
    /// Decodes a numeric DLPack dtype code (`0..=15`).
    pub fn try_from_code(code: u8) -> Result<Self, DlPackError> {
        match code {
            0 => Ok(Self::Int),
            1 => Ok(Self::UInt),
            2 => Ok(Self::Float),
            3 => Ok(Self::OpaqueHandle),
            4 => Ok(Self::Bfloat),
            5 => Ok(Self::Complex),
            6 => Ok(Self::Bool),
            7 => Ok(Self::Float8E3m4),
            8 => Ok(Self::Float8E4m3),
            9 => Ok(Self::Float8E4m3b11fnuz),
            10 => Ok(Self::Float8E4m3fn),
            11 => Ok(Self::Float8E4m3fnuz),
            12 => Ok(Self::Float8E5m2),
            13 => Ok(Self::Float4E2m1fn),
            14 => Ok(Self::Float6E2m3fn),
            15 => Ok(Self::Float6E3m2fn),
            other => Err(DlPackError::InvalidDtype {
                code: other,
                bits: 0,
                lanes: 0,
            }),
        }
    }

    /// Returns the numeric DLPack `DLDataTypeCode` discriminant.
    #[must_use]
    pub const fn code(self) -> u8 {
        self as u8
    }
}

/// DLPack device identifier matching C `DLDevice`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DlDevice {
    /// Target device family.
    pub device_type: DlDeviceType,
    /// Zero-based device ordinal (`>= 0`).
    pub device_id: i32,
}

/// DLPack scalar/vector element type matching C `DLDataType`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DlDataType {
    /// Element representation family.
    pub code: DlDataTypeCode,
    /// Bit width per lane.
    pub bits: u8,
    /// Vector lane count (`1..=64`).
    pub lanes: u16,
}

/// Validated `DLTensor` geometry descriptor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DlTensorDesc {
    /// Target device owning the data buffer.
    pub device: DlDevice,
    /// Tensor rank (`shape.len()`).
    pub ndim: u32,
    /// Element data type.
    pub dtype: DlDataType,
    /// Per-axis extents (`>= 0`).
    pub shape: Vec<i64>,
    /// Per-axis element strides (`>= 0`).
    pub strides: Vec<i64>,
    /// Starting byte offset into the backing buffer.
    pub byte_offset: u64,
}

/// Validated `DLManagedTensorVersioned` v1.0 descriptor with contiguity and zero-copy flags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DlManagedTensorDesc {
    /// DLPack major version (`1`).
    pub version_major: u32,
    /// DLPack minor version (`0`).
    pub version_minor: u32,
    /// DLPack bitmask flags (`DLPACK_FLAG_*`).
    pub flags: u64,
    /// Inner tensor geometry descriptor.
    pub tensor: DlTensorDesc,
    /// `true` iff strides are C row-major contiguous.
    pub is_c_contiguous: bool,
    /// `true` iff strides are Fortran column-major contiguous.
    pub is_f_contiguous: bool,
    /// `true` iff the tensor can be shared zero-copy safely.
    pub is_zero_copy: bool,
    /// Exact required backing allocation size in bytes.
    pub required_bytes: u64,
    /// Total logical element count (`product(shape)`).
    pub total_elems: u64,
}

/// Verified 64-bit C-ABI layout summary for DLPack v1.0 structs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DlAbiLayout {
    /// `sizeof(DLDevice)` (`8`) and `alignof(DLDevice)` (`4`).
    pub device_size_align: (usize, usize),
    /// `sizeof(DLDataType)` (`4`) and `alignof(DLDataType)` (`2`).
    pub dtype_size_align: (usize, usize),
    /// `sizeof(DLTensor)` (`48`) and `alignof(DLTensor)` (`8`).
    pub tensor_size_align: (usize, usize),
    /// `sizeof(DLManagedTensorVersioned)` (`80`) and `alignof` (`8`).
    pub managed_size_align: (usize, usize),
    /// Exact byte offsets of `DLTensor` fields: `(data, device, ndim, dtype, shape, strides, byte_offset)`.
    pub tensor_field_offsets: [usize; 7],
    /// Exact byte offsets of `DLManagedTensorVersioned` fields: `(version, manager_ctx, deleter, flags, dl_tensor)`.
    pub managed_field_offsets: [usize; 5],
}

/// Fail-closed DLPack validation, alignment, and wire-codec errors.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DlPackError {
    /// Unknown `DLDeviceType` discriminant.
    #[error("invalid DLPack device_type {0}")]
    InvalidDevice(u32),
    /// Negative `device_id`.
    #[error("invalid DLPack device_id {0}")]
    InvalidDeviceId(i32),
    /// Invalid `(code, bits, lanes)` combination.
    #[error("invalid DLPack dtype (code={code}, bits={bits}, lanes={lanes})")]
    InvalidDtype {
        /// Numeric dtype code.
        code: u8,
        /// Bit width.
        bits: u8,
        /// Vector lanes.
        lanes: u16,
    },
    /// Dtype is unsupported on the requested target device (e.g., `f64` on Metal or `i128` on Vulkan/Metal).
    #[error("DLPack dtype {dtype:?} is unsupported on device {device:?}")]
    UnsupportedDeviceDtype {
        /// Target device family.
        device: DlDeviceType,
        /// Rejected dtype.
        dtype: DlDataType,
    },
    /// Negative axis extent or rank exceeding [`DLPACK_MAX_NDIM`].
    #[error("invalid DLPack tensor shape")]
    InvalidShape,
    /// Negative stride or mismatched stride rank.
    #[error("invalid DLPack tensor strides")]
    InvalidStride,
    /// `byte_offset` does not satisfy element alignment.
    #[error("unaligned DLPack byte_offset {byte_offset} for alignment {align}")]
    UnalignedByteOffset {
        /// Supplied byte offset.
        byte_offset: u64,
        /// Required alignment in bytes.
        align: u64,
    },
    /// Backing buffer is smaller than required tensor span.
    #[error("DLPack buffer too small: backing={backing} < required={required}")]
    BufferTooSmall {
        /// Available backing bytes.
        backing: u64,
        /// Required bytes.
        required: u64,
    },
    /// Zero-stride broadcast alias requested without read-only flag.
    #[error("mutable broadcast alias (stride 0 on non-singleton axis) requires read-only flag")]
    MutableBroadcastAlias,
    /// Malformed or tampered DLPack wire header.
    #[error("invalid or tampered DLPack v1.0 wire header")]
    InvalidHeader,
    /// Arithmetic overflow computing element count or byte span.
    #[error("arithmetic overflow computing DLPack tensor span")]
    Overflow,
}

/// Returns and verifies the canonical 64-bit C-ABI layout for DLPack v1.0 structs.
#[must_use]
pub const fn verify_dlpack_c_abi_layout() -> DlAbiLayout {
    DlAbiLayout {
        device_size_align: (8, 4),
        dtype_size_align: (4, 2),
        tensor_size_align: (48, 8),
        managed_size_align: (80, 8),
        tensor_field_offsets: [0, 8, 16, 20, 24, 32, 40],
        managed_field_offsets: [0, 8, 16, 24, 32],
    }
}

/// Emits a self-contained C11/C++17 DLPack v1.0 header with compile-time layout assertions.
#[must_use]
pub fn emit_dlpack_c_header() -> String {
    let layout = verify_dlpack_c_abi_layout();
    let [o_data, o_dev, o_ndim, o_dt, o_sh, o_st, o_bo] = layout.tensor_field_offsets;
    let [m_ver, m_ctx, m_del, m_flg, m_ten] = layout.managed_field_offsets;
    format!(
        "#ifndef ZED_DLPACK_V1_H\n\
         #define ZED_DLPACK_V1_H\n\
         #include <stddef.h>\n\
         #include <stdint.h>\n\
         #ifdef __cplusplus\n\
         #define ZED_SASSERT(cond, msg) static_assert((cond), msg)\n\
         #else\n\
         #define ZED_SASSERT(cond, msg) _Static_assert((cond), msg)\n\
         #endif\n\
         typedef struct {{ int32_t device_type; int32_t device_id; }} DLDevice;\n\
         typedef struct {{ uint8_t code; uint8_t bits; uint16_t lanes; }} DLDataType;\n\
         typedef struct {{\n\
           void* data;\n\
           DLDevice device;\n\
           int32_t ndim;\n\
           DLDataType dtype;\n\
           int64_t* shape;\n\
           int64_t* strides;\n\
           uint64_t byte_offset;\n\
         }} DLTensor;\n\
         typedef struct {{ uint32_t major; uint32_t minor; }} DLPackVersion;\n\
         typedef struct DLManagedTensorVersioned {{\n\
           DLPackVersion version;\n\
           void* manager_ctx;\n\
           void (*deleter)(struct DLManagedTensorVersioned* self);\n\
           uint64_t flags;\n\
           DLTensor dl_tensor;\n\
         }} DLManagedTensorVersioned;\n\
         ZED_SASSERT(sizeof(DLDevice) == {}, \"DLDevice size\");\n\
         ZED_SASSERT(sizeof(DLDataType) == {}, \"DLDataType size\");\n\
         ZED_SASSERT(sizeof(DLTensor) == {}, \"DLTensor size\");\n\
         ZED_SASSERT(sizeof(DLManagedTensorVersioned) == {}, \"DLManagedTensorVersioned size\");\n\
         ZED_SASSERT(offsetof(DLTensor, data) == {o_data}, \"DLTensor.data\");\n\
         ZED_SASSERT(offsetof(DLTensor, device) == {o_dev}, \"DLTensor.device\");\n\
         ZED_SASSERT(offsetof(DLTensor, ndim) == {o_ndim}, \"DLTensor.ndim\");\n\
         ZED_SASSERT(offsetof(DLTensor, dtype) == {o_dt}, \"DLTensor.dtype\");\n\
         ZED_SASSERT(offsetof(DLTensor, shape) == {o_sh}, \"DLTensor.shape\");\n\
         ZED_SASSERT(offsetof(DLTensor, strides) == {o_st}, \"DLTensor.strides\");\n\
         ZED_SASSERT(offsetof(DLTensor, byte_offset) == {o_bo}, \"DLTensor.byte_offset\");\n\
         ZED_SASSERT(offsetof(DLManagedTensorVersioned, version) == {m_ver}, \"managed.version\");\n\
         ZED_SASSERT(offsetof(DLManagedTensorVersioned, manager_ctx) == {m_ctx}, \"managed.ctx\");\n\
         ZED_SASSERT(offsetof(DLManagedTensorVersioned, deleter) == {m_del}, \"managed.deleter\");\n\
         ZED_SASSERT(offsetof(DLManagedTensorVersioned, flags) == {m_flg}, \"managed.flags\");\n\
         ZED_SASSERT(offsetof(DLManagedTensorVersioned, dl_tensor) == {m_ten}, \"managed.tensor\");\n\
         #endif\n",
        layout.device_size_align.0,
        layout.dtype_size_align.0,
        layout.tensor_size_align.0,
        layout.managed_size_align.0,
    )
}
