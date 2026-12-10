//! Static `abi_map` template prefix embedded into the generated standalone AOT
//! runtime archive (`libzed_aot_rt.a`).

pub(crate) const ARCHIVE_ABI_PREFIX: &str = r#"//! Generated standalone AOT runtime archive crate (zero compiler/kernel deps).

pub mod abi_map {
    pub const INTERNAL_RAT_TAG: u32 = u32::MAX - 1;
    pub const INTERNAL_BYTES_TAG: u32 = u32::MAX - 2;
    pub const INTERNAL_MULTI_PAYLOAD_TAG: u32 = u32::MAX - 3;
    pub const INTERNAL_INTERVAL_SET_TAG: u32 = u32::MAX - 4;
    pub const INTERNAL_RESOURCE_TAG: u32 = u32::MAX - 5;
    pub const F32_OP_FLAG: u32 = 1 << 8;

    #[repr(C)]
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct AtomTable {
        pub div_by_zero: u32,
        pub int_overflow: u32,
        pub out_of_bounds: u32,
        pub invalid: u32,
        pub stack_overflow: u32,
        pub type_mismatch: u32,
        pub arity_mismatch: u32,
        pub alloc_failed: u32,
        pub errs: u32,
        pub stderr_port: u32,
        pub not_found: u32,
        pub empty: u32,
        pub invalid_utf8: u32,
        pub timeout: u32,
        pub permission_denied: u32,
        pub io_error: u32,
        pub replay_mismatch: u32,
        pub invalid_limit: u32,
        pub stdout_port: u32,
        pub stdin_port: u32,
        pub stdio_port: u32,
        pub clock_port: u32,
        pub assert_empty: u32,
        pub none: u32,
        pub left: u32,
        pub right: u32,
        pub removed: u32,
        pub changed: u32,
        pub added: u32,
        pub collision: u32,
        pub boundary: u32,
        pub fuel_exhausted: u32,
        pub bad_encoding: u32,
        pub not_finite: u32,
        pub ok: u32,
        pub full: u32,
        pub breaker_open: u32,
        pub contract_mismatch: u32,
        pub rate_limited: u32,
        pub log_port: u32,
        pub pmu_unavailable: u32,
        pub pmu_multiplexed: u32,
    }
}
"#;
