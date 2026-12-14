//! Canonical 7-target release triple registry, `O(1)` zero-allocation alias
//! parser, stratum-`S0` [`ReleaseTargetSpec`], and hermetic [`BuildEnv`]
//! (`design/05-04 §§7.1–7.5`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_codegen::strategy::{CoreBudget, HostEnv, TargetKind, TargetSpec as CodegenTargetSpec};
use zed_diag::{TargetBlocker, TargetBlockerStage};
use zed_hash::{Digest, Hasher};

use crate::agent_json::JsonWriter;
use crate::agent_targets::{TargetSpec, find_backend_spec, find_target_spec};

/// Canonical zero-external-SDK release cross-compilation target triple.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ReleaseTargetTriple {
    /// Linux x86-64 static ELF64 (`x86_64-linux`).
    X86_64Linux = 0,
    /// Linux AArch64 static ELF64 (`aarch64-linux`).
    Aarch64Linux = 1,
    /// macOS x86-64 signed Mach-O 64 (`x86_64-macos`).
    X86_64Macos = 2,
    /// macOS Apple Silicon AArch64 signed Mach-O 64 (`aarch64-macos`).
    Aarch64Macos = 3,
    /// Windows x86-64 PE32+ (`x86_64-windows`).
    X86_64Windows = 4,
    /// Windows ARM64 PE32+ (`aarch64-windows`).
    Aarch64Windows = 5,
    /// WebAssembly 32-bit WASI Preview 1 (`wasm32-wasi`).
    Wasm32Wasi = 6,
}

/// All 7 canonical release targets in stable release-table order (`0..=6`).
pub const ALL_RELEASE_TARGET_TRIPLES: &[ReleaseTargetTriple; 7] = &[
    ReleaseTargetTriple::X86_64Linux,
    ReleaseTargetTriple::Aarch64Linux,
    ReleaseTargetTriple::X86_64Macos,
    ReleaseTargetTriple::Aarch64Macos,
    ReleaseTargetTriple::X86_64Windows,
    ReleaseTargetTriple::Aarch64Windows,
    ReleaseTargetTriple::Wasm32Wasi,
];

/// Stratum-`S0` target specification derived from a [`ReleaseTargetTriple`]
/// matching `libzed.sys.arch.spec.TargetSpec`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReleaseTargetSpec {
    /// Canonical target triple.
    pub triple: ReleaseTargetTriple,
    /// Canonical `--target` slug (`"x86_64-linux"`..`"wasm32-wasi"`).
    pub slug: &'static str,
    /// Target ISA slug (`"x86_64"`, `"aarch64"`, `"wasm32"`).
    pub arch: &'static str,
    /// Target OS / runtime substrate slug (`"linux"`, `"macos"`, `"windows"`, `"wasi"`).
    pub os: &'static str,
    /// Output binary container format (`"elf64"`, `"macho64"`, `"pe32plus"`, `"wasm"`).
    pub bin_format: &'static str,
    /// Calling-convention ABI profile.
    pub abi_profile: &'static str,
    /// Whether OS threads are available on this target.
    pub has_threads: bool,
    /// Pointer width in bits (`32` or `64`).
    pub ptr_bits: u8,
    /// Native VM page alignment in bytes.
    pub page_size_bytes: u32,
    /// Single-core execution constraint (`--single-core` or `wasm32-wasi`).
    pub single_core: bool,
    /// Freestanding environment constraint (`--freestanding`).
    pub freestanding: bool,
}

macro_rules! spec_table {
    ($($t:ident => $slug:expr, $arch:expr, $os:expr, $fmt:expr, $abi:expr, $page:expr, $w:expr;)*) => {
        [$(ReleaseTargetSpec {
            triple: ReleaseTargetTriple::$t, slug: $slug, arch: $arch, os: $os,
            bin_format: $fmt, abi_profile: $abi, has_threads: !$w,
            ptr_bits: if $w { 32 } else { 64 }, page_size_bytes: $page,
            single_core: $w, freestanding: false,
        },)*]
    };
}

use ReleaseTargetTriple as T;
const TRIPLE_SPECS: [ReleaseTargetSpec; 7] = spec_table! {
    X86_64Linux => "x86_64-linux", "x86_64", "linux", "elf64", "sysv-amd64", 4_096, false;
    Aarch64Linux => "aarch64-linux", "aarch64", "linux", "elf64", "aapcs64-linux", 65_536, false;
    X86_64Macos => "x86_64-macos", "x86_64", "macos", "macho64", "sysv-amd64", 4_096, false;
    Aarch64Macos => "aarch64-macos", "aarch64", "macos", "macho64", "apple-arm64", 16_384, false;
    X86_64Windows => "x86_64-windows", "x86_64", "windows", "pe32plus", "win64", 4_096, false;
    Aarch64Windows => "aarch64-windows", "aarch64", "windows", "pe32plus", "win-arm64", 4_096, false;
    Wasm32Wasi => "wasm32-wasi", "wasm32", "wasi", "wasm", "wasm32-wasi", 65_536, true;
};

const TRIPLE_ALIASES: &[(&str, ReleaseTargetTriple)] = &[
    ("x86_64-linux", T::X86_64Linux),
    ("x86_64-unknown-linux-gnu", T::X86_64Linux),
    ("x86_64-unknown-linux-musl", T::X86_64Linux),
    ("linux-x86_64", T::X86_64Linux),
    ("aarch64-linux", T::Aarch64Linux),
    ("aarch64-unknown-linux-gnu", T::Aarch64Linux),
    ("aarch64-unknown-linux-musl", T::Aarch64Linux),
    ("linux-aarch64", T::Aarch64Linux),
    ("linux-arm64", T::Aarch64Linux),
    ("arm64-linux", T::Aarch64Linux),
    ("x86_64-macos", T::X86_64Macos),
    ("x86_64-apple-darwin", T::X86_64Macos),
    ("macos-x86_64", T::X86_64Macos),
    ("aarch64-macos", T::Aarch64Macos),
    ("aarch64-apple-darwin", T::Aarch64Macos),
    ("macos-aarch64", T::Aarch64Macos),
    ("macos-arm64", T::Aarch64Macos),
    ("arm64-macos", T::Aarch64Macos),
    ("arm64-apple-darwin", T::Aarch64Macos),
    ("x86_64-windows", T::X86_64Windows),
    ("x86_64-pc-windows-msvc", T::X86_64Windows),
    ("x86_64-pc-windows-gnu", T::X86_64Windows),
    ("windows-x86_64", T::X86_64Windows),
    ("aarch64-windows", T::Aarch64Windows),
    ("aarch64-pc-windows-msvc", T::Aarch64Windows),
    ("windows-aarch64", T::Aarch64Windows),
    ("windows-arm64", T::Aarch64Windows),
    ("arm64-windows", T::Aarch64Windows),
    ("wasm32-wasi", T::Wasm32Wasi),
    ("wasm32-wasip1", T::Wasm32Wasi),
    ("wasm32-unknown-unknown", T::Wasm32Wasi),
    ("wasm", T::Wasm32Wasi),
    ("wasi", T::Wasm32Wasi),
];

impl ReleaseTargetTriple {
    /// Canonical stratum-`S0` [`ReleaseTargetSpec`] for this triple (`O(1)`).
    #[must_use]
    pub const fn target_spec(self) -> ReleaseTargetSpec {
        TRIPLE_SPECS[self as usize]
    }
    /// Canonical `--target` slug (`"x86_64-linux"`..`"wasm32-wasi"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        self.target_spec().slug
    }
    /// Release index `0..=6` matching `zed/backend/link/abi_spec.zed::target_index`.
    #[must_use]
    pub const fn index(self) -> u8 {
        self as u8
    }
    /// Inverse of [`Self::index`].
    #[must_use]
    pub const fn from_index(idx: u8) -> Option<Self> {
        if (idx as usize) < ALL_RELEASE_TARGET_TRIPLES.len() {
            Some(ALL_RELEASE_TARGET_TRIPLES[idx as usize])
        } else {
            None
        }
    }
    /// Target ISA slug (`"x86_64"`, `"aarch64"`, `"wasm32"`).
    #[must_use]
    pub const fn arch(self) -> &'static str {
        self.target_spec().arch
    }
    /// Target OS / runtime substrate slug (`"linux"`, `"macos"`, `"windows"`, `"wasi"`).
    #[must_use]
    pub const fn os(self) -> &'static str {
        self.target_spec().os
    }
    /// Binary container format (`"elf64"`, `"macho64"`, `"pe32plus"`, `"wasm"`).
    #[must_use]
    pub const fn bin_format(self) -> &'static str {
        self.target_spec().bin_format
    }
    /// Calling-convention ABI profile (`design/05-04 §7.3`).
    #[must_use]
    pub const fn abi_profile(self) -> &'static str {
        self.target_spec().abi_profile
    }
    /// Pointer width in bits (`32` for `wasm32-wasi`, `64` for native targets).
    #[must_use]
    pub const fn ptr_bits(self) -> u8 {
        self.target_spec().ptr_bits
    }
    /// Default output file extension when `-o` is omitted.
    #[must_use]
    pub const fn default_extension(self) -> Option<&'static str> {
        match self {
            Self::X86_64Windows | Self::Aarch64Windows => Some("exe"),
            Self::Wasm32Wasi => Some("wasm"),
            _ => None,
        }
    }
    /// Returns `true` when emitted executables need Unix `+x` permissions.
    #[must_use]
    pub const fn is_unix_executable(self) -> bool {
        matches!(
            self,
            Self::X86_64Linux | Self::Aarch64Linux | Self::X86_64Macos | Self::Aarch64Macos
        )
    }
    /// Returns `true` iff a binary for `self` can execute on `(host_arch, host_os)`.
    #[must_use]
    pub fn can_execute_on_host(self, host_arch: &str, host_os: &str) -> bool {
        matches!(self, Self::Wasm32Wasi) || (self.arch() == host_arch && self.os() == host_os)
    }
}

/// Parses a release target triple or standard Rust/LLVM alias (`O(1)`, zero allocations).
#[must_use]
pub fn parse_release_target_triple(raw: &str) -> Option<ReleaseTargetTriple> {
    let s = raw.trim();
    for &(alias, triple) in TRIPLE_ALIASES {
        if s.eq_ignore_ascii_case(alias) {
            return Some(triple);
        }
    }
    None
}

/// Parses an explicit release target triple, deferring target classes (`cpu`,
/// `wasm`, `gpu`, `cluster`, `hdl`, `c-library`, `mcu`) to [`find_target_spec`].
#[must_use]
pub fn parse_explicit_release_triple(raw: &str) -> Option<ReleaseTargetTriple> {
    let trimmed = raw.trim();
    if find_target_spec(trimmed).is_some_and(|t| t.id.eq_ignore_ascii_case(trimmed)) {
        return None;
    }
    parse_release_target_triple(trimmed)
}

impl ReleaseTargetSpec {
    /// Applies CLI target-specialization flags (`--single-core`, `--no-threads`, `--freestanding`).
    #[must_use]
    pub const fn with_codegen_spec(mut self, cg: CodegenTargetSpec) -> Self {
        if matches!(cg.cores, CoreBudget::Max(n) if n.get() == 1) {
            self.single_core = true;
        }
        if matches!(cg.env, HostEnv::Freestanding) {
            self.freestanding = true;
        }
        if !cg.threads_allowed() || self.single_core || self.freestanding {
            self.has_threads = false;
        }
        self
    }

    /// Converts this `S0` specification into `zed-codegen`'s [`CodegenTargetSpec`].
    #[must_use]
    pub const fn to_codegen_target_spec(self) -> CodegenTargetSpec {
        let kind = match self.triple {
            T::X86_64Linux | T::X86_64Macos | T::X86_64Windows => TargetKind::X86_64Avx2,
            T::Aarch64Linux | T::Aarch64Macos | T::Aarch64Windows => TargetKind::Arm64Neon,
            T::Wasm32Wasi => TargetKind::WasmScalar,
        };
        let mut spec = CodegenTargetSpec::new(kind);
        if self.single_core {
            spec = spec.single_core();
        }
        if !self.has_threads {
            spec = spec.no_threads();
        }
        if self.freestanding {
            spec = spec.freestanding();
        }
        spec
    }
}

/// Hermetic compile-time `BuildEnv` wrapping an `S0` [`ReleaseTargetSpec`]
/// with zero host-path, host-timestamp, or host-endianness leakage.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BuildEnv {
    /// Immutable `S0` target specification.
    pub target: ReleaseTargetSpec,
    /// Optimization tier (`0..=3`, default `2`).
    pub opt_level: u8,
    /// Whether debug info is stripped.
    pub strip_debug: bool,
    /// Deterministic bit-identical output guarantee.
    pub deterministic: bool,
    /// Reproducible timestamp epoch (`0` by default).
    pub source_date_epoch: u64,
}

impl BuildEnv {
    /// Constructs the canonical hermetic `BuildEnv` for `triple`.
    #[must_use]
    pub const fn for_triple(triple: ReleaseTargetTriple) -> Self {
        Self {
            target: triple.target_spec(),
            opt_level: 2,
            strip_debug: true,
            deterministic: true,
            source_date_epoch: 0,
        }
    }

    /// Applies CLI codegen specialization flags (`--single-core`, `--no-threads`, `--freestanding`).
    #[must_use]
    pub const fn with_codegen_spec(mut self, cg: CodegenTargetSpec) -> Self {
        self.target = self.target.with_codegen_spec(cg);
        self
    }

    /// Returns `true` iff this `BuildEnv` is reproducible and internally consistent.
    #[must_use]
    pub const fn is_hermetic(&self) -> bool {
        let ptr_ok = if matches!(self.target.triple, T::Wasm32Wasi) {
            self.target.ptr_bits == 32 && !self.target.has_threads
        } else {
            self.target.ptr_bits == 64
        };
        self.deterministic && self.source_date_epoch == 0 && self.opt_level <= 3 && ptr_ok
    }

    /// Computes a deterministic host-independent BLAKE3 digest of this `BuildEnv`.
    #[must_use]
    pub fn digest(&self) -> Digest {
        let t = self.target;
        let mut h = Hasher::with_domain("zed.build_env.v1");
        for s in [t.slug, t.arch, t.os, t.bin_format, t.abi_profile] {
            h.write_str(s);
        }
        h.write_u8(u8::from(t.has_threads));
        h.write_u8(t.ptr_bits);
        h.write_u32(t.page_size_bytes);
        h.write_u8(u8::from(t.single_core));
        h.write_u8(u8::from(t.freestanding));
        h.write_u8(self.opt_level);
        h.write_u8(u8::from(self.strip_debug));
        h.write_u8(u8::from(self.deterministic));
        h.write_u64(self.source_date_epoch);
        h.finish()
    }

    /// Appends referenced `S0` `ZED_TARGET_*` constants after `source` (zero span shift)
    /// when `source` references them without defining them locally.
    #[must_use]
    pub fn inject_s0_constants(&self, source: &str) -> Option<String> {
        let t = self.target;
        let defs = [
            ("ZED_TARGET_TRIPLE", format!("\"{}\"", t.slug)),
            ("ZED_TARGET_ARCH", format!("\"{}\"", t.arch)),
            ("ZED_TARGET_OS", format!("\"{}\"", t.os)),
            ("ZED_TARGET_FORMAT", format!("\"{}\"", t.bin_format)),
            ("ZED_TARGET_ABI", format!("\"{}\"", t.abi_profile)),
            ("ZED_TARGET_HAS_THREADS", t.has_threads.to_string()),
            ("ZED_TARGET_PTR_BITS", t.ptr_bits.to_string()),
            ("ZED_TARGET_PAGE_BYTES", t.page_size_bytes.to_string()),
            ("ZED_TARGET_SINGLE_CORE", t.single_core.to_string()),
            ("ZED_TARGET_FREESTANDING", t.freestanding.to_string()),
        ];
        let mut suffix = String::new();
        for (name, rhs) in defs {
            if source_refs_ident(source, name) && !source_defines_const(source, name) {
                let _ = writeln!(suffix, "{name} = {rhs};");
            }
        }
        if suffix.is_empty() {
            return None;
        }
        let mut out = String::with_capacity(source.len() + suffix.len() + 2);
        out.push_str(source);
        if !out.ends_with('\n') {
            out.push('\n');
        }
        out.push_str(&suffix);
        Some(out)
    }
}

fn source_refs_ident(src: &str, name: &str) -> bool {
    let (bytes, nlen, mut start) = (src.as_bytes(), name.len(), 0);
    while let Some(pos) = src[start..].find(name) {
        let abs = start + pos;
        let left = abs == 0 || !is_ident_byte(bytes[abs - 1]);
        let right = abs + nlen >= bytes.len() || !is_ident_byte(bytes[abs + nlen]);
        if left && right {
            return true;
        }
        start = abs + nlen;
    }
    false
}

fn source_defines_const(src: &str, name: &str) -> bool {
    src.lines().any(|line| {
        let t = line.trim_start();
        let rest = t.strip_prefix("local ").map(str::trim_start).unwrap_or(t);
        rest.strip_prefix(name)
            .is_some_and(|after| after.trim_start().starts_with('='))
    })
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Validates a `(ReleaseTargetTriple, optional_backend)` cross-compilation request.
pub fn validate_release_triple_request(
    triple: ReleaseTargetTriple,
    backend: Option<&str>,
) -> Result<ReleaseTargetSpec, TargetBlocker> {
    let (slug, chosen) = (triple.as_str(), backend.unwrap_or("pure-zed"));
    let blk = |be: &str, msg: String| {
        TargetBlocker::new(slug, be, TargetBlockerStage::BackendSelection, msg)
    };
    let Some(bspec) = find_backend_spec(chosen) else {
        return Err(blk(
            chosen,
            format!("unknown backend `{chosen}` (expected cranelift, pure-zed, mlir-llvm, wami)"),
        ));
    };
    if bspec.id != "pure-zed" {
        return Err(blk(
            bspec.id,
            format!(
                "release cross-target `{slug}` requires zero-SDK backend `pure-zed` (got `{}`)",
                bspec.id
            ),
        ));
    }
    Ok(triple.target_spec())
}

/// Writes the `"release_targets":[...]` JSON array onto `w`.
pub(crate) fn write_release_targets_json(w: &mut JsonWriter) {
    w.begin_field_arr("release_targets");
    for &triple in ALL_RELEASE_TARGET_TRIPLES {
        let s = triple.target_spec();
        w.begin_obj();
        w.field_str("triple", s.slug);
        w.field_str("arch", s.arch);
        w.field_str("os", s.os);
        w.field_str("format", s.bin_format);
        w.field_str("abi_profile", s.abi_profile);
        w.field_bool("has_threads", s.has_threads);
        w.field_usize("ptr_bits", usize::from(s.ptr_bits));
        w.field_bool("zero_external_sdk", true);
        w.end_obj();
    }
    w.end_arr();
}

/// Writes one [`TargetSpec`] capability matrix entry onto `w`.
pub(crate) fn write_target_json(w: &mut JsonWriter, t: &TargetSpec) {
    w.begin_obj();
    w.field_str("id", t.id);
    w.field_str("atom", t.atom);
    w.field_str("default_backend", t.default_backend);
    w.field_str("lifecycle", t.lifecycle);
    w.field_opt_str("required_mode", t.required_mode);
    w.begin_field_obj("ports");
    w.field_str("stdio", t.ports.stdio);
    w.field_str("fs", t.ports.fs);
    w.field_str("clock", t.ports.clock);
    w.field_str("net", t.ports.net);
    w.field_str("process_signals", t.ports.process_signals);
    w.field_str("foreign_c_abi", t.ports.foreign_c_abi);
    w.field_str("gpu_buffer", t.ports.gpu_buffer);
    w.field_str("fifo_pin_mmio", t.ports.fifo_pin_mmio);
    w.end_obj();
    w.end_obj();
}

/// Appends the 7 zero-external-SDK release targets to a plain-text `zedc targets` report.
pub(crate) fn append_release_targets_plain(out: &mut String) {
    let _ = writeln!(out, "release targets (zero_external_sdk=true):");
    for &triple in ALL_RELEASE_TARGET_TRIPLES {
        let s = triple.target_spec();
        let _ = writeln!(
            out,
            "  {:<16} arch={:<8} os={:<8} format={:<9} abi={:<14} ptr_bits={} threads={}",
            s.slug, s.arch, s.os, s.bin_format, s.abi_profile, s.ptr_bits, s.has_threads
        );
    }
}
