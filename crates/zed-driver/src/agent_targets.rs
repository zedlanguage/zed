//! Authoritative 7-target capability matrix, backend lifecycle status, host
//! toolchain readiness detection, and no-silent-fallback [`TargetBlocker`]
//! enforcement (`design/05-04 §5`, `zedc targets`).

use std::env;
use std::fmt::Write as _;

use zed_codegen::LinkerKind;
use zed_diag::{TargetBlocker, TargetBlockerStage, render_json, render_plain};
use zed_span::{SourceMap, Span};

use crate::agent_json::JsonWriter;
pub use crate::agent_targets_triples::{
    ALL_RELEASE_TARGET_TRIPLES, BuildEnv, ReleaseTargetSpec, ReleaseTargetTriple,
    parse_explicit_release_triple, parse_release_target_triple, validate_release_triple_request,
};

/// Port-kind support matrix row for one compilation target (`design/05-04 §5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetPortMatrix {
    /// `stdio` port support.
    pub stdio: &'static str,
    /// `fs` port support.
    pub fs: &'static str,
    /// `clock` port support.
    pub clock: &'static str,
    /// `net` port support.
    pub net: &'static str,
    /// `process` / `signals` support.
    pub process_signals: &'static str,
    /// `@foreign` (C ABI) support.
    pub foreign_c_abi: &'static str,
    /// `gpu_buffer` support.
    pub gpu_buffer: &'static str,
    /// `fifo_pin` / MMIO support.
    pub fifo_pin_mmio: &'static str,
}
/// Authoritative specification row for one of Zed's 7 compilation targets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetSpec {
    /// CLI target slug (`cpu`, `wasm`, `gpu`, `cluster`, `hdl`, `c-library`, `mcu`).
    pub id: &'static str,
    /// Surface atom name (`#cpu`, `#wasm`, `#gpu`, `#cluster`, `#hdl`, `#c_library`, `#mcu`).
    pub atom: &'static str,
    /// Primary codegen backend (`cranelift`, `wami`, `mlir-llvm`, `pure-zed`).
    pub default_backend: &'static str,
    /// Lifecycle status (`release` or `planned`).
    pub lifecycle: &'static str,
    /// Required strictness or subset flags (e.g. `--total + @preallocated`).
    pub required_mode: Option<&'static str>,
    /// Supported port-kind capability matrix.
    pub ports: TargetPortMatrix,
}
impl TargetSpec {
    /// Returns `true` when this target admits multi-core host OS thread pools.
    #[must_use]
    pub fn allows_threads(&self) -> bool {
        matches!(self.id, "cpu" | "cluster" | "c-library")
    }
}
/// Authoritative 7-target matrix from `design/05-04 §5`.
pub const SEVEN_TARGETS: &[TargetSpec] = &[
    TargetSpec {
        id: "cpu",
        atom: "#cpu",
        default_backend: "cranelift",
        lifecycle: "release",
        required_mode: None,
        ports: TargetPortMatrix {
            stdio: "Native",
            fs: "Native",
            clock: "Native",
            net: "Native",
            process_signals: "Native",
            foreign_c_abi: "Native + Isolate",
            gpu_buffer: "Host Dispatch",
            fifo_pin_mmio: "Reject",
        },
    },
    TargetSpec {
        id: "wasm",
        atom: "#wasm",
        default_backend: "wami",
        lifecycle: "release",
        required_mode: None,
        ports: TargetPortMatrix {
            stdio: "WASI",
            fs: "WASI Cap",
            clock: "WASI",
            net: "WASI Sockets",
            process_signals: "Reject",
            foreign_c_abi: "Wasm Imports",
            gpu_buffer: "WebGPU",
            fifo_pin_mmio: "Reject",
        },
    },
    TargetSpec {
        id: "gpu",
        atom: "#gpu",
        default_backend: "mlir-llvm",
        lifecycle: "release",
        required_mode: Some("pure-data-parallel"),
        ports: TargetPortMatrix {
            stdio: "Reject",
            fs: "Reject",
            clock: "Reject",
            net: "Reject",
            process_signals: "Reject",
            foreign_c_abi: "Device Intrinsics",
            gpu_buffer: "Native",
            fifo_pin_mmio: "Reject",
        },
    },
    TargetSpec {
        id: "cluster",
        atom: "#cluster",
        default_backend: "cranelift",
        lifecycle: "planned",
        required_mode: Some("calm-partitioned"),
        ports: TargetPortMatrix {
            stdio: "Coordinator / Bridged",
            fs: "Partitioned / Bridged",
            clock: "Logical Epoch + Wall",
            net: "Native + Auto-RPC",
            process_signals: "Cluster Supervisor",
            foreign_c_abi: "Per-Node Native",
            gpu_buffer: "Per-Node GPU",
            fifo_pin_mmio: "Reject",
        },
    },
    TargetSpec {
        id: "hdl",
        atom: "#hdl",
        default_backend: "mlir-llvm",
        lifecycle: "planned",
        required_mode: Some("--total + @preallocated"),
        ports: TargetPortMatrix {
            stdio: "Reject",
            fs: "Reject",
            clock: "Cycle Counter",
            net: "Reject",
            process_signals: "Reject",
            foreign_c_abi: "Reject",
            gpu_buffer: "Reject",
            fifo_pin_mmio: "Native SDF Pin",
        },
    },
    TargetSpec {
        id: "c-library",
        atom: "#c_library",
        default_backend: "cranelift",
        lifecycle: "release",
        required_mode: Some("--c-library"),
        ports: TargetPortMatrix {
            stdio: "Host Callback",
            fs: "Capability Arg",
            clock: "Native",
            net: "Capability Arg",
            process_signals: "Reject",
            foreign_c_abi: "Native",
            gpu_buffer: "Host Dispatch",
            fifo_pin_mmio: "Reject",
        },
    },
    TargetSpec {
        id: "mcu",
        atom: "#mcu",
        default_backend: "mlir-llvm",
        lifecycle: "planned",
        required_mode: Some("--total + @preallocated + @stack"),
        ports: TargetPortMatrix {
            stdio: "UART / Serial",
            fs: "Flash / SD Driver",
            clock: "Hardware Timer",
            net: "lwIP / Driver",
            process_signals: "Reset / Watchdog",
            foreign_c_abi: "Bare-Metal MMIO / C",
            gpu_buffer: "Reject",
            fifo_pin_mmio: "Native MMIO",
        },
    },
];

/// Lifecycle status of one compiler backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BackendSpec {
    /// Backend slug (`cranelift`, `pure-zed`, `mlir-llvm`, `wami`).
    pub id: &'static str,
    /// Lifecycle status (`release` or `planned`).
    pub lifecycle: &'static str,
    /// Primary role summary.
    pub role: &'static str,
}

/// Authoritative 4-backend table (`design/05-04 §3`).
pub const BACKEND_SPECS: &[BackendSpec] = &[
    BackendSpec {
        id: "cranelift",
        lifecycle: "release",
        role: "SSA native JIT and AOT ELF backend (x86_64/aarch64/riscv64)",
    },
    BackendSpec {
        id: "pure-zed",
        lifecycle: "release",
        role: "Self-hosted linear-scan backend with direct ELF/Mach-O/PE emission",
    },
    BackendSpec {
        id: "mlir-llvm",
        lifecycle: "release",
        role: "Optimizing HPC SIMD, GPU PTX/SPIR-V, HDL, and MCU lowering path",
    },
    BackendSpec {
        id: "wami",
        lifecycle: "release",
        role: "Direct structured RVSDG-to-WebAssembly emitter",
    },
];

/// Host toolchain availability snapshot detected from `PATH`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToolchainReadiness {
    /// Host target architecture (`std::env::consts::ARCH`).
    pub host_arch: &'static str,
    /// Host OS (`std::env::consts::OS`).
    pub host_os: &'static str,
    /// Preferred detected native linker (`ld.lld` or `cc`).
    pub active_linker: &'static str,
    /// `ld.lld` found on `PATH`.
    pub lld: bool,
    /// `mold` found on `PATH`.
    pub mold: bool,
    /// `cc` driver found on `PATH`.
    pub cc: bool,
    /// `wasm-ld` found on `PATH`.
    pub wasm_ld: bool,
    /// `mlir-opt` found on `PATH`.
    pub mlir_opt: bool,
    /// `verilator` found on `PATH`.
    pub verilator: bool,
}

/// Detects host toolchain availability without spawning external subshells.
#[must_use]
pub fn detect_toolchain_readiness() -> ToolchainReadiness {
    let active_linker = if LinkerKind::detect() == LinkerKind::Lld {
        "ld.lld"
    } else {
        "cc"
    };
    ToolchainReadiness {
        host_arch: env::consts::ARCH,
        host_os: env::consts::OS,
        active_linker,
        lld: tool_on_path("ld.lld"),
        mold: tool_on_path("mold"),
        cc: tool_on_path("cc"),
        wasm_ld: tool_on_path("wasm-ld"),
        mlir_opt: tool_on_path("mlir-opt"),
        verilator: tool_on_path("verilator"),
    }
}
/// Looks up a canonical target by slug/atom (`O(1)`, zero allocations).
#[must_use]
pub fn find_target_spec(raw: &str) -> Option<&'static TargetSpec> {
    let s = raw.trim().trim_start_matches('#');
    let is_wasi = slug_eq(s, "wasm32-wasip1") || slug_eq(s, "wasm32-wasi");
    let canon = if is_wasi { "wasm" } else { s };
    SEVEN_TARGETS.iter().find(|t| slug_eq(canon, t.id))
}
fn slug_eq(a: &str, b: &str) -> bool {
    a.len() == b.len()
        && a.bytes()
            .zip(b.bytes())
            .all(|(x, y)| norm_slug_byte(x) == y)
}
const fn norm_slug_byte(a: u8) -> u8 {
    if a == b'_' {
        b'-'
    } else {
        a.to_ascii_lowercase()
    }
}
/// Looks up a canonical compiler backend by slug (`O(1)`, zero allocations).
#[must_use]
pub fn find_backend_spec(raw: &str) -> Option<&'static BackendSpec> {
    let s = raw.trim();
    BACKEND_SPECS.iter().find(|b| b.id.eq_ignore_ascii_case(s))
}
/// Validates `(target, backend)` against host toolchain readiness.
pub fn validate_target_request(
    target: &str,
    backend: Option<&str>,
) -> Result<&'static TargetSpec, TargetBlocker> {
    validate_target_with_toolchain(target, backend, &detect_toolchain_readiness())
}
/// Validates `(target, backend)` against an explicit [`ToolchainReadiness`] snapshot.
pub fn validate_target_with_toolchain(
    target: &str,
    backend: Option<&str>,
    tc: &ToolchainReadiness,
) -> Result<&'static TargetSpec, TargetBlocker> {
    use TargetBlockerStage as S;
    let Some(spec) = find_target_spec(target) else {
        let msg = format!(
            "unknown target `{target}` (expected cpu, wasm, gpu, cluster, hdl, c-library, mcu)"
        );
        return Err(TargetBlocker::new(
            target,
            backend.unwrap_or("auto"),
            S::TargetSelection,
            msg,
        ));
    };
    let chosen = backend.unwrap_or(spec.default_backend);
    let Some(bspec) = find_backend_spec(chosen) else {
        let msg =
            format!("unknown backend `{chosen}` (expected cranelift, pure-zed, mlir-llvm, wami)");
        return Err(TargetBlocker::new(
            spec.atom,
            chosen,
            S::BackendSelection,
            msg,
        ));
    };
    validate_spec_pair(spec, bspec, tc)
}
pub(crate) fn validate_spec_pair(
    spec: &'static TargetSpec,
    bspec: &BackendSpec,
    tc: &ToolchainReadiness,
) -> Result<&'static TargetSpec, TargetBlocker> {
    use TargetBlockerStage as S;
    if bspec.lifecycle != "release" {
        let msg = format!("backend `{}` lifecycle is `{}`", bspec.id, bspec.lifecycle);
        return Err(req_blocker(spec, bspec.id, S::BackendSelection, msg));
    }
    if spec.lifecycle != "release" {
        let msg = format!(
            "target `{}` ({}) lifecycle is `{}`",
            spec.id, spec.atom, spec.lifecycle
        );
        return Err(req_blocker(spec, bspec.id, S::Buildability, msg));
    }
    let ok = bspec.id == spec.default_backend
        || (spec.id == "cpu" && matches!(bspec.id, "mlir-llvm" | "pure-zed"))
        || (spec.id == "c-library" && bspec.id == "pure-zed");
    if !ok {
        let msg = format!(
            "target {} requires backend {}",
            spec.id, spec.default_backend
        );
        return Err(TargetBlocker::new(
            spec.atom,
            bspec.id,
            S::BackendSelection,
            msg,
        ));
    }
    check_host_tools(spec, bspec, tc)?;
    Ok(spec)
}
fn req_blocker(spec: &TargetSpec, be: &str, st: TargetBlockerStage, msg: String) -> TargetBlocker {
    let blk = TargetBlocker::new(spec.atom, be, st, msg);
    match spec.required_mode {
        Some(req) => blk.with_required_mode(req),
        None => blk,
    }
}
fn check_host_tools(
    spec: &TargetSpec,
    bspec: &BackendSpec,
    tc: &ToolchainReadiness,
) -> Result<(), TargetBlocker> {
    let missing = if (spec.id == "cpu" || spec.id == "c-library") && !tc.cc {
        Some("native C linker driver (`cc`) not found on PATH")
    } else if spec.id == "cpu" && bspec.id == "mlir-llvm" && !tc.mlir_opt {
        Some("mlir-opt not found on PATH")
    } else {
        None
    };
    match missing {
        Some(d) => Err(TargetBlocker::new(
            spec.atom,
            bspec.id,
            TargetBlockerStage::Toolchain,
            d,
        )),
        None => Ok(()),
    }
}
/// Renders a [`TargetBlocker`] via canonical `zed-diag` plain text or RFC 8259 JSON.
#[must_use]
pub fn render_target_blocker(blocker: &TargetBlocker, json: bool) -> String {
    let sources = SourceMap::new();
    let diag = blocker.to_diag(Span::synthetic());
    if json {
        render_json(&diag, &sources)
    } else {
        render_plain(&diag, &sources)
            .trim_end_matches('\n')
            .to_owned()
    }
}

/// Renders the 7-target capability matrix, backend lifecycles, and host toolchain readiness.
#[must_use]
pub fn render_targets_report(json: bool) -> String {
    let tc = detect_toolchain_readiness();
    if !json {
        return render_targets_plain(&tc);
    }
    let mut w = JsonWriter::with_capacity(2048);
    w.begin_obj();
    w.field_str("schema", "zedc.targets.v1");
    w.field_bool("no_silent_fallback", true);
    w.begin_field_obj("toolchain");
    w.field_str("host_arch", tc.host_arch);
    w.field_str("host_os", tc.host_os);
    w.field_str("active_linker", tc.active_linker);
    w.field_bool("lld", tc.lld);
    w.field_bool("mold", tc.mold);
    w.field_bool("cc", tc.cc);
    w.field_bool("wasm_ld", tc.wasm_ld);
    w.field_bool("mlir_opt", tc.mlir_opt);
    w.field_bool("verilator", tc.verilator);
    w.end_obj();
    w.begin_field_arr("backends");
    for b in BACKEND_SPECS {
        w.begin_obj();
        w.field_str("id", b.id);
        w.field_str("lifecycle", b.lifecycle);
        w.field_str("role", b.role);
        w.end_obj();
    }
    w.end_arr();
    w.begin_field_arr("targets");
    for t in SEVEN_TARGETS {
        write_target_json(&mut w, t);
    }
    w.end_arr();
    crate::agent_targets_triples::write_release_targets_json(&mut w);
    w.end_obj();
    w.finish()
}

fn render_targets_plain(tc: &ToolchainReadiness) -> String {
    let mut out = String::with_capacity(1024);
    let _ = writeln!(
        out,
        "targets (host={}-{}, linker={}, lld={}, cc={}, mold={}, wasm-ld={}, mlir-opt={}, verilator={})",
        tc.host_arch,
        tc.host_os,
        tc.active_linker,
        tc.lld,
        tc.cc,
        tc.mold,
        tc.wasm_ld,
        tc.mlir_opt,
        tc.verilator
    );
    for t in SEVEN_TARGETS {
        let p = &t.ports;
        let rq = t.required_mode.unwrap_or("default");
        let _ = writeln!(
            out,
            "  {:<10} {:<10} lifecycle={:<8} backend={:<10} mode={rq:<26} stdio={} fs={} net={} foreign={} gpu={} mmio={}",
            t.id,
            t.atom,
            t.lifecycle,
            t.default_backend,
            p.stdio,
            p.fs,
            p.net,
            p.foreign_c_abi,
            p.gpu_buffer,
            p.fifo_pin_mmio
        );
    }
    crate::agent_targets_triples::append_release_targets_plain(&mut out);
    out.trim_end_matches('\n').to_owned()
}

fn write_target_json(w: &mut JsonWriter, t: &TargetSpec) {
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

fn tool_on_path(bin: &str) -> bool {
    env::var_os("PATH").is_some_and(|p| {
        env::split_paths(&p).any(|dir| crate::pure_zed_be::is_executable_file(&dir.join(bin)))
    })
}
