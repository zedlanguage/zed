//! Optimizing native backend for scheduled ZIR functions and fork-join regions.
#![forbid(unsafe_code)]
mod control;
mod emit;
pub(crate) mod graph;
mod primitive;
pub(crate) mod runtime;
pub(crate) mod tools;
use crate::{AtomTable, OptLevel};
use std::path::{Path, PathBuf};
use thiserror::Error;
use zed_intern::Interner;
use zed_zir::{NodeId, NodeKind, ZirModule};

/// Profile-guided optimization mode for the MLIR/LLVM native backend.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum MlirPgoMode {
    /// Standard non-PGO compilation.
    #[default]
    None,
    /// Emit IR-level LLVM PGO instrumentation (`-fprofile-generate[=<dir>]`).
    Generate(Option<PathBuf>),
    /// Optimize linked LLVM bitcode using a merged `.profdata` file (`-fprofile-use=<file>`).
    Use(PathBuf),
}

/// Optimization, host CPU tuning, and PGO settings for [`compile_mlir_with_config`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MlirCompileConfig {
    /// Enables dynamic NaN provenance instrumentation.
    pub debug_nan_origin: bool,
    /// LLVM optimization level (`Fast` -> `-O2`, `Speed` -> `-O3`).
    pub opt_level: OptLevel,
    /// Enables host CPU tuning (`-mcpu=native` / `-march=native`).
    pub native_cpu: bool,
    /// Profile-guided optimization mode (`None`, `Generate`, or `Use`).
    pub pgo: MlirPgoMode,
}

impl Default for MlirCompileConfig {
    fn default() -> Self {
        Self {
            debug_nan_origin: false,
            opt_level: OptLevel::Fast,
            native_cpu: false,
            pgo: MlirPgoMode::None,
        }
    }
}

impl MlirCompileConfig {
    /// Returns the high-throughput `-O3 -mcpu=native` configuration (`--opt speed`).
    #[must_use]
    pub const fn speed() -> Self {
        Self {
            debug_nan_origin: false,
            opt_level: OptLevel::Speed,
            native_cpu: true,
            pgo: MlirPgoMode::None,
        }
    }

    /// Returns a `-O3 -mcpu=native` PGO profile-generation configuration.
    #[must_use]
    pub const fn pgo_generate(dir: Option<PathBuf>) -> Self {
        Self {
            debug_nan_origin: false,
            opt_level: OptLevel::Speed,
            native_cpu: true,
            pgo: MlirPgoMode::Generate(dir),
        }
    }

    /// Returns a `-O3 -mcpu=native` PGO profile-use configuration.
    #[must_use]
    pub const fn pgo_use(profdata: PathBuf) -> Self {
        Self {
            debug_nan_origin: false,
            opt_level: OptLevel::Speed,
            native_cpu: true,
            pgo: MlirPgoMode::Use(profdata),
        }
    }
}

/// Resolved external LLVM command-line argument plan for [`compile_mlir_with_config`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MlirLlvmToolPlan {
    /// Arguments passed to `clang++` compiling `runtime.cpp -> runtime.bc`.
    pub clang_rt_args: Vec<String>,
    /// Arguments passed to `opt` optimizing `linked.bc -> opt.bc`.
    pub opt_args: Vec<String>,
    /// Optional arguments passed to `llc` (`None` when `clang++` drives PGO codegen/link).
    pub llc_args: Option<Vec<String>>,
    /// Arguments passed to `clang++` linking the stripped native executable.
    pub link_args: Vec<String>,
}

fn pgo_bitcode_plan(
    clang_rt_args: Vec<String>,
    opt_flag: &str,
    native_cpu: bool,
    extra_flags: &[String],
) -> MlirLlvmToolPlan {
    let opt_args = vec![
        "-passes=internalize,globaldce".to_owned(),
        "-internalize-public-api-list=main".to_owned(),
        "linked.bc".to_owned(),
        "-o".to_owned(),
        "opt.bc".to_owned(),
    ];
    let mut link_args = vec![opt_flag.to_owned()];
    if native_cpu {
        link_args.push("-march=native".to_owned());
    }
    link_args.extend(extra_flags.iter().cloned());
    link_args.extend([
        "-pthread".to_owned(),
        "-s".to_owned(),
        "-fuse-ld=lld".to_owned(),
        "opt.bc".to_owned(),
        "-o".to_owned(),
        "artifact".to_owned(),
    ]);
    MlirLlvmToolPlan {
        clang_rt_args,
        opt_args,
        llc_args: None,
        link_args,
    }
}

/// Computes the deterministic LLVM tool argument plan for `cfg`.
#[must_use]
pub fn mlir_llvm_tool_plan(cfg: &MlirCompileConfig) -> MlirLlvmToolPlan {
    let opt_flag = if cfg.opt_level == OptLevel::Speed {
        "-O3"
    } else {
        "-O2"
    };
    let mut clang_rt_args = vec!["-std=c++17".to_owned(), opt_flag.to_owned()];
    if cfg.native_cpu {
        clang_rt_args.push("-march=native".to_owned());
    }
    clang_rt_args.extend([
        "-ffp-contract=off".to_owned(),
        "-emit-llvm".to_owned(),
        "-c".to_owned(),
        "runtime.cpp".to_owned(),
        "-o".to_owned(),
        "runtime.bc".to_owned(),
    ]);
    match &cfg.pgo {
        MlirPgoMode::None => {
            let opt_pass = if cfg.opt_level == OptLevel::Speed {
                "-passes=internalize,globaldce,default<O3>"
            } else {
                "-passes=internalize,globaldce,default<O2>"
            };
            let opt_args = vec![
                opt_pass.to_owned(),
                "-internalize-public-api-list=main".to_owned(),
                "linked.bc".to_owned(),
                "-o".to_owned(),
                "opt.bc".to_owned(),
            ];
            let mut llc = vec![opt_flag.to_owned()];
            if cfg.native_cpu {
                llc.push("-mcpu=native".to_owned());
            }
            llc.extend([
                "--relocation-model=pic".to_owned(),
                "--filetype=obj".to_owned(),
                "opt.bc".to_owned(),
                "-o".to_owned(),
                "module.o".to_owned(),
            ]);
            let link_args = vec![
                "-pthread".to_owned(),
                "-s".to_owned(),
                "-fuse-ld=lld".to_owned(),
                "module.o".to_owned(),
                "-o".to_owned(),
                "artifact".to_owned(),
            ];
            MlirLlvmToolPlan {
                clang_rt_args,
                opt_args,
                llc_args: Some(llc),
                link_args,
            }
        }
        MlirPgoMode::Generate(dir_opt) => {
            let pgo_flag = match dir_opt {
                Some(dir) if !dir.as_os_str().is_empty() => {
                    format!("-fprofile-generate={}", dir.display())
                }
                _ => "-fprofile-generate".to_owned(),
            };
            pgo_bitcode_plan(clang_rt_args, opt_flag, cfg.native_cpu, &[pgo_flag])
        }
        MlirPgoMode::Use(profdata) => pgo_bitcode_plan(
            clang_rt_args,
            opt_flag,
            cfg.native_cpu,
            &[
                format!("-fprofile-use={}", profdata.display()),
                "-Wno-profile-instr-unprofiled".to_owned(),
            ],
        ),
    }
}

/// An input capability, verifier, filesystem or compiler failure.
#[derive(Debug, Error)]
pub enum MlirLowerError {
    /// Invalid entry, carrier, or region interface.
    #[error("invalid lowering input: {0}")]
    Invalid(&'static str),
    /// Invalid ZIR structure or schedule.
    #[error("invalid ZIR graph: {0}")]
    Graph(String),
    /// First unsupported node and its operation.
    #[error("unsupported operation {1:?} at {0}")]
    Unsupported(NodeId, NodeKind),
    /// External tool diagnostic.
    #[error("{0}")]
    Tool(String),
    /// Artifact I/O failure.
    #[error(transparent)]
    Io(#[from] std::io::Error),
}
/// Emit MLIR containing all elaborated functions, region transfers and runtime calls.
pub fn lower_mlir(z: &ZirModule, debug: bool) -> Result<String, MlirLowerError> {
    Ok(emit::module(&graph::program_host(z, debug)?))
}
/// Build an optimized, stripped native executable. Publish only after all verifiers succeed.
pub fn compile_mlir(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    debug: bool,
    path: &Path,
) -> Result<(), MlirLowerError> {
    compile_mlir_with_config(
        z,
        names,
        atoms,
        &MlirCompileConfig {
            debug_nan_origin: debug,
            ..MlirCompileConfig::default()
        },
        path,
    )
}

/// Build an optimized, stripped native executable with explicit optimization, CPU tuning
/// (`-O3 -mcpu=native`), and optional PGO (`--pgo-generate` / `--pgo-use`) settings.
pub fn compile_mlir_with_config(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    cfg: &MlirCompileConfig,
    path: &Path,
) -> Result<(), MlirLowerError> {
    let mut resolved_cfg = cfg.clone();
    match &cfg.pgo {
        MlirPgoMode::Use(profdata) => {
            if !profdata.is_file() {
                return Err(MlirLowerError::Tool(format!(
                    "PGO profile data file not found: `{}`",
                    profdata.display()
                )));
            }
            if profdata.is_relative() {
                let abs = std::fs::canonicalize(profdata)
                    .map_err(|e| MlirLowerError::Tool(e.to_string()))?;
                resolved_cfg.pgo = MlirPgoMode::Use(abs);
            }
        }
        MlirPgoMode::Generate(Some(dir)) if dir.is_relative() => {
            let cwd = std::env::current_dir().map_err(|e| MlirLowerError::Tool(e.to_string()))?;
            resolved_cfg.pgo = MlirPgoMode::Generate(Some(cwd.join(dir)));
        }
        _ => {}
    }
    let cfg = &resolved_cfg;
    let p = graph::program_host(z, cfg.debug_nan_origin)?;
    let tmp = tools::Scratch::for_output(path)?;
    tmp.write("module.mlir", &emit::module(&p))?;
    let mut rt = String::from(include_str!("mlir/native.inc"));
    rt.push_str(&runtime::native_operations(atoms, &p.str_pool));
    rt.push_str("FN W z_trace(W a,W n){int empty=-1;if(nanword(a))first_nan.compare_exchange_strong(empty,int(n.y));return a;}\n");
    rt.push_str(&emit::forks(&p));
    rt.push_str(&runtime::host(z, names, cfg.debug_nan_origin));
    rt.push_str(&runtime::native_entry(names, p.entry, p.cli_entry));
    tmp.write("runtime.cpp", &rt)?;
    tmp.tool(
        "mlir-opt",
        &[
            "module.mlir",
            "--verify-roundtrip",
            "--canonicalize",
            "--convert-vector-to-llvm",
            "--convert-arith-to-llvm",
            "--convert-cf-to-llvm",
            "--convert-func-to-llvm",
            "--finalize-memref-to-llvm",
            "--reconcile-unrealized-casts",
            "-o",
            "lowered.mlir",
        ],
    )?;
    tmp.tool(
        "mlir-translate",
        &["--mlir-to-llvmir", "lowered.mlir", "-o", "module.ll"],
    )?;
    link_with_config(&tmp, cfg)?;
    tmp.publish(path)
}

fn run_owned_tool(tmp: &tools::Scratch, bin: &str, args: &[String]) -> Result<(), MlirLowerError> {
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    tmp.tool(bin, &refs)
}

fn link_with_config(tmp: &tools::Scratch, cfg: &MlirCompileConfig) -> Result<(), MlirLowerError> {
    let plan = mlir_llvm_tool_plan(cfg);
    let llvm_as = [
        "module.ll".to_owned(),
        "-o".to_owned(),
        "module.bc".to_owned(),
    ];
    let llvm_link = [
        "module.bc".to_owned(),
        "runtime.bc".to_owned(),
        "-o".to_owned(),
        "linked.bc".to_owned(),
    ];
    let mut steps: Vec<(&str, &[String])> = vec![
        ("llvm-as", &llvm_as),
        ("clang++", &plan.clang_rt_args),
        ("llvm-link", &llvm_link),
        ("opt", &plan.opt_args),
    ];
    if let Some(ref llc_args) = plan.llc_args {
        steps.push(("llc", llc_args));
    }
    steps.push(("clang++", &plan.link_args));
    for (bin, args) in steps {
        run_owned_tool(tmp, bin, args)?;
    }
    Ok(())
}

/// Execute an operation with a private temporary artifact path, removing it on return.
pub fn with_temporary_artifact<T, E: From<MlirLowerError>>(
    action: impl FnOnce(&Path) -> Result<T, E>,
) -> Result<T, E> {
    let tmp = tools::Scratch::new(&std::env::temp_dir())?;
    action(&tmp.0.join("program"))
}
