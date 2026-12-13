//! Clap argument groups for `zedc build` and the target-specialization flags
//! (`--single-core`, `--no-threads`, `--freestanding`) shared by `build`/`run`.

use std::path::PathBuf;

use clap::Args;
use zed_codegen::strategy::TargetSpec;
use zed_driver::DEFAULT_STACK_LIMIT;

use crate::{CliOptLevel, CliOutputMode, pure_zed_cmd};

/// Target-specialization flags collapsing the host profile onto
/// `SchedulerModel::SerialCooperative` (zero scheduler / thread-pool code).
#[derive(Clone, Copy, Debug, Default, Args)]
pub(crate) struct TargetSpecArgs {
    /// Restrict execution to one core: lower every parallel construct inline.
    #[arg(long)]
    pub(crate) single_core: bool,
    /// Forbid OS threads: lower every parallel construct inline.
    #[arg(long)]
    pub(crate) no_threads: bool,
    /// Target a freestanding environment (implies no OS threads).
    #[arg(long)]
    pub(crate) freestanding: bool,
}

impl TargetSpecArgs {
    /// Resolves the flags onto the host [`TargetSpec`].
    pub(crate) fn spec(self) -> TargetSpec {
        let mut spec = TargetSpec::default();
        if self.single_core {
            spec = spec.single_core();
        }
        if self.no_threads {
            spec = spec.no_threads();
        }
        if self.freestanding {
            spec = spec.freestanding();
        }
        spec
    }
}

#[derive(Debug, Args)]
pub(crate) struct BuildCliArgs {
    pub(crate) file: PathBuf,
    #[arg(short = 'o', long = "output", default_value = "", value_parser = pure_zed_cmd::parse_opt_output)]
    pub(crate) output: PathBuf,
    #[arg(long)]
    pub(crate) strip: bool,
    #[arg(long)]
    pub(crate) no_dwarf: bool,
    #[arg(long, value_enum, default_value_t = CliOptLevel::Release)]
    pub(crate) opt: CliOptLevel,
    #[arg(long, default_value_t = DEFAULT_STACK_LIMIT)]
    pub(crate) stack_limit: u32,
    #[arg(long, value_enum, default_value_t = CliOutputMode::Print)]
    pub(crate) output_mode: CliOutputMode,
    #[arg(id = "compilation_target", from_global)]
    pub(crate) target: Option<String>,
    #[arg(from_global)]
    pub(crate) backend: Option<String>,
    #[arg(long)]
    pub(crate) json: bool,
    #[arg(long)]
    pub(crate) verify_pins: bool,
    #[arg(long)]
    pub(crate) remarks: Option<String>,
    #[arg(long)]
    pub(crate) deny_warnings: bool,
    #[arg(long)]
    pub(crate) cpu_tiers: Option<String>,
    #[arg(long)]
    pub(crate) dot_assign: bool,
    #[arg(long)]
    pub(crate) c_library: bool,
    #[arg(long)]
    pub(crate) debug: bool,
    #[arg(long)]
    pub(crate) debug_info: bool,
    #[arg(long)]
    pub(crate) strict: bool,
    #[command(flatten)]
    pub(crate) target_spec: TargetSpecArgs,
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_codegen::strategy::SchedulerModel;

    #[test]
    fn target_spec_args_flags_map_to_serial_cooperative() {
        assert_eq!(TargetSpecArgs::default().spec(), TargetSpec::default());
        let sc = TargetSpecArgs {
            single_core: true,
            ..Default::default()
        }
        .spec();
        assert_eq!(sc.scheduler(), SchedulerModel::SerialCooperative);
        let nt = TargetSpecArgs {
            no_threads: true,
            ..Default::default()
        }
        .spec();
        assert_eq!(nt.scheduler(), SchedulerModel::SerialCooperative);
        let fs = TargetSpecArgs {
            freestanding: true,
            ..Default::default()
        }
        .spec();
        assert_eq!(fs.scheduler(), SchedulerModel::SerialCooperative);
    }
}
