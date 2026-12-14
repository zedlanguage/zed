//! Multi-block GPU tile planner, 32-bank conflict model, and SM occupancy estimator.
#![forbid(unsafe_code)]

use super::tiled::TiledGpuError;

/// GPU hardware architecture family for tile & occupancy planning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GpuArch {
    /// NVIDIA Ampere `sm_86` (host RTX 3050: 48 KB SMEM, 1536 threads/SM).
    AmpereSm86,
    /// NVIDIA Hopper `sm_90` (96 KB SMEM, 2048 threads/SM).
    HopperSm90,
    /// NVIDIA Blackwell `sm_100` (128 KB SMEM, 2048 threads/SM).
    BlackwellSm100,
    /// Portable Vulkan 1.2 compute baseline (32 KB SMEM, 1024 threads/WG).
    Vulkan,
}

/// Per-SM / per-workgroup hardware resource caps for [`GpuArch`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArchLimits {
    /// Target architecture.
    pub arch: GpuArch,
    /// Static shared-memory cap in bytes.
    pub smem_limit_bytes: u32,
    /// Maximum resident threads per SM/compute unit.
    pub max_threads_per_sm: u32,
    /// Maximum resident blocks/workgroups per SM.
    pub max_blocks_per_sm: u32,
    /// 32-bit register file capacity per SM.
    pub regs_per_sm: u32,
    /// Warp/subgroup width (`32`).
    pub warp_size: u32,
}

/// Returns canonical hardware resource limits for `arch`.
#[must_use]
pub const fn arch_limits(arch: GpuArch) -> ArchLimits {
    match arch {
        GpuArch::AmpereSm86 => ArchLimits {
            arch,
            smem_limit_bytes: 49_152,
            max_threads_per_sm: 1_536,
            max_blocks_per_sm: 16,
            regs_per_sm: 65_536,
            warp_size: 32,
        },
        GpuArch::HopperSm90 => ArchLimits {
            arch,
            smem_limit_bytes: 98_304,
            max_threads_per_sm: 2_048,
            max_blocks_per_sm: 32,
            regs_per_sm: 65_536,
            warp_size: 32,
        },
        GpuArch::BlackwellSm100 => ArchLimits {
            arch,
            smem_limit_bytes: 131_072,
            max_threads_per_sm: 2_048,
            max_blocks_per_sm: 32,
            regs_per_sm: 65_536,
            warp_size: 32,
        },
        GpuArch::Vulkan => ArchLimits {
            arch,
            smem_limit_bytes: 32_768,
            max_threads_per_sm: 1_024,
            max_blocks_per_sm: 16,
            regs_per_sm: 32_768,
            warp_size: 32,
        },
    }
}

/// Planned multi-block tiled GEMM launch geometry and bank-conflict-free shared-memory layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TileSchedule {
    /// Target architecture.
    pub arch: GpuArch,
    /// Grid X dimension (`ceil(N / tile_n)`).
    pub grid_x: u32,
    /// Grid Y dimension (`ceil(M / tile_m)`).
    pub grid_y: u32,
    /// Grid Z batch dimension.
    pub grid_z: u32,
    /// CTA/workgroup X threads (`tile_n`).
    pub block_x: u32,
    /// CTA/workgroup Y threads (`tile_m`).
    pub block_y: u32,
    /// Tile M rows.
    pub tile_m: u32,
    /// Tile N columns.
    pub tile_n: u32,
    /// Tile K reduction depth.
    pub tile_k: u32,
    /// Pipeline stages (`1` single-buffered, `2` double-buffered).
    pub stages: u32,
    /// Shared-memory row padding for tile A.
    pub pad_a: u32,
    /// Shared-memory row padding for tile B.
    pub pad_b: u32,
    /// Total static shared-memory allocation in bytes.
    pub smem_bytes: u32,
    /// Worst-case 32-bank conflict degree on tile A (`1` = conflict-free).
    pub bank_conflicts_a: u32,
    /// Worst-case 32-bank conflict degree on tile B (`1` = conflict-free).
    pub bank_conflicts_b: u32,
    /// Number of K reduction tiles (`ceil(K / tile_k)`).
    pub k_tiles: u32,
}

/// Hardware SM occupancy bound and arithmetic intensity summary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OccupancyReport {
    /// Active blocks limited by thread slots.
    pub blocks_by_threads: u32,
    /// Active blocks limited by shared memory.
    pub blocks_by_smem: u32,
    /// Active blocks limited by registers.
    pub blocks_by_regs: u32,
    /// Resulting active blocks per SM.
    pub active_blocks_per_sm: u32,
    /// Resulting active warps per SM.
    pub active_warps_per_sm: u32,
    /// Maximum warps per SM.
    pub max_warps_per_sm: u32,
    /// Percentage occupancy (`0..=100`).
    pub occupancy_pct: u32,
    /// Arithmetic intensity (`FLOPs / Byte * 100`).
    pub arith_intensity_x100: u32,
}

/// Input geometry and buffering request for [`plan_gemm_schedule`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GemmPlanRequest {
    /// Target GPU hardware architecture.
    pub arch: GpuArch,
    /// Matrix `M` rows.
    pub mat_m: u32,
    /// Matrix `N` columns.
    pub mat_n: u32,
    /// Matrix `K` inner dimension.
    pub mat_k: u32,
    /// Batch dimension (`grid_z`).
    pub batch_z: u32,
    /// Tile `M` rows.
    pub tile_m: u32,
    /// Tile `N` columns.
    pub tile_n: u32,
    /// Tile `K` depth.
    pub tile_k: u32,
    /// Element size in bytes (`1 | 2 | 4 | 8`).
    pub elem_bytes: u32,
    /// Enable 2-stage shared-memory double buffering.
    pub double_buf: bool,
    /// Optional explicit shared-memory row padding (`None` auto-selects conflict-free pad).
    pub explicit_pad: Option<u32>,
}

/// Computes worst-case 32-bank conflict degree when a warp reads column 0 across `rows`.
pub fn smem_col_conflicts(
    rows: u32,
    cols: u32,
    pad: u32,
    elem_bytes: u32,
) -> Result<u32, TiledGpuError> {
    if rows == 0 || cols == 0 || !matches!(elem_bytes, 1 | 2 | 4 | 8) {
        return Err(TiledGpuError::InvalidTileShape);
    }
    let lanes = rows.min(32);
    let stride_bytes = (u64::from(cols) + u64::from(pad)) * u64::from(elem_bytes);
    let mut counts = [0u32; 32];
    let mut max_c = 1u32;
    for r in 0..lanes {
        let bank = ((u64::from(r) * stride_bytes) / 4 % 32) as usize;
        counts[bank] += 1;
        max_c = max_c.max(counts[bank]);
    }
    Ok(max_c)
}

/// Selects minimal bank-conflict-free shared-memory padding (`0..=8`).
#[must_use]
pub fn choose_bank_free_pad(rows: u32, cols: u32, elem_bytes: u32) -> u32 {
    for p in 0..=8 {
        if smem_col_conflicts(rows, cols, p, elem_bytes).unwrap_or(32) <= 1 {
            return p;
        }
    }
    1
}

/// Plans a multi-block tiled GEMM launch with optional double buffering and bank-conflict checking.
pub fn plan_gemm_schedule(req: GemmPlanRequest) -> Result<TileSchedule, TiledGpuError> {
    let lim = arch_limits(req.arch);
    let threads = req.tile_m.saturating_mul(req.tile_n);
    if req.mat_m == 0
        || req.mat_n == 0
        || req.mat_k == 0
        || req.batch_z == 0
        || req.tile_m == 0
        || req.tile_n == 0
        || req.tile_k == 0
        || threads > 1024
        || !threads.is_multiple_of(lim.warp_size)
        || !matches!(req.elem_bytes, 1 | 2 | 4 | 8)
    {
        return Err(TiledGpuError::InvalidTileShape);
    }
    let pad_a = req
        .explicit_pad
        .unwrap_or_else(|| choose_bank_free_pad(req.tile_m, req.tile_k, req.elem_bytes));
    let pad_b = req
        .explicit_pad
        .unwrap_or_else(|| choose_bank_free_pad(req.tile_k, req.tile_n, req.elem_bytes));
    let ca = smem_col_conflicts(req.tile_m, req.tile_k, pad_a, req.elem_bytes)?;
    let cb = smem_col_conflicts(req.tile_k, req.tile_n, pad_b, req.elem_bytes)?;
    let stages = if req.double_buf { 2 } else { 1 };
    let smem_a = u128::from(req.tile_m) * (u128::from(req.tile_k) + u128::from(pad_a));
    let smem_b = u128::from(req.tile_k) * (u128::from(req.tile_n) + u128::from(pad_b));
    let smem_bytes_wide = u128::from(stages) * (smem_a + smem_b) * u128::from(req.elem_bytes);
    if smem_bytes_wide > u128::from(lim.smem_limit_bytes) {
        return Err(TiledGpuError::SmemLimitExceeded {
            used: u32::try_from(smem_bytes_wide).unwrap_or(u32::MAX),
            limit: lim.smem_limit_bytes,
        });
    }
    let smem_bytes = smem_bytes_wide as u32;
    if ca > 1 || cb > 1 {
        return Err(TiledGpuError::BankConflict { degree: ca.max(cb) });
    }
    Ok(TileSchedule {
        arch: req.arch,
        grid_x: req.mat_n.div_ceil(req.tile_n),
        grid_y: req.mat_m.div_ceil(req.tile_m),
        grid_z: req.batch_z,
        block_x: req.tile_n,
        block_y: req.tile_m,
        tile_m: req.tile_m,
        tile_n: req.tile_n,
        tile_k: req.tile_k,
        stages,
        pad_a,
        pad_b,
        smem_bytes,
        bank_conflicts_a: ca,
        bank_conflicts_b: cb,
        k_tiles: req.mat_k.div_ceil(req.tile_k),
    })
}

/// Computes SM occupancy bounds and arithmetic intensity (`FLOPs/Byte * 100`) for `sched`.
pub fn compute_occupancy(
    sched: &TileSchedule,
    regs_per_thread: u32,
    elem_bytes: u32,
) -> Result<OccupancyReport, TiledGpuError> {
    let lim = arch_limits(sched.arch);
    let threads_u64 = u64::from(sched.block_x) * u64::from(sched.block_y);
    if regs_per_thread == 0 || regs_per_thread > 255 || threads_u64 < 32 || elem_bytes == 0 {
        return Err(TiledGpuError::InvalidTileShape);
    }
    let reg_blk_u64 = u64::from(regs_per_thread) * threads_u64;
    if reg_blk_u64 > u64::from(lim.regs_per_sm) {
        return Err(TiledGpuError::RegLimitExceeded {
            used: u32::try_from(reg_blk_u64).unwrap_or(u32::MAX),
            limit: lim.regs_per_sm,
        });
    }
    let threads = threads_u64 as u32;
    let reg_blk = reg_blk_u64 as u32;
    let by_thr = lim.max_threads_per_sm / threads;
    let by_smem = lim
        .smem_limit_bytes
        .checked_div(sched.smem_bytes)
        .unwrap_or(lim.max_blocks_per_sm);
    let by_reg = lim.regs_per_sm / reg_blk;
    let act = lim.max_blocks_per_sm.min(by_thr).min(by_smem).min(by_reg);
    let max_warps = lim.max_threads_per_sm / lim.warp_size;
    let act_warps = act * (threads / lim.warp_size);
    let bytes_io = (u128::from(sched.tile_m) * u128::from(sched.tile_k)
        + u128::from(sched.tile_k) * u128::from(sched.tile_n))
        * u128::from(elem_bytes);
    let flops_x100 = 2u128
        * u128::from(sched.tile_m)
        * u128::from(sched.tile_n)
        * u128::from(sched.tile_k)
        * 100u128;
    let ai_x100 = flops_x100
        .checked_div(bytes_io)
        .map_or(0, |q| u32::try_from(q).unwrap_or(u32::MAX));
    Ok(OccupancyReport {
        blocks_by_threads: by_thr,
        blocks_by_smem: by_smem,
        blocks_by_regs: by_reg,
        active_blocks_per_sm: act,
        active_warps_per_sm: act_warps,
        max_warps_per_sm: max_warps,
        occupancy_pct: act_warps * 100 / max_warps,
        arith_intensity_x100: ai_x100,
    })
}
