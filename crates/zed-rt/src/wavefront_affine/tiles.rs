//! Cache-aware skewed `d`-D tile-box sizing, empty-tile pruning, tile-wave bucketing,
//! and the translation-invariant intra-tile SIMD line template.
//!
//! # Template Translation Theorem
//! Tile `T` covers `{U^{-1}(Q_0 + q) : q in [0, B)} ∩ domain` with `Q_0 = lo + T * B`,
//! and `U^{-1}(Q_0 + q) = U^{-1} Q_0 + U^{-1} q` by linearity. The lattice points of a
//! convex set met by a lattice line `p + t v` form one contiguous run of `t`, so every
//! tile is the translate of one precomputed set of maximal `v`-lines clipped to the
//! domain box, each clip again a single contiguous run.

#![forbid(unsafe_code)]

use super::{AffineDispatchMode, AffineTilePolicy, AffineWavefrontSpec, UnimodularSkew};
use crate::wavefront::WavefrontError;

const OVERFLOW: WavefrontError = WavefrontError::HyperplaneOverflow;

/// Smallest tile side considered while shrinking tiles to expose parallelism.
const MIN_TILE_SIDE: usize = 2;

/// Hard cap on the skewed tile-grid size (fail-closed instead of exhausting memory).
const MAX_TILES: usize = 1 << 24;

fn pow_le(base: usize, exp: usize, limit: usize) -> bool {
    let mut acc = 1usize;
    for _ in 0..exp {
        match acc.checked_mul(base) {
            Some(v) if v <= limit => acc = v,
            _ => return false,
        }
    }
    true
}

/// Largest side `s >= 1` with `s^d <= max_cells`.
pub(crate) fn side_for_cells(d: usize, max_cells: usize) -> usize {
    let mut s = 1usize;
    while pow_le(s + 1, d, max_cells) {
        s += 1;
    }
    s
}

/// Decodes mixed-radix `id` (last axis fastest) into `out` over `radix`.
pub(crate) fn decode_mixed(mut id: usize, radix: &[usize], out: &mut [usize]) {
    for (o, &r) in out.iter_mut().zip(radix).rev() {
        *o = id % r;
        id /= r;
    }
}

fn checked_prod(xs: &[usize]) -> Result<usize, WavefrontError> {
    xs.iter()
        .try_fold(1usize, |acc, &x| acc.checked_mul(x))
        .ok_or(OVERFLOW)
}

/// Skewed bounding box `[lo'_r, lo'_r + E_r)` of `U * domain` (exact `i128`).
pub(crate) fn skewed_box(
    spec: &AffineWavefrontSpec,
    skew: &UnimodularSkew,
) -> Result<(Vec<i64>, Vec<usize>), WavefrontError> {
    let d = spec.dims().len();
    let mut lo = Vec::with_capacity(d);
    let mut ext = Vec::with_capacity(d);
    for row in skew.matrix().chunks_exact(d) {
        let (mut l, mut h) = (0i128, 0i128);
        for (&u, &n) in row.iter().zip(spec.dims()) {
            let t = i128::from(u) * (n as i128 - 1);
            l += t.min(0);
            h += t.max(0);
        }
        lo.push(i64::try_from(l).map_err(|_| OVERFLOW)?);
        ext.push(usize::try_from(h - l + 1).map_err(|_| OVERFLOW)?);
    }
    Ok((lo, ext))
}

/// Pruned skewed tile grid bucketed by tile wave `W = sum_r T_r`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TileGrid {
    pub(crate) lo: Vec<i64>,
    pub(crate) extents: Vec<usize>,
    pub(crate) counts: Vec<usize>,
    pub(crate) wave_offsets: Vec<usize>,
    pub(crate) tile_ids: Vec<usize>,
    pub(crate) p_max: usize,
}

/// Conservative test whether tile `coords` can contain a domain cell.
fn tile_meets_domain(
    spec: &AffineWavefrontSpec,
    skew: &UnimodularSkew,
    lo: &[i64],
    tile: &[usize],
    coords: &[usize],
) -> bool {
    let d = spec.dims().len();
    for (row, &n) in skew.inverse().chunks_exact(d).zip(spec.dims()) {
        let (mut pmin, mut pmax) = (0i128, 0i128);
        for (((&a, &l), &b), &t) in row.iter().zip(lo).zip(tile).zip(coords) {
            let q0 = i128::from(l) + (t as i128) * (b as i128);
            let q1 = q0 + b as i128 - 1;
            let (x, y) = (i128::from(a) * q0, i128::from(a) * q1);
            pmin = pmin.saturating_add(x.min(y));
            pmax = pmax.saturating_add(x.max(y));
        }
        if pmax < 0 || pmin > n as i128 - 1 {
            return false;
        }
    }
    true
}

impl TileGrid {
    /// Builds the pruned tile grid for tile extents `tile` over skewed box `(lo, ext)`.
    pub(crate) fn build(
        spec: &AffineWavefrontSpec,
        skew: &UnimodularSkew,
        lo: &[i64],
        ext: &[usize],
        tile: &[usize],
    ) -> Result<Self, WavefrontError> {
        let counts: Vec<usize> = ext.iter().zip(tile).map(|(&e, &b)| e.div_ceil(b)).collect();
        let total = checked_prod(&counts)?;
        if total > MAX_TILES {
            return Err(WavefrontError::InvalidTileSize { tile_size: total });
        }
        let mut coords = vec![0usize; counts.len()];
        let mut tagged: Vec<(usize, usize)> = Vec::new();
        for id in 0..total {
            decode_mixed(id, &counts, &mut coords);
            if tile_meets_domain(spec, skew, lo, tile, &coords) {
                tagged.push((coords.iter().sum(), id));
            }
        }
        tagged.sort_by_key(|&(wave, _)| wave);
        let mut wave_offsets = vec![0usize];
        for (i, pair) in tagged.windows(2).enumerate() {
            if pair[0].0 != pair[1].0 {
                wave_offsets.push(i + 1);
            }
        }
        if !tagged.is_empty() {
            wave_offsets.push(tagged.len());
        }
        let p_max = wave_offsets
            .windows(2)
            .map(|w| w[1] - w[0])
            .max()
            .unwrap_or(0);
        Ok(Self {
            lo: lo.to_vec(),
            extents: tile.to_vec(),
            counts,
            wave_offsets,
            tile_ids: tagged.into_iter().map(|(_, id)| id).collect(),
            p_max,
        })
    }

    /// Number of non-empty tile waves.
    pub(crate) fn wave_count(&self) -> usize {
        self.wave_offsets.len().saturating_sub(1)
    }

    /// Tile ids on non-empty tile wave `wave`.
    pub(crate) fn wave_tiles(&self, wave: usize) -> &[usize] {
        match (self.wave_offsets.get(wave), self.wave_offsets.get(wave + 1)) {
            (Some(&a), Some(&b)) => &self.tile_ids[a..b],
            _ => &[],
        }
    }
}

/// Selects tile extents and dispatch mode under `policy` for `workers` workers.
///
/// Serial plans use cubic L1/L2 tiles (`side^d <= max_tile_cells`). Parallel plans
/// halve the side until `P_max >= 2 * workers` or the side reaches `2`, then run
/// tiled-parallel iff `P_max > 1`.
pub(crate) fn choose_tile_grid(
    spec: &AffineWavefrontSpec,
    skew: &UnimodularSkew,
    policy: &AffineTilePolicy,
    workers: usize,
) -> Result<(TileGrid, AffineDispatchMode), WavefrontError> {
    if policy.max_tile_cells == 0 {
        return Err(WavefrontError::InvalidTileSize { tile_size: 0 });
    }
    let (lo, ext) = skewed_box(spec, skew)?;
    let parallel = workers > 1 && spec.volume() >= policy.min_work_quantum;
    let mut side = side_for_cells(ext.len(), policy.max_tile_cells);
    loop {
        let tile: Vec<usize> = ext.iter().map(|&e| e.min(side)).collect();
        let grid = TileGrid::build(spec, skew, &lo, &ext, &tile)?;
        if !parallel {
            return Ok((grid, AffineDispatchMode::Serial));
        }
        if grid.p_max >= 2 * workers || side <= MIN_TILE_SIDE {
            let mode = if grid.p_max > 1 {
                AffineDispatchMode::ParallelTiled
            } else {
                AffineDispatchMode::Serial
            };
            return Ok((grid, mode));
        }
        side = (side / 2).max(MIN_TILE_SIDE);
    }
}

/// Translation-invariant set of maximal SIMD lines of one full tile, sorted by `w_rel`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TileTemplate {
    pub(crate) dim: usize,
    pub(crate) w_rel: Vec<i64>,
    pub(crate) starts: Vec<i64>,
    pub(crate) lens: Vec<usize>,
}

/// Returns `true` iff `q + t * shift` lies in the tile box `[0, B)`.
fn in_tile(q: &[i64], shift: &[i64], t: i64, tile: &[usize]) -> bool {
    q.iter()
        .zip(shift)
        .zip(tile)
        .all(|((&a, &s), &b)| (0..b as i64).contains(&(a + t * s)))
}

/// Number of consecutive cells `q, q + U v, ...` inside the tile box (`>= 1`).
fn run_len(q: &[i64], uv: &[i64], tile: &[usize]) -> usize {
    let mut len = 1usize;
    while in_tile(q, uv, len as i64, tile) {
        len += 1;
    }
    len
}

impl TileTemplate {
    /// Enumerates one full tile box `[0, B)`, keeping every `v`-line start
    /// (`q - U v` outside the box) with its run length and relative wave `n . U^{-1} q`.
    pub(crate) fn build(
        spec: &AffineWavefrontSpec,
        skew: &UnimodularSkew,
        step: Option<&[i64]>,
        tile: &[usize],
    ) -> Result<Self, WavefrontError> {
        let d = tile.len();
        let total = checked_prod(tile)?;
        let mut uv = vec![0i64; d];
        if let Some(v) = step {
            skew.apply(v, &mut uv)?;
        }
        let (mut q, mut qi, mut p) = (vec![0usize; d], vec![0i64; d], vec![0i64; d]);
        let mut raw: Vec<(i64, usize)> = Vec::new();
        let mut raw_starts: Vec<i64> = Vec::new();
        for id in 0..total {
            decode_mixed(id, tile, &mut q);
            for (dst, &src) in qi.iter_mut().zip(&q) {
                *dst = src as i64;
            }
            let len = match step {
                Some(_) if in_tile(&qi, &uv, -1, tile) => continue,
                Some(_) => run_len(&qi, &uv, tile),
                None => 1,
            };
            skew.apply_inverse(&qi, &mut p)?;
            let w: i128 = spec
                .normal()
                .iter()
                .zip(&p)
                .map(|(&a, &b)| i128::from(a) * i128::from(b))
                .sum();
            raw.push((i64::try_from(w).map_err(|_| OVERFLOW)?, len));
            raw_starts.extend_from_slice(&p);
        }
        let mut order: Vec<usize> = (0..raw.len()).collect();
        order.sort_by_key(|&i| raw[i].0);
        let mut out = Self {
            dim: d,
            w_rel: Vec::with_capacity(raw.len()),
            starts: Vec::with_capacity(raw_starts.len()),
            lens: Vec::with_capacity(raw.len()),
        };
        for i in order {
            out.w_rel.push(raw[i].0);
            out.lens.push(raw[i].1);
            out.starts
                .extend_from_slice(&raw_starts[i * d..(i + 1) * d]);
        }
        Ok(out)
    }

    /// Relative start point of template line `i`.
    pub(crate) fn start(&self, i: usize) -> &[i64] {
        &self.starts[i * self.dim..(i + 1) * self.dim]
    }
}
