//! 1D boundary-unswitched stencil execution, steady-state zero-allocation
//! [`FrameRing`] double/k-buffering ([`StencilRing1D`]), and parallel bulk
//! sequence / `PVec` patch updates (`R4-01b/par-seq-upd`).

use crate::frame_ring::{FrameRetention, FrameRing};
use crate::heap::{RtError, RtHeap};
use crate::heartbeat::HeartbeatScheduler;
use crate::owned::OwnedWord;
use crate::patch::{EditRank, HeapEditOp, HeapIndexEdit, PatchAtoms, RankPatchOutcome};
use crate::patch_vec::patch_pvec_owned;
use crate::wavefront::{
    CellOutcome, StencilHalo1D, WavefrontError, merge_first_fail, par_indexed_slice_mut,
    tile_middle_unswitch_boundaries,
};
use crate::word::Word;

/// Evaluates `f(i)` for every `i in 0..out.len()` independently over `sched`
/// (with zero heap allocations during execution) and writes results into `out`.
///
/// If one or more cells yield [`CellOutcome::FailAtom`], returns the
/// lexicographically smallest `(wave, cell_idx, atom_id)` deterministically
/// regardless of worker count (`1, 2, 4, 8`).
pub fn par_seq_update<T, F>(
    sched: Option<&HeartbeatScheduler>,
    out: &mut [T],
    wave: usize,
    f: &F,
) -> Result<(), WavefrontError>
where
    T: Send,
    F: Fn(usize) -> CellOutcome<T> + Sync,
{
    let fail = par_indexed_slice_mut(sched, 0, out, &|idx, slot| match f(idx) {
        CellOutcome::Ok(val) => {
            *slot = val;
            None
        }
        CellOutcome::FailAtom(atom) => Some(atom),
    });
    if let Some((cell_idx, atom_id)) = fail {
        return Err(WavefrontError::FailureAtom {
            wave,
            cell_idx,
            atom_id,
        });
    }
    Ok(())
}

/// Executes one 1D stencil step using three-region boundary-unswitched tiling
/// (`design/05-03 §6.4(2)`):
/// - `left` (`0..left_end`): runs `boundary_fn(i)`,
/// - `middle` (`left_end..right_start`): runs `interior_fn(i)` in parallel with
///   `i >= halo.left_halo` and `i + halo.right_halo < out.len()` statically proved,
/// - `right` (`right_start..len`): runs `boundary_fn(i)`.
///
/// Zero heap allocations occur inside the wave. Any failure atom is reported in
/// deterministic left-to-right `cell_idx` order across `1, 2, 4, 8` workers.
pub fn par_stencil_1d_step_unswitched<T, FB, FI>(
    sched: Option<&HeartbeatScheduler>,
    out: &mut [T],
    halo: StencilHalo1D,
    wave: usize,
    boundary_fn: &FB,
    interior_fn: &FI,
) -> Result<(), WavefrontError>
where
    T: Send,
    FB: Fn(usize) -> CellOutcome<T>,
    FI: Fn(usize) -> CellOutcome<T> + Sync,
{
    let regions = tile_middle_unswitch_boundaries(out.len(), halo.left_halo, halo.right_halo);
    let mut first_fail: Option<(usize, u32)> = None;

    let left_start = regions.left.start;
    for (off, slot) in out[regions.left.clone()].iter_mut().enumerate() {
        let i = left_start + off;
        match boundary_fn(i) {
            CellOutcome::Ok(v) => *slot = v,
            CellOutcome::FailAtom(a) => first_fail = merge_first_fail(first_fail, Some((i, a))),
        }
    }

    let mid_start = regions.middle.start;
    let mid_fail = par_indexed_slice_mut(
        sched,
        mid_start,
        &mut out[regions.middle.clone()],
        &|idx, slot| match interior_fn(idx) {
            CellOutcome::Ok(v) => {
                *slot = v;
                None
            }
            CellOutcome::FailAtom(a) => Some(a),
        },
    );
    first_fail = merge_first_fail(first_fail, mid_fail);

    let right_start = regions.right.start;
    for (off, slot) in out[regions.right.clone()].iter_mut().enumerate() {
        let i = right_start + off;
        match boundary_fn(i) {
            CellOutcome::Ok(v) => *slot = v,
            CellOutcome::FailAtom(a) => first_fail = merge_first_fail(first_fail, Some((i, a))),
        }
    }

    if let Some((cell_idx, atom_id)) = first_fail {
        return Err(WavefrontError::FailureAtom {
            wave,
            cell_idx,
            atom_id,
        });
    }
    Ok(())
}

/// Multi-frame 1D stencil driver backed by [`FrameRing`] (`FixedRing(k)`) and a
/// pre-allocated scratch row (`0` steady-state heap allocations per step!).
#[derive(Debug)]
pub struct StencilRing1D {
    ring: FrameRing,
    halo: StencilHalo1D,
    scratch: Vec<Word>,
}

impl StencilRing1D {
    /// Creates a `k`-frame circular stencil ring for rows of `width` words.
    ///
    /// Fails closed if `width == 0` or `retain_frames < halo.max_lookback`.
    pub fn new(
        width: usize,
        retain_frames: u32,
        halo: StencilHalo1D,
    ) -> Result<Self, WavefrontError> {
        if width == 0 {
            return Err(WavefrontError::InvalidGridDims { rows: 1, cols: 0 });
        }
        if retain_frames < halo.max_lookback {
            return Err(WavefrontError::InsufficientLookback {
                max_lookback: halo.max_lookback,
                retained: retain_frames,
            });
        }
        let ring = FrameRing::new(FrameRetention::FixedRing(retain_frames), width)?;
        Ok(Self {
            ring,
            halo,
            scratch: vec![Word::unit(); width],
        })
    }

    /// Borrows the underlying [`FrameRing`].
    #[must_use]
    pub const fn ring(&self) -> &FrameRing {
        &self.ring
    }

    /// Returns the row width in cells.
    #[must_use]
    pub const fn width(&self) -> usize {
        self.ring.slot_count()
    }

    /// Returns the validated [`StencilHalo1D`].
    #[must_use]
    pub const fn halo(&self) -> StencilHalo1D {
        self.halo
    }

    /// Preloads a negative boundary sentinel row (`frames[-d]`) before step `0`.
    pub fn push_sentinel_scalars(
        &mut self,
        heap: &mut RtHeap,
        row: &[Word],
    ) -> Result<(), WavefrontError> {
        self.ring.push_sentinel_scalars(heap, row)?;
        Ok(())
    }

    /// Pushes an initial committed row (`t = 0`) of scalar [`Word`]s into the ring.
    pub fn push_initial_scalars(
        &mut self,
        heap: &mut RtHeap,
        row: &[Word],
    ) -> Result<(), WavefrontError> {
        self.ring.push_scalars(heap, row)?;
        Ok(())
    }

    /// Advances one generation using three-region boundary-unswitched tiling and
    /// commits into [`FrameRing`] with **zero steady-state heap allocations**.
    ///
    /// On [`WavefrontError::FailureAtom`], the failed generation is NOT committed
    /// so `self.ring()` remains cleanly at the prior generation.
    pub fn step_unswitched<FB, FI>(
        &mut self,
        heap: &mut RtHeap,
        sched: Option<&HeartbeatScheduler>,
        boundary_fn: &FB,
        interior_fn: &FI,
    ) -> Result<(), WavefrontError>
    where
        FB: Fn(usize, &FrameRing) -> CellOutcome<Word>,
        FI: Fn(usize, &FrameRing) -> CellOutcome<Word> + Sync,
    {
        let wave = self.ring.total_committed() as usize;
        let ring_ref = &self.ring;
        par_stencil_1d_step_unswitched(
            sched,
            &mut self.scratch,
            self.halo,
            wave,
            &|i| boundary_fn(i, ring_ref),
            &|i| interior_fn(i, ring_ref),
        )?;
        self.ring.push_scalars(heap, &self.scratch)?;
        Ok(())
    }

    /// Releases any retained words into `heap` and consumes the stencil ring.
    pub fn release_into(self, heap: &mut RtHeap) -> Result<(), WavefrontError> {
        self.ring.release_into(heap)?;
        Ok(())
    }
}

type SetOnlyUpdate = fn(&mut RtHeap, &OwnedWord) -> Result<OwnedWord, RtError>;

/// Computes independent updates across `indices` in parallel over `sched` and
/// commits them atomically into an [`RtHeap`]-backed `PVec` via [`patch_pvec_owned`].
///
/// Guarantees deterministic lexicographically first failure-atom abort with
/// **zero leaked heap objects** (`live_objects() == 0` once caller releases base).
pub fn par_patch_pvec_owned<F>(
    heap: &mut RtHeap,
    sched: Option<&HeartbeatScheduler>,
    vec_owned: &OwnedWord,
    indices: &[i64],
    wave: usize,
    compute_cell: &F,
) -> Result<RankPatchOutcome<OwnedWord>, WavefrontError>
where
    F: Fn(usize, i64) -> CellOutcome<i64> + Sync,
{
    let mut vals = vec![0i64; indices.len()];
    par_seq_update(sched, &mut vals, wave, &|pos| {
        compute_cell(pos, indices[pos])
    })?;
    let owned_vals: Vec<OwnedWord> = vals.into_iter().map(OwnedWord::int).collect();
    let edits: Vec<HeapIndexEdit<'_, SetOnlyUpdate>> = indices
        .iter()
        .zip(owned_vals.iter())
        .map(|(&index, val)| HeapIndexEdit {
            index,
            rank: EditRank(0),
            op: HeapEditOp::Set(val),
        })
        .collect();
    let outcome = patch_pvec_owned(heap, vec_owned, &edits, PatchAtoms::canonical())?;
    Ok(outcome)
}
