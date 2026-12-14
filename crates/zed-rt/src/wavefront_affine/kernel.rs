//! Strip descriptors, the read-only grid view (full row-major grid or `O(frontier)`
//! ring), and the scalar / SIMD-strip cell-kernel trait of the affine wavefront engine.

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicI64, Ordering};

use super::AffineWavefrontSpec;
use super::ring::RingLayout;
use crate::wavefront::CellOutcome;

/// Stack-buffered coordinate capacity for zero-allocation `d`-D decoding.
const INLINE_DIMS: usize = 8;

/// One `W`-wide strip of mutually independent cells `base + j * step` on wave `wave`.
#[derive(Clone, Copy, Debug)]
pub struct AffineStrip<'a> {
    /// Shared hyperplane value `w = n . p` of every lane.
    pub wave: i64,
    /// Coordinates of lane `0`.
    pub base: &'a [usize],
    /// SIMD step vector `v` (`n . v == 0`).
    pub step: &'a [i64],
    /// Row-major flat index of lane `0`.
    pub base_flat: usize,
    /// Signed flat-index distance between adjacent lanes.
    pub lane_stride: i64,
    /// Active lane count (`1..=W`).
    pub lanes: usize,
}

impl AffineStrip<'_> {
    /// Returns the row-major flat index of lane `j < lanes`.
    #[must_use]
    pub const fn lane_flat(&self, j: usize) -> usize {
        (self.base_flat as i64 + j as i64 * self.lane_stride) as usize
    }

    /// Writes the coordinates of lane `j < lanes` into `out`.
    pub fn lane_coords(&self, j: usize, out: &mut [usize]) {
        for ((o, &b), &v) in out.iter_mut().zip(self.base).zip(self.step) {
            *o = (b as i64 + j as i64 * v) as usize;
        }
    }
}

/// Runs `f` on a zeroed coordinate buffer of length `d` (stack-backed for `d <= 8`).
pub(crate) fn with_coords<R>(d: usize, f: impl FnOnce(&mut [usize]) -> R) -> R {
    if d <= INLINE_DIMS {
        let mut buf = [0usize; INLINE_DIMS];
        f(&mut buf[..d])
    } else {
        f(&mut vec![0usize; d])
    }
}

/// Read-only view of computed cells (full row-major grid or `O(frontier)` ring).
#[derive(Clone, Copy, Debug)]
pub struct AffineGridView<'a> {
    pub(crate) cells: &'a [AtomicI64],
    pub(crate) spec: &'a AffineWavefrontSpec,
    pub(crate) ring: Option<&'a RingLayout>,
}

impl AffineGridView<'_> {
    /// Returns the stored value at in-domain `coords` (`None` when out of domain).
    #[must_use]
    pub fn get(&self, coords: &[usize]) -> Option<i64> {
        let slot = self.slot_of(coords)?;
        self.cells.get(slot).map(|c| c.load(Ordering::Relaxed))
    }

    /// Returns the stored value at row-major flat index `flat` (`None` when out of range).
    #[must_use]
    pub fn get_flat(&self, flat: usize) -> Option<i64> {
        if flat >= self.spec.volume() {
            return None;
        }
        match self.ring {
            None => self.cells.get(flat).map(|c| c.load(Ordering::Relaxed)),
            Some(_) => with_coords(self.spec.dims().len(), |buf| {
                let mut rem = flat;
                for (o, &s) in buf.iter_mut().zip(self.spec.strides()) {
                    *o = rem / s;
                    rem %= s;
                }
                self.get(buf)
            }),
        }
    }

    /// Borrows the validated wavefront shape.
    #[must_use]
    pub const fn spec(&self) -> &AffineWavefrontSpec {
        self.spec
    }

    /// Returns `true` iff backed by the `O(frontier)` ring.
    #[must_use]
    pub const fn is_ring(&self) -> bool {
        self.ring.is_some()
    }

    /// Raw read-only pointer to the backing cells for C-ABI strip callbacks (row-major
    /// grid in full mode); valid for reads of earlier-wave cells during one callback.
    #[must_use]
    pub const fn cells_ptr(&self) -> *const i64 {
        self.cells.as_ptr().cast::<i64>()
    }

    pub(crate) fn slot_of(&self, coords: &[usize]) -> Option<usize> {
        let flat = self.spec.flat_index(coords)?;
        match self.ring {
            None => Some(flat),
            Some(r) => Some(r.slot(self.spec, coords)),
        }
    }
}

/// Cell kernel evaluated by the affine engine (scalar and SIMD-strip entrypoints).
pub trait AffineCellKernel: Sync {
    /// Evaluates one in-domain cell from strictly earlier waves visible in `view`.
    fn eval_cell(
        &self,
        coords: &[usize],
        flat: usize,
        view: &AffineGridView<'_>,
    ) -> CellOutcome<i64>;

    /// Evaluates `strip.lanes` mutually independent cells, writing `out[j]` for lane `j`.
    fn eval_strip(
        &self,
        strip: &AffineStrip<'_>,
        view: &AffineGridView<'_>,
        out: &mut [CellOutcome<i64>],
    ) {
        eval_strip_by_cells(self, strip, view, out);
    }
}

impl<F> AffineCellKernel for F
where
    F: Fn(&[usize], usize, &AffineGridView<'_>) -> CellOutcome<i64> + Sync,
{
    fn eval_cell(
        &self,
        coords: &[usize],
        flat: usize,
        view: &AffineGridView<'_>,
    ) -> CellOutcome<i64> {
        self(coords, flat, view)
    }
}

/// Reference strip evaluation calling [`AffineCellKernel::eval_cell`] lane by lane.
pub fn eval_strip_by_cells<K: AffineCellKernel + ?Sized>(
    kernel: &K,
    strip: &AffineStrip<'_>,
    view: &AffineGridView<'_>,
    out: &mut [CellOutcome<i64>],
) {
    with_coords(strip.base.len(), |buf| {
        for (j, slot) in out.iter_mut().enumerate().take(strip.lanes) {
            strip.lane_coords(j, buf);
            *slot = kernel.eval_cell(buf, strip.lane_flat(j), view);
        }
    });
}
