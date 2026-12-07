//! Fail-closed durable-write poison state for [`super::PersistStore`].
//!
//! Plain owned-field state (`Option<(String, String)>`) with zero interior
//! mutability: once a durable WAL append, snapshot checkpoint, or migration
//! write fails, subsequent writes/checkpoints/migrations fail closed with
//! [`PersistError::Poisoned`] until the store is reopened from its journal.

#![forbid(unsafe_code)]

use super::PersistStore;
use super::error::PersistError;

impl PersistStore {
    /// Returns `true` iff this store encountered a durable-write failure and
    /// refuses further mutations until reopened from its underlying journal.
    #[must_use]
    pub const fn is_poisoned(&self) -> bool {
        self.poisoned.is_some()
    }

    /// Fails closed with [`PersistError::Poisoned`] if a prior durable write failed.
    pub(super) fn ensure_writable(&self) -> Result<(), PersistError> {
        if let Some((op, detail)) = &self.poisoned {
            return Err(PersistError::Poisoned {
                op: op.clone(),
                detail: detail.clone(),
            });
        }
        Ok(())
    }

    /// Records the durable-write failure on `self` before returning `Err` so
    /// subsequent mutations cannot diverge from on-disk snapshot/WAL state.
    pub(super) fn poison_on_err<T>(
        &mut self,
        op: &str,
        res: Result<T, PersistError>,
    ) -> Result<T, PersistError> {
        if let Err(ref err) = res {
            self.poisoned = Some((op.to_owned(), err.to_string()));
        }
        res
    }
}
