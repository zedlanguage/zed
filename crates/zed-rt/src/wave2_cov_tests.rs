//! Targeted in-crate tests for `pub(crate)` items in `zed-rt` unreachable from `tests/`.

use crate::abi_gen_patch::{NoopUpdate, patch_err_atom};
use crate::heap::{ObjTag, RtError, RtHeap};
use crate::keypath_shard::compute_keypath_shard;
use crate::owned::OwnedWord;
use crate::patch::{HeapUpdateFn, PatchError};
use crate::word::{Word, builtin_atom};

#[test]
fn pub_crate_abi_gen_patch_and_keypath_shard_helpers() {
    let mut heap = RtHeap::new();
    let upd = NoopUpdate;
    let res = upd.apply_heap_update(&mut heap, &OwnedWord::int(0));
    assert!(matches!(
        res,
        Err(RtError::TagMismatch {
            expected: ObjTag::Closure,
            actual: ObjTag::Tuple
        })
    ));
    assert_eq!(
        patch_err_atom(&PatchError::RankLevelInsertDelete, 0x7777).as_atom(),
        Some(0x7777)
    );
    assert_eq!(
        patch_err_atom(&PatchError::SeqPatchInsertRejected, 0x7778).as_atom(),
        Some(0x7778)
    );
    assert_eq!(
        patch_err_atom(&PatchError::DuplicateEditRank, 0x7779).as_atom(),
        Some(builtin_atom::TYPE_MISMATCH)
    );
    assert_eq!(compute_keypath_shard(&heap, Word::int(1), 1, 0), Ok(0));
}
