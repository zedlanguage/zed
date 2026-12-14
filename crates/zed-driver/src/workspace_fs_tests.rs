//! Unit tests for `workspace_fs` path-lock confinement, symlink rejection, and edit helpers.

use std::fs;
use std::path::Path;

use zed_hash::{Domain, Hasher};

use super::*;
use crate::oracle::TempDirGuard;
use crate::pure_zed_be::private_dir::ensure_private_dir;

#[test]
fn covers_fs_ident_and_edit_helpers() {
    assert_eq!(find_ident_offset("foo_bar foo", "foo"), Some(8));
    assert_eq!(find_ident_offset("foobar", "foo"), None);
    assert_eq!(apply_non_overlapping_edits("abc", Vec::new()), "abc");
    let patched = apply_non_overlapping_edits(
        "abcdef",
        vec![
            (1, 2, "X".to_owned()),
            (1, 4, "LONG".to_owned()),
            (2, 3, "SKIP".to_owned()),
        ],
    );
    assert_eq!(patched, "aLONGef");
    assert_eq!(
        compute_entry_unit_path(None, Path::new("/")),
        vec!["main".to_owned()]
    );
    assert!(discover_package_root(Path::new("/")).is_none());
    assert!(discover_all_zed_units(Path::new("/nonexistent_zed_dir_xyz")).is_empty());
}

#[test]
fn acquire_path_lock_uses_private_0700_dir_and_rejects_symlink_squatting() {
    let tmp = TempDirGuard::new("ws_lock_sec").unwrap();
    let target = tmp.dir.join("pkg/main.zed");
    let lock_dir = tmp.dir.join("locks");
    ensure_private_dir(&lock_dir).unwrap();

    let guard = acquire_path_lock_in_dir(&target, &lock_dir).unwrap();
    drop(guard);

    // Default `acquire_path_lock` works even on nonexistent paths.
    let g2 = acquire_path_lock(Path::new("/nonexistent_zed_lock_probe/sub/a.zed")).unwrap();
    drop(g2);

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let victim = tmp.dir.join("victim.txt");
        fs::write(&victim, b"untouched").unwrap();

        let sym_target = tmp.dir.join("sym_target.zed");
        let key = canonical_lock_key(&sym_target);
        let mut hasher = Hasher::new(Domain::Source);
        hasher.write_str("zedc_path_lock_v1");
        hasher.write_str(&key);
        let hex = hasher.finish().to_hex();
        let squatted_lock = lock_dir.join(format!("zedc-lock-{}.lock", &hex[..32]));
        symlink(&victim, &squatted_lock).unwrap();

        assert!(acquire_path_lock_in_dir(&sym_target, &lock_dir).is_err());
        assert_eq!(fs::read_to_string(&victim).unwrap(), "untouched");
    }
}
