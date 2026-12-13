use std::path::Path;

use super::*;

#[test]
fn oracle_helpers_diagnose_mismatch_and_bad_binary() {
    let v1 = zed_kernel::Value::Int(1.into());
    let v2 = zed_kernel::Value::Int(2.into());
    assert!(verify_oracle_invariants(1, Some(&v1), Some(&v1), "1", "1", "1").is_ok());
    assert!(verify_oracle_invariants(1, None, None, "1", "1", "1").is_ok());
    assert!(verify_oracle_invariants(2, None, None, "1", "1", "1").is_err());
    assert!(verify_oracle_invariants(1, None, None, "1", "2", "1").is_err());
    assert!(verify_oracle_invariants(1, None, None, "1", "1", "2").is_err());
    assert!(verify_oracle_invariants(1, Some(&v1), Some(&v2), "1", "1", "1").is_err());
    assert!(verify_oracle_invariants(1, Some(&v1), None, "1", "1", "1").is_err());
    assert_eq!(
        normalize_any_canon("set:{int:1,int:2}"),
        "map:{int:1=>int:1,int:2=>int:2}"
    );
    let got_set = verify_kernel_wire_parity(
        9,
        "atom:9(map:{atom:1=>atom:1})",
        "atom:9(set:{atom:1})",
        false,
    );
    assert_eq!(got_set.ok().as_deref(), Some("atom:9(set:{atom:1})"));
    let got_arr = verify_kernel_wire_parity(9, "tuple:(int:1)", "array:[int:1]", false);
    assert_eq!(got_arr.ok().as_deref(), Some("array:[int:1]"));
    assert!(verify_kernel_wire_parity(9, "tuple:(int:1)", "array:[int:1]", true).is_err());
    assert_eq!(decode_utf8_trimmed(b"ok\n".to_vec()), Ok("ok".to_owned()));
    assert!(decode_utf8_trimmed(vec![0xFF]).is_err());
    assert!(exec_aot_stdout(Path::new("/nonexistent/zed_bin")).is_err());
    assert!(exec_aot_raw(Path::new("/bin/false")).is_err());
    assert!(TempDirGuard::new("elf_check").is_ok_and(|tmp| {
        let pid = std::process::id();
        let seq = ORACLE_TMP_SEQ.load(Ordering::Relaxed);
        assert!(fs::create_dir(tmp.dir.join(format!("zed-oracle-c-{pid}-{seq}"))).is_ok());
        assert!(TempDirGuard::in_base("c", &tmp.dir, 2).is_ok());
        assert!(TempDirGuard::in_base("c", &tmp.dir, 0).is_err());
        let bogus = tmp.dir.join("bogus.bin");
        assert!(fs::write(&bogus, b"x").is_ok());
        assert!(TempDirGuard::in_base("ro", &bogus, 1).is_err());
        true
    }));
    assert!(TempDirGuard::new("bad\0tag").is_err());
}
