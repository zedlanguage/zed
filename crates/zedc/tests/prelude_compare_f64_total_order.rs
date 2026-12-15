//! End-to-end regression test verifying that prelude `compare(a: f64, b: f64)`
//! implements Zed's strict total `surface_order` (`design/03-02 §2.3`):
//! `-Inf < finite < -0.0 < +0.0 < finite < +Inf < canonical NaN`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zedc-prel-cmp-f64-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn prelude_compare_f64_enforces_strict_total_order_on_signed_zero_infinities_and_nan() -> TestRes {
    let bin = env!("CARGO_BIN_EXE_zedc");
    let tmp = TempDir::new("total-order")?;
    let src_path = tmp.0.join("cmp_f64_total.zed");
    fs::write(
        &src_path,
        "\
check_chain() -> int = {
  vals: [f64] = [-1.0 / 0.0, -2.5, -0.0, 0.0, 2.5, 1.0 / 0.0, 0.0 / 0.0];
  res = loop i {
    initial .ok = 0;
    while i < 7;
    vi = vals[i] else #outOfBounds -> 0.0;
    row = loop j {
      initial .hits = 0;
      while j < 7;
      vj = vals[j] else #outOfBounds -> 0.0;
      ord = ordering_to_int(compare(vi, vj));
      want = ordering_to_int(compare(i, j));
      hits' = hits + (if ord == want { 1 } else { 0 });
    };
    ok' = ok + row.hits;
  };
  nan_self = if is_eq(compare(0.0 / 0.0, -0.0 / 0.0)) { 1 } else { 0 };
  zero_lt = if is_lt(compare(-0.0, 0.0)) && is_gt(compare(0.0, -0.0)) { 1 } else { 0 };
  res.ok * 100 + nan_self * 10 + zero_lt
};

main() -> int = check_chain();
",
    )?;
    let run = Command::new(bin).args(["run"]).arg(&src_path).output()?;
    assert!(
        run.status.success(),
        "zedc run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "4911");
    Ok(())
}
