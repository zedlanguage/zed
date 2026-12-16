//! Integration tests for Wave S2 `zed-rt` changes: `StdoutOnlyPortHost` and
//! `record` sorting (> 16 fields exercising heapsort fallback).

use zed_rt::port_stdout::StdoutOnlyPortHost;
use zed_rt::{PortCaps, RtHeap, RtPortHost, Word};

#[test]
#[expect(
    unsafe_code,
    reason = "exercising RtHeap record allocation and teardown"
)]
fn record_canonicalization_sorts_more_than_16_fields_deterministically() {
    let mut heap = RtHeap::new();
    // 24 fields in reverse/scrambled order triggers heapsort (> 16 elements).
    let fields: Vec<(u32, Word)> = (0u32..24)
        .rev()
        .map(|i| (i * 3 + 1, Word::int(i64::from(i))))
        .collect();
    // SAFETY: All field values are scalar `Word::int`s; `rec` lives in `heap`.
    unsafe {
        let rec = heap.alloc_record(&fields).unwrap();
        for i in 0u32..24 {
            let got = heap.record_get(rec, i * 3 + 1).unwrap();
            assert_eq!(got, Word::int(i64::from(i)));
        }
        heap.dec_rc(rec).unwrap();
    }
    assert_eq!(heap.live_objects(), 0);
}

#[test]
fn stdout_only_port_host_writes_nonempty_bytes_when_granted() {
    let mut host = StdoutOnlyPortHost::new(PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    });
    assert!(host.stdout_write(b"").is_ok());
    assert!(host.stderr_write(b"").is_ok());
    // Write a single newline to stdout/stderr to exercise the `n > 0` write path.
    assert!(host.stdout_write(b"\n").is_ok());
    assert!(host.stderr_write(b"\n").is_ok());
}
