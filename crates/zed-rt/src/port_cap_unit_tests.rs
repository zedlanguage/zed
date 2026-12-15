//! Unit tests for `port_cap` path normalization, I/O error mapping, clock
//! parsing, and stream helpers.

use std::io::Cursor;

use super::*;

#[test]
fn clock_crlf_drain_and_io_error_mapping_edges() {
    assert_eq!(parse_boottime_ns(-1, 0, 0), None);
    assert_eq!(parse_boottime_ns(0, -1, 0), None);
    assert_eq!(parse_boottime_ns(0, 1, 1_000_000_000), None);
    assert_eq!(parse_boottime_ns(0, i64::MAX, 0), None);
    assert_eq!(parse_boottime_ns(0, 2, 5), Some(2_000_000_005));
    assert_eq!(strip_crlf("abc\r\n"), "abc");
    assert_eq!(strip_crlf("abc\n"), "abc");
    assert_eq!(strip_crlf("abc"), "abc");

    let mut c1 = Cursor::new(&b"no_newline"[..]);
    assert!(drain_to_newline(&mut c1).is_ok());
    let mut c2 = Cursor::new(&b"hi\nrest"[..]);
    assert!(drain_to_newline(&mut c2).is_ok());
    assert_eq!(c2.position(), 3);

    let e_nf = std::io::Error::new(std::io::ErrorKind::NotFound, "nf");
    assert!(matches!(
        map_os_io("fs.read", "p", &e_nf),
        PortError::NotFound { .. }
    ));
    let e_pd = std::io::Error::new(std::io::ErrorKind::PermissionDenied, "pd");
    assert!(matches!(
        map_os_io("fs.write", "p", &e_pd),
        PortError::PermissionDenied { .. }
    ));
    let e_ot = std::io::Error::other("other");
    assert!(matches!(
        map_os_io("fs.read", "p", &e_ot),
        PortError::Io { .. }
    ));

    let mut out = Vec::new();
    assert!(write_all_to_dyn(&mut out, "stdout", "stdout", b"ok").is_ok());
    assert_eq!(out, b"ok");
    assert!(resolve_write_target("/", &[]).is_err());
    assert!(PortCaps::deny_all().check_read_path("/denied").is_err());
    let caps = PortCaps::deny_all().allow_read("/tmp").expect("allow_read");
    assert_eq!(
        caps.check_read_path("/tmp/a").ok().as_deref(),
        Some("/tmp/a")
    );
}
