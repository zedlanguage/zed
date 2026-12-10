//! Grant-table decode tests for [`super`].

use super::{decode_grant_table, scalar_port_caps};
use zed_rt::port_net::{HostPattern, NetGrant, PortRange};
use zed_rt::port_proc::ProcGrant;
use zed_rt::{MainLimits, PortCaps};

#[test]
fn decodes_exact_grants_and_rejects_malformed_tables() {
    let base = scalar_port_caps(17);
    let full = base
        .clone()
        .allow_read("data")
        .unwrap()
        .allow_write("cache")
        .unwrap()
        .allow_env("LANG")
        .unwrap()
        .allow_proc_spawn(
            ProcGrant::new("/bin/tool")
                .unwrap()
                .allow_env("TZ")
                .unwrap(),
        )
        .allow_net_connect(NetGrant::loopback_v4(PortRange::single(8080)))
        .allow_net_listen(NetGrant::new(
            HostPattern::exact_host("localhost").unwrap(),
            PortRange::any(),
        ));
    let mut raw = b"rdata\0wcache\0eLANG\0p/bin/tool\0TZ\0\0".to_vec();
    raw.extend_from_slice(b"cv4:127.0.0.1/32\0");
    raw.extend_from_slice(&8080u16.to_le_bytes());
    raw.extend_from_slice(&8080u16.to_le_bytes());
    raw.extend_from_slice(b"lh:localhost\0");
    raw.extend_from_slice(&0u16.to_le_bytes());
    raw.extend_from_slice(&u16::MAX.to_le_bytes());
    raw.push(b'M');
    raw.extend_from_slice(&500u64.to_le_bytes());
    raw.extend_from_slice(&u64::MAX.to_le_bytes());
    raw.extend_from_slice(&4096u64.to_le_bytes());
    let expected_limits = MainLimits::unbounded()
        .with_steps(500)
        .with_heap_bytes(4096);
    assert_eq!(
        decode_grant_table(base, &raw),
        Some((full, expected_limits))
    );
    for bytes in [
        &b"xname\0"[..],
        b"r../private\0",
        b"w../private\0",
        b"eBAD=KEY\0",
        b"p/bin/a\0BAD=KEY\0\0",
        b"prelative\0\0",
        b"p/bin/a\0",
        b"r\xff\0",
        b"runterminated",
        b"rdata\0z",
        b"eOK\0p/bin/tool\0TZ\0",
        b"cbadhost\0\x00\x00\x00\x00",
        b"cv4:127.0.0.1/32\0\x05\x00\x01\x00",
        b"cv4:127.0.0.1/32\0\x01",
        b"Mshort",
    ] {
        assert_eq!(decode_grant_table(PortCaps::deny_all(), bytes), None);
    }
}
