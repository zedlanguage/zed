//! Value-level contracts shared by the codec C ABI and reference interpreter.
#![forbid(unsafe_code)]

use zed_rt::codec_value::{CodecValue as V, apply_codec, valid_param};

fn bytes(data: &[u8]) -> V<'_> {
    V::Bytes(data.into())
}

fn text(s: &str) -> V<'static> {
    V::Text(s.to_owned())
}

#[test]
fn signed_instructions_preserve_values_and_reject_invalid_frames() {
    for (op, config, n) in [
        (1, 0, 255),
        (2, 0, -128),
        (3, 1, 65535),
        (4, -1, -32768),
        (5, -1, 4000000000),
        (6, 1, -2000000000),
        (7, -1, i128::from(u64::MAX)),
        (8, 1, i128::from(i64::MIN)),
        (11, 0, i128::from(u64::MAX)),
        (12, 0, -65),
    ] {
        let encoded = apply_codec(op, config, V::Int(n)).expect("integer encode");
        assert_eq!(
            apply_codec(-op, config, encoded).expect("integer decode"),
            V::Int(n)
        );
        assert!(apply_codec(op, config, V::Int(i128::MAX)).is_err());
    }
    for op in [9, 10] {
        let encoded = apply_codec(op, -1, V::Float(-1.5)).expect("IEEE encode");
        assert_eq!(
            apply_codec(-op, -1, encoded).expect("IEEE decode"),
            V::Float(-1.5)
        );
    }
    for (op, param) in [
        (13, 3),
        (14, 1),
        (14, -2),
        (14, 4),
        (14, -8),
        (15, 126),
        (16, 0),
        (17, 0),
    ] {
        let payload = [0, 42, 255];
        let wire = apply_codec(op, param, bytes(&payload)).expect("frame encode");
        assert_eq!(
            apply_codec(-op, param, wire).expect("frame decode"),
            bytes(&payload)
        );
    }
    assert!(apply_codec(-13, 1, bytes(&[42, 42])).is_err());
    assert!(apply_codec(13, -1, bytes(&[1])).is_err());
    assert!(apply_codec(-13, -1, bytes(&[1])).is_err());
    assert!(apply_codec(13, 2, bytes(&[1])).is_err());
    assert!(apply_codec(-13, 2, bytes(&[1])).is_err());
    assert!(apply_codec(14, 1, bytes(&[0u8; 256])).is_err());
    assert!(apply_codec(-14, 2, bytes(&[0])).is_err());
    assert!(apply_codec(15, 0, bytes(&[0])).is_err());
    assert!(apply_codec(15, 256, bytes(&[1])).is_err());
    assert!(apply_codec(-15, 256, bytes(&[1])).is_err());
    assert!(apply_codec(-15, 0, bytes(&[1, 2])).is_err());
    assert!(apply_codec(14, 3, bytes(&[0])).is_err());
    assert!(apply_codec(1, 0, text("42")).is_err());
    assert!(apply_codec(-1, 0, V::Int(0)).is_err());
    assert!(apply_codec(-1, 0, bytes(&[1, 2])).is_err());
    for op in 1..=12 {
        assert!(apply_codec(-op, 1, bytes(&[])).is_err());
    }
    assert!(apply_codec(17, 0, V::Int(0)).is_err());
    assert!(apply_codec(100, 0, bytes(&[])).is_err());
}

#[test]
fn text_layers_preserve_modes_and_positions() {
    for (op, config) in [(18, 1), (19, -1), (20, 1), (21, 0), (30, 0)] {
        let wire = apply_codec(op, config, text("λ🌵\t")).expect("text encode");
        assert_eq!(
            apply_codec(-op, config, wire).expect("text decode"),
            text("λ🌵\t")
        );
    }
    for (op, config) in [(22, 0), (23, 0), (24, 0), (25, 0x1f335)] {
        let rows = || V::List(vec![text("one"), text("two")]);
        let wire = apply_codec(op, config, rows()).expect("lines encode");
        assert_eq!(
            apply_codec(-op, config, wire).expect("lines decode"),
            rows()
        );
    }
    for (op, config) in [(26, 0), (26, 1), (27, 0), (28, 0), (29, 0)] {
        let rows = || V::List(vec![V::List(vec![text("λ"), text("two")])]);
        let wire = apply_codec(op, config, rows()).expect("rows encode");
        assert_eq!(apply_codec(-op, config, wire).expect("rows decode"), rows());
    }
    assert_eq!(
        apply_codec(-26, 1, text("a\n"))
            .expect_err("noncanonical newline")
            .at,
        1
    );
    assert!(apply_codec(-21, 0, V::List(vec![text("x")])).is_err());
    assert!(apply_codec(-21, 0, V::List(vec![V::Int(65536)])).is_err());
    assert!(apply_codec(-21, 0, V::List(vec![V::Int(0xD800)])).is_err());
    assert!(apply_codec(-21, 0, text("not list")).is_err());
    assert!(apply_codec(21, 0, V::Int(0)).is_err());
    for op in [18, 19, 20] {
        assert!(apply_codec(op, 1, V::Int(0)).is_err());
        assert!(apply_codec(-op, 1, V::Int(0)).is_err());
    }
    assert!(apply_codec(-19, 1, bytes(&[0xD8, 0x00])).is_err());
    assert!(apply_codec(-20, 1, bytes(&[0xFF, 0xFF, 0xFF, 0xFF])).is_err());
    assert!(apply_codec(30, 0, V::Int(0)).is_err());
    assert!(apply_codec(-30, 0, V::Int(0)).is_err());
    assert!(apply_codec(-30, 0, text("\\q")).is_err());
    assert!(apply_codec(25, -1, V::List(vec![])).is_err());
    assert!(apply_codec(-25, -1, text("a")).is_err());
    assert!(apply_codec(22, 0, text("not list")).is_err());
    assert!(apply_codec(22, 0, V::List(vec![V::Int(0)])).is_err());
    assert!(apply_codec(22, 0, V::List(vec![text("a\nb")])).is_err());
    assert!(apply_codec(23, 0, V::List(vec![text("a\rb")])).is_err());
    assert!(apply_codec(24, 0, V::List(vec![text("a\nb")])).is_err());
    assert!(apply_codec(25, 124, V::List(vec![text("a|b")])).is_err());
    assert!(apply_codec(-22, 0, V::Int(0)).is_err());
    assert!(apply_codec(26, 0, text("bad row")).is_err());
    assert!(apply_codec(26, 0, V::List(vec![text("not row")])).is_err());
    assert!(apply_codec(26, 0, V::List(vec![V::List(vec![V::Int(0)])])).is_err());
    assert!(apply_codec(27, 0, V::List(vec![V::List(vec![text("a\tb")])])).is_err());
    assert!(apply_codec(-26, 0, V::Int(0)).is_err());
    assert!(apply_codec(-26, 0, text("\"unclosed")).is_err());
    assert!(apply_codec(-27, 0, V::Int(0)).is_err());
    assert!(apply_codec(-28, 0, text("\\q")).is_err());
}

#[test]
fn archive_entries_and_mounts_validate_shape_and_path() {
    for op in 31..=33 {
        let wire = apply_codec(op, 0, bytes(b"payload")).expect("compress");
        assert_eq!(
            apply_codec(-op, 0, wire).expect("expand"),
            bytes(b"payload")
        );
        assert!(apply_codec(op, 0, text("not bytes")).is_err());
        assert!(apply_codec(-op, 0, bytes(b"bad")).is_err());
    }
    for op in [34, 35] {
        let entries = || {
            V::List(vec![
                V::Tuple(vec![text("dir/"), V::Int(1), bytes(&[])]),
                V::Tuple(vec![text("dir/a"), V::Int(0), bytes(b"a")]),
            ])
        };
        let wire = apply_codec(op, 0, entries()).expect("container");
        let V::List(decoded) = apply_codec(-op, 0, wire).expect("container entries") else {
            unreachable!()
        };
        assert_eq!(decoded.len(), 2);
        let wire = apply_codec(op, 0, entries()).expect("container for VFS");
        assert_eq!(
            apply_codec(37, 0, V::Tuple(vec![wire, text("dir/a")])).expect("read entry"),
            bytes(b"a")
        );
        let wire_missing = apply_codec(op, 0, entries()).expect("container for VFS miss");
        assert!(apply_codec(37, 0, V::Tuple(vec![wire_missing, text("nope")])).is_err());
        assert!(apply_codec(op, 0, text("not list")).is_err());
        assert!(
            apply_codec(
                op,
                0,
                V::List(vec![V::Tuple(vec![text("../bad"), V::Int(0), bytes(b"x")])])
            )
            .is_err()
        );
        assert!(apply_codec(-op, 0, text("not bytes")).is_err());
        assert!(apply_codec(-op, 0, bytes(b"not archive")).is_err());
    }
    for bad in [
        V::Int(1),
        V::Tuple(vec![text("bad"), V::Int(1), bytes(&[1])]),
    ] {
        assert!(apply_codec(34, 0, V::List(vec![bad])).is_err());
    }
    assert!(apply_codec(36, 0, text("not bytes")).is_err());
    assert!(apply_codec(36, 0, bytes(b"???")).is_err());
    assert!(apply_codec(37, 0, V::List(vec![])).is_err());
    assert!(apply_codec(37, 0, V::Tuple(vec![text("not bytes"), text("a")])).is_err());
}

#[test]
fn parent_positions_follow_encoded_bytes() {
    for (op, config, wire, decoded, local, want) in [
        (13, 2, bytes(&[1, 2]), bytes(&[1, 2]), 1, 1),
        (14, -2, bytes(&[]), bytes(&[]), 3, 5),
        (16, 0, bytes(b"4142"), bytes(b"AB"), 1, 2),
        (17, 0, bytes(b"QUI="), bytes(b"AB"), 1, 1),
        (17, 0, bytes(b"QUI="), bytes(b"AB"), 2, 4),
        (18, 1, bytes("é".as_bytes()), text("é"), 2, 2),
        (18, 2, bytes(&[0xc2, b'A']), text("�A"), 3, 1),
        (
            19,
            -1,
            bytes(&[0x35, 0xd8, 0x35, 0xdc, 0, 0]),
            text("🌵\0"),
            4,
            4,
        ),
        (20, 1, bytes(&[0, 0, 0, 97]), text("a"), 1, 4),
        (21, 0, V::List(vec![]), text("🌵a"), 4, 2),
        (30, 0, text("a\\t\\u{007f}b"), text("a\t\u{7f}b"), 3, 11),
        (30, 0, text("a"), text("abc"), 2, 1),
        (18, 2, bytes(&[b'A', 0xc2]), text("A\u{FFFD}"), 1, 1),
        (31, 0, bytes(&[]), bytes(&[]), 1, 0),
    ] {
        let args = V::Tuple(vec![V::Int(config), wire, decoded, V::Int(local)]);
        assert_eq!(
            apply_codec(38, op, args).expect("parent position"),
            V::Int(want)
        );
    }
    assert!(apply_codec(38, 14, V::Int(0)).is_err());
    assert!(apply_codec(38, 14, V::Tuple(vec![])).is_err());
    for (op, args) in [
        (14, vec![V::Int(1), bytes(&[]), bytes(&[]), V::Int(-1)]),
        (
            14,
            vec![V::Int(i128::MAX), bytes(&[]), bytes(&[]), V::Int(0)],
        ),
        (17, vec![V::Int(0), bytes(&[]), text("x"), V::Int(0)]),
        (17, vec![V::Int(0), text("x"), bytes(&[]), V::Int(0)]),
        (18, vec![V::Int(2), text("x"), text("x"), V::Int(0)]),
        (18, vec![V::Int(3), bytes(&[0xFF]), text(""), V::Int(0)]),
        (
            19,
            vec![
                V::Int(1),
                bytes(&[0xD8, 0x00, 0x00, 0x41]),
                text(""),
                V::Int(0),
            ],
        ),
        (
            20,
            vec![
                V::Int(1),
                bytes(&[0xFF, 0xFF, 0xFF, 0xFF]),
                text(""),
                V::Int(0),
            ],
        ),
        (21, vec![V::Int(0), bytes(&[]), bytes(&[]), V::Int(0)]),
        (30, vec![V::Int(0), bytes(&[]), text("a"), V::Int(0)]),
        (30, vec![V::Int(0), text("a"), bytes(&[]), V::Int(0)]),
    ] {
        assert!(apply_codec(38, op, V::Tuple(args)).is_err());
    }
    for (op, param) in [
        (0, 0),
        (3, 0),
        (13, 0),
        (14, 3),
        (15, 256),
        (18, 3),
        (25, 0xd800),
        (26, 3),
        (38, 36),
    ] {
        assert!(!valid_param(op, param));
    }
}
