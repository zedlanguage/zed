//! Unit tests for [`super`] covering binary-level FFI static constructor/destructor
//! auditing and deterministic `-MMD` transitive C-header dependency pinning.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::{
    BinaryFormat, CtorAuditPolicy, HeaderPinError, audit_ffi_binary_and_headers,
    audit_ffi_library_path, compute_header_pin_aggregate, parse_mmd_depfile,
    pin_headers_from_depfile, pin_headers_via_cc_mmd, verify_header_pins,
};

fn tmp_dir(tag: &str) -> Result<PathBuf, std::io::Error> {
    let dir = std::env::temp_dir().join(format!("zed_ffi_ctor_unit_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn ffi_ctor_audit_mmd_depfile_parsing_and_pinning_full_coverage()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = tmp_dir("mmd")?;
    let inc = dir.join("inc");
    fs::create_dir_all(&inc)?;

    let leaf = inc.join("leaf.h");
    let mid = inc.join("mid.h");
    let root_c = dir.join("root.c");
    let clean_o = dir.join("root.o");
    let bad_c = dir.join("bad.c");
    let bad_o = dir.join("bad.o");

    fs::write(&leaf, "#define ZED_U 11\n")?;
    fs::write(
        &mid,
        "#include \"leaf.h\"\nstatic inline int f(int x) { return x + ZED_U; }\n",
    )?;
    fs::write(
        &root_c,
        "#include \"mid.h\"\nint entry(int x) { return f(x); }\n",
    )?;
    fs::write(
        &bad_c,
        "__attribute__((constructor)) static void c(void) {}\nint g(void) { return 1; }\n",
    )?;

    assert!(
        Command::new("cc")
            .args(["-c", "-I"])
            .arg(&inc)
            .arg("-o")
            .arg(&clean_o)
            .arg(&root_c)
            .status()?
            .success()
    );
    assert!(
        Command::new("cc")
            .args(["-c", "-o"])
            .arg(&bad_o)
            .arg(&bad_c)
            .status()?
            .success()
    );

    // Real cc -E -MMD -MF transitive header pinning
    let pinned = pin_headers_via_cc_mmd(Path::new("cc"), &root_c, &[&inc], &dir)?;
    assert_eq!(pinned.target, "zed_ffi_unit.o");
    assert_eq!(
        pinned.aggregate_blake3_hex,
        compute_header_pin_aggregate(&pinned.target, &pinned.entries)
    );

    let dep_text = fs::read_to_string(dir.join("zed_ffi_headers.d"))?;
    let rep = audit_ffi_binary_and_headers(
        &clean_o,
        &CtorAuditPolicy::strict(),
        &dep_text,
        &dir,
        Some(&pinned),
    )?;
    assert!(!rep.binary.waived && rep.binary.format == BinaryFormat::Elf64);

    // Combined audit without expected_pins
    let rep2 =
        audit_ffi_binary_and_headers(&clean_o, &CtorAuditPolicy::strict(), &dep_text, &dir, None)?;
    assert_eq!(rep2.headers, pinned);

    // Bad ctor binary rejected strictly, allowed when isolated
    assert!(audit_ffi_library_path(&bad_o, &CtorAuditPolicy::strict()).is_err());
    assert!(
        audit_ffi_binary_and_headers(&bad_o, &CtorAuditPolicy::strict(), &dep_text, &dir, None)
            .is_err()
    );
    assert!(
        audit_ffi_binary_and_headers(&bad_o, &CtorAuditPolicy::isolated(), &dep_text, &dir, None)?
            .binary
            .waived
    );

    // Tampered aggregate digest -> AggregateMismatch
    let mut bad_agg = pinned.clone();
    bad_agg.aggregate_blake3_hex = "f".repeat(64);
    assert!(matches!(
        verify_header_pins(&bad_agg, &dep_text, &dir),
        Err(HeaderPinError::AggregateMismatch { .. })
    ));

    // Silent transitive header modification -> DigestMismatch
    fs::write(&leaf, "#define ZED_U 99\n")?;
    assert!(matches!(
        verify_header_pins(&pinned, &dep_text, &dir),
        Err(HeaderPinError::DigestMismatch { .. })
    ));

    // Header set mismatch (both missing and unexpected)
    fs::write(&leaf, "#define ZED_U 11\n")?;
    let extra = inc.join("extra.h");
    fs::write(&extra, "#define ZED_E 2\n")?;
    let dep_extra = format!(
        "zed_ffi_unit.o: {} \\\r\n  {}\n",
        root_c.display(),
        extra.display()
    );
    assert!(matches!(
        verify_header_pins(&pinned, &dep_extra, &dir),
        Err(HeaderPinError::HeaderSetMismatch { .. })
    ));

    // Relative paths, spaces, escaped chars, $$, CRLF/LF continuations
    fs::write(dir.join("sp hdr.h"), "/* sp */\n")?;
    fs::write(dir.join("d$r.h"), "/* d */\n")?;
    let rel_dep = "t\\:1.o: sp\\ hdr.h \\\r\n  d$$r.h \\\n  sp\\ hdr.h\n";
    let (tgt, deps) = parse_mmd_depfile(rel_dep)?;
    assert_eq!(tgt, "t\\:1.o");
    assert_eq!(deps, vec!["d$r.h".to_owned(), "sp hdr.h".to_owned()]);
    assert_eq!(pin_headers_from_depfile(rel_dep, &dir)?.entries.len(), 2);

    // Literal unknown backslash escape + special escapes
    let (_, esc) = parse_mmd_depfile("t.o: a\\xb.h a\\#b.h a\\\\b.h\n")?;
    assert_eq!(esc, vec!["a#b.h", "a\\b.h", "a\\xb.h"]);

    // Malformed depfile error variants
    for bad in [
        "",
        " \n",
        "a\0b: c.h",
        "no_colon",
        ": a.h",
        "t.o:  ",
        "t.o: a.h\\",
    ] {
        assert!(matches!(
            parse_mmd_depfile(bad),
            Err(HeaderPinError::MalformedDepfile(_))
        ));
    }
    assert!(matches!(
        pin_headers_from_depfile("t.o: nonexistent_zed_hdr.h\n", &dir),
        Err(HeaderPinError::IoRead { .. })
    ));
    assert!(matches!(
        pin_headers_via_cc_mmd(Path::new("no_such_cc_zed"), &root_c, &[], &dir),
        Err(HeaderPinError::CompilerInvocation(_))
    ));
    let broken_c = dir.join("broken.c");
    fs::write(&broken_c, "#include \"missing_zed_hdr_xyz.h\"\n")?;
    assert!(matches!(
        pin_headers_via_cc_mmd(Path::new("cc"), &broken_c, &[], &dir),
        Err(HeaderPinError::CompilerInvocation(_))
    ));

    let no_dep_dir = dir.join("no_dep_out");
    fs::create_dir_all(&no_dep_dir)?;
    assert!(matches!(
        pin_headers_via_cc_mmd(Path::new("true"), &root_c, &[], &no_dep_dir),
        Err(HeaderPinError::IoRead { .. })
    ));

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
