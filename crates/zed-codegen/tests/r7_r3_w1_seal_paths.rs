//! Regressions for `R7-R3-U2` (`zed-codegen::ffi_call::seal_paths`):
//! - Flat unfolding of driver-to-linker wrapper tokens (`-Xlinker`, `--for-linker`, `-Wl,`).
//! - Joined short-flag prefix checks before `split_once('=')`, non-option `=` protection,
//!   and defense-in-depth piece-by-piece path/drive/`..`/`@rsp` auditing.
//! - Covers all 8 `O-R3-01`, 15 `S1`, 5 `B-02`, and 5 `M1` `SP_*` vectors plus allowlisted controls.

#![forbid(unsafe_code)]

use zed_codegen::ffi_call::{FfiCallError, audit_link_plan_paths};

fn as_args(xs: &[&str]) -> Vec<String> {
    xs.iter().map(|s| (*s).to_owned()).collect()
}

fn assert_rejected(args: &[&str], label: &str) {
    let res = audit_link_plan_paths(&as_args(args));
    assert!(
        matches!(res, Err(FfiCallError::HostPathLeak { .. })),
        "{label}: expected HostPathLeak on {args:?}, got {res:?}"
    );
}

fn assert_accepted(args: &[&str], label: &str) {
    let res = audit_link_plan_paths(&as_args(args));
    assert!(
        res.is_ok(),
        "{label}: expected Ok(()) on {args:?}, got {res:?}"
    );
}

#[test]
fn u2_o_r3_01_equals_in_short_flags_and_bare_paths_rejected() {
    let vectors: &[(&[&str], &str)] = &[
        (&["-L/home/alice/build=release"], "O-R3-01 #1 -L with ="),
        (&["-B/home/alice/env=prod"], "O-R3-01 #2 -B with ="),
        (&["-T/home/alice/script=v1.ld"], "O-R3-01 #3 -T with ="),
        (&["-l:/home/alice/libfoo=1.so"], "O-R3-01 #4 -l: with ="),
        (&["-Wl,-L/home/alice/dir=1"], "O-R3-01 #5 -Wl,-L with ="),
        (
            &["/home/alice/arch=x86_64/libfoo.a"],
            "O-R3-01 #6 bare path with =",
        ),
        (
            &["/usr/lib/../../home/alice/x=1.o"],
            "O-R3-01 #7 dotdot path with =",
        ),
        (
            &["C:\\Users\\alice\\dir=1\\foo.a"],
            "O-R3-01 #8 Windows drive path with =",
        ),
    ];
    for &(args, label) in vectors {
        assert_rejected(args, label);
    }
}

#[test]
fn u2_s1_joined_flags_and_compound_payload_vectors_rejected() {
    let vectors: &[(&[&str], &str)] = &[
        (&["-I/home/u/ld.so"], "S1 #1 -I joined"),
        (&["-Wl,-I/home/u/ld.so"], "S1 #2 -Wl,-I joined"),
        (&["-Xlinker", "-I/home/u/ld.so"], "S1 #3 -Xlinker -I joined"),
        (&["-o/home/u/out"], "S1 #4 -o joined"),
        (&["-isysroot/home/u/sdk"], "S1 #5 -isysroot joined"),
        (
            &["-Xlinker", "-YP,/usr/lib/x:/home/u/lib"],
            "S1 #6 -Xlinker -YP, mixed",
        ),
        (&["-Wl,-Y/home/u/lib"], "S1 #7 -Wl,-Y joined"),
        (&["-Wl,-h/home/u/libx.so"], "S1 #8 -Wl,-h joined"),
        (&["-Wl,-f/home/u/filter.so"], "S1 #9 -Wl,-f joined"),
        (&["-Wl,-P/home/u/audit.so"], "S1 #10 -Wl,-P joined"),
        (&["-Wl,-c/home/u/script.mri"], "S1 #11 -Wl,-c joined"),
        (
            &["-Wl,--plugin-opt=-pass-through=/home/u/evil.a"],
            "S1 #12 plugin-opt nested =",
        ),
        (
            &["-Wl,--remap-inputs=foo.o=/home/u/evil.o"],
            "S1 #13 remap-inputs nested =",
        ),
        (&["-oC:\\Users\\u\\out"], "S1 #14 -o Windows backslash"),
        (&["-Wl,-IC:/work/u/ld.so"], "S1 #15 -Wl,-I Windows slash"),
        (&["-fuse-ld=/home/u/my-ld"], "defense-in-depth -fuse-ld="),
        (&["-l/home/u/x"], "defense-in-depth unknown flag slash"),
        (
            &["-Xlinker", "-Wl,-rpath,/home/u/lib"],
            "defense-in-depth nested -Xlinker -Wl,",
        ),
    ];
    for &(args, label) in vectors {
        assert_rejected(args, label);
    }
}

#[test]
fn u2_b02_wrapper_unfolding_and_m1_sp_vectors_rejected() {
    let b02_vectors: &[(&[&str], &str)] = &[
        (
            &[
                "-Xlinker",
                "-L",
                "-Wl,/tmp/evil_lib,-rpath,/tmp/evil_rpath,@/tmp/evil.rsp",
            ],
            "B-02 #1 mixed -Xlinker + -Wl,",
        ),
        (
            &["--for-linker=-rpath=/tmp/evil_rpath"],
            "B-02 #2 --for-linker=-rpath=",
        ),
        (&["--for-linker=-L/tmp/evil_lib"], "B-02 #3 --for-linker=-L"),
        (
            &["--for-linker=@/tmp/evil.rsp"],
            "B-02 #4 --for-linker=@rsp",
        ),
        (&["-Xlinker", "-YP,/tmp/evil_lib"], "B-02 #5 -Xlinker -YP,"),
        (&["--for-linker"], "dangling --for-linker"),
        (&["--for-linker="], "empty --for-linker="),
        (&["-Xlinker="], "empty -Xlinker="),
        (&["-Xlinker=-L/tmp/evil_lib"], "-Xlinker=-L"),
        (&["-L", "@/tmp/evil.rsp"], "pending path @rsp"),
        (&["-zopt=C:/work/u/x.a"], "piece drive letter"),
        (&["-zopt=@/tmp/evil.rsp"], "piece @rsp"),
    ];
    for &(args, label) in b02_vectors {
        assert_rejected(args, label);
    }

    let m1_vectors: &[(&[&str], &str)] = &[
        (
            &["--just-symbols=.:/home/alice/syms"],
            "M1 SP_just_symbols_eq",
        ),
        (&["-L====/home/alice/lib"], "M1 SP_strip_once"),
        (&["$SYSROOT/home/alice/lib.a"], "M1 SP_host_abs_cleaned"),
        (&["$SYSROOT../x.a"], "M1 SP_host_dotdot_cleaned"),
        (&["$SYSROOTC:/work/a/x.a"], "M1 SP_host_drive_cleaned"),
    ];
    for &(args, label) in m1_vectors {
        assert_rejected(args, label);
    }
}

#[test]
fn u2_allowlisted_linker_flags_and_system_paths_remain_accepted() {
    let ok_cases: &[(&[&str], &str)] = &[
        (&["-L=/usr/lib"], "sysroot-prefixed /usr/lib"),
        (&["-Wl,-rpath,$ORIGIN/lib", "-lm"], "ORIGIN rpath + -lm"),
        (
            &["-Wl,-Bstatic", "-lm", "-Wl,-Bdynamic"],
            "Bstatic/Bdynamic",
        ),
        (&["-Wl,-Tdata=0x1000"], "Tdata address"),
        (&["-fuse-ld=lld", "-nostdlib"], "fuse-ld=lld + nostdlib"),
        (
            &["-Wl,--dynamic-linker,/lib64/ld-linux-x86-64.so.2"],
            "standard dynamic linker",
        ),
        (
            &["-Xlinker", "-rpath", "-Xlinker", "$ORIGIN/lib"],
            "paired -Xlinker rpath",
        ),
        (
            &["--for-linker", "-L", "--for-linker", "/usr/lib64"],
            "paired --for-linker /usr/lib64",
        ),
        (
            &["-Xlinker", "-YP,/usr/lib/x:/usr/lib/y"],
            "colon-separated allowed -YP, dirlist",
        ),
        (
            &["-o", "libdemo.so", "-fPIC", "-shared"],
            "relative -o + flags",
        ),
        (
            &["-Wl,--remap-inputs=a.o=/usr/lib/b.o"],
            "remap-inputs allowed system path",
        ),
    ];
    for &(args, label) in ok_cases {
        assert_accepted(args, label);
    }
}
