//! Regressions for `R7-R3-U2` and `R7-R4-U2` (`zed-codegen::ffi_call::seal_paths`):
//! - Flat unfolding of driver-to-linker wrapper tokens (`-Xlinker`, `--for-linker`,
//!   `--linker-option`, `-Wl,`) with empty/dangling rejection.
//! - Joined short-flag prefixes before `split_once('=')`, bare non-option `=` rejection,
//!   unconditional piece-by-piece audit (`=`, `,`, `;`, `:`), UNC/backslash/embedded drive
//!   detection, 2-token `-Y P,<dirlist>`, `-just-symbols`, and flag-arity desync protection.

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
        (&["-L/opt/evil/build=release"], "O-R3-01 #1 -L with ="),
        (&["-B/opt/evil/env=prod"], "O-R3-01 #2 -B with ="),
        (&["-T/opt/evil/script=v1.ld"], "O-R3-01 #3 -T with ="),
        (&["-l:/opt/evil/libfoo=1.so"], "O-R3-01 #4 -l: with ="),
        (&["-Wl,-L/opt/evil/dir=1"], "O-R3-01 #5 -Wl,-L with ="),
        (
            &["/opt/evil/arch=x86_64/libfoo.a"],
            "O-R3-01 #6 bare path with =",
        ),
        (
            &["/usr/lib/../../opt/evil/x=1.o"],
            "O-R3-01 #7 dotdot path with =",
        ),
        (
            &["C:\\work\\alice\\dir=1\\foo.a"],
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
        (&["-I/opt/evil/ld.so"], "S1 #1 -I joined"),
        (&["-Wl,-I/opt/evil/ld.so"], "S1 #2 -Wl,-I joined"),
        (
            &["-Xlinker", "-I/opt/evil/ld.so"],
            "S1 #3 -Xlinker -I joined",
        ),
        (&["-o/opt/evil/out"], "S1 #4 -o joined"),
        (&["-isysroot/opt/evil/sdk"], "S1 #5 -isysroot joined"),
        (
            &["-Xlinker", "-YP,/usr/lib/x:/opt/evil/lib"],
            "S1 #6 -Xlinker -YP, mixed",
        ),
        (&["-Wl,-Y/opt/evil/lib"], "S1 #7 -Wl,-Y joined"),
        (&["-Wl,-h/opt/evil/libx.so"], "S1 #8 -Wl,-h joined"),
        (&["-Wl,-f/opt/evil/filter.so"], "S1 #9 -Wl,-f joined"),
        (&["-Wl,-P/opt/evil/audit.so"], "S1 #10 -Wl,-P joined"),
        (&["-Wl,-c/opt/evil/script.mri"], "S1 #11 -Wl,-c joined"),
        (
            &["-Wl,--plugin-opt=-pass-through=/opt/evil/evil.a"],
            "S1 #12 plugin-opt nested =",
        ),
        (
            &["-Wl,--remap-inputs=foo.o=/opt/evil/evil.o"],
            "S1 #13 remap-inputs nested =",
        ),
        (&["-oC:\\work\\u\\out"], "S1 #14 -o Windows backslash"),
        (&["-Wl,-IC:/work/u/ld.so"], "S1 #15 -Wl,-I Windows slash"),
        (&["-fuse-ld=/opt/evil/my-ld"], "defense-in-depth -fuse-ld="),
        (&["-l/opt/evil/x"], "defense-in-depth unknown flag slash"),
        (
            &["-Xlinker", "-Wl,-rpath,/opt/evil/lib"],
            "defense-in-depth nested -Xlinker -Wl,",
        ),
    ];
    for &(args, label) in vectors {
        assert_rejected(args, label);
    }
}

#[test]
fn u2_b02_wrapper_unfolding_and_m1_sp_vectors_rejected() {
    let vectors: &[(&[&str], &str)] = &[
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
        (&["--linker-option="], "empty --linker-option="),
        (&["--linker-option"], "dangling --linker-option"),
        (&["-Xlinker", ""], "empty space-separated -Xlinker"),
        (&["--for-linker", ""], "empty space-separated --for-linker"),
        (
            &["--linker-option", ""],
            "empty space-separated --linker-option",
        ),
        (&["-Xlinker=-L/tmp/evil_lib"], "-Xlinker=-L"),
        (&["-L", "@/tmp/evil.rsp"], "pending path @rsp"),
        (&["-zopt=C:/work/u/x.a"], "piece drive letter"),
        (&["-zopt=@/tmp/evil.rsp"], "piece @rsp"),
        (
            &["--just-symbols=.:/opt/evil/syms"],
            "M1 SP_just_symbols_eq",
        ),
        (&["-L====/opt/evil/lib"], "M1 SP_strip_once"),
        (&["$SYSROOT/opt/evil/lib.a"], "M1 SP_host_abs_cleaned"),
        (&["$SYSROOT../x.a"], "M1 SP_host_dotdot_cleaned"),
        (&["$SYSROOTC:/work/a/x.a"], "M1 SP_host_drive_cleaned"),
    ];
    for &(args, label) in vectors {
        assert_rejected(args, label);
    }
}

#[test]
fn u2_r4_bare_equals_semicolon_windows_and_wrapper_vectors_rejected() {
    let vectors: &[(&[&str], &str)] = &[
        (
            &["-Wl,--remap-inputs,foo.o=/opt/evil/bar.o"],
            "R4 2-arg -Wl,--remap-inputs",
        ),
        (
            &[
                "-Xlinker",
                "--remap-inputs",
                "-Xlinker",
                "foo.o=/opt/evil/bar.o",
            ],
            "R4 -Xlinker --remap-inputs",
        ),
        (
            &["--remap-inputs", "/usr/lib/libfoo.so=/opt/evil/bar.o"],
            "R4 --remap-inputs sys=evil",
        ),
        (&["--defsym", "x=/opt/evil/y"], "R4 --defsym key=path"),
        (
            &["-Wl,--plugin-opt,cache-dir=/opt/evil/cache"],
            "R4 --plugin-opt cache-dir",
        ),
        (
            &["-Wl,-plugin-opt,sample-profile=/opt/evil/p.prof"],
            "R4 -plugin-opt sample-profile",
        ),
        (
            &["-Wl,-z,dead-reloc-in-nonalloc=.debug_info=/opt/evil"],
            "R4 -z key=path",
        ),
        (&["foo.o=bar.o"], "R4 bare non-option = token"),
        (&["foo=/opt/evil/libfoo.a"], "R4 bare key=host_path"),
        (&["foo=C:/work/alice/evil.a"], "R4 bare key=drive"),
        (&["foo=@/opt/evil.rsp"], "R4 bare key=@rsp"),
        (&["/usr/lib/a.o,/opt/evil.o"], "R4 bare comma-separated"),
        (&["/usr/lib/a:/opt/evil/b"], "R4 bare colon-separated"),
        (
            &["--thinlto-prefix-replace=/usr/lib/;/opt/evil"],
            "R4 thinlto semicolon sys;evil",
        ),
        (
            &["-Wl,--thinlto-prefix-replace,old;/opt/evil/new"],
            "R4 -Wl thinlto semicolon",
        ),
        (&["old;/opt/evil/new"], "R4 bare semicolon"),
        (
            &["-Wl,--thinlto-object-suffix-replace=.o;/opt/evil/x.o"],
            "R4 thinlto suffix-replace semicolon",
        ),
        (&["\\\\?\\C:\\work\\alice\\x.lib"], "R4 extended UNC drive"),
        (&["-L\\\\?\\C:\\work\\alice\\lib"], "R4 -L extended UNC"),
        (&["-L\\work\\alice\\lib"], "R4 -L root-backslash"),
        (&["\\\\server\\share\\x.lib"], "R4 UNC share"),
        (
            &["-isystemC:\\work\\alice\\inc"],
            "R4 -isystem backslash drive",
        ),
        (
            &["-isystemC:/usr/lib/foo"],
            "R4 -isystem forward-slash drive",
        ),
        (&["-lC:\\work\\alice\\evil.lib"], "R4 -l backslash drive"),
        (&["-lC:/usr/lib/evil.lib"], "R4 -l forward-slash drive"),
        (
            &["-libpath:\\work\\alice\\lib"],
            "R4 -libpath root-backslash",
        ),
    ];
    for &(args, label) in vectors {
        assert_rejected(args, label);
    }
}

#[test]
fn u2_r4_rpath_wrappers_flag_arity_desync_and_revert_vectors_rejected() {
    let vectors: &[(&[&str], &str)] = &[
        (
            &["--linker-option=-rpath", "--linker-option=relative_dir"],
            "R4 --linker-option= rpath",
        ),
        (
            &[
                "--linker-option",
                "-rpath",
                "--linker-option",
                "relative_dir",
            ],
            "R4 2-arg --linker-option rpath",
        ),
        (
            &["-just-symbols", ".:/opt/evil/syms"],
            "R4 single-dash -just-symbols",
        ),
        (&["-just-symbols=relative_syms"], "R4 -just-symbols="),
        (&["-Y", "P,relative_dir"], "R4 2-token -Y P,relative"),
        (&["-Y", "P,:/usr/lib"], "R4 2-token -Y P,empty"),
        (&["-Y."], "R4 joined -Y."),
        (&["-Yrelative_dir"], "R4 joined -Yrelative_dir"),
        (&["-Y:/usr/lib"], "R4 joined -Y:/usr/lib"),
        (&["-Wl,-Y."], "R4 -Wl,-Y."),
        (&["-P", "-Y."], "R4 desync -P -Y."),
        (&["-Wl,-u,-L,-rpath=."], "R4 B3 desync -Wl,-u,-L,-rpath=."),
        (&["-u", "-L", "-rpath", "."], "R4 B3 desync -u -L -rpath ."),
        (
            &["-Wl,-u,-L,-rpath,/usr/lib/x:/opt/evil/lib"],
            "R4 B3 desync -Wl,-u,-L,-rpath,mix",
        ),
        (
            &["-Wl,-z,-L,-rpath,$ORIGIN/x:/opt/evil/lib"],
            "R4 B3 desync -Wl,-z,-L,-rpath,$ORIGIN:evil",
        ),
        (
            &["-P", "-Xlinker", "-Y", "-Xlinker", "P,/opt/evil/lib"],
            "R4 B3 desync -P -Xlinker -Y P,evil",
        ),
        (&["-MF/opt/evil/dep.d=a"], "R4 U2-M14 -MF/path=a"),
        (&["-u/opt/evil/x=a"], "R4 U2-M14 -u/path=a"),
        (&["-Wl,-y/opt/evil/x=a"], "R4 U2-M14 -Wl,-y/path=a"),
        (&["--foo/opt/evil/x=a"], "R4 U2-M14 --foo/path=a"),
        (&["-LC:\\work\\alice\\lib=a"], "R4 U2-M15 -L drive=a"),
        (&["-IC:\\work\\alice\\inc=a"], "R4 U2-M15 -I drive=a"),
        (&["-L..=a"], "R4 U2-M15 -L..=a"),
        (&["-BC:\\x=a"], "R4 U2-M15 -B drive=a"),
    ];
    for &(args, label) in vectors {
        assert_rejected(args, label);
    }
}

#[test]
fn u2_allowlisted_linker_flags_and_system_paths_remain_accepted() {
    let ok_cases: &[(&[&str], &str)] = &[
        (&["-L=/usr/lib"], "sysroot-prefixed /usr/lib"),
        (&["-Wl,-rpath,$ORIGIN/lib", "-lm"], "ORIGIN rpath + -lm"),
        (
            &["-Wl,-rpath,$ORIGIN:/usr/lib"],
            "ORIGIN colon system rpath",
        ),
        (&["-Wl,-l:/usr/lib/libfoo.so"], "-Wl,-l: system lib"),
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
            &["--linker-option=-rpath", "--linker-option=$ORIGIN/lib"],
            "paired --linker-option= $ORIGIN",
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
            &["-Y", "P,/usr/lib/x:/usr/lib/y"],
            "2-token allowed -Y P, dirlist",
        ),
        (&["-Y/usr/lib"], "joined allowed -Y/usr/lib"),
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

#[test]
fn u5_r5_control_bytes_empty_tokens_relative_interp_and_drive_relative_rejected() {
    let vectors: &[(&[&str], &str)] = &[
        (&["-rpath", "$ORIGIN/x\n/opt/evil"], "B6 #1 rpath newline"),
        (
            &["-rpath", "/usr/lib/x\n/opt/evil"],
            "B6 #2 sys rpath newline",
        ),
        (
            &["-Wl,-rpath,$ORIGIN/x\n/opt/evil"],
            "B6 #3 -Wl,-rpath newline",
        ),
        (&["-rpath=$ORIGIN/x\n/opt/evil"], "B6 #4 -rpath= newline"),
        (&["-R$ORIGIN/x\n/opt/evil"], "B6 #5 -R newline"),
        (&["-L/usr/lib/x\n/opt/evil"], "N7 -L newline"),
        (
            &["-rpath", "$ORIGIN/x\x7f/opt/evil"],
            "B6 DEL byte in rpath",
        ),
        (&["-rpath", "$ORIGIN/x;/opt/evil"], "N7 semicolon in rpath"),
        (&[""], "N7 empty top-level token"),
        (&["--dynamic-linker=ld.so"], "N7 relative --dynamic-linker="),
        (
            &["--dynamic-linker", "./ld.so"],
            "N7 relative --dynamic-linker 2-arg",
        ),
        (&["-Ild.so"], "N7 relative joined -I"),
        (&["-LC:foo/bar"], "N7 -L drive-relative Windows path"),
        (&["C:foo/bar.o"], "N7 bare drive-relative Windows path"),
        (&["c:foo/bar.o"], "N7 lowercase drive-relative Windows path"),
        (&["-L", "c:foo"], "P1 lowercase bare drive-relative -L"),
    ];
    for &(args, label) in vectors {
        assert_rejected(args, label);
    }
    assert_accepted(&["-I/lib64/ld-linux-x86-64.so.2"], "absolute joined -I");
    assert_accepted(
        &["--dynamic-linker=/lib64/ld-linux-x86-64.so.2"],
        "absolute --dynamic-linker=",
    );
}

#[test]
fn u2_r6_prefixed_interp_sysroot_abbreviated_ld_2char_drives_and_c1_rejected() {
    let vectors: &[(&[&str], &str)] = &[
        (
            &["--dynamic-linker=:/lib64/ld-linux-x86-64.so.2"],
            "colon-prefixed --dynamic-linker=",
        ),
        (
            &["--dynamic-linker==/lib64/ld-linux-x86-64.so.2"],
            "eq-prefixed --dynamic-linker=",
        ),
        (
            &["--dynamic-linker=$SYSROOT/lib64/ld.so"],
            "SYSROOT-prefixed --dynamic-linker=",
        ),
        (
            &["--dynamic-linker=${SYSROOT}/lib64/ld.so"],
            "${SYSROOT}-prefixed --dynamic-linker=",
        ),
        (&["-I:/lib64/ld-linux-x86-64.so.2"], "colon-prefixed -I"),
        (&["-I=/lib64/ld-linux-x86-64.so.2"], "eq-prefixed -I"),
        (&["-I$SYSROOT/lib64/ld.so"], "SYSROOT-prefixed -I"),
        (&["-I${SYSROOT}/lib64/ld.so"], "${SYSROOT}-prefixed -I"),
        (&["-L=exec/evil"], "relative sysroot -L="),
        (&["-Wl,-L=_evil/x"], "relative sysroot -Wl,-L="),
        (&["--library-path=$SYSROOTfoo"], "relative $SYSROOTfoo"),
        (&["--library-path=${SYSROOT}foo"], "relative ${SYSROOT}foo"),
        (&["$SYSROOTfoo"], "bare relative $SYSROOTfoo"),
        (&["-Wl,--dynamic-lin=ld.so"], "abbreviated --dynamic-lin="),
        (&["-Wl,--dynamic-lin,ld.so"], "abbreviated --dynamic-lin,"),
        (
            &["-Wl,-dynamic-lin=ld.so"],
            "abbreviated single-dash -dynamic-lin=",
        ),
        (&["-Wl,--rpat,relative"], "abbreviated --rpat,"),
        (&["-Wl,--rpa=relative"], "abbreviated --rpa="),
        (&["-Wl,-rpat,relative"], "abbreviated single-dash -rpat,"),
        (&["-Wl,--just-sym,relative"], "abbreviated --just-sym,"),
        (&["-Wl,--library-p,/opt/evil"], "abbreviated --library-p,"),
        (
            &["-Wl,-sona,/opt/evil/x.so"],
            "abbreviated single-dash -sona,",
        ),
        (&["-L", "c:"], "2-char drive -L c:"),
        (&["-Lc:"], "2-char drive -Lc:"),
        (&["-LC:"], "2-char drive -LC:"),
        (&["--library-path=C:"], "2-char drive --library-path=C:"),
        (&["c:"], "2-char bare drive c:"),
        (&["C:"], "2-char bare drive C:"),
        (&["foo:c:"], "2-char drive after colon"),
        (&["-lC:foo/evil.lib"], "joined flag drive-relative -lC:"),
        (
            &["-isystemC:foo/bar"],
            "joined flag drive-relative -isystemC:",
        ),
        (&["-lC:"], "joined flag 2-char drive -lC:"),
        (
            &["-rpath", "$ORIGIN/x\u{0085}/opt/evil"],
            "C1 NEL control in rpath",
        ),
        (&["-L/usr/lib/x\u{009f}y"], "C1 APC control in -L"),
    ];
    for &(args, label) in vectors {
        assert_rejected(args, label);
    }
    assert_accepted(
        &["-Wl,--dynamic-lin,/lib64/ld-linux-x86-64.so.2"],
        "abbreviated --dynamic-lin with valid system path",
    );
    assert_accepted(&["-Wl,-l:libm.so.6"], "non-path -l: filename");
}
