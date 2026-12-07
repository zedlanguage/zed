//! `#1077` regressions for Ring-R7 Cross-Review Round-1 findings `U-13(a,b,c)` and `U-14(d)`
//! covering C11/Win64 bit-field layout, SysV AMD64 `long double` x87 return classification,
//! self-referential/mutually-cyclic C11 & C++11 header emission, and `seal_paths` linker
//! flag bypass closure.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::c_abi::{
    AbiRegClass, AbiStandard, CAbiTarget, CFieldDef, CFnPtrSig, CPrim, CTypeArena, CTypeId,
    LayoutAttr, LayoutCache, ParamPassing, ReturnPassing, classify_call_abi,
    compute_call_abi_digest, emit_c_type_decl, emit_static_asserts, solve_all_layouts,
    solve_type_layout,
};
use zed_codegen::ffi_call::{FfiCallError, audit_link_plan_paths};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportReturnMode, emit_c_header,
    plan_c_exports,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_r1_w3_cg_{tag}_{}_{}",
            std::process::id(),
            TMP_COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bf(name: &str, ty: CTypeId, bits: u8) -> CFieldDef {
    CFieldDef::new(name, ty).with_bits(bits)
}

fn compile_and_run_c_probe(dir: &Path, name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let c_path = dir.join(format!("{name}.c"));
    let bin_path = dir.join(name);
    fs::write(&c_path, src)?;
    let cc_out = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&bin_path)
        .arg(&c_path)
        .output()?;
    assert!(
        cc_out.status.success(),
        "cc failed for {name}:\nstdout: {}\nstderr: {}\nsrc:\n{src}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let run_out = Command::new(&bin_path).output()?;
    assert!(
        run_out.status.success(),
        "probe {name} exited non-zero: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    Ok(String::from_utf8(run_out.stdout)?)
}

#[test]
fn u13a_bitfield_layout_matches_host_c11_compiler_and_win64_msvc() -> TestRes {
    let tmp = TempDirGuard::new("bf")?;
    let mut a = CTypeArena::new();
    let t_u8 = a.prim(CPrim::U8);
    let t_u16 = a.prim(CPrim::U16);
    let t_u32 = a.prim(CPrim::U32);
    let t_u64 = a.prim(CPrim::U64);

    // S1: mixed storage types packing continuously (`u32 a:1; u8 b:7;` -> size 4, align 4, b at bit 1).
    let s1 = a.c_struct(
        "S1",
        vec![bf("a", t_u32, 1), bf("b", t_u8, 7)],
        LayoutAttr::DEFAULT,
    );
    // S2: `u8 a:5; u32 b:5;` -> b packs at bit 5 (size 4, align 4).
    let s2 = a.c_struct(
        "S2",
        vec![bf("a", t_u8, 5), bf("b", t_u32, 5)],
        LayoutAttr::DEFAULT,
    );
    // S3: `u8 a:5; u8 b:5;` -> b overflows u8 boundary -> aligned to bit 8 (size 2, align 1).
    let s3 = a.c_struct(
        "S3",
        vec![bf("a", t_u8, 5), bf("b", t_u8, 5)],
        LayoutAttr::DEFAULT,
    );
    // S4: `u32 a:20; u16 b:12; u8 c:1;` -> b fits at bit 20 (ends 32), c at bit 32 (size 8, align 4).
    let s4 = a.c_struct(
        "S4",
        vec![bf("a", t_u32, 20), bf("b", t_u16, 12), bf("c", t_u8, 1)],
        LayoutAttr::DEFAULT,
    );
    // S6: `u8 a:3; u16 b:13; u8 c:1;` -> b fits at bit 3 (ends 16), c at bit 16 (size 4, align 2).
    let s6 = a.c_struct(
        "S6",
        vec![bf("a", t_u8, 3), bf("b", t_u16, 13), bf("c", t_u8, 1)],
        LayoutAttr::DEFAULT,
    );
    // S7: `u8 a:3; u16 b:14;` -> b crosses u16 boundary -> aligns to bit 16 (size 4, align 2).
    let s7 = a.c_struct(
        "S7",
        vec![bf("a", t_u8, 3), bf("b", t_u16, 14)],
        LayoutAttr::DEFAULT,
    );
    // S9: `u64 a:40; u32 b:24;` -> b fits at bit 40..64 (size 8, align 8).
    let s9 = a.c_struct(
        "S9",
        vec![bf("a", t_u64, 40), bf("b", t_u32, 24)],
        LayoutAttr::DEFAULT,
    );
    // P1: packed(1): `u8 a:5; u8 b:5;` -> strictly bit-adjacent (bits 0..5, 5..10, size 2, align 1).
    let p1 = a.c_struct(
        "P1",
        vec![bf("a", t_u8, 5), bf("b", t_u8, 5)],
        LayoutAttr {
            pack: Some(1),
            ..LayoutAttr::DEFAULT
        },
    );
    // P2: packed(4): `u32 a:1; u8 b:8;` -> strictly bit-adjacent (bits 0..1, 1..9).
    let p2 = a.c_struct(
        "P2",
        vec![bf("a", t_u32, 1), bf("b", t_u8, 8)],
        LayoutAttr {
            pack: Some(4),
            ..LayoutAttr::DEFAULT
        },
    );
    // Q5: `u8 x; u32 a:25;` -> x at byte 0 (bit 0..8), a cannot fit in 32-bit unit starting at 0 -> bit 32 (size 8, align 4).
    let q5 = a.c_struct(
        "Q5",
        vec![CFieldDef::new("x", t_u8), bf("a", t_u32, 25)],
        LayoutAttr::DEFAULT,
    );
    // Q8: `u8 x; u32 a:24; u8 y;` -> x at bit 0..8, a fits at bit 8..32, y at byte 4 (size 8, align 4).
    let q8 = a.c_struct(
        "Q8",
        vec![
            CFieldDef::new("x", t_u8),
            bf("a", t_u32, 24),
            CFieldDef::new("y", t_u8),
        ],
        LayoutAttr::DEFAULT,
    );

    let cases = [
        ("S1", s1),
        ("S2", s2),
        ("S3", s3),
        ("S4", s4),
        ("S6", s6),
        ("S7", s7),
        ("S9", s9),
        ("P1", p1),
        ("P2", p2),
        ("Q5", q5),
        ("Q8", q8),
    ];

    let cache = solve_all_layouts(&a, CAbiTarget::SysVAmd64, AbiStandard::C11)?;

    let mut c_src = String::from(
        "#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n",
    );
    let mut main_body = String::from("int main(void) {\n");
    for &(name, id) in &cases {
        let Some(lay) = cache.get(id) else {
            return Err(format!("missing layout for {name}").into());
        };
        let decl = emit_c_type_decl(&a, &cache, id)?;
        let asserts = emit_static_asserts(&a, &cache, id)?;
        c_src.push_str(&decl);
        c_src.push('\n');
        c_src.push_str(&asserts);
        c_src.push('\n');
        // Probe exact bit position of every named bit-field at runtime by setting it to 1!
        for f in &lay.fields {
            if let Some(bf_lay) = f.bit_field
                && bf_lay.bit_width > 0
                && !f.name.is_empty()
            {
                let expected_bit = f.offset * 8 + u64::from(bf_lay.bit_offset);
                main_body.push_str(&format!(
                    "{{ struct {name} v; memset(&v, 0, sizeof(v)); v.{fname} = 1; \
                     const unsigned char *p = (const unsigned char *)&v; \
                     unsigned got = 9999; \
                     for (size_t i = 0; i < sizeof(v); ++i) {{ \
                       for (unsigned b = 0; b < 8; ++b) {{ \
                         if ((p[i] >> b) & 1u) {{ got = (unsigned)(i * 8 + b); break; }} \
                       }} \
                       if (got != 9999) break; \
                     }} \
                     if (got != {expected_bit}u) {{ \
                       fprintf(stderr, \"{name}.{fname}: got bit %u expected {expected_bit}\\n\", got); \
                       return 1; \
                     }} }}\n",
                    fname = f.name
                ));
            }
        }
    }
    main_body.push_str("puts(\"BITFIELD_OK\"); return 0; }\n");
    c_src.push_str(&main_body);

    let out = compile_and_run_c_probe(tmp.path(), "bf_probe", &c_src)?;
    assert_eq!(out.trim(), "BITFIELD_OK");

    // Verify SysV vs Win64 MSVC divergence on S1 (`u32 a:1; u8 b:7;`):
    // SysV packs b at bit 1 (size 4); Win64 MSVC starts a new storage unit when unit size changes (size 8).
    let s1_sysv = solve_type_layout(&a, s1, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    let s1_win = solve_type_layout(&a, s1, CAbiTarget::Win64, AbiStandard::C11)?;
    assert_eq!((s1_sysv.size, s1_sysv.align), (4, 4));
    assert_eq!(
        (
            s1_sysv.fields[1].offset,
            s1_sysv.fields[1].bit_field.map(|b| b.bit_offset)
        ),
        (0, Some(1))
    );
    assert_eq!((s1_win.size, s1_win.align), (8, 4));
    assert_eq!(
        (
            s1_win.fields[1].offset,
            s1_win.fields[1].bit_field.map(|b| b.bit_offset)
        ),
        (4, Some(0))
    );

    // Additional coverage: Win64 MSVC same-unit bit-field packing (`u32:5; u32:5`),
    // SysV bit-field padding gap (`u8:1; u32:32;`), packed unaligned bit-field, and bit-field overflow.
    let msvc_same = a.c_struct(
        "MsvcSame",
        vec![bf("a", t_u32, 5), bf("b", t_u32, 5)],
        LayoutAttr::DEFAULT,
    );
    let ms_lay = solve_type_layout(&a, msvc_same, CAbiTarget::Win64, AbiStandard::C11)?;
    assert_eq!((ms_lay.size, ms_lay.fields[1].offset), (4, 0));
    let bf_gap = a.c_struct(
        "BfGap",
        vec![bf("a", t_u8, 1), bf("b", t_u32, 32)],
        LayoutAttr::DEFAULT,
    );
    let gap_lay = solve_type_layout(&a, bf_gap, CAbiTarget::SysVAmd64, AbiStandard::C11)?;
    assert_eq!((gap_lay.size, gap_lay.fields[1].offset), (8, 4));
    assert!(!gap_lay.padding_gaps.is_empty());
    let bf_ovf = a.c_struct(
        "BfOvf",
        vec![
            CFieldDef::new("hi", t_u8).with_offset((u64::MAX / 8) - 1),
            bf("b", t_u32, 32),
        ],
        LayoutAttr::DEFAULT,
    );
    assert!(solve_type_layout(&a, bf_ovf, CAbiTarget::SysVAmd64, AbiStandard::C11).is_err());
    let bf_end_ovf = a.c_struct(
        "BfEndOvf",
        vec![
            CFieldDef::new("hi", t_u8).with_offset(u64::MAX / 8),
            bf("b", t_u32, 32),
        ],
        LayoutAttr {
            pack: Some(1),
            ..LayoutAttr::DEFAULT
        },
    );
    assert!(solve_type_layout(&a, bf_end_ovf, CAbiTarget::SysVAmd64, AbiStandard::C11).is_err());
    Ok(())
}

#[test]
fn u13b_sysv_long_double_returns_via_x87_st0_without_consuming_rdi() -> TestRes {
    let mut a = CTypeArena::new();
    let t_ld = a.prim(CPrim::LongDouble);
    let t_i64 = a.prim(CPrim::I64);
    let t_f64 = a.prim(CPrim::F64);
    let t_wrap = a.c_struct(
        "LdWrap",
        vec![CFieldDef::new("v", t_ld)],
        LayoutAttr::DEFAULT,
    );
    let t_pair = a.c_struct(
        "LdPair",
        vec![CFieldDef::new("a", t_ld), CFieldDef::new("b", t_i64)],
        LayoutAttr::DEFAULT,
    );
    let mut cache = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);

    let sig_ld = CFnPtrSig {
        params: vec![t_i64, t_ld, t_f64],
        ret: t_ld,
        variadic: false,
    };
    let plan_ld = classify_call_abi(&a, &mut cache, &sig_ld)?;
    assert_eq!(plan_ld.ret, ReturnPassing::X87St0);
    // CRITICAL: `X87St0` does NOT reserve `%rdi`, so `params[0]` (`i64`) gets GP reg index 0 (`%rdi`)!
    assert_eq!(
        plan_ld.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer],
            reg_indices: vec![0],
        }
    );
    // SysV AMD64 passes `long double` parameters on the stack (16-byte aligned).
    assert!(matches!(
        plan_ld.params[1].passing,
        ParamPassing::StackMemory {
            size: 16,
            align: 16,
            ..
        }
    ));
    assert_eq!(
        plan_ld.params[2].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Sse],
            reg_indices: vec![0],
        }
    );

    // Single-field 16-byte `struct { long double v; }` ALSO returns in x87 `st(0)`!
    let plan_wrap = classify_call_abi(
        &a,
        &mut cache,
        &CFnPtrSig {
            params: vec![t_i64],
            ret: t_wrap,
            variadic: false,
        },
    )?;
    assert_eq!(plan_wrap.ret, ReturnPassing::X87St0);
    assert_eq!(
        plan_wrap.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer],
            reg_indices: vec![0],
        }
    );

    // Larger `struct { long double a; int64_t b; }` (> 16 B) STILL uses `IndirectSret` & consumes `%rdi`!
    let plan_pair = classify_call_abi(
        &a,
        &mut cache,
        &CFnPtrSig {
            params: vec![t_i64],
            ret: t_pair,
            variadic: false,
        },
    )?;
    assert!(matches!(plan_pair.ret, ReturnPassing::IndirectSret { .. }));
    assert_eq!(
        plan_pair.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer],
            reg_indices: vec![1],
        }
    );

    // Call ABI digest MUST distinguish `X87St0` from `DirectRegs` and `IndirectSret`.
    let d_ld = compute_call_abi_digest(&a, &cache, t_ld, &plan_ld)?;
    let sig_f64 = CFnPtrSig {
        params: vec![t_i64, t_ld, t_f64],
        ret: t_f64,
        variadic: false,
    };
    let plan_f64 = classify_call_abi(&a, &mut cache, &sig_f64)?;
    let d_f64 = compute_call_abi_digest(&a, &cache, t_f64, &plan_f64)?;
    assert_ne!(d_ld, d_f64);

    // Additional SysV x87 + bit-field eightbyte classification cases:
    // `[long double; 1]` and `struct { Empty z; long double v; }` return in x87 `st(0)`.
    let t_empty = a.c_struct("EmptyZst", Vec::new(), LayoutAttr::DEFAULT);
    let t_ld_arr1 = a.array(t_ld, 1);
    let t_ld_zst = a.c_struct(
        "LdWithZst",
        vec![CFieldDef::new("z", t_empty), CFieldDef::new("v", t_ld)],
        LayoutAttr::DEFAULT,
    );
    let t_ld_packed = a.c_struct(
        "LdPacked",
        vec![CFieldDef::new("v", t_ld)],
        LayoutAttr {
            pack: Some(1),
            ..LayoutAttr::DEFAULT
        },
    );
    let t_u32 = a.prim(CPrim::U32);
    let t_u8 = a.prim(CPrim::U8);
    let t_f32 = a.prim(CPrim::F32);
    let t_bf_sse = a.c_struct(
        "BfWithFloat",
        vec![
            bf("a", t_u32, 1),
            bf("b", t_u8, 7),
            CFieldDef::new("x", t_f32),
            CFieldDef::new("y", t_f64),
        ],
        LayoutAttr::DEFAULT,
    );
    for ret_x87 in [t_ld_arr1, t_ld_zst] {
        let p = classify_call_abi(
            &a,
            &mut cache,
            &CFnPtrSig {
                params: vec![t_i64],
                ret: ret_x87,
                variadic: false,
            },
        )?;
        assert_eq!(p.ret, ReturnPassing::X87St0);
    }
    let p_packed = classify_call_abi(
        &a,
        &mut cache,
        &CFnPtrSig {
            params: vec![t_bf_sse],
            ret: t_ld_packed,
            variadic: false,
        },
    )?;
    assert_eq!(p_packed.ret, ReturnPassing::X87St0);
    assert_eq!(
        p_packed.params[0].passing,
        ParamPassing::DirectRegs {
            classes: vec![AbiRegClass::Integer, AbiRegClass::Sse],
            reg_indices: vec![0, 0],
        }
    );
    Ok(())
}

#[test]
fn u13c_cyclic_pointer_headers_compile_under_both_c11_and_cpp11() -> TestRes {
    let tmp = TempDirGuard::new("cyclic_hdr")?;
    let mut a = CTypeArena::new();
    let t_i32 = a.prim(CPrim::I32);
    let t_u64 = a.prim(CPrim::U64);

    // 1. Self-referential linked list node via opaque forward reference + concrete struct definition.
    let op_node = a.opaque("ListNode");
    let p_node = a.ptr(op_node, false, true);
    let s_node = a.c_struct(
        "ListNode",
        vec![CFieldDef::new("val", t_i32), CFieldDef::new("next", p_node)],
        LayoutAttr::DEFAULT,
    );

    // 2. Mutual cycle where `OuterVal` embeds `InnerNode` BY VALUE while `InnerNode` points to `OuterVal`!
    //    `OuterVal` must be forward-declared, `InnerNode` emitted BEFORE `OuterVal`, and `OuterVal` defined after.
    let op_outer = a.opaque("OuterVal");
    let p_outer = a.ptr(op_outer, true, true);
    let s_inner = a.c_struct(
        "InnerNode",
        vec![
            CFieldDef::new("id", t_u64),
            CFieldDef::new("owner", p_outer),
        ],
        LayoutAttr::DEFAULT,
    );
    let s_outer = a.c_struct(
        "OuterVal",
        vec![
            CFieldDef::new("head", s_inner),
            CFieldDef::new("list", p_node),
        ],
        LayoutAttr::DEFAULT,
    );

    // 3. Pure opaque handle with no concrete struct definition (`struct PureHandle;` only).
    let op_pure = a.opaque("PureHandle");
    let p_pure = a.ptr(op_pure, false, false);

    let p_s_node = a.ptr(s_node, false, false);
    let p_s_outer = a.ptr(s_outer, false, false);

    for (std_mode, ext, compiler, std_flag) in [
        (AbiStandard::C11, "c", "cc", "-std=c11"),
        (AbiStandard::Cpp11, "cpp", "c++", "-std=c++11"),
    ] {
        let spec = ExportModuleSpec {
            prefix: "cyclic".to_owned(),
            version: "1.0.0".to_owned(),
            target: CAbiTarget::SysVAmd64,
            standard: std_mode,
            exported_types: vec![s_outer, s_node],
            functions: vec![ExportFnSpec {
                zed_name: "step".to_owned(),
                c_symbol: "cyclic_step".to_owned(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam::plain("node", p_s_node),
                    ExportParam::plain("outer", p_s_outer),
                    ExportParam::plain("handle", p_pure),
                ],
                ret_c_ty: t_i32,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: Vec::new(),
                failure_atoms: Vec::new(),
            }],
        };

        let (cache, manifest) = plan_c_exports(&a, &spec)?;
        let header = emit_c_header(&a, &cache, &manifest)?;
        assert!(header.contains("typedef struct ListNode ListNode;"));
        assert!(header.contains("typedef struct InnerNode InnerNode;"));
        assert!(header.contains("typedef struct OuterVal OuterVal;"));
        assert!(header.contains("struct PureHandle;"));

        let h_path = tmp.path().join(format!("cyclic_{ext}.h"));
        let tu_path = tmp.path().join(format!("cyclic_tu.{ext}"));
        let obj_path = tmp.path().join(format!("cyclic_tu_{ext}.o"));
        fs::write(&h_path, &header)?;
        fs::write(
            &tu_path,
            format!(
                "#include \"{}\"\nint check_ok(void) {{ return 0; }}\n",
                h_path.display()
            ),
        )?;

        let out = Command::new(compiler)
            .args([std_flag, "-Wall", "-Wextra", "-Werror", "-c", "-o"])
            .arg(&obj_path)
            .arg(&tu_path)
            .output()?;
        assert!(
            out.status.success(),
            "{compiler} {std_flag} failed:\nstderr: {}\nheader:\n{header}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

#[test]
fn u14d_seal_paths_blocks_all_attached_response_script_and_relative_rpath_bypasses() -> TestRes {
    let blocked_cases: &[Vec<&str>] = &[
        vec!["-L=/opt/custom/lib"],
        vec!["-B=/opt/custom/bin"],
        vec!["-l:/opt/custom/libfoo.a"],
        vec!["-l", ":/opt/custom/libfoo.a"],
        vec!["@/opt/custom/args.rsp"],
        vec!["@relative.rsp"],
        vec!["-Wl,--version-script=/opt/custom/ver.map"],
        vec!["-Wl,--version-script,/opt/custom/ver.map"],
        vec!["-Wl,-T/opt/custom/link.ld"],
        vec!["-Wl,-T,/opt/custom/link.ld"],
        vec!["-Wl,--script=/opt/custom/link.ld"],
        vec!["-Wl,--dynamic-list=/opt/custom/dyn.list"],
        vec!["-Wl,--dynamic-list,/opt/custom/dyn.list"],
        vec!["-F/opt/custom/Frameworks"],
        vec!["-F", "/opt/custom/Frameworks"],
        vec!["-isysroot", "/opt/custom/sdk"],
        vec!["-isysroot=/opt/custom/sdk"],
        vec!["-syslibroot", "/opt/custom/sdk"],
        vec!["-T", "/opt/custom/link.ld"],
        vec!["-T/opt/custom/link.ld"],
        vec!["--script=/opt/custom/link.ld"],
        vec!["--version-script=/opt/custom/ver.map"],
        vec!["--dynamic-list=/opt/custom/dyn.list"],
        vec!["-Wl,-rpath,."],
        vec!["-Wl,-rpath,./attacker_libs"],
        vec!["-Wl,-rpath,rel/dir"],
        vec!["-Wl,-rpath=$ORIGIN/lib:."],
        vec!["-Wl,-rpath,$ORIGIN/lib:./evil"],
        vec!["-rpath", "./evil"],
    ];

    for case in blocked_cases {
        let flags: Vec<String> = case.iter().map(|s| (*s).to_owned()).collect();
        let res = audit_link_plan_paths(&flags);
        assert!(
            matches!(res, Err(FfiCallError::HostPathLeak { .. })),
            "expected HostPathLeak for {case:?}, got {res:?}"
        );
    }

    // Legitimate system paths, `$ORIGIN` rpaths, and non-path `-l:libm.so.6` MUST pass!
    let ok_flags: Vec<String> = [
        "-L=/usr/lib",
        "-l",
        "m",
        "-l:libm.so.6",
        "-Wl,-rpath,$ORIGIN/lib",
        "-Wl,-rpath,$ORIGIN",
        "-Wl,-rpath,/usr/lib64",
        "--sysroot=/usr/lib",
        "-isysroot",
        "/usr/lib",
    ]
    .iter()
    .map(|s| (*s).to_owned())
    .collect();
    audit_link_plan_paths(&ok_flags)?;
    Ok(())
}
