//! Emits ISO C11 helper function definitions (`<prefix>_abi_hash`,
//! `<prefix>_str_of`, `<prefix>_str_cmp`, `<prefix>_free`, per-function arena
//! free helpers, and strict RFC 3629 UTF-8 validation) matching `<prefix>.h`
//! (`design/05-06 §§9.1(3), 9.1(5), 9.3(3)`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use crate::c_abi::CTypeArena;

use super::emit_wrapper::{is_str_elem_slice, resolve_step_leaf_type};
use super::plan::{BoundaryCheckKind, ExportManifest};

/// Emits C11 definitions for every canonical helper declared in `<prefix>.h`.
pub(super) fn emit_c_helper_bodies(
    out: &mut String,
    arena: &CTypeArena,
    manifest: &ExportManifest,
) {
    let pfx = &manifest.prefix;
    let upper = pfx.to_ascii_uppercase();

    let _ = writeln!(out, "const char *{pfx}_abi_hash(void) {{");
    let _ = writeln!(out, "    return {upper}_ABI_HASH;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "struct {pfx}_str {pfx}_str_of(const char *cstr) {{");
    let _ = writeln!(out, "    struct {pfx}_str s;");
    let _ = writeln!(out, "    s.len = cstr ? strlen(cstr) : 0U;");
    let _ = writeln!(out, "    s.ptr = cstr;");
    let _ = writeln!(out, "    return s;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "int {pfx}_str_cmp(struct {pfx}_str a, struct {pfx}_str b) {{"
    );
    let _ = writeln!(out, "    size_t n = a.len < b.len ? a.len : b.len;");
    let _ = writeln!(out, "    if (n > 0U && a.ptr != NULL && b.ptr != NULL) {{");
    let _ = writeln!(out, "        int c = memcmp(a.ptr, b.ptr, n);");
    let _ = writeln!(out, "        if (c != 0) {{ return c; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return (a.len > b.len) - (a.len < b.len);");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "void {pfx}_free(void *root) {{");
    let _ = writeln!(out, "    free(root);");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let needs_utf8 = manifest.functions.iter().any(|f| {
        f.boundary_checks.iter().any(|c| match c.kind {
            BoundaryCheckKind::Utf8AndTrailingNul => true,
            BoundaryCheckKind::NonNullAndAscendingKeys => {
                is_str_elem_slice(arena, resolve_step_leaf_type(arena, f, c), pfx, "items")
            }
            BoundaryCheckKind::NonNullPairAndAscendingKeys => {
                is_str_elem_slice(arena, resolve_step_leaf_type(arena, f, c), pfx, "keys")
            }
            _ => false,
        })
    });
    if needs_utf8 {
        emit_utf8_validator(out, pfx);
    }

    for f in &manifest.functions {
        if f.needs_arena_return {
            let r = &f.result_struct_name;
            let _ = writeln!(out, "void {r}_free(struct {r} *res) {{");
            let _ = writeln!(out, "    if (res != NULL && res->arena_root != NULL) {{");
            let _ = writeln!(out, "        {pfx}_free(res->arena_root);");
            let _ = writeln!(out, "        res->arena_root = NULL;");
            let _ = writeln!(out, "        res->arena_bytes = 0U;");
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "}}");
            let _ = writeln!(out);
        }
    }
}

fn emit_utf8_validator(out: &mut String, pfx: &str) {
    let _ = writeln!(
        out,
        "static int {pfx}__valid_utf8(const uint8_t *p, size_t n) {{"
    );
    let _ = writeln!(out, "    size_t i = 0U;");
    let _ = writeln!(out, "    while (i < n) {{");
    let _ = writeln!(out, "        uint8_t b0 = p[i];");
    let _ = writeln!(out, "        if (b0 < 0x80U) {{");
    let _ = writeln!(out, "            i += 1U;");
    let _ = writeln!(out, "        }} else if (b0 >= 0xC2U && b0 <= 0xDFU) {{");
    let _ = writeln!(
        out,
        "            if (i + 1U >= n || (p[i + 1U] & 0xC0U) != 0x80U) {{ return 0; }}"
    );
    let _ = writeln!(out, "            i += 2U;");
    let _ = writeln!(out, "        }} else if (b0 >= 0xE0U && b0 <= 0xEFU) {{");
    let _ = writeln!(out, "            if (i + 2U >= n) {{ return 0; }}");
    let _ = writeln!(out, "            uint8_t b1 = p[i + 1U];");
    let _ = writeln!(out, "            uint8_t b2 = p[i + 2U];");
    let _ = writeln!(
        out,
        "            if ((b1 & 0xC0U) != 0x80U || (b2 & 0xC0U) != 0x80U) {{ return 0; }}"
    );
    let _ = writeln!(
        out,
        "            if ((b0 == 0xE0U && b1 < 0xA0U) || (b0 == 0xEDU && b1 >= 0xA0U)) {{ return 0; }}"
    );
    let _ = writeln!(out, "            i += 3U;");
    let _ = writeln!(out, "        }} else if (b0 >= 0xF0U && b0 <= 0xF4U) {{");
    let _ = writeln!(out, "            if (i + 3U >= n) {{ return 0; }}");
    let _ = writeln!(out, "            uint8_t b1 = p[i + 1U];");
    let _ = writeln!(out, "            uint8_t b2 = p[i + 2U];");
    let _ = writeln!(out, "            uint8_t b3 = p[i + 3U];");
    let _ = writeln!(
        out,
        concat!(
            "            if ((b1 & 0xC0U) != 0x80U || (b2 & 0xC0U) != 0x80U ",
            "|| (b3 & 0xC0U) != 0x80U) {{ return 0; }}"
        )
    );
    let _ = writeln!(
        out,
        "            if ((b0 == 0xF0U && b1 < 0x90U) || (b0 == 0xF4U && b1 >= 0x90U)) {{ return 0; }}"
    );
    let _ = writeln!(out, "            i += 4U;");
    let _ = writeln!(out, "        }} else {{");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 1;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
}

#[cfg(test)]
mod emit_wrapper_cov_tests {
    use crate::c_abi::{AbiStandard, CAbiTarget, CFieldDef, CPrim, CTypeArena, LayoutAttr};
    use crate::ffi_export::{
        BoundaryCheckKind as Bck, BoundaryCheckStep, ExportFnSpec, ExportKind, ExportModuleSpec,
        ExportParam, ExportReturnMode, FpIsolationPlan, emit_c_wrappers, plan_c_exports,
    };

    fn bstep(idx: u32, name: &str, path: &[&str], kind: Bck) -> BoundaryCheckStep {
        let field_path = path.iter().map(|&s| s.to_owned()).collect();
        BoundaryCheckStep {
            param_index: idx,
            param_name: name.into(),
            field_path,
            kind,
        }
    }

    #[test]
    fn emit_wrapper_ascending_keys_tags_and_nul_regression() {
        let mut arena = CTypeArena::new();
        let (t_i64, t_u8) = (arena.prim(CPrim::I64), arena.prim(CPrim::U8));
        let t_sz = arena.prim(CPrim::U32);
        let (t_i64p, t_u8p) = (arena.ptr(t_i64, true, false), arena.ptr(t_u8, true, false));
        let mk_s = |a: &mut CTypeArena, nm, f0, t0| {
            let fs = vec![CFieldDef::new(f0, t0), CFieldDef::new("len", t_sz)];
            a.c_struct(nm, fs, LayoutAttr::DEFAULT)
        };
        let t_str = mk_s(&mut arena, "w_str", "ptr", t_u8p);
        let t_strp = arena.ptr(t_str, true, false);
        let t_iset = mk_s(&mut arena, "w_iset", "items", t_i64p);
        let t_sset = mk_s(&mut arena, "w_sset", "items", t_strp);
        let spec = ExportModuleSpec {
            prefix: "w".into(),
            version: "0.1.0".into(),
            target: CAbiTarget::Wasm32,
            standard: AbiStandard::C11,
            exported_types: vec![],
            functions: vec![ExportFnSpec {
                c_symbol: "w_check".into(),
                zed_name: "check".into(),
                kind: ExportKind::C,
                params: vec![
                    ExportParam::plain("iset", t_iset),
                    ExportParam::plain("sset", t_sset),
                    ExportParam::plain("rawp", t_i64p),
                ],
                ret_c_ty: t_i64,
                ret_mode: ExportReturnMode::DirectValue,
                monomorph_args: vec![],
                failure_atoms: vec![],
            }],
        };
        let (cache, mut manifest) = plan_c_exports(&arena, &spec).expect("plan");
        let fp = &mut manifest.functions[0];
        fp.fp_isolation = FpIsolationPlan::WasmFixedIeee;
        let tags = vec![i128::from(i64::MIN), -5, 1];
        fp.boundary_checks = vec![
            bstep(0, "iset", &[], Bck::NonNullAndAscendingKeys),
            bstep(1, "sset", &[], Bck::NonNullAndAscendingKeys),
            bstep(2, "rawp", &[], Bck::NonNullIfNonEmpty),
            bstep(2, "rawp", &["bad"], Bck::NonNullAndAscendingKeys),
            bstep(0, "u0", &[], Bck::ValidUnionTag { valid_tags: vec![] }),
            bstep(0, "u1", &[], Bck::ValidUnionTag { valid_tags: tags }),
            bstep(
                0,
                "t0",
                &[],
                Bck::DlPackTensorBoundary {
                    require_read_only: true,
                    aligned: 64,
                },
            ),
            bstep(0, "iset", &["items"], Bck::Utf8AndTrailingNul),
            bstep(1, "sset", &[], Bck::NonNullIfNonEmpty),
            bstep(2, "rawp", &[], Bck::Utf8AndTrailingNul),
            bstep(0, "iset", &["missing"], Bck::Utf8AndTrailingNul),
        ];
        fp.fp_isolation = FpIsolationPlan::SaveRestoreMxcsr;
        fp.opts_struct_name = Some("w_opts".into());
        fp.spec.params[2].has_default = true;
        let opt_step = bstep(2, "rawp", &[], Bck::Utf8AndTrailingNul);
        fp.boundary_checks.push(opt_step);
        let c_src = emit_c_wrappers(&arena, &cache, &manifest).expect("wrappers");
        assert!(
            !c_src.contains('\0'),
            "generated C must never contain literal NUL bytes"
        );
        assert!(c_src.contains("zed_k.ptr[zed_k.len] != '\\0'"));
        assert!(c_src.contains("(-9223372036854775807LL - 1LL)"));
        assert!(c_src.contains("((int64_t)u1.tag == -5LL)"));
        // Cover 0-param wrapper signature (`void`) and is_str_elem_slice negative arms.
        let mut s2 = spec;
        s2.functions[0].params.clear();
        let (c2, m2) = plan_c_exports(&arena, &s2).expect("p2");
        let w2 = emit_c_wrappers(&arena, &c2, &m2).expect("w2");
        assert!(w2.contains("(void)"));
        let t_nonptr = arena.c_struct(
            "w_np",
            vec![CFieldDef::new("items", t_i64)],
            LayoutAttr::DEFAULT,
        );
        assert!(!super::super::emit_wrapper::is_str_elem_slice(
            &arena,
            Some(t_i64),
            "w",
            "items"
        ));
        assert!(!super::super::emit_wrapper::is_str_elem_slice(
            &arena,
            Some(t_iset),
            "w",
            "missing"
        ));
        assert!(!super::super::emit_wrapper::is_str_elem_slice(
            &arena,
            Some(t_nonptr),
            "w",
            "items"
        ));
    }
}

#[cfg(test)]
mod bridge_cov_tests {
    use super::super::c_lib_bridge::*;
    use crate::c_abi::{AbiStandard, CAbiTarget, CFieldDef, CPrim, CTypeArena, LayoutAttr};
    use crate::ffi_export::{
        ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract,
        ExportReturnMode, plan_c_exports,
    };
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_rt::ffi_arena::{DLDataType, DLDevice};
    use zed_span::Span;
    use zed_zir::OwnershipMode;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, ParamSpec, ZirCExport, ZirType, plan_module_rc,
    };

    #[test]
    fn bridge_covers_all_param_return_failure_opts_and_missing_paths() {
        let (mut intr, sp) = (Interner::new(), Span::synthetic());
        let (int_f, str_f) = (EdgeFact::typed(ZirType::Int), EdgeFact::typed(ZirType::Str));
        let mut mb = ModuleBuilder::new();
        let mut fids = Vec::new();
        for nm in [
            "f_void", "f_bool", "f_f32", "f_f64", "f_i64", "f_u64", "f_ptr", "f_arena", "f_dlp",
        ] {
            let ps = [ParamSpec::new(str_f.clone())];
            let (fid, rid, _) = mb
                .begin_function(intr.intern(nm), &ps, nm == "f_void", sp)
                .expect("f");
            let v = mb
                .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)
                .expect("c")
                .1;
            mb.set_region_results(rid, &[v]).expect("res");
            fids.push(fid);
        }
        mb.set_entry(fids[0]);
        let mut zir = mb.finish();
        zir.c_exports.push(ZirCExport {
            func: fids[0],
            zed_name: "f_void".into(),
            c_symbol: "pfx_f_void".into(),
            arena_mode: false,
        });
        let _ = intr.intern("badInput");
        let mut rc = plan_module_rc(&zir).expect("rc");
        let mut arena = CTypeArena::new();
        let (tv, tb, tf32) = (
            arena.prim(CPrim::Void),
            arena.prim(CPrim::Bool),
            arena.prim(CPrim::F32),
        );
        let (tf64, ti64, tu64) = (
            arena.prim(CPrim::F64),
            arena.prim(CPrim::I64),
            arena.prim(CPrim::U64),
        );
        let tu8 = arena.prim(CPrim::U8);
        let (tp, tu8p) = (arena.ptr(tv, false, true), arena.ptr(tu8, true, false));
        let f_s = vec![CFieldDef::new("ptr", tu8p), CFieldDef::new("len", tu64)];
        let t_str = arena.c_struct("pfx_str", f_s, LayoutAttr::DEFAULT);
        let pl = ExportParamContract::ByValueScalarOrStruct;
        let all_p: Vec<_> = [
            ("s", t_str, ExportParamContract::LentUtf8String, false),
            ("b", tb, pl.clone(), false),
            ("x32", tf32, pl.clone(), false),
            ("x64", tf64, pl.clone(), false),
            ("si", ti64, pl.clone(), false),
            ("ui", tu64, pl.clone(), false),
            ("p", tp, pl.clone(), false),
            ("opt", ti64, pl, true),
        ]
        .into_iter()
        .map(|(n, c_ty, contract, has_default)| ExportParam {
            name: n.into(),
            c_ty,
            contract,
            has_default,
        })
        .collect();
        let dlp = ExportReturnMode::DlPackReadOnlyTensor {
            dtype: DLDataType::F64,
            device: DLDevice::CPU,
            rank: 1,
            read_only: true,
            held_by_param: None,
        };
        let cases = [
            (
                "f_void",
                ExportKind::C,
                tv,
                ExportReturnMode::DirectValue,
                true,
            ),
            (
                "f_bool",
                ExportKind::C,
                tb,
                ExportReturnMode::DirectValue,
                false,
            ),
            (
                "f_f32",
                ExportKind::C,
                tf32,
                ExportReturnMode::DirectValue,
                false,
            ),
            (
                "f_f64",
                ExportKind::C,
                tf64,
                ExportReturnMode::DirectValue,
                false,
            ),
            (
                "f_i64",
                ExportKind::C,
                ti64,
                ExportReturnMode::DirectValue,
                false,
            ),
            (
                "f_u64",
                ExportKind::C,
                tu64,
                ExportReturnMode::DirectValue,
                false,
            ),
            (
                "f_ptr",
                ExportKind::C,
                tp,
                ExportReturnMode::DirectValue,
                false,
            ),
            (
                "f_arena",
                ExportKind::C,
                ti64,
                ExportReturnMode::ContiguousDagArena,
                false,
            ),
            ("f_dlp", ExportKind::DlPack, ti64, dlp, false),
        ];
        let fns = cases
            .into_iter()
            .enumerate()
            .map(|(i, (zn, kind, ret_c_ty, ret_mode, wf))| ExportFnSpec {
                c_symbol: format!("pfx_{zn}"),
                zed_name: zn.into(),
                kind,
                params: if i == 0 { all_p.clone() } else { vec![] },
                ret_c_ty,
                ret_mode,
                monomorph_args: vec![],
                failure_atoms: if wf { vec!["badInput".into()] } else { vec![] },
            })
            .collect();
        let spec = ExportModuleSpec {
            prefix: "pfx".into(),
            version: "0.1.0".into(),
            target: CAbiTarget::SysVAmd64,
            standard: AbiStandard::C11,
            exported_types: vec![],
            functions: fns,
        };
        let (_cache, mut manifest) = plan_c_exports(&arena, &spec).expect("plan");
        if let Some(m) = rc.func_param_modes.get_mut(fids[0])
            && !m.is_empty()
        {
            m[0] = OwnershipMode::Owned;
        }
        let src = emit_c_bridge_source(&zir, &rc, &arena, &manifest, Some(&intr)).expect("bridge");
        assert!(src.contains("pfx__impl_pfx_f_void") && src.contains("pfx_f_void_result_badInput"));
        assert!(src.contains("res.arena_root = zed_arena_ptr;") && src.contains("(void)opts;"));
        assert_eq!(
            find_export_func_id(&zir, "f_void", Some(&intr)),
            Some(fids[0])
        );
        assert_eq!(
            find_export_func_id(&zir, "f_bool", Some(&intr)),
            Some(fids[1])
        );
        manifest.functions[0].spec.zed_name = "no_such_fn".into();
        assert!(emit_c_bridge_source(&zir, &rc, &arena, &manifest, Some(&intr)).is_err());
    }
}
