//! Deep Pre-`v0.0.1` Audit regression, 4-way `< 1 MB` stripped AOT ELF parity, and pinned
//! hardware-PMU `1x -> 8x` scaling suite for `zed/selfhost/zedc/**`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared zedc staging and 4-way ELF helpers")]
#[path = "r8_selfhost_port_zedc/helpers.rs"]
mod zedc_helpers;

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, kernel_to_word, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type AuditRes = Result<(), Box<dyn Error>>;
const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const SECURITY_GLUE: &str = r#"//! Security and soundness audit probes for `zed/selfhost/zedc/**`.
import zedc.abi_and_proof.bindings.{is_valid_c11_ident};
import zedc.abi_and_proof.c_export.{c_arena_array, c_arena_prim, c_type_arena_new, c_type_spelling};
import zedc.abi_and_proof.c_spec.{build_export_spec_checked_from_source};
import zedc.core.text.{str_contains};
import zedc.lsp_commands.{lsp_handle_message, lsp_server_new};
import zedc.lsp_json_parse.{parse_json};
import zedc.lsp_workspace.{is_path_within_allowed_roots};
import zedc.mcp_patch_rpc.{confine_mcp_virtual_path};

/// Verifies RFC-8259 JSON rejection of control bytes, unpaired surrogates, and trailing tokens.
probe_json_security() -> int {
  bad_ctrl = match parse_json("\"a\nb\"") { #err(_) -> 1, #ok(_) -> 0 };
  bad_hi = match parse_json("\"\\uD800\"") { #err(_) -> 1, #ok(_) -> 0 };
  bad_lo = match parse_json("\"\\uDC00\"") { #err(_) -> 1, #ok(_) -> 0 };
  bad_trail = match parse_json("{\"a\":1} 2") { #err(_) -> 1, #ok(_) -> 0 };
  ok_surr = match parse_json("\"\\uD83D\\uDE00\"") { #ok(_) -> 1, #err(_) -> 0 };
  bad_ctrl + bad_hi + bad_lo + bad_trail + ok_surr
}

/// Verifies MCP path confinement blocks `..`, backslash traversal, and NUL bytes.
probe_mcp_path_security() -> int {
  ok_in = match confine_mcp_virtual_path("/ws", "src/app.zed") { #ok(_) -> 1, #err(_) -> 0 };
  bad_dotdot = match confine_mcp_virtual_path("/ws", "../etc/passwd") { #err(_) -> 1, #ok(_) -> 0 };
  bad_bslash = match confine_mcp_virtual_path("/ws", "a\\..\\..\\secret.zed") { #err(_) -> 1, #ok(_) -> 0 };
  bad_nul = match confine_mcp_virtual_path("/ws", "ok\u{0000}.zed") { #err(_) -> 1, #ok(_) -> 0 };
  ok_in + bad_dotdot + bad_bslash + bad_nul
}

/// Verifies LSP workspace root containment handles trailing `/`, root `/`, and blocks `..` / `target`.
probe_lsp_workspace_security() -> int {
  ok_slash = if is_path_within_allowed_roots("/ws/a.zed", ["/ws/"]) then 1 else 0;
  ok_root = if is_path_within_allowed_roots("/a.zed", ["/"]) then 1 else 0;
  bad_trav = if !is_path_within_allowed_roots("/ws/../etc/passwd", ["/ws"]) then 1 else 0;
  bad_skip = if !is_path_within_allowed_roots("/ws/target/a.zed", ["/ws"]) then 1 else 0;
  ok_slash + ok_root + bad_trav + bad_skip
}

/// Verifies LSP `initialize` emits `diagnosticProvider` in parity with Rust `zedc`.
probe_lsp_init_parity() -> int {
  srv = lsp_server_new(110, #dotAssign);
  (_, resp) = lsp_handle_message(srv, "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}");
  match resp {
    #none -> 0,
    s -> if str_contains(s, "\"diagnosticProvider\":{\"interFileDependencies\":true,\"workspaceDiagnostics\":false}") {
      1
    } else { 0 },
  }
}

/// Verifies C11 identifier injection is rejected fail-closed by `build_export_spec_checked_from_source`.
probe_c11_injection_guard() -> int {
  ok_id = if is_valid_c11_ident("safe_fn_1") then 1 else 0;
  bad_id1 = if !is_valid_c11_ident("1bad") then 1 else 0;
  bad_id2 = if !is_valid_c11_ident("foo(); /* inject */") then 1 else 0;
  evil_src = "@export(\"c\", name: \"foo(); /* evil */\")\nf(x: i32) -> i32 = x;\n";
  evil_rej = match build_export_spec_checked_from_source(evil_src, "p", #dotAssign, #sysvAmd64, #c11, true) {
    #err(_) -> 1,
    #ok(_) -> 0,
  };
  good_src = "@export(\"c\", name: \"my_safe_fn\")\nf(x: i32) -> i32 = x;\n";
  good_ok = match build_export_spec_checked_from_source(good_src, "p", #dotAssign, #sysvAmd64, #c11, true) {
    #ok(_) -> 1,
    #err(_) -> 0,
  };
  (a0, t0) = c_arena_prim(c_type_arena_new(), #cI32);
  (a1, t1) = c_arena_array(a0, t0, 4);
  (a2, t2) = c_arena_array(a1, t1, 8);
  arr_ok = if c_type_spelling(a2, t2) == "int32_t[8][4]" then 1 else 0;
  ok_id + bad_id1 + bad_id2 + evil_rej + good_ok + arr_ok
}

/// Entry point.
main() -> int = 1;
"#;

const PMU_SCALING_GLUE: &str = r#"//! Pre-compiled linear and `O(1)` scaling probes for audited `zed/selfhost/zedc/` modules.
import zedc.abi_and_proof.bindings.{is_valid_c11_ident};
import zedc.abi_and_proof.egraph_cert_codec.{encode_hex_bytes};
import zedc.commands.{default_stack_limit, validate_wasm_host_flags};
import zedc.lsp_json_parse.{parse_json};
import zedc.lsp_workspace.{extract_import_module_paths, path_to_file_uri};

/// Measured linear `parse_json` workload (exercises scalar `JTOK_*` zero-alloc dispatch).
probe_json_parse(src: Utf8String) -> int = match parse_json(src) {
  #ok(doc) -> doc.arena.nodes.len,
  #err(_) -> -1,
};

/// Measured linear `extract_import_module_paths` workload (`bytes_text` + `join_balanced` + `Set`).
probe_extract_imports(src: Utf8String) -> int = extract_import_module_paths(src).len;

/// Measured linear `path_to_file_uri` workload (`bytes_text` + `join_balanced`).
probe_path_to_uri(path: Utf8String) -> int = path_to_file_uri(path).byte_len;

/// Measured linear `encode_hex_bytes` workload (scalar constants + `join_balanced`).
probe_hex_encode(bs: [int]) -> int = encode_hex_bytes(bs).byte_len;

/// Measured `O(1)` zero-allocation (`0 -> 0 B`) C11 identifier & CLI flag validation probe.
probe_o1_zero(bad_sym: Utf8String, n: int) -> int {
  rej = if !is_valid_c11_ident(bad_sym) then 1 else 0;
  wf = match validate_wasm_host_flags(false, false, n mod 2 == 0, false) { #ok -> 1, #err(_) -> 0 };
  rej + wf + default_stack_limit()
}

/// Entry point.
main() -> int = 1;
"#;

struct BenchCone {
    interner: Interner,
    jit: JitModule,
    rt: RtContext,
}

impl BenchCone {
    fn compile(
        tag: &str,
        entry_path: &std::path::Path,
        pkg_cfg: &PackageConfig,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        let ld = load_workspace_from_file(entry_path, pkg_cfg)?;
        if ld.has_errors() {
            let msg = render_diagnostics(ld.diagnostics.as_slice(), &ld.sources, DiagFormat::Plain);
            return Err(format!("{tag}: {msg}").into());
        }
        let linked = link_workspace_to_source(&ld);
        let mut int = Interner::new();
        let atoms = AtomTable::from_interner(&mut int);
        let (p, r, t) =
            check_module_source_with_config(FileId(0), &linked, &mut int, CheckConfig::DOT_ASSIGN);
        assert!(
            p.errors.is_empty() && r.errors.is_empty(),
            "{tag}: parse/res err"
        );
        if t.diags.error_count() > 0 || t.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "{tag}: {}",
                render_diagnostics(t.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let is_root =
            |d: &zed_resolve::DefInfo| d.is_top && entries.contains(&int.resolve_or_empty(d.name));
        let roots: Vec<_> = r
            .defs
            .iter_enumerated()
            .filter_map(|(i, d)| is_root(d).then_some(i))
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let elab = elaborate_unit_checked_with_roots(
            &p.arena,
            &p.top_decls,
            &r,
            &t,
            &[],
            &ElabReachRoots::Explicit(roots),
            &int,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &int)?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            interner: int,
            jit,
            rt: RtContext::default(),
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn alloc_str(&mut self, s: &str) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(kernel_to_word(&mut self.rt, &Value::Str(s.to_owned()))?)
    }

    fn alloc_int_array(&mut self, xs: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
        let words: Vec<OwnedWord> = xs.iter().map(|&x| OwnedWord::int(x)).collect();
        let refs: Vec<&OwnedWord> = words.iter().collect();
        let arr = self.rt.heap.alloc_array_owned(&refs)?;
        for w in words {
            self.rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        Ok(arr)
    }

    fn call_int(&mut self, name: &str, args: &[&OwnedWord]) -> Result<i64, Box<dyn Error>> {
        let sym = self.sym(name)?;
        let out = self.jit.call_by_name_owned(sym, &mut self.rt, args)?;
        let iv = out
            .as_ref(&self.rt.heap)
            .ok()
            .and_then(|r| r.as_int())
            .ok_or("expected int")?;
        self.rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        Ok(iv)
    }

    fn measure(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        args: [&[&OwnedWord]; 2],
    ) -> Result<ScalingReport, Box<dyn Error>> {
        let sym = self.sym(f)?;
        let reps = if cfg!(debug_assertions) { 3 } else { 5 };
        let pick = |k| if k == n { args[0] } else { args[1] };
        let rep = check_scaling(lbl, n, reps, pick, |a| {
            let v = self
                .jit
                .call_by_name_owned(sym, &mut self.rt, a)
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&self.rt.heap).ok().and_then(|r| r.as_int());
                    let _ = self.rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            assert!(v > 0, "{f} returned {v}");
            black_box(v)
        })?;
        eprintln!(
            "[r10_zedc_audit_pmu] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
            rep.name,
            rep.metric,
            rep.work_ratio,
            rep.work_small,
            rep.work_large,
            rep.bytes_ratio,
            rep.bytes_small,
            rep.bytes_large,
        );
        assert!(
            rep.work_ratio < HARD_CAP,
            "{lbl} work {:.2}x >= {HARD_CAP}x",
            rep.work_ratio
        );
        Ok(rep)
    }

    fn linear1(&mut self, lbl: &str, f: &str, n: usize, p: (&OwnedWord, &OwnedWord)) -> AuditRes {
        let rep = self.measure(lbl, f, n, [&[p.0], &[p.1]])?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            rep.work_ratio <= PREFERRED,
            "{lbl} work {:.2}x > {PREFERRED}x",
            rep.work_ratio
        );
        if let Some(b) = rep.bytes_ratio {
            assert!(b <= PREFERRED, "{lbl} bytes {b:.2}x > {PREFERRED}x");
        }
        Ok(())
    }

    fn finish(mut self, owned: Vec<OwnedWord>) -> AuditRes {
        for w in owned {
            self.rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(self.rt.heap.live_objects(), 0, "Perceus RC leak");
        Ok(())
    }
}

#[test]
fn audit_security_and_soundness_regressions() -> AuditRes {
    let ws = zedc_helpers::StagedWorkspace::new("r10_zedc_audit_sec")?;
    let entry = ws.write_entry("audit_sec.zed", SECURITY_GLUE)?;
    let mut cone = BenchCone::compile(
        "r10_zedc_audit_sec",
        &entry,
        &zedc_helpers::dot_pkg_config(),
        &[
            "probe_json_security",
            "probe_mcp_path_security",
            "probe_lsp_workspace_security",
            "probe_lsp_init_parity",
            "probe_c11_injection_guard",
        ],
    )?;
    assert_eq!(cone.call_int("probe_json_security", &[])?, 5);
    assert_eq!(cone.call_int("probe_mcp_path_security", &[])?, 4);
    assert_eq!(cone.call_int("probe_lsp_workspace_security", &[])?, 4);
    assert_eq!(cone.call_int("probe_lsp_init_parity", &[])?, 1);
    assert_eq!(cone.call_int("probe_c11_injection_guard", &[])?, 6);
    cone.finish(Vec::new())
}

#[test]
fn audit_four_way_parity_and_stripped_aot_elf_under_1mb() -> AuditRes {
    let entry = r#"//! 4-way differential parity entry exercising audited `zed/selfhost/zedc/` leaf modules.
import diag.text_util.{diag_int_dec};
import zedc.abi_and_proof.bindings.{is_valid_c11_ident};
import zedc.abi_and_proof.c_export.{c_arena_array, c_arena_prim, c_type_arena_new, c_type_spelling};
import zedc.abi_and_proof.egraph_cert_codec.{encode_hex_bytes};
import zedc.lsp_json_parse.{parse_json};

/// Exercises JSON parsing, C11 identifier validation, C array spelling, and hex encoding.
main() -> Utf8String {
  j_ok = match parse_json("{\"k\":[1,2,3],\"ok\":true}") { #ok(d) -> d.arena.nodes.len, #err(_) -> 0 };
  j_bad = match parse_json("\"\\uD800\"") { #err(_) -> 1, #ok(_) -> 0 };
  c_ok = if is_valid_c11_ident("good_sym") && !is_valid_c11_ident("bad();") then 1 else 0;
  (a0, t0) = c_arena_prim(c_type_arena_new(), #cU32);
  (a1, t1) = c_arena_array(a0, t0, 16);
  sp_ok = if c_type_spelling(a1, t1) == "uint32_t[16]" then 1 else 0;
  hx_ok = if encode_hex_bytes([10, 255]) == "0aff" then 1 else 0;
  diag_int_dec(j_ok) ++ "|" ++ diag_int_dec(j_bad) ++ "|" ++ diag_int_dec(c_ok)
    ++ "|" ++ diag_int_dec(sp_ok) ++ "|" ++ diag_int_dec(hx_ok)
}
"#;
    zedc_helpers::assert_4way_and_elf("r10_selfhost_zedc_audit_4way", entry, "\"6|1|1|1|1\"")
}

#[test]
fn audit_pmu_scaling_linear_o1_and_negative_controls() -> AuditRes {
    let ws = zedc_helpers::StagedWorkspace::new("r10_zedc_audit_pmu")?;
    let entry = ws.write_entry("audit_pmu.zed", PMU_SCALING_GLUE)?;
    let mut cone = BenchCone::compile(
        "r10_zedc_audit_pmu",
        &entry,
        &zedc_helpers::dot_pkg_config(),
        &[
            "probe_json_parse",
            "probe_extract_imports",
            "probe_path_to_uri",
            "probe_hex_encode",
            "probe_o1_zero",
        ],
    )?;

    let mk_json = |n: usize| {
        let mut s = String::from("[");
        for i in 0..n {
            if i > 0 {
                s.push(',');
            }
            s.push_str(&format!("{{\"id\":{i},\"name\":\"item_{i}\"}}"));
        }
        s.push(']');
        s
    };
    let (js, jl) = (
        cone.alloc_str(&mk_json(64))?,
        cone.alloc_str(&mk_json(512))?,
    );
    cone.linear1("zedc_audit_parse_json", "probe_json_parse", 64, (&js, &jl))?;

    let mk_imps = |n: usize| {
        (0..n)
            .map(|i| format!("import pkg_{i}.mod_{i}.{{sym_{i}}};\n"))
            .collect::<String>()
    };
    let (is_w, il_w) = (
        cone.alloc_str(&mk_imps(64))?,
        cone.alloc_str(&mk_imps(512))?,
    );
    cone.linear1(
        "zedc_audit_extract_imports",
        "probe_extract_imports",
        64,
        (&is_w, &il_w),
    )?;

    let (ps, pl) = (
        cone.alloc_str(&"/dir a#1".repeat(16))?,
        cone.alloc_str(&"/dir a#1".repeat(128))?,
    );
    cone.linear1(
        "zedc_audit_path_to_uri",
        "probe_path_to_uri",
        16,
        (&ps, &pl),
    )?;

    let mk_b = |n: usize| -> Vec<i64> { (0..n).map(|i| ((i * 37 + 11) % 256) as i64).collect() };
    let (bs, bl) = (
        cone.alloc_int_array(&mk_b(64))?,
        cone.alloc_int_array(&mk_b(512))?,
    );
    cone.linear1("zedc_audit_encode_hex", "probe_hex_encode", 64, (&bs, &bl))?;

    let sym = cone.alloc_str("1invalid_c11_ident")?;
    let (o1_a, o1_b) = (OwnedWord::int(64), OwnedWord::int(512));
    let rep_z = cone.measure(
        "zedc_audit_o1_c11_ident_zero_alloc",
        "probe_o1_zero",
        64,
        [&[&sym, &o1_a][..], &[&sym, &o1_b][..]],
    )?;
    rep_z.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_z.assert_bytes(BytesExpectation::ExpectZero)?;
    cone.finish(vec![js, jl, is_w, il_w, ps, pl, bs, bl, sym, o1_a, o1_b])?;

    let quad = check_scaling(
        "r10_zedc_audit_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r10_zedc_audit_neg_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling_fresh(
        "r10_zedc_audit_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| black_box(v.iter().fold(0_i64, |acc, &x| acc.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
