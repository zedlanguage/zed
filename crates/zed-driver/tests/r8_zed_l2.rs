//! End-to-end verification suite for self-hosted Layer-2 compiler modules
//! (`R8-01/zed-l2`: `zed/compiler/{types,resolve,check}.zed`).
//!
//! Verifies:
//! 1. All 3 self-hosted `.zed` modules parse with zero errors, format to a
//!    fixed point, resolve cleanly, and pass `zed-check` under default uniform
//!    4-form block rules.
//! 2. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//!    == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`,
//!    `max_check_executions <= 1`) executing real self-hosted semantic
//!    subtyping/emptiness/records/mu-types, import-cycle rejection, transitive
//!    grant refusal, UFCS/overload resolution, occurrence & preimage narrowing,
//!    4-form block checking, failure-atom bubbling/exhaustiveness, and
//!    AST-to-ZIR elaboration + evaluation.
//! 3. Genuine multi-unit workspace linking across all 3 modules (`types.zed`,
//!    `resolve.zed`, `check.zed`, `main.zed`) via JIT and stripped AOT ELF.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, build_workspace_aot, compile_source, compile_workspace_file, format_source,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_workspace_jit,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn compiler_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/compiler")
}

fn read_l2_module(name: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(compiler_dir().join(name))?)
}

fn link_l2_source(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let pkg = TempWorkspace::new(tag)?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    let entry = pkg.write("entry.zed", src)?;
    let ws = load_workspace_from_file(&entry, &PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "workspace load errors on `{tag}`:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let linked = link_l2_source(tag, src)?;
    let rep = verify_differential(tag, &linked, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(
        rep.aot_canonical, want_canon,
        "4-way canonical mismatch on `{tag}`"
    );
    assert!(
        rep.max_check_executions <= 1,
        "duplicate check execution on `{tag}`: {}",
        rep.max_check_executions
    );
    eprintln!(
        "[r8_zed_l2] `{tag}` 4-way OK: aot={} bytes, max_check_exec={}",
        rep.aot_size_bytes, rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    Ok(())
}

struct TempWorkspace(PathBuf);

impl TempWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r8-l2-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, rel: &str, content: &str) -> Result<PathBuf, Box<dyn Error>> {
        let full = self.0.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&full, content)?;
        Ok(full)
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.0.join(rel)
    }
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn r8_zed_l2_all_three_modules_parse_format_resolve_and_check_clean() -> TestRes {
    let modules = ["types.zed", "resolve.zed", "check.zed"];
    for (idx, name) in modules.iter().enumerate() {
        let src = read_l2_module(name)?;
        assert!(!src.trim().is_empty(), "{name} must not be empty");

        let fmt1 = format_source(name, &src)?;
        let fmt2 = format_source(name, &fmt1.formatted)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not fixed-point on {name}"
        );

        let mod_path = compiler_dir().join(name);
        let ws_chk = compile_workspace_file(&mod_path, PackageConfig::default())?;
        assert!(
            !ws_chk.has_errors(),
            "workspace check errors in {name} (idx={idx}):\n{}",
            ws_chk.render_diagnostics(DiagFormat::Plain)
        );

        let with_main = link_l2_source(name, &format!("{src}\nmain() -> int = 1;\n"))?;
        let compiled = compile_source(name, &with_main, CompileConfig::default())?;
        assert!(
            !compiled.has_errors(),
            "compile_source errors in {name}:\n{}",
            compiled.render_diagnostics(DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn r8_zed_l2_types_semantic_subtyping_emptiness_records_and_mu_4way() -> TestRes {
    let types_src = read_l2_module("types.zed")?;
    let harness = format!(
        r#"{types_src}

main() -> [int] = {{
    local a0 = arena_new();
    local ri = mk_prim(a0, carrier_int());
    local rb = mk_prim(ri.arena, carrier_bool());
    local rs = mk_prim(rb.arena, carrier_str());
    local t_int = ri.id;
    local t_bool = rb.id;
    local t_str = rs.id;

    // 1. Hash-consing identity & disjoint carrier mask pruning
    local u1 = mk_union(rs.arena, t_int, t_bool);
    local len_before = arena_len(u1.arena);
    local u2 = mk_union(u1.arena, t_bool, t_int);
    local len_after = arena_len(u2.arena);
    local hash_cons_ok = if u1.id == u2.id && len_before == len_after {{ 1 }} else {{ 0 }};

    local inter_disjoint = mk_inter(u2.arena, t_int, t_bool);
    local disjoint_ok = if inter_disjoint.id == ty_id_never() {{ 1 }} else {{ 0 }};
    local all18 = carrier_unit() + carrier_bool() + carrier_int() + carrier_rat()
        + carrier_f16() + carrier_bf16() + carrier_f32() + carrier_f64()
        + carrier_str() + carrier_bytes() + carrier_tuple() + carrier_struct()
        + carrier_array() + carrier_map() + carrier_set() + carrier_fn()
        + carrier_atom() + carrier_range();
    local carrier18_ok = if all18 == carrier_all() {{ 1 }} else {{ 0 }};

    // 2. Exact interval union / complement / emptiness
    local r0_10 = mk_int_range(inter_disjoint.arena, 0, 10);
    local r0_5 = mk_int_range(r0_10.arena, 0, 5);
    local r6_10 = mk_int_range(r0_5.arena, 6, 10);
    local r0_4 = mk_int_range(r6_10.arena, 0, 4);
    local r_union = mk_union(r0_4.arena, r0_5.id, r6_10.id);
    local range_equiv_ok = if ty_is_equiv(r_union.arena, r0_10.id, r_union.id) {{ 1 }} else {{ 0 }};

    local d1 = mk_diff(r_union.arena, r0_10.id, r0_5.id);
    local d2 = mk_diff(d1.arena, d1.id, r6_10.id);
    local covered_empty_ok = if ty_is_empty(d2.arena, d2.id) {{ 1 }} else {{ 0 }};

    local g1 = mk_diff(d2.arena, r0_10.id, r0_4.id);
    local g2 = mk_diff(g1.arena, g1.id, r6_10.id);
    // Element `5` survives in (0..10) & !(0..4) & !(6..10)
    local gap_nonempty_ok = if !ty_is_empty(g2.arena, g2.id) {{ 1 }} else {{ 0 }};

    // 3. Atom set-theoretic subtyping
    local at1 = mk_atom(g2.arena, 101);
    local at2 = mk_atom(at1.arena, 102);
    local at_u = mk_union(at2.arena, at1.id, at2.id);
    local atom_sub_ok = if ty_is_subtype(at_u.arena, at1.id, at_u.id)
        && !ty_is_subtype(at_u.arena, at_u.id, at1.id)
        && !ty_is_subtype(at_u.arena, at1.id, at2.id)
    {{ 1 }} else {{ 0 }};

    // 4. Structural record width & depth subtyping (open vs closed)
    local rec_wide = mk_record(
        at_u.arena,
        [RecField(name: 2, ty: t_bool), RecField(name: 1, ty: r0_5.id)],
        false,
    );
    local rec_narrow = mk_record(
        rec_wide.arena,
        [RecField(name: 1, ty: t_int)],
        false,
    );
    local rec_closed_wide = mk_record(
        rec_narrow.arena,
        [RecField(name: 1, ty: r0_5.id), RecField(name: 2, ty: t_bool)],
        true,
    );
    local rec_closed_narrow = mk_record(
        rec_closed_wide.arena,
        [RecField(name: 1, ty: t_int)],
        true,
    );
    local rec_sub_ok = if ty_is_subtype(rec_closed_narrow.arena, rec_wide.id, rec_narrow.id)
        && !ty_is_subtype(rec_closed_narrow.arena, rec_narrow.id, rec_wide.id)
        && !ty_is_subtype(rec_closed_narrow.arena, rec_closed_wide.id, rec_closed_narrow.id)
        && !ty_is_subtype(rec_closed_narrow.arena, t_int, r0_10.id)
    {{ 1 }} else {{ 0 }};

    // Structural record distributivity: {{ f1: int | bool }} <= {{ f1: int }} | {{ f1: bool }}
    local rec_u_field = mk_record(rec_closed_narrow.arena, [RecField(name: 1, ty: u1.id)], false);
    local rec_f_bool = mk_record(rec_u_field.arena, [RecField(name: 1, ty: t_bool)], false);
    local rec_union = mk_union(rec_f_bool.arena, rec_narrow.id, rec_f_bool.id);
    local rec_distrib_ok = if ty_is_subtype(rec_union.arena, rec_u_field.id, rec_union.id) {{ 1 }} else {{ 0 }};

    // 5. Covariant arrays & exact FCB overloaded arrow subtyping (P0-1)
    local arr_sub = mk_array(rec_union.arena, r0_5.id);
    local arr_sup = mk_array(arr_sub.arena, t_int);
    local arr_ok = if ty_is_subtype(arr_sup.arena, arr_sub.id, arr_sup.id)
        && !ty_is_subtype(arr_sup.arena, arr_sup.id, arr_sub.id)
    {{ 1 }} else {{ 0 }};

    local fn_sub = mk_fn(arr_sup.arena, u1.id, r0_5.id);
    local fn_sup = mk_fn(fn_sub.arena, t_int, t_int);
    local fn_bb = mk_fn(fn_sup.arena, t_bool, t_bool);
    local fn_ov = mk_inter(fn_bb.arena, fn_sup.id, fn_bb.id);
    local fn_int_str = mk_fn(fn_ov.arena, t_int, t_str);
    local fn_int_bool = mk_fn(fn_int_str.arena, t_int, t_bool);
    local fn_u_u = mk_fn(fn_int_bool.arena, u1.id, u1.id);
    local fn_any_int = mk_fn(fn_u_u.arena, ty_id_any(), t_int);
    local fn_never_str = mk_fn(fn_any_int.arena, ty_id_never(), t_str);
    local fn_ok = if ty_is_subtype(fn_never_str.arena, fn_sub.id, fn_sup.id)
        && !ty_is_subtype(fn_never_str.arena, fn_sup.id, fn_sub.id)
        && ty_is_subtype(fn_never_str.arena, fn_ov.id, fn_sup.id)
        && !ty_is_subtype(fn_never_str.arena, fn_ov.id, fn_int_str.id)
        && !ty_is_subtype(fn_never_str.arena, fn_ov.id, fn_int_bool.id)
        && ty_is_subtype(fn_never_str.arena, fn_ov.id, fn_u_u.id)
        && ty_is_subtype(fn_never_str.arena, fn_any_int.id, fn_never_str.id)
    {{ 1 }} else {{ 0 }};

    // 6. Unbounded int ranges, mk_prim canonicalization, 16-variant union & 5-level record (P0-2)
    local huge_r = mk_int_range(fn_never_str.arena, 5000000000000000000, 6000000000000000000);
    local wide_r = mk_int_range(huge_r.arena, -4000000000000000000, 4000000000000000000);
    local p_mask_any = mk_prim(wide_r.arena, carrier_all() + 1048576);
    local p_mask_never = mk_prim(p_mask_any.arena, 1048576);
    local int_unbounded_ok = if !ty_is_empty(p_mask_never.arena, huge_r.id)
        && !ty_is_subtype(p_mask_never.arena, t_int, wide_r.id)
        && p_mask_any.id == ty_id_any()
        && p_mask_never.id == ty_id_never()
    {{ 1 }} else {{ 0 }};

    local u16_sim = loop k {{
        while k < 16;
        initial ar = p_mask_never.arena;
        initial acc = ty_id_never();
        initial first = ty_id_never();
        local ak = mk_atom(ar, 500 + k);
        local uk = mk_union(ak.arena, acc, ak.id);
        ar' = uk.arena;
        acc' = uk.id;
        first' = if k == 0 {{ ak.id }} else {{ first }};
    }};
    local deep_rec = loop k {{
        while k < 5;
        initial ar = u16_sim.ar;
        initial sub_r = r0_5.id;
        initial sup_r = t_int;
        local r1 = mk_record(ar, [RecField(name: 20 + k, ty: sub_r)], false);
        local r2 = mk_record(r1.arena, [RecField(name: 20 + k, ty: sup_r)], false);
        ar' = r2.arena;
        sub_r' = r1.id;
        sup_r' = r2.id;
    }};
    local deep_ok = if ty_is_subtype(deep_rec.ar, u16_sim.first, u16_sim.acc)
        && ty_is_subtype(deep_rec.ar, deep_rec.sub_r, deep_rec.sup_r)
        && !ty_is_subtype(deep_rec.ar, deep_rec.sup_r, deep_rec.sub_r)
    {{ 1 }} else {{ 0 }};

    // 7. Contractive & co-inductive mu-types (mu L. #nil | {{ h: T, t: L }}) vs non-contractive
    local mv = mk_mu_var(deep_rec.ar, 1);
    local mv2 = mk_mu_var(mv.arena, 2);
    local mv3 = mk_mu_var(mv2.arena, 3);
    local nil_a = mk_atom(mv3.arena, 999);
    local cons_int = mk_record(
        nil_a.arena,
        [RecField(name: 10, ty: t_int), RecField(name: 11, ty: mv.id)],
        false,
    );
    local cons_rng = mk_record(
        cons_int.arena,
        [RecField(name: 10, ty: r0_5.id), RecField(name: 11, ty: mv2.id)],
        false,
    );
    local cons_int3 = mk_record(
        cons_rng.arena,
        [RecField(name: 10, ty: t_int), RecField(name: 11, ty: mv3.id)],
        false,
    );
    local list_int_body = mk_union(cons_int3.arena, nil_a.id, cons_int.id);
    local list_rng_body = mk_union(list_int_body.arena, nil_a.id, cons_rng.id);
    local list_int3_body = mk_union(list_rng_body.arena, nil_a.id, cons_int3.id);
    local bad_body = mk_union(list_int3_body.arena, mv.id, t_int);
    local bad_mu_refused = match mk_mu(bad_body.arena, 1, bad_body.id) {{
        #nonContractiveMu -> 1,
        _ -> 0,
    }};
    local good_mu_ok = match mk_mu(bad_body.arena, 1, list_int_body.id) {{
        #nonContractiveMu -> 0,
        r_int -> match mk_mu(r_int.arena, 2, list_rng_body.id) {{
            #nonContractiveMu -> 0,
            r_rng -> match mk_mu(r_rng.arena, 3, list_int3_body.id) {{
                #nonContractiveMu -> 0,
                r_int3 -> {{
                    local one_elem = mk_record(
                        r_int3.arena,
                        [RecField(name: 10, ty: r0_5.id), RecField(name: 11, ty: nil_a.id)],
                        false,
                    );
                    if !ty_is_empty(one_elem.arena, r_int.id)
                        && ty_is_subtype(one_elem.arena, one_elem.id, r_int.id)
                        && !ty_is_subtype(one_elem.arena, t_str, r_int.id)
                        && ty_is_subtype(one_elem.arena, r_rng.id, r_int.id)
                        && !ty_is_subtype(one_elem.arena, r_int.id, r_rng.id)
                        && ty_is_equiv(one_elem.arena, r_int.id, r_int3.id)
                    {{ 1 }} else {{ 0 }}
                }},
            }},
        }},
    }};

    [
        hash_cons_ok,
        disjoint_ok,
        carrier18_ok,
        range_equiv_ok,
        covered_empty_ok,
        gap_nonempty_ok,
        atom_sub_ok,
        rec_sub_ok,
        rec_distrib_ok,
        arr_ok,
        fn_ok,
        int_unbounded_ok,
        deep_ok,
        bad_mu_refused,
        good_mu_ok,
    ]
}};
"#
    );
    assert_4way(
        "r8_zed_l2_types_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

#[test]
fn r8_zed_l2_resolve_scopes_imports_cycles_grants_and_ufcs_4way() -> TestRes {
    let resolve_src = read_l2_module("resolve.zed")?;
    let harness = format!(
        r#"{resolve_src}

main() -> [int] = {{
    // 1. Lexical scope shadowing & O(1) undo-trail restore
    local e0 = lex_bind(lex_enter_scope(lex_new()), 10, 100);
    local e1 = lex_bind(lex_bind(lex_enter_scope(e0), 10, 200), 20, 300);
    local inner_10 = match lex_lookup(e1, 10) {{ #unbound -> -1, v -> v }};
    local inner_20 = match lex_lookup(e1, 20) {{ #unbound -> -1, v -> v }};
    local e2 = lex_pop_scope(e1);
    local outer_10 = match lex_lookup(e2, 10) {{ #unbound -> -1, v -> v }};
    local popped_20 = match lex_lookup(e2, 20) {{ #unbound -> 1, _ -> 0 }};
    local scope_ok = if inner_10 == 200 && inner_20 == 300 && outer_10 == 100 && popped_20 == 1 {{ 1 }} else {{ 0 }};

    // 2. Unit import table: public vs private `local` export refusal
    local t0 = unit_define_export(unit_table_new(), 1, 50, 500, true, 1);
    local t1 = unit_define_export(t0, 1, 51, 501, false, 1);
    local pub_ok = match import_into_scope(e2, t1, 1, [50]) {{
        #importOk(e_imp) -> match lex_lookup(e_imp, 50) {{ #unbound -> 0, v -> if v == 500 {{ 1 }} else {{ 0 }} }},
        #importFailed(_) -> 0,
    }};
    local priv_refused = match import_into_scope(e2, t1, 1, [51]) {{
        #importFailed(err) -> if err[0] == 51 && err[1] == 3 {{ 1 }} else {{ 0 }},
        #importOk(_) -> 0,
    }};
    local miss_refused = match import_into_scope(e2, t1, 1, [99]) {{
        #importFailed(err) -> if err[0] == 99 && err[1] == 2 {{ 1 }} else {{ 0 }},
        #importOk(_) -> 0,
    }};

    // 3. Acyclic diamond DAG accepted; 3-cycle & self-loop rejected
    local dag_ok = match detect_import_cycles(4, [(0, 1), (0, 2), (1, 3), (2, 3)]) {{
        #acyclic(ord) -> if ord.len == 4 {{ 1 }} else {{ 0 }},
        #importCycle(_) -> 0,
    }};
    local cyc3_refused = match detect_import_cycles(4, [(0, 1), (1, 2), (2, 0), (2, 3)]) {{
        #importCycle(nodes) -> if nodes.len == 3 {{ 1 }} else {{ 0 }},
        #acyclic(_) -> 0,
    }};
    local self_cyc_refused = match detect_import_cycles(2, [(0, 1), (1, 1)]) {{
        #importCycle(nodes) -> if nodes.len == 1 && (nodes[0] else #outOfBounds -> -1) == 1 {{ 1 }} else {{ 0 }},
        #acyclic(_) -> 0,
    }};
    // Exact Tarjan SCC excludes bridge node `2` in `0 <-> 1 -> 2 -> 3 <-> 4` (P0-3).
    local bridge_cyc_ok = match detect_import_cycles(5, [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 3)]) {{
        #importCycle(nodes) ->
            if nodes.len == 4
                && (nodes[0] else #outOfBounds -> -1) == 0
                && (nodes[1] else #outOfBounds -> -1) == 1
                && (nodes[2] else #outOfBounds -> -1) == 3
                && (nodes[3] else #outOfBounds -> -1) == 4
            {{ 1 }} else {{ 0 }},
        #acyclic(_) -> 0,
    }};

    // 4. Transitive capability grant checking (`0 -> 1 -> 2`) + fail-closed validation (P0-3)
    local g_edges = [(0, 1), (1, 2)];
    local g_direct = [0, cap_clock(), bitOr(cap_fs(), cap_net())];
    local all_needed = bitOr(cap_clock(), bitOr(cap_fs(), cap_net()));
    local g_ok_grants = [all_needed, all_needed, bitOr(cap_fs(), cap_net())];
    local g_bad_grants = [bitOr(cap_clock(), cap_fs()), all_needed, bitOr(cap_fs(), cap_net())];
    local grants_pass = match check_grants(3, g_edges, g_direct, g_ok_grants) {{
        #grantsOk(reqs) -> if (reqs[0] else #outOfBounds -> 0) == all_needed {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local grants_refused = match check_grants(3, g_edges, g_direct, g_bad_grants) {{
        #grantsRefused(vs) -> {{
            local v0 = vs[0] else #outOfBounds -> GrantViolation(unit_id: -1, required_mask: 0, granted_mask: 0, missing_mask: 0);
            if vs.len == 1 && v0.unit_id == 0 && v0.missing_mask == cap_net() {{ 1 }} else {{ 0 }}
        }},
        _ -> 0,
    }};
    local grants_fail_closed = match check_grants(3, g_edges, [0, 0], g_ok_grants) {{
        #grantInvalidInput -> match check_grants(1, [], [128], [128]) {{
            #grantInvalidInput -> 1,
            _ -> 0,
        }},
        _ -> 0,
    }};

    // 5. UFCS & disjoint overload resolution
    local ov0 = overload_add(overload_new(), 7, 701, [4], true);
    local ov1 = overload_add(ov0, 7, 702, [256], true);
    local ov2 = overload_add(ov1, 7, 703, [4, 4], true);
    local ov_amb = overload_add(ov2, 8, 801, [6], true);
    local ov3 = overload_add(ov_amb, 8, 802, [4], true);
    local ov4 = overload_add(ov3, 9, 901, [4, 4], false);
    local dir_ok = match resolve_direct_call(ov4, 7, [256]) {{
        #resolved(id) -> if id == 702 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local ufcs_ok = match resolve_ufcs_call(ov4, 7, 4, [4]) {{
        #resolved(id) -> if id == 703 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local ufcs_refused_nonufcs = match resolve_ufcs_call(ov4, 9, 4, [4]) {{
        #noMatch -> match resolve_direct_call(ov4, 9, [4, 4]) {{
            #resolved(id) -> if id == 901 {{ 1 }} else {{ 0 }},
            _ -> 0,
        }},
        _ -> 0,
    }};
    local amb_ok = match resolve_direct_call(ov4, 8, [4]) {{
        #ambiguous(cnt) -> if cnt == 2 {{ 1 }} else {{ 0 }},
        _ -> 0,
    }};
    local nomatch_ok = match resolve_direct_call(ov4, 7, [2]) {{
        #noMatch -> match resolve_direct_call(ov4, 7, [262148]) {{
            #noMatch -> 1,
            _ -> 0,
        }},
        _ -> 0,
    }};
    local disjoint_ok = if check_overload_disjoint([4], [256]) && !check_overload_disjoint([6], [4]) {{ 1 }} else {{ 0 }};

    [
        scope_ok,
        pub_ok,
        priv_refused,
        miss_refused,
        dag_ok,
        cyc3_refused,
        self_cyc_refused,
        bridge_cyc_ok,
        grants_pass,
        grants_refused,
        grants_fail_closed,
        dir_ok,
        ufcs_ok,
        ufcs_refused_nonufcs,
        amb_ok,
        nomatch_ok,
        disjoint_ok,
    ]
}};
"#
    );
    assert_4way(
        "r8_zed_l2_resolve_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

#[test]
fn r8_zed_l2_check_bidir_narrowing_4form_blocks_atoms_and_zir_4way() -> TestRes {
    let check_src = read_l2_module("check.zed")?;
    let harness = format!(
        r#"{check_src}

main() -> [int] = {{
    // 1. Uniform 4-form block classification & Form 3 branch shape agreement
    local f0_ok = match check_block_form([bs_effect(0)], false) {{ #form0_effect -> 1, _ -> 0 }};
    local f0_empty_err = match check_block_form([bs_pure_discard(0)], false) {{ #err_empty_block -> 1, _ -> 0 }};
    local f1_ok = match check_block_form([bs_local(1, 0)], true) {{ #form1_value -> 1, _ -> 0 }};
    local f2_a = check_block_form([bs_local(9, 0), bs_exposed(2, 0), bs_exposed(1, 0)], false);
    local f2_b = check_block_form([bs_exposed(1, 0), bs_exposed(2, 0)], false);
    local f2_c = check_block_form([bs_exposed(1, 0), bs_exposed(3, 0)], false);
    local f2_mix_err = match check_block_form([bs_exposed(1, 0)], true) {{ #err_mixed_exposed_tail -> 1, _ -> 0 }};
    local f3_ok = match check_branch_shape_agreement(f2_a, f2_b) {{ #form3_ok -> 1, _ -> 0 }};
    local f3_bad = match check_branch_shape_agreement(f2_a, f2_c) {{ #err_branch_shape_mismatch -> 1, _ -> 0 }};

    // 2. Occurrence typing + alias preimage narrowing + record field preimage narrowing
    // Program: {{ local y = x; if y is int {{ ((x + 10) div d) else #divByZero -> 404 }} else {{ 99 }} }}
    // where x: int | #err, d: int.
    local a0 = ast_add(ast_new(), e_var(1));
    local vx = a0.id;
    local a1 = ast_add(a0.ast, e_var(2));
    local vy = a1.id;
    local a2 = ast_add(a1.ast, e_var(3));
    local vd = a2.id;
    local a3 = ast_add(a2.ast, e_int(10));
    local c10 = a3.id;
    local a4 = ast_add(a3.ast, e_int(99));
    local c99 = a4.id;
    local a5 = ast_add(a4.ast, e_int(404));
    local c404 = a5.id;
    local a6 = ast_add(a5.ast, e_is(vy, ty_int()));
    local cond_y_int = a6.id;
    local a7 = ast_add(a6.ast, e_add(vx, c10));
    local x_plus_10 = a7.id;
    local a8 = ast_add(a7.ast, e_div(x_plus_10, vd));
    local div_expr = a8.id;
    local a9 = ast_add(a8.ast, e_else(div_expr, atom_div_by_zero(), c404));
    local handled_div = a9.id;
    local a10 = ast_add(a9.ast, e_if(cond_y_int, handled_div, c99));
    local if_expr = a10.id;
    local a11 = ast_add(a10.ast, e_block([bs_local(2, vx)], if_expr, true));
    local root_prog = a11.id;

    local env0 = env_bind_var(env_bind_var(check_env_new(), 1, ty_join(ty_int(), atom_err())), 3, ty_int());
    // Without narrowing, `x + 10` bubbles `#err` (not pure `ty_int()`)!
    local unnarrowed_bubbles = match check_expr(a11.ast, env0, x_plus_10, ty_int()) {{
        #synthErr(e) -> if e[0] == 7 {{ 1 }} else {{ 0 }},
        #synthOk(_) -> 0,
    }};
    // With alias preimage narrowing + `else #divByZero` stripping, root checks cleanly as pure `ty_int()`!
    local bidir_narrow_ok = match check_expr(a11.ast, env0, root_prog, ty_int()) {{
        #synthOk(t) -> if t == ty_int() {{ 1 }} else {{ 0 }},
        #synthErr(_) -> 0,
    }};

    // Record field preimage narrowing: `if p.f is int {{ p.f + 10 }} else {{ 99 }}`
    local f0 = ast_add(a11.ast, e_proj(5, 7));
    local f1 = ast_add(f0.ast, e_is(f0.id, ty_int()));
    local f2 = ast_add(f1.ast, e_add(f0.id, c10));
    local f3 = ast_add(f2.ast, e_if(f1.id, f2.id, c99));
    local env_f = env_bind_field(env0, 5, 7, ty_join(ty_int(), atom_not_found()));
    local field_preimage_ok = match check_expr(f3.ast, env_f, f3.id, ty_int()) {{
        #synthOk(t) -> if t == ty_int() {{ 1 }} else {{ 0 }},
        #synthErr(_) -> 0,
    }};

    // Negated & conjunction occurrence narrowing: `if !(x is #err) && p.f is int {{ x + p.f }} else {{ 99 }}`
    local nc0 = ast_add(f3.ast, e_is(vx, atom_err()));
    local nc1 = ast_add(nc0.ast, e_not(nc0.id));
    local nc2 = ast_add(nc1.ast, e_and(nc1.id, f1.id));
    local nc3 = ast_add(nc2.ast, e_add(vx, f0.id));
    local nc4 = ast_add(nc3.ast, e_if(nc2.id, nc3.id, c99));
    local neg_and_narrow_ok = match check_expr(nc4.ast, env_f, nc4.id, ty_int()) {{
        #synthOk(t) -> if t == ty_int() {{ 1 }} else {{ 0 }},
        #synthErr(_) -> 0,
    }};

    // 3. Exhaustiveness checking on failure-atom unions
    local m_bad = ast_add(
        nc4.ast,
        e_match(vx, [MatchArm(pat_mask: ty_int(), body: c10)], false),
    );
    local m_good = ast_add(
        m_bad.ast,
        e_match(vx, [MatchArm(pat_mask: ty_int(), body: c10), MatchArm(pat_mask: atom_err(), body: c99)], false),
    );
    local non_exh_refused = match synth_expr(m_good.ast, env0, m_bad.id) {{
        #synthErr(e) -> if e[0] == 4 && e[1] == atom_err() {{ 1 }} else {{ 0 }},
        #synthOk(_) -> 0,
    }};
    local exh_ok = match synth_expr(m_good.ast, env0, m_good.id) {{
        #synthOk(t) -> if t == ty_int() {{ 1 }} else {{ 0 }},
        #synthErr(_) -> 0,
    }};

    // 4. AST-to-ZIR elaboration & ZIR evaluation parity across 3 runtime inputs + P0-4 regressions
    local empty_f: Map((int, int), ZirVal) = Map();
    local elab_eval = match elab_to_zir(m_good.ast, env0, root_prog) {{
        #elabErr(_) -> (0, 0, 0),
        #elabOk(zu) -> {{
            local r_ok = eval_zir(zu, Map().set(1, #rv_int(32)).set(3, #rv_int(1)), empty_f);
            local r_div0 = eval_zir(zu, Map().set(1, #rv_int(32)).set(3, #rv_int(0)), empty_f);
            local r_err = eval_zir(zu, Map().set(1, #rv_atom(atom_err())).set(3, #rv_int(1)), empty_f);
            local v1 = match r_ok {{ #rv_int(n) -> n, _ -> -1 }};
            local v2 = match r_div0 {{ #rv_int(n) -> n, _ -> -1 }};
            local v3 = match r_err {{ #rv_int(n) -> n, _ -> -1 }};
            (v1, v2, v3)
        }},
    }};
    local elab_bad_refused = match elab_to_zir(m_good.ast, env0, m_bad.id) {{
        #elabErr(e) -> if e[0] == 4 {{ 1 }} else {{ 0 }},
        #elabOk(_) -> 0,
    }};

    // P0-4a: Shadowed alias must NOT back-propagate narrowing onto shadowing binding `local x = true`.
    local s0 = ast_add(m_good.ast, e_bool(true));
    local s1 = ast_add(s0.ast, e_if(cond_y_int, x_plus_10, c99));
    local s2 = ast_add(s1.ast, e_block([bs_local(2, vx), bs_local(1, s0.id)], s1.id, true));
    local shadow_refused = match synth_expr(s2.ast, env0, s2.id) {{
        #synthErr(e) -> if e[0] == 2 {{ 1 }} else {{ 0 }},
        #synthOk(_) -> 0,
    }};

    // P0-4b: `e_else` rejects value masks; `e_match(..., [], true)` rejects empty arms; invalid AST tag rejected.
    local bad_el = ast_add(s2.ast, e_else(c10, ty_int(), s0.id));
    local bad_mt = ast_add(bad_el.ast, e_match(vx, [], true));
    local bad_tg = ast_add(bad_mt.ast, ast_node(99, 0, 0, 0));
    local else_mask_refused = match synth_expr(bad_tg.ast, env0, bad_el.id) {{
        #synthErr(e) -> if e[0] == 8 {{ 1 }} else {{ 0 }},
        #synthOk(_) -> 0,
    }};
    local empty_match_refused = match synth_expr(bad_tg.ast, env0, bad_mt.id) {{
        #synthErr(e) -> if e[0] == 4 {{ 1 }} else {{ 0 }},
        #synthOk(_) -> 0,
    }};
    local bad_tag_refused = match synth_expr(bad_tg.ast, env0, bad_tg.id) {{
        #synthErr(e) -> if e[0] == 9 {{ 1 }} else {{ 0 }},
        #synthOk(_) -> 0,
    }};

    // P0-4c: Prior-arm narrowing in `match x {{ #err -> 99, _ -> x + 10 }}` + collision-free field keys + depth > 64.
    local m_nar = ast_add(
        bad_tg.ast,
        e_match(vx, [MatchArm(pat_mask: atom_err(), body: c99), MatchArm(pat_mask: 0, body: x_plus_10)], true),
    );
    local match_narrow_ok = match elab_to_zir(m_nar.ast, env0, m_nar.id) {{
        #elabErr(_) -> 0,
        #elabOk(zu) -> {{
            local r1 = eval_zir(zu, Map().set(1, #rv_int(32)), empty_f);
            local r2 = eval_zir(zu, Map().set(1, #rv_atom(atom_err())), empty_f);
            local ok1 = match r1 {{ #rv_int(n) -> n == 42, _ -> false }};
            local ok2 = match r2 {{ #rv_int(n) -> n == 99, _ -> false }};
            if zu.root_ty == ty_int() && ok1 && ok2 {{ 1 }} else {{ 0 }}
        }},
    }};

    local p_a = ast_add(m_nar.ast, e_proj(0, 1024));
    local p_b = ast_add(p_a.ast, e_proj(1, 0));
    local env_nc = env_bind_field(env_bind_field(env0, 0, 1024, ty_int()), 1, 0, ty_bool());
    local no_proj_collision = match synth_expr(p_b.ast, env_nc, p_a.id) {{
        #synthOk(ta) -> match synth_expr(p_b.ast, env_nc, p_b.id) {{
            #synthOk(tb) -> if ta == ty_int() && tb == ty_bool() {{ 1 }} else {{ 0 }},
            #synthErr(_) -> 0,
        }},
        #synthErr(_) -> 0,
    }};

    local deep_ast = loop k {{
        while k < 72;
        initial ast = p_b.ast;
        initial cur = c10;
        local nxt = ast_add(ast, e_add(cur, c10));
        ast' = nxt.ast;
        cur' = nxt.id;
    }};
    local deep_expr_ok = match elab_to_zir(deep_ast.ast, env0, deep_ast.cur) {{
        #elabErr(_) -> 0,
        #elabOk(zu) -> match eval_zir(zu, Map(), empty_f) {{
            #rv_int(n) -> if n == 730 {{ 1 }} else {{ 0 }},
            _ -> 0,
        }},
    }};

    [
        f0_ok,
        f0_empty_err,
        f1_ok,
        f2_mix_err,
        f3_ok,
        f3_bad,
        unnarrowed_bubbles,
        bidir_narrow_ok,
        field_preimage_ok,
        neg_and_narrow_ok,
        non_exh_refused,
        exh_ok,
        elab_eval[0],
        elab_eval[1],
        elab_eval[2],
        elab_bad_refused,
        shadow_refused,
        else_mask_refused,
        empty_match_refused,
        bad_tag_refused,
        match_narrow_ok,
        no_proj_collision,
        deep_expr_ok,
    ]
}};
"#
    );
    assert_4way(
        "r8_zed_l2_check_4way",
        &harness,
        "array:[int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:42,int:404,int:99,int:1,int:1,int:1,int:1,int:1,int:1,int:1,int:1]",
    )
}

#[test]
fn r8_zed_l2_3unit_workspace_link_jit_and_aot_parity() -> TestRes {
    let pkg = TempWorkspace::new("3unit")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("types.zed", &read_l2_module("types.zed")?)?;
    pkg.write("resolve.zed", &read_l2_module("resolve.zed")?)?;
    pkg.write("check.zed", &read_l2_module("check.zed")?)?;
    let main_path = pkg.write(
        "main.zed",
        r#"
import types.{arena_new, carrier_int, mk_int_range, mk_prim, ty_is_subtype};
import resolve.{cap_fs, check_grants, detect_import_cycles};
import check.{ast_add, ast_new, check_env_new, e_add, e_int, e_var, elab_to_zir, env_bind_var, eval_zir, ty_int};

main() -> int = {
    local a0 = arena_new();
    local ti = mk_prim(a0, carrier_int());
    local r0 = mk_int_range(ti.arena, 0, 5);
    local sub_score = if ty_is_subtype(r0.arena, r0.id, ti.id) { 10 } else { 0 };

    local dag_score = match detect_import_cycles(3, [(0, 1), (1, 2)]) {
        #acyclic(ord) -> if ord.len == 3 { 10 } else { 0 },
        #importCycle(_) -> 0,
    };
    local grant_score = match check_grants(2, [(0, 1)], [0, cap_fs()], [cap_fs(), cap_fs()]) {
        #grantsOk(_) -> 10,
        _ -> 0,
    };

    local e0 = ast_add(ast_new(), e_var(1));
    local e1 = ast_add(e0.ast, e_int(5));
    local e2 = ast_add(e1.ast, e_add(e0.id, e1.id));
    local env = env_bind_var(check_env_new(), 1, ty_int());
    local elab_score = match elab_to_zir(e2.ast, env, e2.id) {
        #elabOk(zu) -> match eval_zir(zu, Map().set(1, #rv_int(7)), Map()) {
            #rv_int(n) -> n,
            _ -> 0,
        },
        #elabErr(_) -> 0,
    };

    sub_score + dag_score + grant_score + elab_score
};
"#,
    )?;

    let ws = compile_workspace_file(&main_path, PackageConfig::default())?;
    assert!(
        !ws.has_errors() && ws.unit_count() >= 4,
        "4-unit workspace compile errors:\n{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );

    let jit_run = run_workspace_jit(
        &main_path,
        PackageConfig::default(),
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(jit_run.canonical, "int:42");
    assert_eq!(jit_run.live_objects, 0);

    let aot_bin = pkg.path("zed_l2_self_aot");
    let aot_rep = build_workspace_aot(
        &main_path,
        PackageConfig::default(),
        &BuildConfig::new(&aot_bin),
    )?;
    let elf_bytes = fs::read(&aot_rep.binary.path)?;
    let elf_audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    eprintln!(
        "[r8_zed_l2] 4-unit linked stripped AOT ELF: {} bytes (symbols={})",
        elf_audit.total_bytes, elf_audit.symbol_count
    );
    assert!(
        elf_audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped 4-unit AOT ELF {} >= 1 MB",
        elf_audit.total_bytes
    );
    let out = Command::new(&aot_rep.binary.path).output()?;
    assert!(out.status.success(), "AOT binary failed: {:?}", out);
    let stdout = String::from_utf8(out.stdout)?;
    assert_eq!(stdout.trim(), "int:42");
    Ok(())
}
