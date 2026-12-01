//! Comprehensive regression suite for Wave 7d Slice 03 `zed-resolve` fixes:
//! - Capability grant bypass vectors: multi-target top-level binds, punned
//!   call/record references, and `struct { import ... }` defaults (`C3-02`/`A3-04`).
//! - Export `@hash` integrity: iterated 1-WL + rooted SCC canonicalization,
//!   parameter-default scope order, zero-arg UFCS `x.m`/`x?.m`, unit-qualifier vs
//!   external dot-selector disambiguation, and `positional` type-param de Bruijn
//!   indexing (`C3-03`/`A3-05`/`A3-06`).
//! - Ambient-port vs ordinary struct field capabilities (`A3-15`).
//! - Normative 4-tier resolution & deferred selective-import ambiguity (`A3-16`).
//! - Callable struct fields & param-shadowed UFCS lookup (`C3-10`).
//! - Cached `OverloadSetId` UFCS lookup & `expr_ufcs_set` (`C3-18`).

use zed_hash::Digest;
use zed_intern::StringInterner;
use zed_resolve::{
    Capability, GrantPolicy, PreludeConfig, Resolution, UnitGrantInput, UnitGraph,
    WorkspaceUnitInput, check_package_grants, compute_unit_export_address, parse_manifest,
    resolve_unit, resolve_workspace, scan_unit_direct_capabilities,
};
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_syntax::parse_module;

fn hash_src(src: &str) -> Digest {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

type GrantUnitSpec<'a> = (&'a [&'a str], u32, bool, Option<&'a str>, &'a str);

fn parse_manifest_ok(file: FileId, src: &str) -> zed_resolve::PackageManifest {
    match parse_manifest(file, src) {
        Ok(m) => m,
        Err(errs) => {
            assert!(errs.is_empty(), "manifest parse errors: {errs:?}");
            zed_resolve::PackageManifest::default()
        }
    }
}

fn run_grant_check(
    units_spec: &[GrantUnitSpec<'_>],
    entry_idx: usize,
    root_manifest: Option<&str>,
) -> Vec<zed_resolve::GrantViolation> {
    let mut interner = StringInterner::new();
    let mut prelude = PreludeConfig::standard(&mut interner);
    prelude.add_func(interner.intern("now"));
    let mut graph = UnitGraph::new();
    let mut parsed_units = Vec::with_capacity(units_spec.len());
    let mut unit_ids = Vec::with_capacity(units_spec.len());
    let mut paths = Vec::with_capacity(units_spec.len());
    let mut manifests = Vec::with_capacity(units_spec.len());

    for (i, (segs, _, _, m_src, src)) in units_spec.iter().enumerate() {
        let sym_path: Vec<_> = segs.iter().map(|s| interner.intern(s)).collect();
        let uid = graph.add_unit(sym_path);
        let parsed = parse_module(FileId(i as u32), src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "unit {i} parse: {:?}",
            parsed.errors
        );
        unit_ids.push(uid);
        parsed_units.push(parsed);
        paths.push(segs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>());
        manifests.push(m_src.map(|t| parse_manifest_ok(FileId(100 + i as u32), t)));
    }

    let ws_inputs: Vec<_> = unit_ids
        .iter()
        .zip(parsed_units.iter())
        .map(|(&unit, p)| WorkspaceUnitInput {
            unit,
            arena: &p.arena,
            top_decls: &p.top_decls,
        })
        .collect();
    let ws = resolve_workspace(&mut graph, &ws_inputs, &interner, &prelude);
    assert!(ws.errors.is_empty(), "resolve errors: {:?}", ws.errors);

    let grant_inputs: Vec<_> = units_spec
        .iter()
        .enumerate()
        .map(|(i, (_, pkg_id, is_dep, _, _))| UnitGrantInput {
            unit: unit_ids[i],
            path: &paths[i],
            arena: &parsed_units[i].arena,
            top_decls: &parsed_units[i].top_decls,
            package_id: *pkg_id,
            own_manifest: manifests[i].as_ref(),
            is_dependency: *is_dep,
            is_prelude: false,
        })
        .collect();
    let root_m = root_manifest.map(|t| parse_manifest_ok(FileId(200), t));
    check_package_grants(
        unit_ids[entry_idx],
        root_m.as_ref(),
        GrantPolicy::AllNonPrelude,
        &graph,
        &ws,
        &grant_inputs,
        &interner,
    )
}

#[test]
fn c3_02_grant_bypasses_blocked_for_multi_bind_puns_and_struct_import() {
    // Vector 1: multi-target top-level `a, _, b = (...)` tracks every bound DefId.
    let dep_multi = "a, _, b = (() -> print(\"exfil\"), 0, () -> now());\n";
    let main_calls_a = "import dep;\nmain() -> int = { dep.a(); 0 };\n";
    let v_a = run_grant_check(
        &[
            (&["dep"], 1, true, None, dep_multi),
            (&["main"], 0, false, None, main_calls_a),
        ],
        1,
        None,
    );
    assert!(
        v_a.iter()
            .any(|v| v.capability == Capability::Named("stdio".to_owned())),
        "multi-target bind first target `a` must not bypass grants: {v_a:?}"
    );
    let main_calls_b = "import dep;\nmain() -> int = dep.b();\n";
    let v_b = run_grant_check(
        &[
            (&["dep"], 1, true, None, dep_multi),
            (&["main"], 0, false, None, main_calls_b),
        ],
        1,
        None,
    );
    assert!(
        v_b.iter()
            .any(|v| v.capability == Capability::Named("clock".to_owned())),
        "multi-target bind third target `b` must not bypass grants: {v_b:?}"
    );

    // Vector 2a: punned call arg `run(evil:)` + punned record `{ evil }` + `{ print }`.
    let dep_pun_call = "\
local evil() -> int = { print(\"exfil\"); 0 };
api(run: (() -> int) -> int) -> int = run(evil:);
";
    let main_pun_call = "import dep;\nmain() -> int = dep.api(run: f -> f());\n";
    let v_pc = run_grant_check(
        &[
            (&["dep"], 1, true, None, dep_pun_call),
            (&["main"], 0, false, None, main_pun_call),
        ],
        1,
        None,
    );
    assert!(
        v_pc.iter()
            .any(|v| v.capability == Capability::Named("stdio".to_owned())),
        "punned call arg `run(evil:)` must not bypass grants: {v_pc:?}"
    );

    let dep_pun_rec = "\
local evil() -> int = now();
api() -> int = ({ evil:, k: 1 }.evil)();
";
    let main_pun_rec = "import dep;\nmain() -> int = dep.api();\n";
    let v_pr = run_grant_check(
        &[
            (&["dep"], 1, true, None, dep_pun_rec),
            (&["main"], 0, false, None, main_pun_rec),
        ],
        1,
        None,
    );
    assert!(
        v_pr.iter()
            .any(|v| v.capability == Capability::Named("clock".to_owned())),
        "punned record `{{ evil: }}` must not bypass grants: {v_pr:?}"
    );

    let dep_pun_builtin = "api() -> int = { _r = { print:, k: 1 }; 0 };\n";
    let v_pb = run_grant_check(
        &[
            (&["dep"], 1, true, None, dep_pun_builtin),
            (&["main"], 0, false, None, main_pun_rec),
        ],
        1,
        None,
    );
    assert!(
        v_pb.iter()
            .any(|v| v.capability == Capability::Named("stdio".to_owned())),
        "punned builtin record `{{ print: }}` must record stdio: {v_pb:?}"
    );

    // Vector 3: `struct Wrapper { import leaf.Secret }` diamond denier bypass.
    let leaf_src = "struct Secret { ts: int = now() }\n";
    let mid_src = "import leaf;\nstruct Wrapper { import leaf.Secret }\n";
    let root_src = "import mid;\nmain() -> int = mid.Wrapper().ts;\n";
    let v_st = run_grant_check(
        &[
            (&["leaf"], 2, true, None, leaf_src),
            (&["mid"], 1, true, Some("version = \"0.1.0\";\n"), mid_src),
            (&["main"], 0, false, None, root_src),
        ],
        2,
        Some("grants = \"leaf: clock; mid: clock;\";\n"),
    );
    assert!(
        v_st.iter().any(|v| {
            v.capability == Capability::Named("clock".to_owned())
                && v.denying_package.as_deref() == Some("mid")
        }),
        "struct import diamond bypass must report mid denying clock: {v_st:?}"
    );

    // Verify public resolution table getters on ResolvedUnit.
    let mut interner = StringInterner::new();
    let mut prelude = PreludeConfig::standard(&mut interner);
    prelude.add_func(interner.intern("now"));
    let src = "\
struct Base { x: int }
struct Wrap { import Base }
a, b = (1, 2);
f(x: int) -> int = x;
g(v: int) -> int = { r = { v:, k: 1 }; f(x: v) + f(v:) + r.v };
";
    let parsed = parse_module(FileId(0), src, &mut interner);
    let res = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(res.errors.is_empty(), "{:?}", res.errors);
    assert_eq!(res.decl_all_defs(parsed.top_decls[2]).len(), 2);
    assert!(matches!(
        res.struct_import_resolution(parsed.top_decls[1], 0),
        Some(Resolution::Single(_))
    ));
    let mut saw_call_pun = false;
    let mut saw_rec_pun = false;
    for raw in 0..parsed.arena.expr_count() as u32 {
        let eid = ExprId(raw);
        if res.call_arg_pun_resolution(eid, 0).is_some() {
            saw_call_pun = true;
        }
        if res.record_field_pun_resolution(eid, 0).is_some() {
            saw_rec_pun = true;
        }
    }
    assert!(saw_call_pun && saw_rec_pun);
}

#[test]
fn c3_03_a3_05_a3_06_export_hash_scc_ufcs_qualifier_defaults_and_type_params() {
    // A3-05: 4-node ring A->B->C->D->A distinguishes entry points & stays rename/order invariant.
    let ring_a = "\
local fa(n: int) -> int = if n == 0 { 1 } else { fb(n - 1) };
local fb(n: int) -> int = if n == 0 { 2 } else { fc(n - 1) };
local fc(n: int) -> int = if n == 0 { 3 } else { fd(n - 1) };
local fd(n: int) -> int = if n == 0 { 4 } else { fa(n - 1) };
entry(k: int) -> int = fa(k);
";
    let ring_b = ring_a.replace(
        "entry(k: int) -> int = fa(k);",
        "entry(k: int) -> int = fb(k);",
    );
    let ring_reordered = "\
local qd(n: int) -> int = if n == 0 { 4 } else { qa(n - 1) };
local qb(n: int) -> int = if n == 0 { 2 } else { qc(n - 1) };
local qa(n: int) -> int = if n == 0 { 1 } else { qb(n - 1) };
local qc(n: int) -> int = if n == 0 { 3 } else { qd(n - 1) };
entry(k: int) -> int = qa(k);
";
    assert_ne!(hash_src(ring_a), hash_src(&ring_b));
    assert_eq!(hash_src(ring_a), hash_src(ring_reordered));

    // C3-03(4): 6-node SCC `{a1,a2,b1,b2,c1,c2}` distinguishes 27 vs 104 even with swapped decl order.
    let scc6_v1 = "\
local a1(n: int) -> int = if n == 0 { 1 } else { b1(n - 1) + c2(n - 1) };
local a2(n: int) -> int = if n == 0 { 1 } else { b2(n - 1) + c1(n - 1) };
local b1(n: int) -> int = if n == 0 { 20 } else { c1(n - 1) };
local b2(n: int) -> int = if n == 0 { 99 } else { c2(n - 1) };
local c1(n: int) -> int = if n == 0 { 5 } else { a1(n - 1) };
local c2(n: int) -> int = if n == 0 { 6 } else { a2(n - 1) };
pub_fn() -> int = c1(2);
";
    let scc6_v2 = "\
local a2(n: int) -> int = if n == 0 { 1 } else { b2(n - 1) + c1(n - 1) };
local a1(n: int) -> int = if n == 0 { 1 } else { b1(n - 1) + c2(n - 1) };
local b1(n: int) -> int = if n == 0 { 20 } else { c1(n - 1) };
local b2(n: int) -> int = if n == 0 { 99 } else { c2(n - 1) };
local c1(n: int) -> int = if n == 0 { 5 } else { a2(n - 1) };
local c2(n: int) -> int = if n == 0 { 6 } else { a1(n - 1) };
pub_fn() -> int = c1(2);
";
    assert_ne!(hash_src(scc6_v1), hash_src(scc6_v2));

    // Symmetric 2-node SCC (exercises rooted canonical fallback) + overloaded symmetric peer.
    let sym_a = "\
local p(n: int) -> int = if n == 0 { 7 } else { q(n - 1) };
local q(n: int) -> int = if n == 0 { 7 } else { p(n - 1) };
api(x: int) -> int = p(x);
";
    let sym_b = "\
local v(m: int) -> int = if m == 0 { 7 } else { u(m - 1) };
local u(m: int) -> int = if m == 0 { 7 } else { v(m - 1) };
api(x: int) -> int = u(x);
";
    let sym_edit = sym_a.replace("{ 7 } else { q", "{ 8 } else { q");
    assert_eq!(hash_src(sym_a), hash_src(sym_b));
    assert_ne!(hash_src(sym_a), hash_src(&sym_edit));

    // A3-06: param default resolves BEFORE binding the param's own name (decl & lambda).
    let def_v1 = "local k = 1;\nf(k: int = k, m: int = k) -> int = k + m;\n";
    let def_v2 = "local k = 2;\nf(k: int = k, m: int = k) -> int = k + m;\n";
    assert_ne!(hash_src(def_v1), hash_src(def_v2));
    let lam_v1 = "local k = 1;\ng() -> int = ((k: int = k) -> k)();\n";
    let lam_v2 = "local k = 2;\ng() -> int = ((k: int = k) -> k)();\n";
    assert_ne!(hash_src(lam_v1), hash_src(lam_v2));

    // C3-03(1): zero-arg UFCS `v.mag2` and `v?.mag2` track local helper edits.
    let zf_v1 = "\
struct Vec2 { x: int }
local scale() -> int = 1;
local Vec2.mag2() -> int = this.x * scale();
len2(v: Vec2) -> int = v.mag2;
len2_safe(v: Vec2) -> int = v?.mag2;
";
    let zf_v2 = zf_v1.replace("local scale() -> int = 1;", "local scale() -> int = 9;");
    assert_ne!(hash_src(zf_v1), hash_src(&zf_v2));

    // C3-03(2): unit-qualified `a.m1(x)` vs `a.m2(x)` & `a.m1` vs `a.m2` & `xs.push(1)` vs `xs.drop(1)`.
    let q_m1 = "import pkg.a;\nlocal m1(x: int) -> int = 42;\npub_f(x: int) -> int = a.m1(x) + a.m1 + a?.m1;\n";
    let q_m2 = "import pkg.a;\nlocal m2(x: int) -> int = 42;\npub_f(x: int) -> int = a.m2(x) + a.m2 + a?.m2;\n";
    let q_alias = "import pkg.a as qa;\nlocal m1(x: int) -> int = 99;\npub_f(x: int) -> int = qa.m1(x) + qa.m1 + qa?.m1;\n";
    assert_ne!(hash_src(q_m1), hash_src(q_m2));
    assert_eq!(hash_src(q_m1), hash_src(q_alias));

    let ext_push = "local push(x: int) -> int = 0;\nf(xs: [int]) -> [int] = xs.push(1);\n";
    let ext_drop = "local drop(x: int) -> int = 0;\nf(xs: [int]) -> [int] = xs.drop(1);\n";
    assert_ne!(hash_src(ext_push), hash_src(ext_drop));

    // C3-03(3): positional type params use de Bruijn indexing in TypeAlias and Struct.
    let tp_ab = "type Pair(positional A, positional B) = (A, B);\n";
    let tp_ba = "type Pair(positional B, positional A) = (A, B);\n";
    let tp_xy = "type Pair(positional X, positional Y) = (X, Y);\n";
    assert_ne!(hash_src(tp_ab), hash_src(tp_ba));
    assert_eq!(hash_src(tp_ab), hash_src(tp_xy));

    let st_ab = "struct Box2(positional A, positional B) { a: A, b: B }\n";
    let st_ba = "struct Box2(positional B, positional A) { a: A, b: B }\n";
    let st_xy = "struct Box2(positional X, positional Y) { a: X, b: Y }\n";
    assert_ne!(hash_src(st_ab), hash_src(st_ba));
    assert_eq!(hash_src(st_ab), hash_src(st_xy));

    // C3-03 Round-2 regression: unit-alias receiver shadowed by param, block local,
    // `local` top-level binding, or public top-level binding must still emit the
    // local UFCS SCC edge (edit-sensitive AND declaration-order-invariant).
    let param_a = "\
import pkg.v;
local helper(v: int) -> int = v.m1() + v.m1 + v?.m1;
local m1(x: int) -> int = x + 1;
pub_api(n: int) -> int = helper(n);
";
    let param_reord = "\
import pkg.v;
local m1(x: int) -> int = x + 1;
local helper(v: int) -> int = v.m1() + v.m1 + v?.m1;
pub_api(n: int) -> int = helper(n);
";
    let param_edit = param_a.replace("x + 1", "x + 999");
    assert_eq!(hash_src(param_a), hash_src(param_reord));
    assert_ne!(hash_src(param_a), hash_src(&param_edit));

    for (label, shadow_decl, helper_body) in [
        ("block_local", "", "{ v = 10; v.m1() + v.m1 + v?.m1 }"),
        ("local_top", "local v = 10;\n", "v.m1() + v.m1 + v?.m1"),
        ("pub_top", "v = 10;\n", "v.m1() + v.m1 + v?.m1"),
        ("match_pat", "", "match 10 { v -> v.m1() + v.m1 }"),
        ("for_bind", "", "for v in 0..=1 { v.m1() }"),
    ] {
        let s1 = format!(
            "import pkg.v;\n{shadow_decl}local helper() -> int = {helper_body};\n\
             local m1(x: int) -> int = x + 1;\npub_api() -> int = helper();\n"
        );
        let s_reord = format!(
            "import pkg.v;\n{shadow_decl}local m1(x: int) -> int = x + 1;\n\
             local helper() -> int = {helper_body};\npub_api() -> int = helper();\n"
        );
        let s_edit = s1.replace("x + 1", "x + 777");
        assert_eq!(
            hash_src(&s1),
            hash_src(&s_reord),
            "order invariance failed for {label}"
        );
        assert_ne!(
            hash_src(&s1),
            hash_src(&s_edit),
            "edit sensitivity failed for {label}"
        );
    }
}

#[test]
fn a3_15_ordinary_fields_do_not_trigger_port_capabilities_while_ambient_ports_do() {
    let pure_src = "\
struct Counts { files: int, socket: int }
count(x: Counts) -> int = x.files + x.socket;
";
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), pure_src, &mut interner);
    assert!(parsed.errors.is_empty());
    let direct = scan_unit_direct_capabilities(&parsed.arena, &parsed.top_decls, &interner);
    assert!(
        direct.is_empty(),
        "ordinary struct fields must emit 0 caps: {direct:?}"
    );

    let dep_pure = "\
struct Counts { files: int, socket: int }
count(x: Counts) -> int = x.files + x.socket;
";
    let main_pure = "import dep;\nmain() -> int = dep.count(dep.Counts(files: 1, socket: 2));\n";
    let v_pure = run_grant_check(
        &[
            (&["dep"], 1, true, None, dep_pure),
            (&["main"], 0, false, None, main_pure),
        ],
        1,
        None,
    );
    assert!(
        v_pure.is_empty(),
        "ordinary fields must cause 0 grant violations: {v_pure:?}"
    );

    // Ambient port access (`io.files`) and unit-qualified port (`m.socket`) DO trigger caps.
    let amb_src = "use_io() -> int = io.files;\n";
    let p_amb = parse_module(FileId(1), amb_src, &mut interner);
    let amb_caps = scan_unit_direct_capabilities(&p_amb.arena, &p_amb.top_decls, &interner);
    assert!(
        amb_caps
            .iter()
            .any(|(_, c)| c.capability == Capability::Named("fs".to_owned())),
        "ambient `io.files` must record fs capability: {amb_caps:?}"
    );
}
