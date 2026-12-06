//! Integration tests for compiler-inferred transitive external-effect facts
//! (`::readsExternal` / `::writesExternal`) and purity unification
//! (`design/03-06 §6.1`, `design/04-03 §1.3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    CheckConfig, E_EMPTY_BLOCK_VALUE, ExternalEffects, PortDirection, analyze_unit_effects,
    check_module_source_with_config, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

fn def_by_name(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_did in &parsed.top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Signature { name, .. },
            ) => Some(*name),
            Some(Decl::Bind { targets, .. }) => match targets.first() {
                Some(zed_syntax::ast::BindTarget::Name(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        };
        if name.and_then(|s| interner.resolve(s)) == Some(target) {
            return resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("definition `{target}` not found").into())
}

#[test]
fn lattice_join_and_port_direction_mapping_are_exact() {
    assert!(ExternalEffects::PURE.is_pure());
    assert!(!ExternalEffects::READS.is_pure());
    assert!(!ExternalEffects::WRITES.is_pure());
    assert!(!ExternalEffects::READ_WRITE.is_pure());

    let mut e = ExternalEffects::PURE;
    e |= ExternalEffects::READS;
    assert_eq!(e, ExternalEffects::READS);
    e |= ExternalEffects::WRITES;
    assert_eq!(e, ExternalEffects::READ_WRITE);
    assert_eq!(
        ExternalEffects::READS | ExternalEffects::WRITES,
        ExternalEffects::READ_WRITE
    );

    assert_eq!(
        ExternalEffects::from_port_direction(PortDirection::InStream, false),
        ExternalEffects::READS
    );
    assert_eq!(
        ExternalEffects::from_port_direction(PortDirection::Pull, false),
        ExternalEffects::READS
    );
    assert_eq!(
        ExternalEffects::from_port_direction(PortDirection::OutStream, true),
        ExternalEffects::WRITES
    );
    assert_eq!(
        ExternalEffects::from_port_direction(PortDirection::Store, false),
        ExternalEffects::READS
    );
    assert_eq!(
        ExternalEffects::from_port_direction(PortDirection::Store, true),
        ExternalEffects::WRITES
    );
}

#[test]
fn direct_reads_writes_purity_and_foreign_annotations() -> TestRes {
    let src = r#"
pure_add(a: int, b: int) -> int { a + b }
read_clock() { now() }
read_rand() { rand() }
write_out(s: Utf8String) { m.stdout <- s; }
read_and_write() {
  local t = now();
  m.stdout <- t;
}
@foreign
extern_io(x: int) -> int;
@foreign
@pure
extern_sin(x: f64) -> f64;
call_extern_io(x: int) -> int { extern_io(x) }
call_extern_pure(x: f64) -> f64 { extern_sin(x) }
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);

    let d_pure = def_by_name(&parsed, &resolved, &interner, "pure_add")?;
    assert_eq!(typed.def_effects(d_pure), ExternalEffects::PURE);
    assert!(typed.def_effects(d_pure).is_pure());
    assert!(!typed.def_reads_external(d_pure));
    assert!(!typed.def_writes_external(d_pure));

    let d_clock = def_by_name(&parsed, &resolved, &interner, "read_clock")?;
    assert_eq!(typed.def_effects(d_clock), ExternalEffects::READS);
    assert!(typed.def_reads_external(d_clock));
    assert!(!typed.def_writes_external(d_clock));

    let d_rand = def_by_name(&parsed, &resolved, &interner, "read_rand")?;
    assert_eq!(typed.def_effects(d_rand), ExternalEffects::READS);

    let d_out = def_by_name(&parsed, &resolved, &interner, "write_out")?;
    assert_eq!(typed.def_effects(d_out), ExternalEffects::WRITES);
    assert!(!typed.def_reads_external(d_out));
    assert!(typed.def_writes_external(d_out));

    let d_rw = def_by_name(&parsed, &resolved, &interner, "read_and_write")?;
    assert_eq!(typed.def_effects(d_rw), ExternalEffects::READ_WRITE);

    let d_ext_io = def_by_name(&parsed, &resolved, &interner, "call_extern_io")?;
    assert_eq!(typed.def_effects(d_ext_io), ExternalEffects::READ_WRITE);

    let d_ext_pure = def_by_name(&parsed, &resolved, &interner, "call_extern_pure")?;
    assert_eq!(typed.def_effects(d_ext_pure), ExternalEffects::PURE);
    Ok(())
}

#[test]
fn transitive_chains_forward_declarations_and_mutual_recursion_sccs() -> TestRes {
    let src = r#"
top_writer(s: Utf8String) { mid_writer(s); }
mid_writer(s: Utf8String) { leaf_writer(s); }
leaf_writer(s: Utf8String) { m.stdout <- s; }
clk = 0 with pull();

even_tick(n: int) -> int {
  if n <= 0 { 0 } else { odd_tick(n - 1) }
}
odd_tick(n: int) -> int {
  local t = clk;
  if n <= 0 { 1 } else { even_tick(n - 1) }
}

pure_even(n: int) -> int {
  if n <= 0 { 0 } else { pure_odd(n - 1) }
}
pure_odd(n: int) -> int {
  if n <= 0 { 1 } else { pure_even(n - 1) }
}
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(!typed.has_errors(), "unexpected diags: {:?}", typed.diags);

    for name in ["top_writer", "mid_writer", "leaf_writer"] {
        let d = def_by_name(&parsed, &resolved, &interner, name)?;
        assert_eq!(typed.def_effects(d), ExternalEffects::WRITES, "for {name}");
    }
    for name in ["even_tick", "odd_tick"] {
        let d = def_by_name(&parsed, &resolved, &interner, name)?;
        assert_eq!(typed.def_effects(d), ExternalEffects::READS, "for {name}");
    }
    for name in ["pure_even", "pure_odd"] {
        let d = def_by_name(&parsed, &resolved, &interner, name)?;
        assert_eq!(typed.def_effects(d), ExternalEffects::PURE, "for {name}");
    }
    Ok(())
}

#[test]
fn higher_order_callbacks_and_closures_propagate_without_polluting_pure_hofs() -> TestRes {
    let src = r#"
apply(cb: int -> int, x: int) -> int { cb(x) }
ignore_cb(cb: int -> int, x: int) -> int { x }
writer(x: int) -> int {
  m.stdout <- x;
  x + 1
}
pure_inc(x: int) -> int { x + 1 }

run_pure(x: int) -> int { apply(pure_inc, x) }
run_write_fn(x: int) -> int { apply(writer, x) }
run_write_lambda(x: int) -> int {
  apply(v -> { m.stdout <- v; v + 1 }, x)
}
run_ignored_write(x: int) -> int { ignore_cb(writer, x) }
run_map_write(xs: [int]) {
  xs.map(v -> { m.stdout <- v; v + 1 })
}
run_map_pure(xs: [int]) {
  xs.map(v -> v + 1)
}
def_only_closure() {
  local cb = v -> { m.stdout <- v; v };
  1
}
alias_and_call() -> int {
  local cb = writer;
  cb(7)
}
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);

    let d_apply = def_by_name(&parsed, &resolved, &interner, "apply")?;
    assert_eq!(typed.def_effects(d_apply), ExternalEffects::PURE);

    let d_run_pure = def_by_name(&parsed, &resolved, &interner, "run_pure")?;
    assert_eq!(typed.def_effects(d_run_pure), ExternalEffects::PURE);

    let d_run_wfn = def_by_name(&parsed, &resolved, &interner, "run_write_fn")?;
    assert_eq!(typed.def_effects(d_run_wfn), ExternalEffects::WRITES);

    let d_run_wlam = def_by_name(&parsed, &resolved, &interner, "run_write_lambda")?;
    assert_eq!(typed.def_effects(d_run_wlam), ExternalEffects::WRITES);

    let d_ignored = def_by_name(&parsed, &resolved, &interner, "run_ignored_write")?;
    assert_eq!(typed.def_effects(d_ignored), ExternalEffects::PURE);

    let d_map_w = def_by_name(&parsed, &resolved, &interner, "run_map_write")?;
    assert_eq!(typed.def_effects(d_map_w), ExternalEffects::WRITES);

    let d_map_p = def_by_name(&parsed, &resolved, &interner, "run_map_pure")?;
    assert_eq!(typed.def_effects(d_map_p), ExternalEffects::PURE);

    let d_def_only = def_by_name(&parsed, &resolved, &interner, "def_only_closure")?;
    assert_eq!(typed.def_effects(d_def_only), ExternalEffects::PURE);

    let d_alias = def_by_name(&parsed, &resolved, &interner, "alias_and_call")?;
    assert_eq!(typed.def_effects(d_alias), ExternalEffects::WRITES);

    // Verify `lambda_effects` captured the invocation effect on the uninvoked closure.
    let mut found_writing_lambda = false;
    for (idx, eff) in typed.effects.lambda_effects.iter() {
        let eid = zed_syntax::ast::ExprId(idx);
        assert_eq!(typed.lambda_effects(eid), *eff);
        if eff.writes_external {
            found_writing_lambda = true;
            assert!(!typed.expr_writes_external(eid));
        }
    }
    assert!(found_writing_lambda);
    Ok(())
}

#[test]
fn port_spec_bindings_facets_and_standalone_analyzer_work() -> TestRes {
    let src = r#"
inp = 0 with inStream();
out = 0 with outStream();
kv = 0 with store();

read_in() { inp }
write_out(v: int) { out.send(v); }
read_kv(k: int) { kv[k] }
write_kv(k: int, v: int) { kv.put(k, v); }
facet_reads() -> bool { read_in::readsExternal }
facet_writes() -> bool { write_out::writesExternal }
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);

    let d_ri = def_by_name(&parsed, &resolved, &interner, "read_in")?;
    assert!(typed.def_reads_external(d_ri));
    assert!(!typed.def_writes_external(d_ri));

    let d_wo = def_by_name(&parsed, &resolved, &interner, "write_out")?;
    assert!(typed.def_writes_external(d_wo));

    let d_rkv = def_by_name(&parsed, &resolved, &interner, "read_kv")?;
    assert!(typed.def_reads_external(d_rkv));

    let d_wkv = def_by_name(&parsed, &resolved, &interner, "write_kv")?;
    assert!(typed.def_writes_external(d_wkv));

    let d_fr = def_by_name(&parsed, &resolved, &interner, "facet_reads")?;
    assert_eq!(typed.def_effects(d_fr), ExternalEffects::PURE);
    let d_fw = def_by_name(&parsed, &resolved, &interner, "facet_writes")?;
    assert_eq!(typed.def_effects(d_fw), ExternalEffects::PURE);

    // Standalone `analyze_unit_effects` agrees identically with `check_unit`.
    let mut interner2 = Interner::new();
    let p2 = parse_module(FileId(1), src, &mut interner2);
    let prelude = standard_prelude_with_collections(&mut interner2);
    let r2 = resolve_unit(&p2.arena, &p2.top_decls, &interner2, &prelude);
    let standalone = analyze_unit_effects(&p2.arena, &p2.top_decls, &r2, &mut interner2);
    let d2_wo = def_by_name(&p2, &r2, &interner2, "write_out")?;
    assert!(standalone.def_writes_external(d2_wo));
    let d2_ri = def_by_name(&p2, &r2, &interner2, "read_in")?;
    assert!(standalone.def_reads_external(d2_ri));
    Ok(())
}

#[test]
fn direct_effects_cover_foreign_pure_arg_ports_fields_facets_and_expr_queries() -> TestRes {
    let src = r#"
struct Cfg { env: int }
inp = 0 with portKind(#inStream);
out = 0 with portKind(#log);

@foreign(pure: true)
ext_pure_arg(x: int) -> int;

call_ext_pure(x: int) -> int { ext_pure_arg(x) }
call_spawn() { spawn("ls") }
call_print(x: int) { print(x); }
call_fs_write(x: int) { fs.write(x); }
call_store_get(k: int) { store.get(k) }
read_m_stdin() { m.stdin }
read_inp_field() { inp.val }
read_cfg_env(c: Cfg) -> int { c.env }
read_main_args() { main::args }
read_nested_m_files() { m.sub::files }
read_inp_facet() { inp::lines }
read_pure_facet(c: Cfg) { c::files }
read_fs_idx() { fs[0] }
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);

    assert_eq!(
        typed.def_effects(def_by_name(&parsed, &resolved, &interner, "call_ext_pure")?),
        ExternalEffects::PURE
    );
    assert_eq!(
        typed.def_effects(def_by_name(&parsed, &resolved, &interner, "call_spawn")?),
        ExternalEffects::READ_WRITE
    );
    assert_eq!(
        typed.def_effects(def_by_name(&parsed, &resolved, &interner, "call_print")?),
        ExternalEffects::WRITES
    );
    assert_eq!(
        typed.def_effects(def_by_name(&parsed, &resolved, &interner, "call_fs_write")?),
        ExternalEffects::WRITES
    );
    assert_eq!(
        typed.def_effects(def_by_name(
            &parsed,
            &resolved,
            &interner,
            "call_store_get"
        )?),
        ExternalEffects::READS
    );
    assert_eq!(
        typed.def_effects(def_by_name(&parsed, &resolved, &interner, "read_m_stdin")?),
        ExternalEffects::READS
    );
    assert_eq!(
        typed.def_effects(def_by_name(
            &parsed,
            &resolved,
            &interner,
            "read_inp_field"
        )?),
        ExternalEffects::READS
    );
    assert_eq!(
        typed.def_effects(def_by_name(&parsed, &resolved, &interner, "read_cfg_env")?),
        ExternalEffects::PURE
    );
    assert_eq!(
        typed.def_effects(def_by_name(
            &parsed,
            &resolved,
            &interner,
            "read_main_args"
        )?),
        ExternalEffects::READS
    );
    assert_eq!(
        typed.def_effects(def_by_name(
            &parsed,
            &resolved,
            &interner,
            "read_nested_m_files"
        )?),
        ExternalEffects::READS
    );
    assert_eq!(
        typed.def_effects(def_by_name(
            &parsed,
            &resolved,
            &interner,
            "read_inp_facet"
        )?),
        ExternalEffects::READS
    );
    assert_eq!(
        typed.def_effects(def_by_name(
            &parsed,
            &resolved,
            &interner,
            "read_pure_facet"
        )?),
        ExternalEffects::PURE
    );
    assert_eq!(
        typed.def_effects(def_by_name(&parsed, &resolved, &interner, "read_fs_idx")?),
        ExternalEffects::READS
    );

    // Exercise `TypedUnit::expr_effects` & `TypedUnit::expr_reads_external` directly.
    let mut saw_read_expr = false;
    for (idx, eff) in typed.effects.expr_effects.iter() {
        let eid = zed_syntax::ast::ExprId(idx);
        assert_eq!(typed.expr_effects(eid), *eff);
        assert_eq!(typed.expr_reads_external(eid), eff.reads_external);
        if eff.reads_external {
            saw_read_expr = true;
        }
    }
    assert!(saw_read_expr);
    Ok(())
}

#[test]
fn scoped_ports_do_not_leak_and_main_args_matches_across_both_analyzers() -> TestRes {
    let src = r#"
struct MyObj { n: int }
struct Cfg { env: int }
struct MainArgs { stdin: [Utf8String], env: [Utf8String] }

MyObj.write(x: int) -> int { this.n + x }

fn_a_pull() {
  local x = 0 with pull();
  x
}
fn_b_pure(x: int) -> int { x + 1 }

fn_a_out() {
  local p = 0 with outStream();
  p.send(1);
}
fn_b_pure_obj(p: MyObj) {
  p.send(1);
}
fn_user_fs(fs: MyObj) -> int { fs.write(1) }

read_main_stdin(m: MainArgs) { m.stdin }
read_main_env(m: MainArgs) { m.env }
read_main_facet(m: MainArgs) { m::files }
read_cfg_env(c: Cfg) -> int { c.env }
read_record_lit() -> int {
  local r = { env: 42 };
  r.env
}
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);

    let mut interner2 = Interner::new();
    let p2 = parse_module(FileId(1), src, &mut interner2);
    let prelude2 = standard_prelude_with_collections(&mut interner2);
    let r2 = resolve_unit(&p2.arena, &p2.top_decls, &interner2, &prelude2);
    let standalone = analyze_unit_effects(&p2.arena, &p2.top_decls, &r2, &mut interner2);

    let expected = [
        ("fn_a_pull", ExternalEffects::READS),
        ("fn_b_pure", ExternalEffects::PURE),
        ("fn_a_out", ExternalEffects::WRITES),
        ("fn_b_pure_obj", ExternalEffects::PURE),
        ("fn_user_fs", ExternalEffects::PURE),
        ("read_main_stdin", ExternalEffects::READS),
        ("read_main_env", ExternalEffects::READS),
        ("read_main_facet", ExternalEffects::READS),
        ("read_cfg_env", ExternalEffects::PURE),
        ("read_record_lit", ExternalEffects::PURE),
    ];
    for (name, exp) in expected {
        let d1 = def_by_name(&parsed, &resolved, &interner, name)?;
        let d2 = def_by_name(&p2, &r2, &interner2, name)?;
        assert_eq!(typed.def_effects(d1), exp, "check_unit mismatch for {name}");
        assert_eq!(
            standalone.def_effects(d2),
            exp,
            "analyze_unit_effects mismatch for {name}"
        );
    }

    // `fn_b_pure_obj` MUST NOT bypass E_DEAD_EFFECTLESS_BLOCK due to `fn_a_out`'s `p`.
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == zed_check::E_DEAD_EFFECTLESS_BLOCK),
        "expected E_DEAD_EFFECTLESS_BLOCK on pure `fn_b_pure_obj`, got {:?}",
        typed.diags
    );
    Ok(())
}

#[test]
fn nested_closure_callback_propagation_and_mut_method_call_effects() -> TestRes {
    let src = r#"
struct Counter { n: int }

Counter.log_bump(d: int) -> Counter {
  m.stdout <- d;
  this with { n = this.n + d }
}
Counter.pure_bump(d: int) -> Counter {
  this with { n = this.n + d }
}

apply(cb: int -> int, x: int) -> int { cb(x) }
writer(x: int) -> int {
  m.stdout <- x;
  x + 1
}
pure_inc(x: int) -> int { x + 1 }

map_cb(cb: int -> int, xs: [int]) { xs.map(x -> cb(x)) }
deep_map_cb(cb: int -> int, xss: [[int]]) { xss.map(xs -> xs.map(x -> cb(x))) }
map_apply_cb(cb: int -> int, xs: [int]) { xs.map(x -> apply(cb, x)) }
store_apply_cb(cb: int -> int) -> int {
  local f = (x: int) -> apply(cb, x);
  1
}
via_alias_cb(cb: int -> int, xs: [int]) {
  local f = (x: int) -> cb(x);
  xs.map(f)
}
alias_param_cb(cb: int -> int, x: int) -> int {
  local f = cb;
  f(x)
}

call_map_cb_write(xs: [int]) { map_cb(writer, xs) }
call_map_cb_pure(xs: [int]) { map_cb(pure_inc, xs) }
call_deep_write(xss: [[int]]) { deep_map_cb(writer, xss) }
call_map_apply_write(xs: [int]) { map_apply_cb(writer, xs) }
call_store_apply_write() -> int { store_apply_cb(writer) }
call_alias_write(xs: [int]) { via_alias_cb(writer, xs) }
call_param_alias_write(x: int) -> int { alias_param_cb(writer, x) }

call_mut_write(c: Counter) {
  c*.log_bump(1);
}
call_mut_pure(c: Counter) -> int {
  local _ = c*.pure_bump(1);
  0
}
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(!typed.has_errors(), "unexpected diags: {:?}", typed.diags);

    let expected = [
        ("map_cb", ExternalEffects::PURE),
        ("deep_map_cb", ExternalEffects::PURE),
        ("map_apply_cb", ExternalEffects::PURE),
        ("store_apply_cb", ExternalEffects::PURE),
        ("call_map_cb_write", ExternalEffects::WRITES),
        ("call_map_cb_pure", ExternalEffects::PURE),
        ("call_deep_write", ExternalEffects::WRITES),
        ("call_map_apply_write", ExternalEffects::WRITES),
        ("call_store_apply_write", ExternalEffects::PURE),
        ("call_alias_write", ExternalEffects::WRITES),
        ("call_param_alias_write", ExternalEffects::WRITES),
        ("call_mut_write", ExternalEffects::WRITES),
        ("call_mut_pure", ExternalEffects::PURE),
    ];
    for (name, exp) in expected {
        let d = def_by_name(&parsed, &resolved, &interner, name)?;
        assert_eq!(typed.def_effects(d), exp, "effect mismatch for {name}");
    }
    Ok(())
}

#[test]
fn r6_r1_u11_indexed_def_decl_and_stmt_reject_empty_block_in_value_keys_and_boundaries() -> TestRes
{
    let bad_cases = [
        // Top-level `Decl::IndexedDef` value (`print`, push, `if`, `match`, `for`, user empty fn),
        // key domain, point key, boundary value, boundary key:
        "a[i in 0..<5] = { m.stdout <- 1; };",
        "a[i in 0..<5] = { print(\"hi\"); };",
        "log_it() { m.stdout <- 1; }\na[i in 0..<5] = { log_it(); };",
        "ov_log(x: int) { m.stdout <- x; }\nov_log(x: Utf8String) { m.stdout <- x; }\na[i in 0..<5] = { ov_log(i); };",
        "a[i in 0..<5] = if true { m.stdout <- 1; } else { m.stdout <- 2; };",
        "a[i in 0..<5] = match i { _ -> { m.stdout <- 1; } };",
        "a[i in 0..<5] = for j in 0..<2 { m.stdout <- j; };",
        "a[i in { m.stdout <- 1; }] = i;",
        "a[{ m.stdout <- 1; }] = 1;",
        "a[i in 0..<3] = i with a[0] = { m.stdout <- 1; };",
        "a[i in 0..<3] = i with a[{ m.stdout <- 1; }] = 0;",
        // Function-local `Stmt::IndexedDef` value, key domain, boundary value, boundary key:
        "f() -> int { a[i in 0..<5] = { m.stdout <- 1; }; 0 }",
        "f() -> int { a[i in { m.stdout <- 1; }] = i; 0 }",
        "f() -> int { a[i in 0..<3] = i with a[0] = { m.stdout <- 1; }; 0 }",
        "f() -> int { a[i in 0..<3] = i with a[{ m.stdout <- 1; }] = 0; 0 }",
    ];
    for src in bad_cases {
        let mut interner = Interner::new();
        let (parsed, _resolved, typed) = check_module_source_with_config(
            FileId(0),
            src,
            &mut interner,
            CheckConfig::UNIFORM_BLOCKS,
        );
        assert!(
            parsed.errors.is_empty(),
            "parse `{src}`: {:?}",
            parsed.errors
        );
        let codes: Vec<&str> = typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&E_EMPTY_BLOCK_VALUE),
            "expected E_EMPTY_BLOCK_VALUE for `{src}`, got {codes:?}"
        );
    }

    // Positive controls: well-formed top-level and local `IndexedDef` with value blocks,
    // exposed-record blocks, annotated bindings, and boundaries pass cleanly.
    let good_src = r#"
top_seq[i in 0..<4] = i + 1 with top_seq[-1] = 0;
top_blk[i in 0..<3] = { local t = i; t + 1 };
top_rec[i in 0..<3] = { x = i; };
top_ann[i in 0..<3] = { @doc("k") x = i; };
top_nested[i in 0..<3] = { sub[j in 0..<2] = i + j; };
top_local_decl[i in 0..<3] = { @doc("k") local y = i; y + 1 };
use_local() -> int {
  local local_seq[i in 0..<4] = i * 2 with local_seq[-1] = 1;
  local_seq[2]
}
use_form2() {
  exposed_seq[i in 0..<4] = i * 2 with exposed_seq[-1] = 1;
}
"#;
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source_with_config(
        FileId(0),
        good_src,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(
        !typed.has_errors(),
        "unexpected errors on valid IndexedDef: {:?}",
        typed.diags
    );
    Ok(())
}

#[test]
fn r6_r2_u6_indexed_def_empty_loop_and_method_sinks_rejected() -> TestRes {
    let bad_cases = [
        // Bare empty `loop` in top-level `Decl::IndexedDef` value:
        "tbl[i in 0..<4] = loop { print(\"hi\"); };",
        // Block-wrapped empty `loop` in top-level `Decl::IndexedDef` value:
        "tbl[i in 0..<4] = { loop { print(\"hi\"); }; };",
        // Empty `loop` with `local` counter only (no exposed gen vars):
        "tbl[i in 0..<4] = loop { local k = 0; while k < i; k' = k + 1; print(\"hi\"); };",
        // Empty `loop` inside boundary value and key domain:
        "tbl[i in 0..<4] = i with tbl[0] = loop { print(\"hi\"); };",
        "tbl[i in loop { print(\"hi\"); }] = i;",
        // Empty-returning builtin method sink (`send`/`emit`/`print`) bare and block-wrapped:
        "tbl[i in 0..<4] = { p.send(i); };",
        "tbl[i in 0..<4] = p.send(i);",
        "tbl[i in 0..<4] = { i.print(); };",
        // Empty-returning user method and mutating method (`empty_defs`):
        "struct Log { id: int }\nLog.write_it(x: int) { m.stdout <- x; }\ntbl[i in 0..<4] = { Log(id: 1).write_it(i); };",
        "struct Log { id: int }\nLog.write_it(x: int) { m.stdout <- x; }\ntbl[i in 0..<4] = Log(id: 1).write_it(i);",
        "struct Log { id: int }\nLog.bump(x: int) { m.stdout <- x; }\ntbl[i in 0..<4] = { Log(id: 1)*.bump(i); };",
        "struct Log { id: int }\nLog.bump(x: int) { m.stdout <- x; }\ntbl[i in 0..<4] = Log(id: 1)*.bump(i);",
    ];
    for src in bad_cases {
        let mut interner = Interner::new();
        let (parsed, _resolved, typed) = check_module_source_with_config(
            FileId(0),
            src,
            &mut interner,
            CheckConfig::UNIFORM_BLOCKS,
        );
        assert!(
            parsed.errors.is_empty(),
            "parse `{src}`: {:?}",
            parsed.errors
        );
        let codes: Vec<&str> = typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&E_EMPTY_BLOCK_VALUE),
            "expected E_EMPTY_BLOCK_VALUE for `{src}`, got {codes:?}"
        );
    }

    // Positive controls: value-yielding loop (`initial k`), value-yielding `for`, `if`,
    // and value-returning method / mutating method in top-level `Decl::IndexedDef` MUST pass!
    let good_src = r#"
struct Counter { val: int }
Counter.inc(x: int) -> int = this.val + x;
Counter.pure_bump(x: int) -> int = this.val + x;

cs[i in 0..<4] = Counter(val: i);
ok_loop[i in 0..<4] = loop { initial k = 0; while k < i; k' = k + 1; };
ok_for[i in 0..<4] = for j in 0..<2 { i + j };
ok_if[i in 0..<4] = if i > 0 { i + 1 } else { 0 };
ok_method[i in 0..<4] = Counter(val: i).inc(1);
ok_mut_method[i in 0..<4] = cs[i]*.pure_bump(1);
"#;
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source_with_config(
        FileId(0),
        good_src,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(
        !typed.has_errors(),
        "unexpected errors on value-yielding loop/for/if/method IndexedDef: {:?}",
        typed.diags
    );
    Ok(())
}

#[test]
fn r6_r2_u6_p0_2_bare_builtin_calls_boundary_helpers_and_annotated_form2() -> TestRes {
    let bad_cases = [
        "tbl[i in 0..<4] = print(\"hi\");",
        "tbl[i in 0..<4] = println(\"hi\");",
        "tbl[i in 0..<4] = i with tbl[0] = print(\"hi\");",
        "tbl[i in 0..<4] = i with tbl[0] = { log_it() { print(\"hi\"); } log_it(); };",
        "f() -> int { local a[i in 0..<4] = i with a[0] = { log_it() { print(\"hi\"); } log_it(); }; 0 }",
        "tbl[i in 0..<4] = { local inner[j in 0..<2] = i + j; print(\"hi\"); };",
        "tbl[i in 0..<4] = { @doc(\"k\") print(\"hi\"); };",
    ];
    for src in bad_cases {
        let mut interner = Interner::new();
        let (parsed, _resolved, typed) = check_module_source_with_config(
            FileId(0),
            src,
            &mut interner,
            CheckConfig::UNIFORM_BLOCKS,
        );
        assert!(
            parsed.errors.is_empty(),
            "parse `{src}`: {:?}",
            parsed.errors
        );
        let codes: Vec<&str> = typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&E_EMPTY_BLOCK_VALUE),
            "expected E_EMPTY_BLOCK_VALUE for `{src}`, got {codes:?}"
        );
    }

    let good_src = r#"
ok_ann_form2[i in 0..<4] = { @inline inner[j in 0..<2] = i + j; };
"#;
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) = check_module_source_with_config(
        FileId(0),
        good_src,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(
        !typed.has_errors(),
        "unexpected errors on valid annotated Form-2 IndexedDef: {:?}",
        typed.diags
    );
    Ok(())
}
