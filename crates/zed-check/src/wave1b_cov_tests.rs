//! Wave 1B coverage tests for `zed-check` modules (`effects::idempotent_wire`,
//! `elab::lower_stream`, `elab::lower_ports`, `ffi::wire_handles_flow`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use crate::check_unit;
use crate::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use crate::{
    E_IDEMPOTENT_WRITE_CONTRACT, E_RESOURCE_MISSING_CLOSE, E_RESOURCE_NON_IDEMPOTENT_CLOSE,
};

type TestRes = Result<(), Box<dyn Error>>;

fn run_check(
    src: &str,
) -> (
    Interner,
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    crate::env::TypedUnit,
) {
    let mut syms = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut syms, SyntaxMode::Legacy);
    let mut prel = PreludeConfig::standard(&mut syms);
    for &nm in crate::prelude_seed_ports::PORT_PRELUDE_FUNCS {
        prel.add_func(syms.intern(nm));
    }
    for dom in [
        "stdin", "fs", "clock", "net", "proc", "log", "store", "policy",
    ] {
        let _ = syms.intern(dom);
    }
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &syms, &prel);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut syms,
        Some(src),
    );
    (syms, parsed, resolved, typed)
}

#[test]
fn idempotent_wire_contracts_resources_and_resilience_edges() {
    let src = r#"
@foreign("libc", "put_raw")
@idempotentWrite
foreign_put(x: int) -> int;

@idempotentWrite
struct MarkerOnly { x: int }

impure_write(path: String, data: String) -> unit | #ioError = writeFile(path, data);

@idempotentWrite
bad_decl(p: String) -> unit | #ioError = impure_write(p, "hi");

@resource
interface ResNoClose {
    handle: int,
}

@resource
interface ResWithClose {
    handle: int,
    close: () -> unit,
}

@resource
struct ResStruct {
    id: int,
}

ResStruct.close(self: ResStruct) -> unit | #ioError = impure_write("x", "y");

struct NonRes {
    id: int,
}

NonRes.close(self: NonRes) -> unit = ();

@resource
not_struct_or_iface(x: int) -> int = x;

test_exprs(p: String) -> unit | #ioError = {
    local a = @idempotentWrite impure_write(p, "a");
    local b = @idempotentWrite { impure_write(p, "b") };
    local c = @idempotentWrite (() -> impure_write(p, "c"));
    local d = retry(() -> impure_write(p, "d"));
    local e = retry(impure_write(p, "e"), key: "k1");
    local f = hedge(() -> impure_write(p, "f"));
    local g = hedge(impure_write(p, "g"), idempotencyKey: "k2");
    local h = retry();
    local empty_b = @idempotentWrite {};
    ()
};

main() -> int = 0;
"#;
    let (_syms, _parsed, _resolved, typed) = run_check(src);
    let codes: Vec<&str> = typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(codes.contains(&E_IDEMPOTENT_WRITE_CONTRACT));
    assert!(codes.contains(&E_RESOURCE_MISSING_CLOSE));
    assert!(codes.contains(&E_RESOURCE_NON_IDEMPOTENT_CLOSE));
}

#[test]
fn lower_ports_and_prelude_builtins_cover_zir_and_kernel_paths() -> TestRes {
    let src = r#"
use_all(a: int, b: int, s: String, raw: Bytes) -> int = {
    local m1 = min(a, b);
    local m2 = max(a, b);
    local c1 = from_codepoint(65);
    local c2 = str_from_bytes(raw) else _ -> "";
    local t = now() else _ -> 0;
    @after(t) local w = wallTime() else _ -> 0;
    @after(w) local ex = fileExists("none") else _ -> false;
    abs(m1 - m2) + len(s) + len(c1) + len(c2) + (if ex then 1 else 0) + (t - t) + (w - w)
};

main() -> int = 1;
"#;
    let (syms, parsed, resolved, typed) = run_check(src);
    assert!(!typed.has_errors(), "{:?}", typed.diags);
    let zir = lower_unit_to_zir(&parsed.arena, &parsed.top_decls, &resolved, &typed, &syms)?;
    assert!(!zir.0.funcs.is_empty());
    let _kern = lower_unit_to_kernel(&parsed.arena, &parsed.top_decls, &resolved, &typed, &syms)?;

    // Direct check of `expr_contains_port_op` across AST nodes (positive and negative).
    let mut hits = 0usize;
    for raw in 0..parsed.arena.expr_count() {
        if crate::elab::lower_ports::expr_contains_port_op(
            &parsed.arena,
            zed_syntax::ast::ExprId(raw as u32),
            &syms,
        ) {
            hits += 1;
        }
    }
    assert!(hits >= 1);
    Ok(())
}

#[test]
fn lower_stream_punned_and_error_paths() {
    let mut syms = Interner::new();
    let s_sym = syms.intern("s");
    let bad_expr = zed_syntax::ast::Expr::Int(s_sym);
    let mut work = Vec::new();
    let plan = crate::stream_ops::StreamOpPlan {
        kind: crate::stream_ops::StreamOpKind::StreamWindow,
        is_method: false,
        static_arg1: None,
        static_arg2: None,
    };
    assert!(
        crate::elab::lower_stream::enter_kstream_op(plan, bad_expr, Span::synthetic(), &mut work)
            .is_err()
    );
    let call_with_pun = zed_syntax::ast::Expr::Call {
        callee: zed_syntax::ast::ExprId(0),
        args: vec![zed_syntax::ast::CallArg {
            label: Some(s_sym),
            value: None,
            span: Span::synthetic(),
        }],
    };
    assert!(
        crate::elab::lower_stream::enter_kstream_op(
            plan,
            call_with_pun,
            Span::synthetic(),
            &mut work
        )
        .is_ok()
    );
    assert!(!work.is_empty());
}

#[test]
fn wire_handles_flow_covers_branches_unary_binary_else_and_local_bind() {
    let src = r#"
@foreign("libc", "acq_h")
@mustConsume(release: "rel_h")
acq_h() -> int;

@foreign("libc", "rel_h")
rel_h(h: int) -> int;

@foreign("libc", "rel_unless")
rel_unless(h: int) -> int | #busy;

@foreign("libc", "use_h")
use_h(h: int) -> int;

flow_probe(flag: bool) -> int = {
    local h = @pure acq_h();
    local _u = -(use_h(h) + 1);
    if flag then {
        rel_h(h)
    } else {
        rel_unless(h) else #busy -> rel_h(h)
    }
};

main() -> int = 0;
"#;
    let (_syms, _parsed, _resolved, _typed) = run_check(src);
}
