//! End-to-end 4-way differential parity tests (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) for `without`, `interface`, `law`, `proof`, `emit`,
//! `struct` laws, and callable `proof { ... }` trailers in both `Legacy` and
//! `DotAssign` syntax modes.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_cli_differential_with_mode, verify_differential,
    verify_differential_with_mode,
};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, mode: SyntaxMode, expected_canonical: &str) -> TestRes {
    let cfg = OracleConfig::default();
    let rep = match mode {
        SyntaxMode::Legacy => verify_differential(tag, src, &cfg)?,
        SyntaxMode::DotAssign => verify_differential_with_mode(tag, src, &cfg, mode)?,
    };
    assert_eq!(rep.kernel_canonical, expected_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, expected_canonical);
    assert_eq!(rep.jit_post_pe_canonical, expected_canonical);
    assert_eq!(rep.aot_canonical, expected_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    Ok(())
}

fn assert_cli_4way(tag: &str, src: &str, mode: SyntaxMode, expected_stdout: &str) -> TestRes {
    let cfg = OracleConfig::default();
    let rep = verify_cli_differential_with_mode(tag, src, &[], &cfg, mode)?;
    let want = expected_stdout.as_bytes();
    assert_eq!(rep.kernel_stdout.as_slice(), want, "{tag}: kernel stdout");
    assert_eq!(
        rep.jit_pre_pe_stdout.as_slice(),
        want,
        "{tag}: pre-PE JIT stdout"
    );
    assert_eq!(
        rep.jit_post_pe_stdout.as_slice(),
        want,
        "{tag}: post-PE JIT stdout"
    );
    assert_eq!(rep.aot_stdout.as_slice(), want, "{tag}: AOT ELF stdout");
    assert_eq!(rep.exit_code, 0, "{tag}: exit code");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn without_erases_cleanly_across_4way_parity_in_legacy_and_dot_assign() -> TestRes {
    let src_legacy = r#"
compute(x: int) -> int = ((x with names()) without names) + 2;

main() -> int = {
    local d = (10.0 with units("m")) without units("m");
    local n = compute(40);
    if d > 9.5 { n } else { 0 }
};
"#;
    assert_4way(
        "r9_a2_without_legacy",
        src_legacy,
        SyntaxMode::Legacy,
        "int:42",
    )?;

    let src_dot = r#"
compute(x: int) -> int {
    v = (x with order()) without order;
    v + 2
}

main() -> int {
    d = (10.0 with units("m")) without units("m");
    n = compute(40);
    if d > 9.5 { n } else { 0 }
}
"#;
    assert_4way(
        "r9_a2_without_dot",
        src_dot,
        SyntaxMode::DotAssign,
        "int:42",
    )
}

#[test]
fn spec_decls_and_proof_trailers_erase_across_4way_parity_legacy() -> TestRes {
    let src_legacy = r#"
interface Base { y: int }
interface PairLike {
    import Base,
    x: int,
    law nonneg(k: int) = x + k == k + x,
}
struct Pair {
    x: int = 20,
    law ordered() = x >= 0,
    y: int = 22,
}
law add_comm(a: int, b: int) = a + b == b + a;
local law id_law(a: int) = a == a proof { a == a }
proof { 1 == 1 }
proof add_zero(a: int) { a + 0 == a }
sum_pair(p: PairLike) -> int = p.x + p.y proof { p.x + p.y == p.y + p.x }

main() -> int = {
    local interface LocalI {
        v: int,
        law v_refl() = v == v,
    }
    local law local_ok(k: int) = k == k;
    local proof local_pr(k: int) { k == k }
    local read_li(u: LocalI) -> int = u.v;
    local p = Pair(x: 19, y: 23);
    sum_pair(p) + read_li({ v: 0 })
};
"#;
    assert_4way(
        "r9_a2_spec_legacy",
        src_legacy,
        SyntaxMode::Legacy,
        "int:42",
    )
}

#[test]
fn spec_decls_and_proof_trailers_erase_across_4way_parity_dot_assign() -> TestRes {
    let src_dot = r#"
sum_pair(p: PairLike) -> int {
    p.x + p.y
} proof {
    p.x == p.x
}

interface PairLike {
    x: int,
    y: int,
    law refl() = x == x,
}

struct Pair {
    x: int = 10,
    y: int = 32,
    law pos() = x >= 0,
}

law zero_id(a: int) = a + 0 == a;
proof triv { true }

main() -> int {
    p = Pair(x: 10, y: 32);
    sum_pair(p)
}
"#;
    assert_4way("r9_a2_spec_dot", src_dot, SyntaxMode::DotAssign, "int:42")
}

#[test]
fn emit_stmt_preserves_4way_parity_legacy_and_form0() -> TestRes {
    let src_legacy = r#"
trace_val(x: int) -> int = {
    emit x;
    x + 1
};
trace_port(x: int) -> int = {
    emit log <- x;
    x + 1
};
main() -> int = {
    local a = trace_val(40);
    trace_port(a)
};
"#;
    assert_4way(
        "r9_a2_emit_legacy",
        src_legacy,
        SyntaxMode::Legacy,
        "int:42",
    )?;

    let src_dot = r#"
side_sink(x: int) {
    v = x + 1;
    emit v;
}
main() -> int {
    side_sink(41);
    42
}
"#;
    assert_4way("r9_a2_emit_dot", src_dot, SyntaxMode::DotAssign, "int:42")
}

#[test]
fn emit_stmt_captures_and_forward_interface_4way_parity() -> TestRes {
    let src_dot_port = r#"
main() -> int {
    base = 40;
    nested = { inner: { val: 1 } };
    upd = nested with { inner.val = 2 };
    local_emit(k: int) -> int {
        u = (k with names()) without names;
        emit u;
        u
    }
    local_port(k: int) -> int {
        emit stream <- k;
        k
    }
    cap_fn = (d: int) -> {
        emit base;
        ((base with names()) without names) + d
    };
    cap_port = (d: int) -> {
        emit stream <- base;
        d
    };
    r0 = local_emit(cap_fn(upd.inner.val));
    local_port(cap_port(r0))
}
"#;
    assert_4way(
        "r9_a2_emit_dot_port",
        src_dot_port,
        SyntaxMode::DotAssign,
        "int:42",
    )?;

    let src_order_and_for = r#"
interface Child { import Parent, y: int }
interface Parent { x: int }
sum_child(c: Child) -> int = c.x + c.y;

main() -> int {
    v = 39;
    emit get_v();
    get_v() -> int = v;
    xs = for i in 0..<3 {
        emit i;
        i
    };
    sum_child({ x: v, y: xs.len() })
}
"#;
    assert_4way(
        "r9_a2_order_for_fwd_iface",
        src_order_and_for,
        SyntaxMode::DotAssign,
        "int:42",
    )
}

#[test]
fn emit_stdio_in_for_and_loop_preserves_4way_stdout_parity() -> TestRes {
    let src_for = r#"
f_tag(i: int) -> Utf8String = if i == 0 { "F0\n" } else if i == 1 { "F1\n" } else { "F2\n" };
main(m: MainArgs) {
    for i in 0..<3 {
        emit m.stdout <- f_tag(i);
    };
}
"#;
    assert_cli_4way(
        "r9_a2_for_emit_stdout",
        src_for,
        SyntaxMode::DotAssign,
        "F0\nF1\nF2\n",
    )?;

    let src_loop_port = r#"
l_tag(i: int) -> Utf8String = if i == 0 { "L0\n" } else if i == 1 { "L1\n" } else { "L2\n" };
main(m: MainArgs) {
    loop i {
        while i < 3;
        emit m.stdout <- l_tag(i);
    };
}
"#;
    assert_cli_4way(
        "r9_a2_loop_emit_stdout",
        src_loop_port,
        SyntaxMode::DotAssign,
        "L0\nL1\nL2\n",
    )?;

    let src_loop_val = r#"
v_tag(k: int) -> Utf8String = if k == 0 { "V0\n" } else { "V1\n" };
main(m: MainArgs) {
    loop i {
        while i < 2;
        emit {
            emit m.stdout <- v_tag(i);
            i
        };
    };
}
"#;
    assert_cli_4way(
        "r9_a2_loop_emit_val",
        src_loop_val,
        SyntaxMode::DotAssign,
        "V0\nV1\n",
    )
}

#[test]
fn emit_stdio_loops_thread_guards_barriers_and_legacy_pushes_4way() -> TestRes {
    let src_threaded = r#"
tag(i: int) -> Utf8String = if i == 0 { "0" } else if i == 1 { "1" } else { "2" };
main(m: MainArgs) {
    m.stdout <- "[";
    for i in 0..<3 where i != 1 {
        if i == 2 {
            emit m.stdout <- "!";
        };
        emit m.stdout <- tag(i);
    };
    loop i {
        if i == 2 { break; };
        emit m.stdout <- tag(i);
        until i == 3;
    };
    m.stdout <- "]\n";
}
"#;
    assert_cli_4way(
        "r9_a2_loop_for_threaded",
        src_threaded,
        SyntaxMode::DotAssign,
        "[0!201]\n",
    )?;

    let src_legacy_and_skip = r#"
may_arr(ok: bool) -> [int] | #bad = if ok { [0, 1] } else { #bad };
t_str(i: int) -> Utf8String = if i == 0 { "A" } else { "B" };
main(m: MainArgs) -> () = {
    _ = for i in may_arr(true) {
        local helper(k: int = 0) -> int = k + 1;
        local lam = (x: int) -> x + helper();
        m.stdout <- t_str(i);
        lam(i)
    };
    ()
};
"#;
    assert_cli_4way(
        "r9_a2_for_legacy_iter_guard",
        src_legacy_and_skip,
        SyntaxMode::Legacy,
        "AB",
    )
}
