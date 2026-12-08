//! Regression and soundness test suite for `R6-R9-W1` (`@erased` slice of
//! `R6-R9-U1` and all four items of `R6-R9-U2`):
//! 1. `Expr::Without` + `Stmt::Emit` soundness in `@erased`.
//! 2. Structural `Type::Record` width-subtyping coercion and `LiteralRecord`
//!    precision.
//! 3. Lexical `DeclId`-keyed `Decl::TypeAlias` tracking (both soundness and
//!    zero cross-scope false positives).
//! 4. Declaration-site struct-default capture snapshots and left-to-right
//!    flattened earlier sibling fields in `PurityScanner`.
//! 5. Unbounded visited-guarded `expr_references_any_sym` (zero `MAX_SCAN`
//!    cutoff) and linear `O(S + K)` out-of-order prefix `emit_block_origin_frames`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::erased::{
    E_ERASED_IMPURE_EXPR, E_ERASED_RUNTIME_READ, ErasedUnitReport, check_unit_erased,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

const HDR: &str = r#"
impure_helper() -> int = { out <- 1; 7 };
pure_helper() -> int = 1;
pure_id_i(x: int) -> int = x;
run(cb: () -> int) -> int = cb();
"#;

fn assert_type_valid(label: &str, src: &str) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "[{label}] parse: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "[{label}] resolve: {:?}",
        resolved.errors
    );
    assert!(
        typed.diags.as_slice().is_empty(),
        "[{label}] typecheck: {:?}",
        typed.diags
    );
}

fn check_erased_src(src: &str) -> ErasedUnitReport {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    check_unit_erased(&parsed.arena, &parsed.top_decls, &interner)
}

fn count_code(rep: &ErasedUnitReport, code: &str) -> usize {
    rep.refusals.iter().filter(|r| r.code() == code).count()
}

#[test]
fn r6_r9_u1_without_and_emit_erased_soundness() -> TestRes {
    let impure_without = format!(
        "{HDR}
@erased ghost_fn() -> int = impure_helper() without names;
@erased ghost_emit() -> int = {{ emit 1; 0 }};
"
    );
    assert_type_valid("u1_impure_without_emit", &impure_without);
    assert_eq!(
        count_code(&check_erased_src(&impure_without), E_ERASED_IMPURE_EXPR),
        2
    );

    let read_without = r#"
@erased ghost: int = 0;
@erased(ghost)
struct S { ghost: int = 1, val: int = 2 }
leak_tail(s: S) -> int = s.ghost without names;
leak_recv(s: S) -> int = (s without names).ghost;
leak_blk(s: S) -> int = ({ local x = s without names; x }).ghost;
"#;
    assert_type_valid("u1_read_without", read_without);
    assert_eq!(
        count_code(&check_erased_src(read_without), E_ERASED_RUNTIME_READ),
        3
    );

    let ok_without = r#"
@erased ghost: int = 0;
@erased(ghost)
struct S { ghost: int = 1, val: int = 2 }
ok_recv(s: S) -> int = (s without names).val;
ok_blk(s: S) -> int = ({ local x = s without names; x }).val;
"#;
    assert_type_valid("u1_ok_without", ok_without);
    assert!(check_erased_src(ok_without).is_ok());
    Ok(())
}

#[test]
fn r6_r9_u1_without_args_emit_keys_and_ret_origin() -> TestRes {
    let src = format!(
        "{HDR}
emit_fn() -> int = {{ emit 1; 0 }};
@erased call_emit_fn() -> int = emit_fn();
@erased emit_with_key() -> int = {{ emit out[0] <- 1; 0 }};
@erased without_arg_impure(x: int) -> int = x without units(impure_helper());
@erased without_arg_pun(x: int, cb: () -> int) -> int = x without units(cb:);
ret_in_without() -> int = {{
    local f = {{ ({{ return impure_helper; 0 }}) without names; pure_helper }};
    @erased local _g = f();
    0
}};
ret_in_emit() -> int = {{
    local f = {{ emit ({{ return impure_helper; 0 }}); pure_helper }};
    @erased local _g = f();
    0
}};
"
    );
    let rep = check_erased_src(&src);
    assert!(
        count_code(&rep, E_ERASED_IMPURE_EXPR) >= 6,
        "expected >= 6 impure refusals across without-args/emit/ret-origin: {:?}",
        rep.refusals
    );
    Ok(())
}

#[test]
fn r6_r9_u2_structural_record_width_subtyping_bypass() -> TestRes {
    let bypass = r#"
@erased
secret: int = 0;
@erased(secret)
struct Ghost { secret: int, pub_v: int }

leak_local() -> int = {
    local g = Ghost(secret: 42, pub_v: 1);
    local r: { secret: int, pub_v: int } = g;
    r.secret
};

leak_param(r: { secret: int }) -> int = r.secret;

main() -> (int, int) = (
    leak_local(),
    leak_param(Ghost(secret: 77, pub_v: 2)),
);
"#;
    assert_type_valid("u2_b1_bypass", bypass);
    let rep = check_erased_src(bypass);
    assert!(
        count_code(&rep, E_ERASED_RUNTIME_READ) >= 4,
        "leak_local (coerce + read), leak_param (read), and call-site pass must refuse: {:?}",
        rep.refusals
    );

    let coerce_only = r#"
@erased
secret: int = 0;
@erased(secret)
struct Ghost { secret: int, pub_v: int }

coerce_bind() -> int = {
    local g = Ghost(secret: 42, pub_v: 1);
    local r: { secret: int, pub_v: int } = g;
    r.pub_v
};

id_rec(r: { secret: int }) -> int = 0;
coerce_pass() -> int = id_rec(Ghost(secret: 77, pub_v: 2));
"#;
    assert_type_valid("u2_b1_coerce_only", coerce_only);
    assert_eq!(
        count_code(&check_erased_src(coerce_only), E_ERASED_RUNTIME_READ),
        2
    );
    Ok(())
}

#[test]
fn r6_r9_u2_structural_record_literal_and_safe_projection_controls() -> TestRes {
    let controls = r#"
@erased
secret: int = 0;
@erased(secret)
struct Ghost { secret: int, pub_v: int }

ok_lit_direct() -> int = ({ secret: 1 }).secret;
ok_lit_local() -> int = { local r = { secret: 1 }; r.secret };
ok_lit_annot() -> int = { local r: { secret: int } = { secret: 1 }; r.secret };
ok_lit_with() -> int = { local r = { secret: 1 } with { secret = 2 }; r.secret };
ok_lit_match() -> int = match { secret: 1 } { { secret: x } -> x };
ok_width_proj() -> int = {
    local g = Ghost(secret: 42, pub_v: 1);
    local r: { pub_v: int } = g;
    r.pub_v
};
safe_param(r: { pub_v: int }) -> int = r.pub_v;
ok_safe_call() -> int = safe_param(Ghost(secret: 77, pub_v: 2));
@erased
ok_spec_coerce(g: Ghost) -> int = {
    local r: { secret: int } = g;
    r.secret
};
"#;
    assert_type_valid("u2_b1_controls", controls);
    let rep = check_erased_src(controls);
    assert!(
        rep.is_ok(),
        "literal records and safe non-erased projections must have 0 refusals: {:?}",
        rep.refusals
    );
    Ok(())
}

#[test]
fn r6_r9_u2_structural_record_coercion_all_sites() -> TestRes {
    let all_sites = r#"
@erased
secret: int = 0;
@erased(secret)
struct Ghost { secret: int = 0, pub_v: int = 1 }
type SRec = { secret: int };
type SRecAnd = SRec & { pub_v: int };
struct Holder { r: { secret: int } = Ghost() }
struct Consumer { v: int = 0 }
Consumer.take(r: { secret: int }) -> int = 0;
top_r: { secret: int } = Ghost();
fn_ret(g: Ghost) -> SRec = g;
fn_ret_stmt(g: Ghost) -> SRec = { return g; };
fn_def(r: SRec = Ghost()) -> int = 0;
take_named(a: int, r: SRec) -> int = a;
exercise(g: Ghost, c: Consumer) -> int = {
    local r = g;
    local _a = take_named(1, r:);
    local _b = take_named(r: g, a: 1);
    local _c = ((x: SRec) -> 0)(g);
    local _d = Holder(g);
    local _e = Holder(r: g);
    local _f: Holder = { r: g };
    local _g: Holder = { r: };
    local _h = c.take(g);
    local _i: SRecAnd = g;
    local _j = loop { initial lr: SRec = g; break; };
    local _k = match g { (m is { secret: int }) -> 0, _ -> 1 };
    k(x: SRec) -> int = 0;
    nested_ret(x: Ghost) -> SRec = x;
    local _l = k(g);
    local _m = nested_ret(g);
    _a + _b + _c + _h + _k + _l
};
"#;
    let rep = check_erased_src(all_sites);
    assert!(
        count_code(&rep, E_ERASED_RUNTIME_READ) >= 15,
        "all structural record coercion sites must emit E_ERASED_RUNTIME_READ: {:?}",
        rep.refusals
    );
    Ok(())
}

#[test]
fn r6_r9_u2_lexical_decl_id_type_aliases_sound_and_precise() -> TestRes {
    // Lexical alias soundness: block-local and shadowed-top struct type aliases must fail closed.
    let case_2a = format!(
        "{HDR}
struct Boxed {{ v: int }}

case_block_local() -> int = {{
    struct Inner {{ cb: () -> int }}
    type InnerAlias = Inner;
    k(x: InnerAlias) -> int = {{ @erased local _g = run(x.cb); 0 }};
    k(Inner(cb: impure_helper))
}};

case_shadowed_top() -> int = {{
    struct Boxed {{ cb: () -> int }}
    type BoxedAlias = Boxed;
    k(x: BoxedAlias) -> int = {{ @erased local _g = run(x.cb); 0 }};
    k(Boxed(cb: impure_helper))
}};
"
    );
    assert_type_valid("u2_b2_2a", &case_2a);
    let rep_2a = check_erased_src(&case_2a);
    assert!(
        count_code(&rep_2a, E_ERASED_IMPURE_EXPR) >= 2,
        "2A must emit >= 2 E_ERASED_IMPURE_EXPR refusals: {:?}",
        rep_2a.refusals
    );

    // Lexical alias isolation: unrelated block-local `type T = () -> int` must NOT poison `type T = int`.
    let case_2b = r#"
other_scope() -> int = { type T = () -> int; 0 };
use_val(f: () -> int) -> int = f();
use_val(n: int) -> int = n;

clean_scope() -> int = {
    type T = int;
    k(x: T) -> int = { @erased local _g = use_val(x); x };
    k(42)
};
"#;
    assert_type_valid("u2_b2_2b", case_2b);
    let rep_2b = check_erased_src(case_2b);
    assert_eq!(
        count_code(&rep_2b, E_ERASED_IMPURE_EXPR),
        0,
        "2B must emit 0 false refusals: {:?}",
        rep_2b.refusals
    );
    Ok(())
}

#[test]
fn r6_r9_u2_chained_and_block_type_aliases() -> TestRes {
    let chained = format!(
        "{HDR}
@erased
secret: int = 0;
@erased(secret)
struct Ghost {{ secret: int = 0, v: int = 1 }}
type GhostAlias = Ghost;
type GhostArr = [GhostAlias];

leak_arr_alias(xs: GhostArr) -> int | #outOfBounds = xs[0].secret;

chained_alias() -> int = {{
    struct Inner {{ cb: () -> int }}
    type A = Inner;
    type B = A;
    struct Holder {{ f: B }}
    k(h: Holder) -> int = {{ @erased local _g = run(h.f.cb); 0 }};
    k(Holder(f: Inner(cb: impure_helper)))
}};

block_recv_alias() -> int = {{
    local x = {{
        struct Loc {{ cb: () -> int }}
        type LA = Loc;
        local v: LA = Loc(cb: impure_helper);
        v
    }};
    @erased local _g = run(x.cb);
    0
}};
"
    );
    assert_type_valid("u2_b2_chained", &chained);
    let rep = check_erased_src(&chained);
    assert!(count_code(&rep, E_ERASED_RUNTIME_READ) >= 1);
    assert!(count_code(&rep, E_ERASED_IMPURE_EXPR) >= 2);
    Ok(())
}

#[test]
fn r6_r9_u2_declaration_site_capture_snapshots() -> TestRes {
    // Capture snapshot (local impure): known-impure local `cb` shadowed by pure lambda before `S()`.
    let case_3a1 = format!(
        "{HDR}
f() -> int = {{
    local cb = impure_helper;
    struct S {{ x: int = cb() }}
    {{ local cb = () -> 1; @erased local _g = S().x; cb() }}
}};
"
    );
    assert_type_valid("u2_b3_3a1", &case_3a1);
    assert!(count_code(&check_erased_src(&case_3a1), E_ERASED_IMPURE_EXPR) >= 1);

    // Capture snapshot (outer param): outer param callback `cb` shadowed by pure lambda before `S()`.
    let case_3a2 = format!(
        "{HDR}
f(cb: () -> int) -> int = {{
    struct S {{ x: int = cb() }}
    {{ local cb = () -> 1; @erased local _g = S().x; cb() }}
}};
"
    );
    assert_type_valid("u2_b3_3a2", &case_3a2);
    assert!(count_code(&check_erased_src(&case_3a2), E_ERASED_IMPURE_EXPR) >= 1);

    // Capture snapshot (inherited @erased default): inherited `@erased(x)` default capture shadowed before `Sub`.
    let case_3b = format!(
        "{HDR}
@erased x: int = 0;
f() -> int = {{
    local cb = impure_helper;
    struct Base {{ x: int = cb() }}
    {{ local cb = () -> 1; @erased(x) struct Sub {{ import Base, v: int = 0 }}
    Sub().v + cb() }}
}};
"
    );
    assert_type_valid("u2_b3_3b", &case_3b);
    assert!(count_code(&check_erased_src(&case_3b), E_ERASED_IMPURE_EXPR) >= 1);
    Ok(())
}

#[test]
fn r6_r9_u2_capture_snapshots_inherited_stored_and_pure_control() -> TestRes {
    let extra_bad = format!(
        "{HDR}
@erased x: int = 0;
inherited_ctor_shadow() -> int = {{
    local cb = impure_helper;
    struct Base {{ x: int = cb() }}
    {{ local cb = () -> 1; struct Sub {{ import Base, v: int = 0 }}
    @erased local _g = Sub().x; cb() }}
}};
stored_arrow_shadow() -> int = {{
    local cb = impure_helper;
    struct S {{ g: () -> int = cb }}
    {{ local cb = () -> 1; @erased local _r = (S().g)(); cb() }}
}};
top_impure_shadow() -> int = {{
    struct Base {{ x: int = impure_helper() }}
    {{ local impure_helper = () -> 1; @erased(x) struct Sub {{ import Base, v: int = 0 }}
    Sub().v + impure_helper() }}
}};
"
    );
    assert_type_valid("u2_b3_extra_bad", &extra_bad);
    assert!(count_code(&check_erased_src(&extra_bad), E_ERASED_IMPURE_EXPR) >= 3);

    let pure_snapshot_ctrl = format!(
        "{HDR}
f() -> int = {{
    local cb = pure_helper;
    struct S {{ x: int = cb() }}
    {{ local cb = impure_helper; @erased local _g = S().x; cb() }}
}};
"
    );
    assert_type_valid("u2_b3_pure_ctrl", &pure_snapshot_ctrl);
    assert_eq!(
        count_code(&check_erased_src(&pure_snapshot_ctrl), E_ERASED_IMPURE_EXPR),
        0
    );
    Ok(())
}

#[test]
fn r6_r9_u2_sibling_fields_shadow_outer_params_and_top_impure() -> TestRes {
    // Sibling field shadowing: earlier sibling `x: int = 1` shadows outer param `x: () -> int`.
    let case_3c = format!(
        "{HDR}
f(x: () -> int) -> int = {{
    struct S {{ x: int = 1, y: int = pure_id_i(x) }}
    @erased local _g = S().y;
    0
}};
impure_top_x() -> int = {{ out <- 1; 7 }};
struct TopShadow {{ impure_top_x: int = 1, y: int = pure_id_i(impure_top_x) }}
use_top() -> int = {{ @erased local _g = TopShadow().y; 0 }};
"
    );
    assert_type_valid("u2_b3_3c", &case_3c);
    let rep = check_erased_src(&case_3c);
    assert!(
        rep.is_ok(),
        "sibling fields shadowing outer param/top impure must have 0 false refusals: {:?}",
        rep.refusals
    );
    let imp_sib = format!(
        "{HDR}
g(x: () -> int) -> int = {{
    struct Base {{ x: int = 1 }}
    struct Sub {{ import Base, y: int = pure_id_i(x) }}
    @erased local _g = Sub().y;
    0
}};
"
    );
    assert!(check_erased_src(&imp_sib).is_ok());
    Ok(())
}

#[test]
fn r6_r9_u2_unbounded_sym_scan_and_block_origin_prefix_order() -> TestRes {
    // > 80 AST nodes in match arm without referencing binder `q` (no MAX_SCAN = 64 cutoff!).
    let mut big_sum = String::from("1");
    for _ in 0..80 {
        let _ = write!(big_sum, " + 1");
    }
    let clean_big = format!(
        "{HDR}
f() -> int = {{
    local g = match impure_helper {{
        q -> {{ local _s = {big_sum}; pure_helper }}
    }};
    @erased local _r = g();
    0
}};
"
    );
    assert_type_valid("u2_n6_clean_big", &clean_big);
    assert_eq!(
        count_code(&check_erased_src(&clean_big), E_ERASED_IMPURE_EXPR),
        0,
        "match arm > 64 nodes not referencing binder `q` must have 0 false refusals"
    );

    let ref_big = format!(
        "{HDR}
f() -> int = {{
    local g = match impure_helper {{
        q -> {{ local _s = {big_sum}; q }}
    }};
    @erased local _r = g();
    0
}};
"
    );
    assert_type_valid("u2_n6_ref_big", &ref_big);
    assert!(
        count_code(&check_erased_src(&ref_big), E_ERASED_IMPURE_EXPR) >= 1,
        "match arm > 64 nodes referencing binder `q` at end must refuse"
    );

    // Out-of-order prefix levels in `emit_block_origin_frames`:
    // tail `a` resolves to `pfx = 1` (first `S`), after `pfx = 2` shadows `S`.
    let out_of_order = format!(
        "{HDR}
f() -> int = {{
    local res = {{
        struct S1 {{ cb: () -> int = impure_helper }}
        local a = S1();
        struct S2 {{ cb: () -> int = pure_helper }}
        local _b = S2();
        a
    }};
    @erased local _r = (res.cb)();
    0
}};
"
    );
    assert_type_valid("u2_b4_out_of_order", &out_of_order);
    assert!(count_code(&check_erased_src(&out_of_order), E_ERASED_IMPURE_EXPR) >= 1);
    Ok(())
}

#[test]
fn r6_r9_cov_type_scope_cycles_and_edge_branches() -> TestRes {
    let src = format!(
        "{HDR}
type CycA = CycB;
type CycB = CycA;
type DiffRec = {{ v: int }} \\ int;
type UnionRec = {{ v: int }} | int;
type GenericWrap(positional T) = (T, [T], !T, int[0..=10], #ok(T), {{ f: T }}, T -> T);
struct ImpDef {{ v: int = impure_helper() }}
type ImpDefAlias = ImpDef;
struct EdgeStruct {{ a: CycA, b: [CycA], c: GenericWrap(int) }}
make_imp_alias() -> ImpDefAlias = ({{}} without names);
@erased use_imp_alias() -> ImpDefAlias = make_imp_alias();
cov_blocks(x: int) -> int = {{
    type LocCyc = LocCyc;
    local _a = {{
        type LocArr = [EdgeStruct];
        initial arr: LocArr = [EdgeStruct()];
        local c: LocCyc = x;
        local d: [LocCyc] = [];
        arr[0]
    }};
    local _m1 = match impure_helper {{ q -> x with units(q:) }};
    local _m2 = match impure_helper {{ q -> x without units(q:) }};
    local _u: UnionRec = {{ v: 1 }};
    local _df: DiffRec = {{ v: 1 }};
    0
}};
"
    );
    let rep = check_erased_src(&src);
    assert!(count_code(&rep, E_ERASED_IMPURE_EXPR) >= 1);
    Ok(())
}

#[test]
fn r6_r9_cov_recv_pat_iife_and_overloads() -> TestRes {
    let src = format!(
        "{HDR}
@erased
secret: int = 0;
@erased(secret)
struct Ghost {{ secret: int = 0, v: int = 1 }}
struct BoxG {{ g: Ghost = Ghost() }}
BoxG.dup() -> BoxG = this;
BoxG.dup(x: int) -> int = x;
BoxG.clash() -> BoxG = this;
clash() -> int = 0;
ov_fn() -> Ghost = Ghost();
ov_fn(x: int) -> int = x;
pure_op(a: () -> int, b: () -> int) -> int = 0;

exercise_cov(xs: [Ghost], g: Ghost, x: int, cb: () -> int) -> int = {{
    local _l1 = match xs {{ [h, ..rest] -> h.secret, _ -> 0 }};
    local _l2 = match g {{ Ghost(secret:) -> secret }};
    local _l3 = match x {{ (f is (() -> int)) -> {{ @erased local _e = f(); 0 }}, _ -> 0 }};
    local _l4 = match impure_helper {{ (f is (() -> int)) -> {{ @erased local _e = f(); 0 }}, _ -> 0 }};
    local _i1 = ((a: int = 1, r: {{ secret: int }} = Ghost()) -> a)();
    local _i2 = ((a: int) -> a)();
    local _s1 = {{ initial n = x; n }};
    local _s2 = {{ return 1; }};
    local _s3 = {{ {{ g }} }}.v;
    local _lp = loop t {{ initial f: () -> int = x; break; }};
    @erased g.secret;
    local _er_ret = {{ @erased local _r = {{ return 0; }}; 0 }};
    @erased local _inf = cb ~pure_op~ cb;
    _l1 + _l2 + _l3 + _l4 + _i1 + _i2 + _s1 + _s2 + _s3 + _lp + _er_ret
}};
"
    );
    let rep = check_erased_src(&src);
    assert!(count_code(&rep, E_ERASED_RUNTIME_READ) >= 3);
    assert!(count_code(&rep, E_ERASED_IMPURE_EXPR) >= 3);
    Ok(())
}

#[test]
fn r6_r9_cov_block_ret_origin_and_nested_pats() -> TestRes {
    let src = format!(
        "{HDR}
struct CbBox {{ cb: () -> int = pure_helper }}
struct ImpD {{ v: int = impure_helper() }}
type CycX = CycY;
type CycY = CycX;
CbBox.imp_m() -> int = impure_helper();

exercise_ret_and_pats(b: CbBox, xs: [int], flag: bool) -> int = {{
    local _cy: CycX = {{}};
    local _id1: ImpD = if flag {{ ({{}}) }} else {{ ({{ v: 1 }}) }};
    local _id2: ImpD = match flag {{ true -> ({{}}), _ -> ({{ v: 1 }}) }};
    local _id3: ImpD = (({{}}) else #err -> ({{ v: 1 }}));
    local S = b;
    local _shadow_blk = {{ struct S {{ v: int = 1 }} S() }};
    local _empty_blk = {{}};
    local _ret_ctrl = {{
        local _a = if flag {{ return impure_helper; 0 }} else {{ 1 }};
        local _b = match flag {{ true where flag -> {{ return impure_helper; }}, _ -> 0 }};
        local _c = (0 else #e -> {{ return impure_helper; }});
        local _d = for i in xs where i > 0 {{ return impure_helper; i }};
        local _e = (() -> 1);
        @note(1) local _f = 1;
        initial k = 0;
        return pure_helper;
    }};
    local _mut_orig = xs*.push(1);
    local _m_orig = b.imp_m();
    local _iife_imp = (() -> {{ out <- 1; 1 }})();
    local _p1 = match b {{ {{ cb: q }} -> q, (q is (() -> int)) -> q, #tag(q, k: p) -> q, CbBox(cb:) -> cb }};
    local _p2 = (b else #ok(k:) -> b);
    local _p3 = match b {{ CbBox(cb:) -> b }};
    local _lp2 = loop {{ @note(1) local _x = 1; out <- 1; break; }};
    CbBox.nested_m() -> int = 1;
    @erased local _call_ret = _ret_ctrl();
    @erased local _call_mut = _mut_orig;
    @erased local _call_m = _m_orig;
    @erased local _call_iife = _iife_imp;
    @erased local _call_p1 = _p1();
    S.v
}};
"
    );
    let rep = check_erased_src(&src);
    assert!(count_code(&rep, E_ERASED_IMPURE_EXPR) >= 3);
    Ok(())
}

#[test]
fn r6_r9_cov_nested_push_empty_block_and_atoms() -> TestRes {
    let src = format!(
        "{HDR}
struct ImpD {{ v: int = impure_helper() }}
ret_imp_d() -> ImpD = {{ return {{}}; }};
cov_more(flag: bool, cb: () -> int) -> int = {{
    local _eb: ImpD = if flag {{}};
    local _eb_o = if flag {{}};
    local _blk_push = {{
        @note(1) out[0] <- 1;
        @note(1) 1;
        initial grid[i in 0..<2] = 0;
        cb
    }};
    local _m_atom = match impure_helper {{ #tag(q, k: p) -> q }};
    local _m_push = match impure_helper {{
        q -> {{
            type LocT = int;
            @note(1) out[0] <- 1;
            @note(1) a[0] = 1 with a[i in 0..<1] = q();
            q
        }}
    }};
    @erased local _r1 = _blk_push();
    @erased local _r2 = _m_atom();
    @erased local _r3 = _m_push();
    @erased local _r4 = ret_imp_d();
    0
}};
"
    );
    let rep = check_erased_src(&src);
    assert!(count_code(&rep, E_ERASED_IMPURE_EXPR) >= 3);
    Ok(())
}

#[test]
fn r6_r9_u6_recursive_array_type_alias_terminates_without_overflow() -> TestRes {
    let src = format!(
        "{HDR}
@erased(secret)
struct ErS {{ secret: int = 1, pub_v: int = 2 }}
type Loop = [Loop];
type MutA = [MutB];
type MutB = MutA;
type Matrix = [[ErS]];
type RecArr = [{{ x: int }}];
type ArrS = [ErS];
mk_loop() -> Loop = [];
use_mut(x: MutA, m: Matrix, r: RecArr) -> int = 0;
leak_arr_elem(xs: ArrS) -> int = xs[0].secret;
"
    );
    let rep = check_erased_src(&src);
    assert_eq!(count_code(&rep, E_ERASED_RUNTIME_READ), 1);
    Ok(())
}
