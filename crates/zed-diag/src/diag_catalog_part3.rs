//! Offline diagnostic rule catalog (part 3): default-local and dot-exposed
//! block semantics, brace-less `if..then..else`, path-sensitive loop
//! single-mutation lattice, and unused computed-value diagnostics.

#![forbid(unsafe_code)]

use crate::diag_catalog::RuleExplain;
use crate::model::Severity;
use crate::repair::RepairSafety;

const ERR: Severity = Severity::Error;
const WARN: Severity = Severity::Warning;
const FMT: RepairSafety = RepairSafety::FormatOnly;
const PRES: RepairSafety = RepairSafety::BehaviorPreserving;
const LOCAL: RepairSafety = RepairSafety::LocalControlOrFallback;
const CAP: RepairSafety = RepairSafety::CapabilityOrTargetChanging;
const SPEC_CRYPTO_3: &str =
    "design/04-type-system-and-verification/04-facets-units-and-security-part2.md §7.3";
const SPEC_COLL_3_1: &str =
    "design/03-core-calculus-and-semantics/03-collections-and-remapping.md §3.1";

const SPEC_1_2: &str =
    "design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md §1.2";
const SPEC_1_3: &str =
    "design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md §1.3";
const SPEC_1_6: &str =
    "design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md §1.6";
const SPEC_2_1: &str =
    "design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks-part2.md §2.1";
const SPEC_3_4: &str =
    "design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks-part2.md §3.4";
const SPEC_4_2: &str =
    "design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks-part3.md §4.2";
const SPEC_4_4: &str =
    "design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks-part3.md §4.4";
const SPEC_GRAMMAR_3: &str = "design/02-lexical-and-syntax/02-grammar-and-surface.md §3";
const SPEC_CALLS: &str = "design/01-philosophy-and-overview/02-language-overview.md §5";
const SPEC_ARROW: &str = "design/02-lexical-and-syntax/02-grammar-and-surface.md §2";
const SPEC_LEX_3_1: &str = "design/02-lexical-and-syntax/01-lexical-structure.md §3.1";
const SPEC_GEN_4_1: &str =
    "design/03-core-calculus-and-semantics/04-generations-and-recursion.md §4.1";
const SPEC_GEN_4_3: &str =
    "design/03-core-calculus-and-semantics/04-generations-and-recursion.md §4.3";

const SPEC_BLACK_BOX: &str =
    "design/04-type-system-and-verification/07-diagnostics-and-repairs.md §6";

pub(crate) const RULES_PART3: &[RuleExplain] = &[
    RuleExplain {
        code: "E_BLACK_BOX_PRIVATE_ACCESS",
        title: "Black-box test accesses a private `local` declaration or struct field",
        severity: ERR,
        summary: "Under `zedc test --black-box`, inline `test { ... }` tables, `test_*`, and `prop_*` functions may reference only public/exported bindings and fields of the target module, never `local` private helpers or `local` struct fields.",
        spec_ref: SPEC_BLACK_BOX,
        bad_example: "local helper(x: int) -> int = x + 1; test_priv() -> int = helper(1);",
        good_example: "pub_api(x: int) -> int = helper(x); test_pub() -> int = pub_api(1);",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_BLOCK_BARE_WITH_EXPOSED",
        title: "Block mixes dot-exposed field bindings with a bare return expression",
        severity: ERR,
        summary: "A block may either expose record fields via leading `.` (Form 2) or return a bare expression (Form 3), never both in the same block.",
        spec_ref: SPEC_2_1,
        bad_example: "f() { .x = 1; x + 2 }",
        good_example: "f() { x = 1; x + 2 }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_BRANCH_EXPOSED_MISMATCH",
        title: "Conditional or `match` branches expose different dot-exposed field sets",
        severity: ERR,
        summary: "Every reachable Form 2 branch of an `if..else` or `match` must expose the exact same set of dot-prefixed field names, and a one-armed `if` cannot expose fields.",
        spec_ref: SPEC_4_2,
        bad_example: "if c { .a = 1; .b = 2; } else { .a = 3; }",
        good_example: "if c { .a = 1; .b = 2; } else { .a = 3; .b = 0; }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_DOT_EXPOSED_UNBOUND_BLOCK",
        title: "Dot-exposed binding inside an unbound or non-bindable block context",
        severity: ERR,
        summary: "Leading `.` exposure is only allowed inside a Form 2 block whose record value is bound or consumed; statement-position blocks, `for` statements, and `return`-diverging blocks cannot export fields.",
        spec_ref: SPEC_2_1,
        bad_example: "f() { { .x = 1; }; 0 }",
        good_example: "f() { r = { .x = 1; }; r.x }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_DOT_ON_STATE_UPDATE",
        title: "Leading `.` on a next-state update (`x'`) or frame boundary",
        severity: ERR,
        summary: "Exposure of a loop-carried variable is declared at loop top level (`initial .x = ...;` or `.x' = ...;`), not on nested/non-loop `.x' = ...;` updates or `::frames[-k]` boundaries.",
        spec_ref: SPEC_1_2,
        bad_example: "loop i { initial x = 0; while i < 4; if i > 0 { .x' = x + 1; }; }",
        good_example: "loop i { initial .x = 0; while i < 4; if i > 0 { x' = x + 1; }; }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_DOT_WILDCARD",
        title: "Leading `.` cannot be applied to wildcard `_`",
        severity: ERR,
        summary: "A wildcard target `_` discards its value and cannot be exposed as a named record field via `._`.",
        spec_ref: SPEC_1_2,
        bad_example: "f() { ._ = compute(); }",
        good_example: "f() { _ = compute(); }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_DUPLICATE_NEXT_STATE_ASSIGN",
        title: "Loop-carried variable assigned more than once on a reachable iteration path",
        severity: ERR,
        summary: "Each reachable control-flow path through a single loop iteration may assign `x' = ...` at most once per loop-carried variable.",
        spec_ref: SPEC_3_4,
        bad_example: "loop i { initial .x = 0; while i < 4; x' = x + 1; x' = x + 2; }",
        good_example: "loop i { initial .x = 0; while i < 4; x' = x + 2; }",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_EMPTY_DOT_EXPOSURE",
        title: "Whole-group dot exposure contains only wildcards",
        severity: ERR,
        summary: "Whole-group dot shorthand `.(_, _)` or `.{ a: _ }` must expose at least one named binding.",
        spec_ref: SPEC_1_2,
        bad_example: "f(p) { .(_, _) = p; }",
        good_example: "f(p) { (_, _) = p; }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_IF_THEN_MISSING_ELSE",
        title: "Brace-less `if ... then` expression requires a matching `else` branch",
        severity: ERR,
        summary: "An expression-form `if cond then expr1 else expr2` always produces a value and cannot omit `else`; use braced `if cond { ... };` for one-armed effect statements.",
        spec_ref: SPEC_1_6,
        bad_example: "f(c: bool) { if c then log(); }",
        good_example: "f(c: bool) { if c { log(); }; }",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_LEADING_DOT_EXPR",
        title: "Leading `.` is only valid on block-binding LHS targets, not expressions",
        severity: ERR,
        summary: "Dot exposure `.x` marks a block-level binding as an exported field; reading that variable inside the same block uses the un-dotted name `x`.",
        spec_ref: SPEC_1_2,
        bad_example: "f() { .x = 1; .y = .x + 1; }",
        good_example: "f() { .x = 1; .y = x + 1; }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_MIXED_IF_BRANCH_FORM",
        title: "Mixed brace-less `then` and braced block branches in `if..else` chain",
        severity: ERR,
        summary: "Within any `if..else` expression or `else if` chain, either every branch uses brace-less `then <expr>` or every branch uses braced `{ ... }` blocks.",
        spec_ref: SPEC_1_6,
        bad_example: "f(c: bool) -> int = if c then 1 else { x = 1; x };",
        good_example: "f(c: bool) -> int = if c then 1 else 2;",
        typical_safety: FMT,
    },
    RuleExplain {
        code: "E_REDUNDANT_DOT_EXPOSURE",
        title: "Redundant inner `.` inside whole-group dot-exposed destructuring",
        severity: ERR,
        summary: "Whole-group shorthand `.(a, b)` or `.{ a, b }` already exposes every named target; inner `.` markers must be omitted or the outer `.` removed.",
        spec_ref: SPEC_1_2,
        bad_example: "f(p) { .(.a, b) = p; }",
        good_example: "f(p) { .(a, b) = p; }",
        typical_safety: FMT,
    },
    RuleExplain {
        code: "E_RETIRED_LOCAL_BINDING",
        title: "Retired `local` keyword inside a block body",
        severity: ERR,
        summary: "Bindings inside blocks are local by default and `local` is retired inside blocks (retained only at unit top-level and on private struct fields).",
        spec_ref: SPEC_1_3,
        bad_example: "f() -> int { local x = 1; x + 1 }",
        good_example: "f() -> int { x = 1; x + 1 }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_RES_RESERVED",
        title: "Identifier uses compiler-reserved `__zed_` prefix",
        severity: ERR,
        summary: "Identifiers beginning with `__zed_` are reserved for internal compiler linking and test harnesses and cannot be declared in user code.",
        spec_ref: SPEC_LEX_3_1,
        bad_example: "__zed_helper(x: int) -> int = x + 1;",
        good_example: "helper(x: int) -> int = x + 1;",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_SYNTAX_CHAINED_ELSE",
        title: "Chained `else ... else ...` failure clauses on a single expression",
        severity: ERR,
        summary: "Only one `else` clause is allowed per expression; combine multiple failure-atom arms into a single `else` separated by commas (`else #a -> ..., #b -> ...`) or enclosed in braces (`else { #a -> ..., #b -> ... }`).",
        spec_ref: SPEC_GRAMMAR_3,
        bad_example: "f(x: int) -> int = g(x) else #a -> 1 else #b -> 2;",
        good_example: "f(x: int) -> int = g(x) else #a -> 1, #b -> 2;",
        typical_safety: FMT,
    },
    RuleExplain {
        code: "E_SYN_BARE_ELSE",
        title: "Bare `else` failure handler without explicit pattern",
        severity: ERR,
        summary: "Failure-atom `else` handlers require an explicit pattern (`#atom ->`, `(#a | #b) ->`, or wildcard `_ ->`) before the fallback expression; bare `e else d` is forbidden.",
        spec_ref: SPEC_GRAMMAR_3,
        bad_example: "f(x: int) -> int = (10 div x) else 0;",
        good_example: "f(x: int) -> int = (10 div x) else _ -> 0;",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_SYN_BREAK_VALUE",
        title: "`break;` cannot carry a value expression",
        severity: ERR,
        summary: "`break;` terminates the innermost enclosing `loop` or `for` without producing a value; remove the trailing expression and expose loop results via `initial .x = ...;`.",
        spec_ref: SPEC_GEN_4_3,
        bad_example: "loop i { initial .s = 0; if i == 3 { break s; }; s' = s + i; }",
        good_example: "loop i { initial .s = 0; if i == 3 { break; }; s' = s + i; }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_SYN_CARRY_FORWARD_KEYED",
        title: "`with carryForward` on a keyed or frame-boundary `initial` declaration",
        severity: ERR,
        summary: "`with carryForward` applies only to unkeyed scalar `initial x = e;` declarations, never to keyed `initial .dp[0] = e;` or `::frames[-k]` boundaries.",
        spec_ref: SPEC_GEN_4_1,
        bad_example: "loop i { initial .dp[0] = 1 with carryForward; while i < 4; dp[i + 1] = dp[i]; }",
        good_example: "loop i { initial .dp[0] = 1; while i < 4; dp[i + 1] = dp[i]; }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_SYN_LOCAL_INITIAL",
        title: "`local` cannot precede `initial`",
        severity: ERR,
        summary: "Loop `initial` bindings are already local by default unless marked with leading `.`; omit `local` before `initial`.",
        spec_ref: SPEC_1_3,
        bad_example: "loop i { local initial x = 0; while i < 4; x' = x + i; }",
        good_example: "loop i { initial x = 0; while i < 4; x' = x + i; }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_SYN_WILDCARD_INITIAL",
        title: "Wildcard `_` is forbidden as an `initial` target",
        severity: ERR,
        summary: "Every `initial` declaration must bind a named generation variable updated by the enclosing loop rather than discarding with `_`.",
        spec_ref: SPEC_GEN_4_1,
        bad_example: "loop i { initial _ = 0; while i < 4; }",
        good_example: "loop i { initial acc = 0; while i < 4; acc' = acc + i; }",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_TOP_LEVEL_DOT_BINDING",
        title: "Leading `.` exposure is not permitted at unit top-level",
        severity: ERR,
        summary: "Unit top-level declarations are public by default (opt-out with `local`); leading `.` exposure applies only inside block and loop bodies.",
        spec_ref: SPEC_1_3,
        bad_example: ".CONST = 42;",
        good_example: "CONST = 42;",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "W_REDUNDANT_SELF_NEXT_ASSIGN",
        title: "Redundant no-op loop self-assignment `x' = x;`",
        severity: WARN,
        summary: "Unwritten loop-carried variables automatically carry forward across iterations; writing `x' = x;` on an unshadowed loop variable is redundant and can be removed.",
        spec_ref: SPEC_3_4,
        bad_example: "loop i { initial .x = 0; while i < 4; if i == 0 { x' = 1; } else { x' = x; }; }",
        good_example: "loop i { initial .x = 0; while i < 4; if i == 0 { x' = 1; }; }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "W_UNUSED_VALUE",
        title: "Computed value is never read or exposed",
        severity: WARN,
        summary: "A local binding or non-`Empty` expression statement produces a value that has no reachable downstream consumer; expose it with `.`, read it, or discard explicitly with `_ = ...;`.",
        spec_ref: SPEC_4_4,
        bad_example: "f(x: int) -> int { tmp = x + 1; x }",
        good_example: "f(x: int) -> int { _ = x + 1; x }",
        typical_safety: PRES,
    },
    RuleExplain {
        code: "E_AMBIGUOUS_OVERLOAD",
        title: "Ambiguous call across overloads with distinct parameter names",
        severity: ERR,
        summary: "A positional or partially positional call matches multiple overloads with incomparable or equal parameter types whose parameter name sets differ; add explicit parameter labels to disambiguate.",
        spec_ref: SPEC_CALLS,
        bad_example: "f(a: int) -> int = a; f(b: int) -> int = b; main() -> int = f(1);",
        good_example: "f(a: int) -> int = a; f(b: int) -> int = b; main() -> int = f(a: 1);",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_DUPLICATE_ARG",
        title: "Call parameter supplied more than once",
        severity: ERR,
        summary: "A call supplies the same parameter twice via duplicate labels, a positional argument colliding with a named argument, or a UFCS receiver colliding with a named argument.",
        spec_ref: SPEC_CALLS,
        bad_example: "sub(a: int, b: int) -> int = a - b; main() -> int = sub(1, a: 2);",
        good_example: "sub(a: int, b: int) -> int = a - b; main() -> int = sub(1, b: 2);",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_HALF_NAMED_ARROW",
        title: "Arrow type mixes named and unnamed parameters",
        severity: ERR,
        summary: "Arrow type parameters must be either all named `(a: T, b: U) -> R` or all unnamed `(T, U) -> R`; mixing named and unnamed parameters in one arrow type is forbidden.",
        spec_ref: SPEC_ARROW,
        bad_example: "type Bad = (a: int, int) -> int;",
        good_example: "type Good = (a: int, b: int) -> int;",
        typical_safety: FMT,
    },
    RuleExplain {
        code: "E_PARAM_NAME_OVERLAP_MISMATCH",
        title: "Overlapping function parameter names do not align by position",
        severity: ERR,
        summary: "Binding, passing, or returning a callable whose parameter names overlap the expected arrow type's parameter names requires every parameter name to match in exact positional order (or use completely disjoint names for positional alignment).",
        spec_ref: SPEC_CALLS,
        bad_example: "sub(a: int, b: int) -> int = a - b; f: (b: int, a: int) -> int = sub;",
        good_example: "sub(a: int, b: int) -> int = a - b; f: (left: int, right: int) -> int = sub;",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_POSITIONAL_AFTER_NAMED",
        title: "Positional argument after named argument",
        severity: ERR,
        summary: "All positional call arguments must precede all named or punned arguments in a call argument list.",
        spec_ref: SPEC_CALLS,
        bad_example: "sub(a: int, b: int) -> int = a - b; main() -> int = sub(a: 1, 2);",
        good_example: "sub(a: int, b: int) -> int = a - b; main() -> int = sub(1, b: 2);",
        typical_safety: FMT,
    },
    RuleExplain {
        code: "E_UNKNOWN_ARG",
        title: "Unknown named argument label in call",
        severity: ERR,
        summary: "A named or punned call argument specifies a label that does not match any parameter name of the callee (or targets an unnamed arrow type that only accepts positional arguments).",
        spec_ref: SPEC_CALLS,
        bad_example: "sub(a: int, b: int) -> int = a - b; main() -> int = sub(a: 1, c: 2);",
        good_example: "sub(a: int, b: int) -> int = a - b; main() -> int = sub(a: 1, b: 2);",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_CRYPTOSAFE_SECRET_ALLOC",
        title: "Secret-dependent heap allocation inside `@cryptosafe`",
        severity: ERR,
        summary: "Allocating or resizing a heap collection with a `#secret` length or inside a secret-dependent branch leaks secret bits through allocator timing and memory usage.",
        spec_ref: SPEC_CRYPTO_3,
        bad_example: "@cryptosafe pad(n: int[0..=64] with taint(#secret)) -> [int] = [0 for _ in 0..<n];",
        good_example: "Allocate a fixed public capacity buffer (`[0 for _ in 0..<64]`) and mask active lanes branchlessly.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_CRYPTOSAFE_SECRET_DIV",
        title: "Secret-dependent division or modulo inside `@cryptosafe`",
        severity: ERR,
        summary: "Variable-latency integer division or modulo with a `#secret` operand leaks secret bits through CPU timing; only constant-divisor `div`/`mod` is permitted.",
        spec_ref: SPEC_CRYPTO_3,
        bad_example: "@cryptosafe f(a: u64 with taint(#secret), b: u64 with taint(#secret)) -> u64 = a div b;",
        good_example: "Use a public compile-time constant divisor or constant-time Barrett/Montgomery reduction.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_CRYPTOSAFE_SECRET_FLOAT",
        title: "Floating-point operation on `#secret` value inside `@cryptosafe`",
        severity: ERR,
        summary: "Floating-point arithmetic and float conversions on `#secret` values exhibit subnormal and rounding timing variations forbidden inside `@cryptosafe`.",
        spec_ref: SPEC_CRYPTO_3,
        bad_example: "@cryptosafe scale(x: f64 with taint(#secret)) -> f64 = x * 0.5;",
        good_example: "Represent secret numeric values with fixed-width constant-time integer arithmetic (`u64`/`i64`).",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_CRYPTOSAFE_SECRET_FOREIGN",
        title: "Passing `#secret` data to unverified foreign call inside `@cryptosafe`",
        severity: ERR,
        summary: "Calling an unverified foreign or FFI function with a `#secret` argument cannot preserve constant-time guarantees inside `@cryptosafe`.",
        spec_ref: SPEC_CRYPTO_3,
        bad_example: "@cryptosafe f(k: u64 with taint(#secret)) -> u64 = c_unverified_hash(k);",
        good_example: "Keep `#secret` processing inside `@cryptosafe` Zed functions or audited constant-time intrinsics.",
        typical_safety: CAP,
    },
    RuleExplain {
        code: "E_CRYPTOSAFE_SECRET_PORT",
        title: "Port operation carrying `#secret` value inside `@cryptosafe`",
        severity: ERR,
        summary: "Sending or exposing a `#secret` value across an I/O or effect port inside `@cryptosafe` violates side-channel and secret-containment guarantees.",
        spec_ref: SPEC_CRYPTO_3,
        bad_example: "@cryptosafe f(k: u64 with taint(#secret)) -> () = log.write(k);",
        good_example: "Keep `#secret` values off ports or explicitly declassify sanitized public outputs outside `@cryptosafe`.",
        typical_safety: CAP,
    },
    RuleExplain {
        code: "E_DUP_BIMAP_KEY",
        title: "Duplicate static literal key in bidirectional map literal",
        severity: ERR,
        summary: "A bidirectional map literal (`<->`) contains two or more entries with the same compile-time constant key, violating bijectivity.",
        spec_ref: SPEC_COLL_3_1,
        bad_example: "m = { #a <-> 1, #a <-> 2 };",
        good_example: "Ensure every static key in a `<->` bimap literal is unique.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_DUP_BIMAP_VAL",
        title: "Duplicate static literal value in bidirectional map literal",
        severity: ERR,
        summary: "A bidirectional map literal (`<->`) contains two or more entries with the same compile-time constant value, violating reverse-lookup bijectivity.",
        spec_ref: SPEC_COLL_3_1,
        bad_example: "m = { #a <-> 1, #b <-> 1 };",
        good_example: "Ensure every static value in a `<->` bimap literal is unique.",
        typical_safety: LOCAL,
    },
    RuleExplain {
        code: "E_DUP_MAP_KEY",
        title: "Duplicate static literal key in map literal",
        severity: ERR,
        summary: "A map literal contains two or more entries with the same compile-time constant key (`int`, `str`, `bool`, or `#atom`), which is rejected to prevent silent shadowing.",
        spec_ref: SPEC_COLL_3_1,
        bad_example: "m = { #a -> 1, #a -> 2 };",
        good_example: "Remove or rename the duplicate key so every static map literal key is unique.",
        typical_safety: LOCAL,
    },
];
