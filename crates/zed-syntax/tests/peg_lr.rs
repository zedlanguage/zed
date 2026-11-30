//! Exhaustive tests for the flat-arena PEG compiler and Squirrel O(1)
//! cycle-closing left-recursion engine (`CompiledPeg` / `PegTree`), covering
//! all left-recursion forms (direct, indirect, input-dependent, interwoven
//! 2- and 3-cycles, left/right/ambiguous associativity, monotonic expansion,
//! unproductive cycle termination, packrat reduction, and real `lexical.peg`).

use std::path::Path;

use zed_syntax::peg::{
    CompiledPeg, MatchId, PegError, PegExecError, PegParseResult, PegTree, parse_peg, verify_peg,
};

fn compile_and_parse(grammar_src: &str, top: &str, input: &str) -> (CompiledPeg, PegParseResult) {
    let grammar = parse_peg(grammar_src).unwrap_or_else(|e| unreachable!("valid PEG: {e}"));
    let compiled = CompiledPeg::compile(&grammar).unwrap_or_else(|e| unreachable!("compile: {e}"));
    let res = compiled
        .parse(top, input)
        .unwrap_or_else(|e| unreachable!("parse: {e}"));
    (compiled, res)
}

/// Counts maximum nesting depth of `target_rule` along any path from `node`.
fn max_rule_depth(compiled: &CompiledPeg, tree: &PegTree, id: MatchId, target: &str) -> usize {
    let Some(node) = tree.node(id) else {
        return 0;
    };
    let self_inc = usize::from(compiled.rule_name(node.rule) == Some(target));
    let child_max = tree
        .children(id)
        .iter()
        .map(|&c| max_rule_depth(compiled, tree, c, target))
        .max()
        .unwrap_or(0);
    self_inc + child_max
}

/// Formats an expression tree as parenthesized `N` leaves / `(lhs op rhs)` binary nodes
/// to verify exact left- vs right-associativity of `E` / `T` / `F` rules.
fn shape_expr(compiled: &CompiledPeg, tree: &PegTree, input: &str, id: MatchId) -> String {
    let Some(node) = tree.node(id) else {
        return String::new();
    };
    let name = compiled.rule_name(node.rule).unwrap_or("?");
    let kids = tree.children(id);
    if kids.is_empty() {
        let s = node.start as usize;
        let e = s + node.len as usize;
        return input[s..e].to_owned();
    }
    if kids.len() == 1 {
        return shape_expr(compiled, tree, input, kids[0]);
    }
    if kids.len() == 2
        && let (Some(l_node), Some(r_node)) = (tree.node(kids[0]), tree.node(kids[1]))
    {
        let left = shape_expr(compiled, tree, input, kids[0]);
        let right = shape_expr(compiled, tree, input, kids[1]);
        let op = &input[(l_node.start + l_node.len) as usize..r_node.start as usize];
        return format!("({left}{op}{right})");
    }
    format!(
        "{name}[{}]",
        kids.iter()
            .map(|&c| shape_expr(compiled, tree, input, c))
            .collect::<Vec<_>>()
            .join(",")
    )
}

#[test]
fn fig2a_direct_left_recursion_and_tree_depth() {
    let g = "A = A 'x' | 'x' L1";
    let parsed = parse_peg(g).unwrap();
    verify_peg(&parsed, &[]).expect("guarded direct LR verifies");

    for (input, expected_depth) in [("x", 1), ("xx", 2), ("xxx", 3), ("xxxx", 4)] {
        let (compiled, res) = compile_and_parse(g, "A", input);
        assert!(res.full_match, "failed on `{input}`");
        assert_eq!(res.matched_len, input.len());
        let root = res.root.expect("root match");
        assert_eq!(
            max_rule_depth(&compiled, &res.tree, root, "A"),
            expected_depth
        );
        assert!(res.stats.cycles_closed >= 1);
        assert!(res.stats.lr_expansions >= 1);
    }

    // Partial match and non-match.
    let (_, partial) = compile_and_parse(g, "A", "xxxy");
    assert!(!partial.full_match);
    assert_eq!(partial.matched_len, 3);
    assert!(partial.root.is_some());

    let (_, miss) = compile_and_parse(g, "A", "y");
    assert!(!miss.full_match);
    assert_eq!(miss.matched_len, 0);
    assert!(miss.root.is_none());
}

#[test]
fn fig2b_indirect_left_recursion_rule_granularity() {
    // Rule-granularity memoization is required so Choice in B re-decides
    // between `A 'y'` and `A 'x'` across expansion iterations on "xxyx".
    let g = "A = B | 'x' L1\nB = A 'y' | A 'x' L1";
    let parsed = parse_peg(g).unwrap();
    verify_peg(&parsed, &[]).expect("indirect LR verifies");

    for (input, depth) in [("x", 1), ("xx", 2), ("xy", 2), ("xxyx", 4), ("xyxyxx", 6)] {
        let (compiled, res) = compile_and_parse(g, "A", input);
        assert!(res.full_match, "failed indirect LR on `{input}`");
        assert_eq!(res.matched_len, input.len());
        let root = res.root.expect("root");
        assert_eq!(max_rule_depth(&compiled, &res.tree, root, "A"), depth);
        assert!(res.stats.cycles_closed >= 1);
    }
}

#[test]
fn fig2c_input_dependent_lr_via_choice() {
    let g = "A = B | 'z' L1\nB = 'x' A | A 'y' L1";
    let parsed = parse_peg(g).unwrap();
    verify_peg(&parsed, &[]).expect("input-dependent Choice LR verifies");

    for (input, depth) in [("z", 1), ("zy", 2), ("xz", 2), ("xzy", 3), ("xxzyyy", 6)] {
        let (compiled, res) = compile_and_parse(g, "A", input);
        assert!(res.full_match, "failed Fig 2(c) on `{input}`");
        let root = res.root.expect("root");
        assert_eq!(max_rule_depth(&compiled, &res.tree, root, "A"), depth);
    }
}

#[test]
fn fig2d_input_dependent_lr_via_optional() {
    let g = "A = 'x'? (A 'y' | A | 'y') L1";
    let parsed = parse_peg(g).unwrap();
    verify_peg(&parsed, &[]).expect("input-dependent Optional LR verifies");

    for input in ["y", "xy", "yyy", "xyyy", "xxyyy"] {
        let (compiled, res) = compile_and_parse(g, "A", input);
        assert!(res.full_match, "failed Fig 2(d) on `{input}`");
        assert_eq!(res.matched_len, input.len());
        let root = res.root.expect("root");
        assert!(max_rule_depth(&compiled, &res.tree, root, "A") >= 1);
    }
}

#[test]
fn fig2e_interwoven_three_cycle_lr() {
    let g = "\
E  = F 'n' | 'n' L1
F  = E '+' I* | G '-' L1
G  = H 'm' | E L1
H  = G 'l' L1
I  = '(' AA+ ')' L1
AA = 'a' L1";
    let parsed = parse_peg(g).unwrap();
    verify_peg(&parsed, &[]).expect("interwoven 3-cycle verifies");

    for (input, min_e, min_g) in [
        ("n", 1, 0),
        ("n+n", 2, 0),
        ("nlm-n", 2, 2),
        ("nlm-n+(aaa)n", 3, 2),
        ("nlmlm-n+(a)(aa)n", 3, 3),
    ] {
        let (compiled, res) = compile_and_parse(g, "E", input);
        assert!(res.full_match, "failed Fig 2(e) on `{input}`");
        let root = res.root.expect("root");
        assert!(
            max_rule_depth(&compiled, &res.tree, root, "E") >= min_e,
            "E depth on `{input}`"
        );
        assert!(
            max_rule_depth(&compiled, &res.tree, root, "G") >= min_g,
            "G depth on `{input}`"
        );
        assert!(res.stats.cycles_closed >= 1);
        assert!(res.stats.cache_hits >= 1);
    }
}

#[test]
fn fig2f_interwoven_two_cycle_lr() {
    let g = "\
L = P '.x' | 'x' L1
P = P '(n)' | L L1";
    let parsed = parse_peg(g).unwrap();
    verify_peg(&parsed, &[]).expect("interwoven 2-cycle verifies");

    for input in [
        "x",
        "x.x",
        "x(n).x",
        "x(n)(n).x",
        "x.x(n)(n).x.x",
        "x(n).x(n)(n).x",
    ] {
        let (_, res) = compile_and_parse(g, "L", input);
        assert!(res.full_match, "failed Fig 2(f) on `{input}`");
        assert_eq!(res.matched_len, input.len());
    }
}

#[test]
fn fig2ghi_associativity_and_exact_packrat_reduction() {
    // Fig 2(g): strictly left-associative.
    let left_g = "E = E '+' N | N L1\nN = [0-9] L1";
    let (lc, lr) = compile_and_parse(left_g, "E", "0+1+2+3");
    assert!(lr.full_match);
    assert_eq!(
        shape_expr(&lc, &lr.tree, "0+1+2+3", lr.root.unwrap()),
        "(((0+1)+2)+3)"
    );
    assert!(lr.stats.cycles_closed >= 1);
    assert!(lr.stats.lr_expansions >= 1);

    // Fig 2(h): right-associative (non-LR) reduces identically to standard packrat:
    // ZERO cycles closed and ZERO LR expansions!
    let right_g = "E = N '+' E | N L1\nN = [0-9] L1";
    let (rc, rr) = compile_and_parse(right_g, "E", "0+1+2+3");
    assert!(rr.full_match);
    assert_eq!(
        shape_expr(&rc, &rr.tree, "0+1+2+3", rr.root.unwrap()),
        "(0+(1+(2+3)))"
    );
    assert_eq!(rr.stats.cycles_closed, 0);
    assert_eq!(rr.stats.lr_expansions, 0);

    // Fig 2(i): ambiguous `E = E '+' E | N` parses right-associatively under
    // bottom-up expansion (rightmost `E` expands greedily at each step).
    let amb_g = "E = E '+' E | N L1\nN = [0-9] L1";
    let (ac, ar) = compile_and_parse(amb_g, "E", "0+1+2+3");
    assert!(ar.full_match);
    assert_eq!(
        shape_expr(&ac, &ar.tree, "0+1+2+3", ar.root.unwrap()),
        "(0+(1+(2+3)))"
    );
    assert!(ar.stats.cycles_closed >= 1);
}

#[test]
fn precedence_arithmetic_and_monotonic_expansion() {
    let arith = "\
E = E '+' T | T L1
T = T '*' F | F L1
F = '(' E ')' | N L1
N = [0-9]+ L1";
    let (c, r) = compile_and_parse(arith, "E", "1+2*3+4*5");
    assert!(r.full_match);
    assert_eq!(
        shape_expr(&c, &r.tree, "1+2*3+4*5", r.root.unwrap()),
        "((1+(2*3))+(4*5))"
    );
    let (c2, r2) = compile_and_parse(arith, "E", "((1+2))*3");
    assert!(r2.full_match);
    assert_eq!(
        shape_expr(&c2, &r2.tree, "((1+2))*3", r2.root.unwrap()),
        "((1+2)*3)"
    );

    // Monotonic expansion semantics: match length grows strictly and is NEVER
    // overwritten by a subsequent mismatch (`!'y'` rejects the 3rd 'x' in "xxxy").
    let mono = "A = B !'y' | 'x' L1\nB = A 'x' L1";
    let (_, mr) = compile_and_parse(mono, "A", "xxxy");
    assert!(!mr.full_match);
    assert_eq!(mr.matched_len, 2);
    assert!(mr.root.is_some());
}

#[test]
fn unproductive_lr_cycles_rejected_by_verifier_and_terminate_in_engine() {
    for (src, expect_mismatch) in [
        ("A = A 'x' L1", true),
        ("A = 'x'? A L1", true),
        ("A = !A L1", false), // `!Mismatch` yields 0-length match on iter 1, then terminates.
        ("N = 'a'? L1\nA = N B L1\nB = A L1", true),
    ] {
        let g = parse_peg(src).unwrap();
        let errs = verify_peg(&g, &[]).expect_err("unproductive cycle must fail verification");
        assert!(
            errs.iter()
                .any(|e| matches!(e, PegError::UnguardedLeftRecursion { .. })),
            "unexpected errors for `{src}`: {errs:?}"
        );
        // Even if executed directly without verification, the O(1) cycle-closing
        // engine terminates immediately without infinite recursion!
        let compiled = CompiledPeg::compile(&g).unwrap();
        let res = compiled.parse("A", "xxx").unwrap();
        assert!(!res.full_match);
        assert_eq!(res.matched_len, 0);
        assert_eq!(res.root.is_none(), expect_mismatch);
        assert!(res.stats.cycles_closed >= 1);
    }
}

#[test]
fn peg_operators_transparent_seplist_zero_length_guards_and_errors() {
    // Transparent `~Wrap` splices inner rule matches directly into parent children,
    // SepList parses comma-separated items, predicates check lookahead, escapes work.
    let g = r#"
Top    = ~Wrap (Item % ',') Escapes Preds AnyTwo L1
Wrap   = Tag L1
Tag    = 'tag:' L1
Item   = [a-z\u{03B1}-\u{03C9}]+ L1
Escapes = '\n\t\r\0\\\'\"\u{3B1}' L1
Preds  = &'a' !'b' 'a' L1
AnyTwo = ANY ANY L1
"#;
    let input = "tag:a,β,z\n\t\r\0\\'\"αa😀é";
    let (compiled, res) = compile_and_parse(g, "Top", input);
    assert!(res.full_match);
    assert_eq!(compiled.rule_count(), 7);
    let root = res.root.unwrap();
    assert!(res.tree.node_count() >= 5);
    assert_eq!(res.tree.node(MatchId(999_999)), None);
    assert!(res.tree.children(MatchId(999_999)).is_empty());
    // First child of Top is `Tag` (spliced out of transparent `~Wrap`), not `Wrap`!
    let first_child = res.tree.children(root)[0];
    assert_eq!(
        compiled.rule_name(res.tree.node(first_child).unwrap().rule),
        Some("Tag")
    );

    // Zero-length guards in `*`, `+`, and `%` prevent infinite loops.
    let z = "S = ('a'?)* ('b'?)+ (('c'?) % '') L1";
    let (_, zr) = compile_and_parse(z, "S", "");
    assert!(zr.full_match);
    assert_eq!(zr.matched_len, 0);

    // Multi-alternative rule lowering + SepList trailing-separator rollback.
    let m = "S = (N % ',') ';' L1\nN = '1'\n  | '2' L1";
    let (_, mr) = compile_and_parse(m, "S", "1,2;");
    assert!(mr.full_match);
    let (_, mr_bad) = compile_and_parse(m, "S", "1,;");
    assert!(!mr_bad.full_match);

    // Wrapper calls (`nest(...)`) and char-class escapes (`\n`, `\t`, `\r`, `\0`, `\-`, literal `-`).
    let esc_cc = r"S = nest([\n\t\r\0\-a-]) 'x' L1";
    let (_, er) = compile_and_parse(esc_cc, "S", "-x");
    assert!(er.full_match);

    // Compile and execution error variants.
    let dup = parse_peg("A = 'a' L1\nA = 'b' L1").unwrap();
    assert!(matches!(
        CompiledPeg::compile(&dup),
        Err(PegExecError::DuplicateRule { .. })
    ));

    for bad_undef in [
        "A = Missing L1",
        "A = 'a' | Missing L1",
        "A = 'a' Missing L1",
        "A = Missing % ',' L1",
        "A = 'a' % Missing L1",
        "A = Missing* L1",
        "A = Missing+ L1",
        "A = Missing? L1",
        "A = &Missing L1",
        "A = !Missing L1",
        "A = ('a' | Missing) L1",
    ] {
        let g = parse_peg(bad_undef).unwrap();
        assert!(matches!(
            CompiledPeg::compile(&g),
            Err(PegExecError::UndefinedRule { .. })
        ));
    }

    let inv_range = parse_peg("A = [z-a] L1").unwrap();
    assert!(matches!(
        CompiledPeg::compile(&inv_range),
        Err(PegExecError::InvalidCharClass { .. })
    ));

    let bad_u = parse_peg(r"A = [\u{ZZZZ}] L1").unwrap();
    assert!(matches!(
        CompiledPeg::compile(&bad_u),
        Err(PegExecError::InvalidCharClass { .. })
    ));

    let unclosed_u = parse_peg(r"A = [\u{123] L1").unwrap();
    assert!(matches!(
        CompiledPeg::compile(&unclosed_u),
        Err(PegExecError::InvalidCharClass { .. })
    ));

    // Trailing backslash in direct PegGrammar char class + literal + SepList verify paths.
    let raw_g = zed_syntax::peg::PegGrammar {
        rules: vec![zed_syntax::peg::PegRule {
            name: "A".into(),
            line: 1,
            alternatives: vec![zed_syntax::peg::PegAlt {
                expr: zed_syntax::peg::PegExpr::CharClass(r"a\".into()),
                layer: Some(1),
                line: 1,
            }],
        }],
    };
    assert!(matches!(
        CompiledPeg::compile(&raw_g),
        Err(PegExecError::InvalidCharClass { .. })
    ));

    let raw_lit = zed_syntax::peg::PegGrammar {
        rules: vec![zed_syntax::peg::PegRule {
            name: "A".into(),
            line: 1,
            alternatives: vec![zed_syntax::peg::PegAlt {
                expr: zed_syntax::peg::PegExpr::Literal(r"\u{ZZZZ}\".into()),
                layer: Some(1),
                line: 1,
            }],
        }],
    };
    let compiled_lit = CompiledPeg::compile(&raw_lit).unwrap();
    assert!(compiled_lit.parse("A", "").unwrap().full_match);

    let sep_lr = parse_peg("A = A 'x' | (B % ',') L1\nN = 'a'? L1\nB = N % 'b' L1").unwrap();
    verify_peg(&sep_lr, &[]).expect("SepList base alternative verifies");

    let valid = CompiledPeg::compile(&parse_peg("A = 'a' L1").unwrap()).unwrap();
    assert!(matches!(
        valid.parse("NoSuchRule", "a"),
        Err(PegExecError::UnknownTopRule { .. })
    ));
    assert_eq!(valid.rule_id("NoSuchRule"), None);
    assert_eq!(valid.rule_name(zed_syntax::peg::RuleId(99)), None);
}

#[test]
fn real_normative_lexical_peg_compiles_and_tokenizes_zed_source() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let lexical_path = manifest_dir.join("../..").join("zed/grammar/lexical.peg");
    let src = std::fs::read_to_string(&lexical_path).expect("read lexical.peg");
    let grammar = parse_peg(&src).expect("parse lexical.peg");
    verify_peg(&grammar, &["ANY"]).expect("verify lexical.peg");

    let compiled = CompiledPeg::compile(&grammar).expect("compile lexical.peg");
    let sample = r#"
// line comment
/* nested /* block */ comment */
struct Point(positional T) { x: T, y: T }
add(a: int, b: int) -> int = a + b;
s = "hello ${a + 1}\n";
q = 1/3r;
"#;
    let res = compiled.parse("Source", sample).expect("run lexical.peg");
    assert!(
        res.full_match,
        "lexical.peg matched {} / {}",
        res.matched_len,
        sample.len()
    );
    assert!(res.stats.cache_hits >= 1);
    assert_eq!(res.stats.cycles_closed, 0);
}
