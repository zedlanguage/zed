//! The grammar checker. `check SPEC_DIR [FILE:LINE [any]]` checks that every reference of the
//! grammars resolves, that no alternative of layer k requires a rule empty at ring k, that a
//! `~` alternative's layer is not above its rule's lowest, that every bracket pair whose
//! contents reach a `HEAD` test clears the head flag with `nest(…)`, and that the `desugar`
//! fence has one rule per production. It then lexes and parses every ```` ```zed ```` fence of
//! `DESIGN.md` and `EXAMPLES.md`, finds each fence's lowest ring, and checks that the parse tree
//! is the same at
//! every higher ring. FILE:LINE checks that fence only; a third argument lists every fence's
//! ring.

use std::collections::{BTreeMap, BTreeSet};

use zedc::parse::{Expr, Grammar, TOP, marked_rule};

use crate::spec::{Spec, fence_texts};
use crate::syntax::{Tokens, Tree, lex, parse};
use crate::text::{elided, strip};
use crate::{Outcome, arg, say};

/// Every sub-expression `e` holds that `descend` allows, in order, `e` included: `visit` sees
/// each.
fn each<'g>(e: &'g Expr, descend: fn(&'g Expr) -> Vec<&'g Expr>, mut visit: impl FnMut(&'g Expr)) {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        visit(e);
        stack.extend(descend(e).into_iter().rev());
    }
}

/// The expressions directly inside `e`.
fn inner(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Seq(xs) | Expr::Choice(xs) => xs.iter().collect(),
        Expr::Sep(items) => {
            let [sep, x] = &**items;
            vec![x, sep]
        }
        Expr::Star(x)
        | Expr::Plus(x)
        | Expr::Opt(x)
        | Expr::And(x)
        | Expr::Not(x)
        | Expr::SetHead(x)
        | Expr::ClearHead(x) => vec![x],
        Expr::Lit(_)
        | Expr::Rule(_)
        | Expr::Kind(_)
        | Expr::Head
        | Expr::Class(_)
        | Expr::Any
        | Expr::Undefined(_) => Vec::new(),
    }
}

/// The expressions directly inside `e` that `e` cannot match without.
fn required(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Seq(xs) => xs.iter().collect(),
        Expr::Plus(x) | Expr::SetHead(x) | Expr::ClearHead(x) => vec![x],
        Expr::Sep(items) => vec![&items[1]],
        Expr::Lit(_)
        | Expr::Rule(_)
        | Expr::Kind(_)
        | Expr::Head
        | Expr::Choice(_)
        | Expr::Star(_)
        | Expr::Opt(_)
        | Expr::And(_)
        | Expr::Not(_)
        | Expr::Class(_)
        | Expr::Any
        | Expr::Undefined(_) => Vec::new(),
    }
}

/// Reports every undefined name in `g`, and how many there are.
fn undefined(g: &Grammar, out: &mut String) -> usize {
    let mut n = 0;
    for rule in &g.rules {
        for alt in &rule.alts {
            each(&alt.expr, inner, |e| {
                if let Expr::Undefined(name) = e {
                    say!(out, "UNDEFINED {name} in {}", rule.name);
                    n += 1;
                }
            });
        }
    }
    n
}

/// Reports every alternative that requires a rule empty at its layer, and how many there are.
fn containment(g: &Grammar, out: &mut String) -> usize {
    let lowest = g.lowest_layers();
    let mut n = 0;
    for rule in &g.rules {
        for (i, alt) in rule.alts.iter().enumerate() {
            each(&alt.expr, required, |e| {
                if let &Expr::Rule(r) = e
                    && lowest[r] > alt.layer
                {
                    say!(
                        out,
                        "LAYER {} alternative {} (L{}) requires {}, empty below L{}",
                        rule.name,
                        i + 1,
                        alt.layer,
                        g.rules[r].name,
                        lowest[r]
                    );
                    n += 1;
                }
            });
        }
    }
    n
}

/// Reports every `~` alternative above the lowest layer of the rule it marks, and how many
/// there are: such an alternative builds no node, so its layer would be reported by none.
fn marks(g: &Grammar, out: &mut String) -> usize {
    let lowest = g.lowest_layers();
    let mut n = 0;
    for rule in &g.rules {
        for (i, alt) in rule.alts.iter().enumerate() {
            let marked = alt.pass.then(|| marked_rule(&alt.expr)).flatten();
            if let Some(r) = marked
                && lowest[r] < alt.layer
            {
                say!(
                    out,
                    "MARK {} alternative {} (L{}) marks {}, whose lowest layer is L{}",
                    rule.name,
                    i + 1,
                    alt.layer,
                    g.rules[r].name,
                    lowest[r]
                );
                n += 1;
            }
        }
    }
    n
}

/// The expressions directly inside `e` that read the head flag `e` reads: all but those inside
/// `nest(…)` and `head(…)`, each of which sets the flag for what it holds.
fn flag_readers(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::SetHead(_) | Expr::ClearHead(_) => Vec::new(),
        e => inner(e),
    }
}

/// For each rule of `g`, whether it can reach a `HEAD` test that reads the flag it was entered
/// with: a `HEAD` of its own outside every `nest(…)` and `head(…)`, or such a rule reached the
/// same way. Linear in `g`: each rule's own tests and references are listed once, and the
/// rules that test are spread backward along the references, each rule entered once.
fn head_readers(g: &Grammar) -> Vec<bool> {
    let mut reads = vec![false; g.rules.len()];
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); g.rules.len()];
    let mut todo = Vec::new();
    for (r, rule) in g.rules.iter().enumerate() {
        for alt in &rule.alts {
            each(&alt.expr, flag_readers, |e| match *e {
                Expr::Head if !reads[r] => {
                    reads[r] = true;
                    todo.push(r);
                }
                Expr::Rule(s) => callers[s].push(r),
                _ => {}
            });
        }
    }
    while let Some(r) = todo.pop() {
        for &c in &callers[r] {
            if !reads[c] {
                reads[c] = true;
                todo.push(c);
            }
        }
    }
    reads
}

/// Whether `e` reaches a `HEAD` test that reads the flag `e` is parsed with ([`head_readers`]).
fn reads_head(e: &Expr, readers: &[bool]) -> bool {
    let mut found = false;
    each(e, flag_readers, |x| match *x {
        Expr::Head => found = true,
        Expr::Rule(r) => found |= readers[r],
        _ => {}
    });
    found
}

/// Reports every bracket pair whose contents reach a `HEAD` test with no `nest(…)` around them,
/// and how many there are (PEG-nest-brackets). DESIGN.md sec:grammar: "`nest(e)` parses it
/// with the flag cleared, and every bracket pair clears it, which is why parentheses restore a
/// block in a head." A pair whose contents never read the flag parses the same either way, so
/// only a pair that reaches a test is reported, and only where the flag may be set: outside
/// every `nest(…)` of the alternative, or inside a `head(…)`. A pair is a literal `(`, `[` or
/// `{` and the next literal that closes it among the items of one sequence.
fn nests(g: &Grammar, out: &mut String) -> usize {
    let readers = head_readers(g);
    let mut n = 0;
    for rule in &g.rules {
        for (i, alt) in rule.alts.iter().enumerate() {
            // Each expression with whether the flag may be set where it is parsed.
            let mut stack = vec![(&alt.expr, true)];
            while let Some((e, live)) = stack.pop() {
                let below = match e {
                    Expr::ClearHead(_) => false,
                    Expr::SetHead(_) => true,
                    _ => live,
                };
                stack.extend(inner(e).into_iter().map(|x| (x, below)));
                let (Expr::Seq(items), true) = (e, live) else {
                    continue;
                };
                let mut open: Vec<(usize, &str)> = Vec::new();
                for (j, item) in items.iter().enumerate() {
                    let Expr::Lit(t) = item else { continue };
                    let close = match t.as_str() {
                        "(" | "[" | "{" => {
                            open.push((j, t));
                            continue;
                        }
                        ")" => "(",
                        "]" => "[",
                        "}" => "{",
                        _ => continue,
                    };
                    let Some(&(from, opener)) = open.last().filter(|(_, o)| *o == close) else {
                        continue;
                    };
                    open.pop();
                    if items[from + 1..j].iter().any(|x| reads_head(x, &readers)) {
                        say!(
                            out,
                            "NEST {} alternative {} (L{}) holds `{opener}` … `{t}` without \
                             nest(…), and what it holds reaches HEAD",
                            rule.name,
                            i + 1,
                            alt.layer
                        );
                        n += 1;
                    }
                }
            }
        }
    }
    n
}

/// Checks that the `desugar` fences have one rule per production of `syn` and no other rule,
/// and says how many problems there are.
fn desugar(design: &str, syn: &Grammar, out: &mut String) -> Result<usize, String> {
    let fences = fence_texts(design, "desugar")?;
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    let mut total = 0;
    for f in &fences {
        for l in f.split('\n').filter(|l| !strip(l).is_empty()) {
            let name = strip(l.split(':').next().expect("split yields one item"));
            *counts.entry(name).or_default() += 1;
            total += 1;
        }
    }
    let order: BTreeSet<&str> = syn.rules.iter().map(|r| r.name.as_str()).collect();
    let mut problems = 0;
    for n in order.iter().filter(|n| !counts.contains_key(*n)) {
        say!(out, "DESUGAR missing a rule for {n}");
        problems += 1;
    }
    for n in counts.keys().filter(|n| !order.contains(*n)) {
        say!(out, "DESUGAR rule for no production: {n}");
        problems += 1;
    }
    for (n, _) in counts.iter().filter(|(_, c)| **c > 1) {
        say!(out, "DESUGAR two rules for {n}");
        problems += 1;
    }
    say!(out, "desugar rules {total} productions {}", syn.rules.len());
    Ok(problems)
}

/// What one fence came to.
enum Fenced {
    /// It has a lowest ring.
    Ring(u32),
    /// It failed before it had one.
    Failed,
}

/// The lowest ring at which `toks` parses from `start` in `g`, reporting a tree that changes
/// above it. A fence that parses at no ring below the full one has the full ring.
fn lowest_ring(
    spec: &Spec,
    g: &Grammar,
    toks: &Tokens,
    start: &str,
    site: &str,
    bad: &mut usize,
    out: &mut String,
) -> u32 {
    for k in 1..=TOP {
        let Ok(t) = parse(g, &spec.lexical, toks, k, start) else {
            continue;
        };
        for k2 in k + 1..=TOP {
            let same = parse(g, &spec.lexical, toks, k2, start).is_ok_and(|t2| t2.same(&t));
            if !same {
                say!(out, "{site} TREE CHANGES between L{k} and L{k2}");
                *bad += 1;
                break;
            }
        }
        return k;
    }
    TOP
}

/// Whether the documentation fence with tree `t` uses a signature, a remap form or a trailing
/// expression: a fence that uses only `DocItem`'s first alternative, `Item`, is a program that
/// failed as a `Unit`.
fn doc_uses_notation(spec: &Spec, t: &Tree) -> bool {
    let rule = |c: &usize| spec.all.rules[t.node(*c).rule].name.as_str();
    t.node(t.root)
        .kids
        .iter()
        .any(|c| matches!(rule(c), "Expr" | "DocItem"))
}

/// Checks one fence.
fn fence(
    spec: &Spec,
    site: &str,
    text: &str,
    docs: &mut Vec<String>,
    bad: &mut usize,
    out: &mut String,
) -> Fenced {
    let toks = match lex(&spec.lexical, &elided(text)) {
        Ok(toks) => toks,
        Err(e) => {
            say!(out, "{site} LEX {e}");
            *bad += 1;
            return Fenced::Failed;
        }
    };
    let (g, start) = match parse(&spec.syntactic, &spec.lexical, &toks, TOP, "Unit") {
        Ok(_) => (&spec.syntactic, "Unit"),
        Err(_) => match parse(&spec.all, &spec.lexical, &toks, TOP, "DocFence") {
            Ok(t) => {
                docs.push(site.into());
                if !doc_uses_notation(spec, &t) {
                    say!(
                        out,
                        "{site} DOC uses no signature, remap form or trailing expression"
                    );
                    *bad += 1;
                }
                (&spec.all, "DocFence")
            }
            Err(why) => {
                say!(out, "{site} FAIL {why}");
                *bad += 1;
                return Fenced::Failed;
            }
        },
    };
    Fenced::Ring(lowest_ring(spec, g, &toks, start, site, bad, out))
}

/// Runs the tool.
pub fn run(args: &[String], out: &mut String) -> Outcome {
    let root = arg(args, 0, "check SPEC_DIR [FILE:LINE [any]]")?;
    let spec = Spec::open(root)?;
    let only = args.get(1).map_or("", String::as_str);
    report(&spec, only, args.len() > 2, out)
}

/// The checks of [`run`] on `spec`: of the fence at `only` (`FILE:LINE`) alone unless it is
/// empty, and with each fence's ring listed when `list` holds.
pub fn report(spec: &Spec, only: &str, list: bool, out: &mut String) -> Outcome {
    let mut undef = undefined(&spec.lexical, out) + undefined(&spec.all, out);
    let lint = containment(&spec.lexical, out)
        + containment(&spec.all, out)
        + marks(&spec.lexical, out)
        + marks(&spec.all, out)
        + nests(&spec.all, out);
    undef += desugar(&spec.design, &spec.syntactic, out)?;
    let mut bad = lint + undef;
    let before_fences = bad;
    // Kept in document order, with each fence's file and line as messages print it.
    let mut rings: BTreeMap<(String, usize), (String, u32)> = BTreeMap::new();
    let mut docs = Vec::new();
    for f in spec.all_fences()? {
        let site = f.at.clone();
        if !only.is_empty() && site != only {
            continue;
        }
        match fence(spec, &site, &f.text, &mut docs, &mut bad, out) {
            Fenced::Ring(k) => {
                rings.insert((f.file, f.line), (site, k));
            }
            Fenced::Failed => {}
        }
    }
    if !only.is_empty() && rings.is_empty() && bad == before_fences {
        say!(out, "NO FENCE AT {only}");
        bad += 1;
    }
    let mut hist: BTreeMap<u32, usize> = BTreeMap::new();
    for &(_, k) in rings.values() {
        *hist.entry(k).or_default() += 1;
    }
    let histogram: Vec<String> = hist.iter().map(|(k, n)| format!("{k}: {n}")).collect();
    say!(out, "documentation-notation fences: {}", docs.join(" "));
    say!(
        out,
        "parsed {} failed {bad} ring histogram {{{}}}",
        rings.len(),
        histogram.join(", ")
    );
    if list {
        for (site, k) in rings.values() {
            say!(out, "{site} L{k}");
        }
    }
    say!(out, "RESULT: {}", if bad == 0 { "OK" } else { "FAIL" });
    Ok(bad == 0)
}
