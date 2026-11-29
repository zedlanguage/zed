//! Linear `O(V + E)` static verifier for parsed PEG grammars.

use std::collections::{BTreeSet, VecDeque};

use zed_intern::{Interner, SymId};

use super::{PegError, PegExpr, PegGrammar, PegReport, RuleSummary};

/// Compact `O(1)`-indexed symbol table mapping PEG rule names to dense rule indices.
struct RuleIndex {
    interner: Interner,
    sym_to_rule: Vec<u32>,
    is_external: Vec<bool>,
}

impl RuleIndex {
    fn new(cap: usize) -> Self {
        Self {
            interner: Interner::new(),
            sym_to_rule: Vec::with_capacity(cap),
            is_external: Vec::with_capacity(cap),
        }
    }

    fn ensure_slot(&mut self, sym: SymId) -> usize {
        let idx = sym.0 as usize;
        if idx >= self.sym_to_rule.len() {
            self.sym_to_rule.resize(idx + 1, u32::MAX);
            self.is_external.resize(idx + 1, false);
        }
        idx
    }

    fn define(&mut self, name: &str, rule_idx: usize) -> Option<usize> {
        let sym = self.interner.intern(name);
        let slot = self.ensure_slot(sym);
        let prev = self.sym_to_rule[slot];
        if prev != u32::MAX {
            Some(prev as usize)
        } else {
            self.sym_to_rule[slot] = u32::try_from(rule_idx).unwrap_or(u32::MAX);
            None
        }
    }

    fn mark_external(&mut self, name: &str) {
        let sym = self.interner.intern(name);
        let slot = self.ensure_slot(sym);
        self.is_external[slot] = true;
    }

    fn lookup_rule(&self, name: &str) -> Option<usize> {
        let sym = self.interner.get(name)?;
        let idx = *self.sym_to_rule.get(sym.0 as usize)?;
        (idx != u32::MAX).then_some(idx as usize)
    }

    fn is_defined_or_external(&self, name: &str) -> bool {
        let Some(sym) = self.interner.get(name) else {
            return false;
        };
        let slot = sym.0 as usize;
        self.sym_to_rule.get(slot).is_some_and(|&i| i != u32::MAX)
            || self.is_external.get(slot).copied().unwrap_or(false)
    }
}

/// Statically verifies a parsed [`PegGrammar`].
///
/// Checks duplicate rule definitions, undefined nonterminals (treating names in
/// `external_rules` as predefined), and unguarded (unproductive) left-recursion
/// in strict `O(V + E)` time using dense `zed-intern` symbol IDs, a
/// reverse-dependency nullability worklist, and iterative Tarjan SCCs.
pub fn verify_peg(
    grammar: &PegGrammar,
    external_rules: &[&str],
) -> Result<PegReport, Vec<PegError>> {
    let mut errors = Vec::new();
    let index = build_rule_index(grammar, external_rules, &mut errors);
    let mut seen_stamp = vec![0u32; grammar.rules.len()];
    let mut stamp = 0u32;
    let rev_deps = collect_reverse_deps(grammar, &index, &mut seen_stamp, &mut stamp, &mut errors);
    let nullable = compute_nullable(grammar, &index, &rev_deps);
    let adj = build_first_graph(grammar, &index, &nullable, &mut seen_stamp, &mut stamp);
    let (left_recursive_nodes, left_recursive_sccs) =
        classify_left_recursion(grammar, &index, &nullable, &adj, &mut errors);

    if !errors.is_empty() {
        return Err(errors);
    }

    let rules = grammar
        .rules
        .iter()
        .enumerate()
        .map(|(idx, rule)| {
            let layers: BTreeSet<u8> = rule.alternatives.iter().filter_map(|a| a.layer).collect();
            RuleSummary {
                name: rule.name.clone(),
                line: rule.line,
                alternative_count: rule.alternatives.len(),
                layers: layers.into_iter().collect(),
                nullable: nullable[idx],
                left_recursive: left_recursive_nodes[idx],
            }
        })
        .collect();

    Ok(PegReport {
        rules,
        left_recursive_sccs,
    })
}

fn build_rule_index(
    grammar: &PegGrammar,
    external_rules: &[&str],
    errors: &mut Vec<PegError>,
) -> RuleIndex {
    let mut index = RuleIndex::new(grammar.rules.len() + external_rules.len());
    for &ext in external_rules {
        index.mark_external(ext);
    }
    for (idx, rule) in grammar.rules.iter().enumerate() {
        if let Some(prev) = index.define(&rule.name, idx) {
            errors.push(PegError::DuplicateRule {
                name: rule.name.clone(),
                first_line: grammar.rules[prev].line,
                line: rule.line,
            });
        }
    }
    index
}

fn collect_reverse_deps(
    grammar: &PegGrammar,
    index: &RuleIndex,
    seen_stamp: &mut [u32],
    stamp: &mut u32,
    errors: &mut Vec<PegError>,
) -> Vec<Vec<usize>> {
    let mut rev_deps: Vec<Vec<usize>> = vec![Vec::new(); grammar.rules.len()];
    let mut refs = Vec::new();
    for (idx, rule) in grammar.rules.iter().enumerate() {
        *stamp += 1;
        for alt in &rule.alternatives {
            refs.clear();
            collect_refs(&alt.expr, &mut refs);
            for &target in &refs {
                if !index.is_defined_or_external(target) {
                    errors.push(PegError::UndefinedRule {
                        rule: rule.name.clone(),
                        target: target.to_owned(),
                        line: alt.line,
                    });
                } else if let Some(t_idx) = index.lookup_rule(target)
                    && seen_stamp[t_idx] != *stamp
                {
                    seen_stamp[t_idx] = *stamp;
                    rev_deps[t_idx].push(idx);
                }
            }
        }
    }
    rev_deps
}

fn build_first_graph(
    grammar: &PegGrammar,
    index: &RuleIndex,
    nullable: &[bool],
    seen_stamp: &mut [u32],
    stamp: &mut u32,
) -> Vec<Vec<usize>> {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); grammar.rules.len()];
    for (idx, rule) in grammar.rules.iter().enumerate() {
        *stamp += 1;
        let mut first = Vec::new();
        for alt in &rule.alternatives {
            collect_first_refs(&alt.expr, index, nullable, seen_stamp, *stamp, &mut first);
        }
        adj[idx] = first;
    }
    adj
}

fn classify_left_recursion(
    grammar: &PegGrammar,
    index: &RuleIndex,
    nullable: &[bool],
    adj: &[Vec<usize>],
    errors: &mut Vec<PegError>,
) -> (Vec<bool>, Vec<Vec<String>>) {
    let n = grammar.rules.len();
    let sccs = tarjan_sccs(n, adj);
    let mut left_recursive_nodes = vec![false; n];
    let mut left_recursive_sccs = Vec::new();
    let mut scc_stamp = vec![0u32; n];
    let mut cur_scc_id = 0u32;
    let scc_ctx = SccCtx {
        grammar,
        index,
        nullable,
    };
    for scc in sccs {
        let is_cycle = scc.len() > 1 || (scc.len() == 1 && adj[scc[0]].contains(&scc[0]));
        if !is_cycle {
            continue;
        }
        cur_scc_id += 1;
        for &u in &scc {
            scc_stamp[u] = cur_scc_id;
        }
        let has_base = scc_ctx.has_base_alternative(&scc, &scc_stamp, cur_scc_id);
        let mut names: Vec<String> = scc.iter().map(|&u| grammar.rules[u].name.clone()).collect();
        names.sort();
        if !has_base {
            errors.push(PegError::UnguardedLeftRecursion { cycle: names });
        } else {
            for &u in &scc {
                left_recursive_nodes[u] = true;
            }
            left_recursive_sccs.push(names);
        }
    }
    left_recursive_sccs.sort();
    (left_recursive_nodes, left_recursive_sccs)
}

struct SccCtx<'a> {
    grammar: &'a PegGrammar,
    index: &'a RuleIndex,
    nullable: &'a [bool],
}

impl SccCtx<'_> {
    fn has_base_alternative(&self, scc: &[usize], scc_stamp: &[u32], cur_scc_id: u32) -> bool {
        scc.iter().any(|&u| {
            self.grammar.rules[u].alternatives.iter().any(|alt| {
                expr_has_non_lr_path(&alt.expr, self.index, self.nullable, scc_stamp, cur_scc_id)
            })
        })
    }
}

/// True iff `expr` admits at least one productive derivation path that does not
/// enter an SCC member at position 0 (properly handling nested choices and
/// input-dependent nullable prefixes such as `'x'? (A 'y' | A | 'y')`).
fn expr_has_non_lr_path(
    expr: &PegExpr,
    index: &RuleIndex,
    nullable: &[bool],
    scc_stamp: &[u32],
    cur_scc: u32,
) -> bool {
    match expr {
        PegExpr::Literal(_) | PegExpr::CharClass(_) => true,
        PegExpr::ZeroOrMore(_) | PegExpr::Optional(_) => true,
        PegExpr::Ref(name) | PegExpr::Transparent(name) => index
            .lookup_rule(name)
            .is_none_or(|t| scc_stamp[t] != cur_scc),
        PegExpr::Choice(xs) => xs
            .iter()
            .any(|x| expr_has_non_lr_path(x, index, nullable, scc_stamp, cur_scc)),
        PegExpr::Seq(xs) => {
            for x in xs {
                if !expr_has_non_lr_path(x, index, nullable, scc_stamp, cur_scc) {
                    return false;
                }
                if !expr_nullable(x, index, nullable) {
                    return true;
                }
            }
            true
        }
        PegExpr::SepList { item, .. } => {
            expr_has_non_lr_path(item, index, nullable, scc_stamp, cur_scc)
        }
        PegExpr::OneOrMore(e)
        | PegExpr::AndPred(e)
        | PegExpr::NotPred(e)
        | PegExpr::Wrapper { inner: e, .. } => {
            expr_has_non_lr_path(e, index, nullable, scc_stamp, cur_scc)
        }
    }
}

fn collect_refs<'a>(expr: &'a PegExpr, out: &mut Vec<&'a str>) {
    match expr {
        PegExpr::Choice(xs) | PegExpr::Seq(xs) => {
            for x in xs {
                collect_refs(x, out);
            }
        }
        PegExpr::SepList { item, sep } => {
            collect_refs(item, out);
            collect_refs(sep, out);
        }
        PegExpr::ZeroOrMore(e)
        | PegExpr::OneOrMore(e)
        | PegExpr::Optional(e)
        | PegExpr::AndPred(e)
        | PegExpr::NotPred(e)
        | PegExpr::Wrapper { inner: e, .. } => collect_refs(e, out),
        PegExpr::Transparent(name) | PegExpr::Ref(name) => out.push(name.as_str()),
        PegExpr::Literal(_) | PegExpr::CharClass(_) => {}
    }
}

fn compute_nullable(grammar: &PegGrammar, index: &RuleIndex, rev_deps: &[Vec<usize>]) -> Vec<bool> {
    let n = grammar.rules.len();
    let mut nullable = vec![false; n];
    let mut queue: VecDeque<usize> = (0..n).collect();
    let mut in_queue = vec![true; n];
    while let Some(idx) = queue.pop_front() {
        in_queue[idx] = false;
        if nullable[idx] {
            continue;
        }
        if grammar.rules[idx]
            .alternatives
            .iter()
            .any(|alt| expr_nullable(&alt.expr, index, &nullable))
        {
            nullable[idx] = true;
            for &parent in &rev_deps[idx] {
                if !nullable[parent] && !in_queue[parent] {
                    in_queue[parent] = true;
                    queue.push_back(parent);
                }
            }
        }
    }
    nullable
}

fn expr_nullable(expr: &PegExpr, index: &RuleIndex, nullable: &[bool]) -> bool {
    match expr {
        PegExpr::ZeroOrMore(_)
        | PegExpr::Optional(_)
        | PegExpr::AndPred(_)
        | PegExpr::NotPred(_) => true,
        PegExpr::Literal(s) => s.is_empty(),
        PegExpr::CharClass(_) => false,
        PegExpr::OneOrMore(e) | PegExpr::Wrapper { inner: e, .. } => {
            expr_nullable(e, index, nullable)
        }
        PegExpr::SepList { item, .. } => expr_nullable(item, index, nullable),
        PegExpr::Choice(xs) => xs.iter().any(|x| expr_nullable(x, index, nullable)),
        PegExpr::Seq(xs) => xs.iter().all(|x| expr_nullable(x, index, nullable)),
        PegExpr::Ref(name) | PegExpr::Transparent(name) => {
            index.lookup_rule(name).is_some_and(|i| nullable[i])
        }
    }
}

fn collect_first_refs(
    expr: &PegExpr,
    index: &RuleIndex,
    nullable: &[bool],
    seen_stamp: &mut [u32],
    stamp: u32,
    out: &mut Vec<usize>,
) {
    match expr {
        PegExpr::Choice(xs) => {
            for x in xs {
                collect_first_refs(x, index, nullable, seen_stamp, stamp, out);
            }
        }
        PegExpr::Seq(xs) => {
            for x in xs {
                collect_first_refs(x, index, nullable, seen_stamp, stamp, out);
                if !expr_nullable(x, index, nullable) {
                    break;
                }
            }
        }
        PegExpr::SepList { item, sep } => {
            collect_first_refs(item, index, nullable, seen_stamp, stamp, out);
            if expr_nullable(item, index, nullable) {
                collect_first_refs(sep, index, nullable, seen_stamp, stamp, out);
            }
        }
        PegExpr::ZeroOrMore(e)
        | PegExpr::OneOrMore(e)
        | PegExpr::Optional(e)
        | PegExpr::AndPred(e)
        | PegExpr::NotPred(e)
        | PegExpr::Wrapper { inner: e, .. } => {
            collect_first_refs(e, index, nullable, seen_stamp, stamp, out);
        }
        PegExpr::Ref(name) | PegExpr::Transparent(name) => {
            if let Some(target) = index.lookup_rule(name)
                && seen_stamp[target] != stamp
            {
                seen_stamp[target] = stamp;
                out.push(target);
            }
        }
        PegExpr::Literal(_) | PegExpr::CharClass(_) => {}
    }
}

/// Iterative `O(V + E)` Tarjan strongly connected components algorithm.
fn tarjan_sccs(n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut next_index = 0u32;
    let mut disc = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut sccs = Vec::new();

    for start in 0..n {
        if disc[start] != u32::MAX {
            continue;
        }
        disc[start] = next_index;
        low[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, edge_idx)) = call_stack.last_mut() {
            let v = *v;
            if *edge_idx < adj[v].len() {
                let w = adj[v][*edge_idx];
                *edge_idx += 1;
                if disc[w] == u32::MAX {
                    disc[w] = next_index;
                    low[w] = next_index;
                    next_index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] && disc[w] < low[v] {
                    low[v] = disc[w];
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last()
                    && low[v] < low[parent]
                {
                    low[parent] = low[v];
                }
                if low[v] == disc[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}
