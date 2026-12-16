//! A session commits declarations only after checking their combined source.
#![forbid(unsafe_code)]
use super::native;
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;
use zed_codegen::JitModule;
use zed_driver::{CompiledUnit, SyntaxMode};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_stage::{CompileDag, CompileNodeId, CompileNodeKind};
use zed_syntax::ast::{BindTarget, Decl};
use zed_syntax::parse_module_with_mode;

const QUERY: &str = "__zed_repl_value";
type Declarations = BTreeMap<String, String>;

struct Update {
    name: String,
    declaration: String,
    initializer: Option<std::ops::Range<usize>>,
}

pub(super) struct Reply {
    pub text: String,
    pub cached: bool,
}

impl Reply {
    fn new(text: impl Into<String>) -> Self {
        Self {
            text: text.into(),
            cached: false,
        }
    }
}

struct Query {
    unit: CompiledUnit,
    expr: String,
    key: Digest,
    name: SymId,
    span: zed_span::Span,
    ty: String,
    jit: Option<JitModule>,
}

pub(super) struct Session {
    mode: SyntaxMode,
    limit: u32,
    defs: Declarations,
    source: String,
    revision: Digest,
    dag: CompileDag,
    dependencies: Vec<CompileNodeId>,
    keys: FastHashMap<Digest, CompileNodeId>,
    queries: FastHashMap<CompileNodeId, Query>,
    futamura: crate::repl_cmd::FutamuraState,
}

fn key(prefix: &str, mode: SyntaxMode) -> Digest {
    let mut hash = Hasher::new(Domain::Source);
    hash.write_bool(mode == SyntaxMode::DotAssign);
    hash.write_str(prefix);
    hash.finish()
}

impl Session {
    pub fn new(mode: SyntaxMode, limit: u32) -> Self {
        Self {
            mode,
            limit,
            defs: Declarations::new(),
            source: String::new(),
            revision: key("", mode),
            dag: CompileDag::new(),
            dependencies: Vec::new(),
            keys: Default::default(),
            queries: Default::default(),
            futamura: crate::repl_cmd::FutamuraState::new(limit),
        }
    }

    pub fn submit(&mut self, line: &str) -> Result<Reply> {
        match line {
            ":help" => Ok(Reply::new(
                ":type EXPR, :ir EXPR, :stats, :mode [auto|interp|jit], :parity EXPR, :load FILE, :vars, :defs, :reset, :quit (:q)",
            )),
            ":reset" => {
                let futamura_mode = self.futamura.mode();
                self.futamura.reset();
                *self = Self::new(self.mode, self.limit);
                self.futamura.set_mode(futamura_mode);
                Ok(Reply::new("reset"))
            }
            ":stats" => Ok(Reply::new(
                self.futamura
                    .format_stats(self.defs.len(), self.queries.len()),
            )),
            ":mode" => Ok(Reply::new(self.futamura.mode().as_str())),
            ":vars" | ":defs" => Ok(Reply::new(
                self.defs.values().cloned().collect::<Vec<_>>().join("\n"),
            )),
            _ if line.starts_with(":mode ") => {
                let next = crate::repl_cmd::FutamuraMode::parse(&line[6..])?;
                self.futamura.set_mode(next);
                Ok(Reply::new(next.as_str()))
            }
            _ if line.starts_with(":ir ") => self
                .futamura
                .inspect_ir(&self.source, line[4..].trim(), self.mode)
                .map(Reply::new),
            _ if line.starts_with(":parity ") => self
                .futamura
                .check_four_mode_parity(&self.source, line[8..].trim(), self.mode)
                .map(Reply::new),
            _ if line.starts_with(":load ") => {
                self.define(&std::fs::read_to_string(line[6..].trim())?, true)
            }
            _ if line.starts_with(":type ") => self.query(line[6..].trim(), true),
            _ if line.starts_with(':') => bail!("unknown REPL command {line}"),
            _ => self.define(line, false),
        }
    }

    fn define(&mut self, line: &str, load: bool) -> Result<Reply> {
        let expression = line.trim_end_matches(';');
        if !load && let Some(&node) = self.keys.get(&self.query_key(expression)) {
            return self.evaluate(node, false, true);
        }
        let mut names = Interner::new();
        let parsed = parse_module_with_mode(FileId(0), line, &mut names, self.mode);
        if !parsed.errors.is_empty() {
            if !load
                && zed_syntax::parse_expr_with_mode(FileId(0), expression, &mut names, self.mode)
                    .2
                    .is_empty()
            {
                return self.query(expression, false);
            }
            let mut sources = zed_span::SourceMap::new();
            sources.add_file_raw("<repl>", line)?;
            bail!(
                "{}",
                zed_diag::render_plain_batch(
                    &zed_driver::syntax_errors_to_docs(&parsed.errors),
                    &sources
                )
            );
        }
        let mut updates = Vec::new();
        for &id in &parsed.top_decls {
            let inner = crate::doc_commands::unwrap_annotated_id(&parsed.arena, id);
            let (sym, value) = match parsed.arena.decl(inner) {
                Some(
                    Decl::Function { name, .. }
                    | Decl::TypeAlias { name, .. }
                    | Decl::Struct { name, .. },
                ) => (*name, None),
                Some(Decl::Bind { targets, value, .. })
                    if let [BindTarget::Name(name)] = targets.as_slice() =>
                {
                    (*name, Some(*value))
                }
                _ if !load => return self.query(expression, false),
                _ => bail!("expected a named declaration in :load"),
            };
            let name = names.resolve_or_empty(sym);
            ensure!(name != QUERY, "reserved REPL identifier {name}");
            let span = parsed
                .arena
                .decl_span(id)
                .context("missing declaration span")?;
            let raw = line
                .get(span.start.as_usize()..span.end.as_usize())
                .context("declaration span out of bounds")?;
            let text = raw
                .strip_prefix("local")
                .filter(|rest| rest.starts_with(char::is_whitespace))
                .map_or(raw, str::trim_start);
            let start = span
                .end
                .as_usize()
                .checked_sub(text.len())
                .context("declaration span underflow")?;
            let initializer = value.and_then(|v| parsed.arena.expr_span(v)).and_then(|r| {
                let s = r.start.as_usize().checked_sub(start)?;
                let e = r.end.as_usize().checked_sub(start)?;
                (s <= e && e <= text.len()).then_some(s..e)
            });
            updates.push(Update {
                name: name.to_owned(),
                declaration: text.to_owned(),
                initializer,
            });
        }
        self.commit_updates(updates, load)
    }

    fn commit_updates(&mut self, updates: Vec<Update>, load: bool) -> Result<Reply> {
        let mut candidate = self.defs.clone();
        for update in &updates {
            candidate.insert(update.name.clone(), update.declaration.clone());
        }
        let mut result = String::new();
        if !load
            && let [update] = updates.as_slice()
            && let Some(range) = &update.initializer
        {
            result = self.query(&update.declaration[range.clone()], false)?.text;
            let mut captured = update.declaration.clone();
            captured.replace_range(range.clone(), &result);
            candidate.insert(update.name.clone(), captured);
        } else if load || updates.len() > 1 {
            capture_initializers(&mut candidate, &updates, self.mode, self.limit)?;
        }
        let source = candidate.values().cloned().collect::<Vec<_>>().join("\n");
        let checked = native::check("<repl>", &source, self.mode)?;
        self.commit_revision(&source, &checked);
        self.source = source;
        self.defs = candidate;
        if result.is_empty() {
            result = updates
                .into_iter()
                .map(|update| update.name)
                .collect::<Vec<_>>()
                .join(", ");
        }
        Ok(Reply::new(result))
    }

    fn commit_revision(&mut self, source: &str, unit: &CompiledUnit) {
        let revision = key(source, self.mode);
        if self.revision == revision {
            return;
        }
        self.revision = revision;
        self.futamura.clear_revision_slots();
        self.queries.clear();
        self.keys.clear();
        self.dag = CompileDag::new();
        self.dependencies.clear();
        let parsed = &unit.staged.parsed;
        for &decl in &parsed.top_decls {
            if let Some(span) = parsed.arena.decl_span(decl)
                && span.start.as_usize() < source.len()
            {
                self.dependencies.push(self.dag.add_node(
                    CompileNodeKind::CheckDecl { decl, def: None },
                    "session declaration",
                    span,
                ));
            }
        }
    }

    fn query_key(&self, expr: &str) -> Digest {
        let mut hash = Hasher::new(Domain::Source);
        hash.write_digest(self.revision);
        hash.write_str(expr);
        hash.finish()
    }

    fn query(&mut self, expr: &str, type_only: bool) -> Result<Reply> {
        let digest = self.query_key(expr);
        let cached = self.keys.get(&digest).copied();
        let node = if let Some(id) = cached {
            id
        } else {
            let source = format!("{}\n{QUERY}() = {expr};", self.source);
            let unit = native::check("<repl>", &source, self.mode)?;
            let (name, body, span, ty) =
                query_metadata(&unit).context("missing checked query expression")?;
            let node = self.dag.add_node(
                CompileNodeKind::EvalPe {
                    expr: body,
                    def: None,
                    key_hash: digest,
                },
                expr,
                span,
            );
            for &dependency in &self.dependencies {
                self.dag
                    .add_edge(dependency, node, zed_stage::EdgeKind::PePrecondition);
            }
            self.queries.insert(
                node,
                Query {
                    unit,
                    expr: expr.to_owned(),
                    key: digest,
                    name,
                    span,
                    ty,
                    jit: None,
                },
            );
            self.keys.insert(digest, node);
            node
        };
        self.evaluate(node, type_only, cached.is_some())
    }

    fn evaluate(&mut self, node: CompileNodeId, type_only: bool, cached: bool) -> Result<Reply> {
        let Self {
            mode,
            limit,
            source,
            queries,
            futamura,
            ..
        } = self;
        let q = queries.get_mut(&node).context("missing compiled query")?;
        let text = if type_only {
            q.ty.clone()
        } else if let Some(live_val) =
            futamura.try_eval_query(q.key, &q.unit, source, &q.expr, *mode)?
        {
            live_val
        } else {
            let jit = match &mut q.jit {
                Some(jit) => jit,
                slot => slot.insert(native::compile(&q.unit)?),
            };
            native::evaluate(jit, &q.unit, q.name, *limit, q.span)?
        };
        Ok(Reply { text, cached })
    }
}

pub(super) fn query_metadata(
    unit: &CompiledUnit,
) -> Option<(SymId, zed_syntax::ast::ExprId, zed_span::Span, String)> {
    let parsed = &unit.staged.parsed;
    let typed = &unit.staged.typed;
    let name = unit.interner.get(QUERY)?;
    for &decl in &parsed.top_decls {
        if let Some(Decl::Function {
            name: sym, body, ..
        }) = parsed.arena.decl(decl)
            && *sym == name
        {
            let span = parsed.arena.expr_span(*body)?;
            let ty = typed.expr_type(*body)?;
            return Some((
                name,
                *body,
                span,
                typed.arena.format_type(ty, &unit.interner),
            ));
        }
    }
    None
}

fn capture_initializers(
    candidate: &mut Declarations,
    updates: &[Update],
    mode: SyntaxMode,
    limit: u32,
) -> Result<()> {
    let combined = candidate.values().cloned().collect::<Vec<_>>().join("\n");

    for update in updates {
        if let Some(range) = &update.initializer {
            let literal = evaluate_binding(&combined, &update.name, mode, limit)?;
            let mut captured = update.declaration.clone();
            captured.replace_range(range.clone(), &literal);
            candidate.insert(update.name.clone(), captured);
        }
    }
    Ok(())
}

fn evaluate_binding(source: &str, name: &str, mode: SyntaxMode, limit: u32) -> Result<String> {
    let unit = native::check("<load>", &format!("{source}\n{QUERY}() = {name};"), mode)?;
    let (name, _, span, _) = query_metadata(&unit).context("missing checked initializer")?;
    native::evaluate(&native::compile(&unit)?, &unit, name, limit, span)
}

/// A warmed session for measuring repeated JIT evaluation against a fixed revision.
pub fn bench_repl_session() -> anyhow::Result<impl FnMut() -> anyhow::Result<String>> {
    let mut session = Session::new(SyntaxMode::DotAssign, 64);
    session
        .futamura
        .set_mode(crate::repl_cmd::FutamuraMode::Jit);
    session.submit("x = 10;")?;
    session.submit("x + 1")?;
    Ok(move || session.submit("x + 1").map(|reply| reply.text))
}
