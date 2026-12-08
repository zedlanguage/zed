//! Lexical cross-link resolver (`[sym]`, `[param]`, `[field]`, `[#atom]`,
//! `[Point.dist]`, `[Point::x]`, `[mod.sym]`, `[pkg.mod.sym]`) and structured
//! `ZedDoc` section validator (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;

use super::extract::{DocItem, DocItemKind, DocModule};

/// Indexed symbol target in [`LinkIndex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolEntry {
    /// Owning package name.
    pub pkg: String,
    /// Owning dotted module path.
    pub mod_path: String,
    /// Declaration kind (`fn`, `method`, `struct`, `interface`, `type`).
    pub kind: DocItemKind,
    /// Within-module qualified name (`Point.dist`, `add`, `Point`).
    pub qualified_name: String,
    /// Relative HTML href from `modules/<pkg>/<mod>.html` (`../<pkg>/<mod>.html#<anchor>`).
    pub href_from_module: String,
    /// Anchor id inside the target module page (`item-...`).
    pub anchor: String,
    /// Canonical formatted declaration signature (for `O(1)` `{@sig}` / `{@type}` lookup).
    pub signature: String,
}

/// Resolution outcome for a `[name]` or `[label][Target]` cross-link.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedLink {
    /// Own declaration parameter (`#param-...`).
    Param {
        /// Parameter name.
        name: String,
        /// In-page fragment href.
        href: String,
    },
    /// Own declaration type parameter (`#tparam-...`).
    TypeParam {
        /// Type parameter name.
        name: String,
        /// In-page fragment href.
        href: String,
    },
    /// Own declaration struct/interface field (`#field-...`).
    Field {
        /// Field name.
        name: String,
        /// In-page fragment href.
        href: String,
    },
    /// Failure/tag atom pill (`#outOfBounds`).
    Atom {
        /// Atom text including leading `#`.
        name: String,
    },
    /// Resolved workspace declaration or member (`foo`, `Point.dist`, `Point::x`, `mod.sym`).
    Item {
        /// Relative HTML href from the current module page.
        href: String,
        /// Target declaration kind.
        kind: DocItemKind,
    },
    /// Resolved workspace module page (`[mod]` or `[pkg.mod]`).
    Module {
        /// Relative HTML href to the target module page.
        href: String,
    },
    /// Unresolved target with optional deterministic closest-match suggestion.
    Unresolved {
        /// Closest known symbol or parameter within edit distance `<= 3`.
        suggestion: Option<String>,
    },
}

/// Scope context for lexical cross-link resolution.
#[derive(Clone, Copy)]
pub struct LinkContext<'a> {
    /// Current module being rendered or checked.
    pub module: &'a DocModule,
    /// Current declaration (`None` when resolving module-level docs).
    pub item: Option<&'a DocItem>,
}

/// Deterministic `O(1)` symbol & module cross-link index over a [`super::DocWorkspace`].
#[derive(Clone, Debug, Default)]
pub struct LinkIndex {
    /// Exact lookup table keyed by:
    /// - `"<pkg>::<mod>::<item>"` (same-module lookup)
    /// - `"<pkg>::<mod>::<Struct>::<field>"` (same-module `Point::x` lookup)
    /// - `"<mod>.<item>"` / `"<pkg>.<mod>.<item>"` (qualified cross-module lookup)
    /// - `"<mod>.<Struct>::<field>"` / `"<pkg>.<mod>.<Struct>::<field>"`
    exact: FastHashMap<String, SymbolEntry>,
    /// Module page hrefs keyed by `"<mod>"` and `"<pkg>.<mod>"`.
    modules: FastHashMap<String, String>,
    /// Sorted unique human-readable symbol names for deterministic suggestions.
    pub(super) all_names: Vec<String>,
}

impl LinkIndex {
    /// Builds a complete cross-link index in `O(N log N)` time.
    #[must_use]
    pub fn build(modules: &[DocModule]) -> Self {
        let mut idx = Self::default();
        let mut names = Vec::new();
        for m in modules {
            let mod_href = module_rel_href(&m.pkg, &m.mod_path);
            let pkg_mod = format!("{}.{}", m.pkg, m.mod_path);
            idx.modules.insert(pkg_mod.clone(), mod_href.clone());
            idx.modules
                .entry(m.mod_path.clone())
                .or_insert_with(|| mod_href.clone());
            if let Some(last_seg) = m.mod_path.rsplit('.').next() {
                idx.modules
                    .entry(last_seg.to_owned())
                    .or_insert_with(|| mod_href.clone());
            }
            names.push(m.mod_path.clone());
            for item in &m.items {
                idx.insert_item(m, item, &mod_href, &mut names);
            }
        }
        names.sort();
        names.dedup();
        idx.all_names = names;
        idx
    }

    fn insert_item(
        &mut self,
        m: &DocModule,
        item: &DocItem,
        mod_href: &str,
        names: &mut Vec<String>,
    ) {
        let anchor = item_anchor_id(item);
        let entry = SymbolEntry {
            pkg: m.pkg.clone(),
            mod_path: m.mod_path.clone(),
            kind: item.kind,
            qualified_name: item.qualified_name.clone(),
            href_from_module: format!("{mod_href}#{anchor}"),
            anchor,
            signature: item.signature.clone(),
        };
        let local_key = format!("{}::{}::{}", m.pkg, m.mod_path, item.qualified_name);
        self.exact.insert(local_key, entry.clone());
        let mod_q = format!("{}.{}", m.mod_path, item.qualified_name);
        let pkg_q = format!("{}.{}.{}", m.pkg, m.mod_path, item.qualified_name);
        self.exact
            .entry(mod_q.clone())
            .or_insert_with(|| entry.clone());
        self.exact.insert(pkg_q.clone(), entry.clone());
        names.push(item.qualified_name.clone());
        names.push(mod_q);
        names.push(pkg_q);
        for f in &item.fields {
            let f_anchor = field_anchor_id(item, &f.name);
            let f_entry = SymbolEntry {
                pkg: m.pkg.clone(),
                mod_path: m.mod_path.clone(),
                kind: item.kind,
                qualified_name: format!("{}::{}", item.name, f.name),
                href_from_module: format!("{mod_href}#{f_anchor}"),
                anchor: f_anchor,
                signature: format!("{}: {}", f.name, f.ty),
            };
            let fk_local = format!("{}::{}::{}::{}", m.pkg, m.mod_path, item.name, f.name);
            let fk_mod = format!("{}.{}::{}", m.mod_path, item.name, f.name);
            let fk_pkg = format!("{}.{}.{}::{}", m.pkg, m.mod_path, item.name, f.name);
            self.exact.insert(fk_local, f_entry.clone());
            self.exact.entry(fk_mod).or_insert_with(|| f_entry.clone());
            self.exact.insert(fk_pkg, f_entry);
            names.push(format!("{}::{}", item.name, f.name));
        }
    }

    /// Zero-allocation exact `O(1)` lookup by pre-qualified key (`"mod.sym"` or `"pkg.mod.sym"`).
    #[must_use]
    pub fn lookup_exact(&self, key: &str) -> Option<&SymbolEntry> {
        self.exact.get(key)
    }

    /// `O(1)` lookup of a symbol's canonical signature in `ctx`.
    #[must_use]
    pub(super) fn lookup_signature(&self, ctx: &LinkContext<'_>, target: &str) -> Option<&str> {
        let t = target.trim();
        self.resolve_same_module(ctx.module, t)
            .or_else(|| self.resolve_via_imports(ctx.module, t))
            .or_else(|| self.exact.get(t))
            .map(|e| e.signature.as_str())
    }

    /// Resolves `target` in exact lexical precedence:
    /// 1. own params / type params / struct fields,
    /// 2. atom literal `#atom`,
    /// 3. same-module declarations & `Struct::field`,
    /// 4. imported symbols & aliases,
    /// 5. workspace-qualified `[mod.sym]` / `[pkg.mod.sym]` / `[mod]`.
    #[must_use]
    pub fn resolve_link(&self, ctx: &LinkContext<'_>, target: &str) -> ResolvedLink {
        let t = target.trim();
        if let Some(item) = ctx.item {
            if item.params.iter().any(|p| p == t) {
                return ResolvedLink::Param {
                    name: t.to_owned(),
                    href: format!("#{}", param_anchor_id(item, t)),
                };
            }
            if item.type_params.iter().any(|tp| tp == t) {
                return ResolvedLink::TypeParam {
                    name: t.to_owned(),
                    href: format!("#{}", tparam_anchor_id(item, t)),
                };
            }
            if item.fields.iter().any(|f| f.name == t) {
                return ResolvedLink::Field {
                    name: t.to_owned(),
                    href: format!("#{}", field_anchor_id(item, t)),
                };
            }
        }
        if t.starts_with('#') && t.len() > 1 {
            return ResolvedLink::Atom { name: t.to_owned() };
        }
        if let Some(entry) = self.resolve_same_module(ctx.module, t) {
            return ResolvedLink::Item {
                href: format!("#{}", entry.anchor),
                kind: entry.kind,
            };
        }
        if let Some(entry) = self.resolve_via_imports(ctx.module, t) {
            return ResolvedLink::Item {
                href: entry.href_from_module.clone(),
                kind: entry.kind,
            };
        }
        if let Some(entry) = self.exact.get(t) {
            return ResolvedLink::Item {
                href: entry.href_from_module.clone(),
                kind: entry.kind,
            };
        }
        if let Some(href) = self.modules.get(t) {
            return ResolvedLink::Module { href: href.clone() };
        }
        ResolvedLink::Unresolved {
            suggestion: self.closest_suggestion(ctx, t),
        }
    }

    fn resolve_same_module(&self, m: &DocModule, target: &str) -> Option<&SymbolEntry> {
        let key = format!("{}::{}::{target}", m.pkg, m.mod_path);
        self.exact.get(&key)
    }

    fn resolve_via_imports(&self, m: &DocModule, target: &str) -> Option<&SymbolEntry> {
        let base_sym = target
            .split_once("::")
            .or_else(|| target.split_once('.'))
            .map_or(target, |(b, _)| b);
        for imp in &m.imports {
            let mod_dotted = imp.path.join(".");
            if imp.selective.iter().any(|s| s == target || s == base_sym) {
                let q = format!("{mod_dotted}.{target}");
                if let Some(e) = self.exact.get(&q) {
                    return Some(e);
                }
            }
            if let Some(alias) = &imp.alias
                && let Some(rest) = target.strip_prefix(alias).and_then(|r| r.strip_prefix('.'))
            {
                let q = format!("{mod_dotted}.{rest}");
                if let Some(e) = self.exact.get(&q) {
                    return Some(e);
                }
            }
            if let Some(last) = imp.path.last()
                && let Some(rest) = target.strip_prefix(last).and_then(|r| r.strip_prefix('.'))
            {
                let q = format!("{mod_dotted}.{rest}");
                if let Some(e) = self.exact.get(&q) {
                    return Some(e);
                }
            }
        }
        None
    }

    fn closest_suggestion(&self, ctx: &LinkContext<'_>, target: &str) -> Option<String> {
        let mut best: Option<(usize, String)> = None;
        let mut consider = |cand: &str| {
            let d = bounded_levenshtein(target, cand, 3);
            if let Some(dist) = d {
                let replace = match &best {
                    None => true,
                    Some((bd, bc)) => dist < *bd || (dist == *bd && cand < bc.as_str()),
                };
                if replace {
                    best = Some((dist, cand.to_owned()));
                }
            }
        };
        if let Some(item) = ctx.item {
            for p in &item.params {
                consider(p);
            }
            for tp in &item.type_params {
                consider(tp);
            }
            for f in &item.fields {
                consider(&f.name);
            }
        }
        for it in &ctx.module.items {
            consider(&it.qualified_name);
        }
        for sym in &self.all_names {
            consider(sym);
        }
        best.map(|(_, s)| s)
    }
}

/// Computes Levenshtein edit distance if `<= max_dist`, returning `None` early otherwise.
#[must_use]
pub(super) fn bounded_levenshtein(a: &str, b: &str, max_dist: usize) -> Option<usize> {
    let ac: Vec<char> = a.chars().collect();
    let bc: Vec<char> = b.chars().collect();
    if ac.len().abs_diff(bc.len()) > max_dist {
        return None;
    }
    let mut prev: Vec<usize> = (0..=bc.len()).collect();
    let mut curr = vec![0usize; bc.len() + 1];
    for (i, &ca) in ac.iter().enumerate() {
        curr[0] = i + 1;
        let mut row_min = curr[0];
        for (j, &cb) in bc.iter().enumerate() {
            let cost = usize::from(ca != cb);
            let del = prev[j + 1] + 1;
            let ins = curr[j] + 1;
            let sub = prev[j] + cost;
            let val = del.min(ins).min(sub);
            curr[j + 1] = val;
            if val < row_min {
                row_min = val;
            }
        }
        if row_min > max_dist {
            return None;
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    let dist = prev[bc.len()];
    (dist <= max_dist).then_some(dist)
}

/// Relative href from `modules/<pkg>/<mod>.html` to `modules/<target_pkg>/<target_mod>.html`.
#[must_use]
pub(super) fn module_rel_href(pkg: &str, mod_path: &str) -> String {
    format!(
        "../{}/{}.html",
        safe_path_segment(pkg),
        safe_path_segment(mod_path)
    )
}

/// Relative href from `index.html` to `modules/<pkg>/<mod>.html`.
#[must_use]
pub(super) fn module_href_from_root(pkg: &str, mod_path: &str) -> String {
    format!(
        "modules/{}/{}.html",
        safe_path_segment(pkg),
        safe_path_segment(mod_path)
    )
}

/// HTML element id for a documented declaration card.
#[must_use]
pub(super) fn item_anchor_id(item: &DocItem) -> String {
    format!(
        "item-{}-{}",
        item.kind.as_str(),
        slugify(&item.qualified_name)
    )
}

/// HTML element id for a parameter row inside an item card.
#[must_use]
pub(super) fn param_anchor_id(item: &DocItem, param: &str) -> String {
    format!("{}-param-{}", item_anchor_id(item), slugify(param))
}

/// HTML element id for a type-parameter row inside an item card.
#[must_use]
pub(super) fn tparam_anchor_id(item: &DocItem, tparam: &str) -> String {
    format!("{}-tparam-{}", item_anchor_id(item), slugify(tparam))
}

/// HTML element id for a struct/interface field row inside an item card.
#[must_use]
pub(super) fn field_anchor_id(item: &DocItem, field: &str) -> String {
    format!("{}-field-{}", item_anchor_id(item), slugify(field))
}

/// Path-safe single directory or filename segment: ASCII `[A-Za-z0-9_.-]`,
/// never empty, never `.` or `..`, with no consecutive `..` runs or
/// leading/trailing dots so output files stay strictly confined under `modules/`.
#[must_use]
pub(super) fn safe_path_segment(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_dot = false;
    for c in s.chars() {
        if c == '.' {
            if !out.is_empty() && !prev_dot {
                out.push('.');
                prev_dot = true;
            }
        } else {
            let mapped = if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '-'
            };
            out.push(mapped);
            prev_dot = false;
        }
    }
    while out.ends_with('.') {
        out.pop();
    }
    if out.is_empty() {
        "item".to_owned()
    } else {
        out
    }
}

/// Deterministic ASCII slug suitable for HTML anchors.
#[must_use]
pub(super) fn slugify(s: &str) -> String {
    safe_path_segment(s)
}

/// Returns `true` when `s` has the lexical syntax of a Zed symbol, member,
/// qualified path, or failure-atom cross-link (`foo`, `Point.dist`, `Point::x`,
/// `pkg.mod.sym`, `#outOfBounds`).
#[must_use]
pub(super) fn is_valid_cross_link_target(s: &str) -> bool {
    let body = s.strip_prefix('#').unwrap_or(s);
    let mut chars = body.chars().peekable();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    while let Some(c) = chars.next() {
        if c.is_ascii_alphanumeric() || c == '_' || c == '\'' {
            continue;
        }
        if c == '.' {
            if !chars
                .peek()
                .is_some_and(|n| n.is_ascii_alphabetic() || *n == '_')
            {
                return false;
            }
            continue;
        }
        if c == ':' && chars.peek() == Some(&':') {
            let _ = chars.next();
            if !chars
                .peek()
                .is_some_and(|n| n.is_ascii_alphabetic() || *n == '_')
            {
                return false;
            }
            continue;
        }
        return false;
    }
    true
}
