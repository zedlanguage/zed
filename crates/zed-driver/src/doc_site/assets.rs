//! Static CSS, client-side instant symbol search JS, and deterministic
//! `search_index.json` generator for `zedc doc --out` (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

use super::DocWorkspace;
use super::links::{item_anchor_id, module_href_from_root};
use crate::JsonWriter;

/// Responsive light+dark stylesheet with crisp MathML and Zed syntax styling.
pub(super) const STYLE_CSS: &str = r#":root {
  --bg: #ffffff;
  --fg: #1b222c;
  --muted: #5a6577;
  --surface: #f6f8fa;
  --border: #d8dee6;
  --accent: #0b5fff;
  --code-bg: #f1f4f8;
  --kw: #7c3aed;
  --ty: #0369a1;
  --atom: #b45309;
  --str: #15803d;
  --num: #be123c;
  --cmt: #64748b;
  --chip-param: #e0f2fe;
  --chip-field: #dcfce7;
  --chip-tparam: #f3e8ff;
  --chip-atom: #fef3c7;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #0f141b;
    --fg: #e5ecf4;
    --muted: #93a1b5;
    --surface: #171e29;
    --border: #2a3444;
    --accent: #60a5fa;
    --code-bg: #141a24;
    --kw: #c084fc;
    --ty: #38bdf8;
    --atom: #fbbf24;
    --str: #4ade80;
    --num: #fb7185;
    --cmt: #94a3b8;
    --chip-param: #0c4a6e;
    --chip-field: #14532d;
    --chip-tparam: #4c1d95;
    --chip-atom: #78350f;
  }
}
* { box-sizing: border-box; }
body { margin: 0; font: 15px/1.6 system-ui, -apple-system, sans-serif; background: var(--bg); color: var(--fg); }
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
.layout { display: grid; grid-template-columns: 260px 1fr; min-height: 100vh; }
.sidebar { background: var(--surface); border-right: 1px solid var(--border); padding: 1.25rem; position: sticky; top: 0; height: 100vh; overflow-y: auto; }
.sidebar h2 { font-size: 0.9rem; text-transform: uppercase; letter-spacing: 0.05em; color: var(--muted); margin: 1rem 0 0.4rem; }
.sidebar ul { list-style: none; padding: 0; margin: 0; }
.sidebar li { margin: 0.2rem 0; }
.content { max-width: 960px; padding: 2rem 2.5rem; }
.search-box { width: 100%; padding: 0.5rem 0.7rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg); color: var(--fg); font: inherit; }
.search-results { list-style: none; padding: 0; margin: 0.5rem 0 1rem; }
.search-results li { padding: 0.35rem 0.5rem; border-bottom: 1px solid var(--border); font-size: 0.9rem; }
.item-card { border: 1px solid var(--border); border-radius: 8px; padding: 1.1rem 1.3rem; margin: 1.2rem 0; background: var(--surface); }
.item-sig { font: 13.5px/1.5 ui-monospace, SFMono-Regular, Menlo, monospace; background: var(--code-bg); padding: 0.65rem 0.9rem; border-radius: 6px; overflow-x: auto; margin: 0 0 0.75rem; }
.code-block { font: 13.5px/1.5 ui-monospace, SFMono-Regular, Menlo, monospace; background: var(--code-bg); border: 1px solid var(--border); border-radius: 6px; padding: 0.75rem 1rem; overflow-x: auto; }
code { font: 0.92em ui-monospace, SFMono-Regular, Menlo, monospace; background: var(--code-bg); padding: 0.12em 0.35em; border-radius: 4px; }
pre code { background: none; padding: 0; }
.zed-kw { color: var(--kw); font-weight: 600; }
.zed-ty { color: var(--ty); }
.zed-atom { color: var(--atom); }
.zed-str { color: var(--str); }
.zed-num { color: var(--num); }
.zed-cmt { color: var(--cmt); font-style: italic; }
.chip { display: inline-block; padding: 0.05em 0.45em; border-radius: 999px; font: 0.88em ui-monospace, monospace; }
.param-chip { background: var(--chip-param); color: var(--fg); }
.field-chip { background: var(--chip-field); color: var(--fg); }
.tparam-chip { background: var(--chip-tparam); color: var(--fg); }
.atom-pill { background: var(--chip-atom); color: var(--fg); }
.unresolved-link { border-bottom: 1px dashed var(--num); }
.doc-table, table { border-collapse: collapse; width: 100%; margin: 0.75rem 0; font-size: 0.94rem; }
th, td { border: 1px solid var(--border); padding: 0.45rem 0.65rem; text-align: left; vertical-align: top; }
th { background: var(--code-bg); }
blockquote { margin: 0.75rem 0; padding: 0.3rem 1rem; border-left: 3px solid var(--accent); color: var(--muted); }
.math-block { margin: 0.9rem 0; overflow-x: auto; text-align: center; }
math { font-size: 1.06em; }
.badge { font-size: 0.75rem; text-transform: uppercase; padding: 0.1rem 0.4rem; border-radius: 4px; background: var(--code-bg); color: var(--muted); margin-right: 0.4rem; }
.trust-boundary-box { border: 1px solid var(--accent); border-left-width: 4px; border-radius: 6px; padding: 0.7rem 0.95rem; margin: 0.8rem 0; background: var(--bg); }
.trust-boundary-title { font-weight: 600; font-size: 0.88rem; margin-bottom: 0.4rem; color: var(--accent); }
.trust-boundary-grid { display: grid; grid-template-columns: max-content 1fr; gap: 0.25rem 0.9rem; margin: 0; font-size: 0.86rem; }
.trust-boundary-grid dt { font-weight: 600; color: var(--muted); }
.trust-boundary-grid dd { margin: 0; }
@media (max-width: 820px) { .layout { grid-template-columns: 1fr; } .sidebar { position: static; height: auto; border-right: none; border-bottom: 1px solid var(--border); } .content { padding: 1.25rem; } }
"#;

/// Zero-dependency client-side instant symbol search script.
pub(super) const SEARCH_JS: &str = r#"(function () {
  var input = document.getElementById("zed-search");
  var results = document.getElementById("zed-search-results");
  if (!input || !results) return;
  var root = document.body.getAttribute("data-root") || "";
  var indexData = null;
  function render(query) {
    results.innerHTML = "";
    var q = query.trim().toLowerCase();
    if (!q || !indexData) return;
    var hits = [];
    for (var i = 0; i < indexData.length && hits.length < 25; i++) {
      var e = indexData[i];
      var hay = (e.pkg + "." + e.module + "." + e.name + " " + e.summary).toLowerCase();
      if (hay.indexOf(q) !== -1) hits.push(e);
    }
    for (var j = 0; j < hits.length; j++) {
      var li = document.createElement("li");
      var a = document.createElement("a");
      a.href = root + hits[j].href;
      a.textContent = hits[j].kind + " " + hits[j].module + "." + hits[j].name;
      li.appendChild(a);
      if (hits[j].summary) {
        var s = document.createElement("span");
        s.textContent = " — " + hits[j].summary;
        li.appendChild(s);
      }
      results.appendChild(li);
    }
  }
  fetch(root + "assets/search_index.json")
    .then(function (r) { return r.json(); })
    .then(function (data) { indexData = data; render(input.value); })
    .catch(function () {});
  input.addEventListener("input", function () { render(input.value); });
})();
"#;

/// Emits deterministic `assets/search_index.json` sorted by `(pkg, module, kind, name)`.
#[must_use]
pub(super) fn build_search_index_json(ws: &DocWorkspace) -> String {
    let mut rows: Vec<(&str, &str, &str, &str, String, &str)> = Vec::new();
    for m in &ws.modules {
        let base_href = module_href_from_root(&m.pkg, &m.mod_path);
        for item in &m.items {
            let href = format!("{base_href}#{}", item_anchor_id(item));
            rows.push((
                &m.pkg,
                &m.mod_path,
                item.kind.as_str(),
                &item.qualified_name,
                href,
                &item.doc.summary_text,
            ));
        }
    }
    rows.sort_by(|a, b| {
        a.0.cmp(b.0)
            .then_with(|| a.1.cmp(b.1))
            .then_with(|| a.2.cmp(b.2))
            .then_with(|| a.3.cmp(b.3))
    });
    let mut w = JsonWriter::with_capacity(rows.len().saturating_mul(96).saturating_add(64));
    w.begin_arr();
    for (pkg, mod_path, kind, name, href, summary) in rows {
        w.begin_obj();
        w.field_str("pkg", pkg);
        w.field_str("module", mod_path);
        w.field_str("kind", kind);
        w.field_str("name", name);
        w.field_str("href", &href);
        w.field_str("summary", summary);
        w.end_obj();
    }
    w.end_arr();
    w.finish()
}
