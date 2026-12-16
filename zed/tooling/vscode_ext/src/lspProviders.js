"use strict";

function toVsRange(vs, range) {
  return new vs.Range(
    new vs.Position(range.start.line, range.start.character),
    new vs.Position(range.end.line, range.end.character)
  );
}

function mapDiagnosticSeverity(vs, severity) {
  if (!vs.DiagnosticSeverity) {
    return severity || 1;
  }
  switch (severity) {
    case 1:
      return vs.DiagnosticSeverity.Error;
    case 2:
      return vs.DiagnosticSeverity.Warning;
    case 3:
      return vs.DiagnosticSeverity.Information;
    case 4:
      return vs.DiagnosticSeverity.Hint;
    default:
      return vs.DiagnosticSeverity.Error;
  }
}

function mapCompletionKind(vs, lspKind) {
  if (typeof lspKind !== "number" || lspKind < 1) {
    return lspKind;
  }
  // LSP CompletionItemKind is 1-based; VS Code CompletionItemKind is 0-based.
  return vs.CompletionItem ? lspKind - 1 : lspKind;
}

function toDocumentation(vs, doc) {
  if (typeof doc === "string") {
    return doc;
  }
  if (doc && typeof doc.value === "string") {
    return vs.MarkdownString ? new vs.MarkdownString(doc.value) : doc.value;
  }
  return undefined;
}

function registerLspLanguageProviders(vs, context, getClient) {
  if (!vs.languages) {
    return null;
  }
  let diagCollection = null;
  if (typeof vs.languages.createDiagnosticCollection === "function") {
    diagCollection = vs.languages.createDiagnosticCollection("zed");
    context.subscriptions.push(diagCollection);
  }
  if (typeof vs.languages.registerHoverProvider === "function") {
    context.subscriptions.push(
      vs.languages.registerHoverProvider("zed", {
        async provideHover(doc, pos) {
          const txt = typeof doc.getText === "function" ? doc.getText() : undefined;
          const res = await getClient(vs).hover(doc.uri.toString(), pos.line, pos.character, txt);
          if (!res || !res.contents) {
            return null;
          }
          const raw = typeof res.contents === "string" ? res.contents : res.contents.value || "";
          const md = vs.MarkdownString ? new vs.MarkdownString(raw) : raw;
          const rng = res.range ? toVsRange(vs, res.range) : undefined;
          return vs.Hover ? new vs.Hover(md, rng) : { contents: md, range: rng };
        },
      })
    );
  }
  if (typeof vs.languages.registerDefinitionProvider === "function") {
    context.subscriptions.push(
      vs.languages.registerDefinitionProvider("zed", {
        async provideDefinition(doc, pos) {
          const txt = typeof doc.getText === "function" ? doc.getText() : undefined;
          const res = await getClient(vs).definition(doc.uri.toString(), pos.line, pos.character, txt);
          const locs = Array.isArray(res) ? res : res ? [res] : [];
          return locs
            .filter((loc) => loc && loc.uri && loc.range)
            .map((loc) => {
              const uri = vs.Uri && vs.Uri.parse ? vs.Uri.parse(loc.uri) : loc.uri;
              const rng = toVsRange(vs, loc.range);
              return vs.Location ? new vs.Location(uri, rng) : { uri, range: rng };
            });
        },
      })
    );
  }
  if (typeof vs.languages.registerCompletionItemProvider === "function") {
    context.subscriptions.push(
      vs.languages.registerCompletionItemProvider(
        "zed",
        {
          async provideCompletionItems(doc, pos) {
            const txt = typeof doc.getText === "function" ? doc.getText() : undefined;
            const res = await getClient(vs).completion(doc.uri.toString(), pos.line, pos.character, txt);
            const items = Array.isArray(res) ? res : res && Array.isArray(res.items) ? res.items : [];
            return items.map((it) => {
              const kind = mapCompletionKind(vs, it.kind);
              const item = vs.CompletionItem
                ? new vs.CompletionItem(it.label, kind)
                : { label: it.label, kind };
              if (it.detail) {
                item.detail = it.detail;
              }
              if (typeof it.insertText === "string") {
                item.insertText = it.insertText;
              }
              if (typeof it.sortText === "string") {
                item.sortText = it.sortText;
              }
              const docVal = toDocumentation(vs, it.documentation);
              if (docVal !== undefined) {
                item.documentation = docVal;
              }
              return item;
            });
          },
        },
        ".",
        "?",
        "#",
        "@"
      )
    );
  }
  return diagCollection;
}

function applyPublishedDiagnostics(vs, diagCollection, params) {
  if (!diagCollection || !params || !params.uri || !Array.isArray(params.diagnostics)) {
    return;
  }
  const uri = vs.Uri && vs.Uri.parse ? vs.Uri.parse(params.uri) : params.uri;
  const diags = params.diagnostics
    .filter((d) => d && d.range && typeof d.message === "string")
    .map((d) => {
      const rng = toVsRange(vs, d.range);
      const sev = mapDiagnosticSeverity(vs, d.severity);
      const diag = vs.Diagnostic
        ? new vs.Diagnostic(rng, d.message, sev)
        : { range: rng, message: d.message, severity: sev };
      if (d.code !== undefined) {
        diag.code = d.code;
      }
      diag.source = d.source || "zedc";
      return diag;
    });
  diagCollection.set(uri, diags);
}

async function pullDocumentDiagnostics(vs, diagCollection, client, doc) {
  if (!client || !doc || !doc.uri) {
    return null;
  }
  const uri = doc.uri.toString();
  const txt = typeof doc.getText === "function" ? doc.getText() : undefined;
  await client.initialize();
  if (typeof client.ensureOpen === "function") {
    client.ensureOpen(uri, txt);
  }
  try {
    const report = await client.request("textDocument/diagnostic", {
      textDocument: { uri },
    });
    if (report && report.kind === "full" && Array.isArray(report.items)) {
      applyPublishedDiagnostics(vs, diagCollection, { uri, diagnostics: report.items });
    }
    return report;
  } catch (err) {
    if (err && typeof err.message === "string" && err.message.includes("-32601")) {
      return null;
    }
    throw err;
  }
}

module.exports = {
  applyPublishedDiagnostics,
  mapCompletionKind,
  pullDocumentDiagnostics,
  registerLspLanguageProviders,
};
