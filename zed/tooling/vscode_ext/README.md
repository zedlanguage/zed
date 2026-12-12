# Zed Language for Visual Studio Code

Official language support and `zedc lsp` client for the [Zed programming language](https://github.com/zedlanguage/zed).

- **Live Documentation & Interactive Playground:** <https://zed-live-docs.web.app>
- **Source Repository & Spec:** <https://github.com/zedlanguage/zed>

## Features

- **Full Language Server (`zedc lsp`):** Live diagnostics, hover types & docs, go-to-definition, type-directed completion, canonical 110-column formatting (`zedc fmt`), and Markdown-aware live comment reflow.
- **Syntax Highlighting & Editing:** Official TextMate grammar (`source.zed`) and language configuration for `.zed`, `.znb`, and `.zmd` files (including `#atom` failure tags, `@annotations`, `::units`, primed state `x'`, and `//>` pure watch probes).
- **Visual DAG Margin:** Inspect dataflow dependencies and fold buffers to a selected dependency cone.
- **Pure Watch Probes (`//>`):** Inline live expression evaluation with one-click promotion to inline `test` rows.
- **Reactive Sketchbook Notebooks (`.znb`):** Topological incremental notebook cells with early-cutoff propagation and SVG DAG visualization.

## Requirements

Install `zedc` on your `PATH`, or point `zed.lsp.path` to your `zedc` binary in VS Code Settings:

```json
{
  "zed.lsp.path": "/path/to/zedc",
  "zed.commentReflow.enable": true,
  "zed.commentReflow.maxWidth": 110
}
```

## Commands

- `Zed: Open Reactive Sketchbook`
- `Zed: Toggle Visual DAG Margin`
- `Zed: Fold Buffer to Selected Dependency Cone`
- `Zed: Synchronize Live Document Outputs`
- `Zed: Promote Watch Probe to Inline Test Row`
- `Zed: Reflow Comment Paragraph`
