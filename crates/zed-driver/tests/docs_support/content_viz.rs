//! Node visualizer payload smoke verification helper for `r9_docs_content_check`.

use std::path::Path;
use std::process::Command;

pub fn verify_visualizer_payloads_in_node(site: &Path) -> Result<(), String> {
    let script = r#"
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
const siteDir = process.argv[1];
const mapMod = await import(pathToFileURL(path.join(siteDir, 'visualizers/map_table.js')).href);
const dagMod = await import(pathToFileURL(path.join(siteDir, 'visualizers/dag_viz.js')).href);
const dataMod = await import(pathToFileURL(path.join(siteDir, 'visualizers/data_viz.js')).href);
const renderers = {
  dag: dagMod.renderDdgSvg, wavefront: dagMod.renderWavefrontSvg,
  frame_ring: dagMod.renderFrameRingSvg, dbsp: dagMod.renderDbspWaveSvg,
  persistent_tree: dataMod.renderPersistentTreeSvg, type_lattice: dataMod.renderTypeLatticeSvg,
  tensor_layout: dataMod.renderTensorLayoutSvg, units: dataMod.renderUnitsSvg,
};
const idx = JSON.parse(fs.readFileSync(path.join(siteDir, 'pages/index.json'), 'utf8'));
let vizPages = 0, presetsRendered = 0;
for (const entry of idx.pages) {
  const page = JSON.parse(fs.readFileSync(path.join(siteDir, entry.path), 'utf8'));
  if (!page.visualizer) continue;
  vizPages += 1;
  const kind = page.visualizer.kind;
  for (const preset of page.visualizer.presets) {
    const p = preset.payload;
    if (kind === 'map_table') {
      const parsed = mapMod.parseKeypathInput(JSON.stringify(p));
      const nested = mapMod.renderNestedMapTable(parsed);
      const pivot = mapMod.renderPivotMapTable(parsed);
      if (!nested.includes('<table') || !nested.includes('colspan=') || !pivot.includes('<table')) {
        throw new Error(`${page.id}/${preset.label}: invalid map_table HTML`);
      }
    } else {
      const fn = renderers[kind];
      if (!fn) throw new Error(`${page.id}: unknown kind ${kind}`);
      const svg = fn(p);
      if (!svg.startsWith('<svg') || !svg.endsWith('</svg>')) {
        throw new Error(`${page.id}/${preset.label}: invalid ${kind} SVG`);
      }
    }
    presetsRendered += 1;
  }
}
console.log(`DOCS_CONTENT_VIZ_OK:${vizPages}:${presetsRendered}`);
"#;
    let out = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .arg(site)
        .output()
        .map_err(|e| format!("Failed invoking node: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() || !stdout.contains("DOCS_CONTENT_VIZ_OK:12:") {
        return Err(format!(
            "Node visualizer check failed:\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}"
        ));
    }
    Ok(())
}
