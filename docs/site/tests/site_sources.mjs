// Inventory the sources actually shipped to the editor, including every page on disk.
import fs from 'node:fs';
export const site = new URL('../', import.meta.url);
const json = file => JSON.parse(fs.readFileSync(new URL(file, site), 'utf8'));

export function siteSources() {
  const sources = [];
  function add(entry, origin) {
    if (entry.mode === 'expected_error') return;
    if (!/^[a-z0-9-]+$/.test(entry.wasm) || !entry.wasm || !/^int:-?\d+$/.test(entry.expectedOutput)) {
      throw new Error(`Invalid module or result in ${origin}`);
    }
    sources.push({ id: entry.wasm, code: entry.code ?? entry.tryCode, expected: entry.expectedOutput, origin });
  }
  for (const file of fs.readdirSync(new URL('pages/', site)).sort()) {
    if (!file.endsWith('.json') || file === 'index.json') continue;
    const page = json('pages/' + file);
    for (const entry of [...page.examples, ...page.experiments]) add(entry, file);
  }
  for (const topic of json('toc.json').tiers.flatMap(tier => tier.topics)) {
    add(topic.example, 'toc/' + topic.id);
    add(topic.experiment, 'toc/' + topic.id);
  }
  sources.push({id: 'quantize', code: fs.readFileSync(new URL('wasm/quantize.zed', site), 'utf8'), expected: 'int:0', origin: 'scheduler'});
  return sources;
}
