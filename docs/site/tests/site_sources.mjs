// Inventory every executable and expected-error snippet shipped to the live playground.
import fs from 'node:fs';
export const site = new URL('../', import.meta.url);
const json = (file) => JSON.parse(fs.readFileSync(new URL(file, site), 'utf8'));

export function siteSources() {
  const sources = [];
  function add(entry, origin) {
    if (entry.mode === 'expected_error') return;
    const code = entry.code ?? entry.tryCode;
    if (typeof code !== 'string' || !code.trim() || typeof entry.expectedOutput !== 'string' || !entry.expectedOutput.trim()) {
      throw new Error(`Invalid snippet or result in ${origin}`);
    }
    sources.push({
      id: entry.id || origin,
      code,
      expected: entry.expectedOutput,
      expectedStdout: entry.expectedStdout,
      origin,
    });
  }
  for (const file of fs.readdirSync(new URL('pages/', site)).sort()) {
    if (!file.endsWith('.json') || file === 'index.json') continue;
    const page = json('pages/' + file);
    for (const entry of [...page.examples, ...page.experiments]) add(entry, file);
  }
  for (const topic of json('toc.json').tiers.flatMap((tier) => tier.topics)) {
    add(topic.example, 'toc/' + topic.id);
    add(topic.experiment, 'toc/' + topic.id);
  }
  return sources;
}
