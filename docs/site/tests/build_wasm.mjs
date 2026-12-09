// node docs/site/tests/build_wasm.mjs path/to/zedc [--check]
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {site, siteSources} from './site_sources.mjs';

const zedc = process.argv[2] ?? 'zedc';
const work = fs.mkdtempSync(path.join(os.tmpdir(), 'zed-site-'));
const blobs = new Map();
const seen = new Set();
try {
  for (const {id, code, expected} of siteSources()) {
    const key = id + '\0' + code;
    if (seen.has(key)) continue;
    seen.add(key);
    const src = path.join(work, id + '.zed');
    const out = path.join(work, id + '.wasm');
    fs.writeFileSync(src, code);
    execFileSync(zedc, ['check', '--dot-assign', '--deny-warnings', src], {stdio: ['ignore','ignore','inherit']});
    execFileSync(zedc, ['build', '--dot-assign', '--target', 'wasm', '--standalone', src, '-o', out]);
    const bytes = fs.readFileSync(out);
    const {instance} = await WebAssembly.instantiate(bytes);
    assert.equal('int:' + instance.exports.main(), expected, id);
    if (blobs.has(id)) {
      const base = blobs.get(id);
      const baseDigit = base.indexOf('dial:') + 5;
      const variant = Buffer.from(base);
      assert.ok(baseDigit >= 5 && baseDigit === bytes.indexOf('dial:') + 5, id);
      variant[baseDigit] = bytes[baseDigit];
      assert.deepEqual(variant, bytes, id + ': only the input field may vary');
    } else {
      blobs.set(id, bytes);
    }
  }
  for (const [id, bytes] of blobs) {
    const dest = new URL('wasm/' + id + '.wasm', site);
    if (process.argv.includes('--check')) assert.deepEqual(bytes, fs.readFileSync(dest), id);
    else fs.writeFileSync(dest, bytes);
  }
  console.log(`${seen.size} distinct programs, ${blobs.size} standalone modules`);
} finally {
  fs.rmSync(work, {recursive:true, force:true});
}
