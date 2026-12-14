// Delegates lesson topic evaluation directly to the real in-browser Zed compiler
// WebAssembly (`docs/site/wasm/zed_playground.wasm`) so arbitrary live edits work.

import { loadPlaygroundCompiler } from './playground_wasm.js';

export function createLessonRunner(profiles, loader = loadPlaygroundCompiler) {
  const requests = new Map();

  async function evaluate(topic, code, { sessionId = topic?.id || 'default', profile = '#playground' } = {}) {
    const ticket = Symbol();
    requests.set(sessionId, ticket);
    if (!profiles.get(profile)) {
      throw new Error('Unknown profile ' + profile);
    }
    const compiler = await loader();
    if (requests.get(sessionId) !== ticket) {
      throw new Error('A newer edit replaced this evaluation');
    }
    const res = compiler.evaluate(code);
    if (!res.ok) {
      return {
        ok: false,
        mode: 'wasm',
        error: res.error || 'Compilation failed',
        diagnostics: res.diagnostics || [],
        inlays: [],
        repairs: [],
      };
    }
    return {
      ok: true,
      mode: 'wasm',
      output: res.canonical,
      value: res.value,
      stdout: res.stdout || '',
      fields: res.fields || {},
      inlays: res.inlays || [],
      symbols: res.symbols || [],
      lines: res.lines || [],
      repairs: [],
    };
  }

  return {
    async evaluate(...args) {
      try {
        return await evaluate(...args);
      } catch (error) {
        return { ok: false, mode: 'error', error: error.message, inlays: [], repairs: [] };
      }
    },
    reset(id) {
      return requests.delete(id);
    },
  };
}
