// Browser & Node.js bridge for the real in-browser Zed compiler + kernel WASM
// (`docs/site/wasm/zed_playground.wasm`, zero external dependencies).

const encoder = new TextEncoder();
const decoder = new TextDecoder();

let cachedInstancePromise = null;

async function fetchWasmBytes(wasmUrl) {
  if (wasmUrl.protocol === 'file:' && typeof process !== 'undefined' && process.versions?.node) {
    const fs = await import('node:fs/promises');
    return fs.readFile(wasmUrl);
  }
  const resp = await fetch(wasmUrl);
  if (!resp.ok) {
    throw new Error(`Unable to load Zed compiler WebAssembly (HTTP ${resp.status})`);
  }
  return resp.arrayBuffer();
}

export async function loadPlaygroundCompiler(customUrl) {
  if (!customUrl && cachedInstancePromise) {
    return cachedInstancePromise;
  }
  const url = customUrl || new URL('../wasm/zed_playground.wasm', import.meta.url);
  const promise = (async () => {
    const bytes = await fetchWasmBytes(url);
    const { instance } = await WebAssembly.instantiate(bytes);
    const exports = instance.exports;
    if (
      typeof exports.alloc !== 'function' ||
      typeof exports.dealloc !== 'function' ||
      typeof exports.eval_zed !== 'function' ||
      !(exports.memory instanceof WebAssembly.Memory)
    ) {
      throw new Error('Invalid zed_playground.wasm ABI exports');
    }

    function invoke(fnName, source) {
      const fn = exports[fnName];
      if (typeof fn !== 'function') {
        throw new Error(`Missing WASM export ${fnName}`);
      }
      const input = encoder.encode(String(source ?? ''));
      const inPtr = exports.alloc(input.length) >>> 0;
      if (inPtr === 0) throw new Error('WASM allocator returned null');
      let packed;
      try {
        new Uint8Array(exports.memory.buffer, inPtr, input.length).set(input);
        packed = BigInt(fn(inPtr, input.length));
      } finally {
        exports.dealloc(inPtr, input.length);
      }

      const outPtr = Number((packed >> 32n) & 0xffffffffn);
      const outLen = Number(packed & 0xffffffffn);
      if (outPtr === 0) throw new Error('WASM returned empty response buffer');
      let jsonText;
      try {
        jsonText = decoder.decode(new Uint8Array(exports.memory.buffer, outPtr, outLen));
      } finally {
        exports.dealloc(outPtr, outLen);
      }
      return JSON.parse(jsonText);
    }

    return {
      evaluate(source) {
        return invoke('eval_zed', source);
      },
      check(source) {
        return invoke('check_zed', source);
      },
      format(source) {
        return invoke('format_zed', source);
      },
    };
  })().catch((err) => {
    if (!customUrl) cachedInstancePromise = null;
    throw err;
  });

  if (!customUrl) {
    cachedInstancePromise = promise;
  }
  return promise;
}

/**
 * Creates a clean playground runner backed directly by `zed_playground.wasm`,
 * supporting arbitrary live Zed edits, syntax/type/unit diagnostics, and
 * canonical formatting right in the browser.
 */
export function createPlaygroundRunner(loader = loadPlaygroundCompiler) {
  return {
    async evaluate(source) {
      const compiler = await loader();
      return compiler.evaluate(source);
    },
    async check(source) {
      const compiler = await loader();
      return compiler.check(source);
    },
    async format(source) {
      const compiler = await loader();
      return compiler.format(source);
    },
  };
}

if (typeof window !== 'undefined') {
  window.ZedPlayground = createPlaygroundRunner();
  window.dispatchEvent(new CustomEvent('zed-runner-ready'));
}
