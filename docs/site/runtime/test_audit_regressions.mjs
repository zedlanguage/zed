// Regression tests for JS playground parser recursion cap and Wasm bridge cleanup.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

import { loadPlaygroundCompiler } from './playground_wasm.js';
import { parseProgram } from './reactive_parser.js';

// 1. Deeply nested parenthesized and unary expressions must return a clean
//    diagnostic `{ ok: false, error }` instead of throwing RangeError.
{
  const deepParens = '('.repeat(5000) + '1' + ')'.repeat(5000);
  const resParens = parseProgram(`x = ${deepParens};\nx`);
  assert.equal(resParens.ok, false);
  assert.match(resParens.error, /depth/i);

  const deepUnary = '-'.repeat(5000) + '1';
  const resUnary = parseProgram(`x = ${deepUnary};\nx`);
  assert.equal(resUnary.ok, false);
  assert.match(resUnary.error, /depth/i);
}

// 2. Wasm bridge `invoke` must deallocate `inPtr` in a `finally` block when
//    a Wasm export traps, preventing permanent linear-memory leaks.
{
  // Minimal valid Wasm module:
  // - memory (1 page) exported as "memory"
  // - mutable i32 global 0 = live_allocs (starts at 0)
  // - alloc(len: i32) -> i32: if live_allocs != 0 return 0; else live_allocs = 1; return 1024
  // - dealloc(ptr: i32, len: i32): live_allocs = 0
  // - eval_zed(ptr: i32, len: i32) -> i64: unreachable (simulates Wasm trap)
  // - check_zed(ptr: i32, len: i32) -> i64: writes "{}" at 2048 and returns (2048 << 32) | 2
  const sec = (id, payload) => [id, payload.length, ...payload];
  const str = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
  const typeSec = sec(1, [
    3, // 3 function types
    0x60, 1, 0x7f, 1, 0x7f,       // type 0: (i32) -> i32
    0x60, 2, 0x7f, 0x7f, 0,       // type 1: (i32, i32) -> ()
    0x60, 2, 0x7f, 0x7f, 1, 0x7e, // type 2: (i32, i32) -> i64
  ]);
  const funcSec = sec(3, [4, 0, 1, 2, 2]); // alloc, dealloc, eval_zed, check_zed
  const memSec = sec(5, [1, 0, 1]);        // 1 memory, min 1 page
  const globSec = sec(6, [1, 0x7f, 1, 0x41, 0, 0x0b]); // mut i32 = 0
  const expSec = sec(7, [
    5,
    ...str('memory'), 0x02, 0,
    ...str('alloc'), 0x00, 0,
    ...str('dealloc'), 0x00, 1,
    ...str('eval_zed'), 0x00, 2,
    ...str('check_zed'), 0x00, 3,
  ]);
  // Body 0 (alloc): if (global.get 0) { return 0 } global.set 0 (1); return 1024 (LEB128: 0x80, 0x08)
  const b0 = [0, 0x23, 0, 0x04, 0x40, 0x41, 0, 0x0f, 0x0b, 0x41, 1, 0x24, 0, 0x41, 0x80, 0x08, 0x0b];
  // Body 1 (dealloc): global.set 0 (0)
  const b1 = [0, 0x41, 0, 0x24, 0, 0x0b];
  // Body 2 (eval_zed): unreachable
  const b2 = [0, 0x00, 0x0b];
  // Body 3 (check_zed): store '{' (123) at 2048, '}' (125) at 2049, return (2048n << 32n) | 2n
  // 2048 in signed LEB128 = 0x80, 0x10; 2049 = 0x81, 0x10
  // (2048 << 32) | 2 = 8796093022210 = 0x800_0000_0002 -> signed LEB128: 0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02
  const b3 = [
    0,
    0x41, 0x80, 0x10, 0x41, 0xfb, 0x00, 0x3a, 0, 0, // i32.store8 (2048, 123 '{')
    0x41, 0x81, 0x10, 0x41, 0xfd, 0x00, 0x3a, 0, 0, // i32.store8 (2049, 125 '}')
    0x42, 0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02, // i64.const (2048 << 32) | 2
    0x0b,
  ];
  const codeSec = sec(10, [4, b0.length, ...b0, b1.length, ...b1, b2.length, ...b2, b3.length, ...b3]);
  const wasmBytes = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...typeSec, ...funcSec, ...memSec, ...globSec, ...expSec, ...codeSec]);

  const tmpPath = path.join(os.tmpdir(), `zed_pg_leak_test_${process.pid}.wasm`);
  await fs.writeFile(tmpPath, wasmBytes);
  try {
    const compiler = await loadPlaygroundCompiler(pathToFileURL(tmpPath));
    assert.throws(() => compiler.evaluate('trigger trap'), /unreachable/i);
    // If `evaluate` freed `inPtr` in `finally`, `alloc` succeeds for `check`.
    const res = compiler.check('ok');
    assert.deepEqual(res, {});
  } finally {
    await fs.rm(tmpPath, { force: true });
  }
}

console.log('AUDIT_JS_REGRESSIONS_OK');
