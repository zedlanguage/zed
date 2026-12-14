// Interactive showcase tab switcher and zero-dependency syntax highlighting for the Zed landing page.
// Every snippet below is compiled and run by `tests/verify_site.mjs` against the live in-browser
// compiler, and must produce exactly `expected`; `output` is the friendly rendering of that value.
import { highlightZed } from './highlight.js';

export const SHOWCASE_EXAMPLES = [
  {
    id: 'loops-records',
    tab: '1. Loops & Records',
    kicker: 'Lesson 1 · Pure expressions, records & loop generations',
    title: 'Clear state transitions with acc\' and dot-exposed .total\'',
    blurb:
      'Values never secretly mutate. In a loop, write a trailing acc\' to return one scalar value, or dot-expose .total\' and .count\' to return a named record — both compile to tight register loops with zero heap allocations.',
    topicAnchor: '#showcase-overview',
    topicLabel: 'Try loop generations live',
    expected: 'int:185',
    output: '185',
    code: `// Loop generations: trailing \`acc'\` returns one value; dot-exposed \`.total'\` returns a record.
sumTriples(n: int[1..]) -> int = loop i {
  initial acc = 0;
  while i < n;
  acc' = acc + (i + 1) * 3;
  acc'
};

tally(n: int[1..]) = loop i {
  initial .total = 0;
  initial .count = 0;
  while i < n;
  .total' = total + (i + 1) * 10;
  .count' = count + 1;
};

stats = tally(5);
sumTriples(4) + stats.total + stats.count`,
  },
  {
    id: 'calculus',
    tab: '2. Units, Calculus & AD',
    kicker: 'Lesson 2 · SI & affine units, symbolic calculus & built-in AD',
    title: 'derivative() and grad() know that meters per second is a speed',
    blurb:
      'Attach real SI & affine units (m, s, °C, K) to ordinary numbers and differentiate with symbolic calculus (derivative, integral, simplify) or built-in AD (grad, jvp, vjp, hvp). Zed checks every unit at compile time and erases them so the binary runs raw machine math.',
    topicAnchor: '#showcase-ad-proofs-ffi',
    topicLabel: 'Try calculus with units live',
    expected: 'f64:0x403d6e147ae147ae',
    output: '29.43 (m/s)',
    code: `// Distance in meters as a function of time in seconds.
fall(t: f64 with units("s")) -> f64 with units("m") =
  0.5 * (9.81 with units("m s^-2")) * t * t;

// Exact symbolic derivative; Zed infers its unit as m s^-1.
velocity = derivative(fall);
velocity(3.0 with units("s"))`,
  },
  {
    id: 'binary-codecs',
    tab: '3. Binary Codecs',
    kicker: 'Lesson 3 · Lossless bidirectional binary grammars',
    title: 'Pack and decode TCP/IP headers with checked bit ranges',
    blurb:
      'Define wire layouts once with exact integer ranges (int[0..=65535]) or declarative binary grammars. Zed checks every field width and round-trip so packet encoders and decoders stay lossless and never overflow.',
    topicAnchor: '#c-ffi-dlpack',
    topicLabel: 'Try the TCP/IP codec live',
    expected: 'int:8523',
    output: '8523',
    code: `// Lossless bidirectional TCP port + flags codec: pack to wire bits, decode back identically.
packTcp(src: int[0..=65535], dst: int[0..=65535], syn: bool, ack: bool) -> int {
  flags = (if syn then 2 else 0) + (if ack then 16 else 0);
  shl(src, 24) + shl(dst, 8) + flags
}

wire = packTcp(443, 8080, true, true);
src = bitAnd(shr(wire, 24), 65535);
dst = bitAnd(shr(wire, 8), 65535);
src + dst`,
  },
  {
    id: 'parallel-wavefronts',
    tab: '4. Wavefront DP & >< / scan',
    kicker: 'Lesson 4 · Recursive & loop wavefront DP, >< reductions & prefix scan',
    title: 'Write recursion, loops, or a table equation; Zed parallelizes each diagonal',
    blurb:
      'Write dynamic programming as naive recursion, nested loops, or a declarative table equation — and combine collections with algebraic morphisms (>< and scan). Zed auto-parallelizes independent wavefront diagonals across cores with Perceus zero-RAM fusion and bit-identical answers.',
    topicAnchor: '#indexed-families',
    topicLabel: 'Explore wavefront tables live',
    expected: 'int:70',
    output: '70',
    code: `// Declarative 2D wavefront recurrence: cells on the same diagonal run in parallel automatically.
countPaths(rows: int[1..=8], cols: int[1..=8]) -> int {
  paths[r in 1..=rows][c in 1..=cols] = paths[r - 1][c] + paths[r][c - 1]
    with paths[0][c in 0..=cols] = 1,
    paths[r in 1..=rows][0] = 1;
  paths[rows][cols] else #notFound -> 0
}

countPaths(rows: 4, cols: 4)`,
  },
  {
    id: 'partial-evaluation',
    tab: '5. Unified PE & 536 B ELF',
    kicker: 'Lesson 5 · Unified partial evaluation (mix / Futamura) & 536 B static-syscall ELF',
    title: 'One pure function: folded, Futamura-specialized, or pruned to a 536 B ELF',
    blurb:
      'There is no separate compile-time dialect. Unified partial evaluation (mix) runs pure code early: constants fold, interpreters specialize via Futamura projection, 256-entry tables bake into .rodata, and dead-runtime pruning (--single-core, --no-threads, --freestanding) shrinks constant-I/O binaries down to a 536 B static-syscall Linux ELF.',
    topicAnchor: '#interleaved-pe',
    topicLabel: 'See partial evaluation live',
    expected: 'int:256',
    output: '256',
    code: `brighten(x: int[0..=255]) -> int = (x * x) div 255;

// Run by the compiler: KNOWN is just the constant 100.
KNOWN = brighten(160);

// A 256-entry table, built while compiling and stored in the binary.
TABLE = for i in 0..<256 { brighten(i) };

reading = 200;  // in a real program: from a sensor or a file
(TABLE[reading] else #outOfBounds -> 0) + KNOWN`,
  },
  {
    id: 'ports-security',
    tab: '6. Ports & @cryptosafe',
    kicker: 'Lesson 6 · Capability ports, deterministic replay & @cryptosafe',
    title: 'Explicit I/O ports and branch-free constant-time secrets',
    blurb:
      'Only functions given a capability port (like m.stdout) can talk to the outside world, making deterministic record-and-replay effortless. Add @cryptosafe and taint(#secret) so secrets compile to branch-free selects and can never leak through timing.',
    topicAnchor: '#showcase-units-security',
    topicLabel: 'Try @cryptosafe live',
    expected: 'int:49',
    output: '49',
    code: `// Only functions that receive a port can perform I/O; @cryptosafe forbids secret branches.
@cryptosafe
selectShare(secretBit: bool with taint(#secret), a: int[0..=255], b: int[0..=255]) -> int =
  if secretBit then a else b;

share = selectShare(true, 42, 7) + selectShare(false, 42, 7);
m.stdout <- "deterministic replay ok\\n";
share`,
  },
  {
    id: 'numerics-targets',
    tab: '7. 15 Floats & 6+1 Targets',
    kicker: 'Lesson 7 · 15-float GPU/CPU family, sub-byte ints & 6 native targets + WASI',
    title: 'Exact fractions, 15 float formats, sub-byte ints & zero-SDK cross-compilation',
    blurb:
      'From exact rat fractions and sub-byte integer ranges (u1, t1_58, i4, u4) up to all 15 GPU/CPU float formats (f4e2m1 through f128), Zed checks every bit width and cross-compiles natively to 6 native targets — Linux, macOS, Windows (x86_64 & aarch64) — plus WASI with no external SDK.',
    topicAnchor: '#numbers-strings',
    topicLabel: 'Explore exact & sub-byte numerics',
    expected: 'int:25',
    output: '25',
    code: `// Sub-byte range domains + exact fractions + target-specialized code generation.
type Nibble = int[0..=15];
type Trit = int[-1..=1];

scaleWeight(x: Nibble, w: Trit) -> int = x * w;

exact = (1r / 10r + 2r / 10r) == (3r / 10r);
bonus = @equivalent if target::has_intrinsic("bit.popcount") { 10 } else { 10 };
scaleWeight(15, 1) + (if exact then bonus else 0)`,
  },
];

export function initLandingShowcase() {
  const tabsRoot = document.getElementById('showcase-tabs');
  const panel = document.getElementById('showcase-panel');
  if (!tabsRoot || !panel) return;

  let activeIdx = 0;

  function renderPanel(idx) {
    activeIdx = idx;
    const ex = SHOWCASE_EXAMPLES[idx] || SHOWCASE_EXAMPLES[0];
    for (const btn of tabsRoot.querySelectorAll('[data-showcase-idx]')) {
      const selected = Number(btn.getAttribute('data-showcase-idx')) === idx;
      btn.classList.toggle('is-active', selected);
      btn.setAttribute('aria-selected', String(selected));
    }
    const kickerEl = panel.querySelector('[data-showcase-kicker]');
    const titleEl = panel.querySelector('[data-showcase-title]');
    const blurbEl = panel.querySelector('[data-showcase-blurb]');
    const codeEl = panel.querySelector('[data-showcase-code]');
    const outEl = panel.querySelector('[data-showcase-output]');
    const ctaEl = panel.querySelector('[data-showcase-cta]');

    if (kickerEl) kickerEl.textContent = ex.kicker;
    if (titleEl) titleEl.textContent = ex.title;
    if (blurbEl) blurbEl.textContent = ex.blurb;
    if (codeEl) codeEl.innerHTML = highlightZed(ex.code);
    if (outEl) outEl.textContent = ex.output;
    if (ctaEl) {
      ctaEl.setAttribute('href', ex.topicAnchor);
      ctaEl.textContent = `${ex.topicLabel} \u2192`;
    }
  }

  tabsRoot.innerHTML = SHOWCASE_EXAMPLES.map(
    (ex, i) =>
      `<button class="showcase-tab${i === 0 ? ' is-active' : ''}" type="button" role="tab" aria-selected="${i === 0}" data-showcase-idx="${i}">${ex.tab}</button>`,
  ).join('');

  tabsRoot.addEventListener('click', (ev) => {
    const btn = ev.target.closest('[data-showcase-idx]');
    if (!btn) return;
    renderPanel(Number(btn.getAttribute('data-showcase-idx')));
  });

  renderPanel(activeIdx);
}
