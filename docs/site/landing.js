// Interactive showcase tab switcher and zero-dependency syntax highlighting for the Zed landing page.
// Every snippet below is compiled and run by `tests/verify_site.mjs` against the live in-browser
// compiler, and must produce exactly `expected`; `output` is the friendly rendering of that value.
import { highlightZed } from './highlight.js';

export const SHOWCASE_EXAMPLES = [
  {
    id: 'failures',
    tab: 'No Crashes',
    kicker: 'Exact types + failures as values',
    title: 'Division by zero and bad ranges caught before your program runs',
    blurb:
      'Types are sets of values (int[1..] means "1 or more"), and anything that can fail says so in its type. You handle failures with a short else clause, right where they happen: no exceptions, no nulls, no surprises.',
    topicAnchor: '#showcase-types-failures',
    topicLabel: 'Try exact types live',
    expected: 'int:70',
    output: '70',
    code: `// Failure is part of the type: no exceptions, no nulls.
safeRatio(num: int, den: int) -> int | #divByZero = num div den;

// Types are sets of values: \`scale\` can only be 1 or more.
scaledRatio(a: int, b: int, scale: int[1..]) -> int {
  q = safeRatio(a, b) else #divByZero -> 0;
  q * scale
}

main() -> int = scaledRatio(42, 6, 10) + scaledRatio(42, 0, 10);`,
  },
  {
    id: 'calculus',
    tab: 'Units & Calculus',
    kicker: 'Physical units + built-in symbolic calculus',
    title: 'derivative() knows that meters per second is a speed',
    blurb:
      'Attach real units to ordinary numbers and differentiate ordinary functions. Zed computes the exact derivative symbolically, derives its unit (m to m s^-1), checks everything at compile time, and then erases the units: the running code is a single multiply.',
    topicAnchor: '#showcase-ad-proofs-ffi',
    topicLabel: 'Try calculus with units live',
    expected: 'f64:0x403d6e147ae147ae',
    output: '29.43 (m/s)',
    code: `// Position in meters as a function of time in seconds.
fall(t: f64 with units("s")) -> f64 with units("m") =
  0.5 * (9.81 with units("m s^-2")) * t * t;

main() -> f64 {
  // Exact symbolic derivative; its unit is inferred as m s^-1.
  velocity = derivative(fall);
  velocity(3.0 with units("s"))
}`,
  },
  {
    id: 'parallel',
    tab: 'Zero-Lock Multicore',
    kicker: 'Proved acyclic dependency graphs',
    title: 'Independent work runs on every core, with no locks and no races',
    blurb:
      'Values never change after they are created, so the compiler proves which work is independent and spreads it across cores automatically. Totals combine in a fixed tree order, so 1 core and 64 cores give bit-identical answers.',
    topicAnchor: '#ddg-parallelism',
    topicLabel: 'Explore automatic parallelism',
    expected: 'int:1463',
    output: '1463',
    code: `summarize(xs: [int]) {
  .count = xs.len;
  // Fixed-order tree reduction: same bits on 1 core or 64.
  .sum = xs >< (+) else #empty -> 0;
}

main() -> int {
  // Neither call reads the other: Zed may run them in parallel.
  left = summarize([1, 2, 3, 4]);
  right = summarize([10, 20, 30]);
  (left.count + left.sum) * 100 + (right.count + right.sum)
}`,
  },
  {
    id: 'partial-evaluation',
    tab: 'Runs at Compile Time',
    kicker: 'Universal partial evaluation',
    title: 'One pure function: folded, baked into a table, or run live',
    blurb:
      'There is no separate compile-time dialect. Whenever a function\'s inputs are already known, the compiler simply runs it: constants fold, a 256-entry lookup table is baked into the binary, proved checks vanish, and the runtime itself is specialized for each target.',
    topicAnchor: '#interleaved-pe',
    topicLabel: 'See partial evaluation live',
    expected: 'int:256',
    output: '256',
    code: `brighten(x: int[0..=255]) -> int = (x * x) div 255;

// Run by the compiler: KNOWN is just the constant 100.
KNOWN = brighten(160);

// A 256-entry table, built while compiling and stored in the binary.
TABLE = for i in 0..<256 { brighten(i) };

main() -> int {
  reading = 200;  // in a real program: from a sensor or a file
  (TABLE[reading] else #outOfBounds -> 0) + KNOWN
}`,
  },
  {
    id: 'security',
    tab: 'Constant-Time Secrets',
    kicker: '@cryptosafe + secret taint',
    title: 'Secrets can never steer a branch or a memory lookup',
    blurb:
      'Mark a function @cryptosafe and a value as secret, and Zed guarantees the secret never controls a jump, a loop, or a table index. An if on a secret compiles to a branch-free select, closing timing side channels.',
    topicAnchor: '#showcase-units-security',
    topicLabel: 'Try @cryptosafe live',
    expected: 'int:49',
    output: '49',
    code: `@cryptosafe
selectShare(bit: bool with taint(#secret), a: int[0..=255], b: int[0..=255]) -> int =
  if bit then a else b;  // compiled branch-free: timing never reveals \`bit\`

main() -> int = selectShare(true, 42, 7) + selectShare(false, 42, 7);`,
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
