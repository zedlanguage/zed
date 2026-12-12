// Interactive showcase tab switcher and zero-dependency syntax highlighting for the Zed landing page.
import { highlightZed } from './highlight.js';

export const SHOWCASE_EXAMPLES = [
  {
    id: 'refinements',
    tab: 'Refinements & Failures',
    kicker: 'Set-Theoretic Types + #atom Failures',
    title: 'Division-by-zero & invalid ranges eliminated at compile time',
    blurb:
      'Refinement domains like int[1..] are checked statically across branches. Failure atoms (#divZero) compose as ordinary union values — no exceptions, no nulls, no hidden control flow.',
    topicAnchor: '#failure-as-data',
    topicLabel: 'Try Failure-as-Data in Live Playground',
    output: '70',
    code: `// Refinement types eliminate invalid ranges statically;
// failure atoms compose cleanly with zero exceptions or nulls.
safe_ratio(num: int, den: int) -> int | #divZero =
  if den == 0 then #divZero else num / den;

scaled_ratio(a: int, b: int, scale: int[1..]) -> int {
  q = safe_ratio(a, b) else #divZero -> 0;
  q * scale
}

main() -> int = scaled_ratio(42, 6, 10) + scaled_ratio(42, 0, 10);`,
  },
  {
    id: 'units',
    tab: 'Units & Calculus',
    kicker: 'Functorial Dimensional Analysis + Symbolic/AD',
    title: 'Exact derivative & integral with erased physical units',
    blurb:
      'Physical dimensions propagate symbolically through derivative, integral, gradient, and jvp/vjp (m / s -> m s^-1) and erase completely before codegen for zero runtime overhead.',
    topicAnchor: '#units-affine',
    topicLabel: 'Try Units & Calculus in Live Playground',
    output: '48.2',
    code: `// Units propagate symbolically through derivative & integral
// and erase completely at compile time (zero runtime cost).
pos(t: f64 with units("s")) -> f64 with units("m") =
  (4.9 with units("m s^-2")) * t * t
  + (3.0 with units("m s^-1")) * t;

main() -> f64 {
  vel = derivative(pos);
  v_at_2 = vel(2.0 with units("s"));
  p_at_2 = integral(vel, 2.0 with units("s"), 0.0 with units("m"));
  (v_at_2 without units("m s^-1")) + (p_at_2 without units("m"))
}`,
  },
  {
    id: 'parallel',
    tab: 'Parallel DDG & Loops',
    kicker: 'Deterministic Parallelism + Unified acc / acc\'',
    title: 'Automatic dataflow parallelism & transparent loop state',
    blurb:
      'Independent bindings form parallel dataflow branches with bit-identical 1-core == N-core results. Inside loops, acc always means pre-update state and acc\' is DAG-scheduled post-update.',
    topicAnchor: '#ddg-parallelism',
    topicLabel: 'Explore DDG Visualizer & Playground',
    output: '1463',
    code: `// Default-local blocks, dot-exposed Form 2 records, and acc / acc'.
summarize(xs: [int]) {
  total = loop i {
    initial acc = 0;
    while i < xs.len;
    v = xs[i] else #outOfBounds -> 0;
    acc' = acc + v;
    acc'
  };
  .count = xs.len;
  .sum = total;
}

main() -> int {
  // Independent calls schedule in parallel with identical results.
  left = summarize([1, 2, 3, 4]);
  right = summarize([10, 20, 30]);
  (left.count + left.sum) * 100 + (right.count + right.sum)
}`,
  },
  {
    id: 'security',
    tab: '@cryptosafe & Ports',
    kicker: 'Static Constant-Time + Capability Ports',
    title: 'Branchless constant-time proofs & pure-by-default I/O',
    blurb:
      '@cryptosafe statically rejects secret-dependent branches and memory indexing. Functions are pure by default — filesystem, network, clock, and PMU access require explicit capability ports.',
    topicAnchor: '#showcase-units-security',
    topicLabel: 'Try @cryptosafe & Ports in Live Playground',
    output: '2068',
    code: `// @cryptosafe rejects secret-dependent branches at compile time.
@cryptosafe
ct_select(flag: int[0..=1], a: int, b: int) -> int =
  b + (a - b) * flag;

// Pure by default: I/O requires explicit capability ports.
main() -> int {
  chosen = ct_select(1, 2026, 9999);
  fallback = ct_select(0, 2026, 42);
  chosen + fallback
}`,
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
