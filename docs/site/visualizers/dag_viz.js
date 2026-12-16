function escapeXml(value) {
  return String(value)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&#39;');
}

function clamp(num, min, max) {
  const n = Number.isFinite(num) ? Math.trunc(num) : min;
  return Math.max(min, Math.min(max, n));
}

function svgDefs(prefix) {
  return (
    `<defs>` +
    `<marker id="${prefix}-arrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">` +
    `<path d="M 0 1 L 10 5 L 0 9 z" fill="#7aa2f7"/>` +
    `</marker>` +
    `<marker id="${prefix}-cancel" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">` +
    `<path d="M 0 1 L 10 5 L 0 9 z" fill="#f7768e"/>` +
    `</marker>` +
    `</defs>`
  );
}

function box(x, y, w, h, title, subtitle, stroke, fill, extraAttrs = '') {
  return (
    `<g${extraAttrs}>` +
    `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="8" fill="${fill}" stroke="${stroke}" stroke-width="1.6"/>` +
    `<text x="${x + w / 2}" y="${y + 21}" text-anchor="middle" fill="#e6edf6" font-size="12" font-weight="600" font-family="monospace">${escapeXml(title)}</text>` +
    `<text x="${x + w / 2}" y="${y + 38}" text-anchor="middle" fill="#9fb0c8" font-size="10.5" font-family="sans-serif">${escapeXml(subtitle)}</text>` +
    `</g>`
  );
}

export function renderDdgSvg({ parallelBool = true } = {}) {
  const mode = parallelBool ? 'parallel' : 'sequential';
  const nodes = parallelBool
    ? [
        box(24, 34, 136, 48, 'a = parse(src)', 'Worker Lane 1', '#7aa2f7', '#1a2538', ' data-lane="1"'),
        box(24, 142, 136, 48, 'b = load(cfg)', 'Worker Lane 2', '#4fd1c5', '#172b32', ' data-lane="2"'),
        box(216, 34, 152, 48, 'p = check(a)', 'Parallel LHS', '#7aa2f7', '#1a2538', ' data-lane="1"'),
        box(216, 142, 152, 48, 'q = check(b)', 'Parallel RHS', '#4fd1c5', '#172b32', ' data-lane="2"'),
        box(426, 88, 186, 52, 'ok = p &&& q', 'Cancel other branch on false', '#9ece6a', '#1d2d22', ' data-node="join"'),
      ]
    : [
        box(18, 88, 126, 48, 'a = parse(src)', 'Step 1', '#9fb0c8', '#1a2230', ' data-lane="0"'),
        box(168, 88, 126, 48, 'b = load(cfg)', 'Step 2', '#9fb0c8', '#1a2230', ' data-lane="0"'),
        box(318, 88, 132, 48, 'p = check(a)', 'Step 3', '#9fb0c8', '#1a2230', ' data-lane="0"'),
        box(474, 88, 148, 48, 'ok = p && check(b)', 'Step 4 (serial)', '#e0af68', '#2a2419', ' data-node="join"'),
      ];

  const edges = parallelBool
    ? [
        '<line x1="160" y1="58" x2="214" y2="58" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#ddg-arrow)"/>',
        '<line x1="160" y1="166" x2="214" y2="166" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#ddg-arrow)"/>',
        '<path d="M 368 58 L 424 106" fill="none" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#ddg-arrow)"/>',
        '<path d="M 368 166 L 424 122" fill="none" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#ddg-arrow)"/>',
        '<path d="M 292 84 C 314 112, 314 116, 292 140" fill="none" stroke="#f7768e" stroke-width="1.5" stroke-dasharray="4 3" marker-end="url(#ddg-cancel)"/>',
        '<text x="318" y="116" fill="#f7768e" font-size="10" font-family="sans-serif">cancel</text>',
      ]
    : [
        '<line x1="144" y1="112" x2="166" y2="112" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#ddg-arrow)"/>',
        '<line x1="294" y1="112" x2="316" y2="112" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#ddg-arrow)"/>',
        '<line x1="450" y1="112" x2="472" y2="112" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#ddg-arrow)"/>',
      ];

  const banner = parallelBool
    ? 'Critical path: 3 steps (2 parallel lanes + early &&& cancellation)'
    : 'Critical path: 4 steps (one at a time)';

  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 232" role="img" aria-label="Data-dependency graph visualization" data-viz="ddg" data-mode="${mode}">` +
    svgDefs('ddg') +
    `<rect x="0" y="0" width="640" height="232" rx="10" fill="#101520"/>` +
    edges.join('') +
    nodes.join('') +
    `<text x="24" y="216" fill="#9fb0c8" font-size="11" font-family="sans-serif">${escapeXml(banner)}</text>` +
    `</svg>`
  );
}

export function renderWavefrontSvg({ rows = 4, cols = 4, activeStep = 3 } = {}) {
  const rCount = clamp(rows, 1, 8);
  const cCount = clamp(cols, 1, 8);
  const maxStep = rCount + cCount - 2;
  const step = clamp(activeStep, 0, maxStep);

  const cellW = 76;
  const cellH = 44;
  const gap = 12;
  const padX = 48;
  const padY = 44;
  const width = padX * 2 + cCount * cellW + (cCount - 1) * gap;
  const height = padY + rCount * cellH + (rCount - 1) * gap + 48;

  const parts = [];
  let activeCount = 0;

  for (let c = 0; c < cCount; c += 1) {
    const cx = padX + c * (cellW + gap) + cellW / 2;
    parts.push(`<text x="${cx}" y="28" text-anchor="middle" fill="#9fb0c8" font-size="11" font-family="monospace">j=${c}</text>`);
  }
  for (let r = 0; r < rCount; r += 1) {
    const cy = padY + r * (cellH + gap) + cellH / 2 + 4;
    parts.push(`<text x="24" y="${cy}" text-anchor="middle" fill="#9fb0c8" font-size="11" font-family="monospace">i=${r}</text>`);
  }

  for (let r = 0; r < rCount; r += 1) {
    for (let c = 0; c < cCount; c += 1) {
      const diag = r + c;
      const x = padX + c * (cellW + gap);
      const y = padY + r * (cellH + gap);
      let state = 'pending';
      let fill = '#161c28';
      let stroke = '#2c384e';
      let textFill = '#8c9db5';

      if (diag < step) {
        state = 'done';
        fill = '#182b23';
        stroke = '#4fd1c5';
        textFill = '#cdeee9';
      } else if (diag === step) {
        state = 'active';
        fill = '#1f2d4d';
        stroke = '#7aa2f7';
        textFill = '#ffffff';
        activeCount += 1;
      }

      if (state === 'active') {
        if (r > 0) {
          parts.push(
            `<line x1="${x + cellW / 2}" y1="${y - gap + 2}" x2="${x + cellW / 2}" y2="${y - 2}" stroke="#7aa2f7" stroke-width="1.5" marker-end="url(#wf-arrow)"/>`,
          );
        }
        if (c > 0) {
          parts.push(
            `<line x1="${x - gap + 2}" y1="${y + cellH / 2}" x2="${x - 2}" y2="${y + cellH / 2}" stroke="#7aa2f7" stroke-width="1.5" marker-end="url(#wf-arrow)"/>`,
          );
        }
        if (r > 0 && c > 0) {
          parts.push(
            `<line x1="${x - gap + 2}" y1="${y - gap + 2}" x2="${x - 2}" y2="${y - 2}" stroke="#4fd1c5" stroke-width="1.4" marker-end="url(#wf-arrow)"/>`,
          );
        }
      }

      parts.push(
        `<g data-cell="${r},${c}" data-diag="${diag}" data-state="${state}">` +
          `<rect x="${x}" y="${y}" width="${cellW}" height="${cellH}" rx="7" fill="${fill}" stroke="${stroke}" stroke-width="1.6"/>` +
          `<text x="${x + cellW / 2}" y="${y + 20}" text-anchor="middle" fill="${textFill}" font-size="11.5" font-family="monospace">dp[${r}][${c}]</text>` +
          `<text x="${x + cellW / 2}" y="${y + 35}" text-anchor="middle" fill="#9fb0c8" font-size="9.5" font-family="sans-serif">t=${diag}</text>` +
          `</g>`,
      );
    }
  }

  const footer = `Wavefront step ${step} (i + j == ${step}): ${activeCount} independent cells execute in parallel`;
  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${width} ${height}" role="img" aria-label="Wavefront indexed family schedule" data-viz="wavefront" data-step="${step}" data-active-count="${activeCount}">` +
    svgDefs('wf') +
    `<rect x="0" y="0" width="${width}" height="${height}" rx="10" fill="#101520"/>` +
    parts.join('') +
    `<text x="${padX}" y="${height - 16}" fill="#9fb0c8" font-size="11" font-family="sans-serif">${escapeXml(footer)}</text>` +
    `</svg>`
  );
}

export function renderFrameRingSvg({ capacity = 4, windowDepth = 3, currentTick = 5 } = {}) {
  const cap = clamp(capacity, 2, 16);
  const win = clamp(windowDepth, 1, cap);
  const tick = Math.max(0, Math.trunc(Number.isFinite(currentTick) ? currentTick : 0));
  const activeSlot = tick % cap;

  const slotLabels = new Map();
  for (let offset = 0; offset < win; offset += 1) {
    if (tick - offset >= 0) {
      const slot = (tick - offset) % cap;
      slotLabels.set(slot, { offset, tickValue: tick - offset });
    }
  }

  const slotW = 114;
  const gap = 14;
  const padX = 24;
  const width = Math.max(540, padX * 2 + cap * slotW + (cap - 1) * gap);
  const height = 166;
  const blocks = [];

  for (let s = 0; s < cap; s += 1) {
    const x = padX + s * (slotW + gap);
    const y = 44;
    const live = slotLabels.get(s);
    const isHead = s === activeSlot;
    const fill = isHead ? '#1f2d4d' : live ? '#182b23' : '#161c28';
    const stroke = isHead ? '#7aa2f7' : live ? '#4fd1c5' : '#2c384e';
    const role = isHead ? 'head' : live ? 'window' : 'free';
    const frameTag = live ? (live.offset === 0 ? 'frames[0]' : `frames[-${live.offset}]`) : '(evicted)';
    const tickTag = live ? `tick t=${live.tickValue}` : 'reusable slot';

    blocks.push(
      `<g data-slot="${s}" data-role="${role}">` +
        `<rect x="${x}" y="${y}" width="${slotW}" height="68" rx="8" fill="${fill}" stroke="${stroke}" stroke-width="1.7"/>` +
        `<text x="${x + slotW / 2}" y="${y + 20}" text-anchor="middle" fill="#9fb0c8" font-size="10" font-family="monospace">slot[${s}]</text>` +
        `<text x="${x + slotW / 2}" y="${y + 39}" text-anchor="middle" fill="#e6edf6" font-size="12" font-weight="600" font-family="monospace">${escapeXml(frameTag)}</text>` +
        `<text x="${x + slotW / 2}" y="${y + 56}" text-anchor="middle" fill="#9fb0c8" font-size="10" font-family="sans-serif">${escapeXml(tickTag)}</text>` +
        `</g>`,
    );

    if (s < cap - 1) {
      const ax = x + slotW;
      blocks.push(
        `<line x1="${ax + 2}" y1="${y + 34}" x2="${ax + gap - 2}" y2="${y + 34}" stroke="#465572" stroke-width="1.4" marker-end="url(#ring-arrow)"/>`,
      );
    }
  }

  const wrapStartX = padX + (cap - 1) * (slotW + gap) + slotW / 2;
  const wrapEndX = padX + slotW / 2;
  blocks.push(
    `<path d="M ${wrapStartX} 112 C ${wrapStartX} 138, ${wrapEndX} 138, ${wrapEndX} 114" fill="none" stroke="#4fd1c5" stroke-width="1.4" stroke-dasharray="4 3" marker-end="url(#ring-arrow)"/>`,
  );

  const title = `Bounded Temporal Ring Buffer (capacity=${cap}, lookback=${win}, tick=${tick}, head=slot[${activeSlot}])`;
  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${width} ${height}" role="img" aria-label="Bounded frame ring buffer visualization" data-viz="frame_ring" data-tick="${tick}" data-capacity="${cap}" data-active-slot="${activeSlot}">` +
    svgDefs('ring') +
    `<rect x="0" y="0" width="${width}" height="${height}" rx="10" fill="#101520"/>` +
    `<text x="${padX}" y="26" fill="#e6edf6" font-size="11.5" font-weight="600" font-family="sans-serif">${escapeXml(title)}</text>` +
    blocks.join('') +
    `<text x="${padX}" y="${height - 10}" fill="#9fb0c8" font-size="10.5" font-family="sans-serif">Constant memory: older slots wrap around and reuse space in place.</text>` +
    `</svg>`
  );
}

export function renderDbspWaveSvg({ waveIndex = 1 } = {}) {
  const wave = clamp(waveIndex, 0, 999);
  const deltaInsert = `+1 ("k${wave}")`;
  const deltaDelete = wave > 0 ? `-1 ("k${wave - 1}")` : '0 (init)';
  const netCount = wave + 1;

  const stages = [
    box(20, 48, 134, 54, `Update #${wave}`, `${deltaInsert}, ${deltaDelete}`, '#7aa2f7', '#1a2538', ' data-stage="input"'),
    box(182, 48, 128, 54, 'Filter changes', 'Only changed rows', '#4fd1c5', '#172b32', ' data-stage="filter"'),
    box(338, 48, 144, 54, 'Incremental Join', 'Join new rows w/ state', '#e0af68', '#2a2419', ' data-stage="join"'),
    box(510, 48, 114, 54, 'Accumulate', `Total: ${netCount} rows`, '#9ece6a', '#1d2d22', ' data-stage="integrate"'),
  ];

  const links = [
    '<line x1="154" y1="75" x2="180" y2="75" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#dbsp-arrow)"/>',
    '<line x1="310" y1="75" x2="336" y2="75" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#dbsp-arrow)"/>',
    '<line x1="482" y1="75" x2="508" y2="75" stroke="#7aa2f7" stroke-width="1.8" marker-end="url(#dbsp-arrow)"/>',
    '<path d="M 567 102 C 567 132, 410 132, 410 104" fill="none" stroke="#4fd1c5" stroke-width="1.4" stroke-dasharray="4 3" marker-end="url(#dbsp-arrow)"/>',
    '<text x="488" y="138" text-anchor="middle" fill="#4fd1c5" font-size="10" font-family="sans-serif">previous state</text>',
  ];

  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 644 166" role="img" aria-label="Incremental stream update propagation" data-viz="dbsp" data-wave="${wave}">` +
    svgDefs('dbsp') +
    `<rect x="0" y="0" width="644" height="166" rx="10" fill="#101520"/>` +
    `<text x="20" y="28" fill="#e6edf6" font-size="11.5" font-weight="600" font-family="sans-serif">${escapeXml(`Incremental Stream Update #${wave}: work scales with changed rows, not total size`)}</text>` +
    links.join('') +
    stages.join('') +
    `<text x="20" y="152" fill="#9fb0c8" font-size="10.5" font-family="sans-serif">Added (+1) and removed (-1) rows cancel out before updating the output.</text>` +
    `</svg>`
  );
}

const MAX_REACTIVE_NODES = 256;

export function renderReactiveDagSvg(dagViz) {
  const rawNodes = Array.isArray(dagViz?.nodes) ? dagViz.nodes : [];
  const rawEdges = Array.isArray(dagViz?.edges) ? dagViz.edges : [];
  const count = Math.min(rawNodes.length, MAX_REACTIVE_NODES);
  const colRows = [0, 0, 0, 0, 0];
  const posById = new Map();
  const colW = 148;
  const colGap = 18;
  const boxW = 136;
  const boxH = 48;
  const rowGap = 16;
  const padX = 16;
  const padY = 40;
  const nodeParts = [];
  let maxCol = dagViz?.history ? 0 : 4;

  for (let i = 0; i < count; i += 1) {
    const nd = rawNodes[i];
    const stratum = clamp(nd.stratum ?? 0, 0, 4);
    const column = Math.max(0, Math.trunc(Number.isFinite(nd.column) ? nd.column : stratum));
    while (colRows.length <= column) colRows.push(0);
    if (column > maxCol) maxCol = column;
    const row = colRows[column];
    colRows[column] = row + 1;
    const x = padX + column * (colW + colGap);
    const y = padY + row * (boxH + rowGap);
    posById.set(nd.id, { x, y });
    const fill = escapeXml(nd.fill ?? '#1a2538');
    const stroke = escapeXml(nd.stroke ?? '#7aa2f7');
    const action = escapeXml(nd.action ?? 'InlineRecompute');
    const evalStatus = escapeXml(nd.evalStatus ?? 'evaluated');
    const attrs = ` data-node-id="${escapeXml(nd.id)}" data-stratum="${stratum}" data-action="${action}" data-eval-status="${evalStatus}"`;
    nodeParts.push(box(x, y, boxW, boxH, String(nd.name ?? '') + (dagViz.history ? ' = ' + nd.value : ''), `${nd.action ?? ''} · ${nd.evalStatus ?? ''}`, stroke, fill, attrs));
  }

  const edgeParts = [];
  for (let i = 0; i < rawEdges.length; i += 1) {
    const e = rawEdges[i];
    const a = posById.get(e.from);
    const b = posById.get(e.to);
    if (!a || !b) continue;
    edgeParts.push(
      `<line x1="${a.x + boxW}" y1="${a.y + boxH / 2}" x2="${b.x}" y2="${b.y + boxH / 2}" stroke="#5c6c88" stroke-width="1.5" marker-end="url(#rdag-arrow)"/>`,
    );
  }

  let maxRows = 1;
  for (let c = 0; c < colRows.length; c += 1) if (colRows[c] > maxRows) maxRows = colRows[c];
  const colCount = Math.max(1, maxCol + 1);
  const width = padX * 2 + colCount * (colW + colGap) - colGap;
  const height = padY + maxRows * (boxH + rowGap) + 28;
  const s = dagViz?.summary ?? {};
  const banner = `Live dependency graph · Update #${s.waveIndex ?? 0}`;

  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${width} ${height}" role="img" aria-label="Live reactive stratum DAG" data-viz="reactive_dag" data-profile="${escapeXml(s.profile ?? '#playground')}" data-wave="${s.waveIndex ?? 0}">` +
    svgDefs('rdag') +
    `<rect x="0" y="0" width="${width}" height="${height}" rx="10" fill="#101520"/>` +
    `<text x="${padX}" y="24" fill="#e6edf6" font-size="11.5" font-weight="600" font-family="sans-serif">${escapeXml(banner)}</text>` +
    edgeParts.join('') +
    nodeParts.join('') +
    `</svg>`
  );
}
