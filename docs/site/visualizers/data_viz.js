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

export function tensorOffset(row, col, rows, cols, mode = 'row_major') {
  if (mode === 'col_major') {
    return col * rows + row;
  }
  if (mode === 'xor_swizzle') {
    const isPow2 = cols > 0 && (cols & (cols - 1)) === 0;
    const swizzledCol = isPow2 ? col ^ (row % cols) : (col + row) % cols;
    return row * cols + swizzledCol;
  }
  return row * cols + col;
}

export function renderPersistentTreeSvg({ insertKey = 14 } = {}) {
  const key = Number.isFinite(Number(insertKey)) ? Math.trunc(Number(insertKey)) : 14;
  const goLeft = key < 8;
  const copiedIds = goLeft
    ? ['v2-8', 'v2-4', 'v2-2', `new-${key}`]
    : ['v2-8', 'v2-12', 'v2-15', `new-${key}`];

  const v1Nodes = [
    { id: 'v1-8', x: 150, y: 48, label: '8', rc: '1 ref', role: 'v1' },
    { id: 'v1-4', x: 86, y: 112, label: '4', rc: goLeft ? '1 ref' : '2 refs', role: goLeft ? 'v1' : 'shared' },
    { id: 'v1-12', x: 214, y: 112, label: '12', rc: goLeft ? '2 refs' : '1 ref', role: goLeft ? 'shared' : 'v1' },
    { id: 'v1-2', x: 52, y: 176, label: '2', rc: '1 ref', role: goLeft ? 'v1' : 'shared' },
    { id: 'v1-6', x: 118, y: 176, label: '6', rc: goLeft ? '2 refs' : '1 ref', role: 'shared' },
    { id: 'v1-10', x: 182, y: 176, label: '10', rc: goLeft ? '1 ref' : '2 refs', role: 'shared' },
    { id: 'v1-15', x: 248, y: 176, label: '15', rc: '1 ref', role: goLeft ? 'shared' : 'v1' },
  ];

  const v2Nodes = goLeft
    ? [
        { id: 'v2-8', x: 460, y: 48, label: "8'", rc: '1 ref', role: 'copied' },
        { id: 'v2-4', x: 396, y: 112, label: "4'", rc: '1 ref', role: 'copied' },
        { id: 'v2-2', x: 332, y: 176, label: "2'", rc: '1 ref', role: 'copied' },
        { id: `new-${key}`, x: 364, y: 240, label: String(key), rc: '1 ref', role: 'copied' },
      ]
    : [
        { id: 'v2-8', x: 460, y: 48, label: "8'", rc: '1 ref', role: 'copied' },
        { id: 'v2-12', x: 524, y: 112, label: "12'", rc: '1 ref', role: 'copied' },
        { id: 'v2-15', x: 588, y: 176, label: "15'", rc: '1 ref', role: 'copied' },
        { id: `new-${key}`, x: 556, y: 240, label: String(key), rc: '1 ref', role: 'copied' },
      ];

  const edges = [
    '<line x1="150" y1="68" x2="86" y2="94" stroke="#5c6c88" stroke-width="1.5"/>',
    '<line x1="150" y1="68" x2="214" y2="94" stroke="#5c6c88" stroke-width="1.5"/>',
    '<line x1="86" y1="132" x2="52" y2="158" stroke="#5c6c88" stroke-width="1.5"/>',
    '<line x1="86" y1="132" x2="118" y2="158" stroke="#5c6c88" stroke-width="1.5"/>',
    '<line x1="214" y1="132" x2="182" y2="158" stroke="#5c6c88" stroke-width="1.5"/>',
    '<line x1="214" y1="132" x2="248" y2="158" stroke="#5c6c88" stroke-width="1.5"/>',
  ];

  if (goLeft) {
    edges.push(
      '<line x1="460" y1="68" x2="396" y2="94" stroke="#7aa2f7" stroke-width="1.8"/>',
      '<line x1="396" y1="132" x2="332" y2="158" stroke="#7aa2f7" stroke-width="1.8"/>',
      '<line x1="332" y1="196" x2="364" y2="220" stroke="#7aa2f7" stroke-width="1.8"/>',
      '<path d="M 444 60 C 360 72, 290 92, 234 108" fill="none" stroke="#4fd1c5" stroke-width="1.6" stroke-dasharray="5 3"/>',
      '<path d="M 380 124 C 280 144, 180 156, 138 172" fill="none" stroke="#4fd1c5" stroke-width="1.5" stroke-dasharray="5 3"/>',
    );
  } else {
    edges.push(
      '<line x1="460" y1="68" x2="524" y2="94" stroke="#7aa2f7" stroke-width="1.8"/>',
      '<line x1="524" y1="132" x2="588" y2="158" stroke="#7aa2f7" stroke-width="1.8"/>',
      '<line x1="588" y1="196" x2="556" y2="220" stroke="#7aa2f7" stroke-width="1.8"/>',
      '<path d="M 440 58 C 310 68, 190 88, 106 108" fill="none" stroke="#4fd1c5" stroke-width="1.6" stroke-dasharray="5 3"/>',
      '<path d="M 504 124 C 410 144, 286 156, 202 172" fill="none" stroke="#4fd1c5" stroke-width="1.5" stroke-dasharray="5 3"/>',
    );
  }

  const renderNode = (node) => {
    const isCopied = node.role === 'copied';
    const isShared = node.role === 'shared';
    const fill = isCopied ? '#1f2d4d' : isShared ? '#182b23' : '#1a2230';
    const stroke = isCopied ? '#7aa2f7' : isShared ? '#4fd1c5' : '#5c6c88';
    return (
      `<g data-node-id="${escapeXml(node.id)}" data-node-role="${node.role}">` +
      `<circle cx="${node.x}" cy="${node.y}" r="20" fill="${fill}" stroke="${stroke}" stroke-width="1.8"/>` +
      `<text x="${node.x}" y="${node.y + 4}" text-anchor="middle" fill="#e6edf6" font-size="12" font-weight="600" font-family="monospace">${escapeXml(node.label)}</text>` +
      `<text x="${node.x}" y="${node.y + 32}" text-anchor="middle" fill="#9fb0c8" font-size="9.5" font-family="monospace">${escapeXml(node.rc)}</text>` +
      `</g>`
    );
  };

  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 300" role="img" aria-label="Persistent tree path copying and structural sharing" data-viz="persistent_tree" data-insert-key="${key}" data-copied-count="${copiedIds.length}">` +
    `<rect x="0" y="0" width="640" height="300" rx="10" fill="#101520"/>` +
    `<text x="150" y="22" text-anchor="middle" fill="#9fb0c8" font-size="11.5" font-weight="600" font-family="sans-serif">Version v1 (retained)</text>` +
    `<text x="460" y="22" text-anchor="middle" fill="#7aa2f7" font-size="11.5" font-weight="600" font-family="sans-serif">${escapeXml(`Version v2 = insert(v1, ${key})`)}</text>` +
    edges.join('') +
    v1Nodes.map(renderNode).join('') +
    v2Nodes.map(renderNode).join('') +
    `<text x="20" y="288" fill="#9fb0c8" font-size="10.5" font-family="sans-serif">Solid blue: only the ${copiedIds.length} nodes on the updated path are copied. Dashed teal: untouched subtrees are shared (freed when refs hit 0).</text>` +
    `</svg>`
  );
}

export function renderTypeLatticeSvg({ focus = 'narrow' } = {}) {
  const mode = focus === 'domain' ? 'domain' : 'narrow';
  const nodes = [
    { id: 'any', x: 310, y: 26, w: 112, label: 'any (Top)', hi: false },
    { id: 'union', x: 185, y: 80, w: 162, label: 'int | #divByZero', hi: mode === 'narrow' },
    { id: 'tag', x: 435, y: 80, w: 124, label: '#divByZero', hi: mode === 'narrow' },
    { id: 'int', x: 185, y: 136, w: 126, label: 'int', hi: true },
    { id: 'i64', x: 185, y: 190, w: 168, label: 'i64 = int[-2^63..2^63-1]', hi: mode === 'domain' },
    { id: 'u8', x: 435, y: 190, w: 158, label: 'u8 = int[0..=255]', hi: mode === 'domain' },
    { id: 'never', x: 310, y: 244, w: 124, label: 'never (Bottom)', hi: false },
  ];

  const lines = [
    '<line x1="310" y1="42" x2="185" y2="64" stroke="#465572" stroke-width="1.5"/>',
    '<line x1="310" y1="42" x2="435" y2="64" stroke="#465572" stroke-width="1.5"/>',
    '<line x1="185" y1="96" x2="185" y2="120" stroke="#7aa2f7" stroke-width="1.8"/>',
    '<line x1="266" y1="80" x2="373" y2="80" stroke="#f7768e" stroke-width="1.5" stroke-dasharray="4 3"/>',
    '<line x1="185" y1="152" x2="185" y2="174" stroke="#4fd1c5" stroke-width="1.7"/>',
    '<line x1="248" y1="146" x2="395" y2="174" stroke="#4fd1c5" stroke-width="1.7"/>',
    '<line x1="185" y1="206" x2="310" y2="228" stroke="#465572" stroke-width="1.5"/>',
    '<line x1="435" y1="206" x2="310" y2="228" stroke="#465572" stroke-width="1.5"/>',
  ];

  const caption =
    mode === 'narrow'
      ? 'Handling #divByZero with else removes it from the union, leaving a plain int.'
      : 'Machine integer types like u8 (0..=255) and i64 are exact ranges inside int.';

  const boxes = nodes
    .map((n) => {
      const fill = n.hi ? '#1f2d4d' : '#161c28';
      const stroke = n.hi ? '#7aa2f7' : '#3a4966';
      return (
        `<g data-type-node="${n.id}" data-highlighted="${n.hi}">` +
        `<rect x="${n.x - n.w / 2}" y="${n.y - 16}" width="${n.w}" height="32" rx="7" fill="${fill}" stroke="${stroke}" stroke-width="1.6"/>` +
        `<text x="${n.x}" y="${n.y + 4}" text-anchor="middle" fill="#e6edf6" font-size="11" font-family="monospace">${escapeXml(n.label)}</text>` +
        `</g>`
      );
    })
    .join('');

  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 620 286" role="img" aria-label="Set-theoretic type lattice and domain refinement" data-viz="type_lattice" data-focus="${mode}">` +
    `<rect x="0" y="0" width="620" height="286" rx="10" fill="#101520"/>` +
    lines.join('') +
    boxes +
    `<text x="20" y="274" fill="#9fb0c8" font-size="10.5" font-family="sans-serif">${escapeXml(caption)}</text>` +
    `</svg>`
  );
}

export function renderTensorLayoutSvg({ rows = 4, cols = 4, mode = 'row_major' } = {}) {
  const rCount = clamp(rows, 2, 6);
  const cCount = clamp(cols, 2, 6);
  const safeMode = mode === 'col_major' || mode === 'xor_swizzle' ? mode : 'row_major';
  const total = rCount * cCount;
  const bankColors = ['#263a5e', '#1f4440', '#3d3320', '#3d2538', '#2a3d24', '#2e2c4a'];

  const gridParts = [];
  const flatSlots = new Array(total);
  const colBankSets = Array.from({ length: cCount }, () => new Set());

  const cellSize = 44;
  const padX = 24;
  const padY = 42;
  for (let r = 0; r < rCount; r += 1) {
    for (let c = 0; c < cCount; c += 1) {
      const off = tensorOffset(r, c, rCount, cCount, safeMode);
      const bank = off % cCount;
      colBankSets[c].add(bank);
      flatSlots[off] = { r, c, off, bank };
      const x = padX + c * (cellSize + 6);
      const y = padY + r * (cellSize + 6);
      gridParts.push(
        `<g data-coord="${r},${c}" data-offset="${off}" data-bank="${bank}">` +
          `<rect x="${x}" y="${y}" width="${cellSize}" height="${cellSize}" rx="6" fill="${bankColors[bank % bankColors.length]}" stroke="#7aa2f7" stroke-width="1.2"/>` +
          `<text x="${x + cellSize / 2}" y="${y + 18}" text-anchor="middle" fill="#e6edf6" font-size="11" font-weight="600" font-family="monospace">${off}</text>` +
          `<text x="${x + cellSize / 2}" y="${y + 34}" text-anchor="middle" fill="#9fb0c8" font-size="9" font-family="monospace">B${bank}</text>` +
          `</g>`,
      );
    }
  }

  const colConflicts = colBankSets.reduce((acc, s) => acc + (rCount - s.size), 0);
  const memStartX = padX + cCount * (cellSize + 6) + 34;
  const memCellW = 34;
  const memCols = Math.min(8, total);
  const memParts = [];

  for (let i = 0; i < total; i += 1) {
    const slot = flatSlots[i];
    const gx = memStartX + (i % memCols) * (memCellW + 4);
    const gy = padY + Math.floor(i / memCols) * 48;
    const label = slot ? `(${slot.r},${slot.c})` : '-';
    const bank = slot ? slot.bank : 0;
    memParts.push(
      `<g data-flat-index="${i}">` +
        `<rect x="${gx}" y="${gy}" width="${memCellW}" height="38" rx="5" fill="${bankColors[bank % bankColors.length]}" stroke="#465572" stroke-width="1.1"/>` +
        `<text x="${gx + memCellW / 2}" y="${gy + 15}" text-anchor="middle" fill="#9fb0c8" font-size="9" font-family="monospace">[${i}]</text>` +
        `<text x="${gx + memCellW / 2}" y="${gy + 30}" text-anchor="middle" fill="#e6edf6" font-size="9.5" font-family="monospace">${escapeXml(label)}</text>` +
        `</g>`,
    );
  }

  const width = memStartX + memCols * (memCellW + 4) + 20;
  const height = Math.max(padY + rCount * (cellSize + 6), padY + Math.ceil(total / memCols) * 48) + 38;
  const summary = `Layout: ${safeMode} | 1-to-1 slots 0..${total - 1} | Column bank conflicts: ${colConflicts}`;

  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${width} ${height}" role="img" aria-label="Tensor memory layout visualization" data-viz="tensor_layout" data-mode="${safeMode}" data-col-conflicts="${colConflicts}">` +
    `<rect x="0" y="0" width="${width}" height="${height}" rx="10" fill="#101520"/>` +
    `<text x="${padX}" y="26" fill="#e6edf6" font-size="11.5" font-weight="600" font-family="sans-serif">Logical ${rCount}x${cCount} Coordinates (Offset + Bank)</text>` +
    `<text x="${memStartX}" y="26" fill="#4fd1c5" font-size="11.5" font-weight="600" font-family="sans-serif">Linear Memory [0..${total - 1}]</text>` +
    gridParts.join('') +
    memParts.join('') +
    `<text x="${padX}" y="${height - 12}" fill="#9fb0c8" font-size="10.5" font-family="sans-serif">${escapeXml(summary)}</text>` +
    `</svg>`
  );
}

export function renderUnitsSvg({ scenario = 'affine_ok' } = {}) {
  const presets = {
    affine_ok: {
      status: 'valid',
      left: { title: '20 °C (reading)', dim: 'Temperature point', kind: 'Position on scale' },
      op: '+',
      right: { title: '5 K (change)', dim: 'Temperature delta', kind: 'Amount of warming' },
      result: { title: '25 °C (reading)', dim: 'Temperature point', kind: 'Valid (0 runtime bytes)' },
      accent: '#9ece6a',
    },
    affine_err: {
      status: 'error',
      left: { title: '20 °C (reading)', dim: 'Temperature point', kind: 'Position on scale' },
      op: '+',
      right: { title: '10 °C (reading)', dim: 'Temperature point', kind: 'Position on scale' },
      result: { title: 'Compile Error', dim: 'Reading + Reading invalid', kind: 'Subtract for a K change' },
      accent: '#f7768e',
    },
    velocity: {
      status: 'valid',
      left: { title: '100 m', dim: 'L^1 T^0', kind: 'Distance' },
      op: '/',
      right: { title: '9.58 s', dim: 'L^0 T^1', kind: 'Duration' },
      result: { title: '10.44 m/s', dim: 'L^1 T^-1', kind: 'Speed (erased when compiled)' },
      accent: '#4fd1c5',
    },
    kinetic_energy: {
      status: 'valid',
      left: { title: '0.5 * 2 kg', dim: 'M^1', kind: 'Half Mass' },
      op: '*',
      right: { title: '(3 m/s)^2', dim: 'L^2 T^-2', kind: 'Squared Speed' },
      result: { title: '9 J', dim: 'L^2 M^1 T^-2', kind: 'Energy (zero runtime cost)' },
      accent: '#9ece6a',
    },
  };

  const spec = presets[scenario] || presets.affine_ok;
  const key = presets[scenario] ? scenario : 'affine_ok';

  const card = (x, item, stroke) =>
    `<g>` +
    `<rect x="${x}" y="42" width="164" height="74" rx="8" fill="#172030" stroke="${stroke}" stroke-width="1.7"/>` +
    `<text x="${x + 82}" y="66" text-anchor="middle" fill="#e6edf6" font-size="12" font-weight="600" font-family="monospace">${escapeXml(item.title)}</text>` +
    `<text x="${x + 82}" y="86" text-anchor="middle" fill="#7aa2f7" font-size="10.5" font-family="monospace">${escapeXml(item.dim)}</text>` +
    `<text x="${x + 82}" y="104" text-anchor="middle" fill="#9fb0c8" font-size="10" font-family="sans-serif">${escapeXml(item.kind)}</text>` +
    `</g>`;

  return (
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 156" role="img" aria-label="Units of measure and affine dimensional check" data-viz="units" data-scenario="${key}" data-status="${spec.status}">` +
    `<rect x="0" y="0" width="640" height="156" rx="10" fill="#101520"/>` +
    `<text x="20" y="26" fill="#e6edf6" font-size="11.5" font-weight="600" font-family="sans-serif">Compile-Time Dimensional &amp; Affine Analysis</text>` +
    card(20, spec.left, '#7aa2f7') +
    `<text x="202" y="84" text-anchor="middle" fill="#e6edf6" font-size="18" font-weight="700" font-family="monospace">${escapeXml(spec.op)}</text>` +
    card(220, spec.right, '#7aa2f7') +
    `<text x="418" y="84" text-anchor="middle" fill="${spec.accent}" font-size="18" font-weight="700" font-family="monospace">=&gt;</text>` +
    card(452, spec.result, spec.accent) +
    `<text x="20" y="140" fill="#9fb0c8" font-size="10.5" font-family="sans-serif">Dimensional exponents are verified during static typechecking and completely erased in native code.</text>` +
    `</svg>`
  );
}

// Keep coordinates relative to the observed result range, including constant series.
export function renderWaveHistory(history) {
  if (!history?.length) return '';
  const values = history.map((sample) => Number(sample)).filter((v) => Number.isFinite(v));
  if (values.length === 0) return '';
  const low = Math.min(...values), high = Math.max(...values);
  const circles = values.map((value, i) => {
    const x = 10 + 280 * i / Math.max(1, values.length - 1);
    const y = high === low ? 24 : 40 - 32 * (value - low) / (high - low);
    return `<circle cx="${x}" cy="${y}" r="3" fill="#7aa2f7"><title>Result ${value}</title></circle>`;
  });
  return `<svg viewBox="0 0 300 48" role="img" aria-label="Recent output values from ${low} to ${high}" data-viz="wave_history">${circles.join('')}</svg>`;
}
