export function escapeHtml(value) {
  return String(value)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&#39;');
}

export const MAP_PRESETS = {
  regionalSales: {
    America: {
      North: { Q1: 142, Q2: 168 },
      South: { Q1: 95, Q2: 112 },
    },
    Europe: {
      West: { Q1: 204, Q2: 221 },
      East: { Q1: 88, Q2: 103 },
    },
  },
  benchMatrix: {
    x86_64: {
      O2: {
        matmul: { '1x': '0.8ms', '8x': '6.5ms' },
        wordcount: { '1x': '1.1ms', '8x': '8.9ms' },
      },
      O3: {
        matmul: { '1x': '0.5ms', '8x': '4.1ms' },
      },
    },
    aarch64: {
      O2: {
        matmul: { '1x': '0.9ms', '8x': '7.2ms' },
      },
    },
  },
  raggedTelemetry: {
    cpu: {
      core0: { tempC: 54, freqGHz: 4.8 },
      tempAvg: 52,
    },
    memoryGB: 64,
    io: {
      nvme0: { readMBs: 3400 },
    },
  },
};

function isPlainObject(value) {
  return value !== null && typeof value === 'object' && !Array.isArray(value);
}

export function formatKeypath(path) {
  if (!Array.isArray(path) || path.length === 0) return '[]';
  return path.map((segment) => `[${String(segment)}]`).join('');
}

function defineOwnProp(obj, key, value) {
  Object.defineProperty(obj, key, { value, enumerable: true, writable: true, configurable: true });
}

function insertPath(target, segments, value) {
  let cursor = target;
  for (let i = 0; i < segments.length - 1; i += 1) {
    const key = String(segments[i]);
    if (!Object.hasOwn(cursor, key) || !isPlainObject(cursor[key])) {
      defineOwnProp(cursor, key, {});
    }
    cursor = cursor[key];
  }
  const leafKey = String(segments[segments.length - 1]);
  defineOwnProp(cursor, leafKey, value);
}

function parseZedKeypathLines(raw) {
  const lines = raw
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter((line) => line.length > 0 && !line.startsWith('//'));
  if (lines.length === 0) return {};

  const out = {};
  const linePattern = /^[A-Za-z_][A-Za-z0-9_]*((?:\[[^\]]+\])+)\s*=\s*(.+)$/;
  for (const line of lines) {
    const match = line.match(linePattern);
    if (!match) {
      throw new Error(`Invalid keypath entry: "${line}"`);
    }
    const segMatches = [...match[1].matchAll(/\[([^\]]+)\]/g)];
    const segments = segMatches.map((m) => m[1].trim().replace(/^["']|["']$/g, ''));
    const rawVal = match[2].trim();
    let val = rawVal;
    if (rawVal === 'true') val = true;
    else if (rawVal === 'false') val = false;
    else if (rawVal === 'null') val = null;
    else if (/^-?\d+(?:\.\d+)?$/.test(rawVal)) val = Number(rawVal);
    else if ((rawVal.startsWith('"') && rawVal.endsWith('"')) || (rawVal.startsWith("'") && rawVal.endsWith("'"))) {
      val = rawVal.slice(1, -1);
    }
    insertPath(out, segments, val);
  }
  return out;
}

export function parseKeypathInput(input) {
  if (typeof input !== 'string') {
    if (Array.isArray(input)) {
      const root = {};
      for (const item of input) {
        if (!item || !Array.isArray(item.keypath) || item.keypath.length === 0) {
          throw new Error('Flat keypath entries require a non-empty keypath array.');
        }
        insertPath(root, item.keypath, item.value);
      }
      return root;
    }
    return input;
  }

  const trimmed = input.trim();
  if (!trimmed) return {};
  try {
    const parsed = JSON.parse(trimmed);
    if (Array.isArray(parsed)) {
      return parseKeypathInput(parsed);
    }
    return parsed;
  } catch (jsonErr) {
    if (trimmed.includes('[') && trimmed.includes('=')) {
      return parseZedKeypathLines(trimmed);
    }
    throw new Error(`Invalid map input: ${jsonErr.message}`);
  }
}

export function buildKeypathTree(data) {
  if (!isPlainObject(data)) {
    const leaf = {
      key: '(value)',
      path: [],
      pathAttr: '[]',
      depth: 1,
      isLeaf: true,
      value: data,
      children: [],
      leafCount: 1,
    };
    return {
      kind: 'root',
      children: [leaf],
      leafCount: 1,
      maxDepth: 1,
    };
  }

  const keys = Object.keys(data);
  if (keys.length === 0) {
    return {
      kind: 'root',
      children: [],
      leafCount: 0,
      maxDepth: 0,
    };
  }

  let maxDepth = 0;
  function visit(obj, parentPath, depth) {
    const nodes = [];
    for (const key of Object.keys(obj)) {
      const value = obj[key];
      const path = [...parentPath, key];
      const pathAttr = formatKeypath(path);
      if (isPlainObject(value) && Object.keys(value).length > 0) {
        const children = visit(value, path, depth + 1);
        const leafCount = children.reduce((acc, child) => acc + child.leafCount, 0);
        nodes.push({
          key,
          path,
          pathAttr,
          depth,
          isLeaf: false,
          children,
          leafCount,
        });
      } else {
        if (depth > maxDepth) maxDepth = depth;
        nodes.push({
          key,
          path,
          pathAttr,
          depth,
          isLeaf: true,
          value: isPlainObject(value) ? '{}' : value,
          children: [],
          leafCount: 1,
        });
      }
    }
    return nodes;
  }

  const children = visit(data, [], 1);
  const leafCount = children.reduce((acc, child) => acc + child.leafCount, 0);
  return {
    kind: 'root',
    children,
    leafCount,
    maxDepth,
  };
}

export function computeTableLayout(tree) {
  const headerRows = Array.from({ length: tree.maxDepth }, () => []);
  const valueCells = [];

  function walk(nodes) {
    for (const node of nodes) {
      const rowspan = node.isLeaf ? tree.maxDepth - node.depth + 1 : 1;
      headerRows[node.depth - 1].push({
        key: node.key,
        keypath: node.pathAttr,
        depth: node.depth,
        colspan: node.leafCount,
        rowspan,
        isLeaf: node.isLeaf,
      });
      if (node.isLeaf) {
        valueCells.push({
          keypath: node.pathAttr,
          lookupId: node.lookupId ?? node.pathAttr,
          path: node.path,
          value: node.value,
        });
      } else {
        walk(node.children);
      }
    }
  }

  walk(tree.children);
  return {
    maxDepth: tree.maxDepth,
    leafCount: tree.leafCount,
    headerRows,
    valueCells,
  };
}

function formatCellValue(value) {
  if (value === null) return 'null';
  if (value === undefined) return '';
  if (Array.isArray(value)) return JSON.stringify(value);
  return String(value);
}

export function renderNestedMapTable(data) {
  const tree = buildKeypathTree(data);
  if (tree.leafCount === 0) {
    return '<table class="map-table" data-map-mode="nested" data-depth="0" data-leaves="0"><tbody><tr><td data-keypath="[]">(empty map)</td></tr></tbody></table>';
  }
  const layout = computeTableLayout(tree);
  const theadRows = layout.headerRows
    .map((row) => {
      const cells = row
        .map((cell) => {
          const cs = cell.colspan > 1 ? ` colspan="${cell.colspan}"` : '';
          const rs = cell.rowspan > 1 ? ` rowspan="${cell.rowspan}"` : '';
          return `<th scope="colgroup"${cs}${rs} data-depth="${cell.depth}" data-keypath="${escapeHtml(cell.keypath)}">${escapeHtml(cell.key)}</th>`;
        })
        .join('');
      return `<tr>${cells}</tr>`;
    })
    .join('');

  const tbodyCells = layout.valueCells
    .map((cell) => `<td data-keypath="${escapeHtml(cell.keypath)}">${escapeHtml(formatCellValue(cell.value))}</td>`)
    .join('');

  return (
    `<table class="map-table" data-map-mode="nested" data-depth="${layout.maxDepth}" data-leaves="${layout.leafCount}">` +
    `<thead>${theadRows}</thead>` +
    `<tbody><tr>${tbodyCells}</tr></tbody>` +
    `</table>`
  );
}

function collectLeafEntries(nodeList, out) {
  for (const node of nodeList) {
    if (node.isLeaf) {
      out.push({ path: node.path, value: node.value });
    } else {
      collectLeafEntries(node.children, out);
    }
  }
}

function buildRowHeaderGrid(rowPaths, rowDepth) {
  const rows = rowPaths.map((path) => {
    const padded = path.slice(0, rowDepth);
    while (padded.length < rowDepth) padded.push('');
    return padded;
  });

  const cellsByRow = Array.from({ length: rows.length }, () => []);
  for (let col = 0; col < rowDepth; col += 1) {
    let r = 0;
    while (r < rows.length) {
      let span = 1;
      while (r + span < rows.length) {
        let samePrefix = true;
        for (let c = 0; c <= col; c += 1) {
          if (rows[r + span][c] !== rows[r][c]) {
            samePrefix = false;
            break;
          }
        }
        if (!samePrefix) break;
        span += 1;
      }
      const keyParts = rows[r].slice(0, col + 1).filter((seg) => seg !== '');
      cellsByRow[r].push({
        label: rows[r][col] || '\u2014',
        keypath: formatKeypath(keyParts),
        rowspan: span,
        depth: col + 1,
      });
      r += span;
    }
  }
  return cellsByRow;
}

function insertColTrie(root, segments) {
  let cursor = root;
  for (const rawSeg of segments) {
    const seg = String(rawSeg);
    if (!cursor.children.has(seg)) {
      cursor.children.set(seg, { children: new Map(), hasDirectLeaf: false });
    }
    cursor = cursor.children.get(seg);
  }
  cursor.hasDirectLeaf = true;
}

function buildKeypathTreeFromTrie(trieRoot) {
  let maxDepth = 0;
  function visit(map, parentPath, depth) {
    const nodes = [];
    for (const [key, childTrie] of map.entries()) {
      const path = [...parentPath, key];
      const pathAttr = formatKeypath(path);
      if (childTrie.children.size === 0) {
        if (depth > maxDepth) maxDepth = depth;
        nodes.push({ key, path, pathAttr, lookupId: JSON.stringify(path), depth, isLeaf: true, value: true, children: [], leafCount: 1 });
        continue;
      }
      const subChildren = [];
      if (childTrie.hasDirectLeaf) {
        const directDepth = depth + 1;
        if (directDepth > maxDepth) maxDepth = directDepth;
        subChildren.push({ key: '(value)', path, pathAttr, lookupId: JSON.stringify(path), depth: directDepth, isLeaf: true, value: true, children: [], leafCount: 1 });
      }
      subChildren.push(...visit(childTrie.children, path, depth + 1));
      const leafCount = subChildren.reduce((acc, item) => acc + item.leafCount, 0);
      nodes.push({ key, path, pathAttr, depth, isLeaf: false, children: subChildren, leafCount });
    }
    return nodes;
  }
  const children = visit(trieRoot.children, [], 1);
  return { kind: 'root', children, leafCount: children.reduce((acc, i) => acc + i.leafCount, 0), maxDepth };
}

export function renderPivotMapTable(data) {
  const tree = buildKeypathTree(data);
  if (tree.leafCount === 0) {
    return '<table class="map-table" data-map-mode="pivot" data-depth="0" data-leaves="0"><tbody><tr><td data-keypath="[]">(empty map)</td></tr></tbody></table>';
  }
  if (tree.maxDepth <= 1) {
    return renderNestedMapTable(data).replace('data-map-mode="nested"', 'data-map-mode="pivot"');
  }

  const entries = [];
  collectLeafEntries(tree.children, entries);

  const rowDepth = tree.maxDepth >= 4 ? 2 : 1;
  const rowMap = new Map();
  const colTrie = { children: new Map(), hasDirectLeaf: false };

  for (const entry of entries) {
    const effectiveRowLen = Math.min(rowDepth, Math.max(1, entry.path.length - 1));
    const rowKeyParts = entry.path.slice(0, effectiveRowLen);
    const colKeyParts = entry.path.slice(effectiveRowLen);
    const colSegs = colKeyParts.length > 0 ? colKeyParts : ['(value)'];
    const rowId = JSON.stringify(rowKeyParts);
    if (!rowMap.has(rowId)) {
      rowMap.set(rowId, { rowKeyParts, values: new Map() });
    }
    const colId = JSON.stringify(colSegs);
    rowMap.get(rowId).values.set(colId, { value: entry.value, fullPath: entry.path });
    insertColTrie(colTrie, colSegs);
  }

  const colTree = buildKeypathTreeFromTrie(colTrie);
  const colLayout = computeTableLayout(colTree);
  const rowList = [...rowMap.values()];
  const rowHeaderGrid = buildRowHeaderGrid(
    rowList.map((row) => row.rowKeyParts),
    rowDepth,
  );

  const theadRows = colLayout.headerRows
    .map((row, idx) => {
      const corner =
        idx === 0
          ? `<th scope="col" colspan="${rowDepth}" rowspan="${colLayout.maxDepth}" data-keypath="[]">Keypath</th>`
          : '';
      const cols = row
        .map((cell) => {
          const cs = cell.colspan > 1 ? ` colspan="${cell.colspan}"` : '';
          const rs = cell.rowspan > 1 ? ` rowspan="${cell.rowspan}"` : '';
          return `<th scope="colgroup"${cs}${rs} data-depth="${cell.depth}" data-keypath="${escapeHtml(cell.keypath)}">${escapeHtml(cell.key)}</th>`;
        })
        .join('');
      return `<tr>${corner}${cols}</tr>`;
    })
    .join('');

  const tbodyRows = rowList
    .map((rowObj, rIdx) => {
      const rowHeaders = rowHeaderGrid[rIdx]
        .map((cell) => {
          const rs = cell.rowspan > 1 ? ` rowspan="${cell.rowspan}"` : '';
          return `<th scope="row"${rs} data-depth="${cell.depth}" data-keypath="${escapeHtml(cell.keypath)}">${escapeHtml(cell.label)}</th>`;
        })
        .join('');
      const dataCells = colLayout.valueCells
        .map((colCell) => {
          const hit = rowObj.values.get(colCell.lookupId);
          if (!hit) {
            const syntheticPath = formatKeypath([...rowObj.rowKeyParts, ...colCell.path]);
            return `<td class="empty-cell" data-keypath="${escapeHtml(syntheticPath)}">&mdash;</td>`;
          }
          return `<td data-keypath="${escapeHtml(formatKeypath(hit.fullPath))}">${escapeHtml(formatCellValue(hit.value))}</td>`;
        })
        .join('');
      return `<tr>${rowHeaders}${dataCells}</tr>`;
    })
    .join('');

  return (
    `<table class="map-table" data-map-mode="pivot" data-row-depth="${rowDepth}" data-col-depth="${colLayout.maxDepth}" data-leaves="${colLayout.leafCount}">` +
    `<thead>${theadRows}</thead>` +
    `<tbody>${tbodyRows}</tbody>` +
    `</table>`
  );
}

export function renderWaveTable(dag) {
  const columns = Object.fromEntries(dag.nodes.map(node => [node.name, {
    Value: String(node.value), Stratum: node.stratumLabel, Status: node.evalStatus,
  }]));
  return renderNestedMapTable(columns);
}
