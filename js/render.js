// Rendering of instances (and the current solution) as SVG/HTML.
// Every interactive or mappable element carries data-el="<id> [<more ids>]"; the first id is
// what a click or hover refers to, the others only take part in highlighting.
(function (NP) {
  'use strict';
  const SVGNS = 'http://www.w3.org/2000/svg';
  const R = (NP.render = NP.render || {});

  function el(tag, attrs, parent, text) {
    const e = document.createElementNS(SVGNS, tag);
    for (const k in attrs || {}) if (attrs[k] !== undefined && attrs[k] !== null) e.setAttribute(k, attrs[k]);
    if (text !== undefined) e.textContent = text;
    if (parent) parent.appendChild(e);
    return e;
  }
  function html(tag, attrs, parent, text) {
    const e = document.createElement(tag);
    for (const k in attrs || {}) if (attrs[k] !== undefined && attrs[k] !== null) e.setAttribute(k, attrs[k]);
    if (text !== undefined) e.textContent = text;
    if (parent) parent.appendChild(e);
    return e;
  }
  R.el = el;
  R.html = html;

  function makeSvg(parent, minX, minY, maxX, maxY, pad) {
    const w = maxX - minX + 2 * pad, h = maxY - minY + 2 * pad;
    const svg = el('svg', { viewBox: [minX - pad, minY - pad, w, h].join(' '), class: 'viz', preserveAspectRatio: 'xMidYMid meet' }, parent);
    svg.style.aspectRatio = w + ' / ' + h;
    return svg;
  }

  // ------------------------------------------------------------ graphs
  R.graph = function (parent, inst, o) {
    const pos = NP.graphPositions(inst);
    const r = inst.nodeR || 17;
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (const [x, y] of pos) { minX = Math.min(minX, x); maxX = Math.max(maxX, x); minY = Math.min(minY, y); maxY = Math.max(maxY, y); }
    for (const nt of inst.notes || []) { minX = Math.min(minX, nt.x - 30); maxX = Math.max(maxX, nt.x + 30); minY = Math.min(minY, nt.y - 14); maxY = Math.max(maxY, nt.y + 6); }
    const svg = makeSvg(parent, minX, minY, maxX, maxY, r + 14);
    const gE = el('g', { class: 'edges' }, svg);
    const gL = el('g', { class: 'edge-labels' }, svg);
    const gN = el('g', { class: 'nodes' }, svg);
    const pairs = o.allPairs ? allPairs(inst.n) : inst.edges;
    for (const [a, b] of pairs) {
      const id = NP.edgeId(a, b);
      const cls = 'edge ' + (o.edgeClass ? o.edgeClass(a, b) : '');
      const [x1, y1] = pos[a], [x2, y2] = pos[b];
      el('line', { x1, y1, x2, y2, class: cls, 'data-el': id }, gE);
      if (o.clickEdges) el('line', { x1, y1, x2, y2, class: 'edge-hit', 'data-el': id }, gE);
      const lab = o.edgeLabel ? o.edgeLabel(a, b) : null;
      if (lab !== null && lab !== undefined) {
        const mx = (x1 + x2) / 2, my = (y1 + y2) / 2;
        const g = el('g', { class: 'edge-label ' + (o.edgeClass ? o.edgeClass(a, b) : ''), 'data-el': id }, gL);
        el('circle', { cx: mx, cy: my, r: 9 }, g);
        el('text', { x: mx, y: my + 4 }, g, lab);
      }
    }
    for (const nt of inst.notes || []) el('text', { x: nt.x, y: nt.y, class: 'note', 'text-anchor': nt.anchor || 'middle' }, svg, nt.text);
    for (let i = 0; i < inst.n; i++) {
      const [x, y] = pos[i];
      const kind = inst.kinds ? ' k-' + inst.kinds[i] : '';
      const g = el('g', { class: 'node' + kind + ' ' + (o.nodeClass ? o.nodeClass(i) : ''), 'data-el': 'v' + i, transform: 'translate(' + x + ',' + y + ')' }, gN);
      el('title', {}, g, inst.names[i]);
      const shape = inst.kinds && inst.kinds[i] === 'selector'
        ? el('rect', { x: -r, y: -r, width: 2 * r, height: 2 * r, rx: 4 }, g)
        : el('circle', { r }, g);
      const fill = o.nodeFill ? o.nodeFill(i) : null;
      if (fill) shape.style.fill = fill;
      const label = inst.labels ? inst.labels[i] : inst.names[i];
      if (label) {
        const fs = label.length <= 2 ? r * 0.85 : label.length <= 4 ? r * 0.62 : r * 0.48;
        el('text', { y: fs * 0.36, 'font-size': fs.toFixed(1) }, g, label.length > 7 ? label.slice(0, 6) + '…' : label);
      }
    }
    return svg;
  };
  function allPairs(n) {
    const out = [];
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) out.push([a, b]);
    return out;
  }

  const COLORS = ['var(--c0)', 'var(--c1)', 'var(--c2)'];
  R.colorCss = (c) => COLORS[c];

  // ------------------------------------------------------------ per-problem renderers
  R.is = R.vc = R.clique = function (parent, inst, sol, chk) {
    R.graph(parent, inst, {
      nodeClass: (i) => (sol[i] ? 'chosen' : '') + (chk.bad.has('v' + i) ? ' bad' : ''),
      edgeClass: (a, b) => (chk.bad.has(NP.edgeId(a, b)) ? 'bad' : sol[a] && sol[b] ? 'inside' : sol[a] || sol[b] ? 'touched' : ''),
    });
  };

  R.color = function (parent, inst, sol, chk) {
    R.graph(parent, inst, {
      nodeClass: (i) => (sol[i] >= 0 ? 'colored' : ''),
      nodeFill: (i) => (sol[i] >= 0 ? COLORS[sol[i]] : null),
      edgeClass: (a, b) => (chk.bad.has(NP.edgeId(a, b)) ? 'bad' : ''),
    });
    if (inst.colorNames) {
      const leg = html('div', { class: 'legend' }, parent);
      inst.colorNames.forEach((nm, c) => {
        const s = html('span', {}, leg);
        html('i', { style: 'background:' + COLORS[c] }, s);
        s.appendChild(document.createTextNode(' colour ' + (c + 1)));
      });
      leg.appendChild(document.createTextNode(' — the colour of T means true. Colour T, F and B first.'));
    }
  };

  R.hc = function (parent, inst, sol, chk) {
    R.graph(parent, inst, {
      clickEdges: true,
      nodeClass: (i) => (chk.bad.has('v' + i) ? 'bad' : ''),
      edgeClass: (a, b) => (sol.has(NP.edgeKey(a, b)) ? 'tour' : ''),
    });
  };

  R.tsp = function (parent, inst, sol, chk) {
    const ws = inst.w.flat().filter((x) => x > 0);
    const minW = Math.min(...ws), maxW = Math.max(...ws);
    const showLabels = inst.n <= 8 && !(minW === 1 && maxW <= 2);
    R.graph(parent, inst, {
      allPairs: true,
      clickEdges: true,
      nodeClass: (i) => 'city' + (chk.bad.has('v' + i) ? ' bad' : ''),
      edgeClass: (a, b) => {
        const t = sol.has(NP.edgeKey(a, b)) ? 'tour' : 'road';
        if (minW === 1 && maxW === 2) return t + (inst.w[a][b] === 1 ? ' w1' : ' w2');
        return t;
      },
      edgeLabel: (a, b) => (showLabels || sol.has(NP.edgeKey(a, b)) ? String(inst.w[a][b]) : null),
    });
    if (minW === 1 && maxW === 2) html('div', { class: 'legend' }, parent, 'Solid roads have length 1, faint dashed roads length 2.');
  };

  R.sat = function (parent, inst, sol, chk) {
    const P = NP.problems.sat;
    const big = inst.clauses.length > 80 || inst.numVars > 60;
    const f = html('div', { class: 'formula' + (big ? ' big' : '') }, parent);
    inst.clauses.forEach((c, j) => {
      if (j) html('span', { class: 'op' }, f, ' ∧ ');
      const cs = html('span', { class: 'clause-t' + (chk.bad.has('c' + j) ? ' bad' : c.some((l) => P.litValue(sol, l) === true) ? ' sat' : ''), 'data-el': 'c' + j }, f);
      cs.appendChild(document.createTextNode('('));
      c.forEach((l, p) => {
        if (p) cs.appendChild(document.createTextNode(' ∨ '));
        const v = P.litValue(sol, l);
        html('span', { class: 'lit' + (v === true ? ' t' : v === false ? ' f' : ''), 'data-el': 'l' + j + '.' + p + ' x' + (Math.abs(l) - 1) }, cs, (l < 0 ? '¬' : '') + inst.varNames[Math.abs(l) - 1]);
      });
      cs.appendChild(document.createTextNode(')'));
    });

    if (big) {
      html('div', { class: 'legend' }, parent, inst.numVars + ' variables and ' + inst.clauses.length + ' clauses: too many for the diagram, so only the formula is shown (it scrolls).');
      return;
    }
    // incidence diagram: variables on top, clause boxes below
    const n = inst.numVars, m = inst.clauses.length;
    const perRow = Math.min(m, 6);
    const chipW = 46, boxGap = 22;
    const rows = Math.ceil(m / perRow);
    const boxW = (c) => c.length * chipW + 10;
    const rowWidths = [];
    for (let r = 0; r < rows; r++) rowWidths.push(inst.clauses.slice(r * perRow, (r + 1) * perRow).reduce((s, c) => s + boxW(c) + boxGap, -boxGap));
    const W = Math.max(n * 70, ...rowWidths);
    const varY = 0;
    const svg = makeSvg(parent, 0, -24, W, 70 + rows * 90, 16);
    const gLines = el('g', {}, svg);
    const varX = (i) => (W * (i + 0.5)) / n;
    const chipPos = [];
    for (let r = 0; r < rows; r++) {
      let x = (W - rowWidths[r]) / 2;
      const y = 90 + r * 90;
      for (let j = r * perRow; j < Math.min(m, (r + 1) * perRow); j++) {
        const c = inst.clauses[j];
        const g = el('g', { class: 'clause' + (chk.bad.has('c' + j) ? ' bad' : c.some((l) => P.litValue(sol, l) === true) ? ' sat' : ''), 'data-el': 'c' + j }, svg);
        el('rect', { x, y, width: boxW(c), height: 34, rx: 8 }, g);
        el('text', { x: x + boxW(c) / 2, y: y + 50, class: 'clause-name' }, g, 'C' + (j + 1));
        c.forEach((l, p) => {
          const cx = x + 5 + p * chipW + chipW / 2;
          const v = P.litValue(sol, l);
          const cg = el('g', { class: 'chip' + (v === true ? ' t' : v === false ? ' f' : ''), 'data-el': 'l' + j + '.' + p + ' x' + (Math.abs(l) - 1) }, svg);
          el('rect', { x: cx - chipW / 2 + 3, y: y + 5, width: chipW - 6, height: 24, rx: 5 }, cg);
          el('text', { x: cx, y: y + 21 }, cg, (l < 0 ? '¬' : '') + inst.varNames[Math.abs(l) - 1]);
          chipPos.push({ j, p, l, x: cx, y: y + 5 });
        });
        x += boxW(c) + boxGap;
      }
    }
    for (const c of chipPos) {
      const i = Math.abs(c.l) - 1;
      el('line', { x1: varX(i), y1: varY + 18, x2: c.x, y2: c.y, class: 'inc ' + (c.l < 0 ? 'neg' : 'pos'), 'data-el': 'l' + c.j + '.' + c.p + ' x' + i }, gLines);
    }
    for (let i = 0; i < n; i++) {
      const v = sol[i];
      const g = el('g', { class: 'var' + (v === true ? ' t' : v === false ? ' f' : ''), 'data-el': 'x' + i, transform: 'translate(' + varX(i) + ',' + varY + ')' }, svg);
      el('circle', { r: 18 }, g);
      el('text', { y: 5 }, g, inst.varNames[i].length > 5 ? inst.varNames[i].slice(0, 5) : inst.varNames[i]);
      el('text', { y: -24, class: 'val' }, g, v === null ? '' : v ? 'T' : 'F');
    }
    html('div', { class: 'legend' }, parent, 'Solid lines: the variable appears plain. Dashed lines: it appears negated.');
  };

  R.subsetsum = function (parent, inst, sol, chk) {
    const P = NP.problems.subsetsum;
    const sum = P.sum(inst, sol);
    if (inst.digitCols) {
      const cols = inst.digitCols;
      const tbl = html('table', { class: 'digits' }, parent);
      const head = html('tr', {}, tbl);
      html('th', {}, head, '');
      cols.forEach((c, k) => html('th', { 'data-el': 'd' + k, class: k >= cols.length - inst.digitCols.filter((x) => /^C\d+$/.test(x)).length ? 'ccol' : 'vcol' }, head, c));
      const pad = (b) => b.toString().padStart(cols.length, '0');
      inst.nums.forEach((x, i) => {
        const tr = html('tr', { class: 'row ' + (sol[i] ? 'chosen ' : '') + (inst.rowKinds ? inst.rowKinds[i] : ''), 'data-el': 'n' + i }, tbl);
        html('th', { 'data-el': 'n' + i }, tr, inst.labels ? inst.labels[i] : '');
        const s = pad(x);
        for (let k = 0; k < cols.length; k++) html('td', { 'data-el': 'n' + i + '.d' + k + ' n' + i + ' d' + k, class: s[k] === '0' ? 'zero' : '' }, tr, s[k]);
      });
      const st = pad(sum);
      const tr2 = html('tr', { class: 'sumrow' }, tbl);
      html('th', {}, tr2, 'sum');
      const ts = pad(inst.target);
      for (let k = 0; k < cols.length; k++) html('td', { class: st.length > cols.length ? 'bad' : st[k] === ts[k] ? 'ok' : 'off' }, tr2, st.length > cols.length ? '!' : st[k]);
      const tr3 = html('tr', { class: 'target' }, tbl);
      html('th', { 'data-el': 't' }, tr3, 'target');
      for (let k = 0; k < cols.length; k++) html('td', { 'data-el': 't.d' + k + ' d' + k }, tr3, ts[k]);
      html('div', { class: 'legend' }, parent, 'Each row is one number written in base 10, one digit per column. Click rows to pick numbers.');
      return;
    }
    const box = html('div', { class: 'nums' }, parent);
    inst.nums.forEach((x, i) => {
      html('button', { class: 'num' + (sol[i] ? ' chosen' : ''), 'data-el': 'n' + i, type: 'button' }, box, (inst.labels ? inst.labels[i] + ': ' : '') + x.toString());
    });
    const total = inst.nums.reduce((a, b) => a + b, 0n);
    const scale = Number(total > inst.target ? total : inst.target) || 1;
    const bar = html('div', { class: 'sumbar' }, parent);
    let acc = 0;
    inst.nums.forEach((x, i) => {
      if (!sol[i]) return;
      const seg = html('div', { class: 'seg', 'data-el': 'n' + i }, bar, x.toString());
      seg.style.left = (100 * acc) / scale + '%';
      seg.style.width = (100 * Number(x)) / scale + '%';
      acc += Number(x);
    });
    const mark = html('div', { class: 'target-mark', 'data-el': 't' }, bar);
    mark.style.left = (100 * Number(inst.target)) / scale + '%';
    html('span', {}, mark, 'target ' + inst.target.toString());
  };
})((globalThis.NP = globalThis.NP || {}));
