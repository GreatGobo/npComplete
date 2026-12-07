// Core helpers shared by problems, reductions, solvers and rendering.
// Everything hangs off the global NP namespace so the app runs from file:// with plain <script> tags.
(function (NP) {
  'use strict';

  NP.problems = {};
  NP.problemOrder = [];
  NP.reductions = [];

  NP.addProblem = function (p) {
    NP.problems[p.id] = p;
    NP.problemOrder.push(p.id);
  };
  NP.addReduction = function (r) {
    NP.reductions.push(r);
  };
  NP.reductionsFrom = function (problemId) {
    return NP.reductions.filter((r) => r.from === problemId);
  };
  NP.reductionById = function (id) {
    return NP.reductions.find((r) => r.id === id);
  };

  class LimitError extends Error {
    constructor() {
      super('Search limit reached: this instance is too large to solve in the browser.');
      this.name = 'LimitError';
    }
  }
  NP.LimitError = LimitError;

  // ---------- graphs ----------
  NP.edgeKey = (a, b) => (a < b ? a + '-' + b : b + '-' + a);
  NP.edgeId = (a, b) => 'e' + NP.edgeKey(a, b);

  NP.normEdges = function (edges) {
    const seen = new Set();
    const out = [];
    for (let [a, b] of edges) {
      if (a === b) continue;
      if (a > b) [a, b] = [b, a];
      const k = a + '-' + b;
      if (seen.has(k)) continue;
      seen.add(k);
      out.push([a, b]);
    }
    out.sort((p, q) => p[0] - q[0] || p[1] - q[1]);
    return out;
  };

  NP.adjacency = function (n, edges) {
    const adj = Array.from({ length: n }, () => new Set());
    for (const [a, b] of edges) {
      adj[a].add(b);
      adj[b].add(a);
    }
    return adj;
  };

  NP.complementEdges = function (n, edges) {
    const has = new Set(edges.map(([a, b]) => NP.edgeKey(a, b)));
    const out = [];
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (!has.has(a + '-' + b)) out.push([a, b]);
    return out;
  };

  NP.circleLayout = function (n, radius) {
    const r = radius || Math.max(90, n * 16);
    const pos = [];
    for (let i = 0; i < n; i++) {
      const t = -Math.PI / 2 + (2 * Math.PI * i) / Math.max(1, n);
      pos.push([r * Math.cos(t), r * Math.sin(t)]);
    }
    return pos;
  };

  // Deterministic Fruchterman-Reingold, seeded from a circle.
  NP.forceLayout = function (n, edges, iterations) {
    const pos = NP.circleLayout(n);
    const area = 160 * 160 * Math.max(4, n);
    const k = Math.sqrt(area / Math.max(1, n));
    let temp = k;
    const iters = iterations || 300;
    for (let it = 0; it < iters; it++) {
      const disp = pos.map(() => [0, 0]);
      for (let i = 0; i < n; i++)
        for (let j = i + 1; j < n; j++) {
          let dx = pos[i][0] - pos[j][0];
          let dy = pos[i][1] - pos[j][1];
          let d = Math.hypot(dx, dy) || 0.01;
          const f = (k * k) / d;
          dx /= d; dy /= d;
          disp[i][0] += dx * f; disp[i][1] += dy * f;
          disp[j][0] -= dx * f; disp[j][1] -= dy * f;
        }
      for (const [a, b] of edges) {
        let dx = pos[a][0] - pos[b][0];
        let dy = pos[a][1] - pos[b][1];
        let d = Math.hypot(dx, dy) || 0.01;
        const f = (d * d) / k;
        dx /= d; dy /= d;
        disp[a][0] -= dx * f; disp[a][1] -= dy * f;
        disp[b][0] += dx * f; disp[b][1] += dy * f;
      }
      for (let i = 0; i < n; i++) {
        const d = Math.hypot(disp[i][0], disp[i][1]) || 0.01;
        const s = Math.min(d, temp) / d;
        pos[i][0] += disp[i][0] * s;
        pos[i][1] += disp[i][1] * s;
      }
      temp *= 0.985;
    }
    // normalise so the minimum distance between nodes is reasonable
    let minD = Infinity;
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) minD = Math.min(minD, Math.hypot(pos[i][0] - pos[j][0], pos[i][1] - pos[j][1]));
    const scale = isFinite(minD) && minD > 0 ? 60 / minD : 1;
    return pos.map(([x, y]) => [x * Math.min(scale, 3), y * Math.min(scale, 3)]);
  };

  NP.graphPositions = function (inst) {
    if (inst.pos && inst.pos.length === inst.n) return inst.pos;
    if (!inst._autoPos || inst._autoPos.length !== inst.n) {
      inst._autoPos = inst.n <= 9 ? NP.circleLayout(inst.n) : NP.forceLayout(inst.n, inst.edges);
    }
    return inst._autoPos;
  };

  // ---------- names ----------
  NP.safeName = function (s) {
    return String(s).replace(/[\s,;=\-#]+/g, '_') || '_';
  };
  NP.uniqueNames = function (names) {
    const seen = new Map();
    return names.map((raw) => {
      let n = NP.safeName(raw);
      if (seen.has(n)) {
        let i = 2;
        while (seen.has(n + '_' + i)) i++;
        n = n + '_' + i;
      }
      seen.set(n, true);
      return n;
    });
  };

  // ---------- graph text format ----------
  // k = 3
  // vertices: a b c d
  // edges: a-b b-c c-d
  NP.parseGraphText = function (text, opts) {
    opts = opts || {};
    let k = null;
    const names = [];
    const idx = new Map();
    const edges = [];
    const get = (name) => {
      if (!idx.has(name)) {
        idx.set(name, names.length);
        names.push(name);
      }
      return idx.get(name);
    };
    for (const raw of text.split('\n')) {
      let line = raw.replace(/#.*/, '').trim();
      if (!line) continue;
      const m = line.match(/^k\s*[=:]\s*(-?\d+)\s*$/i);
      if (m) {
        k = parseInt(m[1], 10);
        continue;
      }
      line = line.replace(/^(edges|vertices|nodes)\s*:/i, '');
      for (const tok of line.split(/[\s,;]+/).filter(Boolean)) {
        if (tok.includes('-')) {
          const parts = tok.split('-');
          if (parts.length !== 2 || !parts[0] || !parts[1]) throw new Error('Can\'t read the edge "' + tok + '". Write edges like a-b.');
          const a = get(parts[0]);
          const b = get(parts[1]);
          if (a === b) throw new Error('The edge "' + tok + '" is a loop.');
          edges.push([a, b]);
        } else get(tok);
      }
    }
    if (opts.needK && k === null) throw new Error('Add a line like "k = 3".');
    if (names.length === 0) throw new Error('The graph has no vertices.');
    if (opts.needK && (k < 0 || k > names.length)) throw new Error('k must be between 0 and the number of vertices (' + names.length + ').');
    return { n: names.length, edges: NP.normEdges(edges), k: opts.needK ? k : undefined, names };
  };

  NP.graphToText = function (inst, withK) {
    const lines = [];
    if (withK) lines.push('k = ' + inst.k);
    const wrap = (prefix, items) => {
      for (let i = 0; i < items.length; i += 10) lines.push((i === 0 ? prefix + ' ' : '  ') + items.slice(i, i + 10).join(' '));
    };
    wrap('vertices:', inst.names);
    if (inst.edges.length) wrap('edges:', inst.edges.map(([a, b]) => inst.names[a] + '-' + inst.names[b]));
    return lines.join('\n');
  };

  NP.graphStats = function (inst) {
    return inst.n + ' vertices, ' + inst.edges.length + ' edges';
  };

  NP.copyGraphShape = function (inst) {
    return {
      n: inst.n,
      edges: inst.edges.map((e) => e.slice()),
      names: inst.names.slice(),
      labels: inst.labels ? inst.labels.slice() : undefined,
      pos: NP.graphPositions(inst).map((p) => p.slice()),
      kinds: inst.kinds ? inst.kinds.slice() : undefined,
      nodeR: inst.nodeR,
      notes: inst.notes ? inst.notes.slice() : undefined,
    };
  };

  // ---------- misc ----------
  NP.mulberry32 = function (seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6d2b79f5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  };
  NP.rand = Math.random;
  NP.randInt = (lo, hi) => lo + Math.floor(NP.rand() * (hi - lo + 1));
  NP.shuffle = function (arr) {
    for (let i = arr.length - 1; i > 0; i--) {
      const j = Math.floor(NP.rand() * (i + 1));
      [arr[i], arr[j]] = [arr[j], arr[i]];
    }
    return arr;
  };

  NP.escapeHtml = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
})((globalThis.NP = globalThis.NP || {}));
