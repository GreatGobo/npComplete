// Path problems: Hamiltonian Path, Longest Path and Directed Hamiltonian Cycle, with reductions
// Ham. Cycle → Ham. Path, Ham. Path → Longest Path, 3-SAT → Directed Ham. Cycle,
// Directed Ham. Cycle → Ham. Cycle and Ham. Cycle → Directed Ham. Cycle.
(function (NP) {
  'use strict';
  const S = NP.solvers;
  const HC = NP.problems.hc;
  const h = (...a) => NP.render.html(...a);
  const sv = (...a) => NP.render.el(...a);

  // edges (Set of "a-b") -> {path: vertex order or null, deg}
  function pathCheck(n, edgeSet) {
    const adj = Array.from({ length: n }, () => []);
    for (const k of edgeSet) { const [a, b] = k.split('-').map(Number); adj[a].push(b); adj[b].push(a); }
    const deg = adj.map((a) => a.length);
    if (!edgeSet.size || deg.some((d) => d > 2)) return { path: null, deg };
    const ends = deg.map((d, v) => (d === 1 ? v : -1)).filter((v) => v >= 0);
    if (ends.length !== 2) return { path: null, deg };
    const order = [ends[0]];
    let prev = -1, cur = ends[0];
    while (true) {
      const nx = adj[cur].find((w) => w !== prev);
      if (nx === undefined) break;
      order.push(nx); prev = cur; cur = nx;
    }
    return { path: order.length === edgeSet.size + 1 ? order : null, deg };
  }
  NP.pathCheck = pathCheck;
  const pathToEdgeSet = (order) => new Set(order.slice(1).map((v, i) => NP.edgeKey(order[i], v)));

  // longest simple path, stopping once it reaches `want` edges
  function* longestPathLive(n, edges, want, limit, watch) {
    const adj = NP.adjacency(n, edges).map((s) => Array.from(s));
    let best = [];
    const seen = new Uint8Array(n), path = [];
    if (watch) watch.peek = () => path.slice();
    let steps = 0;
    const rec = function* (v) {
      if (++steps > (limit || 3e6)) throw new NP.LimitError();
      if ((steps & 15) === 0) yield;
      if (path.length > best.length) best = path.slice();
      if (best.length - 1 >= want) return true;
      for (const w of adj[v]) {
        if (seen[w]) continue;
        seen[w] = 1; path.push(w);
        if (yield* rec(w)) return true;
        seen[w] = 0; path.pop();
      }
      return false;
    };
    for (let s = 0; s < n; s++) {
      seen[s] = 1; path.push(s);
      if (yield* rec(s)) break;
      seen[s] = 0; path.pop();
    }
    return best;
  }
  const longestPath = (...a) => NP.drain(longestPathLive(...a));
  S.longestPath = longestPath;
  S.longestPathLive = longestPathLive;

  // ============================================================ Hamiltonian Path
  NP.addProblem(Object.assign({}, HC, {
    id: 'hampath',
    name: 'Hamiltonian Path',
    question: 'Is there a path that visits every vertex exactly once?',
    about: 'Click edges to add them to your path. Vertices touching more than two chosen edges turn red.',
    presets: [
      { name: 'Petersen graph', text: 'vertices: 1 2 3 4 5 6 7 8 9 10\nedges: 1-2 2-3 3-4 4-5 5-1 1-6 2-7 3-8 4-9 5-10 6-8 8-10 10-7 7-9 9-6' },
      { name: 'Bowtie', text: 'vertices: 1 2 3 4 5\nedges: 1-2 2-3 3-1 3-4 4-5 5-3', pos: [[-140, -60], [-140, 60], [0, 0], [140, -60], [140, 60]] },
      { name: 'Star (impossible)', text: 'vertices: c 1 2 3\nedges: c-1 c-2 c-3', pos: [[0, 0], [0, -120], [110, 70], [-110, 70]] },
    ],
    random() {
      const n = NP.randInt(6, 8), edges = [];
      for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (NP.rand() < 0.35) edges.push([a, b]);
      return { n, edges, names: Array.from({ length: n }, (_, i) => String(i + 1)) };
    },
    check(inst, sol) {
      const { path, deg } = pathCheck(inst.n, sol);
      const bad = new Set();
      deg.forEach((d, v) => { if (d > 2) bad.add('v' + v); });
      const ok = !!path && path.length === inst.n;
      let msg = sol.size + ' edges chosen';
      if (ok) msg += ', a Hamiltonian path';
      else if (bad.size) msg += ', some vertices have more than 2';
      else if (path) msg += ', a path through ' + path.length + ' of ' + inst.n + ' vertices';
      else msg += ' (a full path needs ' + (inst.n - 1) + ', in one piece)';
      return { ok, msg, bad };
    },
    solve(inst) {
      if (inst.n === 1) return new Set();
      // a Hamiltonian path in G is a Hamiltonian cycle in G plus one vertex joined to everything
      const edges = inst.edges.concat(Array.from({ length: inst.n }, (_, v) => [v, inst.n]));
      const c = S.hamiltonianCycle(inst.n + 1, edges);
      if (!c) return null;
      const i = c.indexOf(inst.n);
      return pathToEdgeSet(c.slice(i + 1).concat(c.slice(0, i)));
    },
    describe(inst, sol) {
      const { path } = pathCheck(inst.n, sol);
      return path ? path.map((v) => inst.names[v]).join(' – ') : '';
    },
    render(parent, inst, sol, chk) { NP.render.hc(parent, inst, sol, chk); },
  }));

  // ============================================================ Longest Path
  NP.addProblem(Object.assign({}, HC, {
    id: 'longestpath',
    name: 'Longest Path',
    question: 'Is there a simple path (no repeated vertices) with at least k edges?',
    about: 'Click edges to build a path.',
    presets: [
      { name: 'Cube, k = 7', text: 'k = 7\nvertices: 1 2 3 4 5 6 7 8\nedges: 1-2 2-3 3-4 4-1 5-6 6-7 7-8 8-5 1-5 2-6 3-7 4-8', pos: [[-120, -120], [120, -120], [120, 120], [-120, 120], [-50, -50], [50, -50], [50, 50], [-50, 50]] },
      { name: 'Tree, k = 4', text: 'k = 4\nvertices: 1 2 3 4 5 6 7\nedges: 1-2 1-3 2-4 2-5 3-6 6-7' },
      { name: 'Tree, k = 6 (impossible)', text: 'k = 6\nvertices: 1 2 3 4 5 6 7\nedges: 1-2 1-3 2-4 2-5 3-6 6-7' },
    ],
    parse: (text) => NP.parseGraphText(text, { needK: true }),
    toText: (inst) => NP.graphToText(inst, true),
    stats: (inst) => NP.graphStats(inst) + ', k = ' + inst.k,
    random() {
      const n = NP.randInt(6, 8), edges = [];
      for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (NP.rand() < 0.3) edges.push([a, b]);
      return { n, edges, names: Array.from({ length: n }, (_, i) => String(i + 1)), k: NP.randInt(n - 3, n - 1) };
    },
    check(inst, sol) {
      const { path, deg } = pathCheck(inst.n, sol);
      const bad = new Set();
      deg.forEach((d, v) => { if (d > 2) bad.add('v' + v); });
      const len = path ? path.length - 1 : 0;
      const ok = !!path && len >= inst.k;
      let msg = sol.size + ' edges chosen';
      if (path) msg += ', a path of length ' + len + ' (need ' + inst.k + ')';
      else if (bad.size) msg += ', some vertices have more than 2';
      else if (sol.size) msg += ', not a single simple path';
      return { ok, msg, bad };
    },
    solve(inst) {
      const p = longestPath(inst.n, inst.edges, inst.k);
      return p.length - 1 >= inst.k && p.length > 1 ? pathToEdgeSet(p) : inst.k <= 0 ? new Set() : null;
    },
    describe(inst, sol) {
      const { path } = pathCheck(inst.n, sol);
      return path ? path.map((v) => inst.names[v]).join(' – ') : '';
    },
    render(parent, inst, sol, chk) { NP.render.hc(parent, inst, sol, chk); },
  }));

  // ============================================================ Directed Hamiltonian Cycle
  const arcKey = (a, b) => a + '>' + b;
  function dirCycleCheck(n, arcSet) {
    const out = new Array(n).fill(-1), indeg = new Array(n).fill(0), outdeg = new Array(n).fill(0);
    for (const k of arcSet) { const [a, b] = k.split('>').map(Number); out[a] = b; outdeg[a]++; indeg[b]++; }
    const bad = new Set();
    for (let v = 0; v < n; v++) if (outdeg[v] > 1 || indeg[v] > 1) bad.add('v' + v);
    if (bad.size || arcSet.size !== n) return { cycle: null, bad };
    const order = [0];
    for (let v = out[0]; v !== 0; v = out[v]) { if (v < 0 || order.length > n) return { cycle: null, bad }; order.push(v); }
    return { cycle: order.length === n ? order : null, bad };
  }
  function* dirHamCycleLive(n, arcs, limit, watch) {
    const outs = Array.from({ length: n }, () => []), ins = Array.from({ length: n }, () => []);
    for (const [a, b] of arcs) { outs[a].push(b); ins[b].push(a); }
    if (outs.some((o) => !o.length) || ins.some((i) => !i.length)) return null;
    const seen = new Uint8Array(n), path = [0];
    if (watch) watch.peek = () => path.slice();
    seen[0] = 1;
    let steps = 0;
    const rec = function* (v) {
      if (++steps > (limit || 4e6)) throw new NP.LimitError();
      if ((steps & 15) === 0) yield;
      if (path.length === n) return outs[v].includes(0);
      // a vertex whose only unvisited-in-neighbour is v must come next
      let forced = -1;
      for (const w of outs[v]) {
        if (seen[w]) continue;
        if (ins[w].every((u) => u === v || seen[u])) { if (forced >= 0) return false; forced = w; }
      }
      for (const w of forced >= 0 ? [forced] : outs[v]) {
        if (seen[w]) continue;
        seen[w] = 1; path.push(w);
        if (yield* rec(w)) return true;
        seen[w] = 0; path.pop();
      }
      return false;
    };
    return (yield* rec(0)) ? path.slice() : null;
  }
  const dirHamCycle = (...a) => NP.drain(dirHamCycleLive(...a));
  S.dirHamCycle = dirHamCycle;
  S.dirHamCycleLive = dirHamCycleLive;
  const cycleToArcSet = (order) => new Set(order.map((v, i) => arcKey(v, order[(i + 1) % order.length])));

  NP.addProblem({
    id: 'dhc',
    name: 'Directed Ham. Cycle',
    question: 'Is there a round trip along the arrows that visits every vertex exactly once?',
    about: 'Click arrows to add them to your cycle. Vertices with two chosen arrows in or out turn red.',
    presets: [
      { name: 'One-way ring with shortcuts', text: 'vertices: 1 2 3 4 5 6\narcs: 1>2 2>3 3>4 4>5 5>6 6>1 1>4 4>2 3>6 6>3' },
      { name: 'Two-way square plus a hub', text: 'vertices: 1 2 3 4 c\narcs: 1>2 2>1 2>3 3>2 3>4 4>3 4>1 1>4 c>1 4>c', pos: [[-110, -110], [110, -110], [110, 110], [-110, 110], [0, 0]] },
      { name: 'Side pocket (impossible)', text: 'vertices: 1 2 3 4\narcs: 1>2 2>3 3>1 1>4 4>1' },
    ],
    parse(text) {
      const names = [], idx = new Map(), arcs = [];
      const get = (nm) => { if (!idx.has(nm)) { idx.set(nm, names.length); names.push(nm); } return idx.get(nm); };
      for (const raw of text.split('\n')) {
        const line = raw.replace(/#.*/, '').trim().replace(/^(vertices|nodes|arcs|edges)\s*:/i, '');
        for (const tok of line.split(/[\s,;]+/).filter(Boolean)) {
          if (tok.includes('>')) {
            const [a, b] = tok.split('>');
            if (!a || !b) throw new Error('Can\'t read the arc "' + tok + '". Write arcs like a>b.');
            if (a !== b) arcs.push([get(a), get(b)]);
          } else get(tok);
        }
      }
      if (!names.length) throw new Error('List some vertices.');
      const seen = new Set();
      const uniq = arcs.filter(([a, b]) => !seen.has(arcKey(a, b)) && seen.add(arcKey(a, b))).sort((p, q) => p[0] - q[0] || p[1] - q[1]);
      return { n: names.length, names, arcs: uniq, edges: NP.normEdges(uniq) };
    },
    toText(inst) {
      const lines = [], wrap = (label, items, per) => { for (let i = 0; i < items.length; i += per) lines.push((i ? '  ' : label + ' ') + items.slice(i, i + per).join(' ')); };
      wrap('vertices:', inst.names, 12);
      if (inst.arcs.length) wrap('arcs:', inst.arcs.map(([a, b]) => inst.names[a] + '>' + inst.names[b]), 10);
      return lines.join('\n');
    },
    stats: (inst) => inst.n + ' vertices, ' + inst.arcs.length + ' arcs',
    random() {
      const n = NP.randInt(5, 7), arcs = [];
      const perm = NP.shuffle([...Array(n).keys()]);
      if (NP.rand() < 0.75) perm.forEach((v, i) => arcs.push([v, perm[(i + 1) % n]]));
      for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) if (a !== b && NP.rand() < 0.2) arcs.push([a, b]);
      const names = Array.from({ length: n }, (_, i) => String(i + 1));
      return this.parse(this.toText({ n, names, arcs }));
    },
    emptySol: () => new Set(),
    click(inst, sol, el) {
      const m = el.match(/^a(\d+>\d+)$/);
      if (!m) return null;
      const out = new Set(sol);
      if (out.has(m[1])) out.delete(m[1]); else out.add(m[1]);
      return out;
    },
    check(inst, sol) {
      const { cycle, bad } = dirCycleCheck(inst.n, sol);
      const ok = !!cycle;
      let msg = sol.size + ' arrows chosen';
      if (ok) msg += ', a directed Hamiltonian cycle';
      else if (bad.size) msg += ', some vertices have two arrows in or out';
      else if (sol.size === inst.n) msg += ', but they form more than one cycle';
      else msg += ' (a full cycle needs ' + inst.n + ')';
      return { ok, msg, bad };
    },
    solve(inst) {
      const c = dirHamCycle(inst.n, inst.arcs);
      return c ? cycleToArcSet(c) : null;
    },
    describe(inst, sol) {
      const { cycle } = dirCycleCheck(inst.n, sol);
      return cycle ? cycle.concat(cycle[0]).map((v) => inst.names[v]).join(' → ') : '';
    },
    render(parent, inst, sol, chk) {
      const pos = NP.graphPositions(inst);
      const r = inst.nodeR || 17;
      let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
      for (const [x, y] of pos) { minX = Math.min(minX, x); maxX = Math.max(maxX, x); minY = Math.min(minY, y); maxY = Math.max(maxY, y); }
      for (const nt of inst.notes || []) { minX = Math.min(minX, nt.x - 30); maxX = Math.max(maxX, nt.x + 30); minY = Math.min(minY, nt.y - 14); maxY = Math.max(maxY, nt.y + 6); }
      const pad = r + 14, w = maxX - minX + 2 * pad, hgt = maxY - minY + 2 * pad;
      const svg = sv('svg', { viewBox: [minX - pad, minY - pad, w, hgt].join(' '), class: 'viz', preserveAspectRatio: 'xMidYMid meet' }, parent);
      svg.style.aspectRatio = w + ' / ' + hgt;
      const gA = sv('g', {}, svg), gN = sv('g', { class: 'nodes' }, svg);
      const both = new Set(inst.arcs.map(([a, b]) => arcKey(a, b)));
      for (const [a, b] of inst.arcs) {
        const id = 'a' + arcKey(a, b);
        let [x1, y1] = pos[a], [x2, y2] = pos[b];
        const d = Math.hypot(x2 - x1, y2 - y1) || 1, ux = (x2 - x1) / d, uy = (y2 - y1) / d;
        // two-way pairs are drawn side by side
        const off = both.has(arcKey(b, a)) ? 5 : 0;
        x1 += -uy * off + ux * r; y1 += ux * off + uy * r;
        x2 += -uy * off - ux * (r + 2); y2 += ux * off - uy * (r + 2);
        const cls = 'edge arc' + (sol.has(arcKey(a, b)) ? ' tour' : '');
        sv('line', { x1, y1, x2: x2 - ux * 7, y2: y2 - uy * 7, class: cls, 'data-el': id }, gA);
        const hx = x2, hy = y2, bx = x2 - ux * 11, by = y2 - uy * 11;
        sv('polygon', { points: [hx, hy, bx - uy * 5, by + ux * 5, bx + uy * 5, by - ux * 5].join(' '), class: 'arrowhead' + (sol.has(arcKey(a, b)) ? ' tour' : ''), 'data-el': id }, gA);
        sv('line', { x1, y1, x2, y2, class: 'edge-hit', 'data-el': id }, gA);
      }
      for (const nt of inst.notes || []) sv('text', { x: nt.x, y: nt.y, class: 'note', 'text-anchor': nt.anchor || 'middle' }, svg, nt.text);
      for (let i = 0; i < inst.n; i++) {
        const kind = inst.kinds ? ' k-' + inst.kinds[i] : '';
        const g = sv('g', { class: 'node' + kind + (chk.bad.has('v' + i) ? ' bad' : ''), 'data-el': 'v' + i, transform: 'translate(' + pos[i][0] + ',' + pos[i][1] + ')' }, gN);
        sv('title', {}, g, inst.names[i]);
        sv('circle', { r }, g);
        const label = inst.labels ? inst.labels[i] : inst.names[i];
        if (label) {
          const fs = label.length <= 2 ? r * 0.85 : label.length <= 4 ? r * 0.62 : r * 0.48;
          sv('text', { y: fs * 0.36, 'font-size': fs.toFixed(1) }, g, label.length > 7 ? label.slice(0, 6) + '…' : label);
        }
      }
    },
  });

  // ============================================================ reductions
  NP.addReduction({
    id: 'hc-hampath',
    from: 'hc',
    to: 'hampath',
    name: 'Ham. Cycle → Ham. Path',
    explain:
      '<p><b>Construction.</b> Pick a vertex v and make a twin v\' with the same neighbours. Then hang a new end vertex s on v and another, t, on v\'.</p>' +
      '<p><b>Why it works.</b> s and t have only one neighbour each, so a Hamiltonian path must run from s to t: s, v, …, v\', t. ' +
      'Since v\' has the same neighbours as v, the middle part closes up into a cycle through v in the original graph, and the other way round.</p>',
    apply(g) {
      const n = g.n, v = 0;
      const pos = NP.graphPositions(g);
      const nbrs = g.edges.filter(([a, b]) => a === v || b === v).map(([a, b]) => (a === v ? b : a));
      const edges = g.edges.map((e) => e.slice()).concat(nbrs.map((u) => [u, n]), [[v, n + 1], [n, n + 2]]);
      const cx = pos.reduce((s, p) => s + p[0], 0) / n, cy = pos.reduce((s, p) => s + p[1], 0) / n;
      const [vx, vy] = pos[v];
      let dx = vx - cx, dy = vy - cy;
      const L = Math.hypot(dx, dy) || 1; dx /= L; dy /= L;
      const twin = [vx + dx * 70 - dy * 60, vy + dy * 70 + dx * 60];
      const newPos = pos.map((p) => p.slice()).concat([twin, [vx + dx * 70 + dy * 60, vy + dy * 70 - dx * 60], [twin[0] + dx * 60, twin[1] + dy * 60]]);
      // place s beside v and t beside the twin
      newPos[n + 1] = [vx + dx * 60 + dy * 70, vy + dy * 60 - dx * 70];
      const names = g.names.concat([g.names[v] + "'", 's', 't']);
      const inst = { n: n + 3, edges: NP.normEdges(edges), names, pos: newPos };
      const map = g.names.map((nm, u) => ({ src: ['v' + u], tgt: ['v' + u].concat(u === v ? ['v' + n, 'v' + (n + 1)] : []), note: u === v ? nm + ' gets a twin ' + nm + '\' with the same neighbours; the path starts at s next to ' + nm + ' and ends at t next to the twin.' : 'Vertex ' + nm + ' is kept.' }));
      g.edges.forEach(([a, b]) => {
        const tg = [NP.edgeId(a, b)];
        if (a === v) tg.push(NP.edgeId(b, n)); if (b === v) tg.push(NP.edgeId(a, n));
        map.push({ src: [NP.edgeId(a, b)], tgt: tg, note: 'Edge ' + g.names[a] + '-' + g.names[b] + ' is kept' + (a === v || b === v ? ', and copied to the twin.' : '.') });
      });
      return { inst, map, v };
    },
    forward(g, sol, R) {
      const { cycle } = NP.tourCheck(g.n, sol);
      const n = g.n;
      const i = cycle.indexOf(R.v);
      const order = cycle.slice(i).concat(cycle.slice(0, i)); // v ... u
      return pathToEdgeSet([n + 1].concat(order, [n, n + 2]));
    },
    back(g, R, sol) {
      const { path } = pathCheck(R.inst.n, sol);
      if (!path) return null;
      const n = g.n;
      const p = path[0] === n + 1 ? path : path.slice().reverse(); // s v ... v' t
      const cyc = p.slice(1, -2);
      return NP.cycleToEdgeSet(cyc);
    },
  });

  NP.addReduction({
    id: 'hampath-longestpath',
    from: 'hampath',
    to: 'longestpath',
    name: 'Ham. Path → Longest Path',
    explain:
      '<p><b>Construction.</b> Keep the graph and ask for a simple path with at least n − 1 edges.</p>' +
      '<p><b>Why it works.</b> A simple path with n − 1 edges has n different vertices, so it visits all of them.</p>',
    apply(g) {
      const inst = Object.assign(NP.copyGraphShape(g), { k: g.n - 1 });
      const map = g.names.map((nm, v) => ({ src: ['v' + v], tgt: ['v' + v], note: 'Same graph; k = ' + (g.n - 1) + ' forces the path through every vertex.' }));
      return { inst, map };
    },
    forward: (g, sol) => new Set(sol),
    back: (g, R, sol) => new Set(sol),
  });

  NP.addReduction({
    id: 'hc-dhc',
    from: 'hc',
    to: 'dhc',
    name: 'Ham. Cycle → Directed Ham. Cycle',
    explain: '<p><b>Construction.</b> Every edge becomes two arrows, one each way.</p><p><b>Why it works.</b> A cycle can be walked in either direction, and a directed cycle forgets its directions to give an undirected one.</p>',
    apply(g) {
      const arcs = g.edges.flatMap(([a, b]) => [[a, b], [b, a]]).sort((p, q) => p[0] - q[0] || p[1] - q[1]);
      const inst = { n: g.n, names: g.names.slice(), arcs, edges: g.edges.map((e) => e.slice()), pos: NP.graphPositions(g).map((p) => p.slice()) };
      const map = g.edges.map(([a, b]) => ({ src: [NP.edgeId(a, b)], tgt: ['a' + a + '>' + b, 'a' + b + '>' + a], note: 'Edge ' + g.names[a] + '-' + g.names[b] + ' becomes an arrow each way.' }));
      g.names.forEach((nm, v) => map.push({ src: ['v' + v], tgt: ['v' + v], note: 'Vertex ' + nm + ' is kept.' }));
      return { inst, map };
    },
    forward(g, sol) {
      const { cycle } = NP.tourCheck(g.n, sol);
      return cycleToArcSet(cycle);
    },
    back: (g, R, sol) => new Set([...sol].map((k) => { const [a, b] = k.split('>').map(Number); return NP.edgeKey(a, b); })),
  });

  NP.addReduction({
    id: 'dhc-hc',
    from: 'dhc',
    to: 'hc',
    name: 'Directed Ham. Cycle → Ham. Cycle',
    explain:
      '<p><b>Construction.</b> Each vertex v becomes a chain of three: v<sub>in</sub> – v<sub>mid</sub> – v<sub>out</sub>. Each arrow u → v becomes an edge u<sub>out</sub> – v<sub>in</sub>.</p>' +
      '<p><b>Why it works.</b> v<sub>mid</sub> has only two neighbours, so a Hamiltonian cycle must pass in – mid – out for every vertex. ' +
      'Leaving an "out" vertex always leads to an "in" vertex, so the cycle follows the arrows.</p>',
    apply(d) {
      const pos = NP.graphPositions(d);
      const cx = pos.reduce((s, p) => s + p[0], 0) / d.n, cy = pos.reduce((s, p) => s + p[1], 0) / d.n;
      const names = [], newPos = [], edges = [], labels = [];
      d.names.forEach((nm, v) => {
        const [x, y] = pos[v];
        let dx = x - cx, dy = y - cy;
        const L = Math.hypot(dx, dy) || 1; dx /= L; dy /= L;
        const sc = 1.9;
        ['in', 'mid', 'out'].forEach((part, k) => {
          names.push(nm + '_' + part);
          labels.push(k === 1 ? nm : k === 0 ? 'in' : 'out');
          newPos.push([x * sc + (k - 1) * -dy * 40, y * sc + (k - 1) * dx * 40]);
        });
        edges.push([3 * v, 3 * v + 1], [3 * v + 1, 3 * v + 2]);
      });
      d.arcs.forEach(([a, b]) => edges.push([3 * a + 2, 3 * b]));
      const inst = { n: 3 * d.n, names, labels, edges: NP.normEdges(edges), pos: newPos, nodeR: 15 };
      const map = d.names.map((nm, v) => ({ src: ['v' + v], tgt: ['v' + 3 * v, 'v' + (3 * v + 1), 'v' + (3 * v + 2), NP.edgeId(3 * v, 3 * v + 1), NP.edgeId(3 * v + 1, 3 * v + 2)], note: 'Vertex ' + nm + ' becomes the chain in – ' + nm + ' – out.' }));
      d.arcs.forEach(([a, b]) => map.push({ src: ['a' + a + '>' + b], tgt: [NP.edgeId(3 * a + 2, 3 * b)], note: 'The arrow ' + d.names[a] + ' → ' + d.names[b] + ' becomes the edge from ' + d.names[a] + '\'s out to ' + d.names[b] + '\'s in.' }));
      return { inst, map };
    },
    forward(d, sol) {
      const { cycle } = dirCycleCheck(d.n, sol);
      return NP.cycleToEdgeSet(cycle.flatMap((v) => [3 * v, 3 * v + 1, 3 * v + 2]));
    },
    back(d, R, sol) {
      const out = new Set();
      for (const k of sol) {
        const [a, b] = k.split('-').map(Number);
        if (Math.floor(a / 3) === Math.floor(b / 3)) continue;
        const [u, v] = a % 3 === 2 ? [a, b] : [b, a];
        out.add(arcKey(Math.floor(u / 3), Math.floor(v / 3)));
      }
      return out;
    },
  });

  const lit = (f, l) => (l < 0 ? '¬' : '') + f.varNames[Math.abs(l) - 1];
  NP.addReduction({
    id: 'sat-dhc',
    from: 'sat',
    to: 'dhc',
    name: '3-SAT → Directed Ham. Cycle',
    explain:
      '<p><b>Construction.</b> Each variable gets a "diamond": a top vertex, a bottom vertex, and a row of vertices in between that can be walked left to right (true) or right to left (false). ' +
      'The diamonds are stacked, and the last bottom vertex points back to the first top. ' +
      'Each clause is a vertex on the side. In every row there is a pair of vertices per clause: if x appears in the clause, the pair has a detour through the clause vertex that only fits when walking left to right; for ¬x it only fits right to left.</p>' +
      '<p><b>Why it works.</b> A Hamiltonian cycle picks a direction in every row, which is an assignment, and must visit every clause vertex through one of these detours, so every clause has a true literal.</p>',
    apply(f) {
      const n = f.numVars, m = f.clauses.length;
      const names = [], pos = [], kinds = [], labels = [], arcs = [], notes = [];
      const add = (nm, x, y, kind, label) => { names.push(nm); pos.push([x, y]); kinds.push(kind); labels.push(label); return names.length - 1; };
      const H = 130, dx = 34, rowLen = 3 * m + 1;
      const W = ((rowLen - 1) * dx) / 2;
      const top = [];
      for (let i = 0; i <= n; i++) top.push(add('T' + i, 0, i * H - H / 2, 'hub', i === n ? 'end' : ''));
      const row = [];
      for (let i = 0; i < n; i++) {
        row.push([]);
        for (let k = 0; k < rowLen; k++) row[i].push(add(f.varNames[i] + '_' + k, -W + k * dx, i * H, k % 3 === 0 ? 'sep' : 'pair', ''));
        notes.push({ x: -W - 30, y: i * H + 5, text: f.varNames[i], anchor: 'end' });
      }
      const cv = f.clauses.map((_, j) => add('C' + (j + 1), W + 110, ((n - 1) * H * (j + 0.5)) / m, 'clause', 'C' + (j + 1)));
      for (let i = 0; i < n; i++) {
        const r = row[i];
        arcs.push([top[i], r[0]], [top[i], r[rowLen - 1]], [r[0], top[i + 1]], [r[rowLen - 1], top[i + 1]]);
        for (let k = 0; k + 1 < rowLen; k++) arcs.push([r[k], r[k + 1]], [r[k + 1], r[k]]);
      }
      arcs.push([top[n], top[0]]);
      const detour = {};
      f.clauses.forEach((c, j) => c.forEach((l, p) => {
        const i = Math.abs(l) - 1, a = row[i][3 * j + 1], b = row[i][3 * j + 2];
        if (l > 0) arcs.push([a, cv[j]], [cv[j], b]); else arcs.push([b, cv[j]], [cv[j], a]);
        detour[j + '.' + p] = [a, b];
      }));
      const seen = new Set();
      const uniq = arcs.filter(([a, b]) => !seen.has(arcKey(a, b)) && seen.add(arcKey(a, b))).sort((p, q) => p[0] - q[0] || p[1] - q[1]);
      const inst = { n: names.length, names, labels, kinds, pos, arcs: uniq, edges: NP.normEdges(uniq), notes, nodeR: 11 };
      const map = [];
      for (let i = 0; i < n; i++) map.push({ src: ['x' + i], tgt: row[i].map((v) => 'v' + v).concat(['v' + top[i]]), note: f.varNames[i] + '\'s row: walking it left to right means true, right to left means false.' });
      f.clauses.forEach((c, j) => {
        map.push({ src: ['c' + j], tgt: ['v' + cv[j]], note: 'Clause ' + (j + 1) + ' is a vertex that the cycle must visit through a detour from one of its literals\' rows.' });
        c.forEach((l, p) => {
          const [a, b] = detour[j + '.' + p];
          const ids = l > 0 ? ['a' + a + '>' + cv[j], 'a' + cv[j] + '>' + b] : ['a' + b + '>' + cv[j], 'a' + cv[j] + '>' + a];
          map.push({ src: ['l' + j + '.' + p], tgt: ids.concat(['v' + a, 'v' + b, 'v' + cv[j]]), note: lit(f, l) + ' gives clause ' + (j + 1) + ' a detour that fits when walking ' + f.varNames[Math.abs(l) - 1] + '\'s row ' + (l > 0 ? 'left to right (true).' : 'right to left (false).') });
        });
      });
      return { inst, map, top, row, cv, rowLen };
    },
    forward(f, sol, R) {
      const n = f.numVars;
      const pick = {}; // clause j -> literal position used
      f.clauses.forEach((c, j) => { const p = c.findIndex((l) => NP.problems.sat.litValue(sol, l) === true); pick[j] = p; });
      const order = [];
      for (let i = 0; i < n; i++) {
        order.push(R.top[i]);
        const r = R.row[i];
        const ks = sol[i] ? [...Array(R.rowLen).keys()] : [...Array(R.rowLen).keys()].reverse();
        ks.forEach((k, idx) => {
          order.push(r[k]);
          // after the first vertex of a clause pair, detour if this clause chose this row
          const j = Math.floor((k - 1) / 3), first = sol[i] ? (k - 1) % 3 === 0 : (k - 1) % 3 === 1;
          if (k % 3 !== 0 && first && idx + 1 < ks.length && pick[j] >= 0 && Math.abs(f.clauses[j][pick[j]]) - 1 === i) order.push(R.cv[j]);
        });
      }
      order.push(R.top[n]);
      return cycleToArcSet(order);
    },
    back(f, R, sol) {
      return Array.from({ length: f.numVars }, (_, i) => sol.has(arcKey(R.top[i], R.row[i][0])));
    },
  });
})((globalThis.NP = globalThis.NP || {}));
