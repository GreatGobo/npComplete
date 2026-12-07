// Covering problems: Set Cover, Dominating Set, Exact Cover and 4×4 Sudoku, with reductions
// Vertex Cover → Set Cover, Vertex Cover → Dominating Set, Dominating Set → Set Cover,
// 3-SAT → Exact Cover and Sudoku → Exact Cover.
(function (NP) {
  'use strict';
  const h = (...a) => NP.render.html(...a);

  // ------------------------------------------------------------ set systems
  // text:  [k = 2]  [universe: a b c]  then one set per line, "A: 1 2 3"
  function parseSets(text, needK) {
    let k = null;
    const elems = [], eIdx = new Map(), sets = [];
    const el = (name) => { if (!eIdx.has(name)) { eIdx.set(name, elems.length); elems.push(name); } return eIdx.get(name); };
    for (const raw of text.split('\n')) {
      const line = raw.replace(/#.*/, '').trim();
      if (!line) continue;
      const mk = line.match(/^k\s*[=:]\s*(\d+)$/i);
      if (mk) { k = +mk[1]; continue; }
      const mu = line.match(/^universe\s*:\s*(.*)$/i);
      if (mu) { mu[1].split(/[\s,]+/).filter(Boolean).forEach(el); continue; }
      const ms = line.match(/^([^:\s]+)\s*:\s*(.*)$/);
      if (!ms) throw new Error('Can\'t read "' + line + '". Write sets like "A: 1 2 3".');
      const items = [...new Set(ms[2].split(/[\s,{}]+/).filter(Boolean).map(el))];
      sets.push({ name: ms[1], items });
    }
    if (!sets.length) throw new Error('List some sets, one per line, like "A: 1 2 3".');
    if (needK && k === null) throw new Error('Add a line like "k = 2".');
    if (new Set(sets.map((s) => s.name)).size !== sets.length) throw new Error('Two sets have the same name.');
    return { elems, sets, k: needK ? k : undefined };
  }
  function setsToText(inst) {
    const lines = [];
    if (inst.k !== undefined) lines.push('k = ' + inst.k);
    const used = new Set(inst.sets.flatMap((s) => s.items));
    const all = inst.elems.every((_, j) => used.has(j));
    // keep the element order stable through a text round trip
    const firstSeen = [];
    const seen = new Set();
    inst.sets.forEach((s) => s.items.forEach((j) => { if (!seen.has(j)) { seen.add(j); firstSeen.push(j); } }));
    const ordered = firstSeen.length === inst.elems.length && firstSeen.every((j, i) => j === i);
    if (!all || !ordered) lines.push('universe: ' + inst.elems.join(' '));
    inst.sets.forEach((s) => lines.push(s.name + ': ' + s.items.map((j) => inst.elems[j]).join(' ')));
    return lines.join('\n');
  }
  const coverCount = (inst, sol) => {
    const cnt = new Array(inst.elems.length).fill(0);
    inst.sets.forEach((s, i) => { if (sol[i]) s.items.forEach((j) => cnt[j]++); });
    return cnt;
  };
  // pick sets so every element is covered (exactly once if exact), using at most k sets
  function* coverSearchLive(nElems, sets, k, exact, limit, watch) {
    const bySet = sets.map((s) => s.items);
    const byElem = Array.from({ length: nElems }, () => []);
    bySet.forEach((items, i) => items.forEach((j) => byElem[j].push(i)));
    const cnt = new Array(nElems).fill(0);
    const chosen = [];
    if (watch) watch.peek = () => chosen.slice();
    let steps = 0;
    const rec = function* () {
      if (++steps > (limit || 2e6)) throw new NP.LimitError();
      if ((steps & 15) === 0) yield;
      let best = -1, bestN = Infinity;
      for (let j = 0; j < nElems; j++) {
        if (cnt[j]) continue;
        const n = byElem[j].filter((i) => !exact || bySet[i].every((e) => !cnt[e])).length;
        if (n < bestN) { best = j; bestN = n; }
      }
      if (best < 0) return true;
      if (!bestN || chosen.length >= k) return false;
      for (const i of byElem[best]) {
        if (exact && bySet[i].some((e) => cnt[e])) continue;
        chosen.push(i); bySet[i].forEach((e) => cnt[e]++);
        if (yield* rec()) return true;
        chosen.pop(); bySet[i].forEach((e) => cnt[e]--);
      }
      return false;
    };
    if (!(yield* rec())) return null;
    const sol = new Array(sets.length).fill(false);
    chosen.forEach((i) => (sol[i] = true));
    return sol;
  }
  const coverSearch = (...a) => NP.drain(coverSearchLive(...a));
  NP.solvers.cover = coverSearch;
  NP.solvers.coverLive = coverSearchLive;

  function renderSets(parent, inst, sol, chk, exact) {
    const cnt = coverCount(inst, sol);
    const compact = inst.elems.length > 22;
    const wrap = h('div', { class: 'setwrap' }, parent);
    const tbl = h('table', { class: 'sets' + (compact ? ' compact' : '') }, wrap);
    const head = h('tr', {}, tbl);
    h('th', {}, head, '');
    inst.elems.forEach((e, j) => {
      const th = h('th', { 'data-el': 'u' + j, title: e, class: 'el' }, head, compact ? '' : e);
      if (compact) th.appendChild(h('span', {}, null, e));
    });
    inst.sets.forEach((s, i) => {
      const tr = h('tr', { class: 'row' + (sol[i] ? ' chosen' : '') + (chk.bad.has('s' + i) ? ' bad' : '') }, tbl);
      h('th', { 'data-el': 's' + i }, tr, s.name);
      const mem = new Set(s.items);
      inst.elems.forEach((e, j) => h('td', { 'data-el': 's' + i + (mem.has(j) ? '.u' + j + ' s' + i + ' u' + j : ''), class: mem.has(j) ? 'in' : '', title: s.name + (mem.has(j) ? ' contains ' : ' does not contain ') + e }, tr, mem.has(j) ? '●' : ''));
    });
    const foot = h('tr', { class: 'covered' }, tbl);
    h('th', {}, foot, exact ? 'covered' : 'covered');
    cnt.forEach((c, j) => h('td', { 'data-el': 'u' + j, class: c === 0 ? 'zero' : exact && c > 1 ? 'over' : 'ok', title: inst.elems[j] + ' covered ' + c + ' time' + (c === 1 ? '' : 's') }, foot, compact ? '' : String(c)));
    h('div', { class: 'legend' }, parent, 'Rows are the sets, columns the elements. Click a row to pick that set. The bottom row counts how often each element is covered' + (exact ? ': every column needs exactly 1.' : ': every column needs at least 1.'));
  }
  const toggleSet = (inst, sol, el) => {
    const m = el.match(/^s(\d+)/);
    if (!m) return null;
    const out = sol.slice();
    out[+m[1]] = !out[+m[1]];
    return out;
  };
  const pickedNames = (inst, sol) => inst.sets.filter((_, i) => sol[i]).map((s) => s.name).join(', ');

  // ============================================================ Set Cover
  NP.addProblem({
    id: 'setcover',
    name: 'Set Cover',
    question: 'Can you pick at most k of the sets so that together they contain every element?',
    about: 'Click a row to pick that set.',
    presets: [
      { name: '6 elements, k = 2', text: 'k = 2\nA: 1 2 3\nB: 2 4\nC: 3 4 5\nD: 4 5 6\nE: 1 6' },
      { name: '9 elements, k = 3', text: 'k = 3\nA: 1 2 3 4\nB: 4 5 6\nC: 6 7 8 9\nD: 1 5 9\nE: 2 3 7\nF: 1 2 8' },
      { name: 'k = 2 (impossible)', text: 'k = 2\nA: 1 2\nB: 3 4\nC: 5 6\nD: 2 3' },
    ],
    parse: (text) => parseSets(text, true),
    toText: setsToText,
    stats: (inst) => inst.sets.length + ' sets, ' + inst.elems.length + ' elements, k = ' + inst.k,
    random() {
      const m = NP.randInt(6, 9), ns = NP.randInt(5, 7);
      const elems = Array.from({ length: m }, (_, j) => String(j + 1));
      const sets = Array.from({ length: ns }, (_, i) => ({ name: String.fromCharCode(65 + i), items: NP.shuffle([...Array(m).keys()]).slice(0, NP.randInt(2, 4)).sort((a, b) => a - b) }));
      // every element in some set
      elems.forEach((_, j) => { if (!sets.some((s) => s.items.includes(j))) sets[NP.randInt(0, ns - 1)].items.push(j); });
      sets.forEach((s) => s.items.sort((a, b) => a - b));
      return { elems, sets, k: NP.randInt(2, 3) };
    },
    emptySol: (inst) => new Array(inst.sets.length).fill(false),
    click: toggleSet,
    check(inst, sol) {
      const cnt = coverCount(inst, sol);
      const missing = cnt.filter((c) => !c).length;
      const used = sol.filter(Boolean).length;
      const ok = !missing && used <= inst.k;
      let msg = used + ' sets picked (at most ' + inst.k + ')';
      if (missing) msg += ', ' + missing + ' element' + (missing > 1 ? 's' : '') + ' not covered';
      return { ok, msg, bad: new Set(cnt.map((c, j) => (c ? null : 'u' + j)).filter(Boolean)) };
    },
    solve: (inst) => coverSearch(inst.elems.length, inst.sets, inst.k, false),
    describe: pickedNames,
    render(parent, inst, sol, chk) { renderSets(parent, inst, sol, chk, false); },
  });

  // ============================================================ Exact Cover
  NP.addProblem({
    id: 'exactcover',
    name: 'Exact Cover',
    question: 'Can you pick some of the sets so that every element is in exactly one picked set?',
    about: 'Click a row to pick that set.',
    presets: [
      { name: 'Knuth\'s example', text: 'A: 1 4 7\nB: 1 4\nC: 4 5 7\nD: 3 5 6\nE: 2 3 6 7\nF: 2 7' },
      { name: '6 elements', text: 'A: 1 2\nB: 3 4\nC: 5 6\nD: 1 3 5\nE: 2 4\nF: 2 6' },
      { name: 'Impossible', text: 'A: 1 2\nB: 2 3\nC: 1 3' },
    ],
    parse: (text) => parseSets(text, false),
    toText: setsToText,
    stats: (inst) => inst.sets.length + ' sets, ' + inst.elems.length + ' elements',
    random() {
      const m = NP.randInt(6, 9);
      const elems = Array.from({ length: m }, (_, j) => String(j + 1));
      // a hidden exact cover plus distractors
      const perm = NP.shuffle([...Array(m).keys()]);
      const sets = [];
      for (let a = 0; a < m;) { const len = Math.min(m - a, NP.randInt(2, 3)); sets.push(perm.slice(a, a + len)); a += len; }
      for (let i = NP.randInt(2, 4); i > 0; i--) sets.push(NP.shuffle([...Array(m).keys()]).slice(0, NP.randInt(2, 3)));
      return { elems, sets: NP.shuffle(sets).map((items, i) => ({ name: String.fromCharCode(65 + i), items: items.sort((a, b) => a - b) })) };
    },
    emptySol: (inst) => new Array(inst.sets.length).fill(false),
    click: toggleSet,
    check(inst, sol) {
      const cnt = coverCount(inst, sol);
      const missing = cnt.filter((c) => !c).length, twice = cnt.filter((c) => c > 1).length;
      const bad = new Set(cnt.map((c, j) => (c === 1 ? null : 'u' + j)).filter(Boolean));
      const ok = !missing && !twice;
      let msg = sol.filter(Boolean).length + ' sets picked';
      if (missing) msg += ', ' + missing + ' element' + (missing > 1 ? 's' : '') + ' not covered';
      if (twice) msg += ', ' + twice + ' covered more than once';
      return { ok, msg, bad };
    },
    solve: (inst) => coverSearch(inst.elems.length, inst.sets, Infinity, true),
    describe: pickedNames,
    render(parent, inst, sol, chk) { renderSets(parent, inst, sol, chk, true); },
  });

  // ============================================================ Dominating Set
  const closedNbhd = (inst) => {
    const adj = NP.adjacency(inst.n, inst.edges);
    return Array.from({ length: inst.n }, (_, v) => [v, ...adj[v]].sort((a, b) => a - b));
  };
  NP.addProblem({
    id: 'domset',
    name: 'Dominating Set',
    question: 'Can you choose at most k vertices so that every vertex is chosen or next to a chosen one?',
    about: 'Click vertices to choose them. Vertices that are neither chosen nor next to a chosen one have a red dashed ring.',
    graph: true,
    presets: [
      { name: '6-cycle, k = 2', text: 'k = 2\nvertices: 1 2 3 4 5 6\nedges: 1-2 2-3 3-4 4-5 5-6 6-1' },
      { name: 'Petersen graph, k = 3', text: 'k = 3\nvertices: 1 2 3 4 5 6 7 8 9 10\nedges: 1-2 2-3 3-4 4-5 5-1 1-6 2-7 3-8 4-9 5-10 6-8 8-10 10-7 7-9 9-6' },
      { name: 'Path of 7, k = 2 (impossible)', text: 'k = 2\nvertices: 1 2 3 4 5 6 7\nedges: 1-2 2-3 3-4 4-5 5-6 6-7' },
    ],
    parse: (text) => NP.parseGraphText(text, { needK: true }),
    toText: (inst) => NP.graphToText(inst, true),
    stats: (inst) => NP.graphStats(inst) + ', k = ' + inst.k,
    random() {
      const n = NP.randInt(6, 9), edges = [];
      for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (NP.rand() < 0.3) edges.push([a, b]);
      return { n, edges, names: Array.from({ length: n }, (_, i) => String(i + 1)), k: Math.max(1, Math.floor(n / 3)) };
    },
    emptySol: (inst) => new Array(inst.n).fill(false),
    click(inst, sol, el) {
      const m = el.match(/^v(\d+)$/);
      if (!m) return null;
      const out = sol.slice();
      out[+m[1]] = !out[+m[1]];
      return out;
    },
    dominated(inst, sol) {
      const d = sol.map(Boolean);
      for (const [a, b] of inst.edges) { if (sol[a]) d[b] = true; if (sol[b]) d[a] = true; }
      return d;
    },
    check(inst, sol) {
      const d = this.dominated(inst, sol);
      const bad = new Set(d.map((x, v) => (x ? null : 'v' + v)).filter(Boolean));
      const used = sol.filter(Boolean).length;
      const ok = !bad.size && used <= inst.k;
      let msg = used + ' chosen (at most ' + inst.k + ')';
      if (bad.size) msg += ', ' + bad.size + ' vertex' + (bad.size > 1 ? 'es' : '') + ' not dominated';
      return { ok, msg, bad };
    },
    solve(inst) {
      const nb = closedNbhd(inst);
      return coverSearch(inst.n, nb.map((items) => ({ items })), inst.k, false);
    },
    describe: (inst, sol) => '{' + inst.names.filter((_, i) => sol[i]).join(', ') + '}',
    render(parent, inst, sol, chk) {
      const d = this.dominated(inst, sol);
      NP.render.graph(parent, inst, {
        nodeClass: (i) => (sol[i] ? 'chosen' : d[i] ? 'dominated' : 'undom'),
        edgeClass: (a, b) => (sol[a] || sol[b] ? 'touched' : ''),
      });
    },
  });

  // ============================================================ 4×4 Sudoku
  const N = 4, BOX = 2;
  const boxOf = (r, c) => Math.floor(r / BOX) * BOX + Math.floor(c / BOX);
  NP.addProblem({
    id: 'sudoku',
    name: 'Sudoku (4×4)',
    question: 'Can you fill the grid with 1–4 so that every row, column and 2×2 box has each digit once?',
    about: 'Click an empty square to cycle its digit. Clashing digits turn red.',
    presets: [
      { name: 'Easy, 6 givens', text: '1 . . 4\n. . 2 .\n. 3 . .\n2 . . 3' },
      { name: 'Harder, 4 givens', text: '. 2 . .\n. . . 1\n4 . . .\n. . 3 .' },
      { name: 'Impossible', text: '1 2 . .\n. . . 3\n. . . .\n. . . .' },
    ],
    parse(text) {
      const rows = text.replace(/#.*/g, '').split('\n').map((l) => l.trim()).filter(Boolean);
      if (rows.length !== N) throw new Error('Write 4 rows of 4 squares, using . for empty ones.');
      const givens = [];
      rows.forEach((row, r) => {
        const toks = row.replace(/[|]/g, ' ').split(/\s+/).filter(Boolean);
        const cells = toks.length === N ? toks : row.replace(/\s|\|/g, '').split('');
        if (cells.length !== N) throw new Error('Row ' + (r + 1) + ' needs 4 squares.');
        cells.forEach((t) => {
          if (/^[.0_-]$/.test(t)) givens.push(0);
          else if (/^[1-4]$/.test(t)) givens.push(+t);
          else throw new Error('Can\'t read "' + t + '" in row ' + (r + 1) + '. Use 1–4 or .');
        });
      });
      return { givens };
    },
    toText: (inst) => Array.from({ length: N }, (_, r) => inst.givens.slice(r * N, r * N + N).map((d) => d || '.').join(' ')).join('\n'),
    stats: (inst) => inst.givens.filter(Boolean).length + ' givens',
    random() {
      // shuffle a solved grid, then keep a few givens
      const base = [1, 2, 3, 4, 3, 4, 1, 2, 2, 1, 4, 3, 4, 3, 2, 1];
      const dig = [0].concat(NP.shuffle([1, 2, 3, 4]));
      const g = base.map((d) => dig[d]);
      const keep = new Set(NP.shuffle([...Array(16).keys()]).slice(0, NP.randInt(4, 6)));
      return { givens: g.map((d, i) => (keep.has(i) ? d : 0)) };
    },
    emptySol: (inst) => inst.givens.slice(),
    click(inst, sol, el) {
      const m = el.match(/^c(\d+)\.(\d+)$/);
      if (!m) return null;
      const i = +m[1] * N + +m[2];
      if (inst.givens[i]) return null;
      const out = sol.slice();
      out[i] = (out[i] + 1) % (N + 1);
      return out;
    },
    rightClick(inst, sol, el) {
      const m = el.match(/^c(\d+)\.(\d+)$/);
      if (!m) return null;
      const i = +m[1] * N + +m[2];
      if (inst.givens[i]) return null;
      const out = sol.slice();
      out[i] = 0;
      return out;
    },
    clashes(sol) {
      const bad = new Set();
      for (let a = 0; a < N * N; a++) for (let b = a + 1; b < N * N; b++) {
        if (!sol[a] || sol[a] !== sol[b]) continue;
        const ra = Math.floor(a / N), ca = a % N, rb = Math.floor(b / N), cb = b % N;
        if (ra === rb || ca === cb || boxOf(ra, ca) === boxOf(rb, cb)) { bad.add('c' + ra + '.' + ca); bad.add('c' + rb + '.' + cb); }
      }
      return bad;
    },
    check(inst, sol) {
      const bad = this.clashes(sol);
      const empty = sol.filter((d) => !d).length;
      const ok = !bad.size && !empty && inst.givens.every((g, i) => !g || g === sol[i]);
      let msg = empty ? empty + ' empty square' + (empty > 1 ? 's' : '') : 'Grid full';
      if (bad.size) msg += ', ' + bad.size + ' clashing';
      return { ok, msg, bad };
    },
    solve(inst) { return NP.drain(this.live(inst, {})); },
    *live(inst, watch) {
      const sol = inst.givens.slice();
      watch.view = () => sol.slice();
      if (this.clashes(sol).size) return null;
      const self = this;
      let steps = 0;
      const rec = function* (i) {
        if ((++steps & 3) === 0) yield;
        if (i === N * N) return true;
        if (sol[i]) return yield* rec(i + 1);
        for (let d = 1; d <= N; d++) {
          sol[i] = d;
          if (!self.clashes(sol).size && (yield* rec(i + 1))) return true;
        }
        sol[i] = 0;
        return false;
      };
      return (yield* rec(0)) ? sol : null;
    },
    describe: (inst, sol) => Array.from({ length: N }, (_, r) => sol.slice(r * N, r * N + N).map((d) => d || '.').join('')).join(' / '),
    render(parent, inst, sol, chk) {
      const g = h('div', { class: 'sudoku' }, parent);
      for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
        const i = r * N + c;
        const cls = 'sq' + (inst.givens[i] ? ' given' : '') + (chk.bad.has('c' + r + '.' + c) ? ' bad' : '') + (c % BOX === BOX - 1 && c < N - 1 ? ' br' : '') + (r % BOX === BOX - 1 && r < N - 1 ? ' bb' : '');
        h('div', { class: cls, 'data-el': 'c' + r + '.' + c }, g, sol[i] ? String(sol[i]) : '');
      }
    },
  });

  // ============================================================ reductions
  NP.addReduction({
    id: 'vc-setcover',
    from: 'vc',
    to: 'setcover',
    name: 'Vertex Cover → Set Cover',
    explain:
      '<p><b>Construction.</b> The elements are the edges. Each vertex becomes a set: the edges it touches. k stays the same.</p>' +
      '<p><b>Why it works.</b> Choosing vertices that touch every edge is literally choosing sets that contain every element.</p>',
    apply(g) {
      const elems = g.edges.map(([a, b]) => g.names[a] + '-' + g.names[b]);
      const sets = g.names.map((name, v) => ({ name, items: g.edges.map(([a, b], j) => (a === v || b === v ? j : -1)).filter((j) => j >= 0) }));
      const map = [];
      g.names.forEach((nm, v) => map.push({ src: ['v' + v], tgt: ['s' + v], note: 'Vertex ' + nm + ' becomes the set of edges it touches.' }));
      g.edges.forEach(([a, b], j) => map.push({ src: [NP.edgeId(a, b)], tgt: ['u' + j], note: 'Edge ' + elems[j] + ' becomes an element; it is in the sets of its two ends.' }));
      return { inst: { elems, sets, k: g.k }, map };
    },
    forward: (g, sol) => sol.map(Boolean),
    back: (g, R, sol) => sol.map(Boolean),
  });

  NP.addReduction({
    id: 'vc-domset',
    from: 'vc',
    to: 'domset',
    name: 'Vertex Cover → Dominating Set',
    explain:
      '<p><b>Construction.</b> Keep the graph and, for every edge u–v, add a new vertex joined to both u and v (a little triangle on each edge). ' +
      'Vertices with no edges at all are added to k, because a dominating set must contain them.</p>' +
      '<p><b>Why it works.</b> A vertex cover dominates every original vertex that has an edge, and every new edge-vertex, because one end of its edge is chosen. ' +
      'Conversely, if a dominating set uses an edge-vertex, swapping it for one end of that edge still dominates everything, so it becomes a vertex cover.</p>',
    apply(g) {
      const pos = NP.graphPositions(g);
      const n = g.n, m = g.edges.length;
      const deg = new Array(n).fill(0);
      g.edges.forEach(([a, b]) => { deg[a]++; deg[b]++; });
      const iso = deg.map((d, v) => (d ? -1 : v)).filter((v) => v >= 0);
      const names = g.names.concat(g.edges.map(([a, b]) => 'e' + g.names[a] + '_' + g.names[b]));
      const edges = g.edges.map((e) => e.slice());
      const newPos = pos.map((p) => p.slice());
      const cx = pos.reduce((s, p) => s + p[0], 0) / n, cy = pos.reduce((s, p) => s + p[1], 0) / n;
      g.edges.forEach(([a, b], j) => {
        const w = n + j;
        edges.push([a, w], [b, w]);
        const mx = (pos[a][0] + pos[b][0]) / 2, my = (pos[a][1] + pos[b][1]) / 2;
        let dx = -(pos[b][1] - pos[a][1]), dy = pos[b][0] - pos[a][0];
        const L = Math.hypot(dx, dy) || 1;
        if ((mx - cx) * dx + (my - cy) * dy < 0) { dx = -dx; dy = -dy; }
        newPos.push([mx + (dx / L) * 34, my + (dy / L) * 34]);
      });
      const inst = { n: n + m, edges: NP.normEdges(edges), names, labels: names.map((nm, i) => (i < n ? nm : '')), pos: newPos, kinds: names.map((_, i) => (i < n ? 'orig' : 'aux')), k: g.k + iso.length, isolated: iso };
      const map = [];
      g.names.forEach((nm, v) => map.push({ src: ['v' + v], tgt: ['v' + v], note: 'Vertex ' + nm + ' is kept.' + (deg[v] ? '' : ' It has no edges, so it must be in any dominating set; k grows by 1 for it.') }));
      g.edges.forEach(([a, b], j) => map.push({ src: [NP.edgeId(a, b)], tgt: ['v' + (n + j), NP.edgeId(a, n + j), NP.edgeId(b, n + j), NP.edgeId(a, b)], note: 'Edge ' + g.names[a] + '-' + g.names[b] + ' gets a new vertex joined to both ends. It is dominated exactly when one end is chosen.' }));
      return { inst, map };
    },
    forward(g, sol, R) {
      const out = new Array(R.inst.n).fill(false);
      sol.forEach((s, v) => (out[v] = !!s));
      R.inst.isolated.forEach((v) => (out[v] = true));
      return out;
    },
    back(g, R, sol) {
      const out = new Array(g.n).fill(false);
      sol.forEach((s, v) => { if (!s) return; if (v < g.n) out[v] = true; else out[g.edges[v - g.n][0]] = true; });
      R.inst.isolated.forEach((v) => (out[v] = false));
      return out;
    },
  });

  NP.addReduction({
    id: 'domset-setcover',
    from: 'domset',
    to: 'setcover',
    name: 'Dominating Set → Set Cover',
    explain:
      '<p><b>Construction.</b> The elements are the vertices. Each vertex becomes a set: itself and its neighbours. k stays the same.</p>' +
      '<p><b>Why it works.</b> A vertex is dominated exactly when one of the chosen sets contains it.</p>',
    apply(g) {
      const nb = closedNbhd(g);
      const inst = { elems: g.names.slice(), sets: nb.map((items, v) => ({ name: 'N(' + g.names[v] + ')', items })), k: g.k };
      const map = g.names.map((nm, v) => ({ src: ['v' + v], tgt: ['s' + v, 'u' + v], note: 'Vertex ' + nm + ' becomes an element, and also the set N(' + nm + ') of itself and its neighbours.' }));
      return { inst, map };
    },
    forward: (g, sol) => sol.map(Boolean),
    back: (g, R, sol) => sol.map(Boolean),
  });

  const lit = (f, l) => (l < 0 ? '¬' : '') + f.varNames[Math.abs(l) - 1];
  NP.addReduction({
    id: 'sat-exactcover',
    from: 'sat',
    to: 'exactcover',
    name: '3-SAT → Exact Cover',
    explain:
      '<p><b>Construction.</b> Elements: one per variable (x), one per clause (C), and one per literal position in the formula (p). Sets:</p>' +
      '<ul><li><i>x=T</i> holds x and the positions where ¬x appears; <i>x=F</i> holds x and the positions where x appears. Exactly one of them is picked, which sets x.</li>' +
      '<li>For each literal position, a set {C, p} that lets that literal satisfy its clause.</li>' +
      '<li>A one-element set {p} for each position, to mop up the leftovers.</li></ul>' +
      '<p><b>Why it works.</b> The variable sets use up the positions of the false literals. Each clause element must be covered by some {C, p} whose position is still free, so the clause has a true literal. ' +
      'Everything else is covered by the one-element sets.</p>',
    apply(f) {
      const elems = [], sets = [], map = [];
      f.varNames.forEach((nm) => elems.push(nm));
      f.clauses.forEach((_, j) => elems.push('C' + (j + 1)));
      const posIdx = {};
      f.clauses.forEach((c, j) => c.forEach((l, p) => { posIdx[j + '.' + p] = elems.length; elems.push('C' + (j + 1) + '/' + lit(f, l)); }));
      for (let i = 0; i < f.numVars; i++) {
        for (const val of [true, false]) {
          const items = [i];
          f.clauses.forEach((c, j) => c.forEach((l, p) => { if (Math.abs(l) === i + 1 && (l > 0) !== val) items.push(posIdx[j + '.' + p]); }));
          sets.push({ name: f.varNames[i] + '=' + (val ? 'T' : 'F'), items });
        }
        map.push({ src: ['x' + i], tgt: ['s' + 2 * i, 's' + (2 * i + 1), 'u' + i], note: f.varNames[i] + ' becomes the element ' + f.varNames[i] + ' and two sets ' + f.varNames[i] + '=T / ' + f.varNames[i] + '=F; exactly one can be picked. Each one also takes the positions of the literals it makes false.' });
      }
      const n = f.numVars;
      const clauseSet = {}, single = {};
      f.clauses.forEach((c, j) => c.forEach((l, p) => { clauseSet[j + '.' + p] = sets.length; sets.push({ name: 'C' + (j + 1) + '←' + lit(f, l), items: [n + j, posIdx[j + '.' + p]] }); }));
      f.clauses.forEach((c, j) => c.forEach((l, p) => { single[j + '.' + p] = sets.length; sets.push({ name: 'skip-' + elems[posIdx[j + '.' + p]], items: [posIdx[j + '.' + p]] }); }));
      f.clauses.forEach((c, j) => {
        map.push({ src: ['c' + j], tgt: ['u' + (n + j)].concat(c.map((_, p) => 's' + clauseSet[j + '.' + p])), note: 'Clause ' + (j + 1) + ' becomes an element that one of its literal sets must cover.' });
        c.forEach((l, p) => map.push({ src: ['l' + j + '.' + p], tgt: ['u' + posIdx[j + '.' + p], 's' + clauseSet[j + '.' + p], 's' + single[j + '.' + p]], note: 'The literal ' + lit(f, l) + ' in clause ' + (j + 1) + ' becomes a position element. If the variable makes it false, the variable set takes it; otherwise it can cover the clause.' }));
      });
      return { inst: { elems, sets }, map, clauseSet, single };
    },
    forward(f, sol, R) {
      const out = new Array(R.inst.sets.length).fill(false);
      const used = new Set(); // positions taken by variable sets
      for (let i = 0; i < f.numVars; i++) out[2 * i + (sol[i] ? 0 : 1)] = true;
      f.clauses.forEach((c, j) => {
        const p = c.findIndex((l) => NP.problems.sat.litValue(sol, l) === true);
        if (p >= 0) { out[R.clauseSet[j + '.' + p]] = true; used.add(j + '.' + p); }
        c.forEach((l, q) => { if (NP.problems.sat.litValue(sol, l) === false) used.add(j + '.' + q); });
      });
      f.clauses.forEach((c, j) => c.forEach((_, p) => { if (!used.has(j + '.' + p)) out[R.single[j + '.' + p]] = true; }));
      return out;
    },
    back: (f, R, sol) => Array.from({ length: f.numVars }, (_, i) => !!sol[2 * i]),
  });

  NP.addReduction({
    id: 'sudoku-exactcover',
    from: 'sudoku',
    to: 'exactcover',
    name: 'Sudoku → Exact Cover',
    explain:
      '<p><b>Construction.</b> Each way to write a digit d in square (r, c) is a set. It covers four elements: "square r,c is filled", "row r has d", "column c has d" and "box b has d". ' +
      'Given squares only get the set for their given digit.</p>' +
      '<p><b>Why it works.</b> Covering every element exactly once means every square gets one digit and every row, column and box gets every digit once. That is a solved Sudoku.</p>',
    apply(sd) {
      const elems = [];
      for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) elems.push('r' + (r + 1) + 'c' + (c + 1));
      for (const kind of ['r', 'c', 'b']) for (let a = 0; a < N; a++) for (let d = 1; d <= N; d++) elems.push(kind + (a + 1) + 'd' + d);
      const eIdx = (name) => elems.indexOf(name);
      const sets = [], setOf = {}, map = [];
      for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
        const i = r * N + c, ids = [];
        for (let d = 1; d <= N; d++) {
          if (sd.givens[i] && sd.givens[i] !== d) continue;
          setOf[i + ':' + d] = sets.length;
          ids.push('s' + sets.length);
          sets.push({ name: 'r' + (r + 1) + 'c' + (c + 1) + '=' + d, items: [eIdx('r' + (r + 1) + 'c' + (c + 1)), eIdx('r' + (r + 1) + 'd' + d), eIdx('c' + (c + 1) + 'd' + d), eIdx('b' + (boxOf(r, c) + 1) + 'd' + d)] });
        }
        map.push({ src: ['c' + r + '.' + c], tgt: ids.concat(['u' + i]), note: 'Square ' + (r + 1) + ',' + (c + 1) + (sd.givens[i] ? ' is given, so it has only one set.' : ' has one set per digit; exactly one must be picked.') });
      }
      return { inst: { elems, sets }, map, setOf };
    },
    forward(sd, sol, R) {
      const out = new Array(R.inst.sets.length).fill(false);
      sol.forEach((d, i) => { if (d) out[R.setOf[i + ':' + d]] = true; });
      return out;
    },
    back(sd, R, sol) {
      const out = sd.givens.slice();
      sol.forEach((s, k) => { if (!s) return; const m = R.inst.sets[k].name.match(/^r(\d+)c(\d+)=(\d+)$/); out[(+m[1] - 1) * N + (+m[2] - 1)] = +m[3]; });
      return out;
    },
  });
})((globalThis.NP = globalThis.NP || {}));
