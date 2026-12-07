// Problem definitions: text format, samples, interactive solution state, checking and solving.
(function (NP) {
  'use strict';
  const S = NP.solvers;

  // ============================================================ 3-SAT
  const litText = (inst, lit) => (lit < 0 ? '¬' : '') + inst.varNames[Math.abs(lit) - 1];

  NP.addProblem({
    id: 'sat',
    name: '3-SAT',
    question: 'Can you set the variables to true/false so that every clause has at least one true literal?',
    about:
      'A formula in conjunctive normal form: an AND of clauses, each an OR of at most three literals (a variable or its negation). ' +
      'Click a variable (or any of its literals) to cycle it between unset, true and false.',
    presets: [
      { name: '3 variables, 3 clauses', text: '(x1 ∨ x2 ∨ ¬x3) ∧ (¬x1 ∨ x2 ∨ x3) ∧ (x1 ∨ ¬x2 ∨ x3)' },
      { name: '2 clauses (tiny)', text: '(x1 ∨ ¬x2 ∨ x3) ∧ (¬x1 ∨ x2)' },
      { name: '4 variables, 5 clauses', text: '(x1 ∨ x2 ∨ x3) ∧ (¬x1 ∨ ¬x2 ∨ x4) ∧ (¬x3 ∨ ¬x4 ∨ x1) ∧ (x2 ∨ ¬x4 ∨ ¬x1) ∧ (¬x2 ∨ x3 ∨ x4)' },
      { name: 'Unsatisfiable', text: '(x1 ∨ x2) ∧ (x1 ∨ ¬x2) ∧ (¬x1 ∨ x2) ∧ (¬x1 ∨ ¬x2)' },
    ],
    parse(text) {
      const names = [];
      const idx = new Map();
      const clauses = [];
      let t = text.replace(/#.*$/gm, '').replace(/[∧&]/g, '\n').replace(/\band\b/gi, '\n').replace(/\)/g, ')\n');
      t = t.replace(/([¬!~-])\s+/g, '$1');
      for (const line of t.split('\n')) {
        const toks = line.split(/[\s|∨,()]+/).filter((s) => s && !/^or$/i.test(s) && s !== '0');
        if (!toks.length) continue;
        const cl = [];
        for (const tok of toks) {
          const m = tok.match(/^([¬!~-]*)(\w[\w']*)$/);
          if (!m) throw new Error('Can\'t read the literal "' + tok + '".');
          const neg = m[1].length % 2 === 1;
          if (!idx.has(m[2])) { idx.set(m[2], names.length + 1); names.push(m[2]); }
          const lit = neg ? -idx.get(m[2]) : idx.get(m[2]);
          if (!cl.includes(lit)) cl.push(lit);
        }
        if (cl.length > 3) throw new Error('Clause ' + (clauses.length + 1) + ' has ' + cl.length + ' literals; 3-SAT allows at most 3.');
        clauses.push(cl);
      }
      if (!clauses.length) throw new Error('The formula has no clauses.');
      return { numVars: names.length, clauses, varNames: names };
    },
    toText(inst) {
      return inst.clauses.map((c) => '(' + c.map((l) => litText(inst, l)).join(' ∨ ') + ')').join(' ∧\n');
    },
    stats: (inst) => inst.numVars + ' variables, ' + inst.clauses.length + ' clauses',
    random() {
      const n = NP.randInt(3, 4);
      const m = NP.randInt(3, 5);
      const clauses = [];
      for (let j = 0; j < m; j++) {
        const vs = NP.shuffle(Array.from({ length: n }, (_, i) => i + 1)).slice(0, 3);
        clauses.push(vs.map((v) => (NP.rand() < 0.5 ? -v : v)));
      }
      return { numVars: n, clauses, varNames: Array.from({ length: n }, (_, i) => 'x' + (i + 1)) };
    },
    emptySol: (inst) => new Array(inst.numVars).fill(null),
    click(inst, sol, el) {
      let m = el.match(/^x(\d+)$/);
      let v = m ? +m[1] : -1;
      const lm = el.match(/^l(\d+)\.(\d+)$/);
      if (lm) v = Math.abs(inst.clauses[+lm[1]][+lm[2]]) - 1;
      if (v < 0) return null;
      const out = sol.slice();
      out[v] = out[v] === null ? true : out[v] === true ? false : null;
      return out;
    },
    litValue(sol, lit) {
      const v = sol[Math.abs(lit) - 1];
      if (v === null || v === undefined) return null;
      return lit > 0 ? v : !v;
    },
    check(inst, sol) {
      let sat = 0;
      const bad = new Set();
      inst.clauses.forEach((c, j) => {
        if (c.some((l) => this.litValue(sol, l) === true)) sat++;
        else if (c.every((l) => this.litValue(sol, l) === false)) bad.add('c' + j);
      });
      const ok = sat === inst.clauses.length;
      const unset = sol.filter((v) => v === null).length;
      let msg = sat + ' of ' + inst.clauses.length + ' clauses satisfied';
      if (unset && !ok) msg += ', ' + unset + ' variable' + (unset > 1 ? 's' : '') + ' unset';
      return { ok, msg, bad };
    },
    solve(inst) {
      const a = S.sat(inst.numVars, inst.clauses);
      return a ? a.slice() : null;
    },
    describe(inst, sol) {
      return inst.varNames.map((n, i) => n + '=' + (sol[i] === null ? '?' : sol[i] ? 'T' : 'F')).join(', ');
    },
  });

  // ============================================================ graph problems
  const graphPreset = (name, text, pos) => ({ name, text, pos });
  const pentagonPos = (r, off) => Array.from({ length: 5 }, (_, i) => {
    const t = -Math.PI / 2 + (2 * Math.PI * i) / 5 + (off || 0);
    return [r * Math.cos(t), r * Math.sin(t)];
  });
  const petersenPos = pentagonPos(150).concat(pentagonPos(70));
  const PETERSEN = 'vertices: 1 2 3 4 5 6 7 8 9 10\nedges: 1-2 2-3 3-4 4-5 5-1 1-6 2-7 3-8 4-9 5-10 6-8 8-10 10-7 7-9 9-6';
  const HOUSE_POS = [[-60, 0], [60, 0], [60, 110], [-60, 110], [0, -80]];
  const CUBE_POS = [[-120, -120], [120, -120], [120, 120], [-120, 120], [-50, -50], [50, -50], [50, 50], [-50, 50]];
  const CUBE = 'vertices: 1 2 3 4 5 6 7 8\nedges: 1-2 2-3 3-4 4-1 5-6 6-7 7-8 8-5 1-5 2-6 3-7 4-8';

  const randomGraph = (n, p) => {
    const edges = [];
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (NP.rand() < p) edges.push([a, b]);
    return { n, edges, names: Array.from({ length: n }, (_, i) => String(i + 1)) };
  };

  const selectionProblem = (cfg) => ({
    id: cfg.id,
    name: cfg.name,
    question: cfg.question,
    about: cfg.about,
    presets: cfg.presets,
    graph: true,
    parse(text) {
      return NP.parseGraphText(text, { needK: true });
    },
    toText: (inst) => NP.graphToText(inst, true),
    stats: (inst) => NP.graphStats(inst) + ', k = ' + inst.k,
    random() {
      const g = randomGraph(NP.randInt(6, 8), 0.4);
      g.k = cfg.randomK(g);
      return g;
    },
    emptySol: (inst) => new Array(inst.n).fill(false),
    click(inst, sol, el) {
      const m = el.match(/^v(\d+)$/);
      if (!m) return null;
      const out = sol.slice();
      out[+m[1]] = !out[+m[1]];
      return out;
    },
    check: cfg.check,
    solve: cfg.solve,
    describe: (inst, sol) => '{' + inst.names.filter((_, i) => sol[i]).join(', ') + '}',
  });

  NP.addProblem(
    selectionProblem({
      id: 'is',
      name: 'Independent Set',
      question: 'Is there a set of at least k vertices with no edge between any two of them?',
      about: 'Click vertices to put them in the set. Edges between two chosen vertices turn red.',
      presets: [
        graphPreset('House, k = 2', 'k = 2\nvertices: 1 2 3 4 5\nedges: 1-2 2-3 3-4 4-1 5-1 5-2', HOUSE_POS),
        graphPreset('Petersen graph, k = 4', 'k = 4\n' + PETERSEN, petersenPos),
        graphPreset('5-cycle, k = 3 (impossible)', 'k = 3\nvertices: 1 2 3 4 5\nedges: 1-2 2-3 3-4 4-5 5-1'),
      ],
      randomK: (g) => Math.max(2, Math.floor(g.n / 3)),
      check(inst, sol) {
        const bad = new Set();
        for (const [a, b] of inst.edges) if (sol[a] && sol[b]) bad.add(NP.edgeId(a, b));
        const size = sol.filter(Boolean).length;
        const ok = bad.size === 0 && size >= inst.k;
        let msg = size + ' chosen (need at least ' + inst.k + ')';
        if (bad.size) msg += ', ' + bad.size + ' edge' + (bad.size > 1 ? 's' : '') + ' inside the set';
        return { ok, msg, bad };
      },
      solve(inst) {
        const s = S.maxIndependentSet(inst.n, inst.edges);
        if (s.length < inst.k) return null;
        const sol = new Array(inst.n).fill(false);
        s.forEach((v) => (sol[v] = true));
        return sol;
      },
    })
  );

  NP.addProblem(
    selectionProblem({
      id: 'vc',
      name: 'Vertex Cover',
      question: 'Can you choose at most k vertices so that every edge touches a chosen vertex?',
      about: 'Click vertices to put them in the cover. Edges that no chosen vertex touches are red.',
      presets: [
        graphPreset('Path 1-2-3, k = 1', 'k = 1\nvertices: 1 2 3\nedges: 1-2 2-3', [[-110, 0], [0, 0], [110, 0]]),
        graphPreset('Triangle, k = 2', 'k = 2\nvertices: 1 2 3\nedges: 1-2 2-3 1-3'),
        graphPreset('House, k = 3', 'k = 3\nvertices: 1 2 3 4 5\nedges: 1-2 2-3 3-4 4-1 5-1 5-2', HOUSE_POS),
        graphPreset('Petersen graph, k = 6', 'k = 6\n' + PETERSEN, petersenPos),
        graphPreset('Star plus edge, k = 1 (impossible)', 'k = 1\nvertices: 1 2 3 4 5\nedges: 1-2 1-3 1-4 1-5 2-3'),
      ],
      randomK: (g) => Math.max(1, Math.ceil(g.n / 2)),
      check(inst, sol) {
        const bad = new Set();
        for (const [a, b] of inst.edges) if (!sol[a] && !sol[b]) bad.add(NP.edgeId(a, b));
        const size = sol.filter(Boolean).length;
        const ok = bad.size === 0 && size <= inst.k;
        let msg = size + ' chosen (at most ' + inst.k + ' allowed)';
        if (bad.size) msg += ', ' + bad.size + ' edge' + (bad.size > 1 ? 's' : '') + ' not covered';
        return { ok, msg, bad };
      },
      solve(inst) {
        const s = new Set(S.maxIndependentSet(inst.n, inst.edges));
        const sol = Array.from({ length: inst.n }, (_, i) => !s.has(i));
        return sol.filter(Boolean).length <= inst.k ? sol : null;
      },
    })
  );

  NP.addProblem(
    selectionProblem({
      id: 'clique',
      name: 'Clique',
      question: 'Is there a set of at least k vertices that are all connected to each other?',
      about: 'Click vertices to put them in the set. Chosen vertices that are not adjacent to every other chosen vertex are marked.',
      presets: [
        graphPreset('Hidden K4, k = 4', 'k = 4\nvertices: 1 2 3 4 5 6 7\nedges: 1-2 1-3 1-4 2-3 2-4 3-4 4-5 5-6 6-7 7-1 5-3'),
        graphPreset('House, k = 3', 'k = 3\nvertices: 1 2 3 4 5\nedges: 1-2 2-3 3-4 4-1 5-1 5-2', HOUSE_POS),
        graphPreset('Cube, k = 3 (impossible)', 'k = 3\n' + CUBE, CUBE_POS),
      ],
      randomK: () => 3,
      check(inst, sol) {
        const adj = NP.adjacency(inst.n, inst.edges);
        const chosen = sol.map((s, i) => (s ? i : -1)).filter((i) => i >= 0);
        const bad = new Set();
        let missing = 0;
        for (let i = 0; i < chosen.length; i++)
          for (let j = i + 1; j < chosen.length; j++)
            if (!adj[chosen[i]].has(chosen[j])) { bad.add('v' + chosen[i]); bad.add('v' + chosen[j]); missing++; }
        const ok = missing === 0 && chosen.length >= inst.k;
        let msg = chosen.length + ' chosen (need at least ' + inst.k + ')';
        if (missing) msg += ', ' + missing + ' pair' + (missing > 1 ? 's' : '') + ' not adjacent';
        return { ok, msg, bad };
      },
      solve(inst) {
        const s = S.maxIndependentSet(inst.n, NP.complementEdges(inst.n, inst.edges));
        if (s.length < inst.k) return null;
        const sol = new Array(inst.n).fill(false);
        s.forEach((v) => (sol[v] = true));
        return sol;
      },
    })
  );

  NP.addProblem({
    id: 'color',
    name: '3-Coloring',
    question: 'Can every vertex get one of three colours so that no edge joins two vertices of the same colour?',
    about: 'Click a vertex to cycle its colour. Edges between equal colours turn red.',
    graph: true,
    presets: [
      graphPreset('Petersen graph', PETERSEN, petersenPos),
      graphPreset('5-cycle', 'vertices: 1 2 3 4 5\nedges: 1-2 2-3 3-4 4-5 5-1'),
      graphPreset('Wheel with 5 spokes (impossible)', 'vertices: c 1 2 3 4 5\nedges: 1-2 2-3 3-4 4-5 5-1 c-1 c-2 c-3 c-4 c-5', [[0, 0]].concat(pentagonPos(130))),
      graphPreset('K4 (impossible)', 'vertices: 1 2 3 4\nedges: 1-2 1-3 1-4 2-3 2-4 3-4'),
    ],
    parse: (text) => NP.parseGraphText(text, {}),
    toText: (inst) => NP.graphToText(inst, false),
    stats: NP.graphStats,
    random: () => randomGraph(NP.randInt(6, 8), 0.35),
    emptySol: (inst) => new Array(inst.n).fill(-1),
    click(inst, sol, el) {
      const m = el.match(/^v(\d+)$/);
      if (!m) return null;
      const out = sol.slice();
      const v = +m[1];
      out[v] = out[v] === 2 ? -1 : out[v] + 1;
      return out;
    },
    check(inst, sol) {
      const bad = new Set();
      for (const [a, b] of inst.edges) if (sol[a] >= 0 && sol[a] === sol[b]) bad.add(NP.edgeId(a, b));
      const colored = sol.filter((c) => c >= 0).length;
      const ok = bad.size === 0 && colored === inst.n;
      let msg = colored + ' of ' + inst.n + ' vertices coloured';
      if (bad.size) msg += ', ' + bad.size + ' clash' + (bad.size > 1 ? 'es' : '');
      return { ok, msg, bad };
    },
    solve: (inst) => S.threeColor(inst.n, inst.edges, inst.fixedColors),
    describe: (inst, sol) => inst.names.map((n, i) => n + ':' + (sol[i] < 0 ? '?' : (inst.colorNames || ['1', '2', '3'])[sol[i]])).join(' '),
  });

  // ---- tour helpers shared by Hamiltonian cycle and TSP
  NP.tourCheck = function (n, edgeSet) {
    // returns {cycle: order or null, deg}
    const adj = Array.from({ length: n }, () => []);
    for (const k of edgeSet) {
      const [a, b] = k.split('-').map(Number);
      adj[a].push(b);
      adj[b].push(a);
    }
    const deg = adj.map((a) => a.length);
    if (n < 3 || edgeSet.size !== n || deg.some((d) => d !== 2)) return { cycle: null, deg };
    const order = [0];
    let prev = -1, cur = 0;
    for (let i = 1; i < n; i++) {
      const nx = adj[cur][0] === prev ? adj[cur][1] : adj[cur][0];
      if (nx === 0) return { cycle: null, deg };
      order.push(nx);
      prev = cur;
      cur = nx;
    }
    return { cycle: order, deg };
  };
  NP.cycleToEdgeSet = (order) => new Set(order.map((v, i) => NP.edgeKey(v, order[(i + 1) % order.length])));

  NP.addProblem({
    id: 'hc',
    name: 'Hamiltonian Cycle',
    question: 'Is there a cycle that visits every vertex exactly once?',
    about: 'Click edges to add them to your cycle. Vertices touching more than two chosen edges turn red.',
    graph: true,
    presets: [
      graphPreset('Cube', CUBE, CUBE_POS),
      graphPreset('House', 'vertices: 1 2 3 4 5\nedges: 1-2 2-3 3-4 4-1 5-1 5-2', HOUSE_POS),
      graphPreset('Petersen graph (impossible)', PETERSEN, petersenPos),
      graphPreset('Bowtie (impossible)', 'vertices: 1 2 3 4 5\nedges: 1-2 2-3 3-1 3-4 4-5 5-3', [[-140, -60], [-140, 60], [0, 0], [140, -60], [140, 60]]),
    ],
    parse: (text) => NP.parseGraphText(text, {}),
    toText: (inst) => NP.graphToText(inst, false),
    stats: NP.graphStats,
    random: () => randomGraph(NP.randInt(6, 8), 0.45),
    emptySol: () => new Set(),
    click(inst, sol, el) {
      const m = el.match(/^e(\d+-\d+)$/);
      if (!m) return null;
      const out = new Set(sol);
      if (out.has(m[1])) out.delete(m[1]);
      else out.add(m[1]);
      return out;
    },
    check(inst, sol) {
      const { cycle, deg } = NP.tourCheck(inst.n, sol);
      const bad = new Set();
      deg.forEach((d, v) => { if (d > 2) bad.add('v' + v); });
      const ok = !!cycle;
      let msg = sol.size + ' edges chosen';
      if (ok) msg += ', a Hamiltonian cycle';
      else if (bad.size) msg += ', some vertices have more than 2';
      else if (sol.size === inst.n) msg += ', but they form more than one cycle';
      else msg += ' (a full cycle needs ' + inst.n + ')';
      return { ok, msg, bad };
    },
    solve(inst) {
      const c = S.hamiltonianCycle(inst.n, inst.edges);
      return c ? NP.cycleToEdgeSet(c) : null;
    },
    describe(inst, sol) {
      const { cycle } = NP.tourCheck(inst.n, sol);
      return cycle ? cycle.concat(cycle[0]).map((v) => inst.names[v]).join(' → ') : '';
    },
  });

  // ============================================================ TSP
  NP.addProblem({
    id: 'tsp',
    name: 'Traveling Salesman',
    question: 'Is there a round trip through every city with total distance at most B?',
    about: 'Every pair of cities has a distance. Click roads to build a round trip; the running total is shown below.',
    presets: [
      {
        name: '5 cities, B = 22',
        text: 'B = 22\ncities: A B C D E\n0 3 5 8 4\n3 0 4 7 6\n5 4 0 3 6\n8 7 3 0 5\n4 6 6 5 0',
        pos: [[-140, -40], [-40, -130], [90, -90], [130, 60], [-60, 110]],
      },
      {
        name: '4 cities, B = 10 (impossible)',
        text: 'B = 10\ncities: A B C D\n0 2 9 3\n2 0 4 8\n9 4 0 5\n3 8 5 0',
        pos: [[-120, -80], [120, -80], [120, 80], [-120, 80]],
      },
      {
        name: '6 cities, B = 21',
        text: 'B = 21\ncities: A B C D E F\n0 2 6 7 5 3\n2 0 3 6 7 6\n6 3 0 4 6 8\n7 6 4 0 3 6\n5 7 6 3 0 4\n3 6 8 6 4 0',
      },
    ],
    parse(text) {
      let B = null;
      let names = null;
      const rows = [];
      for (const raw of text.split('\n')) {
        const line = raw.replace(/#.*/, '').trim();
        if (!line) continue;
        let m = line.match(/^B\s*[=:]\s*(\d+)$/i);
        if (m) { B = +m[1]; continue; }
        m = line.match(/^cities\s*:\s*(.*)$/i);
        if (m) { names = m[1].split(/[\s,]+/).filter(Boolean); continue; }
        const nums = line.split(/[\s,]+/).filter(Boolean).map((x) => {
          if (!/^\d+$/.test(x)) throw new Error('Distances must be whole numbers ("' + x + '").');
          return +x;
        });
        rows.push(nums);
      }
      if (B === null) throw new Error('Add a line like "B = 20".');
      const n = rows.length;
      if (n < 3) throw new Error('Give a distance matrix with at least 3 cities.');
      rows.forEach((r, i) => { if (r.length !== n) throw new Error('Row ' + (i + 1) + ' should have ' + n + ' numbers.'); });
      for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (rows[i][j] !== rows[j][i]) throw new Error('Distances must be symmetric (row ' + (i + 1) + ', column ' + (j + 1) + ').');
      names = names && names.length === n ? names : Array.from({ length: n }, (_, i) => String.fromCharCode(65 + (i % 26)) + (i >= 26 ? Math.floor(i / 26) : ''));
      return { n, w: rows, B, names };
    },
    toText(inst) {
      const width = Math.max(...inst.w.flat().map((x) => String(x).length));
      return ['B = ' + inst.B, 'cities: ' + inst.names.join(' ')].concat(inst.w.map((r) => r.map((x) => String(x).padStart(width)).join(' '))).join('\n');
    },
    stats: (inst) => inst.n + ' cities, budget B = ' + inst.B,
    random() {
      const n = NP.randInt(4, 6);
      const pts = Array.from({ length: n }, () => [NP.randInt(0, 9), NP.randInt(0, 9)]);
      const w = pts.map((p) => pts.map((q) => (p === q ? 0 : Math.max(1, Math.round(Math.hypot(p[0] - q[0], p[1] - q[1]))))));
      const inst = { n, w, B: 0, names: Array.from({ length: n }, (_, i) => String.fromCharCode(65 + i)), pos: pts.map(([x, y]) => [x * 35, y * 35]) };
      const tour = S.tsp(n, w, 1e9);
      let cost = 0;
      tour.forEach((v, i) => (cost += w[v][tour[(i + 1) % n]]));
      inst.B = cost + NP.randInt(0, 2);
      return inst;
    },
    emptySol: () => new Set(),
    click(inst, sol, el) {
      const m = el.match(/^e(\d+-\d+)$/);
      if (!m) return null;
      const out = new Set(sol);
      if (out.has(m[1])) out.delete(m[1]);
      else out.add(m[1]);
      return out;
    },
    cost(inst, sol) {
      let c = 0;
      for (const k of sol) { const [a, b] = k.split('-').map(Number); c += inst.w[a][b]; }
      return c;
    },
    check(inst, sol) {
      const { cycle, deg } = NP.tourCheck(inst.n, sol);
      const bad = new Set();
      deg.forEach((d, v) => { if (d > 2) bad.add('v' + v); });
      const cost = this.cost(inst, sol);
      const ok = !!cycle && cost <= inst.B;
      let msg = sol.size + ' roads, total ' + cost + ' (budget ' + inst.B + ')';
      if (cycle && cost > inst.B) msg += ', a round trip but over budget';
      else if (!cycle && sol.size === inst.n && !bad.size) msg += ', but not one single round trip';
      return { ok, msg, bad };
    },
    solve(inst) {
      const t = S.tsp(inst.n, inst.w, inst.B);
      return t ? NP.cycleToEdgeSet(t) : null;
    },
    describe(inst, sol) {
      const { cycle } = NP.tourCheck(inst.n, sol);
      return cycle ? cycle.concat(cycle[0]).map((v) => inst.names[v]).join(' → ') + ' (total ' + this.cost(inst, sol) + ')' : '';
    },
  });

  // ============================================================ Subset sum
  NP.addProblem({
    id: 'subsetsum',
    name: 'Subset Sum',
    question: 'Can you pick some of the numbers so that they add up to exactly the target?',
    about: 'Click numbers to pick them. The bar shows your running total against the target.',
    presets: [
      { name: '6 numbers, target 9', text: 'target = 9\n3 34 4 12 5 2' },
      { name: '7 numbers, target 50', text: 'target = 50\n15 22 14 26 32 9 16' },
      { name: 'Even numbers, target 15 (impossible)', text: 'target = 15\n2 4 6 8 10' },
    ],
    parse(text) {
      let target = null;
      const nums = [];
      const labels = [];
      for (const raw of text.split('\n')) {
        const line = raw.replace(/#.*/, '').trim();
        if (!line) continue;
        const m = line.match(/^(?:target|t)\s*[=:]\s*(\d+)$/i);
        if (m) { target = BigInt(m[1]); continue; }
        for (const tok of line.split(/[\s,]+/).filter(Boolean)) {
          const t = tok.match(/^(?:([^:\s]+):)?(\d+)$/);
          if (!t) throw new Error('Can\'t read "' + tok + '". Use whole numbers, optionally labelled like a:12.');
          nums.push(BigInt(t[2]));
          labels.push(t[1] || null);
        }
      }
      if (target === null) throw new Error('Add a line like "target = 9".');
      if (!nums.length) throw new Error('List some numbers.');
      return { nums, target, labels: labels.some(Boolean) ? labels.map((l, i) => l || 'n' + (i + 1)) : undefined };
    },
    toText(inst) {
      const items = inst.nums.map((n, i) => (inst.labels ? inst.labels[i] + ':' : '') + n.toString());
      const lines = ['target = ' + inst.target.toString()];
      const per = inst.labels ? 4 : 10;
      for (let i = 0; i < items.length; i += per) lines.push(items.slice(i, i + per).join(' '));
      return lines.join('\n');
    },
    stats: (inst) => inst.nums.length + ' numbers, target ' + inst.target.toString(),
    random() {
      const k = NP.randInt(5, 7);
      const nums = Array.from({ length: k }, () => BigInt(NP.randInt(2, 30)));
      const pick = nums.filter(() => NP.rand() < 0.4);
      const target = pick.reduce((a, b) => a + b, 0n) || nums[0];
      return { nums, target };
    },
    emptySol: (inst) => new Array(inst.nums.length).fill(false),
    click(inst, sol, el) {
      const m = el.match(/^n(\d+)(?:\.d\d+)?$/);
      if (!m) return null;
      const out = sol.slice();
      out[+m[1]] = !out[+m[1]];
      return out;
    },
    sum: (inst, sol) => inst.nums.reduce((acc, x, i) => (sol[i] ? acc + x : acc), 0n),
    check(inst, sol) {
      const s = this.sum(inst, sol);
      const ok = s === inst.target;
      const diff = s - inst.target;
      let msg = 'Sum ' + s.toString() + ' (target ' + inst.target.toString() + ')';
      if (!ok && sol.some(Boolean)) msg += diff > 0n ? ', too big' : ', too small';
      return { ok, msg, bad: new Set() };
    },
    solve(inst) {
      const s = S.subsetSum(inst.nums, inst.target);
      if (!s) return null;
      const sol = new Array(inst.nums.length).fill(false);
      s.forEach((i) => (sol[i] = true));
      return sol;
    },
    describe: (inst, sol) => inst.nums.map((x, i) => (sol[i] ? (inst.labels ? inst.labels[i] + '=' : '') + x.toString() : null)).filter(Boolean).join(' + '),
  });
})((globalThis.NP = globalThis.NP || {}));
