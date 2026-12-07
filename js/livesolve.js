// Watchable solving: for each problem, a generator that runs the same search as solve() but
// pauses regularly, plus watch.view(), which turns the attempt in progress into a solution the
// page can draw. The page runs it in slices and repaints the current attempt every half second.
(function (NP) {
  'use strict';
  const S = NP.solvers, P = NP.problems;
  const boolsFrom = (n, idx) => { const b = new Array(n).fill(false); (idx || []).forEach((i) => (b[i] = true)); return b; };
  const pathEdges = (path, skip) => {
    const out = new Set();
    for (let i = 1; i < (path || []).length; i++) if (path[i] !== skip && path[i - 1] !== skip) out.add(NP.edgeKey(path[i - 1], path[i]));
    return out;
  };
  const set = (pid, live) => { if (P[pid]) P[pid].live = live; };

  const satLive = function* (inst, watch) {
    watch.view = () => watch.peek && watch.peek() || inst.varNames.map(() => null);
    const a = yield* S.satLive(inst.numVars, inst.clauses, null, watch.limit, watch);
    return a ? a.slice() : null;
  };
  set('sat', satLive);
  set('cnf', satLive);

  set('circuit', function* (inst, watch) {
    const { groups, out } = NP.circuitTseitin(inst);
    const ni = inst.inputs.length;
    watch.view = () => (watch.peek && watch.peek() ? watch.peek().slice(0, ni) : new Array(ni).fill(null));
    const a = yield* S.satLive(ni + inst.gates.length, groups.flat().concat([out]), null, watch.limit, watch);
    return a ? a.slice(0, ni) : null;
  });

  set('is', function* (inst, watch) {
    watch.view = () => boolsFrom(inst.n, watch.peek && watch.peek());
    const s = yield* S.maxIndependentSetLive(inst.n, inst.edges, watch.limit, watch, inst.k);
    return s.length >= inst.k ? boolsFrom(inst.n, s) : null;
  });
  set('vc', function* (inst, watch) {
    // a cover is what is left after removing an independent set
    watch.view = () => boolsFrom(inst.n, watch.peek && watch.peek()).map((x) => !x);
    const s = yield* S.maxIndependentSetLive(inst.n, inst.edges, watch.limit, watch, inst.n - inst.k);
    const sol = boolsFrom(inst.n, s).map((x) => !x);
    return sol.filter(Boolean).length <= inst.k ? sol : null;
  });
  set('clique', function* (inst, watch) {
    watch.view = () => boolsFrom(inst.n, watch.peek && watch.peek());
    const s = yield* S.maxIndependentSetLive(inst.n, NP.complementEdges(inst.n, inst.edges), watch.limit, watch, inst.k);
    return s.length >= inst.k ? boolsFrom(inst.n, s) : null;
  });
  set('color', function* (inst, watch) {
    watch.view = () => (watch.peek ? watch.peek() : new Array(inst.n).fill(-1));
    return yield* S.threeColorLive(inst.n, inst.edges, inst.fixedColors, watch.limit, watch);
  });
  set('hc', function* (inst, watch) {
    watch.view = () => pathEdges(watch.peek && watch.peek());
    const c = yield* S.hamiltonianCycleLive(inst.n, inst.edges, watch.limit, watch);
    return c ? NP.cycleToEdgeSet(c) : null;
  });
  set('tsp', function* (inst, watch) {
    watch.view = () => pathEdges(watch.peek && watch.peek());
    const t = yield* S.tspLive(inst.n, inst.w, inst.B, watch.limit, watch);
    return t ? NP.cycleToEdgeSet(t) : null;
  });
  set('subsetsum', function* (inst, watch) {
    watch.view = () => boolsFrom(inst.nums.length, watch.peek && watch.peek());
    const s = yield* S.subsetSumLive(inst.nums, inst.target, watch.limit, watch);
    return s ? boolsFrom(inst.nums.length, s) : null;
  });
  set('partition', function* (inst, watch) {
    watch.view = () => boolsFrom(inst.nums.length, watch.peek && watch.peek());
    const total = inst.nums.reduce((a, b) => a + b, 0n);
    if (total % 2n) return null;
    const s = yield* S.subsetSumLive(inst.nums, total / 2n, watch.limit, watch);
    return s ? boolsFrom(inst.nums.length, s) : null;
  });
  const coverLive = (exact, setsOf, kOf) => function* (inst, watch) {
    const sets = setsOf(inst);
    watch.view = () => boolsFrom(sets.length, watch.peek && watch.peek());
    return yield* S.coverLive(inst.elems.length, sets, kOf(inst), exact, watch.limit, watch);
  };
  set('setcover', coverLive(false, (inst) => inst.sets, (inst) => inst.k));
  set('exactcover', coverLive(true, (inst) => inst.sets, () => Infinity));
  set('domset', function* (inst, watch) {
    const adj = NP.adjacency(inst.n, inst.edges);
    const sets = Array.from({ length: inst.n }, (_, v) => ({ items: [v, ...adj[v]] }));
    watch.view = () => boolsFrom(inst.n, watch.peek && watch.peek());
    return yield* S.coverLive(inst.n, sets, inst.k, false, watch.limit, watch);
  });
  set('hampath', function* (inst, watch) {
    if (inst.n === 1) return new Set();
    watch.view = () => pathEdges(watch.peek && watch.peek(), inst.n);
    const edges = inst.edges.concat(Array.from({ length: inst.n }, (_, v) => [v, inst.n]));
    const c = yield* S.hamiltonianCycleLive(inst.n + 1, edges, watch.limit, watch);
    if (!c) return null;
    const i = c.indexOf(inst.n);
    return pathEdges(c.slice(i + 1).concat(c.slice(0, i)));
  });
  set('longestpath', function* (inst, watch) {
    watch.view = () => pathEdges(watch.peek && watch.peek());
    const p = yield* S.longestPathLive(inst.n, inst.edges, inst.k, watch.limit, watch);
    return p.length - 1 >= inst.k && p.length > 1 ? pathEdges(p) : inst.k <= 0 ? new Set() : null;
  });
  set('dhc', function* (inst, watch) {
    const arcs = (path) => { const o = new Set(); for (let i = 1; i < (path || []).length; i++) o.add(path[i - 1] + '>' + path[i]); return o; };
    watch.view = () => arcs(watch.peek && watch.peek());
    const c = yield* S.dirHamCycleLive(inst.n, inst.arcs, watch.limit, watch);
    return c ? new Set(c.map((v, i) => v + '>' + c[(i + 1) % c.length])) : null;
  });
  set('minesweeper', function* (inst, watch) {
    const n = inst.hidden.length;
    const show = (val) => ({ user: new Int8Array(n).fill(-1), val: Int8Array.from(val), auto: new Uint8Array(n).fill(1), contradiction: false });
    if (inst.formula) {
      // solve through the formula the board was built from
      const f = inst.formula;
      watch.view = () => P.minesweeper.emptySol(inst);
      const a = yield* S.satLive(f.numVars, f.clauses, null, watch.limit, watch);
      return a ? NP.reductionById('sat-minesweeper').forward(f, a, { inst }) : null;
    }
    watch.view = () => show(watch.peek ? watch.peek() : new Int8Array(n).fill(-1));
    const a = yield* S.minesweeperLive(n, inst.cons, null, watch.limit, 0, watch);
    if (!a) return null;
    return { user: Int8Array.from(a), val: Int8Array.from(a), auto: new Uint8Array(n), contradiction: false };
  });
  // knapsack, bin packing and sudoku define their own live() next to their solve()
})((globalThis.NP = globalThis.NP || {}));
