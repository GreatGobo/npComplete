// More ways into SAT, so more problems can be carried all the way to Minesweeper:
// Vertex Cover → 3-SAT (with a counting circuit for "at most k") and Exact Cover → SAT.
(function (NP) {
  'use strict';
  const wordNames = (names, prefix) => {
    const seen = new Set();
    return names.map((raw) => {
      let n = prefix + String(raw).replace(/\W+/g, '_');
      while (seen.has(n)) n += '_';
      seen.add(n);
      return n;
    });
  };

  // Sinz's sequential counter: s(i,j) = "at least j of x1..xi are true", for at most k of x true.
  // Returns clauses over variables numbered from 1 (x's first, then counters) and the counter layout.
  function atMostK(xs, k, nextVar) {
    const n = xs.length, clauses = [], s = [];
    if (k >= n) return { clauses, s, next: nextVar };
    if (k === 0) { xs.forEach((x) => clauses.push([-x])); return { clauses, s, next: nextVar }; }
    for (let i = 0; i < n - 1; i++) { s.push([]); for (let j = 0; j < k; j++) s[i].push(nextVar++); }
    clauses.push([-xs[0], s[0][0]]);
    for (let j = 1; j < k; j++) clauses.push([-s[0][j]]);
    for (let i = 1; i < n - 1; i++) {
      clauses.push([-xs[i], s[i][0]], [-s[i - 1][0], s[i][0]]);
      for (let j = 1; j < k; j++) clauses.push([-xs[i], -s[i - 1][j - 1], s[i][j]], [-s[i - 1][j], s[i][j]]);
      clauses.push([-xs[i], -s[i - 1][k - 1]]);
    }
    clauses.push([-xs[n - 1], -s[n - 2][k - 1]]);
    return { clauses, s, next: nextVar };
  }
  NP.atMostK = atMostK;

  NP.addReduction({
    id: 'vc-sat',
    from: 'vc',
    to: 'sat',
    name: 'Vertex Cover → 3-SAT',
    explain:
      '<p><b>Construction.</b> One variable per vertex (true = in the cover). Each edge gives a clause (a ∨ b): one of its ends is chosen. ' +
      '"At most k chosen" is built from counter variables s<sub>i,j</sub> meaning "at least j of the first i vertices are chosen", with small clauses that keep the count honest and forbid reaching k + 1.</p>' +
      '<p><b>Why it works.</b> The edge clauses say "cover", the counter says "small enough". The counter values are forced by the choice of vertices, so the formula is satisfiable exactly when a small enough cover exists. ' +
      'The counter is what makes the formula, and anything built from it, big.</p>',
    apply(g) {
      const n = g.n, k = Math.max(0, g.k);
      const xs = Array.from({ length: n }, (_, v) => v + 1);
      const clauses = [], map = [];
      g.edges.forEach(([a, b]) => clauses.push([a + 1, b + 1]));
      const cnt = atMostK(xs, k, n + 1);
      const first = clauses.length;
      cnt.clauses.forEach((c) => clauses.push(c));
      const varNames = wordNames(g.names, 'v');
      cnt.s.forEach((row, i) => row.forEach((_, j) => varNames.push('s' + (i + 1) + '_' + (j + 1))));
      if (!clauses.length) { varNames.push('ok'); clauses.push([varNames.length]); }
      const inst = { numVars: varNames.length, clauses, varNames };
      g.names.forEach((nm, v) => map.push({ src: ['v' + v], tgt: ['x' + v], note: 'Vertex ' + nm + ' becomes the variable ' + varNames[v] + ' (true = in the cover).' }));
      g.edges.forEach(([a, b], j) => map.push({ src: [NP.edgeId(a, b)], tgt: ['c' + j], note: 'Edge ' + g.names[a] + '-' + g.names[b] + ' becomes the clause (' + varNames[a] + ' ∨ ' + varNames[b] + ').' }));
      const counterIds = [];
      for (let q = first; q < clauses.length; q++) counterIds.push('c' + q);
      cnt.s.flat().forEach((v) => counterIds.push('x' + (v - 1)));
      if (counterIds.length) map.push({ src: [], tgt: counterIds, note: 'The counter: ' + cnt.s.flat().length + ' extra variables and ' + cnt.clauses.length + ' clauses that allow at most ' + k + ' vertices to be chosen.' });
      return { inst, map, s: cnt.s };
    },
    forward(g, sol, R) {
      const out = new Array(R.inst.numVars).fill(false);
      let count = 0;
      for (let v = 0; v < g.n; v++) {
        out[v] = !!sol[v];
        if (sol[v]) count++;
        if (v < R.s.length) R.s[v].forEach((x, j) => (out[x - 1] = count >= j + 1));
      }
      return out;
    },
    back: (g, R, sol) => Array.from({ length: g.n }, (_, v) => !!sol[v]),
  });

  NP.addReduction({
    id: 'exactcover-cnf',
    from: 'exactcover',
    to: 'cnf',
    name: 'Exact Cover → SAT',
    explain:
      '<p><b>Construction.</b> One variable per set (true = picked). Each element gives one clause "some set containing it is picked", ' +
      'and each pair of sets that share an element gives a clause "not both".</p>' +
      '<p><b>Why it works.</b> Together the clauses say every element is covered at least once and at most once.</p>',
    apply(ec) {
      const varNames = wordNames(ec.sets.map((s) => s.name), 'S');
      const clauses = [], map = [];
      const byElem = ec.elems.map(() => []);
      ec.sets.forEach((s, i) => s.items.forEach((j) => byElem[j].push(i)));
      let extra = null;
      byElem.forEach((list, j) => {
        if (list.length) clauses.push(list.map((i) => i + 1));
        else {
          if (extra === null) { varNames.push('none'); extra = varNames.length; clauses.push([extra]); }
          clauses.push([-extra]);
        }
        map.push({ src: ['u' + j], tgt: ['c' + (clauses.length - 1)], note: 'Element ' + ec.elems[j] + (list.length ? ' must be in some picked set: one clause listing the ' + list.length + ' sets that contain it.' : ' is in no set at all, so the formula gets a contradiction.') });
      });
      const pairs = new Set();
      byElem.forEach((list) => list.forEach((a, x) => list.slice(x + 1).forEach((b) => {
        const key = Math.min(a, b) + ',' + Math.max(a, b);
        if (pairs.has(key)) return;
        pairs.add(key);
        clauses.push([-(Math.min(a, b) + 1), -(Math.max(a, b) + 1)]);
      })));
      ec.sets.forEach((s, i) => map.push({ src: ['s' + i], tgt: ['x' + i], note: 'Set ' + s.name + ' becomes the variable ' + varNames[i] + ' (true = picked).' }));
      return { inst: { numVars: varNames.length, clauses, varNames }, map };
    },
    forward: (ec, sol, R) => Array.from({ length: R.inst.numVars }, (_, i) => (i < ec.sets.length ? !!sol[i] : false)),
    back: (ec, R, sol) => ec.sets.map((_, i) => !!sol[i]),
  });
})((globalThis.NP = globalThis.NP || {}));
