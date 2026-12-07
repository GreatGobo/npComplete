// Ways out for the problems that had none: TSP, Knapsack, Bin Packing, Set Cover, Longest Path
// and Minesweeper all turn into SAT. Sums and counts ("total weight at most W") are written with
// Sinz's sequential counter, one counter input per unit of weight, so formulas grow with the numbers.
(function (NP) {
  'use strict';
  const MAX_UNITS = 300000; // counter size (inputs × bound) before we refuse

  // a small formula builder: named variables, clauses, and groups of clauses for the mapping
  function Builder() {
    const names = [], clauses = [], taken = new Set();
    const b = {
      names, clauses,
      v(name) {
        let n = String(name).replace(/\W+/g, '_');
        while (taken.has(n)) n += '_';
        taken.add(n); names.push(n);
        return names.length;
      },
      add(c) { clauses.push(c); return clauses.length - 1; },
      exactlyOne(lits) {
        const ids = [b.add(lits.slice())];
        for (let i = 0; i < lits.length; i++) for (let j = i + 1; j < lits.length; j++) ids.push(b.add([-lits[i], -lits[j]]));
        return ids;
      },
      atMostOne(lits) {
        const ids = [];
        for (let i = 0; i < lits.length; i++) for (let j = i + 1; j < lits.length; j++) ids.push(b.add([-lits[i], -lits[j]]));
        return ids;
      },
      // at most k of the literals (with repeats) are true; returns {ids, counter}
      atMost(lits, k, label) {
        if (lits.length * Math.max(1, k) > MAX_UNITS) throw new Error('The numbers are too big to write this as a formula here (' + lits.length + ' units, bound ' + k + ').');
        if (k < 0) { const z = b.v('impossible'); return { ids: [b.add([z]), b.add([-z])], counter: null }; }
        const first = names.length + 1;
        const cnt = NP.atMostK(lits, k, first);
        for (let i = 0; i < cnt.s.length; i++) for (let j = 0; j < cnt.s[i].length; j++) b.v(label + (i + 1) + '_' + (j + 1));
        const ids = cnt.clauses.map((c) => b.add(c));
        return { ids, counter: { lits, s: cnt.s } };
      },
      contradiction() { const z = b.v('impossible'); return [b.add([z]), b.add([-z])]; },
      inst() { return { numVars: names.length, clauses, varNames: names.slice() }; },
    };
    return b;
  }
  // set counter variables to the values the inputs force
  function fillCounter(counter, out) {
    if (!counter) return;
    let count = 0;
    counter.lits.forEach((l, i) => {
      const v = out[Math.abs(l) - 1];
      if (l > 0 ? v : !v) count++;
      if (i < counter.s.length) counter.s[i].forEach((x, j) => (out[x - 1] = count >= j + 1));
    });
  }
  const units = (lit, w) => { const n = Number(w); if (n > MAX_UNITS) throw new Error('The numbers are too big to write this as a formula here.'); return new Array(n).fill(lit); };
  const ids = (list) => list.map((q) => 'c' + q);

  // ============================================================ TSP → SAT
  NP.addReduction({
    id: 'tsp-cnf',
    from: 'tsp',
    to: 'cnf',
    name: 'Traveling Salesman → SAT',
    explain:
      '<p><b>Construction.</b> A variable c<sub>p</sub> for "city c is visited p-th": every position holds exactly one city and every city gets exactly one position. ' +
      'A variable per road says "this road is used", and is forced true when its two cities are visited one after the other. ' +
      'Finally a counter adds up the lengths of the used roads (each road counts as many times as its length) and forbids going over B.</p>' +
      '<p><b>Why it works.</b> The positions describe a round trip, the road variables mark its roads, and the counter checks the budget. The counter is why the formula is big: it grows with the distances.</p>',
    apply(t) {
      const n = t.n, b = Builder(), map = [];
      const x = t.names.map((nm) => Array.from({ length: n }, (_, p) => b.v(nm + '_' + (p + 1))));
      const e = {};
      for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) e[u + '-' + v] = b.v('road_' + t.names[u] + t.names[v]);
      const posIds = [], cityIds = t.names.map(() => []);
      for (let p = 0; p < n; p++) posIds.push(...b.exactlyOne(x.map((row) => row[p])));
      for (let v = 0; v < n; v++) cityIds[v].push(...b.exactlyOne(x[v]));
      const roadIds = {};
      for (let p = 0; p < n; p++) {
        const q = (p + 1) % n;
        for (let u = 0; u < n; u++) for (let v = 0; v < n; v++) {
          if (u === v) continue;
          const k = Math.min(u, v) + '-' + Math.max(u, v);
          (roadIds[k] = roadIds[k] || []).push(b.add([-x[u][p], -x[v][q], e[k]]));
        }
      }
      const lits = [];
      for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) lits.push(...units(e[u + '-' + v], t.w[u][v]));
      const cnt = b.atMost(lits, t.B, 'len');
      t.names.forEach((nm, v) => map.push({ src: ['v' + v], tgt: x[v].map((q) => 'x' + (q - 1)).concat(ids(cityIds[v])), note: 'City ' + nm + ' gets one variable per position in the trip; exactly one of them is true.' }));
      for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) {
        const k = u + '-' + v;
        map.push({ src: ['e' + k], tgt: ['x' + (e[k] - 1)].concat(ids(roadIds[k])), note: 'The road ' + t.names[u] + '–' + t.names[v] + ' (length ' + t.w[u][v] + ') gets a variable that is forced on when its cities are neighbours in the trip, and counts ' + t.w[u][v] + ' times in the budget counter.' });
      }
      map.push({ src: [], tgt: ids(cnt.ids), note: 'The budget counter: ' + lits.length + ' units of road length, at most ' + t.B + ' of them may be used.' });
      return { inst: b.inst(), map, x, e, counter: cnt.counter };
    },
    forward(t, sol, R) {
      const { cycle } = NP.tourCheck(t.n, sol);
      const out = new Array(R.inst.numVars).fill(false);
      cycle.forEach((v, p) => (out[R.x[v][p] - 1] = true));
      cycle.forEach((v, p) => { const w = cycle[(p + 1) % t.n]; out[R.e[Math.min(v, w) + '-' + Math.max(v, w)] - 1] = true; });
      fillCounter(R.counter, out);
      return out;
    },
    back(t, R, a) {
      const order = [];
      for (let p = 0; p < t.n; p++) order.push(R.x.findIndex((row) => a[row[p] - 1]));
      return NP.cycleToEdgeSet(order);
    },
  });

  // ============================================================ Knapsack → SAT
  NP.addReduction({
    id: 'knapsack-cnf',
    from: 'knapsack',
    to: 'cnf',
    name: 'Knapsack → SAT',
    explain:
      '<p><b>Construction.</b> One variable per item (true = packed). One counter adds up the weight of the packed items (each item counts as many times as its weight) and forbids going over the limit. ' +
      'A second counter adds up the value of the items left behind and forbids it going over (total value − goal), which is the same as "packed value at least the goal".</p>' +
      '<p><b>Why it works.</b> The two counters are exactly the two conditions of the knapsack question. They grow with the numbers, so even small knapsacks make long formulas.</p>',
    apply(k) {
      const b = Builder(), map = [];
      const names = k.labels || k.w.map((_, i) => 'item' + (i + 1));
      const x = names.map((nm) => b.v(nm));
      const wl = [], vl = [];
      k.w.forEach((w, i) => wl.push(...units(x[i], w)));
      const totalV = k.v.reduce((a, c) => a + c, 0n);
      k.v.forEach((v, i) => vl.push(...units(-x[i], v)));
      const cw = b.atMost(wl, Number(k.cap), 'w');
      const cv = b.atMost(vl, Number(totalV - k.goal), 'v');
      names.forEach((nm, i) => map.push({ src: ['n' + i], tgt: ['x' + i], note: 'Item ' + nm + ' becomes a variable; it counts ' + k.w[i] + ' times in the weight counter and ' + k.v[i] + ' times (when left out) in the value counter.' }));
      map.push({ src: ['t'], tgt: ids(cw.ids).concat(ids(cv.ids)), note: 'The weight limit ' + k.cap + ' and the goal ' + k.goal + ' become two counters.' });
      return { inst: b.inst(), map, counters: [cw.counter, cv.counter] };
    },
    forward(k, sol, R) {
      const out = new Array(R.inst.numVars).fill(false);
      sol.forEach((s, i) => (out[i] = !!s));
      R.counters.forEach((c) => fillCounter(c, out));
      return out;
    },
    back: (k, R, a) => k.w.map((_, i) => !!a[i]),
  });

  // ============================================================ Bin Packing → SAT
  NP.addReduction({
    id: 'binpacking-cnf',
    from: 'binpacking',
    to: 'cnf',
    name: 'Bin Packing → SAT',
    explain:
      '<p><b>Construction.</b> A variable for every (item, bin) pair. Each item goes in exactly one bin. ' +
      'For each bin, a counter adds up the sizes of the items in it (each item counts as many times as its size) and forbids going over the capacity.</p>' +
      '<p><b>Why it works.</b> The "exactly one bin" clauses make it a packing and the counters make it fit.</p>',
    apply(bp) {
      const b = Builder(), map = [];
      const names = bp.labels || bp.sizes.map((_, i) => 'item' + (i + 1));
      const x = names.map((nm) => Array.from({ length: bp.bins }, (_, k) => b.v(nm + '_bin' + (k + 1))));
      const itemIds = x.map((row) => b.exactlyOne(row));
      const counters = [];
      for (let k = 0; k < bp.bins; k++) {
        const lits = [];
        bp.sizes.forEach((s, i) => lits.push(...units(x[i][k], s)));
        const c = b.atMost(lits, Number(bp.cap), 'b' + (k + 1) + '_');
        counters.push(c.counter);
        map.push({ src: ['b' + k], tgt: ids(c.ids).concat(x.map((row) => 'x' + (row[k] - 1))), note: 'Bin ' + (k + 1) + ' gets a counter that keeps its contents at most ' + bp.cap + '.' });
      }
      names.forEach((nm, i) => map.push({ src: ['n' + i], tgt: x[i].map((q) => 'x' + (q - 1)).concat(ids(itemIds[i])), note: 'Item ' + nm + ' gets one variable per bin; exactly one is true.' }));
      return { inst: b.inst(), map, x, counters };
    },
    forward(bp, sol, R) {
      const out = new Array(R.inst.numVars).fill(false);
      sol.forEach((k, i) => (out[R.x[i][k] - 1] = true));
      R.counters.forEach((c) => fillCounter(c, out));
      return out;
    },
    back: (bp, R, a) => R.x.map((row) => row.findIndex((q) => a[q - 1])),
  });

  // ============================================================ Set Cover → SAT
  NP.addReduction({
    id: 'setcover-cnf',
    from: 'setcover',
    to: 'cnf',
    name: 'Set Cover → SAT',
    explain:
      '<p><b>Construction.</b> One variable per set (true = picked). Each element gives a clause listing the sets that contain it. A counter allows at most k picked sets.</p>' +
      '<p><b>Why it works.</b> The clauses say "everything is covered", the counter says "with at most k sets".</p>',
    apply(sc) {
      const b = Builder(), map = [];
      const x = sc.sets.map((s) => b.v(s.name));
      sc.elems.forEach((el, j) => {
        const lits = sc.sets.map((s, i) => (s.items.includes(j) ? x[i] : 0)).filter(Boolean);
        const cl = lits.length ? [b.add(lits)] : b.contradiction();
        map.push({ src: ['u' + j], tgt: ids(cl), note: 'Element ' + el + ' must be in a picked set: one clause listing the sets that contain it.' });
      });
      const c = b.atMost(x, sc.k, 'count');
      sc.sets.forEach((s, i) => map.push({ src: ['s' + i], tgt: ['x' + i], note: 'Set ' + s.name + ' becomes a variable.' }));
      map.push({ src: [], tgt: ids(c.ids), note: 'A counter allows at most ' + sc.k + ' sets.' });
      return { inst: b.inst(), map, counter: c.counter };
    },
    forward(sc, sol, R) {
      const out = new Array(R.inst.numVars).fill(false);
      sol.forEach((s, i) => (out[i] = !!s));
      fillCounter(R.counter, out);
      return out;
    },
    back: (sc, R, a) => sc.sets.map((_, i) => !!a[i]),
  });

  // ============================================================ Longest Path → SAT
  NP.addReduction({
    id: 'longestpath-cnf',
    from: 'longestpath',
    to: 'cnf',
    name: 'Longest Path → SAT',
    explain:
      '<p><b>Construction.</b> The path has k + 1 slots. A variable v<sub>p</sub> says "vertex v sits in slot p". Every slot holds exactly one vertex, no vertex sits in two slots, ' +
      'and two vertices that are not joined by an edge may not sit in neighbouring slots.</p>' +
      '<p><b>Why it works.</b> Filling the slots this way is the same as walking k edges without repeating a vertex.</p>',
    apply(g) {
      const b = Builder(), map = [];
      const P = Math.max(1, g.k + 1);
      if (P > g.n) {
        const c = b.contradiction();
        map.push({ src: [], tgt: ids(c), note: 'A path with ' + g.k + ' edges needs ' + P + ' vertices, but the graph has only ' + g.n + '.' });
        return { inst: b.inst(), map, x: null, P };
      }
      const adj = NP.adjacency(g.n, g.edges);
      const x = g.names.map((nm) => Array.from({ length: P }, (_, p) => b.v(nm + '_' + (p + 1))));
      for (let p = 0; p < P; p++) b.exactlyOne(x.map((row) => row[p]));
      const vIds = x.map((row) => b.atMostOne(row));
      const eIds = [];
      for (let p = 0; p + 1 < P; p++) for (let u = 0; u < g.n; u++) for (let v = 0; v < g.n; v++) if (u !== v && !adj[u].has(v)) eIds.push(b.add([-x[u][p], -x[v][p + 1]]));
      g.names.forEach((nm, v) => map.push({ src: ['v' + v], tgt: x[v].map((q) => 'x' + (q - 1)).concat(ids(vIds[v])), note: 'Vertex ' + nm + ' gets one variable per slot of the path, and may use at most one slot.' }));
      map.push({ src: [], tgt: ids(eIds), note: 'Clauses that keep non-neighbours out of neighbouring slots.' });
      return { inst: b.inst(), map, x, P };
    },
    forward(g, sol, R) {
      const out = new Array(R.inst.numVars).fill(false);
      const { path } = NP.pathCheck(g.n, sol);
      path.slice(0, R.P).forEach((v, p) => (out[R.x[v][p] - 1] = true));
      return out;
    },
    back(g, R, a) {
      const order = [];
      for (let p = 0; p < R.P; p++) order.push(R.x.findIndex((row) => a[row[p] - 1]));
      return new Set(order.slice(1).map((v, i) => NP.edgeKey(order[i], v)));
    },
  });

  // ============================================================ Minesweeper → SAT
  function subsets(arr, size) {
    const out = [];
    const rec = (start, cur) => {
      if (cur.length === size) { out.push(cur.slice()); return; }
      for (let i = start; i < arr.length; i++) { cur.push(arr[i]); rec(i + 1, cur); cur.pop(); }
    };
    rec(0, []);
    return out;
  }
  NP.addReduction({
    id: 'minesweeper-cnf',
    from: 'minesweeper',
    to: 'cnf',
    name: 'Minesweeper → SAT',
    explain:
      '<p><b>Construction.</b> One variable per hidden square (true = mine). A number c that sees m hidden squares says "exactly c of them": ' +
      'every group of c + 1 of them has a square without a mine, and every group of m − c + 1 has a mine.</p>' +
      '<p><b>Why it works.</b> Those two kinds of clauses say "at most c" and "at least c". Together they are the number\'s rule, so the formula is satisfiable exactly when the board is consistent.</p>',
    apply(ms) {
      if (ms.hidden.length > 20000) throw new Error('This board is too big to write as a formula here (' + ms.hidden.length + ' hidden squares).');
      const b = Builder(), map = [];
      const x = ms.hidden.map((cell) => b.v('r' + (Math.floor(cell / ms.cols) + 1) + 'c' + ((cell % ms.cols) + 1)));
      for (const con of ms.cons) {
        const lits = con.cells.map((h) => x[h]), c = con.count, m = lits.length;
        let cl = [];
        if (c > m) cl = b.contradiction();
        else {
          for (const g of subsets(lits, c + 1)) cl.push(b.add(g.map((l) => -l)));
          if (c > 0) for (const g of subsets(lits, m - c + 1)) cl.push(b.add(g));
        }
        if (cl.length) map.push({ src: ['k' + con.cell], tgt: ids(cl).concat(con.cells.map((h) => 'x' + h)), note: 'This ' + c + ' sees ' + m + ' hidden square' + (m === 1 ? '' : 's') + ': ' + cl.length + ' clause' + (cl.length === 1 ? '' : 's') + ' say "exactly ' + c + ' of them".' });
      }
      ms.hidden.forEach((_, h) => map.push({ src: ['h' + h], tgt: ['x' + h], note: 'Each hidden square becomes a variable: true means a mine.' }));
      return { inst: b.inst(), map };
    },
    forward(ms, sol, R) {
      const out = new Array(R.inst.numVars).fill(false);
      for (let h = 0; h < ms.hidden.length; h++) out[h] = sol.val[h] === 1;
      return out;
    },
    back(ms, R, a) {
      const val = Int8Array.from(ms.hidden, (_, h) => (a[h] ? 1 : 0));
      return { user: Int8Array.from(val), val, auto: new Uint8Array(val.length), contradiction: false };
    },
  });
})((globalThis.NP = globalThis.NP || {}));
