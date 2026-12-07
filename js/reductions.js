// Polynomial-time reductions. Each one builds the target instance, a list of "mapping groups"
// (which source elements correspond to which target elements), and two solution translators:
//   forward(src, srcSol, R) : a solution of the source  -> a solution of the target
//   back(src, R, tgtSol)    : a solution of the target  -> a solution of the source
(function (NP) {
  'use strict';
  const P = NP.problems;
  const lit = (f, l) => (l < 0 ? '¬' : '') + f.varNames[Math.abs(l) - 1];
  const vId = (i) => 'v' + i;
  const eId = NP.edgeId;

  // ------------------------------------------------------------ helpers for 3-SAT sources
  function occurrences(f) {
    const occ = [];
    f.clauses.forEach((c, j) => c.forEach((l, p) => occ.push({ j, p, lit: l })));
    return occ;
  }
  function clusterLayout(f, occ, spread) {
    const m = f.clauses.length;
    const R = Math.max(spread || 150, m * 52);
    const pos = [];
    occ.forEach((o) => {
      const size = f.clauses[o.j].length;
      const ang = -Math.PI / 2 + (2 * Math.PI * o.j) / m;
      const cx = R * Math.cos(ang), cy = R * Math.sin(ang);
      if (size === 1) { pos.push([cx, cy]); return; }
      const a = ang + Math.PI + (2 * Math.PI * (o.p + 0.5)) / size;
      const r = size === 2 ? 34 : 44;
      pos.push([cx + r * Math.cos(a), cy + r * Math.sin(a)]);
    });
    return pos;
  }
  function satAssignFromLits(f, chosenLits) {
    const a = new Array(f.numVars).fill(false);
    for (const l of chosenLits) a[Math.abs(l) - 1] = l > 0;
    return a;
  }
  function pickTrueOccurrences(f, sol, occ) {
    const chosen = new Array(occ.length).fill(false);
    f.clauses.forEach((c, j) => {
      const idx = occ.findIndex((o) => o.j === j && P.sat.litValue(sol, o.lit) === true);
      if (idx >= 0) chosen[idx] = true;
    });
    return chosen;
  }

  // ============================================================ 3-SAT -> Independent Set
  NP.addReduction({
    id: 'sat-is',
    from: 'sat',
    to: 'is',
    name: '3-SAT → Independent Set',
    explain:
      '<p><b>Construction.</b> Every literal in every clause becomes a vertex. The literals of one clause are joined into a triangle, ' +
      'and every vertex for <i>x</i> is joined to every vertex for <i>¬x</i> (a "conflict" edge). Ask for an independent set of size <i>k</i> = number of clauses.</p>' +
      '<p><b>Why it works.</b> A triangle can give at most one vertex, so a set of size <i>k</i> picks exactly one literal per clause. ' +
      'Conflict edges stop it from picking both <i>x</i> and <i>¬x</i>, so the picked literals can all be made true at once, satisfying every clause. ' +
      'Conversely, from a satisfying assignment pick one true literal in each clause.</p>' +
      '<p><b>Size.</b> At most 3m vertices for m clauses.</p>',
    apply(f) {
      const occ = occurrences(f);
      const edges = [];
      occ.forEach((a, i) => occ.forEach((b, j) => {
        if (j <= i) return;
        if (a.j === b.j || a.lit === -b.lit) edges.push([i, j]);
      }));
      const inst = {
        n: occ.length,
        edges: NP.normEdges(edges),
        k: f.clauses.length,
        names: NP.uniqueNames(occ.map((o) => 'C' + (o.j + 1) + '.' + lit(f, o.lit))),
        labels: occ.map((o) => lit(f, o.lit)),
        pos: clusterLayout(f, occ),
      };
      const map = [];
      occ.forEach((o, i) => map.push({ src: ['l' + o.j + '.' + o.p], tgt: [vId(i)], note: 'Literal ' + lit(f, o.lit) + ' in clause ' + (o.j + 1) + ' becomes this vertex.' }));
      f.clauses.forEach((c, j) => {
        const vs = occ.map((o, i) => (o.j === j ? i : -1)).filter((i) => i >= 0);
        const tg = vs.map(vId);
        vs.forEach((a, x) => vs.forEach((b, y) => { if (y > x) tg.push(eId(a, b)); }));
        map.push({ src: ['c' + j], tgt: tg, note: 'Clause ' + (j + 1) + ' becomes a triangle: an independent set can use at most one of its literals.' });
      });
      for (let v = 1; v <= f.numVars; v++) {
        const tg = [];
        occ.forEach((a, i) => {
          if (Math.abs(a.lit) !== v) return;
          tg.push(vId(i));
          occ.forEach((b, j) => { if (j > i && a.lit === -b.lit) tg.push(eId(i, j)); });
        });
        map.push({ src: ['x' + (v - 1)], tgt: tg, note: 'Conflict edges join every ' + f.varNames[v - 1] + ' to every ¬' + f.varNames[v - 1] + ', so you can\'t pick both.' });
      }
      return { inst, map, occ };
    },
    forward(f, sol, R) {
      return pickTrueOccurrences(f, sol, R.occ);
    },
    back(f, R, sel) {
      return satAssignFromLits(f, R.occ.filter((_, i) => sel[i]).map((o) => o.lit));
    },
  });

  // ============================================================ 3-SAT -> Clique
  NP.addReduction({
    id: 'sat-clique',
    from: 'sat',
    to: 'clique',
    name: '3-SAT → Clique',
    explain:
      '<p><b>Construction.</b> Every literal in every clause becomes a vertex. Join two vertices when they are in <i>different</i> clauses and are not ' +
      'a variable and its own negation. Ask for a clique of size <i>k</i> = number of clauses.</p>' +
      '<p><b>Why it works.</b> Vertices of the same clause are never adjacent, so a clique of size <i>k</i> takes exactly one literal from each clause, ' +
      'and no two of them contradict each other, so they can all be true together. A satisfying assignment gives such a clique by picking a true literal per clause.</p>',
    apply(f) {
      const occ = occurrences(f);
      const edges = [];
      occ.forEach((a, i) => occ.forEach((b, j) => {
        if (j <= i) return;
        if (a.j !== b.j && a.lit !== -b.lit) edges.push([i, j]);
      }));
      const inst = {
        n: occ.length,
        edges: NP.normEdges(edges),
        k: f.clauses.length,
        names: NP.uniqueNames(occ.map((o) => 'C' + (o.j + 1) + '.' + lit(f, o.lit))),
        labels: occ.map((o) => lit(f, o.lit)),
        pos: clusterLayout(f, occ, 170),
      };
      const map = [];
      occ.forEach((o, i) => map.push({ src: ['l' + o.j + '.' + o.p], tgt: [vId(i)], note: 'Literal ' + lit(f, o.lit) + ' in clause ' + (o.j + 1) + ' becomes this vertex.' }));
      f.clauses.forEach((c, j) => {
        map.push({ src: ['c' + j], tgt: occ.map((o, i) => (o.j === j ? vId(i) : null)).filter(Boolean), note: 'Clause ' + (j + 1) + ' becomes a group of vertices with no edges between them.' });
      });
      for (let v = 1; v <= f.numVars; v++) {
        map.push({ src: ['x' + (v - 1)], tgt: occ.map((o, i) => (Math.abs(o.lit) === v ? vId(i) : null)).filter(Boolean), note: 'A ' + f.varNames[v - 1] + ' vertex and a ¬' + f.varNames[v - 1] + ' vertex are never adjacent.' });
      }
      return { inst, map, occ };
    },
    forward(f, sol, R) {
      return pickTrueOccurrences(f, sol, R.occ);
    },
    back(f, R, sel) {
      return satAssignFromLits(f, R.occ.filter((_, i) => sel[i]).map((o) => o.lit));
    },
  });

  // ============================================================ 3-SAT -> 3-Coloring
  NP.addReduction({
    id: 'sat-color',
    from: 'sat',
    to: 'color',
    name: '3-SAT → 3-Coloring',
    explain:
      '<p><b>Construction.</b> A triangle <b>T</b>, <b>F</b>, <b>B</b> (true, false, base) fixes what the three colours mean. ' +
      'Each variable gets two vertices <i>x</i> and <i>¬x</i> joined to each other and to <b>B</b>, so one of them is coloured like T and the other like F. ' +
      'Each clause gets a chain of small "OR" triangles. An OR triangle\'s output can only take T\'s colour if one of its two inputs has it. The last output is joined to <b>F</b> and <b>B</b>, so it must have T\'s colour.</p>' +
      '<p><b>Why it works.</b> If every literal of a clause is false, every OR output is forced to F\'s colour and the last one clashes. ' +
      'If some literal is true, the gadget can be coloured. Read the assignment back as: <i>x</i> is true when it has the same colour as <b>T</b>.</p>' +
      '<p><b>Size.</b> 3 + 2n vertices plus at most 6 per clause.</p>',
    apply(f) {
      const names = ['T', 'F', 'B'];
      const kinds = ['palette', 'palette', 'palette'];
      const labels = ['T', 'F', 'B'];
      const edges = [[0, 1], [1, 2], [0, 2]];
      const n = f.numVars;
      const litNode = (l) => 3 + 2 * (Math.abs(l) - 1) + (l < 0 ? 1 : 0);
      for (let i = 0; i < n; i++) {
        names.push(f.varNames[i], '¬' + f.varNames[i]);
        labels.push(f.varNames[i], '¬' + f.varNames[i]);
        kinds.push('literal', 'literal');
        edges.push([3 + 2 * i, 4 + 2 * i], [3 + 2 * i, 2], [4 + 2 * i, 2]);
      }
      const gadgets = [];
      const pos = [];
      const litSpacing = 120;
      const litWidth = (n - 1) * litSpacing + 55;
      for (let i = 0; i < n; i++) pos.push([i * litSpacing - litWidth / 2, 40], [i * litSpacing + 55 - litWidth / 2, 40]);
      const gW = 170;
      const totalG = f.clauses.length * gW - 60;
      f.clauses.forEach((c, j) => {
        const g = { nodes: [], edges: [], inputEdges: [] };
        const x0 = j * gW - totalG / 2;
        let cur = litNode(c[0]);
        if (c.length === 1) {
          edges.push([cur, 1]);
          g.edges.push([cur, 1]);
        }
        for (let t = 1; t < c.length; t++) {
          const p = names.length, q = p + 1, r = p + 2;
          const tag = 'C' + (j + 1) + (c.length > 2 ? (t === 1 ? 'a' : 'b') : '');
          names.push(tag + '.p', tag + '.q', tag + '.out');
          labels.push('', '', t === c.length - 1 ? 'out' : '');
          kinds.push('gadget', 'gadget', t === c.length - 1 ? 'out' : 'gadget');
          if (t === 1) pos.push([x0, 170], [x0 + 60, 170], [x0 + 30, 225]);
          else pos.push([x0 + 30, 290], [x0 + 95, 265], [x0 + 62, 340]);
          const e = [[cur, p], [litNode(c[t]), q], [p, q], [q, r], [p, r]];
          edges.push(...e);
          g.edges.push(...e);
          if (t === 1) g.inputEdges.push([litNode(c[0]), p]);
          g.inputEdges.push([litNode(c[t]), q]);
          g.nodes.push(p, q, r);
          cur = r;
        }
        if (c.length > 1) {
          edges.push([cur, 1], [cur, 2]);
          g.edges.push([cur, 1], [cur, 2]);
        }
        g.inputEdges = c.length === 1 ? [[litNode(c[0]), 1]] : g.inputEdges;
        gadgets.push(g);
      });
      const topY = -60;
      pos.unshift([-90, topY - 70], [90, topY - 70], [0, topY]);
      // pos was built for literal and gadget nodes in creation order; the palette was prepended
      const inst = {
        n: names.length,
        edges: NP.normEdges(edges),
        names: NP.uniqueNames(names),
        labels,
        kinds,
        pos,
        colorNames: ['T', 'F', 'B'],
      };
      const map = [];
      map.push({ src: [], tgt: [vId(0), vId(1), vId(2), eId(0, 1), eId(1, 2), eId(0, 2)], note: 'The palette triangle: whatever colours T, F and B get, they are the meaning of true, false and "base".' });
      for (let i = 0; i < n; i++) {
        const a = 3 + 2 * i, b = 4 + 2 * i;
        map.push({ src: ['x' + i], tgt: [vId(a), vId(b), eId(a, b), eId(a, 2), eId(b, 2)], note: f.varNames[i] + ' and ¬' + f.varNames[i] + ' are joined to each other and to B, so one gets T\'s colour and the other F\'s.' });
      }
      gadgets.forEach((g, j) => {
        map.push({ src: ['c' + j], tgt: g.nodes.map(vId).concat(g.edges.map(([a, b]) => eId(a, b))), note: 'Clause ' + (j + 1) + ': OR gadgets whose output is tied to F and B, so it must be coloured like T.' });
        f.clauses[j].forEach((l, p) => {
          const ie = g.inputEdges[p] || g.inputEdges[0];
          map.push({ src: ['l' + j + '.' + p], tgt: [vId(litNode(l)), eId(ie[0], ie[1])], note: 'Literal ' + lit(f, l) + ' feeds clause ' + (j + 1) + '\'s gadget.' });
        });
      });
      return { inst, map, litNode };
    },
    forward(f, sol, R) {
      const fixed = new Array(R.inst.n).fill(-1);
      fixed[0] = 0; fixed[1] = 1; fixed[2] = 2;
      for (let i = 0; i < f.numVars; i++) {
        fixed[3 + 2 * i] = sol[i] ? 0 : 1;
        fixed[4 + 2 * i] = sol[i] ? 1 : 0;
      }
      return NP.solvers.threeColor(R.inst.n, R.inst.edges, fixed);
    },
    back(f, R, col) {
      return Array.from({ length: f.numVars }, (_, i) => col[3 + 2 * i] === col[0]);
    },
  });

  // ============================================================ 3-SAT -> Subset Sum
  NP.addReduction({
    id: 'sat-subsetsum',
    from: 'sat',
    to: 'subsetsum',
    name: '3-SAT → Subset Sum',
    explain:
      '<p><b>Construction.</b> Write numbers in base 10 with one digit column per variable and one per clause. ' +
      'For each variable there are two numbers, one for <i>x</i> and one for <i>¬x</i>. Both have a 1 in the variable\'s column, and each has a 1 in the column of every clause containing that literal. ' +
      'Each clause also gets two "slack" numbers, 1 and 2, in its column. The target is 1 in every variable column and 4 in every clause column.</p>' +
      '<p><b>Why it works.</b> No column can carry, so every column must match on its own. A variable column forces exactly one of <i>x</i> / <i>¬x</i>, which is an assignment. ' +
      'A clause column gets 1 from each true literal, and the slack can add at most 3, so reaching 4 needs at least one true literal.</p>',
    apply(f) {
      const n = f.numVars, m = f.clauses.length;
      const cols = f.varNames.concat(f.clauses.map((_, j) => 'C' + (j + 1)));
      const rows = [];
      const mk = (label, digits, kind) => rows.push({ label, digits, kind });
      for (let i = 0; i < n; i++) {
        for (const sign of [1, -1]) {
          const d = new Array(n + m).fill(0);
          d[i] = 1;
          f.clauses.forEach((c, j) => { if (c.includes(sign * (i + 1))) d[n + j] = 1; });
          mk(lit(f, sign * (i + 1)), d, 'literal');
        }
      }
      for (let j = 0; j < m; j++) {
        for (const v of [1, 2]) {
          const d = new Array(n + m).fill(0);
          d[n + j] = v;
          mk('C' + (j + 1) + '+' + v, d, 'slack');
        }
      }
      const toBig = (d) => BigInt(d.join(''));
      const tdig = new Array(n).fill(1).concat(new Array(m).fill(4));
      const inst = {
        nums: rows.map((r) => toBig(r.digits)),
        target: toBig(tdig),
        labels: rows.map((r) => r.label),
        digitCols: cols,
        rowKinds: rows.map((r) => r.kind),
      };
      const map = [];
      for (let i = 0; i < n; i++) {
        map.push({ src: ['x' + i], tgt: ['n' + 2 * i, 'n' + (2 * i + 1), 'd' + i, 't.d' + i], note: f.varNames[i] + ' becomes two numbers sharing a digit column whose target is 1: pick exactly one of them.' });
      }
      f.clauses.forEach((c, j) => {
        const col = n + j;
        const tg = ['d' + col, 't.d' + col, 'n' + (2 * n + 2 * j), 'n' + (2 * n + 2 * j + 1)];
        map.push({ src: ['c' + j], tgt: tg, note: 'Clause ' + (j + 1) + ' becomes a digit column with target 4. The slack numbers add at most 3, so one true literal is needed.' });
        c.forEach((l, p) => {
          const row = 2 * (Math.abs(l) - 1) + (l < 0 ? 1 : 0);
          map.push({ src: ['l' + j + '.' + p], tgt: ['n' + row, 'n' + row + '.d' + col], note: 'Literal ' + lit(f, l) + ' puts a 1 in clause ' + (j + 1) + '\'s column.' });
        });
      });
      return { inst, map };
    },
    forward(f, sol) {
      const n = f.numVars;
      const out = [];
      for (let i = 0; i < n; i++) out.push(!!sol[i], !sol[i]);
      f.clauses.forEach((c) => {
        const t = c.filter((l) => P.sat.litValue(sol, l) === true).length;
        const need = 4 - t; // 1..3
        out.push(need === 1 || need === 3, need === 2 || need === 3);
      });
      return out;
    },
    back(f, R, sel) {
      return Array.from({ length: f.numVars }, (_, i) => !!sel[2 * i]);
    },
  });

  // ============================================================ graph-to-graph helpers
  function sameGraph(g, k, extra) {
    const inst = NP.copyGraphShape(g);
    inst.k = k;
    Object.assign(inst, extra || {});
    return inst;
  }
  function identityMap(g, note) {
    const map = [];
    for (let i = 0; i < g.n; i++) map.push({ src: [vId(i)], tgt: [vId(i)], note: note(i) });
    for (const [a, b] of g.edges) map.push({ src: [eId(a, b)], tgt: [eId(a, b)], note: 'The same edge.' });
    return map;
  }
  function complementMap(g, h) {
    const map = [];
    for (let i = 0; i < g.n; i++) map.push({ src: [vId(i)], tgt: [vId(i)], note: 'The same vertex ' + g.names[i] + '.' });
    for (const [a, b] of g.edges) map.push({ src: [eId(a, b)], tgt: [vId(a), vId(b)], note: g.names[a] + ' and ' + g.names[b] + ' are adjacent in the original, so they are NOT adjacent in the complement.' });
    for (const [a, b] of h.edges) map.push({ src: [vId(a), vId(b)], tgt: [eId(a, b)], note: g.names[a] + ' and ' + g.names[b] + ' are not adjacent in the original, so they ARE adjacent in the complement.' });
    return map;
  }
  const complementSel = (sel) => sel.map((s) => !s);
  const sameSel = (sel) => sel.slice();

  NP.addReduction({
    id: 'is-vc',
    from: 'is',
    to: 'vc',
    name: 'Independent Set → Vertex Cover',
    explain:
      '<p><b>Construction.</b> Keep the graph and ask for a vertex cover of size <i>n − k</i>.</p>' +
      '<p><b>Why it works.</b> A set S is independent exactly when every edge has at least one end outside S, that is, when the complement V∖S is a vertex cover. ' +
      'So solutions map back and forth by flipping every vertex.</p>',
    apply(g) {
      const inst = sameGraph(g, g.n - g.k);
      return { inst, map: identityMap(g, (i) => 'The same vertex. It is in the cover exactly when it is not in the independent set.') };
    },
    forward: (g, sel) => complementSel(sel),
    back: (g, R, sel) => complementSel(sel),
  });

  NP.addReduction({
    id: 'vc-is',
    from: 'vc',
    to: 'is',
    name: 'Vertex Cover → Independent Set',
    explain:
      '<p><b>Construction.</b> Keep the graph and ask for an independent set of size <i>n − k</i>.</p>' +
      '<p><b>Why it works.</b> C is a vertex cover exactly when no edge has both ends outside C, that is, when V∖C is independent.</p>',
    apply(g) {
      const inst = sameGraph(g, g.n - g.k);
      return { inst, map: identityMap(g, (i) => 'The same vertex. It is in the independent set exactly when it is not in the cover.') };
    },
    forward: (g, sel) => complementSel(sel),
    back: (g, R, sel) => complementSel(sel),
  });

  function complementReduction(id, from, to, name, sameK, explain) {
    NP.addReduction({
      id, from, to, name, explain,
      apply(g) {
        const inst = sameGraph(g, sameK ? g.k : g.n - g.k);
        inst.edges = NP.complementEdges(g.n, g.edges);
        return { inst, map: complementMap(g, inst) };
      },
      forward: (g, sel) => (sameK ? sameSel(sel) : complementSel(sel)),
      back: (g, R, sel) => (sameK ? sameSel(sel) : complementSel(sel)),
    });
  }
  complementReduction('is-clique', 'is', 'clique', 'Independent Set → Clique', true,
    '<p><b>Construction.</b> Take the complement graph (an edge exactly where there was none) and keep <i>k</i>.</p>' +
    '<p><b>Why it works.</b> A set with no edges inside it in G has every edge inside it in the complement. The same vertices solve both.</p>');
  complementReduction('clique-is', 'clique', 'is', 'Clique → Independent Set', true,
    '<p><b>Construction.</b> Take the complement graph and keep <i>k</i>.</p>' +
    '<p><b>Why it works.</b> All pairs adjacent in G means no pair adjacent in the complement. The same vertices solve both.</p>');
  complementReduction('vc-clique', 'vc', 'clique', 'Vertex Cover → Clique', false,
    '<p><b>Construction.</b> Take the complement graph and ask for a clique of size <i>n − k</i>.</p>' +
    '<p><b>Why it works.</b> C covers G ⇔ V∖C is independent in G ⇔ V∖C is a clique in the complement.</p>');
  complementReduction('clique-vc', 'clique', 'vc', 'Clique → Vertex Cover', false,
    '<p><b>Construction.</b> Take the complement graph and ask for a vertex cover of size <i>n − k</i>.</p>' +
    '<p><b>Why it works.</b> K is a clique in G ⇔ K is independent in the complement ⇔ V∖K covers the complement.</p>');

  // ============================================================ Vertex Cover -> Hamiltonian Cycle
  NP.addReduction({
    id: 'vc-hc',
    from: 'vc',
    to: 'hc',
    name: 'Vertex Cover → Hamiltonian Cycle',
    explain:
      '<p><b>Construction</b> (the textbook one from CLRS). Every edge u–v becomes a 12-vertex "widget" with a <i>u</i> row and a <i>v</i> row of 6 vertices. ' +
      'A cycle can pass through a widget in only three ways: along both rows (u and v both in the cover), or entering and leaving on one row while sweeping the other row too (only that endpoint in the cover). ' +
      'The rows belonging to the same vertex u are chained together, and <i>k</i> "selector" vertices s1…sk connect to the start and end of every vertex\'s chain.</p>' +
      '<p><b>Why it works.</b> Each selector starts one tour along the chain of one vertex, so a Hamiltonian cycle picks exactly <i>k</i> vertices, and it can only visit every widget if each edge has a picked endpoint. ' +
      'Read the cover back from which chains the selectors enter.</p>' +
      '<p><b>Size.</b> 12 vertices per edge plus <i>k</i>, so keep the graph tiny. Vertices without edges are left out, and <i>k</i> is capped at the number of vertices with edges.</p>',
    apply(g) {
      const E = g.edges;
      const inc = Array.from({ length: g.n }, () => []);
      E.forEach(([a, b], ei) => { inc[a].push({ ei, off: 0, other: b }); inc[b].push({ ei, off: 6, other: a }); });
      const active = [];
      for (let u = 0; u < g.n; u++) if (inc[u].length) active.push(u);
      const kk = Math.min(g.k, active.length);
      if (E.length === 0 || kk === 0) {
        const yes = E.length === 0;
        const inst = yes
          ? { n: 3, edges: [[0, 1], [1, 2], [0, 2]], names: ['a', 'b', 'c'] }
          : { n: 3, edges: [[0, 1], [1, 2]], names: ['a', 'b', 'c'] };
        return { inst, map: [], degenerate: yes ? 'yes' : 'no', kk, inc, active };
      }
      const names = [], labels = [], kinds = [], pos = [], edges = [], notes = [];
      const cols = Math.ceil(Math.sqrt(E.length));
      const N = (s) => NP.safeName(g.names[s]);
      E.forEach(([a, b], ei) => {
        const gx = (ei % cols) * 330, gy = Math.floor(ei / cols) * 190;
        for (const [u, v, row] of [[a, b, 0], [b, a, 1]]) {
          for (let i = 1; i <= 6; i++) {
            names.push(N(u) + '.' + N(v) + '.' + i);
            labels.push(String(i));
            kinds.push(row ? 'gadget2' : 'gadget');
            pos.push([gx + 40 + (i - 1) * 46, gy + row * 64]);
          }
          notes.push({ x: gx, y: gy + row * 64 + 4, text: g.names[u], anchor: 'end' });
        }
        notes.push({ x: gx + 155, y: gy - 30, text: 'edge ' + g.names[a] + '–' + g.names[b], anchor: 'middle' });
        const base = ei * 12;
        for (let i = 0; i < 5; i++) edges.push([base + i, base + i + 1], [base + 6 + i, base + 7 + i]);
        edges.push([base + 2, base + 6], [base + 8, base], [base + 5, base + 9], [base + 11, base + 3]);
      });
      const startOf = (u, t) => inc[u][t].ei * 12 + inc[u][t].off;
      const endOf = (u, t) => startOf(u, t) + 5;
      const chainEdges = [];
      for (const u of active) for (let t = 0; t + 1 < inc[u].length; t++) chainEdges.push([endOf(u, t), startOf(u, t + 1)]);
      edges.push(...chainEdges);
      const sel0 = names.length;
      const width = Math.min(cols, E.length) * 330 - 60;
      for (let j = 0; j < kk; j++) {
        names.push('s' + (j + 1));
        labels.push('s' + (j + 1));
        kinds.push('selector');
        pos.push([kk === 1 ? width / 2 : (j * width) / (kk - 1), -150]);
        for (const u of active) edges.push([sel0 + j, startOf(u, 0)], [sel0 + j, endOf(u, inc[u].length - 1)]);
      }
      const inst = { n: names.length, edges: NP.normEdges(edges), names: NP.uniqueNames(names), labels, kinds, pos, nodeR: 13, notes };
      const map = [];
      for (const u of active) {
        const tg = [];
        inc[u].forEach((x) => { for (let i = 0; i < 6; i++) tg.push(vId(x.ei * 12 + x.off + i)); });
        for (let t = 0; t + 1 < inc[u].length; t++) tg.push(eId(endOf(u, t), startOf(u, t + 1)));
        for (let j = 0; j < kk; j++) tg.push(eId(sel0 + j, startOf(u, 0)), eId(sel0 + j, endOf(u, inc[u].length - 1)));
        map.push({ src: [vId(u)], tgt: tg, note: 'Vertex ' + g.names[u] + ' becomes the chain of its rows in every widget of its edges. Selectors can jump to the start and end of the chain.' });
      }
      E.forEach(([a, b], ei) => {
        const base = ei * 12, tg = [];
        for (let i = 0; i < 12; i++) tg.push(vId(base + i));
        for (let i = 0; i < 5; i++) tg.push(eId(base + i, base + i + 1), eId(base + 6 + i, base + 7 + i));
        tg.push(eId(base + 2, base + 6), eId(base + 8, base), eId(base + 5, base + 9), eId(base + 11, base + 3));
        map.push({ src: [eId(a, b)], tgt: tg, note: 'Edge ' + g.names[a] + '–' + g.names[b] + ' becomes a 12-vertex widget. The cycle must sweep it from the row of a chosen endpoint.' });
      });
      const selTg = [];
      for (let j = 0; j < kk; j++) selTg.push(vId(sel0 + j));
      map.push({ src: [], tgt: selTg, note: kk + ' selector vertices, one per vertex of the cover (k = ' + kk + ').' });
      return { inst, map, inc, active, kk, sel0, startOf, endOf };
    },
    forward(g, sel, R) {
      if (R.degenerate) return R.degenerate === 'yes' ? new Set(['0-1', '1-2', '0-2']) : null;
      const C = R.active.filter((u) => sel[u]);
      for (const u of R.active) if (C.length < R.kk && !C.includes(u)) C.push(u);
      if (C.length > R.kk) return null;
      const inC = new Set(C);
      const order = [];
      C.forEach((u, j) => {
        order.push(R.sel0 + j);
        R.inc[u].forEach((x) => {
          const mine = x.ei * 12 + x.off;
          const theirs = x.ei * 12 + (6 - x.off);
          if (inC.has(x.other)) for (let i = 0; i < 6; i++) order.push(mine + i);
          else {
            for (let i = 0; i < 3; i++) order.push(mine + i);
            for (let i = 0; i < 6; i++) order.push(theirs + i);
            for (let i = 3; i < 6; i++) order.push(mine + i);
          }
        });
      });
      return NP.cycleToEdgeSet(order);
    },
    back(g, R, edgeSet) {
      const sel = new Array(g.n).fill(false);
      if (R.degenerate) return sel;
      for (const u of R.active) {
        for (let j = 0; j < R.kk; j++) {
          if (edgeSet.has(NP.edgeKey(R.sel0 + j, R.startOf(u, 0))) || edgeSet.has(NP.edgeKey(R.sel0 + j, R.endOf(u, R.inc[u].length - 1)))) sel[u] = true;
        }
      }
      return sel;
    },
  });

  // ============================================================ Hamiltonian Cycle -> TSP
  NP.addReduction({
    id: 'hc-tsp',
    from: 'hc',
    to: 'tsp',
    name: 'Hamiltonian Cycle → Traveling Salesman',
    explain:
      '<p><b>Construction.</b> Every vertex becomes a city. Two cities are at distance 1 if the graph has that edge and 2 otherwise. The budget is <i>B = n</i>.</p>' +
      '<p><b>Why it works.</b> A round trip uses exactly n roads, so it costs at most n only if every road has length 1, which means it is a Hamiltonian cycle of the graph. The same tour solves both.</p>',
    apply(g) {
      const adj = NP.adjacency(g.n, g.edges);
      const w = Array.from({ length: g.n }, (_, i) => Array.from({ length: g.n }, (_, j) => (i === j ? 0 : adj[i].has(j) ? 1 : 2)));
      const inst = { n: g.n, w, B: g.n, names: g.names.slice(), pos: NP.graphPositions(g).map((p) => p.slice()) };
      const map = [];
      for (let i = 0; i < g.n; i++) map.push({ src: [vId(i)], tgt: [vId(i)], note: 'Vertex ' + g.names[i] + ' becomes a city.' });
      for (const [a, b] of g.edges) map.push({ src: [eId(a, b)], tgt: [eId(a, b)], note: 'An edge becomes a road of length 1. Missing edges become roads of length 2.' });
      return { inst, map };
    },
    forward: (g, sol) => new Set(sol),
    back: (g, R, sol) => new Set(sol),
  });

  // ============================================================ 3-Coloring -> 3-SAT
  NP.addReduction({
    id: 'color-sat',
    from: 'color',
    to: 'sat',
    name: '3-Coloring → 3-SAT',
    explain:
      '<p><b>Construction.</b> For every vertex <i>v</i> and colour <i>c</i> make a variable "v has colour c". ' +
      'Each vertex gets a clause (v₁ ∨ v₂ ∨ v₃), "v has some colour". Each edge u–v gets three clauses (¬u_c ∨ ¬v_c), "u and v don\'t share colour c".</p>' +
      '<p><b>Why it works.</b> A colouring makes exactly one variable per vertex true and satisfies the edge clauses. ' +
      'Conversely, from a satisfying assignment give each vertex any colour whose variable is true. Neighbours can\'t share it because of the edge clauses.</p>' +
      '<p>This direction closes the loop: everything in NP reduces to SAT (Cook–Levin), and SAT reduces back to everything here.</p>',
    apply(g) {
      const base = NP.uniqueNames(g.names.map((s) => NP.safeName(s).replace(/[^\w']/g, 'n')));
      const varNames = [];
      base.forEach((b) => { for (let c = 1; c <= 3; c++) varNames.push(b + '_' + c); });
      const V = (v, c) => 3 * v + c + 1;
      const clauses = [];
      const map = [];
      for (let v = 0; v < g.n; v++) {
        const j = clauses.length;
        clauses.push([V(v, 0), V(v, 1), V(v, 2)]);
        map.push({ src: [vId(v)], tgt: ['x' + (3 * v), 'x' + (3 * v + 1), 'x' + (3 * v + 2), 'c' + j], note: 'Vertex ' + g.names[v] + ' becomes three variables, one per colour, and a clause saying it has at least one colour.' });
      }
      for (const [a, b] of g.edges) {
        const tg = [];
        for (let c = 0; c < 3; c++) { tg.push('c' + clauses.length); clauses.push([-V(a, c), -V(b, c)]); }
        map.push({ src: [eId(a, b)], tgt: tg, note: 'Edge ' + g.names[a] + '–' + g.names[b] + ' becomes three clauses: for each colour, not both ends.' });
      }
      return { inst: { numVars: 3 * g.n, clauses, varNames }, map };
    },
    forward(g, col) {
      const a = [];
      for (let v = 0; v < g.n; v++) for (let c = 0; c < 3; c++) a.push(col[v] === c);
      return a;
    },
    back(g, R, a) {
      return Array.from({ length: g.n }, (_, v) => {
        for (let c = 0; c < 3; c++) if (a[3 * v + c] === true) return c;
        return -1;
      });
    },
  });
})((globalThis.NP = globalThis.NP || {}));
