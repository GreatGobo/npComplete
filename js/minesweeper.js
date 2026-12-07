// Minesweeper consistency: the problem, a deduction helper for clicking, and 3-SAT -> Minesweeper.
(function (NP) {
  'use strict';
  const S = NP.solvers;
  NP.render = NP.render || {};

  // ------------------------------------------------------------ board model
  // grid: Int8Array rows*cols, -2 wall, -1 hidden, 0..8 a revealed number
  NP.msFromGrid = function (rows, cols, grid) {
    const hidden = [];
    const hidIndex = new Map();
    for (let i = 0; i < grid.length; i++) if (grid[i] === -1) { hidIndex.set(i, hidden.length); hidden.push(i); }
    const cons = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] < 0) continue;
      const r = Math.floor(i / cols), c = i % cols;
      const cells = [];
      for (let dr = -1; dr <= 1; dr++)
        for (let dc = -1; dc <= 1; dc++) {
          if (!dr && !dc) continue;
          const rr = r + dr, cc = c + dc;
          if (rr < 0 || cc < 0 || rr >= rows || cc >= cols) continue;
          const j = rr * cols + cc;
          if (grid[j] === -1) cells.push(hidIndex.get(j));
        }
      cons.push({ cell: i, cells, count: grid[i] });
    }
    const byHidden = hidden.map(() => []);
    cons.forEach((c, ci) => c.cells.forEach((h) => byHidden[h].push(ci)));
    const consByCell = new Map(cons.map((c, i) => [c.cell, i]));
    return { rows, cols, grid, hidden, hidIndex, cons, byHidden, consByCell };
  };

  // Unit propagation from count constraints; returns false on contradiction. Records changes in trail.
  function propagate(inst, val, queue, trail) {
    const cons = inst.cons;
    while (queue.length) {
      const c = cons[queue.pop()];
      let mines = 0, unknown = 0;
      for (const h of c.cells) { if (val[h] === 1) mines++; else if (val[h] === -1) unknown++; }
      if (mines > c.count || mines + unknown < c.count) return false;
      if (!unknown) continue;
      let to = -1;
      if (mines === c.count) to = 0;
      else if (mines + unknown === c.count) to = 1;
      if (to < 0) continue;
      for (const h of c.cells) {
        if (val[h] !== -1) continue;
        val[h] = to;
        trail.push(h);
        for (const cj of inst.byHidden[h]) queue.push(cj);
      }
    }
    return true;
  }

  // What does the board force, given the squares already decided? Unit propagation plus
  // "failed literal" probing (try a square both ways; if one way breaks, the other is forced).
  NP.msDeduce = function (inst, fixed, budgetMs) {
    const t0 = Date.now();
    const val = Int8Array.from(fixed);
    const all = inst.cons.map((_, i) => i);
    if (!propagate(inst, val, all, [])) return { val, contradiction: true };
    let changed = true;
    while (changed) {
      changed = false;
      for (let h = 0; h < val.length; h++) {
        if (val[h] !== -1 || !inst.byHidden[h].length) continue;
        for (const v of [1, 0]) {
          const trail = [h];
          val[h] = v;
          const ok = propagate(inst, val, inst.byHidden[h].slice(), trail);
          for (const x of trail) val[x] = -1;
          if (!ok) {
            val[h] = 1 - v;
            if (!propagate(inst, val, inst.byHidden[h].slice(), [])) return { val, contradiction: true };
            changed = true;
            break;
          }
        }
        if (Date.now() - t0 > (budgetMs || 400)) return { val, contradiction: false, partial: true };
      }
    }
    return { val, contradiction: false };
  };

  function withDeductions(inst, user) {
    const d = NP.msDeduce(inst, user, 300);
    const auto = new Uint8Array(user.length);
    const val = Int8Array.from(user);
    if (!d.contradiction) for (let h = 0; h < user.length; h++) if (user[h] === -1 && d.val[h] !== -1) { val[h] = d.val[h]; auto[h] = 1; }
    return { user: Int8Array.from(user), val, auto, contradiction: d.contradiction };
  }
  NP.msWithDeductions = withDeductions;

  // ------------------------------------------------------------ samples
  function boardFromMines(layout, revealMask) {
    // layout: rows of '*' (mine) and '.', revealMask: rows of 'o' (reveal) and '-' (hidden) or '#'
    const rows = layout.length, cols = layout[0].length;
    const grid = new Int8Array(rows * cols);
    for (let r = 0; r < rows; r++)
      for (let c = 0; c < cols; c++) {
        const m = revealMask[r][c];
        if (m === '#') { grid[r * cols + c] = -2; continue; }
        if (m !== 'o' || layout[r][c] === '*') { grid[r * cols + c] = -1; continue; }
        let k = 0;
        for (let dr = -1; dr <= 1; dr++)
          for (let dc = -1; dc <= 1; dc++) {
            const rr = r + dr, cc = c + dc;
            if ((dr || dc) && rr >= 0 && cc >= 0 && rr < rows && cc < cols && layout[rr][cc] === '*') k++;
          }
        grid[r * cols + c] = k;
      }
    return gridText(rows, cols, grid);
  }
  function gridText(rows, cols, grid) {
    const lines = [];
    for (let r = 0; r < rows; r++) {
      let s = '';
      for (let c = 0; c < cols; c++) { const v = grid[r * cols + c]; s += v === -2 ? '#' : v === -1 ? '?' : String(v); }
      lines.push(s);
    }
    return lines.join('\n');
  }

  NP.addProblem({
    id: 'minesweeper',
    name: 'Minesweeper',
    question: 'Can mines be placed in the hidden squares so that every number is correct?',
    about:
      'This is the "Minesweeper consistency" problem, which Richard Kaye proved NP-complete in 2000. ' +
      'Left-click a hidden square to cycle flag → safe → unknown; right-click marks it safe. ' +
      'Squares the numbers force are filled in automatically (shown faded). Dark squares are walls, not part of the board.',
    presets: [
      {
        name: 'Small board',
        text: boardFromMines(['..*...', '.....*', '*.*...', '......', '..*.*.', '......'], ['oo-ooo', 'oooo--', '-o-ooo', 'oooooo', 'oo-o-o', '--oooo']),
      },
      {
        name: 'Corner puzzle',
        text: boardFromMines(['.*..*', '.....', '**...', '...*.', '.....'], ['-oooo', 'ooooo', '--ooo', 'oo-oo', 'ooooo']).replace(/^(.)/, '?'),
      },
      { name: 'Contradiction (impossible)', text: '1?1\n?4?\n1?1' },
    ],
    parse(text) {
      const lines = text.split('\n').map((l) => l.replace(/\s+$/, '')).filter((l) => l.length);
      if (!lines.length) throw new Error('Draw the board with ? for hidden squares, digits for numbers and # for walls.');
      const cols = Math.max(...lines.map((l) => l.length)), rows = lines.length;
      const grid = new Int8Array(rows * cols).fill(-2);
      lines.forEach((l, r) => {
        for (let c = 0; c < l.length; c++) {
          const ch = l[c];
          if (ch === '?' || ch === '*') grid[r * cols + c] = -1;
          else if (/[0-8]/.test(ch)) grid[r * cols + c] = +ch;
          else if (ch !== '#' && ch !== ' ') throw new Error('Unknown square "' + ch + '" in row ' + (r + 1) + '.');
        }
      });
      const inst = NP.msFromGrid(rows, cols, grid);
      if (!inst.hidden.length) throw new Error('The board has no hidden squares.');
      return inst;
    },
    toText: (inst) => gridText(inst.rows, inst.cols, inst.grid),
    stats: (inst) => inst.rows + '×' + inst.cols + ' board, ' + inst.hidden.length + ' hidden squares',
    random() {
      const R = 6, C = 7;
      const layout = [], mask = [];
      for (let r = 0; r < R; r++) {
        let a = '', b = '';
        for (let c = 0; c < C; c++) { a += NP.rand() < 0.18 ? '*' : '.'; b += NP.rand() < 0.6 ? 'o' : '-'; }
        layout.push(a); mask.push(b);
      }
      return this.parse(boardFromMines(layout, mask));
    },
    emptySol: (inst) => withDeductions(inst, new Int8Array(inst.hidden.length).fill(-1)),
    click(inst, sol, el) {
      const m = el.match(/^h(\d+)$/);
      if (!m) return null;
      const h = +m[1];
      const user = Int8Array.from(sol.user);
      const cur = sol.auto[h] ? -1 : user[h];
      user[h] = sol.auto[h] ? (sol.val[h] === 1 ? 0 : 1) : cur === -1 ? 1 : cur === 1 ? 0 : -1;
      return withDeductions(inst, user);
    },
    rightClick(inst, sol, el) {
      const m = el.match(/^h(\d+)$/);
      if (!m) return null;
      const user = Int8Array.from(sol.user);
      user[+m[1]] = user[+m[1]] === 0 ? -1 : 0;
      return withDeductions(inst, user);
    },
    check(inst, sol) {
      const bad = new Set();
      let undecided = 0, mines = 0;
      for (let h = 0; h < sol.val.length; h++) { if (sol.val[h] === -1) undecided++; if (sol.val[h] === 1) mines++; }
      let wrong = 0;
      for (const c of inst.cons) {
        let m = 0, u = 0;
        for (const h of c.cells) { if (sol.val[h] === 1) m++; else if (sol.val[h] === -1) u++; }
        if (m > c.count || m + u < c.count) { bad.add('k' + c.cell); wrong++; }
      }
      const ok = !wrong && !undecided;
      let msg = mines + ' mines placed, ' + undecided + ' squares undecided';
      if (wrong) msg += ', ' + wrong + ' number' + (wrong > 1 ? 's' : '') + ' broken';
      else if (sol.contradiction) msg += ', your marks lead to a contradiction';
      return { ok, msg, bad };
    },
    solve(inst) {
      const a = S.minesweeper(inst.hidden.length, inst.cons, null);
      if (!a) return null;
      const user = Int8Array.from(a);
      return { user, val: Int8Array.from(a), auto: new Uint8Array(a.length), contradiction: false };
    },
    describe: (inst, sol) => sol.val.filter((v) => v === 1).length + ' mines',
  });

  // ------------------------------------------------------------ rendering
  NP.render.minesweeper = function (parent, inst, sol, chk) {
    const auto = Math.max(10, Math.min(26, Math.floor(860 / inst.cols)));
    const cs = NP.msZoom ? Math.max(6, Math.min(30, NP.msZoom)) : auto;
    const bar = NP.render.html('div', { class: 'mzoom' }, parent);
    const zb = (label, d) => {
      const b = NP.render.html('button', { type: 'button' }, bar, label);
      b.onclick = (ev) => { ev.stopPropagation(); NP.msZoom = cs + d; NP.app.render(); };
    };
    zb('−', -2);
    zb('+', 2);
    NP.render.html('span', {}, bar, ' zoom');
    const wrap = NP.render.html('div', { class: 'mwrap' }, parent);
    const board = NP.render.html('div', { class: 'mboard' }, wrap);
    board.style.gridTemplateColumns = 'repeat(' + inst.cols + ', ' + cs + 'px)';
    board.style.setProperty('--cs', cs + 'px');
    for (let i = 0; i < inst.grid.length; i++) {
      const v = inst.grid[i];
      if (v === -2) { NP.render.html('div', { class: 'wall' }, board); continue; }
      if (v >= 0) {
        let m = 0, u = 0;
        const c = inst.cons[inst.consByCell.get(i)];
        for (const h of c.cells) { if (sol.val[h] === 1) m++; else if (sol.val[h] === -1) u++; }
        const cls = 'cell open n' + v + (chk.bad.has('k' + i) ? ' over' : !u && m === v ? ' done' : '');
        NP.render.html('div', { class: cls, 'data-el': 'k' + i }, board, String(v));
        continue;
      }
      const h = inst.hidIndex.get(i);
      const s = sol.val[h];
      const tag = inst.hTag ? inst.hTag[h] : null;
      const d = NP.render.html('div', {
        class: 'cell hidden' + (s === 1 ? ' mine' : s === 0 ? ' safe' : '') + (sol.auto[h] ? ' auto' : '') + (tag && tag !== 'slack' ? ' var' : ''),
        'data-el': 'h' + h,
        title: tag && tag !== 'slack' ? tag + ': flag it for true, mark it safe for false' : '',
      }, board);
      if (tag && tag !== 'slack' && cs >= 12) NP.render.html('span', { class: 'tag' }, d, tag);
    }
    if (inst.hTag && inst.hTag.some((t) => t && t !== 'slack')) {
      NP.render.html('div', { class: 'legend' }, parent, 'Purple-framed squares are the variables: a mine means true. Set them and the wires fill themselves in; then settle the slack squares next to each clause "3".');
    }
  };

  // ------------------------------------------------------------ 3-SAT -> Minesweeper
  const BH = 40; // rows between variable buses
  function layout(f, flips, calibrate) {
    const b = new NP.MSBuilder();
    const n = f.numVars;
    const busRow = (v) => v * BH;
    const plan = []; // per clause
    let x = 22;
    const crossings = []; // {bus, col}
    f.clauses.forEach((cl, j) => {
      const vars = cl.map((l) => Math.abs(l) - 1);
      // terminal level t: between bus t and t+1, chosen to minimise crossings
      let best = null;
      const lo = Math.min(...vars), hi = Math.max(...vars);
      for (let t = Math.max(0, lo); t <= Math.max(lo, hi - 1); t++) {
        const cost = vars.reduce((s, v) => s + (v <= t ? t - v : v - t - 1), 0);
        if (!best || cost < best.cost) best = { t, cost };
      }
      const t = Math.min(best.t, n - 1);
      const rowT = busRow(t) + 19;
      const above = [], below = [];
      cl.forEach((l, p) => ((Math.abs(l) - 1) <= t ? above : below).push(p));
      const ports = {};
      if (above.length) ports.N = above.shift();
      if (below.length) ports.S = below.shift();
      const rest = above.concat(below);
      if (rest.length) ports.W = rest.shift();
      if (rest.length) ports[ports.N === undefined ? 'N' : 'S'] = rest.shift();
      const crossesV = (v) => (v <= t ? t - v > 0 : v - t - 1 > 0);
      const hw = (p) => (p === undefined ? 0 : crossesV(Math.abs(cl[p]) - 1) ? 14 : 3);
      if (ports.W !== undefined) x = x + hw(ports.W);
      x += x % 2;
      let cT = x + (ports.W !== undefined ? hw(ports.W) : 0) + Math.max(hw(ports.N), hw(ports.S), 4) + 2;
      cT += cT % 2;
      plan.push({ j, t, rowT, cT, xW: x, ports });
      for (const [port, p] of Object.entries(ports)) {
        const v = Math.abs(cl[p]) - 1;
        const col = port === 'W' ? x : cT;
        const from = v, buses = [];
        if (v <= t) for (let u = v + 1; u <= t; u++) buses.push(u);
        else for (let u = v - 1; u > t; u--) buses.push(u);
        buses.forEach((u) => crossings.push({ bus: u, col, j, p }));
        plan[plan.length - 1][port + 'info'] = { p, v, col, buses, from };
      }
      x = cT + Math.max(hw(ports.N), hw(ports.S), 4) + 2;
    });
    const width = x;
    // variable buses: chain segments broken by crossovers
    const crossByBus = Array.from({ length: n }, () => []);
    const xo = new Map();
    for (const c of crossings) {
      const k = c.bus + ':' + c.col;
      if (!xo.has(k)) xo.set(k, b.crossover(busRow(c.bus), c.col, 'cross:' + c.bus + ':' + c.j + '.' + c.p));
      crossByBus[c.bus].push(c.col);
    }
    for (let v = 0; v < n; v++) {
      const r = busRow(v);
      b.H(r, 0, 'var:' + v, f.varNames[v]);
      const taps = [];
      for (const pl of plan) for (const port of ['N', 'S', 'W']) {
        const inf = pl[port + 'info'];
        if (inf && inf.v === v) taps.push(inf.col);
      }
      const stops = taps.map((c) => ({ c, kind: 'tap' })).concat(crossByBus[v].map((c) => ({ c, kind: 'x' }))).sort((a, b2) => a.c - b2.c);
      let cur = [r, 0];
      for (const s of stops) {
        if (s.kind === 'tap') {
          b.chain([cur, [r, s.c]], 'var:' + v);
          cur = [r, s.c];
        } else {
          const X = xo.get(v + ':' + s.c);
          b.chain([cur, X.W], 'var:' + v);
          cur = X.E;
        }
      }
      b.chain([cur, [r, Math.max(cur[1] + 2, width - 2)]], 'var:' + v);
    }
    // literal wires and clause terminals
    for (const pl of plan) {
      const cl = b.clause(pl.rowT, pl.cT, 'clause:' + pl.j);
      const portCells = [];
      for (const port of ['N', 'S', 'W']) {
        const inf = pl[port + 'info'];
        if (!inf) continue;
        const owner = 'lit:' + pl.j + '.' + inf.p;
        const target = cl[port];
        let cur = [busRow(inf.v), inf.col];
        for (const u of inf.buses) {
          const X = xo.get(u + ':' + inf.col);
          const goingDown = inf.v <= pl.t;
          b.chain([cur, goingDown ? X.N : X.S], owner);
          cur = goingDown ? X.S : X.N;
        }
        const flip = !!flips[pl.j + '.' + inf.p];
        if (port === 'W') b.chain([cur, [pl.rowT, inf.col], target], owner, flip);
        else b.chain([cur, target], owner, flip);
        portCells.push(target);
        pl[port + 'cell'] = target;
      }
      if (!calibrate) b.finishClause(cl, portCells, 'clause:' + pl.j);
      pl.slack = cl.slack;
    }
    const inst = b.build();
    // bookkeeping for mapping and solution translation
    inst.sources = f.varNames.map((_, v) => inst.keyToHidden(busRow(v) + ',0'));
    inst.literalCells = {};
    for (const pl of plan) for (const port of ['N', 'S', 'W']) {
      const inf = pl[port + 'info'];
      if (inf) inst.literalCells[pl.j + '.' + inf.p] = inst.keyToHidden(pl[port + 'cell'].join(','));
    }
    inst.slackCells = plan.map((pl) => pl.slack.map((k) => inst.keyToHidden(k)));
    return inst;
  }

  function buildBoard(f) {
    let flips = {};
    for (let attempt = 0; attempt < 3; attempt++) {
      // calibrate wire polarity on the board without its clause numbers
      const inst = layout(f, flips, true);
      // with every variable true, each literal square must be a mine exactly for positive literals
      const fixed = new Int8Array(inst.hidden.length).fill(-1);
      inst.sources.forEach((h) => (fixed[h] = 1));
      const d = NP.msDeduce(inst, fixed, 5000);
      let wrong = 0;
      const nf = Object.assign({}, flips);
      f.clauses.forEach((cl, j) => cl.forEach((l, p) => {
        const h = inst.literalCells[j + '.' + p];
        const want = l > 0 ? 1 : 0;
        if (d.val[h] === -1) throw new Error('literal square not forced by its variable');
        if (d.val[h] !== want) { wrong++; nf[j + '.' + p] = !nf[j + '.' + p]; }
      }));
      if (typeof process !== "undefined" && process.env.MSDEBUG) console.log("attempt", attempt, JSON.stringify(flips), wrong);
      if (!wrong) return layout(f, flips, false);
      flips = nf;
    }
    throw new Error('could not fix wire polarity');
  }
  NP.msBuildFromSat = buildBoard;

  NP.addReduction({
    id: 'sat-minesweeper',
    from: 'sat',
    to: 'minesweeper',
    name: '3-SAT → Minesweeper',
    explain:
      '<p><b>Construction.</b> The board is a circuit drawn with mines. A <i>wire</i> is a row of hidden squares two apart with a "1" between each pair, so neighbours alternate mine / no mine and the whole wire carries one bit. ' +
      'Each variable is a long horizontal wire starting at its purple square (mine = true). Short wires branch off it (a hidden square with three "1"s around it copies the bit) and run to the clauses. ' +
      'A clause is a "3" that sees its three literal squares and two private slack squares. The slack squares hold at most two mines, so at least one literal square must hold a mine: at least one literal is true.</p>' +
      '<p><b>Crossings.</b> When a wire has to cross another variable\'s wire, it goes through a crossover built from three XOR gadgets (a "2" that sees the inputs, the output and two squares forced to be equal, so the number of mines among the inputs and output must be even): z = x ⊕ y, then x = z ⊕ y and y = z ⊕ x come out on the far sides.</p>' +
      '<p><b>Why it works.</b> Every consistent mine placement gives each variable square a value, and the clause numbers can only be met when each clause has a true literal. Read the assignment back from the purple squares.</p>' +
      '<p><b>About the walls.</b> Kaye\'s original proof (2000) uses the same idea without walls, with bigger gadgets. Here the dark squares are simply not part of the board, which keeps the gadgets small enough to click through.</p>',
    apply(f) {
      const inst = buildBoard(f);
      const map = [];
      const byOwner = new Map();
      const add = (owner, id) => { if (!owner) return; if (!byOwner.has(owner)) byOwner.set(owner, []); byOwner.get(owner).push(id); };
      inst.hOwner.forEach((o, h) => add(o, 'h' + h));
      for (const [cell, o] of inst.numOwner) add(o, 'k' + cell);
      for (let v = 0; v < f.numVars; v++) {
        const tg = (byOwner.get('var:' + v) || []).slice();
        f.clauses.forEach((cl, j) => cl.forEach((l, p) => { if (Math.abs(l) - 1 === v) tg.push(...(byOwner.get('lit:' + j + '.' + p) || [])); }));
        map.push({ src: ['x' + v], tgt: tg, note: f.varNames[v] + '\'s wire: its purple square is a mine exactly when ' + f.varNames[v] + ' is true, and every square along the wire follows it.' });
      }
      f.clauses.forEach((cl, j) => {
        map.push({ src: ['c' + j], tgt: byOwner.get('clause:' + j) || [], note: 'Clause ' + (j + 1) + ': the "3" sees the clause\'s literal squares plus two slack squares, so at least one literal square must be a mine.' });
        cl.forEach((l, p) => map.push({ src: ['l' + j + '.' + p], tgt: (byOwner.get('lit:' + j + '.' + p) || []).concat(['h' + inst.literalCells[j + '.' + p]]), note: 'The wire carrying ' + (l < 0 ? '¬' : '') + f.varNames[Math.abs(l) - 1] + ' into clause ' + (j + 1) + '. Its last square is a mine exactly when the literal is true.' }));
      });
      for (const [o, ids] of byOwner) if (o.startsWith('cross:')) map.push({ src: [], tgt: ids, note: 'A crossover: three XOR gadgets let one wire pass through another without the two bits mixing.' });
      return { inst, map };
    },
    forward(f, a, R) {
      const inst = R.inst;
      const fixed = new Array(inst.hidden.length).fill(null);
      inst.sources.forEach((h, v) => (fixed[h] = a[v] ? 1 : 0));
      const full = S.minesweeper(inst.hidden.length, inst.cons, fixed);
      if (!full) return null;
      const user = new Int8Array(inst.hidden.length).fill(-1);
      inst.sources.forEach((h) => (user[h] = full[h]));
      inst.slackCells.flat().forEach((h) => (user[h] = full[h]));
      const sol = withDeductions(inst, user);
      // anything still open (should not happen) gets the solver's value
      for (let h = 0; h < full.length; h++) if (sol.val[h] === -1) { sol.val[h] = full[h]; sol.user[h] = full[h]; }
      return sol;
    },
    back(f, R, sol) {
      return R.inst.sources.map((h) => sol.val[h] === 1);
    },
  });
})((globalThis.NP = globalThis.NP || {}));
