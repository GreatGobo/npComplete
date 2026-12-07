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
    // probe squares from a work list; after a forced square, only its neighbourhood is probed again
    const n = val.length;
    const queued = new Uint8Array(n);
    const work = [];
    for (let h = n - 1; h >= 0; h--) if (val[h] === -1 && inst.byHidden[h].length) { work.push(h); queued[h] = 1; }
    let pops = 0;
    while (work.length) {
      const h = work.pop();
      queued[h] = 0;
      if (val[h] !== -1) continue;
      for (const v of [1, 0]) {
        const trail = [h];
        val[h] = v;
        const ok = propagate(inst, val, inst.byHidden[h].slice(), trail);
        for (const x of trail) val[x] = -1;
        if (!ok) {
          val[h] = 1 - v;
          const got = [h];
          if (!propagate(inst, val, inst.byHidden[h].slice(), got)) return { val, contradiction: true };
          for (const x of got) for (const ci of inst.byHidden[x]) for (const y of inst.cons[ci].cells) {
            if (val[y] === -1 && !queued[y]) { queued[y] = 1; work.push(y); }
          }
          break;
        }
      }
      if ((++pops & 255) === 0 && Date.now() - t0 > (budgetMs || 400)) return { val, contradiction: false, partial: true };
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
      // a board built from a formula can be solved through the formula
      if (inst.formula) {
        const f = inst.formula, sat = S.sat(f.numVars, f.clauses);
        return sat ? NP.reductionById('sat-minesweeper').forward(f, sat, { inst }) : null;
      }
      const a = S.minesweeper(inst.hidden.length, inst.cons, null, 4e6, Date.now() + 4000);
      if (!a) return null;
      const user = Int8Array.from(a);
      return { user, val: Int8Array.from(a), auto: new Uint8Array(a.length), contradiction: false };
    },
    describe: (inst, sol) => sol.val.filter((v) => v === 1).length + ' mines',
  });

  // ------------------------------------------------------------ rendering
  // Boards are drawn on a canvas that only paints the visible squares, so even very large
  // boards stay smooth. Wheel or pinch to zoom, drag to pan; the view survives re-renders.
  const views = new WeakMap();
  NP.render.minesweeper = function (parent, inst, sol, chk, hooks) {
    hooks = hooks || {};
    const H = (tag, attrs, par, text) => NP.render.html(tag, attrs, par, text);
    const bar = H('div', { class: 'mzoom' }, parent);
    const view = H('div', { class: 'mview' }, parent);
    const canvas = H('canvas', {}, view);
    const tip = H('div', { class: 'mtip' }, view);
    const ctx = canvas.getContext('2d');
    let st = views.get(inst);
    let hl = new Set();
    const isVarSquare = (h) => inst.hTag && inst.hTag[h] && inst.hTag[h] !== 'slack';

    const button = (label, title, fn) => {
      const b = H('button', { type: 'button', title }, bar, label);
      b.onclick = (ev) => { ev.stopPropagation(); fn(); };
      return b;
    };
    button('−', 'Zoom out', () => zoomAt(view.clientWidth / 2, view.clientHeight / 2, 1 / 1.4));
    button('+', 'Zoom in', () => zoomAt(view.clientWidth / 2, view.clientHeight / 2, 1.4));
    button('Fit', 'Show the whole board', () => { fit(); draw(); });
    if (inst.sources) {
      H('span', { class: 'sep' }, bar, 'Go to');
      inst.sources.forEach((h, v) => button(inst.hTag[h], 'Centre the view on this variable', () => centreOn(inst.hidden[h], 22)));
    }
    H('span', { class: 'hint' }, bar, 'Scroll or pinch to zoom, drag to pan.');

    function size() {
      const dpr = window.devicePixelRatio || 1;
      const w = view.clientWidth || 600, h = view.clientHeight || 400;
      canvas.width = Math.round(w * dpr);
      canvas.height = Math.round(h * dpr);
      canvas.style.width = w + 'px';
      canvas.style.height = h + 'px';
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    }
    function fit() {
      const w = view.clientWidth || 600, h = view.clientHeight || 400;
      const s = Math.max(0.05, Math.min(w / inst.cols, h / inst.rows, 40));
      st = { s, ox: (w - inst.cols * s) / 2, oy: (h - inst.rows * s) / 2 };
      views.set(inst, st);
    }
    function centreOn(cell, s) {
      const r = Math.floor(cell / inst.cols), c = cell % inst.cols;
      st.s = s;
      st.ox = view.clientWidth / 2 - (c + 0.5) * s;
      st.oy = view.clientHeight / 2 - (r + 0.5) * s;
      draw();
    }
    function zoomAt(x, y, f) {
      const s2 = Math.max(0.05, Math.min(60, st.s * f));
      st.ox = x - ((x - st.ox) * s2) / st.s;
      st.oy = y - ((y - st.oy) * s2) / st.s;
      st.s = s2;
      draw();
    }

    const COL = { wall: '#2b313a', open: '#e9ecef', done: '#dcebdf', over: '#f6cfcf', hidden: '#c9d0d8', hiddenHi: '#f3f5f7', safe: '#f4f6f8', hl: '#f2a81d', varRing: '#8a5cc2' };
    const NUMC = ['#333', '#2563eb', '#15803d', '#dc2626', '#6d28d9', '#9a3412', '#0e7490', '#111', '#555'];
    function draw() {
      const w = view.clientWidth, h = view.clientHeight;
      if (!st || w < 10 || h < 10) return;
      ctx.fillStyle = '#20252c';
      ctx.fillRect(0, 0, w, h);
      const s = st.s;
      const c0 = Math.max(0, Math.floor(-st.ox / s)), c1 = Math.min(inst.cols - 1, Math.ceil((w - st.ox) / s));
      const r0 = Math.max(0, Math.floor(-st.oy / s)), r1 = Math.min(inst.rows - 1, Math.ceil((h - st.oy) / s));
      if (s < 4) {
        // far out: one pixel per square from a cached picture of the whole board
        ctx.imageSmoothingEnabled = s < 1;
        ctx.drawImage(overview(), st.ox, st.oy, inst.cols * s, inst.rows * s);
        ctx.imageSmoothingEnabled = true;
        drawMini(w, h);
        return;
      }
      const dim = hl.size > 0;
      const gap = s >= 6 ? 1 : 0;
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.font = '700 ' + Math.round(s * 0.62) + 'px ui-monospace, Menlo, Consolas, monospace';
      for (let r = r0; r <= r1; r++) {
        for (let c = c0; c <= c1; c++) {
          const i = r * inst.cols + c;
          const v = inst.grid[i];
          const x = st.ox + c * s, y = st.oy + r * s;
          if (v === -2) { ctx.fillStyle = COL.wall; ctx.fillRect(x, y, s, s); continue; }
          let id, lit = false;
          if (v >= 0) {
            id = 'k' + i;
            const con = inst.cons[inst.consByCell.get(i)];
            let m = 0, u = 0;
            for (const hh of con.cells) { if (sol.val[hh] === 1) m++; else if (sol.val[hh] === -1) u++; }
            ctx.fillStyle = chk.bad.has(id) ? COL.over : !u && m === v ? COL.done : COL.open;
            ctx.fillRect(x, y, s - gap, s - gap);
            if (s >= 7) { ctx.fillStyle = NUMC[v]; ctx.fillText(String(v), x + s / 2, y + s / 2 + 1); }
          } else {
            const hh = inst.hidIndex.get(i);
            id = 'h' + hh;
            const val = sol.val[hh];
            if (val === 0) { ctx.fillStyle = COL.safe; ctx.fillRect(x, y, s - gap, s - gap); }
            else {
              ctx.fillStyle = COL.hidden; ctx.fillRect(x, y, s - gap, s - gap);
              if (s >= 8) { ctx.fillStyle = COL.hiddenHi; ctx.fillRect(x, y, s - gap, Math.max(1, s * 0.15)); ctx.fillRect(x, y, Math.max(1, s * 0.15), s - gap); }
            }
            ctx.globalAlpha = sol.auto[hh] ? 0.65 : 1;
            if (val === 1) {
              ctx.fillStyle = '#c81e1e';
              if (s >= 7) { ctx.beginPath(); ctx.moveTo(x + s * 0.35, y + s * 0.2); ctx.lineTo(x + s * 0.75, y + s * 0.38); ctx.lineTo(x + s * 0.35, y + s * 0.55); ctx.fill(); ctx.fillRect(x + s * 0.32, y + s * 0.2, Math.max(1, s * 0.07), s * 0.6); }
              else ctx.fillRect(x + s * 0.2, y + s * 0.2, s * 0.6, s * 0.6);
            } else if (val === 0 && s >= 7) { ctx.fillStyle = '#9aa5b1'; ctx.fillRect(x + s * 0.45, y + s * 0.45, s * 0.1, s * 0.1); }
            ctx.globalAlpha = 1;
            if (isVarSquare(hh)) {
              ctx.strokeStyle = COL.varRing; ctx.lineWidth = Math.max(1.5, s * 0.14);
              ctx.strokeRect(x + ctx.lineWidth / 2, y + ctx.lineWidth / 2, s - gap - ctx.lineWidth, s - gap - ctx.lineWidth);
              if (s >= 12) { ctx.save(); ctx.font = '700 ' + Math.round(Math.max(9, s * 0.45)) + 'px system-ui, sans-serif'; ctx.fillStyle = COL.varRing; ctx.textAlign = 'left'; ctx.fillText(inst.hTag[hh], x + s + 2, y + s / 2); ctx.restore(); }
            }
          }
          lit = dim && hl.has(id);
          if (dim && !lit) { ctx.fillStyle = 'rgba(32,37,44,0.55)'; ctx.fillRect(x, y, s, s); }
          if (lit) { ctx.strokeStyle = COL.hl; ctx.lineWidth = Math.max(1.5, s * 0.18); ctx.strokeRect(x + 1, y + 1, s - 2, s - 2); }
        }
      }
      drawMini(w, h);
    }
    function drawMini(w, h) {
      const s = st.s;
      // small overview when zoomed in
      const total = inst.cols * s, totalH = inst.rows * s;
      if (total > w * 1.2 || totalH > h * 1.2) {
        const mw = Math.min(160, w * 0.3), mh = (mw * inst.rows) / inst.cols;
        const mx = w - mw - 8, my = h - mh - 8;
        ctx.fillStyle = 'rgba(255,255,255,0.85)'; ctx.fillRect(mx - 2, my - 2, mw + 4, mh + 4);
        ctx.drawImage(overview(), mx, my, mw, mh);
        ctx.strokeStyle = '#2f6fdf'; ctx.lineWidth = 2;
        ctx.strokeRect(mx + (-st.ox / total) * mw, my + (-st.oy / totalH) * mh, (w / total) * mw, (h / totalH) * mh);
      }
    }
    // one pixel per square; rebuilt when the marks or the highlight change
    let ov = null, ovSol = null, ovHl = null;
    function overview() {
      if (ov && ovSol === sol && ovHl === hl) return ov;
      ovSol = sol; ovHl = hl;
      if (!ov) { ov = document.createElement('canvas'); ov.width = inst.cols; ov.height = inst.rows; }
      const g = ov.getContext('2d');
      const img = g.createImageData(inst.cols, inst.rows);
      const px = img.data;
      const rgb = (hex) => [parseInt(hex.slice(1, 3), 16), parseInt(hex.slice(3, 5), 16), parseInt(hex.slice(5, 7), 16)];
      const C = { wall: rgb(COL.wall), open: rgb('#aab3bd'), done: rgb('#9cc9a8'), over: rgb('#e46a6a'), hidden: rgb('#e3e7ec'), mine: rgb('#d93b3b'), safe: rgb('#7f8a97'), v: rgb(COL.varRing), hl: rgb(COL.hl) };
      const dim = hl.size > 0;
      for (let i = 0; i < inst.grid.length; i++) {
        const v = inst.grid[i];
        let col, id = null;
        if (v === -2) col = C.wall;
        else if (v >= 0) {
          id = 'k' + i;
          if (chk.bad.has(id)) col = C.over;
          else {
            const con = inst.cons[inst.consByCell.get(i)];
            let m = 0, u = 0;
            for (const hh of con.cells) { if (sol.val[hh] === 1) m++; else if (sol.val[hh] === -1) u++; }
            col = !u && m === v ? C.done : C.open;
          }
        } else {
          const hh = inst.hidIndex.get(i);
          id = 'h' + hh;
          col = isVarSquare(hh) ? C.v : sol.val[hh] === 1 ? C.mine : sol.val[hh] === 0 ? C.safe : C.hidden;
        }
        let f = 1;
        if (dim && id !== null) { if (hl.has(id)) col = C.hl; else f = 0.35; }
        else if (dim) f = 0.6;
        const o = i * 4;
        px[o] = col[0] * f; px[o + 1] = col[1] * f; px[o + 2] = col[2] * f; px[o + 3] = 255;
      }
      g.putImageData(img, 0, 0);
      return ov;
    }
    function idAt(px, py) {
      const c = Math.floor((px - st.ox) / st.s), r = Math.floor((py - st.oy) / st.s);
      if (r < 0 || c < 0 || r >= inst.rows || c >= inst.cols) return null;
      const i = r * inst.cols + c, v = inst.grid[i];
      if (v === -2) return null;
      return v >= 0 ? 'k' + i : 'h' + inst.hidIndex.get(i);
    }
    const local = (ev) => { const b = canvas.getBoundingClientRect(); return [ev.clientX - b.left, ev.clientY - b.top]; };

    // pointer handling: drag pans, two fingers pinch, a press without movement clicks
    const pts = new Map();
    let moved = false, pinch = null, lastHover = null;
    canvas.addEventListener('pointerdown', (ev) => {
      canvas.setPointerCapture(ev.pointerId);
      pts.set(ev.pointerId, local(ev));
      moved = false;
      if (pts.size === 2) {
        const [a, b] = [...pts.values()];
        pinch = { d: Math.hypot(a[0] - b[0], a[1] - b[1]), s: st.s };
      }
    });
    canvas.addEventListener('pointermove', (ev) => {
      const p = local(ev);
      if (!pts.has(ev.pointerId)) {
        const id = idAt(p[0], p[1]);
        if (id !== lastHover) { lastHover = id; if (id && hooks.hover) hooks.hover(id); else if (!id && hooks.leave) hooks.leave(); }
        tip.textContent = id && id[0] === 'h' && isVarSquare(+id.slice(1)) ? inst.hTag[+id.slice(1)] + ': flag = true, safe = false' : '';
        tip.style.left = p[0] + 14 + 'px'; tip.style.top = p[1] + 10 + 'px';
        return;
      }
      const prev = pts.get(ev.pointerId);
      pts.set(ev.pointerId, p);
      if (pts.size === 2 && pinch) {
        const [a, b] = [...pts.values()];
        const d = Math.hypot(a[0] - b[0], a[1] - b[1]);
        const cx = (a[0] + b[0]) / 2, cy = (a[1] + b[1]) / 2;
        zoomAt(cx, cy, (pinch.s * d) / pinch.d / st.s);
        moved = true;
        return;
      }
      const dx = p[0] - prev[0], dy = p[1] - prev[1];
      if (Math.abs(dx) + Math.abs(dy) > 0) {
        if (moved || Math.hypot(dx, dy) > 3) moved = true;
        st.ox += dx; st.oy += dy;
        draw();
      }
    });
    const up = (ev) => {
      const p = pts.get(ev.pointerId);
      pts.delete(ev.pointerId);
      if (pts.size < 2) pinch = null;
      if (ev.type === 'pointerup' && p && !moved && ev.button === 0) {
        const id = idAt(p[0], p[1]);
if (id && hooks.click) hooks.click(id, ev);
      }
    };
    canvas.addEventListener('pointerup', up);
    canvas.addEventListener('pointercancel', up);
    canvas.addEventListener('pointerleave', () => { tip.textContent = ''; if (lastHover && hooks.leave) hooks.leave(); lastHover = null; });
    canvas.addEventListener('contextmenu', (ev) => {
      ev.preventDefault();
      const [x, y] = local(ev);
      const id = idAt(x, y);
      if (id && hooks.rightClick) hooks.rightClick(id);
    });
    canvas.addEventListener('wheel', (ev) => {
      ev.preventDefault();
      const [x, y] = local(ev);
      zoomAt(x, y, Math.exp(-ev.deltaY * (ev.ctrlKey ? 0.01 : 0.0018)));
    }, { passive: false });
    canvas.addEventListener('dblclick', (ev) => ev.preventDefault());

    parent._setHighlight = (ids) => { hl = ids; draw(); };
    parent._msIdAt = idAt;
    const start = () => {
      size();
      if (!st) fit();
      draw();
    };
    // the panel is attached to the page right after this returns
    requestAnimationFrame(start);
    if (typeof ResizeObserver !== 'undefined') new ResizeObserver(() => { if (st) { size(); draw(); } }).observe(view);

    if (inst.hTag && inst.hTag.some((t) => t && t !== 'slack')) {
      H('div', { class: 'legend' }, parent, 'Purple-framed squares are the variables: a flag means true. Set them and the wires fill themselves in; then settle the slack squares next to each clause "3". Right-click marks a square safe.');
    }
  };

  // ------------------------------------------------------------ 3-SAT -> Minesweeper
  // spacing: rows between variable buses, clause row below its bus, column room for a crossing wire / plain wire
  const LP = (NP.msLayout = { BH: 28, off: 14, cross: 12, plain: 2, gap: 0 });
  // terminal level t of a clause (bus positions): between bus t and t+1, chosen to minimise crossings
  function clauseLevel(cl, n) {
    const vars = cl.map((l) => Math.abs(l) - 1);
    let best = null;
    const lo = Math.min(...vars), hi = Math.max(...vars);
    for (let t = Math.max(0, lo); t <= Math.max(lo, hi - 1); t++) {
      const cost = vars.reduce((s, v) => s + (v <= t ? t - v : v - t - 1), 0);
      if (!best || cost < best.cost) best = { t, cost };
    }
    return Math.min(best.t, n - 1);
  }
  // order of the variable buses, top to bottom: fewest wires that cross a bus (each needs a wide
  // column), then fewest crossover gadgets. Exhaustive up to 7 variables, else swap-improvement.
  function busOrder(f) {
    const n = f.numVars;
    const cost = (order) => {
      const inv = [];
      order.forEach((v, u) => (inv[v] = u));
      let wide = 0, gadgets = 0;
      for (const cl of f.clauses) {
        const bc = cl.map((l) => inv[Math.abs(l) - 1]);
        const t = clauseLevel(bc.map((u) => u + 1), n);
        for (const u of bc) { const k = u <= t ? t - u : u - t - 1; if (k > 0) { wide++; gadgets += k; } }
      }
      return wide * 1000 + gadgets;
    };
    let best = [...Array(n).keys()], bestCost = cost(best);
    const deadline = Date.now() + 1500; // big formulas: settle for a good-enough order
    if (n <= 7) {
      const perm = (arr, k) => {
        if (k === arr.length) { const c = cost(arr); if (c < bestCost) { bestCost = c; best = arr.slice(); } return; }
        for (let i = k; i < arr.length; i++) { [arr[k], arr[i]] = [arr[i], arr[k]]; perm(arr, k + 1); [arr[k], arr[i]] = [arr[i], arr[k]]; }
      };
      perm([...Array(n).keys()], 0);
    } else {
      for (let improved = true; improved;) {
        improved = false;
        for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
          if (Date.now() > deadline) return best;
          const o = best.slice(); [o[i], o[j]] = [o[j], o[i]];
          const c = cost(o);
          if (c < bestCost) { bestCost = c; best = o; improved = true; }
        }
      }
    }
    return best;
  }
  // Board size without building it: the clause columns are planned exactly as in layout(), but
  // with the variables in their own order (layout() reorders them, which only makes it smaller).
  function boardSize(f) {
    const n = f.numVars;
    let x = 22;
    for (const cl0 of f.clauses) {
      const cl = cl0.map((l) => Math.sign(l) * Math.abs(l));
      const t = clauseLevel(cl, n);
      const above = [], below = [];
      cl.forEach((l, p) => ((Math.abs(l) - 1) <= t ? above : below).push(p));
      const ports = {};
      if (above.length) ports.N = above.shift();
      if (below.length) ports.S = below.shift();
      const rest = above.concat(below);
      if (rest.length) ports.W = rest.shift();
      if (rest.length) ports[ports.N === undefined ? 'N' : 'S'] = rest.shift();
      const crossesV = (v) => (v <= t ? t - v > 0 : v - t - 1 > 0);
      const hw = (p) => (p === undefined ? 0 : crossesV(Math.abs(cl[p]) - 1) ? LP.cross : LP.plain);
      if (ports.W !== undefined) x += hw(ports.W);
      x += x % 2;
      let cT = x + (ports.W !== undefined ? hw(ports.W) : 0) + Math.max(hw(ports.N), hw(ports.S), 4) + LP.gap;
      cT += cT % 2;
      x = cT + Math.max(hw(ports.N), hw(ports.S), 4) + LP.gap;
    }
    return { rows: Math.max(1, n - 1) * LP.BH + 3, cols: x };
  }
  NP.msBoardSize = boardSize;
  function layout(f, flips, calibrate) {
    const { BH } = LP;
    const b = new NP.MSBuilder();
    const n = f.numVars;
    const busRow = (v) => v * BH;
    // variables are drawn in the bus order that needs the fewest crossings; below, variable
    // numbers in clauses are bus positions
    const order = busOrder(f), inv = [];
    order.forEach((v, u) => (inv[v] = u));
    const cls = f.clauses.map((cl) => cl.map((l) => Math.sign(l) * (inv[Math.abs(l) - 1] + 1)));
    const plan = []; // per clause
    let x = 22;
    const crossings = []; // {bus, col}
    cls.forEach((cl, j) => {
      const t = clauseLevel(cl, n);
      const rowT = busRow(t) + LP.off;
      const above = [], below = [];
      cl.forEach((l, p) => ((Math.abs(l) - 1) <= t ? above : below).push(p));
      const ports = {};
      if (above.length) ports.N = above.shift();
      if (below.length) ports.S = below.shift();
      const rest = above.concat(below);
      if (rest.length) ports.W = rest.shift();
      if (rest.length) ports[ports.N === undefined ? 'N' : 'S'] = rest.shift();
      const crossesV = (v) => (v <= t ? t - v > 0 : v - t - 1 > 0);
      const hw = (p) => (p === undefined ? 0 : crossesV(Math.abs(cl[p]) - 1) ? LP.cross : LP.plain);
      if (ports.W !== undefined) x = x + hw(ports.W);
      x += x % 2;
      let cT = x + (ports.W !== undefined ? hw(ports.W) : 0) + Math.max(hw(ports.N), hw(ports.S), 4) + LP.gap;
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
      x = cT + Math.max(hw(ports.N), hw(ports.S), 4) + LP.gap;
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
      const r = busRow(v), owner = 'var:' + order[v];
      b.H(r, 0, owner, f.varNames[order[v]]);
      const taps = [];
      for (const pl of plan) for (const port of ['N', 'S', 'W']) {
        const inf = pl[port + 'info'];
        if (inf && inf.v === v) taps.push(inf.col);
      }
      const stops = taps.map((c) => ({ c, kind: 'tap' })).concat(crossByBus[v].map((c) => ({ c, kind: 'x' }))).sort((a, b2) => a.c - b2.c);
      let cur = [r, 0];
      for (const s of stops) {
        if (s.kind === 'tap') {
          b.chain([cur, [r, s.c]], owner);
          cur = [r, s.c];
        } else {
          const X = xo.get(v + ':' + s.c);
          b.chain([cur, X.W], owner);
          cur = X.E;
        }
      }
      b.chain([cur, [r, Math.max(cur[1] + 2, width - 2)]], owner);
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
        const segs = [];
        for (const u of inf.buses) {
          const X = xo.get(u + ':' + inf.col);
          const goingDown = inf.v <= pl.t;
          segs.push([cur, goingDown ? X.N : X.S]);
          cur = goingDown ? X.S : X.N;
        }
        segs.push(port === 'W' ? [cur, [pl.rowT, inf.col], target] : [cur, target]);
        // a polarity flip goes on the piece whose last stretch is longest
        const len = (sg) => { const a = sg[sg.length - 2], z = sg[sg.length - 1]; return Math.max(Math.abs(a[0] - z[0]), Math.abs(a[1] - z[1])); };
        let fi = segs.length - 1;
        segs.forEach((sg, i) => { if (len(sg) > len(segs[fi])) fi = i; });
        const flip = !!flips[pl.j + '.' + inf.p];
        segs.forEach((sg, i) => b.chain(sg, owner, flip && i === fi));
        portCells.push(target);
        pl[port + 'cell'] = target;
      }
      if (!calibrate) b.finishClause(cl, portCells, 'clause:' + pl.j);
      pl.slack = cl.slack;
    }
    const inst = b.build();
    // bookkeeping for mapping and solution translation
    inst.sources = f.varNames.map((_, v) => inst.keyToHidden(busRow(inv[v]) + ',0'));
    inst.formula = f;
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
      const d = NP.msDeduce(inst, fixed, 60000);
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
    // measured in Chromium: about 35 µs and 1.6 KB per hidden square; padded for slower machines
    estimate(f) {
      const { rows, cols } = boardSize(f);
      const hidden = Math.round(0.04 * rows * cols);
      return { seconds: hidden * 50e-6 + (f.numVars > 7 ? 1.5 : 0), mb: (hidden * 2000 + rows * cols * 6) / 1e6, size: 'a ' + rows.toLocaleString('en-US') + '×' + cols.toLocaleString('en-US') + ' board with about ' + hidden.toLocaleString('en-US') + ' hidden squares' };
    },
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
      // with the variable squares set, the wires fill themselves in; then each clause's slack
      // squares take whatever the "3" still needs
      const user = new Int8Array(inst.hidden.length).fill(-1);
      inst.sources.forEach((h, v) => (user[h] = a[v] ? 1 : 0));
      let d = NP.msDeduce(inst, user, 60000);
      if (d.contradiction) return null;
      inst.slackCells.forEach((sl) => {
        const con = inst.cons[inst.byHidden[sl[0]].find((ci) => inst.cons[ci].count === 3 && inst.cons[ci].cells.includes(sl[1]))];
        const mines = con.cells.filter((h) => !sl.includes(h) && d.val[h] === 1).length;
        const need = con.count - mines;
        user[sl[0]] = need >= 1 ? 1 : 0;
        user[sl[1]] = need >= 2 ? 1 : 0;
      });
      d = NP.msDeduce(inst, user, 60000);
      let val = d.val;
      if (d.contradiction || val.some((v) => v === -1)) {
        const full = S.minesweeper(inst.hidden.length, inst.cons, Array.from(user, (v) => (v === -1 ? null : v)));
        if (!full) return null;
        val = Int8Array.from(full);
      }
      const auto = new Uint8Array(user.length);
      for (let h = 0; h < user.length; h++) if (user[h] === -1) auto[h] = 1;
      return { user, val: Int8Array.from(val), auto, contradiction: false };
    },
    back(f, R, sol) {
      return R.inst.sources.map((h) => sol.val[h] === 1);
    },
  });
})((globalThis.NP = globalThis.NP || {}));
