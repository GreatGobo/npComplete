// Latin squares and Sudoku of any size, with reductions
//   Exact Cover → Latin Square   (gadgets in a "triangle partition", then a Ryser-style embedding)
//   Latin Square → Sudoku        (Yato–Seta: n copies of the square inside an n²×n² Sudoku)
//   Sudoku → Exact Cover         (one set per possible digit in a square)
(function (NP) {
  'use strict';
  const h = (...a) => NP.render.html(...a);

  // ------------------------------------------------------------ grids
  // A grid is N×N with values 0 (empty) or 1..N, row by row. `box` is the box size (0 = no boxes).
  const cellId = (N, i) => 'c' + Math.floor(i / N) + '.' + (i % N);
  function parseGrid(text, what) {
    const rows = text.replace(/#.*/g, '').split('\n').map((l) => l.trim()).filter(Boolean);
    const N = rows.length;
    if (N < 1) throw new Error('Write the grid as rows of numbers, using . for empty squares.');
    const vals = new Uint16Array(N * N);
    rows.forEach((row, r) => {
      let toks = row.replace(/[|]/g, ' ').split(/\s+/).filter(Boolean);
      if (toks.length !== N && N <= 9) toks = row.replace(/\s|\|/g, '').split('');
      if (toks.length !== N) throw new Error(what + ': row ' + (r + 1) + ' has ' + toks.length + ' squares, but there are ' + N + ' rows. The grid must be square.');
      toks.forEach((t, c) => {
        if (/^[.0_-]$/.test(t)) return;
        const d = +t;
        if (!/^\d+$/.test(t) || d < 1 || d > N) throw new Error('Can\'t read "' + t + '" in row ' + (r + 1) + '. Use 1–' + N + ' or . for empty.');
        vals[r * N + c] = d;
      });
    });
    return { N, vals };
  }
  const gridToText = (N, vals) => Array.from({ length: N }, (_, r) => Array.from(vals.subarray ? vals.subarray(r * N, r * N + N) : vals.slice(r * N, r * N + N)).map((d) => d || '.').join(' ')).join('\n');

  // squares that clash with another square in the same row, column or box
  function clashes(N, box, sol) {
    const bad = new Set();
    const seen = new Int32Array(N + 1);
    let stamp = 0;
    const scan = (cells) => {
      stamp++;
      // first pass: remember one square per digit; second pass flags repeats
      const first = new Map();
      for (const i of cells) {
        const d = sol[i];
        if (!d) continue;
        if (seen[d] === stamp) { bad.add(cellId(N, i)); bad.add(cellId(N, first.get(d))); } else { seen[d] = stamp; first.set(d, i); }
      }
    };
    const idx = new Int32Array(N);
    for (let r = 0; r < N; r++) { for (let c = 0; c < N; c++) idx[c] = r * N + c; scan(idx); }
    for (let c = 0; c < N; c++) { for (let r = 0; r < N; r++) idx[r] = r * N + c; scan(idx); }
    if (box) for (let br = 0; br < N; br += box) for (let bc = 0; bc < N; bc += box) {
      let k = 0;
      for (let r = br; r < br + box; r++) for (let c = bc; c < bc + box; c++) idx[k++] = r * N + c;
      scan(idx);
    }
    return bad;
  }
  function gridCheck(N, box, givens, sol) {
    const bad = clashes(N, box, sol);
    let empty = 0;
    for (let i = 0; i < sol.length; i++) if (!sol[i]) empty++;
    let ok = !bad.size && !empty;
    for (let i = 0; ok && i < givens.length; i++) if (givens[i] && givens[i] !== sol[i]) ok = false;
    let msg = empty ? empty + ' empty square' + (empty > 1 ? 's' : '') : 'Grid full';
    if (bad.size) msg += ', ' + bad.size + ' clashing';
    return { ok, msg, bad };
  }
  // Solve by exact cover over the empty squares only: "square filled", "row has d",
  // "column has d", "box has d". Picking the most constrained element first does naked and
  // hidden singles for free.
  function* gridLive(N, box, givens, watch, limit) {
    const sol = givens.slice();
    if (clashes(N, box, sol).size) return null;
    const unitsOf = (i) => {
      const r = Math.floor(i / N), c = i % N;
      const u = [r, N + c];
      if (box) u.push(2 * N + Math.floor(r / box) * (N / box) + Math.floor(c / box));
      return u;
    };
    const nU = box ? 3 * N : 2 * N;
    const used = new Uint8Array(nU * (N + 1));
    for (let i = 0; i < sol.length; i++) if (sol[i]) for (const u of unitsOf(i)) used[u * (N + 1) + sol[i]] = 1;
    const blanks = [];
    for (let i = 0; i < sol.length; i++) if (!sol[i]) blanks.push(i);
    const elIdx = new Map();
    const el = (key) => { if (!elIdx.has(key)) elIdx.set(key, elIdx.size); return elIdx.get(key); };
    const sets = [], meaning = [];
    blanks.forEach((i, b) => {
      const us = unitsOf(i);
      el('s' + b);
      for (let d = 1; d <= N; d++) {
        if (us.some((u) => used[u * (N + 1) + d])) continue;
        sets.push({ items: [el('s' + b)].concat(us.map((u) => el(u + ':' + d))) });
        meaning.push([i, d]);
      }
    });
    // every unit must receive each missing digit: those elements were created above only when
    // some square can take the digit, so add the missing ones explicitly (they make it fail fast)
    for (let u = 0; u < nU; u++) for (let d = 1; d <= N; d++) {
      if (used[u * (N + 1) + d]) continue;
      // only units that actually have an empty square need the digit
      el(u + ':' + d);
    }
    const gen = NP.solvers.coverLive(elIdx.size, sets, Infinity, true, limit || 3e5, watch);
    watch.view = () => {
      const out = givens.slice();
      if (watch.peek) for (const k of watch.peek()) out[meaning[k][0]] = meaning[k][1];
      return out;
    };
    const pick = yield* gen;
    if (!pick) return null;
    pick.forEach((on, k) => { if (on) sol[meaning[k][0]] = meaning[k][1]; });
    return sol;
  }
  NP.solvers.gridLive = gridLive;

  // ------------------------------------------------------------ drawing
  // Small grids are HTML; big ones go on a zoomable canvas (wheel/pinch to zoom, drag to pan).
  const views = new WeakMap();
  function renderGrid(parent, N, box, givens, sol, chk, hooks, viewKey) {
    hooks = hooks || {};
    if (N <= 16) {
      const px = N <= 4 ? 56 : N <= 9 ? 40 : 30;
      const g = h('div', { class: 'sudoku', style: 'grid-template-columns: repeat(' + N + ', ' + px + 'px); grid-auto-rows: ' + px + 'px; font-size: ' + Math.round(px * 0.48) + 'px' }, parent);
      for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
        const i = r * N + c, id = 'c' + r + '.' + c;
        const cls = 'sq' + (givens[i] ? ' given' : '') + (chk.bad.has(id) ? ' bad' : '') +
          (box && c % box === box - 1 && c < N - 1 ? ' br' : '') + (box && r % box === box - 1 && r < N - 1 ? ' bb' : '');
        h('div', { class: cls, 'data-el': id }, g, sol[i] ? String(sol[i]) : '');
      }
      return;
    }
    const bar = h('div', { class: 'mzoom' }, parent);
    const view = h('div', { class: 'mview gridview' }, parent);
    const canvas = h('canvas', {}, view);
    const ctx = canvas.getContext('2d');
    let st = views.get(viewKey);
    let hl = new Set();
    const button = (label, title, fn) => { const b = h('button', { type: 'button', title }, bar, label); b.onclick = (ev) => { ev.stopPropagation(); fn(); }; };
    button('−', 'Zoom out', () => zoomAt(view.clientWidth / 2, view.clientHeight / 2, 1 / 1.4));
    button('+', 'Zoom in', () => zoomAt(view.clientWidth / 2, view.clientHeight / 2, 1.4));
    button('Fit', 'Show the whole grid', () => { fit(); draw(); });
    let blankCount = 0;
    for (let i = 0; i < givens.length; i++) if (!givens[i]) blankCount++;
    if (blankCount && blankCount < givens.length / 4) {
      let k = 0;
      button('Next empty', 'Centre the view on the next square that is not given', () => {
        for (let t = 0; t < givens.length; t++) { k = (k + 1) % givens.length; if (!givens[k]) break; }
        centreOn(k, 30);
      });
    }
    h('span', { class: 'hint' }, bar, 'Scroll or pinch to zoom, drag to pan.');
    function size() {
      const dpr = window.devicePixelRatio || 1;
      const w = view.clientWidth || 600, hh = view.clientHeight || 400;
      canvas.width = Math.round(w * dpr); canvas.height = Math.round(hh * dpr);
      canvas.style.width = w + 'px'; canvas.style.height = hh + 'px';
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    }
    function fit() {
      const w = view.clientWidth || 600, hh = view.clientHeight || 400;
      const s = Math.max(0.02, Math.min(w / N, hh / N, 40));
      st = { s, ox: (w - N * s) / 2, oy: (hh - N * s) / 2 };
      views.set(viewKey, st);
    }
    function centreOn(i, s) {
      const r = Math.floor(i / N), c = i % N;
      st.s = s; st.ox = view.clientWidth / 2 - (c + 0.5) * s; st.oy = view.clientHeight / 2 - (r + 0.5) * s;
      draw();
    }
    function zoomAt(x, y, f) {
      const s2 = Math.max(0.02, Math.min(80, st.s * f));
      st.ox = x - ((x - st.ox) * s2) / st.s; st.oy = y - ((y - st.oy) * s2) / st.s; st.s = s2;
      draw();
    }
    const hue = (d) => Math.round((360 * (d - 1)) / N);
    function draw() {
      const w = view.clientWidth, hh = view.clientHeight;
      if (!st || w < 10 || hh < 10) return;
      ctx.fillStyle = '#20252c'; ctx.fillRect(0, 0, w, hh);
      const s = st.s;
      if (s < 5) {
        ctx.imageSmoothingEnabled = s < 1;
        ctx.drawImage(overview(), st.ox, st.oy, N * s, N * s);
        ctx.imageSmoothingEnabled = true;
        return;
      }
      const c0 = Math.max(0, Math.floor(-st.ox / s)), c1 = Math.min(N - 1, Math.ceil((w - st.ox) / s));
      const r0 = Math.max(0, Math.floor(-st.oy / s)), r1 = Math.min(N - 1, Math.ceil((hh - st.oy) / s));
      const digits = String(N).length;
      const showText = s >= 6 + 5 * digits;
      ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
      ctx.font = '600 ' + Math.round(Math.min(s * 0.55, (s * 1.5) / digits)) + 'px ui-monospace, Menlo, Consolas, monospace';
      const dim = hl.size > 0;
      for (let r = r0; r <= r1; r++) for (let c = c0; c <= c1; c++) {
        const i = r * N + c, d = sol[i], x = st.ox + c * s, y = st.oy + r * s, id = 'c' + r + '.' + c;
        const bad = chk.bad.has(id);
        ctx.fillStyle = bad ? '#f6cfcf' : givens[i] ? 'hsl(' + hue(d) + ',30%,88%)' : d ? 'hsl(' + hue(d) + ',85%,80%)' : '#ffffff';
        ctx.fillRect(x, y, s - 1, s - 1);
        if (showText && d) { ctx.fillStyle = givens[i] ? '#3c4550' : '#1d4ed8'; ctx.fillText(String(d), x + s / 2, y + s / 2 + 1); }
        if (!givens[i] && !showText) { ctx.strokeStyle = '#1d4ed8'; ctx.lineWidth = 1; ctx.strokeRect(x + 1.5, y + 1.5, s - 4, s - 4); }
        const lit = dim && hl.has(id);
        if (dim && !lit) { ctx.fillStyle = 'rgba(32,37,44,0.5)'; ctx.fillRect(x, y, s, s); }
        if (lit) { ctx.strokeStyle = '#f2a81d'; ctx.lineWidth = Math.max(1.5, s * 0.15); ctx.strokeRect(x + 1, y + 1, s - 3, s - 3); }
      }
      if (box && s * box >= 6) {
        ctx.strokeStyle = '#20252c'; ctx.lineWidth = Math.max(1, Math.min(3, s / 6));
        ctx.beginPath();
        for (let k = Math.ceil(c0 / box) * box; k <= c1 + 1; k += box) { const x = st.ox + k * s - 0.5; ctx.moveTo(x, st.oy + r0 * s); ctx.lineTo(x, st.oy + (r1 + 1) * s); }
        for (let k = Math.ceil(r0 / box) * box; k <= r1 + 1; k += box) { const y = st.oy + k * s - 0.5; ctx.moveTo(st.ox + c0 * s, y); ctx.lineTo(st.ox + (c1 + 1) * s, y); }
        ctx.stroke();
      }
    }
    let ov = null, ovSol = null, ovHl = null;
    function overview() {
      if (ov && ovSol === sol && ovHl === hl) return ov;
      ovSol = sol; ovHl = hl;
      if (!ov) { ov = document.createElement('canvas'); ov.width = N; ov.height = N; }
      const g = ov.getContext('2d');
      const img = g.createImageData(N, N);
      const px = img.data;
      // colour by digit, so the structure of the square shows; empty squares are black, filled ones bright
      const pal = new Uint8Array(3 * (N + 1));
      for (let d = 1; d <= N; d++) {
        const hh = (6 * (d - 1)) / N, k = Math.floor(hh), f = hh - k;
        const rgb = [[1, f, 0], [1 - f, 1, 0], [0, 1, f], [0, 1 - f, 1], [f, 0, 1], [1, 0, 1 - f]][k % 6];
        for (let t = 0; t < 3; t++) pal[3 * d + t] = 120 + rgb[t] * 110;
      }
      const dim = hl.size > 0;
      for (let i = 0; i < N * N; i++) {
        const d = sol[i], o = 4 * i;
        let R, G, B;
        if (!givens[i]) { if (d) { R = 37; G = 99; B = 235; } else { R = 0; G = 0; B = 0; } } else { R = pal[3 * d]; G = pal[3 * d + 1]; B = pal[3 * d + 2]; }
        if (dim) {
          const id = 'c' + Math.floor(i / N) + '.' + (i % N);
          if (hl.has(id)) { R = 242; G = 168; B = 29; } else { R *= 0.4; G *= 0.4; B *= 0.4; }
        }
        px[o] = R; px[o + 1] = G; px[o + 2] = B; px[o + 3] = 255;
      }
      g.putImageData(img, 0, 0);
      return ov;
    }
    function idAt(px, py) {
      const c = Math.floor((px - st.ox) / st.s), r = Math.floor((py - st.oy) / st.s);
      if (r < 0 || c < 0 || r >= N || c >= N) return null;
      return 'c' + r + '.' + c;
    }
    const local = (ev) => { const b = canvas.getBoundingClientRect(); return [ev.clientX - b.left, ev.clientY - b.top]; };
    const pts = new Map();
    let moved = false, pinch = null, lastHover = null;
    canvas.addEventListener('pointerdown', (ev) => {
      canvas.setPointerCapture(ev.pointerId);
      pts.set(ev.pointerId, local(ev));
      moved = false;
      if (pts.size === 2) { const [a, b] = [...pts.values()]; pinch = { d: Math.hypot(a[0] - b[0], a[1] - b[1]), s: st.s }; }
    });
    canvas.addEventListener('pointermove', (ev) => {
      const p = local(ev);
      if (!pts.has(ev.pointerId)) {
        const id = idAt(p[0], p[1]);
        if (id !== lastHover) { lastHover = id; if (id && hooks.hover) hooks.hover(id); else if (!id && hooks.leave) hooks.leave(); }
        return;
      }
      const prev = pts.get(ev.pointerId);
      pts.set(ev.pointerId, p);
      if (pts.size === 2 && pinch) {
        const [a, b] = [...pts.values()];
        zoomAt((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, (pinch.s * Math.hypot(a[0] - b[0], a[1] - b[1])) / pinch.d / st.s);
        moved = true;
        return;
      }
      const dx = p[0] - prev[0], dy = p[1] - prev[1];
      if (Math.abs(dx) + Math.abs(dy) > 0) { if (moved || Math.hypot(dx, dy) > 3) moved = true; st.ox += dx; st.oy += dy; draw(); }
    });
    const up = (ev) => {
      const p = pts.get(ev.pointerId);
      pts.delete(ev.pointerId);
      if (pts.size < 2) pinch = null;
      if (ev.type === 'pointerup' && p && !moved && ev.button === 0) { const id = idAt(p[0], p[1]); if (id && hooks.click) hooks.click(id, ev); }
    };
    canvas.addEventListener('pointerup', up);
    canvas.addEventListener('pointercancel', up);
    canvas.addEventListener('pointerleave', () => { if (lastHover && hooks.leave) hooks.leave(); lastHover = null; });
    canvas.addEventListener('contextmenu', (ev) => { ev.preventDefault(); const [x, y] = local(ev); const id = idAt(x, y); if (id && hooks.rightClick) hooks.rightClick(id); });
    canvas.addEventListener('wheel', (ev) => { ev.preventDefault(); const [x, y] = local(ev); zoomAt(x, y, Math.exp(-ev.deltaY * (ev.ctrlKey ? 0.01 : 0.0018))); }, { passive: false });
    parent._setHighlight = (ids) => { hl = ids; draw(); };
    requestAnimationFrame(() => { size(); if (!st) fit(); draw(); });
    if (typeof ResizeObserver !== 'undefined') new ResizeObserver(() => { if (st) { size(); draw(); } }).observe(view);
  }

  // click cycles an empty square through the digits; right-click clears it
  function gridClick(N, givens, sol, el, clear) {
    const m = el.match(/^c(\d+)\.(\d+)$/);
    if (!m) return null;
    const i = +m[1] * N + +m[2];
    if (givens[i]) return null;
    const out = sol.slice();
    out[i] = clear ? 0 : (out[i] + 1) % (N + 1);
    return out;
  }
  const countGivens = (g) => { let k = 0; for (let i = 0; i < g.length; i++) if (g[i]) k++; return k; };

  // a random Latin square of order n: a shuffled cyclic square
  function randomLatin(n) {
    const rp = NP.shuffle([...Array(n).keys()]), cp = NP.shuffle([...Array(n).keys()]), sp = NP.shuffle([...Array(n).keys()]);
    const sq = new Uint16Array(n * n);
    for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) sq[r * n + c] = sp[(rp[r] + cp[c]) % n] + 1;
    return sq;
  }

  // ============================================================ Latin Square
  NP.addProblem({
    id: 'latin',
    name: 'Latin Square',
    question: 'Can you fill the grid so that every row and every column has each number exactly once?',
    about: 'Click an empty square to cycle its number; right-click clears it. Clashing numbers turn red. Unlike Sudoku there are no boxes, but the grid can be any size.',
    presets: [
      { name: '3×3, 3 givens', text: '1 . .\n. . 2\n. 3 .' },
      { name: '4×4, 5 givens', text: '1 . . .\n. . 3 .\n. 4 . 1\n. . . 2' },
      { name: '5×5, 6 givens', text: '1 2 . . .\n. . . . 1\n. . 3 . .\n. . . 4 .\n. . . . .' },
      { name: 'Impossible 4×4', text: '1 . . .\n. 1 . .\n. . 1 .\n. . . 2' },
    ],
    parse(text) { const g = parseGrid(text, 'Latin square'); return { N: g.N, givens: g.vals }; },
    toText: (inst) => gridToText(inst.N, inst.givens),
    stats: (inst) => inst.N + '×' + inst.N + ', ' + countGivens(inst.givens) + ' givens',
    random() {
      const n = NP.randInt(3, 5);
      const sq = randomLatin(n);
      const keep = new Set(NP.shuffle([...Array(n * n).keys()]).slice(0, NP.randInt(n, 2 * n - 1)));
      return { N: n, givens: sq.map((d, i) => (keep.has(i) ? d : 0)) };
    },
    emptySol: (inst) => inst.givens.slice(),
    click: (inst, sol, el) => gridClick(inst.N, inst.givens, sol, el, false),
    rightClick: (inst, sol, el) => gridClick(inst.N, inst.givens, sol, el, true),
    check: (inst, sol) => gridCheck(inst.N, 0, inst.givens, sol),
    solve(inst) { return NP.drain(this.live(inst, {})); },
    live: (inst, watch) => gridLive(inst.N, 0, inst.givens, watch),
    describe: (inst, sol) => (inst.N <= 6 ? Array.from({ length: inst.N }, (_, r) => Array.from(sol.slice(r * inst.N, r * inst.N + inst.N)).join('')).join(' / ') : 'all ' + inst.N * inst.N + ' squares filled'),
    render(parent, inst, sol, chk, hooks) {
      renderGrid(parent, inst.N, 0, inst.givens, sol, chk, hooks, inst);
      if (inst.legend) h('div', { class: 'legend' }, parent, inst.legend);
    },
  });

  // ============================================================ Sudoku (n²×n²)
  NP.addProblem({
    id: 'sudoku',
    name: 'Sudoku',
    question: 'Can you fill the grid so that every row, column and box has each number once?',
    about: 'Any size n²×n²: 4×4 with 2×2 boxes, 9×9 with 3×3 boxes, 16×16 and up. Click an empty square to cycle its number; right-click clears it. Clashing numbers turn red.',
    presets: [
      { name: '4×4, 6 givens', text: '1 . . 4\n. . 2 .\n. 3 . .\n2 . . 3' },
      { name: '4×4, 4 givens', text: '. 2 . .\n. . . 1\n4 . . .\n. . 3 .' },
      { name: '9×9 classic', text: '5 3 . . 7 . . . .\n6 . . 1 9 5 . . .\n. 9 8 . . . . 6 .\n8 . . . 6 . . . 3\n4 . . 8 . 3 . . 1\n7 . . . 2 . . . 6\n. 6 . . . . 2 8 .\n. . . 4 1 9 . . 5\n. . . . 8 . . 7 9' },
      { name: 'Impossible 4×4', text: '1 2 . .\n. . . 3\n. . . .\n. . . .' },
    ],
    parse(text) {
      const g = parseGrid(text, 'Sudoku');
      const n = Math.round(Math.sqrt(g.N));
      if (n * n !== g.N) throw new Error('A Sudoku has a square number of rows (4, 9, 16, …); this one has ' + g.N + '.');
      return { n, N: g.N, givens: g.vals };
    },
    toText: (inst) => gridToText(inst.N, inst.givens),
    stats: (inst) => inst.N + '×' + inst.N + ', ' + countGivens(inst.givens) + ' givens',
    random() {
      // a shuffled pattern grid with a few givens kept
      const n = NP.rand() < 0.6 ? 2 : 3, N = n * n;
      const dig = NP.shuffle([...Array(N).keys()]);
      const g = new Uint16Array(N * N);
      for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) g[r * N + c] = dig[(n * (r % n) + Math.floor(r / n) + c) % N] + 1;
      const keep = new Set(NP.shuffle([...Array(N * N).keys()]).slice(0, n === 2 ? NP.randInt(4, 6) : NP.randInt(30, 36)));
      return { n, N, givens: g.map((d, i) => (keep.has(i) ? d : 0)) };
    },
    emptySol: (inst) => inst.givens.slice(),
    click: (inst, sol, el) => gridClick(inst.N, inst.givens, sol, el, false),
    rightClick: (inst, sol, el) => gridClick(inst.N, inst.givens, sol, el, true),
    check: (inst, sol) => gridCheck(inst.N, inst.n, inst.givens, sol),
    solve(inst) { return NP.drain(this.live(inst, {})); },
    live: (inst, watch) => gridLive(inst.N, inst.n, inst.givens, watch),
    describe: (inst, sol) => (inst.N <= 4 ? Array.from({ length: inst.N }, (_, r) => Array.from(sol.slice(r * inst.N, r * inst.N + inst.N)).map((d) => d || '.').join('')).join(' / ') : 'all ' + inst.N * inst.N + ' squares filled'),
    render(parent, inst, sol, chk, hooks) {
      renderGrid(parent, inst.N, inst.n, inst.givens, sol, chk, hooks, inst);
      if (inst.legend) h('div', { class: 'legend' }, parent, inst.legend);
    },
  });

  // ============================================================ Sudoku → Exact Cover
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
      const N = sd.N, n = sd.n;
      if (N > 9) throw new Error('A ' + N + '×' + N + ' Sudoku would make ' + N * N * N + ' sets; this converter stops at 9×9.');
      const boxOf = (r, c) => Math.floor(r / n) * n + Math.floor(c / n);
      const elems = [], eIdx = new Map();
      const add = (name) => { eIdx.set(name, elems.length); elems.push(name); };
      for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) add('r' + (r + 1) + 'c' + (c + 1));
      for (const kind of ['r', 'c', 'b']) for (let a = 0; a < N; a++) for (let d = 1; d <= N; d++) add(kind + (a + 1) + 'd' + d);
      const sets = [], setOf = {}, map = [];
      for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) {
        const i = r * N + c, ids = [];
        for (let d = 1; d <= N; d++) {
          if (sd.givens[i] && sd.givens[i] !== d) continue;
          setOf[i + ':' + d] = sets.length;
          ids.push('s' + sets.length);
          sets.push({ name: 'r' + (r + 1) + 'c' + (c + 1) + '=' + d, items: [eIdx.get('r' + (r + 1) + 'c' + (c + 1)), eIdx.get('r' + (r + 1) + 'd' + d), eIdx.get('c' + (c + 1) + 'd' + d), eIdx.get('b' + (boxOf(r, c) + 1) + 'd' + d)] });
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
      sol.forEach((s, k) => { if (!s) return; const m = R.inst.sets[k].name.match(/^r(\d+)c(\d+)=(\d+)$/); out[(+m[1] - 1) * sd.N + (+m[2] - 1)] = +m[3]; });
      return out;
    },
  });

  // ============================================================ Latin Square → Sudoku (Yato–Seta)
  // Square (r, c) of the n²×n² Sudoku, with r = n·r1 + r2 and c = n·c1 + c2, holds the pair
  // (x, y) = digit n·x + y + 1, where x = (r2 + c1) mod n. Where x ≠ 0 the square is given with
  // y = (r1 + c2) mod n. Where x = 0 it is a copy of square (r1, c2) of the Latin square — there
  // are n copies, one for each c1.
  NP.addReduction({
    id: 'latin-sudoku',
    from: 'latin',
    to: 'sudoku',
    name: 'Latin Square → Sudoku',
    explain:
      '<p><b>Construction</b> (Yato and Seta). A Latin square of order n becomes a Sudoku of size n²×n² with n×n boxes. Think of each digit as a pair (x, y) with x and y from 0 to n−1. ' +
      'Most squares are given: their x and y follow a fixed pattern that is already a valid Sudoku. ' +
      'The squares whose x would be 0 form n scattered copies of the Latin square, written with the digits 1…n; there the Latin square\'s givens are given and its empty squares stay empty.</p>' +
      '<p><b>Why it works.</b> Every row, column and box already holds every digit with x ≠ 0, so the empty squares must take digits 1…n, and inside each copy the Sudoku rules say exactly "each row and column of the Latin square has each number once". ' +
      'So the Sudoku can be finished exactly when the Latin square can. Carrying back reads the first copy.</p>',
    estimate(L) {
      const N = L.N * L.N, cells = N * N;
      return { seconds: cells * 1.2e-6, mb: (cells * 24) / 1e6, size: 'a ' + N + '×' + N + ' Sudoku (' + cells.toLocaleString('en-US') + ' squares)' };
    },
    apply(L) {
      const n = L.N, N = n * n;
      if (n > 48) throw new Error('A Latin square of order ' + n + ' would give a ' + N + '×' + N + ' Sudoku (' + (N * N).toLocaleString('en-US') + ' squares); this converter stops at order 48.');
      const g = new Uint16Array(N * N);
      for (let r1 = 0; r1 < n; r1++) for (let r2 = 0; r2 < n; r2++) for (let c1 = 0; c1 < n; c1++) for (let c2 = 0; c2 < n; c2++) {
        const x = (r2 + c1) % n, i = (n * r1 + r2) * N + n * c1 + c2;
        g[i] = x ? n * x + ((r1 + c2) % n) + 1 : L.givens[r1 * n + c2];
      }
      const inst = { n, N, givens: g, legend: 'The squares of the Latin square\'s ' + n + ' copies take the digits 1–' + n + '. ' + (N > 16 ? 'Black dots in the overview are the empty squares; zoom in to fill them.' : '') };
      const map = [];
      const big = n * n > 64 * 4;
      for (let r1 = 0; r1 < n; r1++) for (let c2 = 0; c2 < n; c2++) {
        if (big && L.givens[r1 * n + c2]) continue;
        const tgt = [];
        for (let c1 = 0; c1 < n; c1++) { const r2 = (n - c1) % n; tgt.push('c' + (n * r1 + r2) + '.' + (n * c1 + c2)); }
        map.push({ src: ['c' + r1 + '.' + c2], tgt, note: 'Square ' + (r1 + 1) + ',' + (c2 + 1) + ' appears ' + n + ' times in the Sudoku, once in each copy.' + (L.givens[r1 * n + c2] ? ' It is given.' : '') });
      }
      return { inst, map };
    },
    forward(L, sol, R) {
      const n = L.N, N = n * n, out = R.inst.givens.slice();
      for (let r1 = 0; r1 < n; r1++) for (let c1 = 0; c1 < n; c1++) for (let c2 = 0; c2 < n; c2++) {
        const r2 = (n - c1) % n;
        out[(n * r1 + r2) * N + n * c1 + c2] = sol[r1 * n + c2];
      }
      return out;
    },
    back(L, R, sol) {
      const n = L.N, N = n * n, out = L.givens.slice();
      for (let r1 = 0; r1 < n; r1++) for (let c2 = 0; c2 < n; c2++) out[r1 * n + c2] = sol[n * r1 * N + c2];
      return out;
    },
  });

  // ============================================================ Exact Cover → Latin Square
  // Step 1: a bipartite graph whose vertices carry lists of colours; colour the edges so that
  // every vertex sees each colour of its list exactly once (an edge may use a colour only if both
  // ends list it). This is "triangle partition of a tripartite graph" with the colours as the
  // third part, which is exactly what is left to do in a partly filled Latin square.
  // Step 2: embed it in a partial Latin square whose empty squares are the edges.
  //
  // Gadgets. Set j is a vertex S_j whose list is a cycle of colours c0 c1 … ; every edge of S_j
  // may use only (c_k, c_k+1), so S_j has exactly two colourings: all "first" (the set is
  // picked) or all "second". Element e has a checker u_e whose list is {T_e, F_je for each set j
  // containing e}: S_j's edge to it is T_e when picked and F_je otherwise, and one more edge to a
  // partner u'_e (which never lists T_e) carries the missing F. So exactly one picked set may
  // contain e. The rest of S_j's cycle is mirrored by a twin S~_j through little two-colour
  // vertices, which forces the twin to agree, and the twin feeds a second copy of the checker.
  function buildGadgets(ec) {
    const R = [], C = [], edges = [];
    let colors = 0;
    const col = () => colors++;
    const vtx = (side, name, list, kind) => { const arr = side === 'R' ? R : C; arr.push({ name, list: [], kind }); const v = { side, i: arr.length - 1 }; if (list) arr[v.i].list.push(...list); return v; };
    const L = (v) => (v.side === 'R' ? R : C)[v.i].list;
    const edge = (a, b, rule) => { const [r, c] = a.side === 'R' ? [a, b] : [b, a]; edges.push({ r: r.i, c: c.i, rule }); };
    const E = ec.elems.length;
    const T = [], T2 = [], u = [], u1 = [], u2 = [], u3 = [];
    for (let e = 0; e < E; e++) {
      T.push(col()); T2.push(col());
      u.push(vtx('C', 'check ' + ec.elems[e], [T[e]], 'u'));
      u1.push(vtx('R', 'partner ' + ec.elems[e], [T2[e]], 'u'));
      u2.push(vtx('R', 'check′ ' + ec.elems[e], [T[e]], 'u'));
      u3.push(vtx('C', 'partner′ ' + ec.elems[e], [T2[e]], 'u'));
    }
    const inc = ec.elems.map(() => []); // per element: incidences {j, F, F2}
    const setV = [], twinV = [];
    ec.sets.forEach((s, j) => {
      if (!s.items.length) { setV.push(null); twinV.push(null); return; }
      const t = s.items.length;
      const F = [], F2 = [], g = [];
      for (let i = 0; i < t; i++) { F.push(col()); F2.push(col()); g.push(col()); }
      const S = vtx('R', 'set ' + s.name, null, 'S'), W = vtx('R', 'twin ' + s.name, null, 'S');
      setV.push(S); twinV.push(W);
      // S's cycle: T_e, F, T'_e, g for each element in order
      s.items.forEach((e, i) => L(S).push(T[e], F[i], T2[e], g[i]));
      // twin's cycle, backwards: g, T'_e, F2, T_e for each element from last to first
      for (let i = t - 1; i >= 0; i--) { const e = s.items[i]; L(W).push(g[i], T2[e], F2[i], T[e]); }
      s.items.forEach((e, i) => {
        const nx = s.items[(i + 1) % t];
        inc[e].push({ j, F: F[i], F2: F2[i] });
        L(u[e]).push(F[i]); L(u1[e]).push(F[i]); L(u2[e]).push(F2[i]); L(u3[e]).push(F2[i]);
        edge(S, u[e], { j, lo: T[e], hi: F[i] });
        const r1 = vtx('C', 'relay', [F[i], T2[e]], 'w');
        edge(S, r1, { j, lo: F[i], hi: T2[e] });
        edge(r1, u1[e], { j, lo: T2[e], hi: F[i] });
        const z1 = vtx('C', 'link', [T2[e], g[i]], 'w');
        edge(S, z1, { j, lo: T2[e], hi: g[i] });
        edge(W, z1, { j, lo: g[i], hi: T2[e] });
        const z2 = vtx('C', 'link', [g[i], T[nx]], 'w');
        edge(S, z2, { j, lo: g[i], hi: T[nx] });
        edge(W, z2, { j, lo: T[nx], hi: g[i] });
        edge(W, u3[e], { j, lo: T2[e], hi: F2[i] });
        const r2 = vtx('C', 'relay', [F2[i], T[e]], 'w');
        edge(W, r2, { j, lo: F2[i], hi: T[e] });
        edge(r2, u2[e], { j, lo: T[e], hi: F2[i] });
      });
    });
    for (let e = 0; e < E; e++) { edge(u[e], u1[e], { slack: e, which: 1 }); edge(u2[e], u3[e], { slack: e, which: 2 }); }
    return { R, C, edges, colors, inc, setV, twinV, u, u1, u2, u3 };
  }

  // proper edge colouring of a bipartite (multi)graph with maxDeg colours (König), by
  // alternating-path recolouring. edges: [[left, right]]; returns colour per edge.
  function bipartiteEdgeColor(nl, nr, edges, D) {
    const atL = new Int32Array(nl * D).fill(-1), atR = new Int32Array(nr * D).fill(-1);
    const colr = new Int32Array(edges.length).fill(-1);
    const free = (at, v) => { for (let k = 0; k < D; k++) if (at[v * D + k] < 0) return k; return -1; };
    edges.forEach(([a, b], id) => {
      const al = free(atL, a), be = free(atR, b);
      if (al < 0 || be < 0) throw new Error('edge colouring: degree too high');
      let c = al;
      if (atR[b * D + al] >= 0) {
        // flip the al/be path that starts at b (it cannot reach a)
        const path = [];
        let side = 'R', v = b, want = al;
        for (;;) {
          const at = side === 'R' ? atR : atL;
          const e = at[v * D + want];
          if (e < 0) break;
          path.push(e);
          v = side === 'R' ? edges[e][0] : edges[e][1];
          side = side === 'R' ? 'L' : 'R';
          want = want === al ? be : al;
        }
        for (const e of path) { const [x, y] = edges[e]; atL[x * D + colr[e]] = -1; atR[y * D + colr[e]] = -1; }
        for (const e of path) { colr[e] = colr[e] === al ? be : al; const [x, y] = edges[e]; atL[x * D + colr[e]] = e; atR[y * D + colr[e]] = e; }
        c = al;
      }
      colr[id] = c; atL[a * D + c] = id; atR[b * D + c] = id;
    });
    return colr;
  }

  NP.addReduction({
    id: 'exactcover-latin',
    from: 'exactcover',
    to: 'latin',
    name: 'Exact Cover → Latin Square',
    explain:
      '<p><b>Construction, part 1: colouring with lists.</b> Build a two-sided graph where every vertex has a list of colours as long as its number of edges, and ask for an edge colouring in which every vertex sees each colour of its list exactly once. ' +
      'Each set becomes one vertex whose list is a cycle of colours c₁ c₂ … c_k, and whose edges may only use neighbouring pairs (c₁,c₂), (c₂,c₃), … — so it can only be coloured "all first colours" (the set is picked) or "all second colours" (not picked). ' +
      'Each element gets a checker vertex. Every set containing the element sends it either the colour T (picked) or its own colour F (not picked), and one extra edge to a partner, which has no T, carries the one F that is missing. So the checker works exactly when one picked set contains the element. ' +
      'The rest of each set\'s cycle is mirrored by a twin vertex through small two-colour link vertices, which forces the twin into the same state; the twin feeds a second copy of the checkers.</p>' +
      '<p><b>Part 2: into a Latin square.</b> Rows are the vertices on one side, columns the vertices on the other, numbers the colours plus some spare numbers. The squares for edges stay empty; every other square of that corner is filled with spare numbers (a bipartite edge colouring), ' +
      'chosen so that row r still misses exactly the colours of its list. Then the square is extended to full size with more rows and columns, all given, the way Ryser\'s theorem guarantees.</p>' +
      '<p><b>Why it works.</b> An empty square (r, c) can only take a number that both row r and column c miss: a colour in both lists. Filling the empty squares is the list colouring, which is the exact cover. ' +
      'The construction is honest but big: every set and element costs several rows and columns.</p>',
    apply(ec) {
      const G = buildGadgets(ec);
      const a = G.R.length, b = G.C.length, s = G.colors;
      const isEdge = new Map();
      G.edges.forEach((e, k) => isEdge.set(e.r * b + e.c, k));
      const degR = new Int32Array(a), degC = new Int32Array(b);
      G.edges.forEach((e) => { degR[e.r]++; degC[e.c]++; });
      let Ex = 0;
      for (let r = 0; r < a; r++) Ex = Math.max(Ex, b - degR[r]);
      for (let c = 0; c < b; c++) Ex = Math.max(Ex, a - degC[c]);
      const N = Math.max(a + b, s + Ex);
      if (N > 400) throw new Error('This exact cover would need a ' + N + '×' + N + ' Latin square; this converter stops at 400.');
      const sq = new Uint16Array(N * N); // 1-based numbers; 0 = empty
      // 1. spare numbers in the corner's non-edge squares
      const comp = [];
      for (let r = 0; r < a; r++) for (let c = 0; c < b; c++) if (!isEdge.has(r * b + c)) comp.push([r, c]);
      if (Ex > 0) {
        const cc = bipartiteEdgeColor(a, b, comp, Ex);
        comp.forEach(([r, c], k) => (sq[r * N + c] = s + cc[k] + 1));
      }
      // which numbers each row/column of the corner already "has" (its list counts as used)
      const rowHas = Array.from({ length: a }, (_, r) => { const x = new Uint8Array(N + 1); G.R[r].list.forEach((k) => (x[k + 1] = 1)); for (let c = 0; c < b; c++) if (sq[r * N + c]) x[sq[r * N + c]] = 1; return x; });
      // 2. extend rows 0..a-1 to full width
      const re = [];
      for (let r = 0; r < a; r++) for (let d = 1; d <= N; d++) if (!rowHas[r][d]) re.push([r, d - 1]);
      if (N > b) {
        const rc = bipartiteEdgeColor(a, N, re, N - b);
        re.forEach(([r, d], k) => (sq[r * N + b + rc[k]] = d + 1));
      }
      // 3. extend all columns to full height
      const ce = [];
      for (let c = 0; c < N; c++) {
        const has = new Uint8Array(N + 1);
        if (c < b) G.C[c].list.forEach((k) => (has[k + 1] = 1));
        for (let r = 0; r < a; r++) if (sq[r * N + c]) has[sq[r * N + c]] = 1;
        for (let d = 1; d <= N; d++) if (!has[d]) ce.push([c, d - 1]);
      }
      if (N > a) {
        const cc = bipartiteEdgeColor(N, N, ce, N - a);
        ce.forEach(([c, d], k) => (sq[(a + cc[k]) * N + c] = d + 1));
      }
      // tidy up the map: hovering a set shows its two rows' empty squares, an element its checkers
      const cellOf = (e) => 'c' + e.r + '.' + e.c;
      const map = [];
      ec.sets.forEach((st, j) => {
        if (!G.setV[j]) return;
        const rows = new Set([G.setV[j].i, G.twinV[j].i]);
        map.push({ src: ['s' + j], tgt: G.edges.filter((e) => rows.has(e.r)).map(cellOf), note: 'Set ' + st.name + ' becomes rows ' + (G.setV[j].i + 1) + ' and ' + (G.twinV[j].i + 1) + '. Their empty squares can each take one of two numbers, and the choices are tied together: all "first" means the set is picked.' });
      });
      ec.elems.forEach((nm, e) => {
        const cols = new Set([G.u[e].i, G.u3[e].i]), rows = new Set([G.u1[e].i, G.u2[e].i]);
        map.push({ src: ['u' + e], tgt: G.edges.filter((x) => cols.has(x.c) || rows.has(x.r)).map(cellOf), note: 'Element ' + nm + ' becomes two checker columns and two partner rows. A checker column needs one "picked" number from exactly one of its sets.' });
      });
      const inst = { N, givens: sq, legend: 'Rows 1–' + a + ' and columns 1–' + b + ' are the gadgets; the empty squares are the choices. Everything else is given filler that makes the grid a Latin square.' };
      return { inst, map, G, a, b };
    },
    forward(ec, sol, R) {
      const { G } = R, N = R.inst.N;
      const out = R.inst.givens.slice();
      const pick = ec.elems.map((_, e) => G.inc[e].find((x) => sol[x.j]));
      for (const e of G.edges) {
        let c;
        if (e.rule.slack !== undefined) { const p = pick[e.rule.slack]; if (!p) return null; c = e.rule.which === 1 ? p.F : p.F2; } else c = sol[e.rule.j] ? e.rule.lo : e.rule.hi;
        out[e.r * N + e.c] = c + 1;
      }
      return out;
    },
    back(ec, R, sol) {
      const { G } = R, N = R.inst.N;
      return ec.sets.map((_, j) => {
        if (!G.setV[j]) return false;
        const e = G.edges.find((x) => x.rule.j === j && x.r === G.setV[j].i);
        return sol[e.r * N + e.c] === e.rule.lo + 1;
      });
    },
  });
})((globalThis.NP = globalThis.NP || {}));
