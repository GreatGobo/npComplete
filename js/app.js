// The page: a chain of instances, each produced from the previous one by a reduction.
// Two neighbouring instances are shown side by side; hovering an element highlights what it maps to.
(function (NP) {
  'use strict';
  const { html, el } = NP.render;
  const P = NP.problems;

  const state = { chain: [], sel: 0, hoverNote: '', message: null };

  // ------------------------------------------------------------ chain management
  function makeNode(pid, inst, via, R) {
    return { pid, inst, sol: P[pid].emptySol(inst), via: via || null, R: R || null, info: null };
  }
  function loadPreset(pid, i) {
    stopSearch();
    const p = P[pid];
    const pr = p.presets[i];
    const inst = p.parse(pr.text);
    if (pr.pos && inst.n === pr.pos.length) inst.pos = pr.pos.map((q) => q.slice());
    state.chain = [makeNode(pid, inst)];
    state.sel = 0;
    state.rootPreset = i;
    state.giant = -1;
    render();
  }
  function loadRandom(pid) {
    stopSearch();
    state.chain = [makeNode(pid, P[pid].random())];
    state.sel = 0;
    state.rootPreset = -1;
    render();
  }
  // ------------------------------------------------------------ busy indicator
  // Heavy work runs on the page's only thread, so the overlay is painted first; its spinner is a
  // CSS transform animation, which keeps turning while the work blocks the page.
  let busyDepth = 0;
  function showBusy(text) {
    let o = document.getElementById('busy');
    if (!o) {
      o = html('div', { id: 'busy', role: 'status', 'aria-live': 'polite' }, document.body);
      const card = html('div', { class: 'card' }, o);
      html('div', { class: 'spinner' }, card);
      html('div', { class: 'text' }, card);
    }
    o.querySelector('.text').textContent = text;
    o.classList.add('on');
  }
  function hideBusy() {
    const o = document.getElementById('busy');
    if (o) o.classList.remove('on');
  }
  const painted = () => new Promise((ok) => requestAnimationFrame(() => setTimeout(ok, 0)));
  // run fn (which may be async) with the overlay showing; returns its result
  async function busy(text, fn) {
    busyDepth++;
    showBusy(text);
    await painted();
    try { return await fn(); } catch (e) {
      console.error(e);
      alertNote('Something went wrong: ' + e.message);
    } finally { if (--busyDepth === 0) hideBusy(); }
  }
  function alertNote(text) {
    const n = state.chain[rightIndex() >= 0 ? rightIndex() : 0];
    if (n) { n.info = { kind: 'warn', text }; render(); }
  }

  // ready-made chains that end in a very large Minesweeper board
  const GIANTS = [
    { name: 'Independent Set → Vertex Cover → 3-SAT → Minesweeper', pid: 'is', preset: 0, steps: ['is-vc', 'vc-sat', 'sat-minesweeper'] },
    { name: 'Exact Cover → SAT → 3-SAT → Minesweeper', pid: 'exactcover', preset: 0, steps: ['exactcover-cnf', 'cnf-sat', 'sat-minesweeper'] },
    { name: 'Tiny 3-SAT → 3-Coloring → 3-SAT → Minesweeper (enormous)', pid: 'sat', preset: 1, steps: ['sat-color', 'color-sat', 'sat-minesweeper'] },
    { name: 'Factoring 15 → SAT → 3-SAT → Minesweeper', pid: 'factoring', preset: 0, steps: ['factoring-cnf', 'cnf-sat', 'sat-minesweeper'] },
    { name: 'Tiny Exact Cover → Latin Square → Sudoku (1089×1089)', pid: 'exactcover', preset: 3, steps: ['exactcover-latin', 'latin-sudoku'] },
  ];
  function runGiant(gi) {
    const g = GIANTS[gi];
    return busy('Loading the sample…', async () => {
      loadPreset(g.pid, g.preset);
      state.giant = gi;
      const root = state.chain[0];
      root.sol = P[g.pid].solve(root.inst);
      for (let i = 0; i < g.steps.length; i++) {
        const r = NP.reductionById(g.steps[i]);
        showBusy('Step ' + (i + 1) + ' of ' + g.steps.length + ': ' + r.name + '…' + (i === g.steps.length - 1 ? '\nBig boards take a few seconds.' : ''));
        await painted();
        const node = state.chain[i];
        const R = r.apply(node.inst);
        const next = makeNode(r.to, R.inst, r.id, R);
        if (i < g.steps.length - 1 && node.sol && check(node).ok) next.sol = r.forward(node.inst, node.sol, R);
        state.chain.push(next);
      }
      state.sel = state.chain.length - 1;
      const last = state.chain[state.sel];
      last.info = { kind: 'ok', text: 'Built in ' + g.steps.length + ' conversions from a ' + P[g.pid].stats(root.inst) + ' ' + P[g.pid].name + '. Every earlier step is already solved: press "Carry solution →" to fill this board in, or click the steps above to look at them.' };
      showBusy('Drawing…');
      await painted();
      render();
      setTimeout(() => { const v = document.querySelector('#viz-right'); if (v) v.scrollIntoView({ behavior: 'smooth', block: 'start' }); }, 60);
    });
  }

  // Big conversions ask first: anything estimated over ~10 s gets a confirmation, and anything
  // that would likely run the tab out of memory is refused.
  const LIMIT_MB = 2500;
  const fmtTime = (s) => (s < 90 ? Math.max(10, Math.round(s / 5) * 5) + ' seconds' : s < 5400 ? Math.round(s / 60) + ' minutes' : Math.round(s / 3600) + ' hours');
  const fmtMem = (mb) => (mb < 1000 ? Math.max(10, Math.round(mb / 10) * 10) + ' MB' : (mb / 1000).toFixed(1) + ' GB');
  function ask(title, text, buttons) {
    return new Promise((done) => {
      const o = html('div', { id: 'ask', role: 'dialog', 'aria-modal': 'true' }, document.body);
      const card = html('div', { class: 'card' }, o);
      html('h3', {}, card, title);
      html('p', {}, card, text);
      const row = html('div', { class: 'btns' }, card);
      const close = (v) => { o.remove(); document.removeEventListener('keydown', key); done(v); };
      const key = (ev) => { if (ev.key === 'Escape') close(false); };
      document.addEventListener('keydown', key);
      buttons.forEach(([label, v, cls]) => { const b = html('button', { type: 'button', class: cls || '' }, row, label); b.onclick = () => close(v); });
      row.lastChild.focus();
    });
  }
  async function okToConvert(r, inst) {
    let est = null;
    try { est = r.estimate ? r.estimate(inst) : null; } catch (e) { est = null; }
    if (!est) return true;
    const what = r.name + ' would build ' + est.size + '. ';
    if (est.mb > LIMIT_MB) {
      await ask('Too big to convert', what + 'That needs about ' + fmtMem(est.mb) + ' of memory and ' + fmtTime(est.seconds) + ', which would most likely freeze or crash this tab, so it is not allowed. Try a smaller instance.', [['OK', false, 'primary']]);
      return false;
    }
    if (est.seconds < 10) return true;
    return ask('This will take a while', what + 'It will likely take about ' + fmtTime(est.seconds) + ' and use about ' + fmtMem(est.mb) + ' of memory, and the page cannot be used meanwhile. Do you want to continue?', [['Cancel', false], ['Continue', true, 'primary']]);
  }
  async function reduceFrom(idx, rid) {
    stopSearch();
    const r = NP.reductionById(rid);
    if (!(await okToConvert(r, state.chain[idx].inst))) return;
    return busy('Transforming: ' + r.name + '…', () => {
      const node = state.chain[idx];
      const R = r.apply(node.inst);
      state.chain = state.chain.slice(0, idx + 1);
      state.chain.push(makeNode(r.to, R.inst, rid, R));
      state.sel = state.chain.length - 1;
      render();
    });
  }
  const leftIndex = () => (state.chain.length === 1 ? 0 : state.sel - 1);
  const rightIndex = () => (state.chain.length === 1 ? -1 : state.sel);

  // ------------------------------------------------------------ actions on a node
  function check(node) {
    return P[node.pid].check(node.inst, node.sol);
  }
  // Solving runs in short slices so the page stays responsive; every half second the panel
  // shows the attempt the search is working on. Any other action stops the search.
  let search = null;
  function stopSearch() { if (search) search.stop = true; }
  function solveNode(idx) {
    const node = state.chain[idx];
    const p = P[node.pid];
    stopSearch();
    if (!p.live) return solveBlocking(node);
    const watch = { limit: Infinity };
    const gen = p.live(node.inst, watch);
    const me = { node, stop: false };
    search = me;
    const t0 = performance.now();
    const secs = () => ((performance.now() - t0) / 1000).toFixed(1);
    let lastPaint = t0, attempts = 0, shown = false;
    return new Promise((resolve) => {
      const finish = (how, value) => {
        if (search === me) search = null;
        const ms = Math.round(performance.now() - t0);
        if (how === 'done') {
          if (value) { node.sol = value; node.info = { kind: 'ok', text: 'Found a solution by exhaustive search (' + ms + ' ms).' }; }
          else { if (shown) node.sol = p.emptySol(node.inst); node.info = { kind: 'no', text: 'No solution exists: exhaustive search ruled out every possibility (' + ms + ' ms). This is a "no" instance.' }; }
        } else if (how === 'stopped') {
          if (!state.chain.includes(node)) return resolve();
          node.info = { kind: 'warn', text: 'Stopped after ' + secs() + ' s. ' + (shown ? 'What you see is the last attempt the search looked at, so it is probably not a solution.' : '') };
        } else {
          node.info = { kind: 'warn', text: how === 'limit' ? 'This instance is too large to search exhaustively in the browser. Try solving the other side and carrying the solution over.' : 'The search failed: ' + value.message };
        }
        render();
        resolve();
      };
      const slice = () => {
        if (me.stop || !state.chain.includes(node)) return finish('stopped');
        const end = performance.now() + 30;
        try {
          while (performance.now() < end) {
            for (let i = 0; i < 32; i++) {
              const r = gen.next();
              if (r.done) return finish('done', r.value);
              attempts++;
            }
          }
        } catch (e) {
          return finish(e.name === 'LimitError' ? 'limit' : 'error', e);
        }
        if (performance.now() - lastPaint >= (shown ? 500 : 150)) {
          lastPaint = performance.now();
          if (watch.view) { node.sol = watch.view(); shown = true; }
          node.info = { kind: 'busy', stop: true, text: 'Searching… ' + secs() + ' s so far. ' + (watch.view ? 'Showing the attempt in progress, updated every half second.' : '') };
          render();
        }
        setTimeout(slice, 0);
      };
      setTimeout(slice, 0);
    });
  }
  function solveBlocking(node) {
    return busy('Solving ' + P[node.pid].name + '…', () => {
      const t0 = performance.now();
      try {
        const s = P[node.pid].solve(node.inst);
        const ms = Math.round(performance.now() - t0);
        if (s) {
          node.sol = s;
          node.info = { kind: 'ok', text: 'Found a solution by exhaustive search (' + ms + ' ms).' };
        } else node.info = { kind: 'no', text: 'No solution exists: exhaustive search ruled out every possibility (' + ms + ' ms). This is a "no" instance.' };
      } catch (e) {
        if (e.name !== 'LimitError') throw e;
        node.info = { kind: 'warn', text: 'This instance is too large to search exhaustively in the browser. Try solving the other side and carrying the solution over.' };
      }
      render();
    });
  }
  function carry(direction) {
    stopSearch();
    return busy(direction === 'forward' ? 'Carrying the solution forward…' : 'Carrying the solution back…', () => carryNow(direction));
  }
  function carryNow(direction) {
    const li = leftIndex(), ri = rightIndex();
    const L = state.chain[li], Rn = state.chain[ri];
    const r = NP.reductionById(Rn.via);
    if (direction === 'forward') {
      if (!check(L).ok) { L.info = { kind: 'warn', text: 'Solve this side first: only a valid solution can be carried across.' }; render(); return; }
      const s = r.forward(L.inst, L.sol, Rn.R);
      if (!s) { Rn.info = { kind: 'warn', text: 'Could not build the corresponding solution.' }; render(); return; }
      Rn.sol = s;
      Rn.info = { kind: 'ok', text: 'Solution carried forward from ' + P[L.pid].name + '.' };
    } else {
      if (!check(Rn).ok) { Rn.info = { kind: 'warn', text: 'Solve this side first: only a valid solution can be carried back.' }; render(); return; }
      L.sol = r.back(L.inst, Rn.R, Rn.sol);
      L.info = { kind: 'ok', text: 'Solution carried back from ' + P[Rn.pid].name + '.' };
    }
    render();
  }

  // ------------------------------------------------------------ hover mapping
  function groupsFor(node, side, id) {
    if (!node || !node.R) return [];
    const key = side === 'left' ? 'src' : 'tgt';
    const gs = node.R.map.filter((g) => g[key].includes(id));
    if (!gs.length) return [];
    const size = (g) => g.src.length + g.tgt.length;
    const min = Math.min(...gs.map(size));
    return gs.filter((g) => size(g) === min);
  }
  function applyHighlight(side, id) {
    const ri = rightIndex();
    const rnode = ri >= 0 ? state.chain[ri] : null;
    const gs = groupsFor(rnode, side, id);
    const L = new Set(), Rset = new Set();
    (side === 'left' ? L : Rset).add(id);
    for (const g of gs) { g.src.forEach((x) => L.add(x)); g.tgt.forEach((x) => Rset.add(x)); }
    mark(document.getElementById('viz-left'), L);
    mark(document.getElementById('viz-right'), Rset);
    const note = document.getElementById('map-note');
    if (note) note.textContent = gs.length ? gs.map((g) => g.note).filter((x, i, a) => a.indexOf(x) === i).join(' ') : rnode ? 'No direct counterpart.' : '';
  }
  function mark(container, ids) {
    if (!container) return;
    if (container._setHighlight) container._setHighlight(ids);
    container.classList.toggle('mapping', ids.size > 0);
    container.querySelectorAll('[data-el]').forEach((e) => {
      const toks = e.getAttribute('data-el').split(' ');
      e.classList.toggle('hl', toks.some((t) => ids.has(t)));
    });
  }
  function clearHighlight() {
    mark(document.getElementById('viz-left'), new Set());
    mark(document.getElementById('viz-right'), new Set());
    const note = document.getElementById('map-note');
    if (note) note.textContent = defaultNote();
  }
  const defaultNote = () => (rightIndex() >= 0 ? 'Hover over anything on either side to see what it turns into.' : '');

  // ------------------------------------------------------------ rendering
  function render() {
    renderSidebar();
    renderChain();
    const panels = document.getElementById('panels');
    panels.innerHTML = '';
    const li = leftIndex(), ri = rightIndex();
    panels.classList.toggle('single', ri < 0);
    panels.classList.toggle('wide', [li, ri].some((i) => i >= 0 && state.chain[i].pid === 'minesweeper' && state.chain[i].inst.cols > 30));
    renderPanel(panels, li, 'left');
    renderMiddle(panels);
    if (ri >= 0) renderPanel(panels, ri, 'right');
    else {
      const ph = html('section', { class: 'panel placeholder' }, panels);
      html('h2', {}, ph, 'Transform it');
      html('p', {}, ph, 'Pick one of the "Transform into" buttons on the left to apply a polynomial-time reduction. The new instance appears here, with every piece linked to where it came from.');
      html('p', {}, ph, 'Then solve either side by clicking, and carry the solution across in either direction.');
    }
    renderExplain();
  }

  function renderSidebar() {
    const side = document.getElementById('side');
    side.innerHTML = '';
    html('h3', {}, side, 'Problems');
    html('p', { class: 'hint' }, side, 'Arrows are the reductions you can apply.');
    const cur = state.chain[leftIndex()].pid;
    const right = rightIndex() >= 0 ? state.chain[rightIndex()].pid : null;
    side.appendChild(problemMap(cur, right));
    const root = state.chain[0].pid;
    html('h3', {}, side, 'Samples: ' + P[root].name);
    const list = html('div', { class: 'samples' }, side);
    P[root].presets.forEach((pr, i) => {
      const b = html('button', { type: 'button', class: state.rootPreset === i && state.chain.length >= 1 ? 'active' : '' }, list, pr.name);
      b.onclick = () => loadPreset(root, i);
    });
    const rb = html('button', { type: 'button' }, list, 'Random instance');
    rb.onclick = () => loadRandom(root);
    html('h3', {}, side, 'Giant boards');
    html('p', { class: 'hint' }, side, 'Conversions in a row, starting from a small problem and ending in a huge board.');
    const gl = html('div', { class: 'samples' }, side);
    GIANTS.forEach((g, i) => {
      const b = html('button', { type: 'button', class: state.giant === i && state.chain.length > 1 ? 'active' : '' }, gl, g.name);
      b.onclick = () => runGiant(i);
    });
  }

  const MAP_POS = {
    latin: [155, 30], factoring: [258, 30],
    sudoku: [52, 96], cnf: [155, 96], circuit: [258, 96],
    exactcover: [52, 162], sat: [155, 162], minesweeper: [258, 162],
    dhc: [52, 228], clique: [155, 228], color: [258, 228],
    is: [52, 294], vc: [155, 294], subsetsum: [258, 294],
    domset: [52, 360], setcover: [155, 360], partition: [258, 360],
    hc: [52, 426], knapsack: [155, 426], binpacking: [258, 426],
    hampath: [52, 492], tsp: [155, 492],
    longestpath: [52, 558],
  };
  // arcs that would run through other boxes get a wider curve
  const MAP_BEND = { 'hc-dhc': 64, 'dhc-hc': 64, 'vc-sat': -58 };
  function problemMap(cur, right) {
    const svg = el('svg', { viewBox: '0 0 310 578', class: 'pmap' });
    const defs = el('defs', {}, svg);
    const mk = el('marker', { id: 'arrow', viewBox: '0 0 10 10', refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: 'auto-start-reverse' }, defs);
    el('path', { d: 'M0,0 L10,5 L0,10 z' }, mk);
    const mk2 = el('marker', { id: 'arrow-on', viewBox: '0 0 10 10', refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: 'auto-start-reverse' }, defs);
    el('path', { d: 'M0,0 L10,5 L0,10 z' }, mk2);
    const curVia = rightIndex() >= 0 ? state.chain[rightIndex()].via : null;
    for (const r of NP.reductions) {
      const a = MAP_POS[r.from], b = MAP_POS[r.to];
      if (!a || !b) continue;
      const dx = b[0] - a[0], dy = b[1] - a[1], d = Math.hypot(dx, dy);
      const ux = dx / d, uy = dy / d;
      const t = Math.min(44 / (Math.abs(ux) || 1e-9), 15 / (Math.abs(uy) || 1e-9)) + 3;
      const sx = a[0] + ux * t, sy = a[1] + uy * t, ex = b[0] - ux * t, ey = b[1] - uy * t;
      const bend = MAP_BEND[r.id] || 14;
      const mx = (sx + ex) / 2 - uy * bend, my = (sy + ey) / 2 + ux * bend;
      const active = r.id === curVia;
      const avail = r.from === cur;
      // long arcs would cross the whole map: draw them only when they matter right now
      if (d > 230 && !active && !avail && r.to !== cur) continue;
      const path = el('path', { d: 'M' + sx + ',' + sy + ' Q' + mx + ',' + my + ' ' + ex + ',' + ey, class: 'arc' + (active ? ' active' : avail ? ' avail' : ''), 'marker-end': active ? 'url(#arrow-on)' : 'url(#arrow)' }, svg);
      el('title', {}, path, r.name);
    }
    for (const pid of NP.problemOrder) {
      const p = MAP_POS[pid];
      if (!p) continue;
      const g = el('g', { class: 'pnode' + (pid === cur ? ' cur' : '') + (pid === right ? ' right' : ''), transform: 'translate(' + p[0] + ',' + p[1] + ')' }, svg);
      el('rect', { x: -44, y: -15, width: 88, height: 30, rx: 15 }, g);
      el('text', { y: 4 }, g, shortName(pid));
      el('title', {}, g, P[pid].name + ': load a sample');
      g.addEventListener('click', () => loadPreset(pid, 0));
    }
    return svg;
  }
  const shortName = (pid) => ({ sat: '3-SAT', is: 'Indep. Set', vc: 'Vertex Cover', clique: 'Clique', color: '3-Coloring', hc: 'Ham. Cycle', tsp: 'TSP', subsetsum: 'Subset Sum', minesweeper: 'Minesweeper', partition: 'Partition', knapsack: 'Knapsack', binpacking: 'Bin Packing', setcover: 'Set Cover', domset: 'Dominating Set', exactcover: 'Exact Cover', sudoku: 'Sudoku', latin: 'Latin Square', cnf: 'SAT', circuit: 'Circuit-SAT', hampath: 'Ham. Path', longestpath: 'Longest Path', dhc: 'Directed HC', factoring: 'Factoring' })[pid] || P[pid].name;

  function renderChain() {
    const c = document.getElementById('chain');
    c.innerHTML = '';
    state.chain.forEach((node, i) => {
      if (i) html('span', { class: 'arrow' }, c, '→');
      const shown = i === leftIndex() || i === rightIndex();
      const b = html('button', { type: 'button', class: 'crumb' + (shown ? ' shown' : '') + (check(node).ok ? ' solved' : '') }, c, P[node.pid].name);
      b.title = P[node.pid].stats(node.inst);
      if (state.chain.length > 2) html('small', {}, b, P[node.pid].stats(node.inst));
      b.onclick = () => busy('Drawing…', () => { state.sel = Math.max(1, Math.min(i, state.chain.length - 1)); if (state.chain.length === 1) state.sel = 0; render(); });
    });
    if (state.chain.length > 1) html('span', { class: 'hint' }, c, ' Click a step to view it.');
  }

  function renderPanel(parent, idx, side) {
    const node = state.chain[idx];
    const p = P[node.pid];
    const sec = html('section', { class: 'panel ' + side }, parent);
    const head = html('div', { class: 'phead' }, sec);
    html('h2', {}, head, p.name);
    html('span', { class: 'stats' }, head, p.stats(node.inst));
    html('p', { class: 'question' }, sec, p.question);

    const tools = html('div', { class: 'tools' }, sec);
    const bSolve = html('button', { type: 'button' }, tools, 'Solve for me');
    bSolve.onclick = () => solveNode(idx);
    const bClear = html('button', { type: 'button' }, tools, 'Clear');
    bClear.onclick = () => { stopSearch(); node.sol = p.emptySol(node.inst); node.info = null; render(); };
    const bEdit = html('button', { type: 'button' }, tools, 'Edit…');
    bEdit.onclick = () => { stopSearch(); busy('Opening the editor…', () => openEditor(sec, idx)); };

    const viz = html('div', { class: 'vizbox', id: 'viz-' + side }, sec);
    const doClick = (id, ev) => {
      const s = p.click(node.inst, node.sol, id, ev);
      if (s) { stopSearch(); node.sol = s; node.info = null; render(); applyHighlight(side, id); }
    };
    const doRight = (id) => {
      if (!p.rightClick) return;
      const s = p.rightClick(node.inst, node.sol, id);
      if (s) { stopSearch(); node.sol = s; node.info = null; render(); }
    };
    const hooks = { click: doClick, rightClick: doRight, hover: (id) => applyHighlight(side, id), leave: clearHighlight };
    p.render ? p.render(viz, node.inst, node.sol, check(node), hooks) : NP.render[node.pid](viz, node.inst, node.sol, check(node), hooks);
    viz.addEventListener('click', (ev) => {
      const t = ev.target.closest('[data-el]');
      if (t) doClick(t.getAttribute('data-el').split(' ')[0], ev);
    });
    viz.addEventListener('contextmenu', (ev) => {
      const t = ev.target.closest('[data-el]');
      if (!t || !p.rightClick) return;
      ev.preventDefault();
      doRight(t.getAttribute('data-el').split(' ')[0]);
    });
    viz.addEventListener('mouseover', (ev) => {
      const t = ev.target.closest('[data-el]');
      if (t) applyHighlight(side, t.getAttribute('data-el').split(' ')[0]);
    });
    viz.addEventListener('mouseleave', clearHighlight);

    const chk = check(node);
    const st = html('div', { class: 'status ' + (chk.ok ? 'ok' : '') }, sec);
    html('span', { class: 'badge' }, st, chk.ok ? '✓ Valid solution' : 'Not solved yet');
    html('span', {}, st, ' ' + chk.msg);
    if (chk.ok && p.describe) {
      let d = p.describe(node.inst, node.sol);
      if (d.length > 260) d = d.slice(0, 250) + ' …';
      html('div', { class: 'describe' }, sec, d);
    }
    if (node.info) {
      const inf = html('div', { class: 'info ' + node.info.kind }, sec);
      if (node.info.kind === 'busy') html('span', { class: 'spin' }, inf);
      inf.appendChild(document.createTextNode(node.info.text));
      if (node.info.stop) { const b = html('button', { type: 'button', class: 'stop' }, inf, 'Stop'); b.onclick = stopSearch; }
    }

    const reds = NP.reductionsFrom(node.pid);
    if (reds.length) {
      const rb = html('div', { class: 'reduce' }, sec);
      html('span', {}, rb, 'Transform into: ');
      for (const r of reds) {
        const b = html('button', { type: 'button', class: 'primary' }, rb, P[r.to].name);
        b.title = r.name;
        b.onclick = () => reduceFrom(idx, r.id);
      }
    }
  }

  function renderMiddle(parent) {
    const ri = rightIndex();
    const mid = html('div', { class: 'mid' + (ri < 0 ? ' empty' : '') }, parent);
    if (ri < 0) return;
    const r = NP.reductionById(state.chain[ri].via);
    html('div', { class: 'rname' }, mid, r.name);
    html('div', { class: 'big-arrow' }, mid, '⟶');
    const f = html('button', { type: 'button', class: 'carry' }, mid, 'Carry solution →');
    f.title = 'Turn the left solution into a solution of the right instance';
    f.onclick = () => carry('forward');
    const b = html('button', { type: 'button', class: 'carry' }, mid, '← Carry solution back');
    b.title = 'Turn the right solution into a solution of the left instance';
    b.onclick = () => carry('back');
    html('div', { class: 'map-note', id: 'map-note' }, mid, defaultNote());
  }

  function renderExplain() {
    const ex = document.getElementById('explain');
    ex.innerHTML = '';
    const ri = rightIndex();
    if (ri >= 0) {
      const r = NP.reductionById(state.chain[ri].via);
      const L = state.chain[leftIndex()], Rn = state.chain[ri];
      html('h3', {}, ex, 'How ' + r.name + ' works');
      const d = html('div', {}, ex);
      d.innerHTML = r.explain;
      html('p', { class: 'sizes' }, ex, 'This instance: ' + P[L.pid].stats(L.inst) + ' → ' + P[Rn.pid].stats(Rn.inst) + '.');
    }
    const seen = new Set();
    for (const idx of [leftIndex(), ri]) {
      if (idx < 0) continue;
      const pid = state.chain[idx].pid;
      if (seen.has(pid)) continue;
      seen.add(pid);
      html('h3', {}, ex, P[pid].name);
      html('p', {}, ex, P[pid].question + ' ' + P[pid].about);
    }
  }

  function openEditor(sec, idx) {
    const node = state.chain[idx];
    const p = P[node.pid];
    const box = html('div', { class: 'editor' }, null);
    html('p', {}, box, 'Edit the instance as text. Applying it starts a new chain from this instance.');
    const ta = html('textarea', { rows: 10, spellcheck: 'false' }, box);
    ta.value = p.toText(node.inst);
    const err = html('div', { class: 'error' }, box);
    const row = html('div', { class: 'tools' }, box);
    const ok = html('button', { type: 'button', class: 'primary' }, row, 'Apply');
    const cancel = html('button', { type: 'button' }, row, 'Cancel');
    cancel.onclick = () => render();
    ok.onclick = () => busy('Reading the instance…', () => {
      try {
        const inst = p.parse(ta.value);
        if (node.inst.pos && inst.n === node.inst.n) inst.pos = node.inst.pos;
        state.chain = [makeNode(node.pid, inst)];
        state.sel = 0;
        state.rootPreset = -1;
        render();
      } catch (e) {
        err.textContent = e.message;
      }
    });
    const viz = sec.querySelector('.vizbox');
    viz.replaceWith(box);
    ta.focus();
  }

  NP.app = { state, loadPreset, reduceFrom, render, carry, solveNode, runGiant };

  document.addEventListener('DOMContentLoaded', () => {
    const h = location.hash.replace('#', '');
    loadPreset(P[h] ? h : 'sat', 0);
  });
})((globalThis.NP = globalThis.NP || {}));
