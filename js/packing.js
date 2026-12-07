// Packing problems: Partition, Knapsack and Bin Packing, with their reductions from Subset Sum.
// Numbers are BigInts throughout, because Subset Sum instances built from 3-SAT get very large.
(function (NP) {
  'use strict';
  const P = NP.problems;
  const sumOf = (xs) => xs.reduce((a, b) => a + b, 0n);
  const big = (x) => (typeof x === 'bigint' ? x : BigInt(x));
  const h = (...a) => NP.render.html(...a);

  // "a:12 7 b:3" -> {nums, labels}
  function readNumbers(lines, tokenRe, what) {
    const items = [], labels = [];
    for (const line of lines) {
      for (const tok of line.split(/[\s,]+/).filter(Boolean)) {
        const t = tok.match(tokenRe);
        if (!t) throw new Error('Can\'t read "' + tok + '". ' + what);
        items.push(t.slice(2));
        labels.push(t[1] || null);
      }
    }
    return { items, labels: labels.some(Boolean) ? labels.map((l, i) => l || 'n' + (i + 1)) : undefined };
  }
  // split text into "key = value" settings and other lines
  function settings(text, keys) {
    const vals = {}, rest = [];
    for (const raw of text.split('\n')) {
      const line = raw.replace(/#.*/, '').trim();
      if (!line) continue;
      const m = line.match(/^([a-z]+)\s*[=:]\s*(\d+)$/i);
      if (m && keys.includes(m[1].toLowerCase())) vals[m[1].toLowerCase()] = BigInt(m[2]);
      else rest.push(line);
    }
    return { vals, rest };
  }
  const lab = (inst, i) => (inst.labels ? inst.labels[i] : null);
  const numText = (inst, i, x) => (lab(inst, i) ? lab(inst, i) + ':' : '') + x;
  function wrapLines(items, per) {
    const out = [];
    for (let i = 0; i < items.length; i += per) out.push(items.slice(i, i + per).join(' '));
    return out;
  }
  // a proportional bar with segments and a target mark
  function bar(parent, segs, scale, markAt, markText, cls) {
    const b = h('div', { class: 'sumbar ' + (cls || '') }, parent);
    let acc = 0;
    for (const s of segs) {
      const seg = h('div', { class: 'seg', 'data-el': s.id }, b, s.text);
      seg.style.left = (100 * acc) / scale + '%';
      seg.style.width = (100 * s.size) / scale + '%';
      acc += s.size;
    }
    if (markAt !== null) {
      const mark = h('div', { class: 'target-mark', 'data-el': 't' }, b);
      mark.style.left = (100 * markAt) / scale + '%';
      h('span', {}, mark, markText);
    }
    return b;
  }

  // ============================================================ Partition
  NP.addProblem({
    id: 'partition',
    name: 'Partition',
    question: 'Can you split the numbers into two groups with the same total?',
    about: 'Click a number to move it to the other side.',
    presets: [
      { name: '6 numbers', text: '3 1 1 2 2 1' },
      { name: '7 numbers', text: '4 5 6 7 8 9 11' },
      { name: 'Even total but impossible', text: '1 1 1 9' },
    ],
    parse(text) {
      const lines = text.split('\n').map((l) => l.replace(/#.*/, '').trim()).filter(Boolean);
      const { items, labels } = readNumbers(lines, /^(?:([^:\s]+):)?(\d+)$/, 'Use whole numbers, optionally labelled like a:12.');
      if (!items.length) throw new Error('List some numbers.');
      return { nums: items.map((x) => BigInt(x[0])), labels };
    },
    toText: (inst) => wrapLines(inst.nums.map((x, i) => numText(inst, i, x.toString())), inst.labels ? 4 : 10).join('\n'),
    stats: (inst) => inst.nums.length + ' numbers, total ' + sumOf(inst.nums).toString(),
    random() {
      const k = NP.randInt(5, 8);
      const nums = Array.from({ length: k }, () => BigInt(NP.randInt(1, 20)));
      if (NP.rand() < 0.7) {
        // make it solvable: fix the last number so that some split balances
        const side = nums.map(() => NP.rand() < 0.5);
        side[k - 1] = true;
        let d = 0n;
        nums.slice(0, -1).forEach((x, i) => (d += side[i] ? x : -x));
        nums[k - 1] = d < 0n ? -d : d;
        if (nums[k - 1] === 0n) { nums[k - 1] = 2n; nums.push(1n, 1n); }
      }
      return { nums };
    },
    emptySol: (inst) => new Array(inst.nums.length).fill(false),
    click(inst, sol, el) {
      const m = el.match(/^n(\d+)$/);
      if (!m) return null;
      const out = sol.slice();
      out[+m[1]] = !out[+m[1]];
      return out;
    },
    sides(inst, sol) {
      let a = 0n, b = 0n;
      inst.nums.forEach((x, i) => (sol[i] ? (b += x) : (a += x)));
      return [a, b];
    },
    check(inst, sol) {
      const [a, b] = this.sides(inst, sol);
      const ok = a === b;
      return { ok, msg: 'Left ' + a.toString() + ', right ' + b.toString() + (ok ? '' : ' (difference ' + (a > b ? a - b : b - a).toString() + ')'), bad: new Set() };
    },
    solve(inst) {
      const total = sumOf(inst.nums);
      if (total % 2n) return null;
      const s = NP.solvers.subsetSum(inst.nums, total / 2n);
      if (!s) return null;
      const sol = new Array(inst.nums.length).fill(false);
      s.forEach((i) => (sol[i] = true));
      return sol;
    },
    describe(inst, sol) {
      const side = (v) => inst.nums.map((x, i) => (!!sol[i] === v ? (lab(inst, i) ? lab(inst, i) + '=' : '') + x : null)).filter(Boolean).join(' + ') || 'nothing';
      return side(false) + '  |  ' + side(true);
    },
    render(parent, inst, sol) {
      const [a, b] = this.sides(inst, sol);
      const wrap = h('div', { class: 'psides' }, parent);
      [false, true].forEach((v) => {
        const col = h('div', { class: 'pside' }, wrap);
        h('div', { class: 'ptitle' }, col, (v ? 'Right' : 'Left') + ' side: ' + (v ? b : a).toString());
        const box = h('div', { class: 'nums' }, col);
        inst.nums.forEach((x, i) => {
          if (!!sol[i] !== v) return;
          h('button', { class: 'num' + (v ? ' chosen' : ''), 'data-el': 'n' + i, type: 'button' }, box, (lab(inst, i) ? lab(inst, i) + ': ' : '') + x.toString());
        });
      });
      const total = Number(a + b) || 1;
      const segs = [];
      inst.nums.forEach((x, i) => { if (!sol[i]) segs.push({ id: 'n' + i, size: Number(x), text: x.toString() }); });
      inst.nums.forEach((x, i) => { if (sol[i]) segs.push({ id: 'n' + i, size: Number(x), text: x.toString() }); });
      const half = (a + b) % 2n ? ((a + b) / 2n).toString() + '.5' : ((a + b) / 2n).toString();
      const bb = bar(parent, segs, total, total / 2, 'half ' + half, 'split');
      [...bb.querySelectorAll('.seg')].forEach((s, k) => s.classList.toggle('right', k >= inst.nums.filter((_, i) => !sol[i]).length));
      h('div', { class: 'legend' }, parent, 'The bar shows the left group, then the right group. A balanced split meets the middle line exactly.');
    },
  });

  // ============================================================ Knapsack
  NP.addProblem({
    id: 'knapsack',
    name: 'Knapsack',
    question: 'Can you pack items worth at least the goal without going over the weight limit?',
    about: 'Click items to pack them.',
    presets: [
      { name: 'Camping trip', text: 'capacity = 10\ngoal = 90\nmap:5/10 food:4/40 tent:6/30 water:3/50' },
      { name: '7 items', text: 'capacity = 15\ngoal = 36\n2/3 3/7 4/8 5/9 7/12 1/2 6/11' },
      { name: 'Goal too high', text: 'capacity = 10\ngoal = 100\nmap:5/10 food:4/40 tent:6/30 water:3/50' },
    ],
    parse(text) {
      const { vals, rest } = settings(text, ['capacity', 'goal']);
      if (vals.capacity === undefined) throw new Error('Add a line like "capacity = 10".');
      if (vals.goal === undefined) throw new Error('Add a line like "goal = 90".');
      const { items, labels } = readNumbers(rest, /^(?:([^:\s]+):)?(\d+)\/(\d+)$/, 'Write items as weight/value, optionally labelled like tent:6/30.');
      if (!items.length) throw new Error('List some items as weight/value.');
      return { w: items.map((x) => BigInt(x[0])), v: items.map((x) => BigInt(x[1])), cap: vals.capacity, goal: vals.goal, labels };
    },
    toText: (inst) => ['capacity = ' + inst.cap, 'goal = ' + inst.goal].concat(wrapLines(inst.w.map((w, i) => numText(inst, i, w + '/' + inst.v[i])), inst.labels ? 4 : 8)).join('\n'),
    stats: (inst) => inst.w.length + ' items, limit ' + inst.cap.toString() + ', goal ' + inst.goal.toString(),
    random() {
      const k = NP.randInt(5, 7);
      const w = Array.from({ length: k }, () => BigInt(NP.randInt(1, 9)));
      const v = Array.from({ length: k }, () => BigInt(NP.randInt(1, 20)));
      const cap = sumOf(w) / 2n;
      const inst = { w, v, cap, goal: 0n };
      const best = this.best(inst);
      inst.goal = best.value + (NP.rand() < 0.25 ? 1n : 0n);
      return inst;
    },
    emptySol: (inst) => new Array(inst.w.length).fill(false),
    click(inst, sol, el) {
      const m = el.match(/^n(\d+)$/);
      if (!m) return null;
      const out = sol.slice();
      out[+m[1]] = !out[+m[1]];
      return out;
    },
    totals(inst, sol) {
      let w = 0n, v = 0n;
      sol.forEach((s, i) => { if (s) { w += inst.w[i]; v += inst.v[i]; } });
      return { w, v };
    },
    check(inst, sol) {
      const t = this.totals(inst, sol);
      const ok = t.w <= inst.cap && t.v >= inst.goal;
      let msg = 'Weight ' + t.w + ' of ' + inst.cap + ', value ' + t.v + ' of ' + inst.goal;
      if (t.w > inst.cap) msg += ', too heavy';
      return { ok, msg, bad: new Set() };
    },
    // best value within capacity: dynamic programming over weight when small, else branch and bound
    best(inst) { return NP.drain(this.bestLive(inst, {})); },
    *bestLive(inst, watch) {
      const n = inst.w.length;
      if (inst.cap <= 100000n && n * Number(inst.cap) <= 2e7) {
        const C = Number(inst.cap);
        const val = Array.from({ length: n + 1 }, () => new Array(C + 1).fill(0n));
        for (let i = 1; i <= n; i++) {
          const wi = inst.w[i - 1], vi = inst.v[i - 1];
          for (let c = 0; c <= C; c++) {
            val[i][c] = val[i - 1][c];
            if (wi <= BigInt(c)) { const alt = val[i - 1][c - Number(wi)] + vi; if (alt > val[i][c]) val[i][c] = alt; }
          }
        }
        const sol = new Array(n).fill(false);
        let c = C;
        for (let i = n; i >= 1; i--) if (val[i][c] !== val[i - 1][c]) { sol[i - 1] = true; c -= Number(inst.w[i - 1]); }
        return { value: val[n][C], sol };
      }
      // branch and bound, best ratio first; stops as soon as the goal is met
      const order = [...Array(n).keys()].sort((a, b) => Number(inst.v[b]) / Math.max(1e-300, Number(inst.w[b])) - Number(inst.v[a]) / Math.max(1e-300, Number(inst.w[a])));
      const suf = new Array(n + 1).fill(0n);
      for (let i = n - 1; i >= 0; i--) suf[i] = suf[i + 1] + inst.v[order[i]];
      let best = { value: -1n, sol: null };
      const cur = new Array(n).fill(false);
      watch.view = () => cur.slice();
      let steps = 0;
      const rec = function* (k, w, v) {
        if (++steps > (watch.limit || 4e6)) throw new NP.LimitError();
        if ((steps & 15) === 0) yield;
        if (v > best.value) best = { value: v, sol: cur.slice() };
        if (best.value >= inst.goal) return true;
        if (k === n || v + suf[k] <= best.value) return false;
        const i = order[k];
        if (w + inst.w[i] <= inst.cap) { cur[i] = true; if (yield* rec(k + 1, w + inst.w[i], v + inst.v[i])) return true; cur[i] = false; }
        return yield* rec(k + 1, w, v);
      };
      yield* rec(0, 0n, 0n);
      return best;
    },
    solve(inst) { return NP.drain(this.live(inst, {})); },
    *live(inst, watch) {
      const b = yield* this.bestLive(inst, watch);
      return b.value >= inst.goal ? b.sol : null;
    },
    describe: (inst, sol) => sol.map((s, i) => (s ? (lab(inst, i) || 'item ' + (i + 1)) : null)).filter(Boolean).join(', '),
    render(parent, inst, sol) {
      const t = this.totals(inst, sol);
      const box = h('div', { class: 'kitems' }, parent);
      inst.w.forEach((w, i) => {
        const b = h('button', { class: 'kitem' + (sol[i] ? ' chosen' : ''), 'data-el': 'n' + i, type: 'button' }, box);
        if (lab(inst, i)) h('b', {}, b, lab(inst, i));
        h('span', {}, b, 'weight ' + w.toString());
        h('span', {}, b, 'value ' + inst.v[i].toString());
      });
      const seg = (key) => sol.map((s, i) => (s ? { id: 'n' + i, size: Number(inst[key][i]), text: (lab(inst, i) || inst[key][i].toString()) } : null)).filter(Boolean);
      const wScale = Math.max(Number(sumOf(inst.w)), Number(inst.cap)) || 1;
      const vScale = Math.max(Number(sumOf(inst.v)), Number(inst.goal)) || 1;
      h('div', { class: 'ptitle' }, parent, 'Weight ' + t.w + ' (limit ' + inst.cap + ')');
      bar(parent, seg('w'), wScale, Number(inst.cap), 'limit ' + inst.cap, t.w > inst.cap ? 'over' : '');
      h('div', { class: 'ptitle' }, parent, 'Value ' + t.v + ' (goal ' + inst.goal + ')');
      bar(parent, seg('v'), vScale, Number(inst.goal), 'goal ' + inst.goal, t.v >= inst.goal ? 'reached' : '');
    },
  });

  // ============================================================ Bin packing
  NP.addProblem({
    id: 'binpacking',
    name: 'Bin Packing',
    question: 'Can every item go into one of the bins without overfilling any bin?',
    about: 'Click an item to move it to the next bin. Right-click to take it out again.',
    presets: [
      { name: '10 items, 3 bins', text: 'bins = 3\ncapacity = 10\n5 5 4 3 3 2 2 2 2 2' },
      { name: '8 items, 3 bins', text: 'bins = 3\ncapacity = 12\n7 6 5 5 4 4 3 2' },
      { name: 'Fits by size, but impossible', text: 'bins = 2\ncapacity = 10\n6 6 6 2' },
    ],
    parse(text) {
      const { vals, rest } = settings(text, ['bins', 'capacity']);
      if (vals.bins === undefined) throw new Error('Add a line like "bins = 3".');
      if (vals.capacity === undefined) throw new Error('Add a line like "capacity = 10".');
      if (vals.bins < 1n || vals.bins > 12n) throw new Error('Use between 1 and 12 bins.');
      const { items, labels } = readNumbers(rest, /^(?:([^:\s]+):)?(\d+)$/, 'Use whole numbers, optionally labelled like a:12.');
      if (!items.length) throw new Error('List some item sizes.');
      return { sizes: items.map((x) => BigInt(x[0])), bins: Number(vals.bins), cap: vals.capacity, labels };
    },
    toText: (inst) => ['bins = ' + inst.bins, 'capacity = ' + inst.cap].concat(wrapLines(inst.sizes.map((x, i) => numText(inst, i, x.toString())), inst.labels ? 4 : 10)).join('\n'),
    stats: (inst) => inst.sizes.length + ' items, ' + inst.bins + ' bins of ' + inst.cap.toString(),
    random() {
      const bins = NP.randInt(2, 4), cap = NP.randInt(8, 14);
      const sizes = [];
      for (let b = 0; b < bins; b++) {
        let left = cap - (NP.rand() < 0.3 ? 1 : 0);
        while (left > 0) { const s = Math.min(left, NP.randInt(1, Math.ceil(cap / 2))); sizes.push(s); left -= s; }
      }
      if (NP.rand() < 0.25) sizes[0] += 1; // sometimes too much stuff
      sizes.sort((a, b) => b - a);
      return { sizes: sizes.map(BigInt), bins, cap: BigInt(cap) };
    },
    emptySol: (inst) => new Array(inst.sizes.length).fill(-1),
    click(inst, sol, el) {
      const m = el.match(/^n(\d+)$/);
      if (!m) return null;
      const out = sol.slice();
      const i = +m[1];
      out[i] = out[i] + 1 >= inst.bins ? -1 : out[i] + 1;
      return out;
    },
    rightClick(inst, sol, el) {
      const m = el.match(/^n(\d+)$/);
      if (!m) return null;
      const out = sol.slice();
      out[+m[1]] = -1;
      return out;
    },
    loads(inst, sol) {
      const l = new Array(inst.bins).fill(0n);
      sol.forEach((b, i) => { if (b >= 0) l[b] += inst.sizes[i]; });
      return l;
    },
    check(inst, sol) {
      const l = this.loads(inst, sol);
      const bad = new Set();
      l.forEach((x, b) => { if (x > inst.cap) bad.add('b' + b); });
      const out = sol.filter((b) => b < 0).length;
      const ok = !bad.size && !out;
      let msg = out ? out + ' item' + (out > 1 ? 's' : '') + ' not packed' : 'All items packed';
      if (bad.size) msg += ', ' + bad.size + ' bin' + (bad.size > 1 ? 's' : '') + ' overfull';
      return { ok, msg, bad };
    },
    solve(inst) { return NP.drain(this.live(inst, {})); },
    *live(inst, watch) {
      const n = inst.sizes.length;
      const order = [...Array(n).keys()].sort((a, b) => (inst.sizes[b] > inst.sizes[a] ? 1 : inst.sizes[b] < inst.sizes[a] ? -1 : 0));
      if (sumOf(inst.sizes) > inst.cap * BigInt(inst.bins)) return null;
      const load = new Array(inst.bins).fill(0n);
      const sol = new Array(n).fill(-1);
      watch.view = () => sol.slice();
      let steps = 0;
      const rec = function* (k) {
        if (++steps > (watch.limit || 3e6)) throw new NP.LimitError();
        if ((steps & 15) === 0) yield;
        if (k === n) return true;
        const i = order[k];
        const tried = new Set();
        for (let b = 0; b < inst.bins; b++) {
          const key = load[b].toString();
          if (tried.has(key)) continue; // bins with equal load are interchangeable
          tried.add(key);
          if (load[b] + inst.sizes[i] > inst.cap) continue;
          load[b] += inst.sizes[i]; sol[i] = b;
          if (yield* rec(k + 1)) return true;
          load[b] -= inst.sizes[i]; sol[i] = -1;
        }
        return false;
      };
      return (yield* rec(0)) ? sol : null;
    },
    describe(inst, sol) {
      return Array.from({ length: inst.bins }, (_, b) => 'bin ' + (b + 1) + ': ' + (sol.map((x, i) => (x === b ? (lab(inst, i) ? lab(inst, i) + '=' : '') + inst.sizes[i] : null)).filter(Boolean).join('+') || 'empty')).join(', ');
    },
    render(parent, inst, sol, chk) {
      const l = this.loads(inst, sol);
      const cap = Number(inst.cap) || 1;
      const maxLoad = Math.max(cap, ...l.map(Number));
      const H = 220;
      const row = h('div', { class: 'bins' }, parent);
      for (let b = 0; b < inst.bins; b++) {
        const col = h('div', { class: 'bincol' }, row);
        h('div', { class: 'ptitle' }, col, 'Bin ' + (b + 1) + ': ' + l[b] + ' / ' + inst.cap);
        const bin = h('div', { class: 'bin' + (chk.bad.has('b' + b) ? ' bad' : ''), 'data-el': 'b' + b }, col);
        bin.style.height = (H * maxLoad) / cap + 'px';
        const capLine = h('div', { class: 'capline' }, bin);
        capLine.style.bottom = H + 'px';
        let acc = 0;
        sol.forEach((x, i) => {
          if (x !== b) return;
          const size = Number(inst.sizes[i]);
          const it = h('div', { class: 'bitem', 'data-el': 'n' + i }, bin, (lab(inst, i) ? lab(inst, i) + ': ' : '') + inst.sizes[i].toString());
          it.style.bottom = (H * acc) / cap + 'px';
          it.style.height = Math.max(3, (H * size) / cap) + 'px';
          acc += size;
        });
      }
      const rest = sol.map((x, i) => (x < 0 ? i : -1)).filter((i) => i >= 0);
      h('div', { class: 'ptitle' }, parent, rest.length ? 'Not packed yet (click to put in bin 1):' : 'Everything is packed.');
      const tray = h('div', { class: 'nums' }, parent);
      rest.forEach((i) => h('button', { class: 'num', 'data-el': 'n' + i, type: 'button' }, tray, (lab(inst, i) ? lab(inst, i) + ': ' : '') + inst.sizes[i].toString()));
    },
  });

  // ============================================================ reductions
  const sameIds = (n, note) => Array.from({ length: n }, (_, i) => ({ src: ['n' + i], tgt: ['n' + i], note: note(i) }));

  NP.addReduction({
    id: 'subsetsum-partition',
    from: 'subsetsum',
    to: 'partition',
    name: 'Subset Sum → Partition',
    explain:
      '<p><b>Construction.</b> Keep all the numbers and add one padding number <i>d</i> = |<i>S</i> − 2<i>t</i>|, where <i>S</i> is the total and <i>t</i> the target. ' +
      'Now the grand total is <i>S</i> + <i>d</i>, and a fair split needs each side to hold half of it.</p>' +
      '<p><b>Why it works.</b> If 2<i>t</i> ≤ <i>S</i>, half is <i>S</i> − <i>t</i>, and the side with the padding holds exactly <i>t</i> worth of original numbers. ' +
      'If 2<i>t</i> > <i>S</i>, half is <i>t</i>, and the side without the padding is a subset adding up to <i>t</i>. Either way, fair splits and subsets hitting the target match up.</p>',
    apply(ss) {
      const S = sumOf(ss.nums), t = ss.target;
      const low = 2n * t <= S;
      const d = low ? S - 2n * t : 2n * t - S;
      const nums = ss.nums.concat([d]);
      const labels = ss.labels ? ss.labels.concat(['pad']) : undefined;
      const inst = { nums, labels, padIndex: nums.length - 1 };
      const map = sameIds(ss.nums.length, (i) => 'The number ' + ss.nums[i] + ' is kept as it is.');
      map.push({ src: ['t'], tgt: ['n' + (nums.length - 1)], note: 'The target becomes the padding number ' + d + ' = |' + S + ' − 2×' + t + '|. The ' + (low ? 'numbers sharing its side' : 'numbers on the other side') + ' are the subset.' });
      return { inst, map, low };
    },
    forward(ss, sol, R) {
      // picked numbers go with the padding (low case) or opposite it
      return sol.map((s) => (R.low ? !!s : !s)).concat([true]);
    },
    back(ss, R, sol) {
      const padSide = sol[R.inst.padIndex];
      return ss.nums.map((_, i) => (R.low ? sol[i] === padSide : sol[i] !== padSide));
    },
  });

  NP.addReduction({
    id: 'partition-subsetsum',
    from: 'partition',
    to: 'subsetsum',
    name: 'Partition → Subset Sum',
    explain:
      '<p><b>Construction.</b> Keep the numbers and set the target to half the total. (If the total is odd no fair split exists, so the target is set to something unreachable: total + 1.)</p>' +
      '<p><b>Why it works.</b> A subset adding up to half the total is one side of a fair split; the leftover numbers are the other side.</p>',
    apply(p) {
      const S = sumOf(p.nums);
      const target = S % 2n ? S + 1n : S / 2n;
      const inst = { nums: p.nums.slice(), target, labels: p.labels ? p.labels.slice() : undefined };
      const map = sameIds(p.nums.length, (i) => 'The number ' + p.nums[i] + ' is kept. Picking it means putting it on the right side.');
      map.push({ src: [], tgt: ['t'], note: S % 2n ? 'The total ' + S + ' is odd, so the target ' + target + ' can never be reached.' : 'The target is half of the total ' + S + '.' });
      return { inst, map };
    },
    forward: (p, sol) => sol.map(Boolean),
    back: (p, R, sol) => sol.map(Boolean),
  });

  NP.addReduction({
    id: 'subsetsum-knapsack',
    from: 'subsetsum',
    to: 'knapsack',
    name: 'Subset Sum → Knapsack',
    explain:
      '<p><b>Construction.</b> Each number <i>x</i> becomes an item with weight <i>x</i> and value <i>x</i>. The weight limit and the value goal are both the target <i>t</i>.</p>' +
      '<p><b>Why it works.</b> A packing has weight ≤ <i>t</i> and value ≥ <i>t</i>, but its weight and value are the same number, so it adds up to exactly <i>t</i>.</p>',
    apply(ss) {
      const inst = { w: ss.nums.slice(), v: ss.nums.slice(), cap: ss.target, goal: ss.target, labels: ss.labels ? ss.labels.slice() : undefined };
      const map = sameIds(ss.nums.length, (i) => 'The number ' + ss.nums[i] + ' becomes an item weighing ' + ss.nums[i] + ' and worth ' + ss.nums[i] + '.');
      map.push({ src: ['t'], tgt: ['t'], note: 'The target ' + ss.target + ' is both the weight limit and the value goal.' });
      return { inst, map };
    },
    forward: (ss, sol) => sol.map(Boolean),
    back: (ss, R, sol) => sol.map(Boolean),
  });

  NP.addReduction({
    id: 'partition-binpacking',
    from: 'partition',
    to: 'binpacking',
    name: 'Partition → Bin Packing',
    explain:
      '<p><b>Construction.</b> Each number becomes an item of that size. There are two bins, each holding half of the total (rounded down).</p>' +
      '<p><b>Why it works.</b> The two bins together hold exactly the total, so packing everything means filling both bins to the brim, which is a fair split. With an odd total the items can never fit.</p>',
    apply(p) {
      const S = sumOf(p.nums);
      const inst = { sizes: p.nums.slice(), bins: 2, cap: S / 2n, labels: p.labels ? p.labels.slice() : undefined };
      const map = sameIds(p.nums.length, (i) => 'The number ' + p.nums[i] + ' becomes an item of size ' + p.nums[i] + '. Left side is bin 1, right side is bin 2.');
      map.push({ src: [], tgt: ['b0', 'b1'], note: 'Two bins, each holding half of the total ' + S + '.' });
      return { inst, map };
    },
    forward: (p, sol) => sol.map((s) => (s ? 1 : 0)),
    back: (p, R, sol) => (sol.some((b) => b < 0) ? null : sol.map((b) => b === 1)),
  });
})((globalThis.NP = globalThis.NP || {}));
