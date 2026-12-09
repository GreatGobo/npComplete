// Factoring: write N as p × q with p, q ≥ 2. Not believed to be NP-complete, but it is in NP, so it
// reduces to SAT: build a binary multiplier for p × q out of AND/XOR/OR gates, write each gate as
// clauses (Tseitin), and fix the product's bits to N. Any satisfying assignment spells out p and q.
// Also Factoring → Circuit-SAT with the same multiplier, checked by an AND of the product bits.
(function (NP) {
  'use strict';
  const MAX_N = 1000000;
  const sv = (...a) => NP.render.el(...a);
  const bitLen = (N) => N.toString(2).length;
  // p holds the smaller factor (at most √N), q the larger one (at most N/2)
  const widths = (N) => { const n = bitLen(N); return { n, a: Math.ceil(n / 2), b: n - 1 }; };
  const valueOf = (bits) => bits.reduce((s, x, i) => (x ? s + 2 ** i : s), 0);
  const bitsOf = (x, w) => Array.from({ length: w }, (_, i) => !!(Math.floor(x / 2 ** i) % 2));
  const pqOf = (inst, sol) => { const { a, b } = widths(inst.N); return { p: valueOf(sol.slice(0, a)), q: valueOf(sol.slice(a, a + b)) }; };

  // ------------------------------------------------------------ the multiplier
  // Variables 1..a are p's bits, a+1..a+b are q's bits, then one variable per gate in order.
  // Partial products p_i ∧ q_j land in column i + j; each column is added up with full adders
  // (three bits in, a sum bit stays, a carry moves left) and half adders until one bit is left.
  function multiplier(N) {
    const { n, a, b } = widths(N);
    const names = [], gates = [];
    const P = [], Q = [];
    for (let i = 0; i < a; i++) { names.push('p' + i); P.push(names.length); }
    for (let j = 0; j < b; j++) { names.push('q' + j); Q.push(names.length); }
    const gate = (name, op, x, y, info) => { names.push(name); gates.push(Object.assign({ name, op, args: [x, y], v: names.length }, info)); return names.length; };
    const cols = Array.from({ length: a + b + 1 }, () => []);
    const pp = [];
    for (let i = 0; i < a; i++) {
      pp.push([]);
      for (let j = 0; j < b; j++) { const v = gate('m' + i + '_' + j, 'AND', P[i], Q[j], { pp: [i, j] }); pp[i].push(v); cols[i + j].push(v); }
    }
    const out = [], adders = cols.map(() => ({ full: 0, half: 0 }));
    for (let w = 0; w < cols.length; w++) {
      const col = cols[w];
      let k = 0;
      while (col.length >= 2) {
        const tag = w + '_' + k++, info = { col: w };
        if (col.length >= 3) {
          const [x, y, z] = col.splice(0, 3);
          const t = gate('t' + tag, 'XOR', x, y, info);
          const s = gate('s' + tag, 'XOR', t, z, info);
          const c1 = gate('g' + tag, 'AND', x, y, info);
          const c2 = gate('h' + tag, 'AND', t, z, info);
          const c = gate('c' + tag, 'OR', c1, c2, info);
          col.push(s); cols[w + 1].push(c); adders[w].full++;
        } else {
          const [x, y] = col.splice(0, 2);
          const s = gate('s' + tag, 'XOR', x, y, info);
          const c = gate('c' + tag, 'AND', x, y, info);
          col.push(s); cols[w + 1].push(c); adders[w].half++;
        }
      }
      out.push(col.length ? col[0] : 0); // 0: nothing reaches this column, the bit is always 0
    }
    while (out.length > n && !out[out.length - 1]) out.pop();
    return { n, a, b, names, gates, P, Q, pp, out, adders };
  }
  function evaluate(M, sol) {
    const val = [null].concat(sol.slice(0, M.a + M.b).map(Boolean));
    for (const g of M.gates) {
      const x = val[g.args[0]], y = val[g.args[1]];
      val[g.v] = g.op === 'AND' ? x && y : g.op === 'OR' ? x || y : x !== y;
    }
    return val;
  }
  function tseitin(g) {
    const z = g.v, [a, b] = g.args;
    return g.op === 'AND' ? [[-z, a], [-z, b], [z, -a, -b]]
      : g.op === 'OR' ? [[z, -a], [z, -b], [-z, a, b]]
        : [[-z, a, b], [-z, -a, -b], [z, -a, b], [z, a, -b]];
  }
  const nBit = (N, w) => Math.floor(N / 2 ** w) % 2 === 1;
  const pow2 = (w) => '2' + String(w).replace(/\d/g, (d) => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);

  // ------------------------------------------------------------ the problem
  NP.addProblem({
    id: 'factoring',
    name: 'Factoring',
    question: 'Can you write N as p × q, with p and q both at least 2?',
    about:
      'Click the bits of p and q to flip them. The long multiplication underneath shows the partial products and the product, bit by bit, against N. ' +
      'p is the smaller factor (it gets enough bits for √N) and q the larger. ' +
      'Saying yes or no here is easy, since primality tests run in polynomial time; finding p and q is the hard part, and nobody knows a fast way. ' +
      'Factoring is in NP, but it is not believed to be NP-complete.',
    presets: [
      { name: '15 = 3 × 5', text: 'N = 15' },
      { name: '143 = 11 × 13', text: 'N = 143' },
      { name: '221 = 13 × 17', text: 'N = 221' },
      { name: '1001 = 7 × 11 × 13', text: 'N = 1001' },
      { name: '97 (prime, impossible)', text: 'N = 97' },
    ],
    parse(text) {
      const m = text.replace(/#.*/g, '').trim().match(/^(?:N\s*[=:]\s*)?([\d_ ,]+)$/i);
      if (!m) throw new Error('Write the number to factor, like "N = 143".');
      const N = Number(m[1].replace(/[_ ,]/g, ''));
      if (!Number.isSafeInteger(N) || N < 4) throw new Error('N must be a whole number of at least 4.');
      if (N > MAX_N) throw new Error('N can be at most ' + MAX_N.toLocaleString('en-US') + ' here, so the multiplier circuit stays drawable.');
      return { N };
    },
    toText: (inst) => 'N = ' + inst.N,
    stats(inst) { const { n, a, b } = widths(inst.N); return 'N = ' + inst.N + ' (' + n + ' bits), p: ' + a + ' bits, q: ' + b + ' bits'; },
    random() {
      if (NP.rand() < 0.2) {
        const primes = [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127];
        return { N: primes[NP.randInt(0, primes.length - 1)] };
      }
      return { N: NP.randInt(2, 19) * NP.randInt(3, 31) };
    },
    emptySol: (inst) => new Array(widths(inst.N).a + widths(inst.N).b).fill(false),
    click(inst, sol, id) {
      const m = id.match(/^([pq])(\d+)$/);
      if (!m) return null;
      const out = sol.slice(), k = +m[2] + (m[1] === 'q' ? widths(inst.N).a : 0);
      out[k] = !out[k];
      return out;
    },
    check(inst, sol) {
      const { p, q } = pqOf(inst, sol), prod = p * q;
      const bad = new Set();
      if (p < 2) bad.add('pv');
      if (q < 2) bad.add('qv');
      const ok = prod === inst.N && p >= 2 && q >= 2;
      let msg = p + ' × ' + q + ' = ' + prod + (prod === inst.N ? '' : ', not ' + inst.N);
      if (prod === inst.N && !ok) msg += ', but both factors must be at least 2';
      return { ok, msg, bad };
    },
    solve(inst) {
      const { a, b } = widths(inst.N);
      for (let p = 2; p * p <= inst.N; p++) if (inst.N % p === 0) return bitsOf(p, a).concat(bitsOf(inst.N / p, b));
      return null;
    },
    live: function* (inst, watch) {
      const { a, b } = widths(inst.N);
      let cur = 2;
      watch.view = () => bitsOf(cur, a).concat(bitsOf(Math.floor(inst.N / cur), b));
      for (; cur * cur <= inst.N; cur++) {
        if (inst.N % cur === 0) return bitsOf(cur, a).concat(bitsOf(inst.N / cur, b));
        if ((cur & 15) === 0) yield;
      }
      return null;
    },
    describe(inst, sol) { const { p, q } = pqOf(inst, sol); return inst.N + ' = ' + p + ' × ' + q; },
    render(parent, inst, sol, chk) {
      const { n, a, b } = widths(inst.N);
      const { p, q } = pqOf(inst, sol), prod = p * q;
      const W = a + b, D = 30, S = 24;
      const x = (w) => (W - 1 - w) * D;
      const width = W * D + 150, rows = a + 6;
      const svg = sv('svg', { viewBox: [-70, -10, width + 10, rows * 32 + 30].join(' '), class: 'viz factor', preserveAspectRatio: 'xMidYMid meet' }, parent);
      svg.style.aspectRatio = (width + 10) + ' / ' + (rows * 32 + 30);
      svg.style.maxWidth = Math.min(820, (width + 10) * 1.5) + 'px';
      const right = x(0) + S + 14;
      const bit = (w, y, on, id, cls, click) => {
        const g = sv('g', { class: 'fbit' + (on ? ' on' : '') + (cls ? ' ' + cls : '') + (click ? ' click' : ''), 'data-el': id, transform: 'translate(' + x(w) + ',' + y + ')' }, svg);
        sv('rect', { width: S, height: S, rx: 4 }, g);
        sv('text', { x: S / 2, y: S / 2 + 5 }, g, on ? '1' : '0');
        return g;
      };
      const label = (y, txt, cls) => sv('text', { x: -12, y: y + S / 2 + 5, class: 'flabel ' + (cls || '') }, svg, txt);
      const value = (y, txt, id, cls) => sv('text', { x: right, y: y + S / 2 + 5, class: 'fval ' + (cls || ''), 'data-el': id }, svg, txt);
      const rule = (y, from) => sv('line', { x1: x(from) - 6, x2: x(0) + S + 6, y1: y, y2: y, class: 'frule' }, svg);
      let y = 0;
      for (let j = 0; j < b; j++) bit(j, y, sol[a + j], 'q' + j, '', true);
      label(y, 'q'); value(y, '= ' + q, 'qv', chk.bad.has('qv') ? 'bad' : '');
      y += 32;
      for (let i = 0; i < a; i++) bit(i, y, sol[i], 'p' + i, '', true);
      label(y, '× p'); value(y, '= ' + p, 'pv', chk.bad.has('pv') ? 'bad' : '');
      y += 32; rule(y - 4, W - 1);
      for (let i = 0; i < a; i++) {
        for (let j = 0; j < b; j++) bit(i + j, y, sol[i] && sol[a + j], 'm' + i + '.' + j, 'pp');
        y += 32;
      }
      rule(y - 4, W - 1);
      for (let w = 0; w < W; w++) bit(w, y, nBit(prod, w), 'o' + w, nBit(prod, w) !== nBit(inst.N, w) ? 'bad' : '');
      label(y, 'p·q'); value(y, '= ' + prod, 'o');
      y += 32;
      for (let w = 0; w < n; w++) bit(w, y, nBit(inst.N, w), 't' + w + ' o' + w, 'target');
      label(y, 'N'); value(y, '= ' + inst.N, 'N', 'strong');
      y += 30;
      for (let w = 0; w < W; w++) sv('text', { x: x(w) + S / 2, y: y + 8, class: 'fweight' }, svg, pow2(w));
    },
  });

  // ------------------------------------------------------------ the reductions
  const oneWay =
    '<p class="note"><b>Only one way.</b> This shows that Factoring is no harder than SAT, which is true of every problem in NP. ' +
    'It does <i>not</i> make Factoring NP-complete: for that, SAT would have to reduce to Factoring, and nobody knows how. ' +
    'Most researchers think it can\'t be done, because Factoring\'s decision version is in NP ∩ coNP, and it being NP-complete would mean NP = coNP.</p>';

  function mapCommon(M, varId, clauseIds) {
    const map = [];
    for (let i = 0; i < M.a; i++) map.push({ src: ['p' + i], tgt: [varId(M.P[i])], note: 'Bit ' + i + ' of p (worth ' + 2 ** i + ') is an input variable.' });
    for (let j = 0; j < M.b; j++) map.push({ src: ['q' + j], tgt: [varId(M.Q[j])], note: 'Bit ' + j + ' of q (worth ' + 2 ** j + ') is an input variable.' });
    for (const g of M.gates) if (g.pp) {
      const [i, j] = g.pp;
      map.push({ src: ['m' + i + '.' + j], tgt: [varId(g.v)].concat(clauseIds(g)), note: 'Partial product p' + i + ' ∧ q' + j + ' is an AND gate, worth ' + pow2(i + j) + '.' });
    }
    M.adders.forEach((ad, w) => {
      const gs = M.gates.filter((g) => g.col === w);
      if (!gs.length && !M.out[w]) return;
      const parts = [];
      if (ad.full) parts.push(ad.full + ' full adder' + (ad.full > 1 ? 's' : '') + ' (two XORs, two ANDs and an OR each)');
      if (ad.half) parts.push(ad.half + ' half adder' + (ad.half > 1 ? 's' : '') + ' (an XOR and an AND)');
      map.push({ src: ['o' + w], tgt: gs.map((g) => varId(g.v)).concat(...gs.map(clauseIds)).concat(M.out[w] ? [varId(M.out[w])] : []), note: 'Column ' + w + ' of the sum' + (parts.length ? ' is added up by ' + parts.join(' and ') + '; carries move one column left.' : ' has a single bit, so it needs no adder.') });
    });
    return map;
  }

  NP.addReduction({
    id: 'factoring-cnf',
    from: 'factoring',
    to: 'cnf',
    name: 'Factoring → SAT',
    explain:
      '<p><b>Construction.</b> Give every bit of p and q a variable. Build the school long multiplication as a circuit: each partial product p<sub>i</sub> ∧ q<sub>j</sub> is an AND gate, ' +
      'and each column of the sum is added up with full adders (sum = x ⊕ y ⊕ z, carry = majority) and half adders, carries moving one column left. ' +
      'Every gate gets a variable and the Tseitin clauses that force it to equal its result, for example z = a ∧ b becomes (¬z ∨ a) ∧ (¬z ∨ b) ∧ (z ∨ ¬a ∨ ¬b). ' +
      'Then one-literal clauses fix each product bit to the matching bit of N, and two more clauses say p ≥ 2 and q ≥ 2 (some bit other than the lowest is set).</p>' +
      '<p><b>Why it works.</b> The gate clauses leave no freedom: once p and q are chosen, every other variable is forced to what the multiplier computes. ' +
      'So the formula is satisfiable exactly when some p, q ≥ 2 multiply to N, and reading off the first variables of any satisfying assignment gives the factors. ' +
      'The formula has about n² variables and clauses for an n-bit N: polynomial, as a reduction must be.</p>' + oneWay,
    apply(inst) {
      const M = multiplier(inst.N);
      const clauses = [], gateClauses = new Map();
      for (const g of M.gates) {
        const ids = [];
        for (const c of tseitin(g)) { ids.push('c' + clauses.length); clauses.push(c); }
        gateClauses.set(g, ids);
      }
      const varId = (v) => 'x' + (v - 1);
      const map = mapCommon(M, varId, (g) => gateClauses.get(g));
      for (let w = 0; w < M.out.length; w++) {
        const one = nBit(inst.N, w), v = M.out[w];
        const id = 'c' + clauses.length;
        if (v) clauses.push([one ? v : -v]);
        else if (one) { const z = M.names.length; clauses.push([z], [-z]); } // cannot happen for N ≥ 4, kept for safety
        else continue;
        map.push({ src: ['t' + w, 'o' + w], tgt: [id, varId(v)], note: 'Bit ' + w + ' of N is ' + (one ? 1 : 0) + ', so a one-literal clause forces product bit ' + w + ' to ' + (one ? 'true.' : 'false.') });
      }
      map.push({ src: ['pv'], tgt: ['c' + clauses.length], note: 'p ≥ 2: at least one of p\'s bits above the lowest is true.' });
      clauses.push(M.P.slice(1));
      map.push({ src: ['qv'], tgt: ['c' + clauses.length], note: 'q ≥ 2: at least one of q\'s bits above the lowest is true.' });
      clauses.push(M.Q.slice(1));
      return { inst: { numVars: M.names.length, clauses, varNames: M.names.slice() }, map, M };
    },
    forward: (inst, sol, R) => evaluate(R.M, sol).slice(1),
    back: (inst, R, a) => a.slice(0, R.M.a + R.M.b).map(Boolean),
  });

  NP.addReduction({
    id: 'factoring-circuit',
    from: 'factoring',
    to: 'circuit',
    name: 'Factoring → Circuit-SAT',
    explain:
      '<p><b>Construction.</b> The inputs are the bits of p and q. AND gates make the partial products p<sub>i</sub> ∧ q<sub>j</sub>, and full and half adders sum each column, carries moving left. ' +
      'Each product bit that must be 0 goes through a NOT gate. Two OR chains check that p and q each have a bit above the lowest set (so both are at least 2), and a chain of AND gates joins all the checks into the output.</p>' +
      '<p><b>Why it works.</b> The circuit outputs true exactly when p × q = N with p, q ≥ 2. Going on with Circuit-SAT → 3-SAT gives the same formula as Factoring → SAT, plus the output clause.</p>' + oneWay,
    apply(inst) {
      const M = multiplier(inst.N);
      const node = (v) => v - 1; // variable v is circuit node v − 1 (inputs first, gates in order)
      const ni = M.a + M.b;
      const gates = M.gates.map((g) => ({ name: g.name, op: g.op, args: g.args.map(node) }));
      const add = (name, op, x, y) => { gates.push({ name, op, args: [x, y === undefined ? x : y] }); return ni + gates.length - 1; };
      const gid = (j) => (j < ni ? 'x' + j : 'g' + (j - ni));
      const varId = (v) => gid(node(v));
      const map = mapCommon(M, varId, () => []);
      const checks = [];
      for (let w = 0; w < M.out.length; w++) {
        const one = nBit(inst.N, w), v = M.out[w];
        if (!v) { if (one) { const z = add('zero', 'XOR', 0, 0); checks.push(z); } continue; }
        const c = one ? node(v) : add('not_b' + w, 'NOT', node(v));
        checks.push(c);
        map.push({ src: ['t' + w, 'o' + w], tgt: [gid(c), varId(v)], note: 'Bit ' + w + ' of N is ' + (one ? '1, so product bit ' + w + ' goes straight into the final AND chain.' : '0, so product bit ' + w + ' goes through a NOT gate into the final AND chain.') });
      }
      const orChain = (bits, base) => {
        let cur = node(bits[0]);
        const ids = [];
        for (let k = 1; k < bits.length; k++) { cur = add(base + k, 'OR', cur, node(bits[k])); ids.push(gid(cur)); }
        return { cur, ids };
      };
      const pOk = orChain(M.P.slice(1), 'p_ok'), qOk = orChain(M.Q.slice(1), 'q_ok');
      map.push({ src: ['pv'], tgt: [gid(pOk.cur)].concat(pOk.ids), note: 'p ≥ 2: an OR of p\'s bits above the lowest.' });
      map.push({ src: ['qv'], tgt: [gid(qOk.cur)].concat(qOk.ids), note: 'q ≥ 2: an OR of q\'s bits above the lowest.' });
      checks.push(pOk.cur, qOk.cur);
      let out = checks[0];
      const andIds = [];
      for (let k = 1; k < checks.length; k++) { out = add(k === checks.length - 1 ? 'ok' : 'all' + k, 'AND', out, checks[k]); andIds.push(gid(out)); }
      map.push({ src: ['N'], tgt: andIds, note: 'The output is the AND of all the checks: every product bit matches N, p ≥ 2 and q ≥ 2.' });
      const names = M.names.slice(0, ni);
      return { inst: { inputs: names, gates, output: out }, map, M };
    },
    forward: (inst, sol) => sol.slice(),
    back: (inst, R, a) => a.slice(0, R.M.a + R.M.b).map(Boolean),
  });
})((globalThis.NP = globalThis.NP || {}));
