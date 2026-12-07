// Logic problems: SAT with clauses of any length, and Circuit-SAT, with reductions
// SAT → 3-SAT (clause splitting), Circuit-SAT → 3-SAT (Tseitin) and 3-SAT → Circuit-SAT.
(function (NP) {
  'use strict';
  const P3 = NP.problems.sat;
  const sv = (...a) => NP.render.el(...a);
  const lit = (f, l) => (l < 0 ? '¬' : '') + f.varNames[Math.abs(l) - 1];
  const freshNames = (taken, base, count) => {
    const used = new Set(taken), out = [];
    for (let i = 1; out.length < count; i++) if (!used.has(base + i)) out.push(base + i);
    return out;
  };

  // ============================================================ SAT (any clause length)
  NP.addProblem(Object.assign({}, P3, {
    id: 'cnf',
    name: 'SAT',
    about:
      'A formula in conjunctive normal form, with clauses of any length. ' +
      'Click a variable (or any of its literals) to cycle it between unset, true and false.',
    presets: [
      { name: '5 variables, long clauses', text: '(a ∨ b ∨ c ∨ d ∨ e) ∧ (¬a ∨ ¬b) ∧ (¬c ∨ ¬d ∨ ¬e ∨ b) ∧ (a ∨ ¬e)' },
      { name: 'Pigeons: 3 in 2 holes (impossible)', text: '(p1a ∨ p1b) ∧ (p2a ∨ p2b) ∧ (p3a ∨ p3b) ∧ (¬p1a ∨ ¬p2a) ∧ (¬p1a ∨ ¬p3a) ∧ (¬p2a ∨ ¬p3a) ∧ (¬p1b ∨ ¬p2b) ∧ (¬p1b ∨ ¬p3b) ∧ (¬p2b ∨ ¬p3b)' },
      { name: 'One big clause', text: '(x1 ∨ x2 ∨ x3 ∨ x4 ∨ x5 ∨ x6) ∧ (¬x1) ∧ (¬x2 ∨ ¬x3)' },
    ],
    parse(text) {
      // like 3-SAT, but any clause length
      const names = [], idx = new Map(), clauses = [];
      let t = text.replace(/#.*$/gm, '').replace(/[∧&]/g, '\n').replace(/\band\b/gi, '\n').replace(/\)/g, ')\n');
      t = t.replace(/([¬!~-])\s+/g, '$1');
      for (const line of t.split('\n')) {
        const toks = line.split(/[\s|∨,()]+/).filter((s) => s && !/^or$/i.test(s) && s !== '0');
        if (!toks.length) continue;
        const cl = [];
        for (const tok of toks) {
          const m = tok.match(/^([¬!~-]*)(\w[\w']*)$/);
          if (!m) throw new Error('Can\'t read the literal "' + tok + '".');
          if (!idx.has(m[2])) { idx.set(m[2], names.length + 1); names.push(m[2]); }
          const l = m[1].length % 2 ? -idx.get(m[2]) : idx.get(m[2]);
          if (!cl.includes(l)) cl.push(l);
        }
        clauses.push(cl);
      }
      if (!clauses.length) throw new Error('The formula has no clauses.');
      return { numVars: names.length, clauses, varNames: names };
    },
    random() {
      const n = NP.randInt(4, 6), m = NP.randInt(3, 5), clauses = [];
      for (let j = 0; j < m; j++) {
        const vs = NP.shuffle(Array.from({ length: n }, (_, i) => i + 1)).slice(0, NP.randInt(2, Math.min(5, n)));
        clauses.push(vs.map((v) => (NP.rand() < 0.5 ? -v : v)));
      }
      return { numVars: n, clauses, varNames: Array.from({ length: n }, (_, i) => 'x' + (i + 1)) };
    },
    render(parent, inst, sol, chk) { NP.render.sat(parent, inst, sol, chk); },
  }));

  NP.addReduction({
    id: 'cnf-sat',
    from: 'cnf',
    to: 'sat',
    name: 'SAT → 3-SAT',
    explain:
      '<p><b>Construction.</b> Clauses with up to three literals stay. A longer clause (l<sub>1</sub> ∨ … ∨ l<sub>k</sub>) is cut into a chain with new variables y: ' +
      '(l<sub>1</sub> ∨ l<sub>2</sub> ∨ y<sub>1</sub>) ∧ (¬y<sub>1</sub> ∨ l<sub>3</sub> ∨ y<sub>2</sub>) ∧ … ∧ (¬y<sub>k−3</sub> ∨ l<sub>k−1</sub> ∨ l<sub>k</sub>).</p>' +
      '<p><b>Why it works.</b> The y\'s pass a "not yet satisfied" signal along the chain. If no original literal is true, the signal reaches the last link and fails. ' +
      'If one is true, set the y\'s before it to true and the rest to false, and every link holds.</p>',
    apply(f) {
      const long = f.clauses.reduce((s, c) => s + Math.max(0, c.length - 3), 0);
      const ys = freshNames(f.varNames, 'y', long);
      const varNames = f.varNames.concat(ys);
      const clauses = [], map = [], chains = [];
      let y = f.numVars; // next new variable (0-based)
      f.varNames.forEach((nm, i) => map.push({ src: ['x' + i], tgt: ['x' + i], note: 'Variable ' + nm + ' is kept.' }));
      f.clauses.forEach((c, j) => {
        const first = clauses.length;
        const where = []; // literal p -> [clause, position]
        if (c.length <= 3) { clauses.push(c.slice()); c.forEach((_, p) => where.push([first, p])); chains.push(null); }
        else {
          const k = c.length, yv = [];
          for (let t = 0; t < k - 3; t++) yv.push(++y);
          clauses.push([c[0], c[1], yv[0]]); where.push([first, 0], [first, 1]);
          for (let t = 1; t < k - 3; t++) { clauses.push([-yv[t - 1], c[t + 1], yv[t]]); where.push([clauses.length - 1, 1]); }
          clauses.push([-yv[k - 4], c[k - 2], c[k - 1]]); where.push([clauses.length - 1, 1], [clauses.length - 1, 2]);
          chains.push(yv);
        }
        const ids = [];
        for (let q = first; q < clauses.length; q++) ids.push('c' + q);
        map.push({ src: ['c' + j], tgt: ids.concat((chains[j] || []).map((v) => 'x' + (v - 1))), note: c.length <= 3 ? 'Clause ' + (j + 1) + ' is short enough to keep.' : 'Clause ' + (j + 1) + ' has ' + c.length + ' literals, so it becomes a chain of ' + (c.length - 2) + ' clauses linked by new variables.' });
        c.forEach((l, p) => map.push({ src: ['l' + j + '.' + p], tgt: ['l' + where[p][0] + '.' + where[p][1]], note: 'The literal ' + lit(f, l) + ' keeps its place in the chain.' }));
      });
      return { inst: { numVars: varNames.length, clauses, varNames }, map, chains };
    },
    forward(f, sol, R) {
      const out = sol.slice().concat(new Array(R.inst.numVars - f.numVars).fill(false));
      f.clauses.forEach((c, j) => {
        const yv = R.chains[j];
        if (!yv) return;
        const q = c.findIndex((l) => P3.litValue(sol, l) === true) + 1; // 1-based first true literal
        yv.forEach((v, t) => (out[v - 1] = q > t + 2));
      });
      return out;
    },
    back: (f, R, sol) => sol.slice(0, f.numVars),
  });

  // ============================================================ Circuit-SAT
  const OPS = { AND: 2, OR: 2, XOR: 2, NOT: 1 };
  const SYM = { AND: '∧', OR: '∨', XOR: '⊕', NOT: '¬' };
  const nodeId = (inst, j) => (j < inst.inputs.length ? 'x' + j : 'g' + (j - inst.inputs.length));
  const nodeName = (inst, j) => (j < inst.inputs.length ? inst.inputs[j] : inst.gates[j - inst.inputs.length].name);
  function evaluate(inst, sol) {
    const val = sol.slice(0, inst.inputs.length).map((v) => (v === undefined ? null : v));
    for (const g of inst.gates) {
      const a = val[g.args[0]], b = val[g.args[1]];
      let v = null;
      if (g.op === 'NOT') v = a === null ? null : !a;
      else if (g.op === 'AND') v = a === false || b === false ? false : a && b ? true : null;
      else if (g.op === 'OR') v = a === true || b === true ? true : a === false && b === false ? false : null;
      else if (g.op === 'XOR') v = a === null || b === null ? null : a !== b;
      val.push(v);
    }
    return val;
  }
  // Tseitin clauses: variable j + 1 is node j
  function tseitin(inst) {
    const ni = inst.inputs.length, groups = [];
    inst.gates.forEach((g, k) => {
      const z = ni + k + 1, a = g.args[0] + 1, b = g.args[1] + 1;
      const cl = g.op === 'AND' ? [[-z, a], [-z, b], [z, -a, -b]]
        : g.op === 'OR' ? [[z, -a], [z, -b], [-z, a, b]]
          : g.op === 'NOT' ? [[z, a], [-z, -a]]
            : [[-z, a, b], [-z, -a, -b], [z, -a, b], [z, a, -b]];
      groups.push(cl.map((c) => c.filter((l, i) => c.indexOf(l) === i)));
    });
    return { groups, out: [inst.output + 1] };
  }
  NP.circuitTseitin = tseitin;
  NP.addProblem({
    id: 'circuit',
    name: 'Circuit-SAT',
    question: 'Can you set the inputs so that the circuit\'s output is true?',
    about: 'Click an input to cycle it between unset, true and false. Green wires carry true.',
    presets: [
      { name: 'Majority of three', text: 'inputs: a b c\nab = a AND b\nbc = b AND c\nac = a AND c\nm1 = ab OR bc\nm = m1 OR ac\noutput: m' },
      { name: 'Combination lock', text: 'inputs: a b c d\nnb = NOT b\nk1 = a AND nb\nk2 = c XOR d\nk3 = k2 AND c\nopen = k1 AND k3\noutput: open' },
      { name: 'Contradiction (impossible)', text: 'inputs: a b\nna = NOT a\nx = a XOR b\ny = na AND b\nz = x AND y\nw = z AND a\noutput: w' },
    ],
    parse(text) {
      const inputs = [], gates = [], idx = new Map();
      let output = null;
      const name = (s) => { if (!/^\w+$/.test(s)) throw new Error('Names may only use letters, digits and _ ("' + s + '").'); return s; };
      for (const raw of text.split('\n')) {
        const line = raw.replace(/#.*/, '').trim();
        if (!line) continue;
        let m = line.match(/^inputs?\s*:\s*(.*)$/i);
        if (m) { m[1].split(/[\s,]+/).filter(Boolean).forEach((s) => { if (idx.has(s)) throw new Error('"' + s + '" is defined twice.'); idx.set(name(s), inputs.length); inputs.push(s); }); continue; }
        m = line.match(/^output\s*:\s*(\w+)$/i);
        if (m) { output = m[1]; continue; }
        m = line.match(/^(\w+)\s*=\s*(.+)$/);
        if (!m) throw new Error('Can\'t read "' + line + '". Write gates like "g = a AND b" or "g = NOT a".');
        const expr = m[2].replace(/[¬!~]/g, ' NOT ').replace(/[∧&]/g, ' AND ').replace(/[∨|]/g, ' OR ').replace(/[⊕^]/g, ' XOR ').trim().split(/\s+/);
        let op, args;
        if (expr.length === 2 && expr[0].toUpperCase() === 'NOT') { op = 'NOT'; args = [expr[1], expr[1]]; }
        else if (expr.length === 3 && OPS[expr[1].toUpperCase()] === 2) { op = expr[1].toUpperCase(); args = [expr[0], expr[2]]; }
        else throw new Error('Can\'t read the gate "' + line + '". Use AND, OR, XOR with two inputs, or NOT with one.');
        const ai = args.map((a) => { if (!idx.has(a)) throw new Error('"' + a + '" is used before it is defined.'); return idx.get(a); });
        if (idx.has(m[1])) throw new Error('"' + m[1] + '" is defined twice.');
        gates.push({ name: name(m[1]), op, args: ai });
        idx.set(m[1], inputs.length + gates.length - 1);
      }
      if (!inputs.length) throw new Error('Add a line like "inputs: a b c".');
      if (output === null) output = gates.length ? gates[gates.length - 1].name : inputs[0];
      if (!idx.has(output)) throw new Error('The output "' + output + '" is not defined.');
      return { inputs, gates, output: idx.get(output) };
    },
    toText(inst) {
      const nm = (j) => nodeName(inst, j);
      return ['inputs: ' + inst.inputs.join(' ')]
        .concat(inst.gates.map((g) => g.name + ' = ' + (g.op === 'NOT' ? 'NOT ' + nm(g.args[0]) : nm(g.args[0]) + ' ' + g.op + ' ' + nm(g.args[1]))))
        .concat(['output: ' + nm(inst.output)]).join('\n');
    },
    stats: (inst) => inst.inputs.length + ' inputs, ' + inst.gates.length + ' gates',
    random() {
      const ni = NP.randInt(3, 4), ng = NP.randInt(4, 6);
      const inputs = ['a', 'b', 'c', 'd'].slice(0, ni), gates = [];
      for (let k = 0; k < ng; k++) {
        const op = ['AND', 'OR', 'XOR', 'NOT', 'AND', 'OR'][NP.randInt(0, 5)];
        const pool = ni + k;
        // prefer recent nodes so the circuit stays connected
        const pick = () => Math.max(0, pool - 1 - Math.floor(NP.rand() * Math.min(pool, 4)));
        const a = pick();
        let b = op === 'NOT' ? a : NP.randInt(0, pool - 1);
        if (b === a && op !== 'NOT') b = (a + 1) % pool;
        gates.push({ name: 'g' + (k + 1), op, args: [a, b] });
      }
      return { inputs, gates, output: ni + ng - 1 };
    },
    emptySol: (inst) => new Array(inst.inputs.length).fill(null),
    click(inst, sol, el) {
      const m = el.match(/^x(\d+)$/);
      if (!m) return null;
      const out = sol.slice(), v = +m[1];
      out[v] = out[v] === null ? true : out[v] === true ? false : null;
      return out;
    },
    check(inst, sol) {
      const val = evaluate(inst, sol);
      const o = val[inst.output];
      const unset = sol.filter((v) => v === null).length;
      const bad = new Set(o === false ? [nodeId(inst, inst.output)] : []);
      let msg = 'Output is ' + (o === null ? 'unknown' : o ? 'true' : 'false');
      if (unset) msg += ', ' + unset + ' input' + (unset > 1 ? 's' : '') + ' unset';
      return { ok: o === true, msg, bad };
    },
    solve(inst) {
      const { groups, out } = tseitin(inst);
      const a = NP.solvers.sat(inst.inputs.length + inst.gates.length, groups.flat().concat([out]));
      return a ? a.slice(0, inst.inputs.length) : null;
    },
    describe: (inst, sol) => inst.inputs.map((n, i) => n + '=' + (sol[i] === null ? '?' : sol[i] ? 'T' : 'F')).join(', '),
    render(parent, inst, sol) {
      const ni = inst.inputs.length, N = ni + inst.gates.length;
      const val = evaluate(inst, sol);
      const depth = new Array(N).fill(0);
      inst.gates.forEach((g, k) => (depth[ni + k] = 1 + Math.max(...g.args.map((a) => depth[a]))));
      const cols = [];
      for (let j = 0; j < N; j++) (cols[depth[j]] = cols[depth[j]] || []).push(j);
      const DX = 130, DY = 66, pos = [];
      const tallest = Math.max(...cols.map((c) => c.length));
      cols.forEach((c, d) => c.forEach((j, i) => (pos[j] = [d * DX, (i - (c.length - 1) / 2) * DY])));
      const minY = -((tallest - 1) / 2) * DY - 40, H = (tallest - 1) * DY + 90, W = (cols.length - 1) * DX + 170;
      const svg = sv('svg', { viewBox: [-50, minY, W, H].join(' '), class: 'viz circuit', preserveAspectRatio: 'xMidYMid meet' }, parent);
      svg.style.aspectRatio = W + ' / ' + H;
      svg.style.maxWidth = Math.min(820, W * 1.4) + 'px';
      const vcls = (v) => (v === true ? ' on' : v === false ? ' off' : '');
      const gW = 26;
      inst.gates.forEach((g, k) => {
        const j = ni + k, [x2, y2] = pos[j];
        const args = g.op === 'NOT' ? [g.args[0]] : g.args;
        args.forEach((a, s) => {
          const [x1, y1] = pos[a];
          const sx = x1 + (a < ni ? 16 : gW), ty = y2 + (args.length === 2 ? (s ? 9 : -9) : 0), tx = x2 - gW;
          const mx = (sx + tx) / 2;
          sv('path', { d: 'M' + sx + ',' + y1 + ' C' + mx + ',' + y1 + ' ' + mx + ',' + ty + ' ' + tx + ',' + ty, class: 'wire' + vcls(val[a]), 'data-el': 'w' + a + '-' + j + ' ' + nodeId(inst, a) }, svg);
        });
      });
      // output wire
      const [ox, oy] = pos[inst.output];
      const oEnd = (cols.length - 1) * DX + 50;
      sv('line', { x1: ox + (inst.output < ni ? 16 : gW), y1: oy, x2: oEnd, y2: oy, class: 'wire' + vcls(val[inst.output]), 'data-el': nodeId(inst, inst.output) }, svg);
      const og = sv('g', { class: 'outmark' + vcls(val[inst.output]), transform: 'translate(' + (oEnd + 6) + ',' + oy + ')', 'data-el': nodeId(inst, inst.output) }, svg);
      sv('path', { d: 'M0,-11 L18,0 L0,11 Z' }, og);
      sv('text', { x: 9, y: 26 }, og, val[inst.output] === null ? 'out ?' : val[inst.output] ? 'out = T' : 'out = F');
      inst.inputs.forEach((nm, i) => {
        const g = sv('g', { class: 'cin var' + (val[i] === true ? ' t' : val[i] === false ? ' f' : ''), 'data-el': 'x' + i, transform: 'translate(' + pos[i][0] + ',' + pos[i][1] + ')' }, svg);
        sv('circle', { r: 16 }, g);
        sv('text', { y: 5 }, g, nm.length > 4 ? nm.slice(0, 4) : nm);
        sv('text', { y: -21, class: 'val' }, g, val[i] === null ? '' : val[i] ? 'T' : 'F');
      });
      inst.gates.forEach((gt, k) => {
        const j = ni + k;
        const g = sv('g', { class: 'gate' + vcls(val[j]) + (j === inst.output ? ' output' : ''), 'data-el': 'g' + k, transform: 'translate(' + pos[j][0] + ',' + pos[j][1] + ')' }, svg);
        sv('rect', { x: -gW, y: -17, width: 2 * gW, height: 34, rx: gt.op === 'OR' || gt.op === 'XOR' ? 17 : 5 }, g);
        sv('text', { y: 5 }, g, SYM[gt.op] + ' ' + gt.op);
        sv('text', { y: 30, class: 'gname' }, g, gt.name);
      });
    },
  });

  NP.addReduction({
    id: 'circuit-sat',
    from: 'circuit',
    to: 'sat',
    name: 'Circuit-SAT → 3-SAT',
    explain:
      '<p><b>Construction (Tseitin).</b> Every input and every gate gets a variable. Each gate adds a few clauses that say "this variable equals the gate applied to its inputs", ' +
      'for example z = a ∧ b becomes (¬z ∨ a) ∧ (¬z ∨ b) ∧ (z ∨ ¬a ∨ ¬b). One last clause says the output variable is true.</p>' +
      '<p><b>Why it works.</b> The gate clauses force every gate variable to the value the circuit computes, so the formula is satisfiable exactly when some input makes the output true. ' +
      'No clause has more than three literals, so it is 3-SAT straight away.</p>',
    apply(c) {
      const { groups, out } = tseitin(c);
      const ni = c.inputs.length;
      const varNames = c.inputs.concat(c.gates.map((g) => g.name));
      const clauses = [], map = [];
      c.inputs.forEach((nm, i) => map.push({ src: ['x' + i], tgt: ['x' + i], note: 'Input ' + nm + ' becomes a variable.' }));
      groups.forEach((cl, k) => {
        const ids = cl.map((_, q) => 'c' + (clauses.length + q));
        cl.forEach((x) => clauses.push(x));
        const g = c.gates[k];
        map.push({ src: ['g' + k], tgt: ['x' + (ni + k)].concat(ids), note: 'Gate ' + g.name + ' (' + g.op + ') becomes a variable plus ' + cl.length + ' clauses forcing it to equal the gate\'s result.' });
      });
      map.push({ src: [nodeId(c, c.output)], tgt: ['c' + clauses.length], note: 'The last clause says the output is true.' });
      clauses.push(out);
      return { inst: { numVars: varNames.length, clauses, varNames }, map };
    },
    forward: (c, sol) => evaluate(c, sol),
    back: (c, R, sol) => sol.slice(0, c.inputs.length),
  });

  NP.addReduction({
    id: 'sat-circuit',
    from: 'sat',
    to: 'circuit',
    name: '3-SAT → Circuit-SAT',
    explain:
      '<p><b>Construction.</b> The variables become inputs. A negated literal goes through a NOT gate, each clause is a chain of OR gates, and the clauses are joined by a chain of AND gates whose end is the output.</p>' +
      '<p><b>Why it works.</b> The circuit computes the formula, so it outputs true exactly for the satisfying assignments.</p>',
    apply(f) {
      const ni = f.numVars;
      const taken = new Set(f.varNames);
      const fresh = (base) => { let s = base; while (taken.has(s)) s += '_'; taken.add(s); return s; };
      const gates = [], map = [];
      const notOf = {};
      const node = (l) => {
        const v = Math.abs(l) - 1;
        if (l > 0) return v;
        if (notOf[v] === undefined) { gates.push({ name: fresh('not_' + f.varNames[v]), op: 'NOT', args: [v, v] }); notOf[v] = ni + gates.length - 1; }
        return notOf[v];
      };
      const clauseNode = [];
      f.clauses.forEach((c, j) => {
        const start = gates.length;
        let cur = node(c[0]);
        for (let p = 1; p < c.length; p++) {
          const b = node(c[p]);
          gates.push({ name: fresh(p === c.length - 1 ? 'C' + (j + 1) : 'C' + (j + 1) + '_' + p), op: 'OR', args: [cur, b] });
          cur = ni + gates.length - 1;
        }
        clauseNode.push(cur);
        const ids = [];
        for (let k = start; k < gates.length; k++) if (gates[k].op === 'OR') ids.push('g' + k);
        map.push({ src: ['c' + j], tgt: ids.length ? ids : [cur < ni ? 'x' + cur : 'g' + (cur - ni)], note: 'Clause ' + (j + 1) + ' becomes ' + (ids.length ? 'a chain of OR gates.' : 'a single wire.') });
      });
      let out = clauseNode[0];
      const andIds = [];
      for (let j = 1; j < clauseNode.length; j++) {
        gates.push({ name: fresh(j === clauseNode.length - 1 ? 'F' : 'and' + j), op: 'AND', args: [out, clauseNode[j]] });
        out = ni + gates.length - 1;
        andIds.push('g' + (out - ni));
      }
      f.varNames.forEach((nm, i) => map.push({ src: ['x' + i], tgt: ['x' + i].concat(notOf[i] !== undefined ? ['g' + (notOf[i] - ni)] : []), note: nm + ' becomes an input' + (notOf[i] !== undefined ? ', with a NOT gate for ¬' + nm + '.' : '.') }));
      return { inst: { inputs: f.varNames.slice(), gates, output: out }, map };
    },
    forward: (f, sol) => sol.slice(),
    back: (f, R, sol) => sol.slice(),
  });
})((globalThis.NP = globalThis.NP || {}));
