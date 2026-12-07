// Checks every reduction on the built-in samples and on random instances:
//  * source and target have the same yes/no answer,
//  * a source solution carried forward is a valid target solution,
//  * a target solution carried back is a valid source solution.
// Run with:  node tests/run-tests.js
'use strict';
const fs = require('fs');
const path = require('path');
const vm = require('vm');

const ctx = { console, BigInt, Math };
ctx.globalThis = ctx;
vm.createContext(ctx);
const root = path.join(__dirname, '..');
const html = fs.readFileSync(path.join(root, 'index.html'), 'utf8');
const scripts = [...html.matchAll(/<script src="([^"]+)"/g)].map((m) => m[1]).filter((s) => !/render|app/.test(s));
for (const s of scripts) vm.runInContext(fs.readFileSync(path.join(root, s), 'utf8'), ctx, { filename: s });
const NP = ctx.NP;
NP.rand = NP.mulberry32(12345);

let failures = 0, checks = 0;
const fail = (msg) => { failures++; console.log('FAIL: ' + msg); };

function instancesFor(pid, randomCount) {
  const p = NP.problems[pid];
  const out = p.presets.map((pr) => {
    const inst = p.parse(pr.text);
    if (pr.pos && inst.n === pr.pos.length) inst.pos = pr.pos;
    return { name: pr.name, inst };
  });
  for (let i = 0; i < randomCount; i++) out.push({ name: 'random #' + i, inst: p.random() });
  return out;
}

function solve(pid, inst) {
  try { return { sol: NP.problems[pid].solve(inst), ok: true }; } catch (e) {
    if (e.name === 'LimitError') return { ok: false };
    throw e;
  }
}

for (const r of NP.reductions) {
  const P = NP.problems[r.from], Q = NP.problems[r.to];
  const insts = instancesFor(r.from, r.from === 'vc' ? 6 : 10);
  for (const { name, inst } of insts) {
    const label = r.id + ' on ' + name;
    // round trip through text
    const again = P.parse(P.toText(inst));
    if (P.toText(again) !== P.toText(inst)) fail(label + ': text round trip changed the instance');
    const R = r.apply(inst);
    const t = Q.parse(Q.toText(R.inst));
    if (Q.toText(t) !== Q.toText(R.inst)) fail(label + ': target text round trip changed the instance');
    const a = solve(r.from, inst), b = solve(r.to, R.inst);
    if (a.ok && a.sol) {
      // forward then back must give valid solutions even when the target is too big to solve
      const fw = r.forward(inst, a.sol, R);
      if (!fw || !Q.check(R.inst, fw).ok) fail(label + ': forward-mapped solution is invalid');
      else {
        const bk = r.back(inst, R, fw);
        if (!bk || !P.check(inst, bk).ok) fail(label + ': forward-then-back solution is invalid');
      }
      checks++;
    }
    if (!a.ok || !b.ok) { console.log('skip (too big to solve both): ' + label); continue; }
    checks++;
    if (!!a.sol !== !!b.sol) fail(label + ': source answer ' + !!a.sol + ' but target answer ' + !!b.sol);
    if (a.sol) {
      if (!P.check(inst, a.sol).ok) fail(label + ': source solver returned an invalid solution');
      const fw = r.forward(inst, a.sol, R);
      if (!fw || !Q.check(R.inst, fw).ok) fail(label + ': forward-mapped solution is invalid: ' + (fw ? Q.check(R.inst, fw).msg : 'null'));
    }
    if (b.sol) {
      if (!Q.check(R.inst, b.sol).ok) fail(label + ': target solver returned an invalid solution');
      const bk = r.back(inst, R, b.sol);
      if (!bk || !P.check(inst, bk).ok) fail(label + ': back-mapped solution is invalid: ' + (bk ? P.check(inst, bk).msg : 'null'));
    }
  }
}
// problem self-checks
for (const pid of NP.problemOrder) {
  for (const { name, inst } of instancesFor(pid, 3)) {
    const p = NP.problems[pid];
    const s = solve(pid, inst);
    if (s.ok && s.sol && !p.check(inst, s.sol).ok) fail(pid + ' ' + name + ': solver solution fails check');
    checks++;
  }
}
console.log(checks + ' checks, ' + failures + ' failures');
process.exit(failures ? 1 : 0);
