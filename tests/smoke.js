// Browser smoke test: loads index.html from disk, walks through every reduction,
// solves, carries solutions both ways, and fails on any page error.
// Run with:  node tests/smoke.js [screenshot-dir]
'use strict';
const path = require('path');
const { chromium } = require('playwright');

(async () => {
  const shots = process.argv[2];
  const browser = await chromium.launch();
  const page = await browser.newPage({ viewport: { width: 1500, height: 1000 } });
  const errors = [];
  page.on('pageerror', (e) => errors.push(e.message));
  page.on('console', (m) => { if (m.type() === 'error') errors.push(m.text()); });
  await page.goto('file://' + path.join(__dirname, '..', 'index.html'));
  await page.waitForSelector('.panel');

  const reductions = await page.evaluate(() => NP.reductions.map((r) => ({ id: r.id, from: r.from })));
  for (const r of reductions) {
    const res = await page.evaluate(async (r) => {
      const P = NP.problems[r.from];
      NP.app.loadPreset(r.from, 0);
      await NP.app.reduceFrom(0, r.id);
      await NP.app.solveNode(0);
      await new Promise((ok) => setTimeout(ok, 200));
      await NP.app.carry('forward');
      const st = NP.app.state;
      const okF = NP.problems[st.chain[1].pid].check(st.chain[1].inst, st.chain[1].sol).ok;
      st.chain[0].sol = P.emptySol(st.chain[0].inst);
      await NP.app.carry('back');
      const okB = P.check(st.chain[0].inst, st.chain[0].sol).ok;
      return { okF, okB };
    }, r);
    // hover something on both sides
    const left = await page.$('#viz-left [data-el]');
    if (left) await left.hover({ force: true, timeout: 2000 });
    const right = await page.$('#viz-right [data-el]');
    if (right) await right.hover({ force: true, timeout: 2000 });
    console.log(r.id.padEnd(16), 'forward ' + (res.okF ? 'ok' : 'FAIL'), 'back ' + (res.okB ? 'ok' : 'FAIL'));
    if (!res.okF || !res.okB) errors.push(r.id + ' carry failed');
    if (shots) await page.screenshot({ path: path.join(shots, r.id + '.png'), fullPage: true });
  }
  // click interactions
  await page.evaluate(() => NP.app.loadPreset('is', 0));
  await page.click('#viz-left [data-el="v4"]');
  const sel = await page.evaluate(() => NP.app.state.chain[0].sol[4]);
  if (!sel) errors.push('clicking a vertex did not select it');
  await browser.close();
  if (errors.length) { console.log('ERRORS:\n' + errors.join('\n')); process.exit(1); }
  console.log('smoke test passed');
})();
