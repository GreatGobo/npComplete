// Exact (exponential-time) solvers for small instances. Each one gives up with NP.LimitError
// after a step budget so the page never hangs on a big instance.
(function (NP) {
  'use strict';
  const S = (NP.solvers = {});
  // Every search is a generator that pauses (yields) every few dozen steps, so the page can show
  // its progress; watch.peek() returns the attempt in progress. NP.drain runs one to the end.
  NP.drain = (gen) => { let r; do r = gen.next(); while (!r.done); return r.value; };
  const live = (name) => (S[name] = (...args) => NP.drain(S[name + 'Live'](...args)));

  // ---------- SAT: DPLL with unit propagation ----------
  // clauses: arrays of non-zero ints (+v / -v, variables 1..numVars)
  // fixed: optional array of null/true/false to pin variables.
  S.satLive = function* (numVars, clauses, fixed, limit, watch) {
    limit = limit || 3e6;
    let cur = null;
    if (watch) watch.peek = () => cur && Array.from(cur, (v) => (v === 1 ? true : v === 0 ? false : null));
    let steps = 0;
    const start = new Int8Array(numVars).fill(-1);
    if (fixed) fixed.forEach((v, i) => { if (v === true) start[i] = 1; else if (v === false) start[i] = 0; });
    const val = (lit, a) => {
      const v = a[Math.abs(lit) - 1];
      if (v < 0) return -1;
      return (lit > 0) === (v === 1) ? 1 : 0;
    };
    const deadline = limit === Infinity ? 0 : Date.now() + 8000;
    function* rec(a) {
      if (++steps > limit || (deadline && (steps & 15) === 0 && Date.now() > deadline)) throw new NP.LimitError();
      cur = a;
      if ((steps & 15) === 0) yield;
      let changed = true;
      while (changed) {
        changed = false;
        for (const cl of clauses) {
          let sat = false, unassigned = 0, last = 0;
          for (const l of cl) {
            const v = val(l, a);
            if (v === 1) { sat = true; break; }
            if (v === -1) { unassigned++; last = l; }
          }
          if (sat) continue;
          if (unassigned === 0) return null;
          if (unassigned === 1) { a[Math.abs(last) - 1] = last > 0 ? 1 : 0; changed = true; }
        }
      }
      // branch on the lowest-numbered open variable of an unsatisfied clause: reductions number
      // their main variables first, so helper variables then follow by propagation
      let pick = 0;
      for (const cl of clauses) {
        let sat = false, cand = 0;
        for (const l of cl) {
          const v = val(l, a);
          if (v === 1) { sat = true; break; }
          if (v === -1 && (!cand || Math.abs(l) < Math.abs(cand))) cand = l;
        }
        if (!sat && cand && (!pick || Math.abs(cand) < Math.abs(pick))) pick = cand;
      }
      if (!pick) return a;
      for (const value of pick > 0 ? [1, 0] : [0, 1]) {
        const b = a.slice();
        b[Math.abs(pick) - 1] = value;
        const r = yield* rec(b);
        if (r) return r;
      }
      return null;
    }
    const r = yield* rec(start);
    return r ? Array.from(r, (v) => v === 1) : null;
  };
  live('sat');

  // ---------- maximum independent set (branch and bound) ----------
  // stop: optional size at which to stop early
  S.maxIndependentSetLive = function* (n, edges, limit, watch, stop) {
    limit = limit || 3e6;
    const adj = NP.adjacency(n, edges);
    let best = [];
    let steps = 0;
    let cur = [];
    if (watch) watch.peek = () => cur.slice();
    function* rec(cands, chosen) {
      if (++steps > limit) throw new NP.LimitError();
      if (stop && best.length >= stop) return;
      cur = chosen;
      if ((steps & 15) === 0) yield;
      if (chosen.length + cands.size <= best.length) return;
      if (cands.size === 0) { best = chosen.slice(); return; }
      let minV = -1, minD = Infinity, maxV = -1, maxD = -1;
      for (const v of cands) {
        let d = 0;
        for (const w of adj[v]) if (cands.has(w)) d++;
        if (d < minD) { minD = d; minV = v; }
        if (d > maxD) { maxD = d; maxV = v; }
      }
      if (minD <= 1) {
        const nc = new Set(cands);
        nc.delete(minV);
        for (const w of adj[minV]) nc.delete(w);
        chosen.push(minV); yield* rec(nc, chosen); chosen.pop();
        return;
      }
      const inc = new Set(cands);
      inc.delete(maxV);
      for (const w of adj[maxV]) inc.delete(w);
      chosen.push(maxV); yield* rec(inc, chosen); chosen.pop();
      const exc = new Set(cands);
      exc.delete(maxV);
      yield* rec(exc, chosen);
    }
    yield* rec(new Set(Array.from({ length: n }, (_, i) => i)), []);
    return best.sort((a, b) => a - b);
  };
  live('maxIndependentSet');

  // ---------- 3-colouring (DSatur-style backtracking) ----------
  // fixed: optional array of -1/0/1/2 precolours.
  S.threeColorLive = function* (n, edges, fixed, limit, watch) {
    limit = limit || 3e6;
    const adj = NP.adjacency(n, edges).map((s) => Array.from(s));
    const color = new Int8Array(n).fill(-1);
    if (watch) watch.peek = () => Array.from(color);
    const dom = new Uint8Array(n).fill(7);
    let steps = 0;
    const pop = [0, 1, 1, 2, 1, 2, 2, 3];
    const assign = (v, c, trail) => {
      color[v] = c;
      for (const w of adj[v]) {
        if (color[w] === -1 && dom[w] & (1 << c)) {
          trail.push(w);
          dom[w] &= ~(1 << c);
          if (dom[w] === 0) return false;
        } else if (color[w] === c) return false;
      }
      return true;
    };
    const undo = (v, c, trail) => {
      color[v] = -1;
      for (const w of trail) dom[w] |= 1 << c;
    };
    if (fixed) {
      for (let v = 0; v < n; v++) {
        const c = fixed[v];
        if (c === undefined || c === null || c < 0) continue;
        if (!(dom[v] & (1 << c))) return null;
        if (!assign(v, c, [])) return null;
      }
    }
    function* rec() {
      if (++steps > limit) throw new NP.LimitError();
      if ((steps & 15) === 0) yield;
      let v = -1, best = 9, bestDeg = -1;
      for (let i = 0; i < n; i++) {
        if (color[i] !== -1) continue;
        const p = pop[dom[i]];
        if (p < best || (p === best && adj[i].length > bestDeg)) { v = i; best = p; bestDeg = adj[i].length; }
      }
      if (v === -1) return true;
      for (let c = 0; c < 3; c++) {
        if (!(dom[v] & (1 << c))) continue;
        const trail = [];
        if (assign(v, c, trail) && (yield* rec())) return true;
        undo(v, c, trail);
      }
      return false;
    }
    return (yield* rec()) ? Array.from(color) : null;
  };
  live('threeColor');

  // ---------- Hamiltonian cycle (backtracking with degree pruning) ----------
  S.hamiltonianCycleLive = function* (n, edges, limit, watch) {
    limit = limit || 4e6;
    if (n < 3) return null;
    const adjSet = NP.adjacency(n, edges);
    const adj = adjSet.map((s) => Array.from(s));
    for (let v = 0; v < n; v++) if (adj[v].length < 2) return null;
    let start = 0;
    for (let v = 0; v < n; v++) if (adj[v].length < adj[start].length) start = v;
    const visited = new Uint8Array(n);
    const path = [start];
    if (watch) watch.peek = () => path.slice();
    visited[start] = 1;
    let steps = 0;
    const ok = (cur) => {
      for (let u = 0; u < n; u++) {
        if (visited[u]) continue;
        let c = 0;
        for (const w of adj[u]) if (!visited[w] || w === cur || w === start) { if (++c >= 2) break; }
        if (c < 2) return false;
      }
      return true;
    };
    function* rec(cur) {
      if (++steps > limit) throw new NP.LimitError();
      if ((steps & 15) === 0) yield;
      if (path.length === n) return adjSet[cur].has(start);
      for (const w of adj[cur]) {
        if (visited[w]) continue;
        visited[w] = 1;
        path.push(w);
        if (ok(w) && (yield* rec(w))) return true;
        path.pop();
        visited[w] = 0;
      }
      return false;
    }
    return (yield* rec(start)) ? path.slice() : null;
  };
  live('hamiltonianCycle');

  // ---------- TSP decision: a tour of cost <= B ----------
  S.tspLive = function* (n, w, B, limit, watch) {
    limit = limit || 4e6;
    if (n < 3) return null;
    const ws = [];
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) ws.push(w[i][j]);
    const distinct = Array.from(new Set(ws)).sort((a, b) => a - b);
    const m = distinct[0];
    if (B < n * m) return null;
    const gap = distinct.length > 1 ? distinct[1] - m : Infinity;
    if (B < n * m + gap) {
      // every edge of a good tour must have the minimum weight: Hamiltonian cycle on those edges
      const edges = [];
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (w[i][j] === m) edges.push([i, j]);
      return yield* S.hamiltonianCycleLive(n, edges, limit, watch);
    }
    if (n <= 13) {
      const FULL = 1 << n;
      const dp = new Float64Array(FULL * n).fill(Infinity);
      const par = new Int8Array(FULL * n).fill(-1);
      dp[1 * n + 0] = 0;
      if (watch) watch.peek = () => null;
      for (let mask = 1; mask < FULL; mask += 2) {
        if ((mask & 511) === 1) yield;
        for (let last = 0; last < n; last++) {
          const cur = dp[mask * n + last];
          if (cur === Infinity) continue;
          for (let nx = 1; nx < n; nx++) {
            if (mask & (1 << nx)) continue;
            const nm = mask | (1 << nx);
            const c = cur + w[last][nx];
            if (c < dp[nm * n + nx]) { dp[nm * n + nx] = c; par[nm * n + nx] = last; }
          }
        }
      }
      let best = Infinity, bl = -1;
      for (let last = 1; last < n; last++) {
        const c = dp[(FULL - 1) * n + last] + w[last][0];
        if (c < best) { best = c; bl = last; }
      }
      if (best > B) return null;
      const tour = [];
      let mask = FULL - 1, cur = bl;
      while (cur !== -1) {
        tour.push(cur);
        const p = par[mask * n + cur];
        mask &= ~(1 << cur);
        cur = p;
      }
      return tour.reverse();
    }
    // branch and bound
    const visited = new Uint8Array(n);
    const path = [0];
    if (watch) watch.peek = () => path.slice();
    visited[0] = 1;
    let steps = 0;
    function* rec(cur, cost) {
      if (++steps > limit) throw new NP.LimitError();
      if ((steps & 15) === 0) yield;
      if (cost + (n - path.length + 1) * m > B) return false;
      if (path.length === n) return cost + w[cur][0] <= B;
      const order = [];
      for (let v = 0; v < n; v++) if (!visited[v]) order.push(v);
      order.sort((a, b) => w[cur][a] - w[cur][b]);
      for (const v of order) {
        visited[v] = 1; path.push(v);
        if (yield* rec(v, cost + w[cur][v])) return true;
        path.pop(); visited[v] = 0;
      }
      return false;
    }
    return (yield* rec(0, 0)) ? path.slice() : null;
  };
  live('tsp');

  // ---------- Subset sum (BigInt) ----------
  S.subsetSumLive = function* (nums, target, limit, watch) {
    limit = limit || 4e6;
    if (watch) watch.peek = () => null;
    if (target < 0n) return null;
    if (target === 0n) return [];
    if (target <= 200000n) {
      const T = Number(target);
      const reach = new Int32Array(T + 1).fill(-1);
      reach[0] = -2;
      nums.forEach((bn, i) => {
        if (bn > target || bn <= 0n) return;
        const a = Number(bn);
        for (let s = T; s >= a; s--) if (reach[s] === -1 && reach[s - a] !== -1) reach[s] = i;
      });
      yield;
      if (reach[T] === -1) return null;
      const out = [];
      let s = T;
      while (s > 0) { const i = reach[s]; out.push(i); s -= Number(nums[i]); }
      return out.sort((a, b) => a - b);
    }
    const order = nums.map((_, i) => i).sort((a, b) => (nums[b] > nums[a] ? 1 : nums[b] < nums[a] ? -1 : 0));
    const suffix = new Array(order.length + 1).fill(0n);
    for (let i = order.length - 1; i >= 0; i--) suffix[i] = suffix[i + 1] + nums[order[i]];
    const chosen = [];
    if (watch) watch.peek = () => chosen.slice();
    let steps = 0;
    function* rec(pos, rem) {
      if (++steps > limit) throw new NP.LimitError();
      if ((steps & 31) === 0) yield;
      if (rem === 0n) return true;
      if (pos === order.length || suffix[pos] < rem) return false;
      const v = nums[order[pos]];
      if (v <= rem) {
        chosen.push(order[pos]);
        if (yield* rec(pos + 1, rem - v)) return true;
        chosen.pop();
      }
      return yield* rec(pos + 1, rem);
    }
    return (yield* rec(0, target)) ? chosen.sort((a, b) => a - b) : null;
  };
  live('subsetSum');

  // ---------- Minesweeper consistency ----------
  // constraints: [{cells:[hiddenIdx...], count}] ; fixed: array of null/0/1
  // Returns a mine assignment (array of 0/1) or null.
  S.minesweeperLive = function* (numHidden, constraints, fixed, limit, deadline, watch) {
    limit = limit || 4e6;
    const byCell = Array.from({ length: numHidden }, () => []);
    constraints.forEach((c, ci) => c.cells.forEach((h) => byCell[h].push(ci)));
    const val = new Int8Array(numHidden).fill(-1);
    if (fixed) fixed.forEach((v, i) => { if (v === 0 || v === 1) val[i] = v; });
    if (watch) watch.peek = () => Int8Array.from(val);
    let steps = 0;
    // propagate: returns false on contradiction; records assignments in trail
    function propagate(queue, trail) {
      while (queue.length) {
        const ci = queue.pop();
        const c = constraints[ci];
        let mines = 0, unknown = 0;
        for (const h of c.cells) { if (val[h] === 1) mines++; else if (val[h] === -1) unknown++; }
        if (mines > c.count || mines + unknown < c.count) return false;
        if (unknown === 0) continue;
        let setTo = -1;
        if (mines === c.count) setTo = 0;
        else if (mines + unknown === c.count) setTo = 1;
        if (setTo === -1) continue;
        for (const h of c.cells) {
          if (val[h] !== -1) continue;
          val[h] = setTo;
          trail.push(h);
          for (const cj of byCell[h]) queue.push(cj);
        }
      }
      return true;
    }
    const all = constraints.map((_, i) => i);
    const trail0 = [];
    if (!propagate(all.slice(), trail0)) return null;
    let scan = 0; // cells before this one are all decided
    function* rec() {
      if (++steps > limit || (deadline && (steps & 63) === 0 && Date.now() > deadline)) throw new NP.LimitError();
      if ((steps & 7) === 0) yield;
      // choose an unknown cell in the most constrained constraint
      let pick = -1;
      const from = scan;
      for (let h = from; h < numHidden; h++) if (val[h] === -1 && byCell[h].length) { pick = h; break; }
      if (pick === -1) return true;
      scan = pick;
      for (const v of [1, 0]) {
        const trail = [pick];
        val[pick] = v;
        if (propagate(byCell[pick].slice(), trail) && (yield* rec())) return true;
        for (const h of trail) val[h] = -1;
      }
      scan = from;
      return false;
    }
    if (!(yield* rec())) return null;
    return Array.from(val, (v) => (v === 1 ? 1 : 0));
  };
  live('minesweeper');

  // Like S.minesweeper's propagation only: what does the board force, given some fixed cells?
  S.minesweeperPropagate = function (numHidden, constraints, fixed) {
    const byCell = Array.from({ length: numHidden }, () => []);
    constraints.forEach((c, ci) => c.cells.forEach((h) => byCell[h].push(ci)));
    const val = new Int8Array(numHidden).fill(-1);
    fixed.forEach((v, i) => { if (v === 0 || v === 1) val[i] = v; });
    const queue = constraints.map((_, i) => i);
    let contradiction = false;
    while (queue.length) {
      const c = constraints[queue.pop()];
      let mines = 0, unknown = 0;
      for (const h of c.cells) { if (val[h] === 1) mines++; else if (val[h] === -1) unknown++; }
      if (mines > c.count || mines + unknown < c.count) { contradiction = true; continue; }
      if (unknown === 0) continue;
      let setTo = -1;
      if (mines === c.count) setTo = 0;
      else if (mines + unknown === c.count) setTo = 1;
      if (setTo === -1) continue;
      for (const h of c.cells) {
        if (val[h] !== -1) continue;
        val[h] = setTo;
        for (const cj of byCell[h]) queue.push(cj);
      }
    }
    return { val: Array.from(val), contradiction };
  };
})((globalThis.NP = globalThis.NP || {}));
