// Building Minesweeper boards out of gadgets.
// A board here has three kinds of squares: hidden squares (may hold a mine), revealed squares showing
// a number, and walls (squares that are not part of the board). Walls let gadgets stay small: a number
// only ever sees the hidden squares it is meant to see.
//
// Gadgets (all checked by tests/run-tests.js):
//   wire       hidden squares two apart, each pair joined by a "1": neighbours alternate mine / no mine
//   fan-out    one hidden square joined by "1"s to three others
//   XOR        a "2" that sees a, b, c and two squares t, t' forced equal: a ⊕ b ⊕ c = 0
//   crossover  three XORs: z = x ⊕ y, x' = z ⊕ y, y' = z ⊕ x
//   clause     a "3" that sees up to three literal squares and two private slack squares
(function (NP) {
  'use strict';
  const key = (r, c) => r + ',' + c;

  class MSBuilder {
    constructor() {
      this.hidden = new Map(); // key -> {r, c, tag, owner}
      this.fixed = []; // explicit numbers: {r, c, cells:[keys], count, owner, kind}
      this.links = []; // {a, b, owner}
      this.used = new Set();
    }
    H(r, c, owner, tag) {
      const k = key(r, c);
      if (!this.hidden.has(k)) this.hidden.set(k, { r, c, owner: owner || null, tag: tag || null });
      else if (tag) this.hidden.get(k).tag = tag;
      return k;
    }
    isH(r, c) {
      return this.hidden.has(key(r, c));
    }
    num(r, c, cells, count, owner, kind) {
      this.fixed.push({ r, c, cells, count, owner: owner || null, kind: kind || 'gadget' });
    }
    link(a, b, owner) {
      this.links.push({ a, b, owner: owner || null });
    }
    // A chain of hidden squares through the waypoints; consecutive squares are at most 2 apart.
    // flip: take one short step so the far end has the opposite polarity.
    chain(points, owner, flip) {
      const keys = [this.H(points[0][0], points[0][1], owner)];
      let [r, c] = points[0];
      let flipped = !flip;
      for (let i = 1; i < points.length; i++) {
        const [tr, tc] = points[i];
        // take the short step in the middle of the last segment, away from junctions at either end
        let skip = i === points.length - 1 ? Math.max(0, Math.floor((Math.max(Math.abs(tr - r), Math.abs(tc - c)) - 4) / 4)) : Infinity;
        while (r !== tr || c !== tc) {
          let dr = Math.max(-2, Math.min(2, tr - r));
          let dc = Math.max(-2, Math.min(2, tc - c));
          const dist = Math.max(Math.abs(tr - r), Math.abs(tc - c));
          if (!flipped && skip-- <= 0 && dist >= 4) {
            // one short step changes the parity when the remaining distance is even, two when it is odd
            dr = Math.sign(dr) * Math.min(1, Math.abs(dr));
            dc = Math.sign(dc) * Math.min(1, Math.abs(dc));
            flipped = dist % 2 === 0 ? true : 'once';
          } else if (flipped === 'once') {
            dr = Math.sign(dr) * Math.min(1, Math.abs(dr));
            dc = Math.sign(dc) * Math.min(1, Math.abs(dc));
            flipped = true;
          }
          r += dr; c += dc;
          const k = this.H(r, c, owner);
          this.link(keys[keys.length - 1], k, owner);
          keys.push(k);
        }
      }
      if (!flipped) throw new Error('chain too short to flip');
      return keys;
    }

    // XOR gadget. Canonical orientation: ports N, W, E around the "2", the equal pair below.
    // rot: number of quarter turns clockwise.
    xor(r0, c0, rot, owner) {
      const T = (dr, dc) => {
        for (let i = 0; i < rot; i++) [dr, dc] = [dc, -dr];
        return [r0 + dr, c0 + dc];
      };
      const P = (dr, dc, tag) => { const [r, c] = T(dr, dc); return this.H(r, c, owner, tag); };
      const N = P(-1, 0), W = P(0, -1), E = P(0, 1);
      const t1 = P(1, -1), t2 = P(1, 1), m = P(3, 0);
      const [xr, xc] = T(0, 0);
      this.num(xr, xc, [N, W, E, t1, t2], 2, owner, 'xor');
      const [k1r, k1c] = T(2, -1), [k2r, k2c] = T(2, 1);
      this.num(k1r, k1c, [t1, m], 1, owner, 'xor');
      this.num(k2r, k2c, [t2, m], 1, owner, 'xor');
      // name the three ports by the side of the "2" they are on after rotation
      const out = { center: [xr, xc] };
      for (const [dr, dc] of [[-1, 0], [0, -1], [0, 1]]) {
        const [r, c] = T(dr, dc);
        const side = r < xr ? 'N' : r > xr ? 'S' : c < xc ? 'W' : 'E';
        out[side] = [r, c];
      }
      return out;
    }

    // Crossover centred at (r0, c0): x enters at W (r0, c0-R), leaves at E (r0, c0+R);
    // y enters at N (r0-R, c0), leaves at S (r0+R, c0). Returns the four port squares.
    crossover(r0, c0, owner) {
      const R = 12;
      const p = (dr, dc) => [r0 + dr, c0 + dc];
      const g1 = this.xor(r0 - 4, c0 - 4, 0, owner); // z = x ^ y
      const g2 = this.xor(r0 - 4, c0 + 6, 0, owner); // x' = z ^ y
      const g3 = this.xor(r0 + 5, c0 - 4, 1, owner); // y' = z ^ x
      const W = p(0, -R), N = p(-R, 0), E = p(0, R), S = p(R, 0);
      // x fans out at F_x
      this.chain([W, p(0, -10)], owner);
      this.chain([p(0, -10), p(-4, -10), g1.W], owner);
      this.chain([p(0, -10), p(2, -8), p(2, -4), g3.N], owner);
      // y fans out at F_y
      this.chain([N, p(-10, 0)], owner);
      this.chain([p(-10, 0), p(-10, -4), g1.N], owner);
      this.chain([p(-10, 0), p(-10, 6), g2.N], owner);
      // z fans out at F_z
      this.chain([g1.E, p(-4, 1)], owner);
      this.chain([p(-4, 1), g2.W], owner);
      this.chain([p(-4, 1), p(3, 1), p(5, -1), g3.E], owner);
      // outputs
      this.chain([g2.E, p(-4, 9), p(0, 9), E], owner);
      this.chain([g3.S, p(8, -4), p(10, -2), S], owner);
      return { W, N, E, S };
    }

    // Clause: a "3" seeing the literal ports N, W, S and two slack squares NE, SE.
    clause(r0, c0, owner) {
      const s1 = this.H(r0 - 1, c0 + 1, owner, 'slack');
      const s2 = this.H(r0 + 1, c0 + 1, owner, 'slack');
      return { center: [r0, c0], N: [r0 - 1, c0], W: [r0, c0 - 1], S: [r0 + 1, c0], slack: [s1, s2] };
    }
    finishClause(cl, ports, owner) {
      const cells = ports.map(([r, c]) => key(r, c)).concat(cl.slack);
      this.num(cl.center[0], cl.center[1], cells, 3, owner, 'clause');
    }

    window(r, c) {
      const out = [];
      for (let dr = -1; dr <= 1; dr++)
        for (let dc = -1; dc <= 1; dc++) {
          if (!dr && !dc) continue;
          const k = key(r + dr, c + dc);
          if (this.hidden.has(k)) out.push(k);
        }
      return out;
    }

    build() {
      const numbers = new Map(); // key -> {count, cells, owner, kind}
      const sameSet = (a, b) => a.length === b.length && a.every((x) => b.includes(x));
      for (const f of this.fixed) {
        const k = key(f.r, f.c);
        if (this.hidden.has(k)) throw new Error('number placed on a hidden square at ' + k);
        if (numbers.has(k)) throw new Error('two numbers at ' + k);
        const w = this.window(f.r, f.c);
        if (!sameSet(w, f.cells)) throw new Error('gadget number at ' + k + ' sees ' + w.join(' ') + ' instead of ' + f.cells.join(' '));
        numbers.set(k, { count: f.count, cells: f.cells, owner: f.owner, kind: f.kind });
      }
      for (const l of this.links) {
        const A = this.hidden.get(l.a), B = this.hidden.get(l.b);
        let found = null;
        const cands = [];
        for (let r = Math.max(A.r, B.r) - 1; r <= Math.min(A.r, B.r) + 1; r++)
          for (let c = Math.max(A.c, B.c) - 1; c <= Math.min(A.c, B.c) + 1; c++) cands.push([r, c]);
        // prefer the midpoint
        const mr = (A.r + B.r) / 2, mc = (A.c + B.c) / 2;
        cands.sort((p, q) => Math.hypot(p[0] - mr, p[1] - mc) - Math.hypot(q[0] - mr, q[1] - mc));
        for (const [r, c] of cands) {
          const k = key(r, c);
          if (this.hidden.has(k)) continue;
          if (numbers.has(k)) {
            const n = numbers.get(k);
            if (n.kind === 'link' && sameSet(n.cells, [l.a, l.b])) { found = k; break; }
            continue;
          }
          if (sameSet(this.window(r, c), [l.a, l.b])) { found = k; numbers.set(k, { count: 1, cells: [l.a, l.b], owner: l.owner, kind: 'link' }); break; }
        }
        if (!found) throw new Error('no room for a "1" between ' + l.a + ' and ' + l.b);
      }
      // normalise coordinates
      let minR = Infinity, minC = Infinity, maxR = -Infinity, maxC = -Infinity;
      const all = [...this.hidden.values()].map((h) => [h.r, h.c]).concat([...numbers.keys()].map((k) => k.split(',').map(Number)));
      for (const [r, c] of all) { minR = Math.min(minR, r); maxR = Math.max(maxR, r); minC = Math.min(minC, c); maxC = Math.max(maxC, c); }
      const rows = maxR - minR + 3, cols = maxC - minC + 3;
      const grid = new Int8Array(rows * cols).fill(-2);
      const hidIndex = new Map();
      const hiddenList = [];
      const hOwner = [], hTag = [];
      for (const [k, h] of this.hidden) {
        const idx = (h.r - minR + 1) * cols + (h.c - minC + 1);
        grid[idx] = -1;
        hidIndex.set(k, hiddenList.length);
        hiddenList.push(idx);
        hOwner.push(h.owner);
        hTag.push(h.tag);
      }
      const numOwner = new Map();
      const numKind = new Map();
      for (const [k, n] of numbers) {
        const [r, c] = k.split(',').map(Number);
        const idx = (r - minR + 1) * cols + (c - minC + 1);
        grid[idx] = n.count;
        numOwner.set(idx, n.owner);
        numKind.set(idx, n.kind);
      }
      const inst = NP.msFromGrid(rows, cols, grid);
      const pos = new Map(hiddenList.map((cell, i) => [cell, i]));
      inst.hOwner = inst.hidden.map((cell) => hOwner[pos.get(cell)]);
      inst.hTag = inst.hidden.map((cell) => hTag[pos.get(cell)]);
      inst.numOwner = numOwner;
      inst.numKind = numKind;
      inst.keyToHidden = (k) => {
        const h = this.hidden.get(k);
        return inst.hidIndex.get((h.r - minR + 1) * cols + (h.c - minC + 1));
      };
      return inst;
    }
  }
  NP.MSBuilder = MSBuilder;
})((globalThis.NP = globalThis.NP || {}));
