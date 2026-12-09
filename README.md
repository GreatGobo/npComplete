# npComplete

NP Complete problem conversion visualizer.

A small web app that shows classic NP-complete problems on tiny instances, lets you solve them by clicking,
and applies the textbook polynomial-time reductions between them. A transformed instance is shown next to
the original, and hovering any piece on either side highlights what it corresponds to on the other.
A solution can be carried across a reduction in both directions.

## Run it

No build step and no dependencies: open `index.html` in a browser (double-clicking the file works).

To serve it instead, any static file server works, for example `python3 -m http.server` in this folder.

## What's in it

Problems (each with samples, a random generator and a text editor):

- 3-SAT
- Independent Set, Vertex Cover, Clique
- 3-Coloring
- Hamiltonian Cycle
- Traveling Salesman (decision version: a round trip of length at most B)
- Subset Sum
- Partition, Knapsack (decision version: value at least a goal), Bin Packing
- Set Cover, Dominating Set, Exact Cover
- Latin Square (any size) and Sudoku (any n²×n²: 4×4, 9×9, 16×16, …)
- SAT (any clause length), Circuit-SAT
- Hamiltonian Path, Longest Path, Directed Hamiltonian Cycle
- Minesweeper (consistency: can mines be placed so every number is right?)
- Factoring (write N as p × q with p, q ≥ 2; in NP but not believed NP-complete, so it only has ways out)

Reductions:

| From | To | Idea |
| --- | --- | --- |
| 3-SAT | Independent Set | a triangle per clause, conflict edges between x and ¬x |
| 3-SAT | Clique | literals in different clauses that don't contradict are adjacent |
| 3-SAT | 3-Coloring | T/F/B palette, variable pairs, OR-gadget chains per clause |
| 3-SAT | Subset Sum | base-10 digits, one column per variable and per clause |
| Independent Set ⇄ Vertex Cover | | complement of the set, k → n − k |
| Independent Set ⇄ Clique | | complement graph |
| Vertex Cover ⇄ Clique | | complement graph, k → n − k |
| Vertex Cover | Hamiltonian Cycle | CLRS 12-vertex edge widgets and k selector vertices |
| Hamiltonian Cycle | Traveling Salesman | distance 1 on edges, 2 otherwise, budget n |
| 3-Coloring | 3-SAT | a variable per (vertex, colour) |
| Subset Sum | Partition | add a padding number \|S − 2t\| |
| Partition | Subset Sum | target is half the total |
| Subset Sum | Knapsack | weight = value = the number, limit = goal = target |
| Partition | Bin Packing | two bins, each half the total |
| Vertex Cover | Set Cover | edges are elements, each vertex is the set of its edges |
| Vertex Cover | Dominating Set | a new vertex on every edge |
| Dominating Set | Set Cover | each vertex is the set of itself and its neighbours |
| 3-SAT | Exact Cover | variable sets take the positions of false literals; clause sets need a free one |
| Sudoku | Exact Cover | one set per (square, digit) covering square, row, column and box constraints (up to 9×9) |
| Exact Cover | Latin Square | list edge colouring gadgets (a two-state vertex per set, exactly-once checkers per element), embedded in a partial Latin square Ryser-style |
| Latin Square | Sudoku | Yato–Seta: an order-n square becomes n copies inside an n²×n² Sudoku whose other squares are given |
| SAT | 3-SAT | long clauses cut into chains with new variables |
| Circuit-SAT | 3-SAT | Tseitin: a variable and up to four clauses per gate |
| 3-SAT | Circuit-SAT | NOT gates for negations, OR chains per clause, an AND chain on top |
| Hamiltonian Cycle | Hamiltonian Path | twin a vertex and hang end vertices on both |
| Hamiltonian Path | Longest Path | k = n − 1 |
| Hamiltonian Cycle | Directed Ham. Cycle | each edge becomes two arrows |
| Directed Ham. Cycle | Hamiltonian Cycle | each vertex becomes in – mid – out |
| 3-SAT | Directed Ham. Cycle | a two-way row per variable, clause vertices reached by detours |
| Vertex Cover | 3-SAT | a clause per edge plus a sequential counter for "at most k" |
| Exact Cover | SAT | "at least one" clause per element, "not both" per overlapping pair |
| Traveling Salesman | SAT | "city c is visited p-th" variables, road variables, a counter for the budget |
| Knapsack | SAT | one counter for the weight, one for the value left out |
| Bin Packing | SAT | "item i goes in bin b" variables, exactly one bin per item, a counter per bin |
| Set Cover | SAT | a clause per element, a counter for "at most k sets" |
| Longest Path | SAT | k + 1 slots, one vertex per slot, no vertex twice, neighbours must be adjacent |
| Minesweeper | SAT | for each number, clauses that forbid too many or too few mines around it |
| Factoring | SAT | a binary multiplier (AND gates for partial products, full and half adders per column) in Tseitin clauses, product bits fixed to N |
| Factoring | Circuit-SAT | the same multiplier, with NOT gates on the 0 bits of N and an AND of all the checks as output |
| 3-SAT | Minesweeper | a mine circuit: wires, fan-outs, XOR crossovers and a "3" per clause |

Every reduction has a forward map (source solution → target solution) and a backward map
(target solution → source solution). The "Solve for me" button runs an exact exponential-time search,
which gives up politely on instances that are too big.

## Factoring

Factoring is the odd one out: it is in NP, so it reduces to SAT like everything else, but nobody knows a reduction the
other way, and most researchers think there is none (its decision version is in NP ∩ coNP). The page says so next to
both of its reductions. The yes/no question "is N composite?" is easy; the satisfying assignment is interesting because
its first variables spell out the factors. p gets ⌈n/2⌉ bits (enough for √N) and q gets n − 1.

## Minesweeper boards

3-SAT → Minesweeper draws the formula as a circuit of mines. A wire is a line of hidden squares two
apart with a "1" between neighbours, so they alternate mine / no mine. Each variable has a purple source
square (mine = true). Where a wire must cross another variable's wire it goes through a crossover made of
three XOR gadgets. Each clause is a "3" that sees its literal squares and two private slack squares.

Unlike Kaye's original proof, these boards use walls (dark squares that are not part of the board) so the
gadgets stay small. When you click on a board, squares the numbers force are filled in automatically, so
setting the purple squares fills in every wire. The tests check, for every assignment of the sample
formulas, that the board is consistent exactly when the assignment satisfies the formula.

## Giant boards

The sidebar has ready-made chains of conversions that end in huge boards, e.g. a 2-clause formula → 3-Coloring → 3-SAT → Minesweeper, which gives a 1487×2399 board with about 118,000 hidden squares. Far out, the board is drawn from a one-pixel-per-square picture; close in, only the visible squares are painted. Another chain turns a 3-set Exact Cover into a 33×33 Latin square and then a 1089×1089 Sudoku.

The 4×4 Sudoku used to be a dead end: a fixed-size puzzle is not NP-complete, so nothing honest reduces to it. Sudoku now comes in every size n²×n², which is NP-complete, and its way in is Exact Cover → Latin Square → Sudoku.

## Big conversions

Conversions that can blow up (3-SAT → Minesweeper, Latin Square → Sudoku) estimate the size, time and memory before building anything. Over about 10 seconds the app asks before going on; above about 2.5 GB of memory it refuses, because the tab would likely crash. The Minesweeper estimate is calibrated at roughly 35 µs and 1.6 KB per hidden square in Chromium, padded for slower machines.

## Tests

```
node tests/run-tests.js   # reductions keep yes/no answers; solutions map correctly both ways
node tests/smoke.js       # loads the page in headless Chromium (needs Playwright) and clicks through it
```

## Layout

- `js/core.js` – namespace, graph helpers, layouts, text formats
- `js/solvers.js` – exact solvers (DPLL, branch and bound, backtracking, Held–Karp)
- `js/problems.js` – problem definitions: parsing, samples, click handling, checking
- `js/reductions.js` – reductions with element mappings and solution maps
- `js/packing.js` – Partition, Knapsack, Bin Packing and their reductions (with their own drawing)
- `js/covering.js` – Set Cover, Dominating Set, Exact Cover and their reductions
- `js/latin.js` – Latin Square and Sudoku of any size, Exact Cover → Latin Square, Latin Square → Sudoku, Sudoku → Exact Cover
- `js/logic.js` – SAT, Circuit-SAT and their reductions
- `js/paths.js` – Hamiltonian Path, Longest Path, Directed Hamiltonian Cycle and their reductions
- `js/tosat.js` – Vertex Cover → 3-SAT and Exact Cover → SAT, so more problems reach Minesweeper
- `js/moresat.js` – TSP, Knapsack, Bin Packing, Set Cover, Longest Path and Minesweeper → SAT, so every problem has a way out
- `js/factoring.js` – Factoring, its multiplier circuit, Factoring → SAT and Factoring → Circuit-SAT
- `js/livesolve.js` – watchable solving: each search runs as a generator, and the page shows its current attempt every half second
- `js/render.js` – SVG/HTML drawing
- `js/msbuild.js` – Minesweeper gadget builder (wires, XOR, crossover, clause)
- `js/minesweeper.js` – Minesweeper problem, click deduction, 3-SAT → Minesweeper
- `js/app.js` – page state and interaction
