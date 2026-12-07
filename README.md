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

Every reduction has a forward map (source solution → target solution) and a backward map
(target solution → source solution). The "Solve for me" button runs an exact exponential-time search,
which gives up politely on instances that are too big.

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
- `js/render.js` – SVG/HTML drawing
- `js/app.js` – page state and interaction
