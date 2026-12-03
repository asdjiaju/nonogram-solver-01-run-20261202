# Nonogram solver

Exact line DP + propagation + probing + DFS (line placements, then P(fill)
cell branching) for make.fun nonogram-solver-01-run-20261202. Node 22,
`node main.ts`, reads `puzzle.txt` per instance from `$MAKEFUN_INPUT_DIR`
and writes `solution.txt` per instance to `$MAKEFUN_OUTPUT_DIR`.
