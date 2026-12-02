# Comparing the frequency certificates

The global response is chosen separately on each high-entropy coordinate. Every restricted-response run keeps the fibre square, the tail estimate and the 25-node rank grid fixed. Each row is fitted at the same reference mean. The test then varies the target using the fixed rational planes for that row. The full two-response proof uses a finer 49-node grid.

Install `numerical/requirements.txt`, then run from the repository root:

```sh
OPENBLAS_NUM_THREADS=1 python comparisons/random_cut.py
OPENBLAS_NUM_THREADS=1 python comparisons/prefixes.py
OPENBLAS_NUM_THREADS=1 python comparisons/responses.py
```

- `random_cut.py` checks 17 ranks and 100 moment cells with a single cut threshold, the baseline response and a one-sided mean constraint. The same feasible planes apply to a common mean. The certified increment is 519 millionths and the rank average exceeds 0.00000852.
- `prefixes.py` checks the two-potential increment of 585 millionths and the joint common-mean and optional-projection increment of 600 millionths. The JSON records include the potential values and all nonzero query prices.
- `responses.py` checks the six restricted response allocations and the full allocation, recomputes rational lower bounds for the entropy in each moment cell, and scans the target in steps of one millionth. The single responses (calibrated, interpolated, arc) give 1079, 1484, 1138 units. The three pairs in that order give 1632, 1348, 1635 units. The full allocation gives 1636 units. The script also checks the diagonal inequality for the unclipped tail and its zero at 1022.4989 millionths.

Each compressed JSON file supplies rational supporting planes, in rank and moment order. For the restricted global responses a row contains six integer multipliers followed by the two tangencies, all with denominator one million. Interval verification and signed integer dot products are independent of the optimizer that proposed the planes. Run `numerical/verify.py` to check the 49-node certificate for the two-response proof.
