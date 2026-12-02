`inputs.json` contains the manuscript's 39 potential nodes, 59 response nodes, and 25 printed rank bounds. Coordinates have denominator 200; other node entries have denominator `10^7`.

Reconstruct and pack the numerical witnesses:

```sh
OPENBLAS_NUM_THREADS=1 uv run --with python-flint --with numpy --with scipy python scripts/certificates/regenerate.py
python scripts/generate_node_certificates.py
```

`planes.json` stores all 4325 cells, their six multipliers and two tangencies (denominator `10^6`), eleven coefficient lower bounds (denominator `10^8`), and the exact integer minimum. `mean-cap-patches.json` supplies rational proposals for the cells with a capped mean multiplier; regeneration checks their coefficients and minima independently.

`features-{lower,upper}.bin` are little-endian signed 32-bit arrays of shape `(153600,11)`, with denominator `10^7`. `cover-boxes.bin` stores coordinatewise hulls, and `cover-indices.bin` partitions the fine box indices for each supporting plane. `cover-planes.bin` stores signed 64-bit coefficient integers.

`Frankl/CertificateRanks/Rank*.bin` supply transparent natural literals to the kernel proofs. Each record has 22 unsigned 32-bit feature bounds followed by its first and exclusive final fine-box indices. Coefficients use 64-bit signed zigzag encoding. The proved cover predicates check the index partitions, integer dot inequalities, multiplier signs, allocation, tangencies, and mean cap. The dot checker packs the positive and negative products in 128-bit lanes and extracts the central convolution digit.

`CertificatePackedSound.lean` interprets the packed integer checks as real dot bounds under feature and coefficient enclosures. `CertificateCoefficients.lean` derives coefficient enclosures from rational corners of the rectangle for the two transcendental constants. `CertificateIntervals.lean` supplies the entropy endpoint-hull, log, and square-root enclosure rules.

For bounded-concurrency kernel checks, run one parity chain at a time:

```sh
python scripts/check_certificate_ranks.py --parity 0
python scripts/check_certificate_ranks.py --parity 1
```

`CoarseBoxes.bin` contains 26,161 distinct interval hulls. `FeatureAtoms.bin` partitions their addresses, split at each original response span, into 13,167 atoms. `FeatureTree.bin` records the laminar forest's immediate children and directly owned atoms. The kernel checks its partitions and coordinatewise hull containments.

The continuous replay uses 13,168 shared endpoint caches and 3,487 signed derivative cells, composed into 402 monotonicity regions. Endpoint bounds prove 13,076 residual components and 12,806 amplitude components on whole atoms. The remaining components use cached interval subdivisions. The final replay has 18,026 interval nodes, 124,829 original component checks and 25,882 endpoint checks.

Regenerate these transparent Lean sources after reconstructing the packed data:

```sh
python scripts/certificates/regenerate_continuous.py
LEAN_NUM_THREADS=1 lake build
```

The generator first emits interval subdivisions, then replaces covered residual/amplitude branches by shared endpoint proofs. `component-replay.json` records this input stage; `endpoint-replay.json` records the final replay. `derivative-plan.json` and its two TSV tables supply the selected cells, region joins and atom addresses.

`CertificateEndpointValues/Part*.lean` check the point caches. `CertificateDerivativeCells/Part*.lean` check rational derivative enclosures and signs; `CertificateDerivativeRegions/Part*.lean` join them into real monotonicity theorems. `CertificateFeatureChecks/Part*.lean` check the feature bounds, and `CertificateFeatureReplay/Part*.lean` compose their real enclosure theorems. Four independent replay chains end at parts 206, 207, 410 and 411. The aggregate exports `Frankl.CertificateFeature.atom_feature_bounds`.
