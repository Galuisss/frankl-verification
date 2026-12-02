# Frequent elements in union-closed families

Lean 4 proofs and numerical verification accompanying *Frequent elements in union-closed families via random prefixes and coupled unions*.

The main theorem proves

```math
c_{\mathrm{UC}} > c_* + 0.001636.
```

Here $`c_* = 1/2-(1-r)\log(1+r)/(2\log 2)`$, and $`r`$ is the unique root in $`(0,1)`$ of $`(1-r)\log(1-r)+r\log(1+r)=0`$. A finite union-closed family with a nonempty member has an element appearing in more than this fraction of its members. The threshold lies strictly between 0.384521259966797796 and 0.384521259966797797.

The project uses Lean 4.35.0 and pins mathlib and LeanCert. From the repository root, run

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean AxiomAudit.lean
```

| Result | Lean declaration |
| --- | --- |
| The paper’s strict universal bound, its contact-root formulation, and its elementwise form | `Frankl.cUC_gt_cStar_add_001636`, `Frankl.frankl_frequency_bound`, `Frankl.frequent_element` |
| Rank certificate for the infimum over Borel probability laws | `Frankl.finite_rank_certificate` |
| Entropy-increasing coupling at the paper’s threshold | `Frankl.entropy_increasing_coupling` |
| Universal bound `cStar ≤ cUC` for finite union-closed families | `Frankl.cStar_le_cUC` |
| Closure of regular separating common frequencies and finite-family approximation | `Frankl.closure_regularFrequencyValues_eq`, `Frankl.exists_regular_family_sequence` |
| Entropy budget for the sequential shared-sign coupling on a union-closed family | `Frankl.shared_sign_union_entropy_budget` |
| Independent deficit as a positive semidefinite kernel | `Frankl.hasSum_deficit`, `Frankl.deficit_positiveSemidefinite` |
| Arbitrary fixed traces and the explicit two-element correction | `Frankl.fixed_trace_bound`, `Frankl.fixed_two_bit_bound` |
| Optional projections selected by entropy price | `Frankl.restricted_positive_part_budget` |
| Projection generating-function bound with equality for power sets | `Frankl.UnionClosed.generatingSum_le`, `Frankl.generatingSum_powerset_eq_bound` |
| Equivalence with strict entropy increase under a coupling | `Frankl.weighted_entropy_equivalence` |
| Global pointwise comparisons for the baseline, calibrated and arc responses | `Frankl.baseline_product`, `Frankl.calibrated_product`, `Frankl.arc_minorant` |
| Binary entropy bound on the unit interval | `Frankl.entropy_le_phi` |
| Transfer of a pointwise amplitude to a mixture of conditional product laws | `Frankl.transfer_minorant` |
| Two-observation inequality and clipped conditional moment for arbitrary conditional laws | `Frankl.kernel_two_observations`, `Frankl.conditional_entropy_clipped_moment` |
| Random cut weights and integral comparison for every positive core size | `Frankl.random_cut_accounting`, `Frankl.integrating_ranks` |
| Node-pair inequalities at all 59 response knots | `Frankl.Certificate.node_entropy` |
| Root enclosure and bounds for the constants in the rank planes | `Frankl.contactRoot_mem`, `Frankl.baseline_constant_bounds` |
| Reduction of possibly infinite member sets to a finite incidence model | `Frankl.exists_setFrequency_ge_cUC` |
| Eighteen decimal places of the paper’s threshold | `Frankl.cStar_threshold_digits` |
| Exact finite correction of unequal column counts | `Frankl.exists_exact_regularization` |

The kernel-checked rank certificate uses 25 rank nodes and 173 moment cells per node. A plane has 11 coefficients. Its packed integer rows specify the intervals of feature-box indices it covers and the lower and upper bounds of each feature. The kernel checks the coefficient signs, selects the minimizing corner and evaluates its signed dot product by extracting the middle digit of carry-free integer products.

For the continuous certificate, 13,167 elementary intervals cover 26,161 overlapping catalogue records. The proof checks all eleven features, using shared endpoint enclosures on monotone intervals and rational subdivision on the remaining pieces.

The numerical verification is self-contained. Its input files are `numerical/inputs.json` and `numerical/planes.json`. Run

```sh
python -m pip install -r numerical/requirements.txt
OPENBLAS_NUM_THREADS=1 python numerical/verify.py
```

The numerical replay verifies both certificates using the same 173 moment cells and the same 153,600 feature intervals. On 25 rank nodes, three available global responses give a rounded rank-average lower bound of `41/80000000`. The Lean proof uses this certificate. On 49 rank nodes, the interpolated and arc responses alone give `4291/960000000`. In the manuscript, the rank and tail margins are strictly positive for a regular family at the target common absence mean. They stay positive on a neighbourhood of that mean, and the regularization theorem transfers the exclusion to arbitrary families.

The [controlled comparisons](comparisons/README.md) give checks for restricted responses, a single-threshold random cut, early and late potentials, optional projections, and the unclipped tail. Their numerical inputs are included in this repository.

`AxiomAudit.lean` prints the axiom dependencies of the manuscript's results. The expected dependencies are subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The root declarations and their numerical corollaries are in [Frankl/Main.lean](Frankl/Main.lean). Certificate formats and regeneration commands are in [certificates/README.md](certificates/README.md).
