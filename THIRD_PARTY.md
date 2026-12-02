# Dependencies and attribution

The Lean proofs use Mathlib and LeanCert. Their exact revisions and transitive dependencies are pinned in `lakefile.toml` and `lake-manifest.json`.

- Mathlib, the mathlib community. Apache License 2.0. https://github.com/leanprover-community/mathlib4
- LeanCert, its contributors. Apache License 2.0. https://github.com/alerad/leancert
- Lean 4, Microsoft and the Lean contributors. Apache License 2.0. https://github.com/leanprover/lean4

The numerical checker uses python-flint 0.9.0 and NumPy 2.5.5. The certificate regeneration scripts also use SciPy 1.18.1.

- python-flint, the python-flint contributors. MIT License. https://github.com/flintlib/python-flint
- FLINT, the FLINT contributors. GNU Lesser General Public License. https://flintlib.org
- NumPy, the NumPy developers. BSD 3-Clause License. https://numpy.org
- SciPy, the SciPy developers. BSD 3-Clause License. https://scipy.org

These dependencies are installed by Lake or the Python package manager. Each dependency carries its upstream license and attribution.
