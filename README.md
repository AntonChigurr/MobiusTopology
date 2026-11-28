# Möbius Ladder 3-Cut Complexes

**The Homotopy Type and Integral Homology of 3-Cut Complexes of Möbius Ladder Graphs** — Murad Abdullayev.

For every integer n ≥ 4, the geometric realization of the 3-cut complex of the Möbius ladder on 2n vertices is homotopy equivalent to a wedge of 2n² − 8n + 1 spheres of dimension 2n − 4. Its reduced integral homology is free of this rank in that degree and zero otherwise.

## Research materials

- [Mathematical proof and preprint](main.pdf) ([LaTeX](main.tex))
- [Lean main theorem](MobiusTopology/StageC_C7_FinalTheorem.lean)
- [Independent challenge](Challenge.lean), [solution](Solution.lean), [Comparator configuration](comparator.json), [formalization manifest](formalization.yaml)
- [Applications and further mathematical results](applications/potential_applications.pdf) ([LaTeX](applications/potential_applications.tex))
- [Reference experiment](applications/verify_applications.py) and [results](applications/benchmark_results.txt)
- [General criterion certificate tests](applications/verify_general_criterion.py) and [results](applications/general_results.txt)

## Machine verification

The main declaration is `MobiusTopology.StageC.principia_mobius_cut3`. The independent Challenge imports only mathlib; its statement placeholder is not used by the Solution. The reported transitive axiom set of the Solution is `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`).

The independent Comparator passed locally and in [GitHub Actions](https://github.com/AntonChigurr/MobiusTopology/actions/runs/46119856873) at commit `642b149`, and Principia displayed a passing repository CI result for that commit. [Comparator workflow](.github/workflows/comparator.yml). The separate hosted runner was not checked. The verified declaration is the main homotopy equivalence; the homology corollaries and additional applications results are not separate verified declarations.

### Reproduce (Linux with bubblewrap and elan installed)

The repository pins Lean v4.36.0-rc2 and the mathlib revision in its Lake manifest. Do not run `lake update` when reproducing the recorded build.

```sh
lake exe cache get
lake build Challenge
lake build Solution
set -o pipefail
lake comparator --config comparator.json 2>&1 | tee comparator-report.txt
```

Expected final output: `Lean default kernel accepts the solution` and `Your solution is okay!`.

### Reproduce the finite experiments

```sh
python3 applications/verify_applications.py
python3 applications/verify_general_criterion.py
```

The experiments are supplementary checks, not a proof for all parameters. No measured runtime improvement or physical application is claimed. The companion note's extensions are not yet formalized in Lean, and exhaustive priority and independent human peer review remain outstanding.

## Authorship

Murad Abdullayev is the author of the principal mathematical proof. OpenAI ChatGPT (GPT-6.2) assisted in Lean implementation, debugging, exposition, and drafting the companion analysis and reference experiments. See the manuscripts for scope and acknowledgements.
