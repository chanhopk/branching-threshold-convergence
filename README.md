# A branching threshold for global convergence in rapid-equilibrium networks with two-step enzyme sharing (Software and Verification Archive)

Universal convergence under a common rate ratio and retained fraction. Sufficient pairwise test at fixed substrate total. Two fixed totals with uniformly scarce enzyme pools. These proofs concern closed rapid-equilibrium networks. Numerical trajectories are illustrations. The analysis does not establish periodicity or the behavior of a finite binding-rate model.

## Reproduction

Run `bash reproduce.sh` in the extracted directory. See [the supplement](README_SI.md) for the separate Lean build and the pinned dependencies. The statement-only challenges are comparison inputs. They are excluded from the proof library. The exported axiom report lists 10 declarations.

## Main results

- Theorem 2.1 — [`CyclicDualPhos.Q5.Physical.universal_iff`](lean/CyclicDualPhos/Q5Boundary.lean)
- Theorem 2.2 — [`CyclicDualPhos.Q5.Physical.graph_limits`](lean/CyclicDualPhos/Q5Graph.lean)
- Theorem 2.3 — [`CyclicDualPhos.Q5.Physical.scarce_switch`](lean/CyclicDualPhos/Q7Scarce.lean)

## Citation

[Article](https://doi.org/10.5281/zenodo.25202566) · [Verification archive](https://doi.org/10.5281/zenodo.25202596) · [Version 1.0.0](https://doi.org/10.5281/zenodo.25202597)
