# Countable quantum effects and kernel bisimilarity

A research note motivated by quantum model checking. It develops a countable-effect extension of the finite-effect result discussed in *A Coalgebraic Model of Quantum Bisimulation* (Ceragioli, Di Lavore, Lomurno, and Tedeschi, 2025).

For a fixed countable effect subalgebra on a finite-dimensional Hilbert space, there is a full-rank density matrix that separates all distinct effects. Its Born instantiation preserves and reflects kernel bisimilarity for finitely supported transitions, also with labels and finite nondeterminism. The same input state works for every system over that algebra.

The note also proves a local reachable-state version, gives an explicit computable separator for algebraic matrix entries, and explains two limitations: countability alone does not guarantee a computable separator, and an infinite probability family has no uniform positive separation gap.

## Read

- [Paper (PDF)](preprint/main.pdf)
- [Reference coverage and source checks](preprint/docs/reference-audit.md)
- [Formalization coverage and theorem map](preprint/docs/formalization.md)
- [Lean sources](lean/CountableQuantum/)
- [Research target survey](preprint/docs/research-targets.md), [proof notes](preprint/docs/countable-bisimulation-proof.md), and [computability notes](preprint/docs/separating-state-boundaries.md)

The paper is a technical note intended for a public repository. It has not undergone external peer review. The literature search is not a proof of priority. The formalization coverage document identifies exactly which results have been machine checked.

## Reproduce

The proofs use Lean 4.24.0 and a pinned mathlib revision. With elan, Bash and Python 3 installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
cd ..
bash lean/scripts/verify.sh
```

The script builds the formal development, checks the public declarations in `lean/Audit.lean` and writes the results to `lean/verification/`. The audit accepts only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Interpretation

The result concerns **kernel bisimilarity defined by coalgebra-morphism cospans**. It does not identify this with every other quantum bisimulation, a weak-transition semantics, or convex closure of nondeterministic choices. Individual transitions have finite support. No general algorithm for infinite-state equivalence, no uniform numerical accuracy guarantee, and no single-shot physical discrimination claim follows from the theorem.
