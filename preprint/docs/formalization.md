# Formalization coverage

The Lean development verifies the **global countable-effect theorem for concrete complex matrices and finite-supported subdistributions**, including finite nondeterministic choices and arbitrary action labels. It also verifies the stated numerical gap bounds. It does not claim that every theorem in the manuscript has been formalized.

## Reproduction and audit

- Lean: `leanprover/lean4:v4.24.0`.
- mathlib: `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
- Dependency lock: [lake-manifest.json](../../lean/lake-manifest.json).
- Build and audit: run `bash lean/scripts/verify.sh` from the project root.
- Public declarations audited: [Audit.lean](../../lean/Audit.lean).
- Transcripts: [build](../../lean/verification/lean-build.txt), [axiom audit](../../lean/verification/axioms.txt), and [compiler version](../../lean/verification/toolchain.txt).

The development uses classical reasoning. The audited results depend only on `propext`, `Classical.choice`, and `Quot.sound`, Lean's standard logical axioms. There are no project-specific axioms or admitted proofs. The audit script rejects any additional dependency, including `sorryAx`. Compilation and the axiom audit concern the exact formal statements below; they do not automatically validate unformalized prose, bibliography, priority, or empirical claims.

## Theorem map

All declarations below are in the `CountableQuantum` namespace.

| Paper claim or proof obligation | Lean declaration | Source |
| --- | --- | --- |
| Countable affine separation in every nonempty open set | `exists_injective_affine_evaluation` | [Separation.lean](../../lean/CountableQuantum/Separation.lean) |
| Small Hermitian perturbations of the identity remain positive definite | `one_add_selfAdjoint_posDef` | [Density.lean](../../lean/CountableQuantum/Density.lean) |
| Trace normalization preserves positive definiteness and gives trace one | `normalizePositiveMatrix_posDef`, `normalizePositiveMatrix_trace` | [Density.lean](../../lean/CountableQuantum/Density.lean) |
| Countable full-rank separator existence for actual Hermitian matrices | `exists_density_separator` | [Matrices.lean](../../lean/CountableQuantum/Matrices.lean) |
| Preservation and reflection of cospan kernel bisimilarity | `NatTrans.preserves_kernel_bisim`, `NatTrans.reflects_kernel_bisim` | [Coalgebra.lean](../../lean/CountableQuantum/Coalgebra.lean) |
| Finite powerset and action-label lifts | `NatTrans.labelled_finiteChoice_kernel_bisim_iff` | [Coalgebra.lean](../../lean/CountableQuantum/Coalgebra.lean) |
| Finite weighted distributions and natural coefficient evaluation | `WeightedFamily.toEndofunctor`, `WeightedEvaluation.toNatTrans` | [Weighted.lean](../../lean/CountableQuantum/Weighted.lean) |
| Injection on allowed coefficients implies injection on admissible distributions | `WeightedEvaluation.toNatTrans_injective` | [Weighted.lean](../../lean/CountableQuantum/Weighted.lean) |
| Binary partial-sum closure implies the required finite-sum closure | `EffectDomain.ofBinary` | [QuantumWeights.lean](../../lean/CountableQuantum/QuantumWeights.lean) |
| Born probabilities are nonnegative and bounded by one | `born_nonneg`, `born_le_one` | [QuantumWeights.lean](../../lean/CountableQuantum/QuantumWeights.lean) |
| Born maps admissible quantum distributions to subprobabilities | `bornEvaluation` | [QuantumWeights.lean](../../lean/CountableQuantum/QuantumWeights.lean) |
| A countable effect domain admits a full-rank separating density matrix | `exists_separating_density` | [QuantumWeights.lean](../../lean/CountableQuantum/QuantumWeights.lean) |
| One state works for every labelled finite-choice coalgebra over that domain | `exists_uniform_born_kernel_bisim_iff` | [QuantumWeights.lean](../../lean/CountableQuantum/QuantumWeights.lean) |
| Equivalence under every density matrix, with labels and finite choices | `countable_born_all_states_kernel_bisim_iff` | [QuantumWeights.lean](../../lean/CountableQuantum/QuantumWeights.lean) |
| Equivalence under every density matrix for the base subdistribution functor | `countable_born_subdistribution_all_states_kernel_bisim_iff` | [QuantumWeights.lean](../../lean/CountableQuantum/QuantumWeights.lean) |
| Infinite probability families have no positive uniform gap | `no_uniform_positive_probability_gap` | [NormGap.lean](../../lean/CountableQuantum/NormGap.lean) |
| Finite injective families have a positive gap | `finite_injective_family_has_positive_gap` | [NormGap.lean](../../lean/CountableQuantum/NormGap.lean) |
| Certified intervals are disjoint when four times the error is below the true gap | `certified_intervals_disjoint_of_four_mul_error_lt_gap` | [NormGap.lean](../../lean/CountableQuantum/NormGap.lean) |

## Mathematical correspondence

The matrix space is `Matrix (Fin d) (Fin d) ℂ`, with `d ≠ 0`. `MatrixOrder` is the Loewner order, not entrywise order. A `DensityMatrix d` is a positive semidefinite matrix whose **complex trace equals exactly one**. The selected separator additionally satisfies `PosDef`; the all-input quantifier includes rank-deficient density matrices.

`EffectDomain` contains zero and consists of matrices between zero and the identity. It is closed under finite sums whose total is at most the identity. `EffectDomain.ofBinary` derives this from the binary partial-sum closure used in the paper. Unit and complement closure are unnecessary for the formal result, so this abstraction weakens rather than strengthens the paper's assumptions.

Admissible transitions are actual `Finsupp` values with coefficients in the effect domain and total at most the identity. Pushforward is `Finsupp.mapDomain`, which sums coefficients over fibres. Born evaluation is `Finsupp.mapRange` for the additive map `E ↦ Re tr(Eρ)`. The real part agrees with the paper's real-valued trace pairing on Hermitian matrices; `trace_mul_im_zero` verifies the zero imaginary part of such a product's trace. The proof does not assume that the additive map is injective on the whole matrix space. It proves injectivity only on the countable domain of allowed effects.

The analytic proof uses all Hermitian matrices as a real Banach space. It finds a perturbation `B` in the open operator-norm unit ball, proves `I + B` positive definite using the quadratic form bound and Cauchy–Schwarz, and normalizes by its positive real trace. This differs from the trace-one affine coordinates in the manuscript but proves the same existence statement. Pairwise distinction is discharged by the Hermitian trace pairing, not assumed for the quantum instance.

`KernelBisim` is explicitly the existence of a coalgebra-morphism cospan identifying the designated states. Reflection handles targets with states outside the two source images by extending an inverse with a fallback transition. `Finset` implements ordinary finite choices; no convexification is introduced. There is no finiteness assumption on carriers, and the global labelled theorem places no countability restriction on the action type.

In `exists_uniform_born_kernel_bisim_iff`, the existential quantifier for the full-rank density matrix precedes the quantifiers for labels, coalgebras, and designated states. This checks the uniformity claimed in the paper. The same separating matrix also supplies the base subdistribution equivalence through `WeightedEvaluation.kernel_bisim_iff`.

## Paper proofs outside the formalized scope

| Result | Current status |
| --- | --- |
| Density, the dense-Gδ property, full measure, and arbitrary closeness to the maximally mixed state | Written proof; only full-rank separator existence is formalized |
| The local reachable-state theorem and extension of the quotient by singleton classes | Written proof |
| The explicit transcendental separator for algebraic matrix entries | Written proof |
| No computable separator for the algebra of all computable effects | Written proof; no formal computable-analysis framework is included |

The numerical obstruction is checked as the absence of a positive uniform lower bound, not as a separate theorem about an infimum. These are equivalent formulations for the nonnegative set of pairwise distances of an infinite family.

The development does not provide an executable decision procedure for bisimilarity, infinite transition supports, a physical experiment, or a proof of novelty.
