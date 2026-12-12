import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Module.LinearMap
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith

/-!
# Simultaneous separation by a point in an open set

The countable Baire argument needed for countable quantum effects is proved here
for continuous real affine functionals on an arbitrary real Banach space.
The hypothesis is only that each pair of functionals is distinct, not that a
simultaneous separating point is already available.

The quantum application in `Matrices.lean` uses Hermitian perturbations of
the identity in an open operator-norm ball. After applying this theorem, it
normalizes the positive definite matrix by its positive trace; the common
normalization factor preserves separation of Born expectations.
-/

open Set

namespace CountableQuantum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complement of the zero set of a nonzero continuous affine functional
is dense.  The constant nonzero case is included. -/
theorem dense_affine_ne_zero (f : E →L[ℝ] ℝ) (b : ℝ)
    (hne : ∃ x, f x + b ≠ 0) : Dense {x : E | f x + b ≠ 0} := by
  by_cases hf : f = 0
  · subst f
    obtain ⟨x, hx⟩ := hne
    have hb : b ≠ 0 := by simpa using hx
    simp [hb]
  · have hd := (dense_compl_singleton (-b)).preimage (f.isOpenMap_of_ne_zero hf)
    have heq : {x : E | f x + b ≠ 0} = f ⁻¹' ({-b}ᶜ : Set ℝ) := by
      ext x
      simp only [mem_setOf_eq, mem_preimage, mem_compl_iff, mem_singleton_iff]
      constructor
      · intro hx hfx
        apply hx
        linarith
      · intro hx hfx
        apply hx
        linarith
    rw [heq]
    exact hd

/-- Distinct continuous affine functionals differ on a dense open set. -/
theorem dense_affine_ne (f g : E →L[ℝ] ℝ) (a b : ℝ)
    (hne : ∃ x, f x + a ≠ g x + b) :
    Dense {x : E | f x + a ≠ g x + b} := by
  have hdiff : ∃ x, (f - g) x + (a - b) ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_⟩
    simp only [ContinuousLinearMap.sub_apply]
    intro h
    apply hx
    linarith
  have hd := dense_affine_ne_zero (f - g) (a - b) hdiff
  convert hd using 1
  ext x
  simp only [mem_setOf_eq, ContinuousLinearMap.sub_apply]
  constructor
  · intro hx h
    apply hx
    linarith
  · intro hx h
    apply hx
    linarith

variable [CompleteSpace E] {ι : Type*} [Countable ι]

/-- A countable family of pairwise distinct continuous affine functionals has
a simultaneous separating point in every nonempty open set. -/
theorem exists_injective_affine_evaluation
    (linear : ι → E →L[ℝ] ℝ) (offset : ι → ℝ)
    (hsep : ∀ i j, i ≠ j → ∃ x, linear i x + offset i ≠ linear j x + offset j)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, Function.Injective (fun i => linear i x + offset i) := by
  let good : (ι × ι) → Set E := fun ij =>
    {x | ij.1 = ij.2 ∨ linear ij.1 x + offset ij.1 ≠ linear ij.2 x + offset ij.2}
  have hopen : ∀ ij, IsOpen (good ij) := by
    intro ij
    by_cases hij : ij.1 = ij.2
    · simp [good, hij]
    · simp only [good, hij, false_or]
      exact isOpen_ne_fun ((linear ij.1).continuous.add continuous_const)
        ((linear ij.2).continuous.add continuous_const)
  have hdense : ∀ ij, Dense (good ij) := by
    intro ij
    by_cases hij : ij.1 = ij.2
    · simp [good, hij]
    · simpa only [good, hij, false_or] using
        dense_affine_ne (linear ij.1) (linear ij.2) (offset ij.1) (offset ij.2)
          (hsep ij.1 ij.2 hij)
  obtain ⟨x, hxU, hxgood⟩ :=
    (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty U hU hne
  refine ⟨x, hxU, ?_⟩
  intro i j heq
  have hp := (mem_iInter.mp hxgood) (i, j)
  change i = j ∨ linear i x + offset i ≠ linear j x + offset j at hp
  exact hp.resolve_right (not_not_intro heq)

end CountableQuantum
