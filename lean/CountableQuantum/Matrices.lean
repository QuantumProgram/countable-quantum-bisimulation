import CountableQuantum.Separation
import CountableQuantum.Density
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

/-! # Countable separation by a positive definite density matrix -/

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix

namespace CountableQuantum

noncomputable section

abbrev Herm (d : ℕ) := selfAdjoint (Matrix (Fin d) (Fin d) ℂ)

instance hermCompleteSpace (d : ℕ) : CompleteSpace (Herm d) := by
  letI : IsClosed (selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :
      Set (Matrix (Fin d) (Fin d) ℂ)) :=
    isClosed_eq continuous_star continuous_id
  exact IsClosed.completeSpace_coe

variable {d : ℕ}

/-- The real Born pairing with a fixed matrix, as a continuous real linear map. -/
def tracePair (A : Matrix (Fin d) (Fin d) ℂ) : Herm d →L[ℝ] ℝ where
  toFun B := (A * (B : Matrix (Fin d) (Fin d) ℂ)).trace.re
  map_add' B C := by simp [mul_add, trace_add]
  map_smul' r B := by simp [trace_smul]
  cont := by
    change Continuous (fun B : Herm d =>
      ((∑ i, ∑ j, A i j * (B : Matrix (Fin d) (Fin d) ℂ) j i) : ℂ).re)
    exact Complex.continuous_re.comp
      (continuous_finset_sum _ fun i _ =>
        continuous_finset_sum _ fun j _ =>
          continuous_const.mul (continuous_apply i |>.comp
            (continuous_apply j |>.comp continuous_subtype_val)))

lemma trace_mul_im_zero (A B : Herm d) :
    ((A : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ)).trace.im = 0 := by
  have h : star ((A : Matrix (Fin d) (Fin d) ℂ) *
      (B : Matrix (Fin d) (Fin d) ℂ)).trace =
      ((A : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ)).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul]
    rw [show (A : Matrix (Fin d) (Fin d) ℂ)ᴴ = A from A.prop,
      show (B : Matrix (Fin d) (Fin d) ℂ)ᴴ = B from B.prop]
    exact trace_mul_comm _ _
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

lemma tracePair_self_eq_zero (A : Herm d) (h : tracePair A A = 0) : A = 0 := by
  have hc : ((A : Matrix (Fin d) (Fin d) ℂ) * A).trace = 0 := by
    apply Complex.ext
    · exact h
    · exact trace_mul_im_zero A A
  apply Subtype.ext
  change (A : Matrix (Fin d) (Fin d) ℂ) = 0
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  simpa only [show (A : Matrix (Fin d) (Fin d) ℂ)ᴴ = A from A.prop] using hc

lemma tracePair_distinguishes (A B : Herm d) (hne : A ≠ B) :
    ∃ X : Herm d, tracePair A X + (A : Matrix (Fin d) (Fin d) ℂ).trace.re ≠
      tracePair B X + (B : Matrix (Fin d) (Fin d) ℂ).trace.re := by
  by_contra! h
  have h0 := h 0
  simp only [map_zero, zero_add] at h0
  have hd := h (A - B)
  have hself : tracePair (A - B : Herm d) (A - B) = 0 := by
    change (((A : Matrix (Fin d) (Fin d) ℂ) - B) *
      ((A : Matrix (Fin d) (Fin d) ℂ) - B)).trace.re = 0
    simp only [sub_mul, trace_sub, Complex.sub_re]
    change tracePair A (A - B) - tracePair B (A - B) = 0
    linarith
  exact hne (sub_eq_zero.mp (tracePair_self_eq_zero (A - B) hself))

set_option maxHeartbeats 1000000 in
/-- A perturbation of the identity simultaneously separates a countable
family. Positivity and trace normalization are handled in `Density`. -/
theorem exists_small_separating_perturbation {ι : Type*} [Countable ι]
    (effects : ι → Herm d) (hinj : Function.Injective effects) :
    ∃ B : Herm d, ‖B‖ < 1 ∧ Function.Injective (fun i =>
      tracePair (effects i) B + (effects i : Matrix (Fin d) (Fin d) ℂ).trace.re) := by
  obtain ⟨B, hB, hsep⟩ := exists_injective_affine_evaluation (E := Herm d)
    (fun i => tracePair (effects i))
    (fun i => (effects i : Matrix (Fin d) (Fin d) ℂ).trace.re)
    (fun i j hij => tracePair_distinguishes (effects i) (effects j) (hinj.ne hij))
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Herm d) 1))
    ⟨0, by simp⟩
  exact ⟨B, by simpa only [Metric.mem_ball, dist_zero_right] using hB, hsep⟩

set_option maxHeartbeats 1000000 in
/-- A countable injective family of Hermitian matrices is separated by the
real Born expectations of one positive definite trace-one matrix. No positivity
or upper bound is needed for the matrices being distinguished. -/
theorem exists_density_separator [NeZero d] {ι : Type*} [Countable ι]
    (effects : ι → Matrix (Fin d) (Fin d) ℂ)
    (hHerm : ∀ i, (effects i).IsHermitian) (hinj : Function.Injective effects) :
    ∃ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosDef ∧ ρ.trace = 1 ∧
      Function.Injective (fun i => (effects i * ρ).trace.re) := by
  let H : ι → Herm d := fun i => ⟨effects i, (hHerm i).isSelfAdjoint⟩
  have hH : Function.Injective H := by
    intro i j hij
    exact hinj (congrArg Subtype.val hij)
  obtain ⟨B, hB, hsep⟩ := exists_small_separating_perturbation H hH
  let A : Matrix (Fin d) (Fin d) ℂ := 1 + B
  have hA : A.PosDef := one_add_selfAdjoint_posDef B hB
  refine ⟨normalizePositiveMatrix A, normalizePositiveMatrix_posDef hA,
    normalizePositiveMatrix_trace hA, ?_⟩
  have heval : ∀ i, (effects i * normalizePositiveMatrix A).trace.re =
      A.trace.re⁻¹ * (tracePair (H i) B + (H i : Matrix (Fin d) (Fin d) ℂ).trace.re) := by
    intro i
    rw [normalizePositiveMatrix, Matrix.mul_smul (R := ℝ), trace_smul (α := ℝ)]
    rw [Complex.smul_re]
    congr 1
    simp only [A, mul_add, mul_one, trace_add, Complex.add_re]
    exact add_comm _ _
  intro i j hij
  apply hsep
  change (effects i * normalizePositiveMatrix A).trace.re =
    (effects j * normalizePositiveMatrix A).trace.re at hij
  rw [heval i, heval j] at hij
  exact mul_left_cancel₀ (inv_ne_zero (ne_of_gt (positiveMatrix_trace_re_pos hA))) hij

end
end CountableQuantum
