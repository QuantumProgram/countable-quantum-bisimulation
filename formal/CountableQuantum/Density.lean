import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith

/-!
# Positive definite density matrices from small Hermitian perturbations

The norm in this file is the matrix L2 operator norm.  A self-adjoint
perturbation of norm less than one preserves positive definiteness of the
identity.  Dividing a positive definite matrix by its positive real trace
produces a positive definite matrix of trace one.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix

namespace CountableQuantum

noncomputable section

variable {d : ℕ}

set_option maxHeartbeats 600000 in
/-- A self-adjoint perturbation with operator norm less than one preserves
positive definiteness of the identity matrix. -/
theorem one_add_selfAdjoint_posDef [NeZero d]
    (B : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) (hB : ‖B‖ < 1) :
    (1 + (B : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  have hHerm : (1 + (B : Matrix (Fin d) (Fin d) ℂ)).IsHermitian :=
    Matrix.isHermitian_one.add B.property
  refine ⟨hHerm, fun x hx => ?_⟩
  apply Complex.pos_iff.mpr
  refine ⟨?_, (hHerm.im_star_dotProduct_mulVec_self x).symm⟩
  let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  let w : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 ((B : Matrix (Fin d) (Fin d) ℂ) *ᵥ x)
  have hv : v ≠ 0 := by
    intro h
    apply hx
    exact congrArg WithLp.ofLp h
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hinner : inner ℂ v w = star x ⬝ᵥ (B : Matrix (Fin d) (Fin d) ℂ) *ᵥ x := by
    rw [EuclideanSpace.inner_toLp_toLp]
    exact dotProduct_comm _ _
  have hself : (star x ⬝ᵥ x).re = ‖v‖ ^ 2 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) v
    simpa only [v, EuclideanSpace.inner_toLp_toLp, dotProduct_comm x (star x)] using h
  have hw : ‖w‖ ≤ ‖(B : Matrix (Fin d) (Fin d) ℂ)‖ * ‖v‖ :=
    Matrix.l2_opNorm_mulVec (B : Matrix (Fin d) (Fin d) ℂ) v
  have hbound : ‖inner ℂ v w‖ ≤ ‖v‖ *
      (‖(B : Matrix (Fin d) (Fin d) ℂ)‖ * ‖v‖) :=
    (norm_inner_le_norm v w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg v))
  have hlow := (abs_le.mp (Complex.abs_re_le_norm (inner ℂ v w))).1
  have hstrict : ‖(B : Matrix (Fin d) (Fin d) ℂ)‖ * ‖v‖ ^ 2 < ‖v‖ ^ 2 := by
    exact (mul_lt_mul_of_pos_right hB (sq_pos_of_pos hvnorm)).trans_eq (one_mul _)
  rw [add_mulVec, one_mulVec, dotProduct_add, Complex.add_re, hself, ← hinner]
  nlinarith

/-- In nonzero dimension the real part of the trace of a positive definite
matrix is strictly positive. -/
theorem positiveMatrix_trace_re_pos [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) : 0 < A.trace.re :=
  (Complex.pos_iff.mp hA.trace_pos).1

/-- Normalize using the real trace.  Positivity assumptions are supplied to
the following correctness theorems rather than built into the definition. -/
def normalizePositiveMatrix (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (A.trace.re)⁻¹ • A

/-- Normalization of a positive definite matrix preserves positive
definiteness. -/
theorem normalizePositiveMatrix_posDef [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    (normalizePositiveMatrix A).PosDef := by
  exact hA.smul (inv_pos.mpr (positiveMatrix_trace_re_pos hA))

/-- The normalized matrix has complex trace exactly one. -/
theorem normalizePositiveMatrix_trace [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    (normalizePositiveMatrix A).trace = 1 := by
  have hr : 0 < A.trace.re := positiveMatrix_trace_re_pos hA
  have hi : A.trace.im = 0 := (Complex.pos_iff.mp hA.trace_pos).2.symm
  rw [normalizePositiveMatrix, trace_smul]
  apply Complex.ext
  · simp [ne_of_gt hr]
  · simp [hi]

end

end CountableQuantum
