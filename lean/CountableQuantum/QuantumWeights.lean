import CountableQuantum.Weighted
import CountableQuantum.Matrices
import Mathlib.Analysis.Matrix.Order

/-!
# Effect-valued finite distributions and Born evaluation

This file instantiates the finite-weight functor with complex matrices and
ordinary real subprobabilities.  Effects belong to a specified domain closed
under finite sums whenever that sum is bounded by the identity.  All
pushforward, positivity, normalization, and Born naturality obligations are
proved here; separating density matrices are supplied by `Matrices.lean`.
-/

open scoped MatrixOrder ComplexOrder
open Matrix

namespace CountableQuantum

noncomputable section

set_option maxHeartbeats 800000

abbrev CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The sum of all coefficients of a finitely supported weight. -/
def weightTotal {X M : Type} [AddCommMonoid M] (w : X →₀ M) : M :=
  w.sum fun _ m => m

lemma weightTotal_mapDomain {X Y M : Type} [AddCommMonoid M]
    (f : X → Y) (w : X →₀ M) : weightTotal (w.mapDomain f) = weightTotal w := by
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

lemma weightTotal_mapRange {X M N : Type} [AddCommMonoid M] [AddCommMonoid N]
    (m : M →+ N) (w : X →₀ M) :
    weightTotal (w.mapRange m m.map_zero) = m (weightTotal w) := by
  rw [weightTotal, Finsupp.sum_mapRange_index (fun _ => rfl)]
  exact (map_sum m _ _).symm

lemma mapDomain_eq_fiberSum {X Y M : Type} [AddCommMonoid M] [DecidableEq Y]
    (f : X → Y) (w : X →₀ M) (y : Y) :
    w.mapDomain f y = ∑ x ∈ w.support.filter (fun x => f x = y), w x := by
  classical
  simp [Finsupp.mapDomain, Finsupp.sum,
    Finsupp.single_apply, Finset.sum_filter]

lemma mapDomain_nonneg {X Y M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (f : X → Y) (w : X →₀ M)
    (hw : ∀ x, 0 ≤ w x) (y : Y) : 0 ≤ w.mapDomain f y := by
  classical
  rw [mapDomain_eq_fiberSum]
  exact Finset.sum_nonneg fun x _ => hw x

lemma fiberSum_le_total {X M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (w : X →₀ M) (hw : ∀ x, 0 ≤ w x)
    (s : Finset X) (hs : s ⊆ w.support) : (∑ x ∈ s, w x) ≤ weightTotal w := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hw x)

/-- A matrix effect domain with the finite partial-addition closure used by
the transition functor.  Every effect subalgebra has these properties. -/
structure EffectDomain (d : ℕ) where
  effects : Set (CMatrix d)
  zero_mem : 0 ∈ effects
  nonneg : ∀ E ∈ effects, 0 ≤ E
  le_one : ∀ E ∈ effects, E ≤ 1
  sum_mem : ∀ {X : Type} (s : Finset X) (E : X → CMatrix d),
    (∀ x ∈ s, E x ∈ effects) → (∑ x ∈ s, E x) ≤ 1 → (∑ x ∈ s, E x) ∈ effects

/-- Binary partial-addition closure already implies the finite closure
required by `EffectDomain`: positivity bounds every partial sum by the
complete sum. -/
def EffectDomain.ofBinary {d : ℕ} (L : Set (CMatrix d)) (hzero : 0 ∈ L)
    (hpos : ∀ E ∈ L, 0 ≤ E) (hle : ∀ E ∈ L, E ≤ 1)
    (hadd : ∀ E ∈ L, ∀ F ∈ L, E + F ≤ 1 → E + F ∈ L) : EffectDomain d where
  effects := L
  zero_mem := hzero
  nonneg := hpos
  le_one := hle
  sum_mem := by
    intro X s E
    classical
    induction s using Finset.induction_on with
    | empty =>
        intro _ _
        simpa using hzero
    | @insert a s ha ih =>
        intro hmem hsum
        rw [Finset.sum_insert ha] at hsum ⊢
        have hEa := hmem a (Finset.mem_insert_self a s)
        apply hadd _ hEa _ (ih ?_ ?_) hsum
        · intro x hx
          exact hmem x (Finset.mem_insert_of_mem hx)
        · exact (le_add_of_nonneg_left (hpos _ hEa)).trans hsum

def EffectDomain.Admissible {d : ℕ} (L : EffectDomain d) {X : Type}
    (w : X →₀ CMatrix d) : Prop :=
  (∀ x, w x ∈ L.effects) ∧ weightTotal w ≤ 1

def EffectDomain.weights {d : ℕ} (L : EffectDomain d) : WeightedFamily (CMatrix d) where
  allowed := L.effects
  admissible _ w := L.Admissible w
  coefficient_mem _ h := h.1
  pushforward_closed := by
    intro X Y f w hw
    constructor
    · intro y
      classical
      rw [mapDomain_eq_fiberSum]
      apply L.sum_mem
      · intro x _
        exact hw.1 x
      · exact (fiberSum_le_total w (fun x => L.nonneg _ (hw.1 x)) _
          (Finset.filter_subset _ _)).trans hw.2
    · simpa only [weightTotal_mapDomain] using hw.2

/-- Finite real subprobability distributions. -/
def subprobabilityWeights : WeightedFamily ℝ where
  allowed := Set.Icc 0 1
  admissible _ w := (∀ x, 0 ≤ w x) ∧ weightTotal w ≤ 1
  coefficient_mem := by
    intro X w hw x
    refine ⟨hw.1 x, ?_⟩
    classical
    by_cases hx : x ∈ w.support
    · have h := fiberSum_le_total w hw.1 {x} (by simpa using hx)
      simpa using h.trans hw.2
    · simp [Finsupp.notMem_support_iff.mp hx]
  pushforward_closed := by
    intro X Y f w hw
    exact ⟨mapDomain_nonneg f w hw.1, by simpa only [weightTotal_mapDomain] using hw.2⟩

/-- Born evaluation is an additive map on the entire matrix space; it will
only be required to be injective on the specified effect domain. -/
def bornAddHom {d : ℕ} (ρ : CMatrix d) : CMatrix d →+ ℝ where
  toFun E := (E * ρ).trace.re
  map_zero' := by simp
  map_add' E F := by simp [add_mul, trace_add]

lemma born_nonneg {d : ℕ} {ρ E : CMatrix d}
    (hρ : ρ.PosSemidef) (hE : E.PosSemidef) : 0 ≤ bornAddHom ρ E := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hp := hE.mul_mul_conjTranspose_same B
  have ht := RCLike.nonneg_iff.mp hp.trace_nonneg |>.1
  change 0 ≤ (E * (Bᴴ * B)).trace.re
  rw [Matrix.trace_mul_cycle']
  simpa only [mul_assoc] using ht

/-- A density matrix, including mixed states. -/
def DensityMatrix (d : ℕ) := {ρ : CMatrix d // ρ.PosSemidef ∧ ρ.trace = 1}

lemma born_le_one {d : ℕ} (ρ : DensityMatrix d) {E : CMatrix d}
    (hE : E ≤ 1) : bornAddHom ρ.val E ≤ 1 := by
  have h := born_nonneg ρ.property.1 (Matrix.le_iff.mp hE)
  have he : bornAddHom ρ.val (1 - E) = 1 - bornAddHom ρ.val E := by
    rw [map_sub]
    simp [bornAddHom, ρ.property.2]
  rw [he] at h
  linarith

def bornEvaluation {d : ℕ} (L : EffectDomain d) (ρ : DensityMatrix d) :
    WeightedEvaluation L.weights subprobabilityWeights where
  coefficientMap := bornAddHom ρ.val
  admissible_map := by
    intro X w hw
    refine ⟨?_, ?_⟩
    · intro x
      exact born_nonneg ρ.property.1 (L.nonneg _ (hw.1 x)).posSemidef
    · change weightTotal (w.mapRange (bornAddHom ρ.val) _) ≤ 1
      rw [weightTotal_mapRange]
      exact born_le_one ρ hw.2

/-- Evaluation at every density matrix preserves matrix-effect kernel
bisimilarity, with labels and ordinary finite nondeterminism. -/
theorem born_preserves_kernel_bisim {d : ℕ} (L : EffectDomain d)
    (ρ : DensityMatrix d) (Act : Type)
    {C D : Coalgebra (L.weights.toEndofunctor.finiteChoice.labelled Act)}
    {x : C.carrier} {y : D.carrier} (h : KernelBisim C D x y) :
    KernelBisim (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform C)
      (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform D) x y :=
  ((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).preserves_kernel_bisim h

/-- A single state separating the allowed effects reflects matrix-effect
kernel bisimilarity. The cospan target is allowed to be arbitrary. -/
theorem born_kernel_bisim_iff {d : ℕ} (L : EffectDomain d)
    (ρ : DensityMatrix d) (hsep : Set.InjOn (bornAddHom ρ.val) L.effects) (Act : Type)
    {C D : Coalgebra (L.weights.toEndofunctor.finiteChoice.labelled Act)}
    {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔
      KernelBisim (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform C)
        (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform D) x y :=
  (bornEvaluation L ρ).labelled_finiteChoice_kernel_bisim_iff hsep Act

/-- Given one separating state, kernel bisimilarity is characterized by
evaluation at all density matrices, including states of deficient rank. -/
theorem born_all_states_kernel_bisim_iff {d : ℕ} (L : EffectDomain d)
    (ρ₀ : DensityMatrix d) (hsep : Set.InjOn (bornAddHom ρ₀.val) L.effects) (Act : Type)
    {C D : Coalgebra (L.weights.toEndofunctor.finiteChoice.labelled Act)}
    {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔ ∀ ρ : DensityMatrix d,
      KernelBisim (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform C)
        (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform D) x y := by
  constructor
  · intro h ρ
    exact born_preserves_kernel_bisim L ρ Act h
  · intro h
    exact (born_kernel_bisim_iff L ρ₀ hsep Act).mpr (h ρ₀)

/-- Countability supplies one full-rank density matrix separating the entire
effect domain. This state is chosen before any carriers, labels or states. -/
theorem exists_separating_density {d : ℕ} [NeZero d] (L : EffectDomain d)
    (hcount : L.effects.Countable) :
    ∃ ρ : DensityMatrix d, ρ.val.PosDef ∧ Set.InjOn (bornAddHom ρ.val) L.effects := by
  letI : Countable L.effects := hcount.to_subtype
  obtain ⟨ρ, hρpos, hρtrace, hsep⟩ := exists_density_separator
    (fun E : L.effects => (E : CMatrix d))
    (fun E => (L.nonneg E E.property).posSemidef.isHermitian)
    Subtype.val_injective
  refine ⟨⟨ρ, hρpos.posSemidef, hρtrace⟩, hρpos, ?_⟩
  intro E hE F hF hEF
  exact congrArg Subtype.val (hsep (a₁ := ⟨E, hE⟩) (a₂ := ⟨F, hF⟩) hEF)

/-- Uniform single-state reflection: the same full-rank density matrix
works for every labelled finitely branching coalgebra over this effect
domain, including infinite carriers. -/
theorem exists_uniform_born_kernel_bisim_iff {d : ℕ} [NeZero d]
    (L : EffectDomain d) (hcount : L.effects.Countable) :
    ∃ ρ : DensityMatrix d, ρ.val.PosDef ∧ ∀ (Act : Type)
      (C D : Coalgebra (L.weights.toEndofunctor.finiteChoice.labelled Act))
      (x : C.carrier) (y : D.carrier),
      KernelBisim C D x y ↔
        KernelBisim (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform C)
          (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform D) x y := by
  obtain ⟨ρ, hρpos, hsep⟩ := exists_separating_density L hcount
  exact ⟨ρ, hρpos, fun Act _ _ _ _ => born_kernel_bisim_iff L ρ hsep Act⟩

/-- The concrete countable-effect characterization by all input density
matrices. There is no finiteness restriction on carriers or action labels. -/
theorem countable_born_all_states_kernel_bisim_iff {d : ℕ} [NeZero d]
    (L : EffectDomain d) (hcount : L.effects.Countable) (Act : Type)
    {C D : Coalgebra (L.weights.toEndofunctor.finiteChoice.labelled Act)}
    {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔ ∀ ρ : DensityMatrix d,
      KernelBisim (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform C)
        (((bornEvaluation L ρ).toNatTrans.finiteChoice.labelled Act).transform D) x y := by
  obtain ⟨ρ, _, hsep⟩ := exists_separating_density L hcount
  exact born_all_states_kernel_bisim_iff L ρ hsep Act

/-- The same all-input characterization for the base effect-valued
subdistribution functor, without the nondeterministic or label lifts. -/
theorem countable_born_subdistribution_all_states_kernel_bisim_iff {d : ℕ} [NeZero d]
    (L : EffectDomain d) (hcount : L.effects.Countable)
    {C D : Coalgebra L.weights.toEndofunctor} {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔ ∀ ρ : DensityMatrix d,
      KernelBisim ((bornEvaluation L ρ).toNatTrans.transform C)
        ((bornEvaluation L ρ).toNatTrans.transform D) x y := by
  obtain ⟨ρ, _, hsep⟩ := exists_separating_density L hcount
  exact weighted_family_kernel_bisim_iff (bornEvaluation L) ρ hsep

end
end CountableQuantum
