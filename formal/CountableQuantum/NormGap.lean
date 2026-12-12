import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Exact separation and certified numerical precision

An infinite family of probabilities cannot have a positive uniform separation
gap.  A finite injective family does have a positive gap.  Certified intervals
centred at estimates are disjoint when their common certified error radius is
less than one quarter of a lower bound on the true separation.
-/

open Set Metric

namespace CountableQuantum

/-- Even without injectivity, every infinite probability family contains
distinct indices whose values are arbitrarily close. -/
theorem infinite_probability_family_has_close_pair
    {ι : Type*} [Infinite ι] (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ i j, i ≠ j ∧ |p i - p j| < ε := by
  classical
  obtain ⟨centres, _, hfinite, hcover⟩ :=
    finite_approx_of_totallyBounded (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).totallyBounded
      (ε / 2) (by linarith)
  have hex : ∀ i, ∃ c : centres, dist (p i) (c : ℝ) < ε / 2 := by
    intro i
    obtain ⟨c, hc, hball⟩ := mem_iUnion₂.mp (hcover (hp i))
    exact ⟨⟨c, hc⟩, hball⟩
  choose centre hcentre using hex
  letI : Finite centres := hfinite.to_subtype
  obtain ⟨i, j, hij, hc⟩ := Finite.exists_ne_map_eq_of_infinite centre
  refine ⟨i, j, hij, ?_⟩
  have hcval : (centre i : ℝ) = (centre j : ℝ) := congrArg Subtype.val hc
  have htriangle := dist_triangle (p i) (centre i : ℝ) (p j)
  have hi := hcentre i
  have hj := hcentre j
  rw [← hcval, dist_comm (p j) (centre i : ℝ)] at hj
  rw [Real.dist_eq] at htriangle
  linarith

/-- There is no positive uniform gap on an infinite family of probabilities. -/
theorem no_uniform_positive_probability_gap
    {ι : Type*} [Infinite ι] (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ |p i - p j| := by
  rintro ⟨δ, hδ, hgap⟩
  obtain ⟨i, j, hij, hclose⟩ := infinite_probability_family_has_close_pair p hp hδ
  exact (hgap i j hij).not_gt hclose

/-- The set formulation: an infinite subset of the unit interval has distinct
points within every strictly positive distance. -/
theorem infinite_subset_unit_interval_has_close_pair
    {S : Set ℝ} (hS : S.Infinite) (hbound : S ⊆ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ |x - y| < ε := by
  letI : Infinite S := infinite_coe_iff.mpr hS
  obtain ⟨x, y, hxy, hclose⟩ :=
    infinite_probability_family_has_close_pair (fun z : S => (z : ℝ))
      (fun z => hbound z.property) hε
  exact ⟨x, x.property, y, y.property, fun h => hxy (Subtype.ext h), hclose⟩

/-- A finite family of pairwise different real values has a positive uniform
gap. Empty and singleton families are allowed and satisfy the conclusion
vacuously. In the nontrivial case the proof takes the minimum of all gaps. -/
theorem finite_injective_family_has_positive_gap
    {ι : Type*} [Finite ι] (p : ι → ℝ) (hp : Function.Injective p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ |p i - p j| := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let pairs : Finset (ι × ι) := Finset.univ.filter (fun ij => ij.1 ≠ ij.2)
  by_cases hn : pairs.Nonempty
  · let δ := pairs.inf' hn (fun ij => |p ij.1 - p ij.2|)
    refine ⟨δ, ?_, ?_⟩
    · apply (Finset.lt_inf'_iff hn).mpr
      intro ij hij
      have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
      exact abs_pos.mpr (sub_ne_zero.mpr (hp.ne hne))
    · intro i j hij
      exact Finset.inf'_le (fun ij => |p ij.1 - p ij.2|)
        (by simp [pairs, hij] : (i, j) ∈ pairs)
  · refine ⟨1, by norm_num, ?_⟩
    intro i j hij
    exact False.elim (hn ⟨(i, j), by simp [pairs, hij]⟩)

/-- Radius `ε < δ/4` is sufficient when each certified interval is centred
at an estimate which is itself within `ε` of the true value. -/
theorem certified_intervals_disjoint_of_four_mul_error_lt_gap
    {p q a b ε δ : ℝ}
    (ha : |a - p| ≤ ε) (hb : |b - q| ≤ ε)
    (hgap : δ ≤ |p - q|) (hprecision : 4 * ε < δ) :
    Disjoint (Icc (a - ε) (a + ε)) (Icc (b - ε) (b + ε)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  have habs : |p - q| ≤ 4 * ε := by
    apply abs_le.mpr
    constructor <;> linarith
  linarith

end CountableQuantum
