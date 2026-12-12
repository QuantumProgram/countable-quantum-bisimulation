import CountableQuantum.Coalgebra
import Mathlib.Data.Finsupp.Basic

/-!
# Finitely supported weighted transition functors

The underlying transitions here really are `Finsupp`s.  Pushforward sums
coefficients over fibres using `Finsupp.mapDomain`; evaluation acts on
coefficients using an additive homomorphism and `Finsupp.mapRange`.

An admissible family is a subfunctor specified by a predicate and a proved
pushforward-closure condition.  Its coefficients need not form an additive
submonoid: this is important for effect-valued subdistributions, whose sums
are only admissible when bounded by the identity.

This file proves the finite-support, naturality, and bisimulation consequences
of explicit admissibility and coefficient-separation hypotheses.  The concrete
matrix-effect instance, Born positivity and normalization, and the countable
effect theorem are supplied separately in `QuantumWeights.lean`.
-/

namespace CountableQuantum

universe u v

/-- Admissible finite weighted distributions, including their allowed
coefficient set and the closure property required for a subfunctor. -/
structure WeightedFamily (M : Type u) [AddCommMonoid M] where
  allowed : Set M
  admissible : (X : Type u) → (X →₀ M) → Prop
  coefficient_mem : ∀ {X : Type u} (d : X →₀ M),
    admissible X d → ∀ x, d x ∈ allowed
  pushforward_closed : ∀ {X Y : Type u} (f : X → Y) (d : X →₀ M),
    admissible X d → admissible Y (d.mapDomain f)

noncomputable def WeightedFamily.toEndofunctor {M : Type u} [AddCommMonoid M]
    (A : WeightedFamily M) : Endofunctor.{u} where
  obj X := {d : X →₀ M // A.admissible X d}
  map f d := ⟨d.val.mapDomain f, A.pushforward_closed f d.val d.property⟩
  map_id := by
    intro X d
    apply Subtype.ext
    exact Finsupp.mapDomain_id
  map_comp := by
    intro X Y Z f g d
    apply Subtype.ext
    exact Finsupp.mapDomain_comp

/-- An additive coefficient evaluation compatible with admissibility.
Injectivity is deliberately not a field: arbitrary input-state evaluations
must still preserve bisimilarity even when they do not separate effects. -/
structure WeightedEvaluation {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]
    (A : WeightedFamily M) (B : WeightedFamily N) where
  coefficientMap : M →+ N
  admissible_map : ∀ {X : Type u} (d : X →₀ M),
    A.admissible X d →
      B.admissible X (d.mapRange coefficientMap coefficientMap.map_zero)

noncomputable def WeightedEvaluation.toNatTrans {M N : Type u}
    [AddCommMonoid M] [AddCommMonoid N]
    {A : WeightedFamily M} {B : WeightedFamily N} (e : WeightedEvaluation A B) :
    NatTrans A.toEndofunctor B.toEndofunctor where
  app X d := ⟨d.val.mapRange e.coefficientMap e.coefficientMap.map_zero,
    e.admissible_map d.val d.property⟩
  naturality := by
    intro X Y f d
    apply Subtype.ext
    exact Finsupp.mapDomain_mapRange f d.val e.coefficientMap
      e.coefficientMap.map_zero (fun a b => e.coefficientMap.map_add a b)

/-- Only injectivity on admissible coefficients is required; the ambient
additive map may have a large kernel outside that set. -/
theorem WeightedEvaluation.toNatTrans_injective {M N : Type u}
    [AddCommMonoid M] [AddCommMonoid N]
    {A : WeightedFamily M} {B : WeightedFamily N} (e : WeightedEvaluation A B)
    (hinj : Set.InjOn e.coefficientMap A.allowed) :
    e.toNatTrans.ComponentwiseInjective := by
  intro X s t hst
  apply Subtype.ext
  apply Finsupp.ext
  intro x
  apply hinj (A.coefficient_mem s.val s.property x) (A.coefficient_mem t.val t.property x)
  exact congrArg (fun z : B.toEndofunctor.obj X => z.val x) hst

theorem WeightedEvaluation.preserves_kernel_bisim {M N : Type u}
    [AddCommMonoid M] [AddCommMonoid N]
    {A : WeightedFamily M} {B : WeightedFamily N} (e : WeightedEvaluation A B)
    {C D : Coalgebra A.toEndofunctor} {x : C.carrier} {y : D.carrier}
    (h : KernelBisim C D x y) :
    KernelBisim (e.toNatTrans.transform C) (e.toNatTrans.transform D) x y :=
  e.toNatTrans.preserves_kernel_bisim h

theorem WeightedEvaluation.kernel_bisim_iff {M N : Type u}
    [AddCommMonoid M] [AddCommMonoid N]
    {A : WeightedFamily M} {B : WeightedFamily N} (e : WeightedEvaluation A B)
    (hinj : Set.InjOn e.coefficientMap A.allowed)
    {C D : Coalgebra A.toEndofunctor} {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔
      KernelBisim (e.toNatTrans.transform C) (e.toNatTrans.transform D) x y :=
  e.toNatTrans.kernel_bisim_iff (e.toNatTrans_injective hinj)

theorem WeightedEvaluation.labelled_finiteChoice_kernel_bisim_iff {M N : Type u}
    [AddCommMonoid M] [AddCommMonoid N]
    {A : WeightedFamily M} {B : WeightedFamily N} (e : WeightedEvaluation A B)
    (hinj : Set.InjOn e.coefficientMap A.allowed) (Act : Type u)
    {C D : Coalgebra (A.toEndofunctor.finiteChoice.labelled Act)}
    {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔
      KernelBisim ((e.toNatTrans.finiteChoice.labelled Act).transform C)
        ((e.toNatTrans.finiteChoice.labelled Act).transform D) x y :=
  e.toNatTrans.labelled_finiteChoice_kernel_bisim_iff Act (e.toNatTrans_injective hinj)

/-- Universal-input characterization for an actual family of weighted
evaluations, conditional on a separating member of that family. -/
theorem weighted_family_kernel_bisim_iff {M N : Type u} {I : Type v}
    [AddCommMonoid M] [AddCommMonoid N]
    {A : WeightedFamily M} {B : WeightedFamily N}
    (evaluations : I → WeightedEvaluation A B) (i₀ : I)
    (hsep : Set.InjOn (evaluations i₀).coefficientMap A.allowed)
    {C D : Coalgebra A.toEndofunctor} {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔
      ∀ i, KernelBisim ((evaluations i).toNatTrans.transform C)
        ((evaluations i).toNatTrans.transform D) x y :=
  family_kernel_bisim_iff (fun i => (evaluations i).toNatTrans) i₀
    ((evaluations i₀).toNatTrans_injective hsep)

/-- An unconditional instance: all finitely supported weights are admissible.
This is a weighted transition system, not a probability subdistribution. -/
def WeightedFamily.unrestricted (M : Type u) [AddCommMonoid M] : WeightedFamily M where
  allowed := Set.univ
  admissible _ _ := True
  coefficient_mem _ _ _ := Set.mem_univ _
  pushforward_closed _ _ _ := trivial

def WeightedEvaluation.unrestricted {M N : Type u}
    [AddCommMonoid M] [AddCommMonoid N] (m : M →+ N) :
    WeightedEvaluation (WeightedFamily.unrestricted M) (WeightedFamily.unrestricted N) where
  coefficientMap := m
  admissible_map _ _ := trivial

end CountableQuantum
