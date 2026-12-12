import Mathlib.Data.Finset.Image

/-!
# Kernel bisimilarity and injective changes of transition weights

This file proves the coalgebraic part of the countable-effect argument.
It does not assert the existence of a separating density matrix or instantiate
the functors with matrix-valued distributions.  Those are separate obligations.
The finite-choice construction uses ordinary finite sets, not convex closure.
-/

namespace CountableQuantum

universe u v

/-- A small, explicit endofunctor on `Type u`. -/
structure Endofunctor where
  obj : Type u → Type u
  map : {X Y : Type u} → (X → Y) → obj X → obj Y
  map_id : ∀ {X : Type u} (t : obj X), map id t = t
  map_comp : ∀ {X Y Z : Type u} (f : X → Y) (g : Y → Z) (t : obj X),
    map (g ∘ f) t = map g (map f t)

/-- A natural transformation, with its naturality equation pointwise. -/
structure NatTrans (F G : Endofunctor.{u}) where
  app : (X : Type u) → F.obj X → G.obj X
  naturality : ∀ {X Y : Type u} (f : X → Y) (t : F.obj X),
    G.map f (app X t) = app Y (F.map f t)

def NatTrans.ComponentwiseInjective {F G : Endofunctor.{u}} (η : NatTrans F G) : Prop :=
  ∀ X : Type u, Function.Injective (η.app X)

structure Coalgebra (F : Endofunctor.{u}) where
  carrier : Type u
  next : carrier → F.obj carrier

def IsHom {F : Endofunctor.{u}} (C D : Coalgebra F)
    (f : C.carrier → D.carrier) : Prop :=
  ∀ x, D.next (f x) = F.map f (C.next x)

/-- Kernel bisimilarity is witnessed by a cospan of coalgebra morphisms. -/
def KernelBisim {F : Endofunctor.{u}} (C D : Coalgebra F)
    (x : C.carrier) (y : D.carrier) : Prop :=
  ∃ (Z : Coalgebra F) (f : C.carrier → Z.carrier) (g : D.carrier → Z.carrier),
    IsHom C Z f ∧ IsHom D Z g ∧ f x = g y

def NatTrans.transform {F G : Endofunctor.{u}} (η : NatTrans F G)
    (C : Coalgebra F) : Coalgebra G where
  carrier := C.carrier
  next x := η.app C.carrier (C.next x)

theorem NatTrans.preserves_hom {F G : Endofunctor.{u}} (η : NatTrans F G)
    {C D : Coalgebra F} {f : C.carrier → D.carrier} (hf : IsHom C D f) :
    IsHom (η.transform C) (η.transform D) f := by
  intro x
  change η.app D.carrier (D.next (f x)) = G.map f (η.app C.carrier (C.next x))
  rw [hf x]
  exact (η.naturality f (C.next x)).symm

theorem NatTrans.preserves_kernel_bisim {F G : Endofunctor.{u}}
    (η : NatTrans F G) {C D : Coalgebra F} {x : C.carrier} {y : D.carrier}
    (h : KernelBisim C D x y) : KernelBisim (η.transform C) (η.transform D) x y := by
  rcases h with ⟨Z, f, g, hf, hg, hxy⟩
  exact ⟨η.transform Z, f, g, η.preserves_hom hf, η.preserves_hom hg, hxy⟩

/-- A total extension of the inverse on the range.  The fallback is essential:
the common target of the transformed cospan need not lie in the image of `η`. -/
noncomputable def preimageOr {A B : Type u} (f : A → B) (fallback : A) (b : B) : A := by
  classical
  exact if h : ∃ a, f a = b then Classical.choose h else fallback

theorem preimageOr_of_eq {A B : Type u} {f : A → B}
    (hf : Function.Injective f) (fallback a : A) (b : B) (hab : f a = b) :
    preimageOr f fallback b = a := by
  classical
  have h : ∃ a', f a' = b := ⟨a, hab⟩
  unfold preimageOr
  rw [dif_pos h]
  apply hf
  exact (Classical.choose_spec h).trans hab.symm

/-- Componentwise injective natural transformations reflect kernel bisimilarity.
There is no finiteness assumption on either carrier or on the common target. -/
theorem NatTrans.reflects_kernel_bisim {F G : Endofunctor.{u}}
    (η : NatTrans F G) (hη : η.ComponentwiseInjective)
    {C D : Coalgebra F} {x₀ : C.carrier} {y₀ : D.carrier}
    (h : KernelBisim (η.transform C) (η.transform D) x₀ y₀) :
    KernelBisim C D x₀ y₀ := by
  classical
  rcases h with ⟨Z, f, g, hf, hg, hxy⟩
  let fallback : F.obj Z.carrier := F.map f (C.next x₀)
  let lifted : Coalgebra F := {
    carrier := Z.carrier
    next := fun z => preimageOr (η.app Z.carrier) fallback (Z.next z)
  }
  refine ⟨lifted, f, g, ?_, ?_, hxy⟩
  · intro x
    change preimageOr (η.app Z.carrier) fallback (Z.next (f x)) = F.map f (C.next x)
    apply preimageOr_of_eq (hη Z.carrier)
    calc
      η.app Z.carrier (F.map f (C.next x)) =
          G.map f (η.app C.carrier (C.next x)) := (η.naturality f (C.next x)).symm
      _ = Z.next (f x) := (hf x).symm
  · intro y
    change preimageOr (η.app Z.carrier) fallback (Z.next (g y)) = F.map g (D.next y)
    apply preimageOr_of_eq (hη Z.carrier)
    calc
      η.app Z.carrier (F.map g (D.next y)) =
          G.map g (η.app D.carrier (D.next y)) := (η.naturality g (D.next y)).symm
      _ = Z.next (g y) := (hg y).symm

theorem NatTrans.kernel_bisim_iff {F G : Endofunctor.{u}}
    (η : NatTrans F G) (hη : η.ComponentwiseInjective)
    {C D : Coalgebra F} {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔ KernelBisim (η.transform C) (η.transform D) x y :=
  ⟨η.preserves_kernel_bisim, η.reflects_kernel_bisim hη⟩

/-- A family of evaluations has the desired universal-input characterization
as soon as one member is componentwise injective.  In a quantum application,
the index type is the type of density matrices; that instance is not assumed here. -/
theorem family_kernel_bisim_iff {F G : Endofunctor.{u}} {I : Type v}
    (evaluations : I → NatTrans F G) (i₀ : I)
    (hsep : (evaluations i₀).ComponentwiseInjective)
    {C D : Coalgebra F} {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔
      ∀ i, KernelBisim ((evaluations i).transform C) ((evaluations i).transform D) x y := by
  constructor
  · intro h i
    exact (evaluations i).preserves_kernel_bisim h
  · intro h
    exact (evaluations i₀).reflects_kernel_bisim hsep (h i₀)

/-- Ordinary finite nondeterministic choice over the given transition functor. -/
noncomputable def Endofunctor.finiteChoice (F : Endofunctor.{u}) : Endofunctor.{u} where
  obj X := Finset (F.obj X)
  map f s := by classical exact s.image (F.map f)
  map_id := by
    intro X s
    classical
    have hmap : F.map (id : X → X) = id := funext (fun t => F.map_id t)
    rw [hmap]
    exact Finset.image_id
  map_comp := by
    intro X Y Z f g s
    classical
    rw [Finset.image_image]
    apply congrArg (fun k => s.image k)
    funext t
    exact F.map_comp f g t

noncomputable def NatTrans.finiteChoice {F G : Endofunctor.{u}}
    (η : NatTrans F G) : NatTrans F.finiteChoice G.finiteChoice where
  app X s := by classical exact s.image (η.app X)
  naturality := by
    intro X Y f s
    classical
    change (s.image (η.app X)).image (G.map f) =
      (s.image (F.map f)).image (η.app Y)
    rw [Finset.image_image, Finset.image_image]
    apply congrArg (fun k => s.image k)
    funext t
    exact η.naturality f t

theorem NatTrans.finiteChoice_injective {F G : Endofunctor.{u}}
    (η : NatTrans F G) (hη : η.ComponentwiseInjective) :
    η.finiteChoice.ComponentwiseInjective := by
  intro X s t hst
  classical
  change s.image (η.app X) = t.image (η.app X) at hst
  apply Finset.ext
  intro a
  constructor
  · intro ha
    have himg : η.app X a ∈ t.image (η.app X) := by
      rw [← hst]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp himg with ⟨b, hb, heq⟩
    have hba : b = a := hη X heq
    simpa only [hba] using hb
  · intro ha
    have himg : η.app X a ∈ s.image (η.app X) := by
      rw [hst]
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp himg with ⟨b, hb, heq⟩
    have hba : b = a := hη X heq
    simpa only [hba] using hb

/-- An arbitrary set of labels; no cardinality bound on labels is needed here. -/
def Endofunctor.labelled (F : Endofunctor.{u}) (Act : Type u) : Endofunctor.{u} where
  obj X := Act → F.obj X
  map f t a := F.map f (t a)
  map_id := by
    intro X t
    funext a
    exact F.map_id (t a)
  map_comp := by
    intro X Y Z f g t
    funext a
    exact F.map_comp f g (t a)

def NatTrans.labelled {F G : Endofunctor.{u}} (η : NatTrans F G)
    (Act : Type u) : NatTrans (F.labelled Act) (G.labelled Act) where
  app X t a := η.app X (t a)
  naturality := by
    intro X Y f t
    funext a
    exact η.naturality f (t a)

theorem NatTrans.labelled_injective {F G : Endofunctor.{u}}
    (η : NatTrans F G) (Act : Type u) (hη : η.ComponentwiseInjective) :
    (η.labelled Act).ComponentwiseInjective := by
  intro X s t hst
  funext a
  exact hη X (congrFun hst a)

/-- The complete generic finite-choice/labelled consequence.  An application to
quantum effects must still construct and prove injective its Born transformation. -/
theorem NatTrans.labelled_finiteChoice_kernel_bisim_iff
    {F G : Endofunctor.{u}} (η : NatTrans F G) (Act : Type u)
    (hη : η.ComponentwiseInjective)
    {C D : Coalgebra (F.finiteChoice.labelled Act)}
    {x : C.carrier} {y : D.carrier} :
    KernelBisim C D x y ↔
      KernelBisim ((η.finiteChoice.labelled Act).transform C)
        ((η.finiteChoice.labelled Act).transform D) x y := by
  exact (η.finiteChoice.labelled Act).kernel_bisim_iff
    (η.finiteChoice.labelled_injective Act (η.finiteChoice_injective hη))

end CountableQuantum
