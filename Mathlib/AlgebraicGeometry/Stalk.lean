/-
Copyright (c) 2024 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang, Fangming Li
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

/-!
# Stalks of a Scheme

## Main definitions and results

* `AlgebraicGeometry.Scheme.fromSpecStalk`: The canonical morphism `Spec 𝒪_{X, x} ⟶ X`.
* `AlgebraicGeometry.Scheme.range_fromSpecStalk`: The range of the map `Spec 𝒪_{X, x} ⟶ X` is
  exactly the `y`s that specialize to `x`.
* `AlgebraicGeometry.SpecToEquivOfLocalRing`:
  Given a local ring `R` and scheme `X`, morphisms `Spec R ⟶ X` corresponds to pairs
  `(x, f)` where `x : X` and `f : 𝒪_{X, x} ⟶ R` is a local ring homomorphism.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace IsLocalRing

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)

section fromSpecStalk

/--
A morphism from `Spec(O_x)` to `X`, which is defined with the help of an affine open
neighborhood `U` of `x`.

Use `Scheme.fromSpecStalk` and `Scheme.fromSpecStalk_def` instead.
-/
private noncomputable def IsAffineOpen.fromSpecStalk
    {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U) :
    Spec (X.presheaf.stalk x) ⟶ X :=
  Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec

/--
The morphism from `Spec(O_x)` to `X` given by `IsAffineOpen.fromSpec` does not depend on the affine
open neighborhood of `x` we choose.
-/
private theorem IsAffineOpen.fromSpecStalk_eq (x : X) (hxU : x ∈ U) (hxV : x ∈ V) :
    hU.fromSpecStalk hxU = hV.fromSpecStalk hxV := by
  obtain ⟨U', h₁, h₂, h₃⟩ := X.exists_isAffineOpen_and_mem_and_le (show x ∈ U ⊓ V from ⟨hxU, hxV⟩)
  transitivity fromSpecStalk h₁ h₂
  · delta fromSpecStalk
    rw [← hU.map_fromSpec h₁ (homOfLE <| h₃.trans inf_le_left).op, ← Spec.map_comp_assoc,
      TopCat.Presheaf.germ_res]
  · delta fromSpecStalk
    rw [← hV.map_fromSpec h₁ (homOfLE <| h₃.trans inf_le_right).op, ← Spec.map_comp_assoc,
      TopCat.Presheaf.germ_res]

/--
If `x` is a point of `X`, this is the canonical morphism from `Spec(O_x)` to `X`.
-/
@[no_expose]
noncomputable def Scheme.fromSpecStalk (X : Scheme) (x : X) :
    Spec (X.presheaf.stalk x) ⟶ X :=
  (isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x))).fromSpecStalk
    (X.affineCover.covers x)

@[simps over] noncomputable
instance (X : Scheme.{u}) (x : X) : (Spec (X.presheaf.stalk x)).Over X := ⟨X.fromSpecStalk x⟩

noncomputable
instance (X : Scheme.{u}) (x : X) : (Spec (X.presheaf.stalk x)).CanonicallyOver X where

theorem Scheme.fromSpecStalk_def {x : X} (hxU : x ∈ U) :
    X.fromSpecStalk x = Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec :=
  IsAffineOpen.fromSpecStalk_eq ..

private lemma IsAffineOpen.fromSpecStalk_isPreimmersion {X : Scheme.{u}} {U : Opens X}
    (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) : IsPreimmersion (hU.fromSpecStalk hx) := by
  dsimp [IsAffineOpen.fromSpecStalk]
  have : IsPreimmersion (Spec.map (X.presheaf.germ U x hx)) :=
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    haveI := hU.isLocalization_stalk ⟨x, hx⟩
    IsPreimmersion.of_isLocalization (R := Γ(X, U)) (S := X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  apply IsPreimmersion.comp

instance {X : Scheme.{u}} (x : X) : IsPreimmersion (X.fromSpecStalk x) :=
  IsAffineOpen.fromSpecStalk_isPreimmersion _ _ _

set_option backward.isDefEq.respectTransparency.types false in
private lemma IsAffineOpen.fromSpecStalk_closedPoint {U : Opens X} (hU : IsAffineOpen U)
    {x : X} (hxU : x ∈ U) :
    hU.fromSpecStalk hxU ⊥ = x := by
  rw [IsAffineOpen.fromSpecStalk, Scheme.Hom.comp_apply]
  rw [← hU.primeIdealOf_eq_map_closedPoint ⟨x, hxU⟩, hU.fromSpec_primeIdealOf ⟨x, hxU⟩]

namespace Scheme

@[simp]
lemma fromSpecStalk_closedPoint {x : X} :
    X.fromSpecStalk x ⊥ = x :=
  IsAffineOpen.fromSpecStalk_closedPoint _ _

lemma fromSpecStalk_app {x : X} (hxU : x ∈ U) :
    (X.fromSpecStalk x).app U =
      X.presheaf.germ U x hxU ≫
        (ΓSpecIso (X.presheaf.stalk x)).inv ≫
          (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE le_top).op := by
  obtain ⟨V, hV, hxV, hVU⟩ := X.exists_isAffineOpen_and_mem_and_le hxU
  rw [X.fromSpecStalk_def hV hxV, Scheme.Hom.comp_app,
    hV.fromSpec_app_of_le _ hVU, ← X.presheaf.germ_res (homOfLE hVU) x hxV]
  simp [Scheme.Hom.appTop_eq_appLE, ← Spec.map_comp]

lemma fromSpecStalk_appLE {x : X} (hxU : x ∈ U) (V e) :
    (X.fromSpecStalk x).appLE U V e =
      X.presheaf.germ U x hxU ≫
        (ΓSpecIso (X.presheaf.stalk x)).inv ≫
          (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE le_top).op := by
  rw [Scheme.Hom.appLE, fromSpecStalk_app hxU]
  simp

lemma fromSpecStalk_appTop {x : X} :
    (X.fromSpecStalk x).appTop =
      X.presheaf.germ ⊤ x trivial ≫
        (ΓSpecIso (X.presheaf.stalk x)).inv ≫
          (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE le_top).op :=
  fromSpecStalk_appLE ..

@[reassoc (attr := simp)]
lemma SpecMap_stalkSpecializes_fromSpecStalk {x y : X} (h : x ⤳ y) :
    Spec.map (X.presheaf.stalkSpecializes h) ≫ X.fromSpecStalk y = X.fromSpecStalk x := by
  obtain ⟨U, hU, hyU⟩ := X.exists_isAffineOpen_and_mem y
  have hxU : x ∈ U := h.mem_open U.isOpen hyU
  rw [X.fromSpecStalk_def hU hyU, X.fromSpecStalk_def hU hxU, ← Category.assoc, ← Spec.map_comp,
    TopCat.Presheaf.germ_stalkSpecializes]

instance {x y : X} (h : x ⤳ y) : (Spec.map (X.presheaf.stalkSpecializes h)).IsOver X where

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)]
lemma SpecMap_stalkMap_fromSpecStalk {x} :
    Spec.map (f.stalkMap x) ≫ Y.fromSpecStalk _ = X.fromSpecStalk x ≫ f := by
  obtain ⟨U, hU, hxU⟩ := Y.exists_isAffineOpen_and_mem (f x)
  obtain ⟨V, hV, hxV, hVU⟩ := X.exists_isAffineOpen_and_mem_and_le (show x ∈ f ⁻¹ᵁ U from hxU)
  rw [Y.fromSpecStalk_def hU hxU, X.fromSpecStalk_def hV hxV,
    ← Spec.map_comp_assoc, Scheme.Hom.germ_stalkMap f _ x hxU,
    Spec.map_comp_assoc, ← X.presheaf.germ_res (homOfLE hVU) x hxV,
    Spec.map_comp_assoc, Category.assoc, ← Spec.map_comp_assoc (f.app _),
      Hom.app_eq_appLE, Hom.appLE_map, IsAffineOpen.SpecMap_appLE_fromSpec]

instance [X.Over Y] {x} : Spec.map ((X ↘ Y).stalkMap x) |>.IsOver Y where

@[stacks 01J7]
lemma range_fromSpecStalk {x : X} :
    Set.range (X.fromSpecStalk x) = { y | y ⤳ x } := by
  ext y
  constructor
  · rintro ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map (X.fromSpecStalk x).continuous).trans
      (specializes_of_eq fromSpecStalk_closedPoint)
  · rintro (hy : y ⤳ x)
    have := fromSpecStalk_closedPoint (x := y)
    rw [← SpecMap_stalkSpecializes_fromSpecStalk hy] at this
    exact ⟨_, this⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map `Spec 𝒪_{X, x} ⟶ U` given `x ∈ U ⊆ X`. -/
noncomputable
def Opens.fromSpecStalkOfMem {X : Scheme.{u}} (U : X.Opens) (x : X) (hxU : x ∈ U) :
    Spec (X.presheaf.stalk x) ⟶ U :=
  Spec.map (inv (U.ι.stalkMap ⟨x, hxU⟩)) ≫ U.toScheme.fromSpecStalk ⟨x, hxU⟩

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)]
lemma Opens.fromSpecStalkOfMem_ι {X : Scheme.{u}} (U : X.Opens) (x : X) (hxU : x ∈ U) :
    U.fromSpecStalkOfMem x hxU ≫ U.ι = X.fromSpecStalk x := by
  simp only [Opens.fromSpecStalkOfMem, Spec.map_inv, Category.assoc, IsIso.inv_comp_eq]
  exact (Scheme.SpecMap_stalkMap_fromSpecStalk U.ι (x := ⟨x, hxU⟩)).symm

instance {X : Scheme.{u}} (U : X.Opens) (x : X) (hxU : x ∈ U) :
    (U.fromSpecStalkOfMem x hxU).IsOver X where

@[reassoc]
lemma fromSpecStalk_toSpecΓ (X : Scheme.{u}) (x : X) :
    X.fromSpecStalk x ≫ X.toSpecΓ = Spec.map (X.presheaf.germ ⊤ x trivial) := by
  rw [Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    Scheme.fromSpecStalk_appTop]
  simp

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma Opens.fromSpecStalkOfMem_toSpecΓ {X : Scheme.{u}} (U : X.Opens) (x : X) (hxU : x ∈ U) :
    U.fromSpecStalkOfMem x hxU ≫ U.toSpecΓ = Spec.map (X.presheaf.germ U x hxU) := by
  rw [fromSpecStalkOfMem, Opens.toSpecΓ, Category.assoc, fromSpecStalk_toSpecΓ_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  rw [IsIso.comp_inv_eq, Iso.inv_comp_eq]
  erw [Hom.germ_stalkMap U.ι U ⟨x, hxU⟩]
  rw [Opens.ι_app, Opens.topIso_hom, ← Functor.map_comp_assoc]
  exact (U.toScheme.presheaf.germ_res (homOfLE le_top) ⟨x, hxU⟩ (U := U.ι ⁻¹ᵁ U) hxU).symm

end Scheme

section Spec

variable (R : CommRingCat) (x)

set_option backward.isDefEq.respectTransparency.types false in
lemma Spec.fromSpecStalk_eq :
    (Spec R).fromSpecStalk x =
      Spec.map ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial) := by
  rw [Scheme.fromSpecStalk_def (isAffineOpen_top (Spec R)) (x := x) trivial,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

-- This is not a simp lemma to respect the abstraction boundaries
/-- A variant of `Spec.fromSpecStalk_eq` that breaks abstraction boundaries. -/
lemma Spec.fromSpecStalk_eq' : (Spec R).fromSpecStalk x = Spec.map (StructureSheaf.toStalk R _) :=
  Spec.fromSpecStalk_eq _ _

end Spec

end fromSpecStalk

variable (R : CommRingCat.{u}) [IsLocalRing R]

section stalkClosedPointIso

/-- For a local ring `(R, 𝔪)`,
this is the isomorphism between the stalk of `Spec R` at `𝔪` and `R`. -/
noncomputable
def stalkClosedPointIso :
    (Spec R).presheaf.stalk ⊥ ≅ R :=
  Spec.stalkIso _ _ ≪≫ (IsLocalization.atUnits R
      (closedPoint R).asIdeal.primeCompl fun _ ↦ not_not.mp).toRingEquiv.toCommRingCatIso.symm

/-- A version of `stalkClosedPointIso_inv` that breaks the abstraction barrier. -/
lemma stalkClosedPointIso_inv' :
    (stalkClosedPointIso R).inv = StructureSheaf.toStalk R _ := by
  ext x
  exact (StructureSheaf.stalkIso R _).commutes _

lemma stalkClosedPointIso_inv {R : CommRingCat} [IsLocalRing R] :
    (stalkClosedPointIso R).inv = (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ ⊥ trivial :=
  stalkClosedPointIso_inv' R

set_option backward.isDefEq.respectTransparency.types false in
lemma ΓSpecIso_hom_stalkClosedPointIso_inv :
    (Scheme.ΓSpecIso R).hom ≫ (stalkClosedPointIso R).inv =
      (Spec R).presheaf.germ ⊤ ⊥ trivial := by
  rw [stalkClosedPointIso_inv, ← Iso.eq_inv_comp]

@[reassoc (attr := simp)]
lemma germ_stalkClosedPointIso_hom (U : (Spec R).Opens) (hU : ⊥ ∈ U) :
    (Spec R).presheaf.germ U ⊥ hU ≫ (stalkClosedPointIso R).hom =
      (Spec R).presheaf.map (eqToHom (eq_top_iff.mpr fun _ _ ↦
      (IsLocalRing.specializes_closedPoint _).mem_open U.isOpen hU).symm).op ≫
      (Scheme.ΓSpecIso R).hom := by
  obtain rfl : U = ⊤ := eq_top_iff.mpr fun x _ ↦
    (IsLocalRing.specializes_closedPoint _).mem_open U.isOpen hU
  rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp

@[reassoc]
lemma germ_top_stalkClosedPointIso_hom :
    (Spec R).presheaf.germ ⊤ ⊥ (by simp) ≫ (stalkClosedPointIso R).hom =
      (Scheme.ΓSpecIso R).hom := by
  simp

set_option backward.isDefEq.respectTransparency false in
lemma Spec_stalkClosedPointIso :
    Spec.map (stalkClosedPointIso R).inv = (Spec R).fromSpecStalk ⊥ := by
  rw [stalkClosedPointIso_inv, Spec.fromSpecStalk_eq]

end stalkClosedPointIso

section stalkClosedPointTo

variable {R} (f : Spec R ⟶ X)

namespace Scheme

/--
Given a local ring `(R, 𝔪)` and a morphism `f : Spec R ⟶ X`,
they induce a (local) ring homomorphism `φ : 𝒪_{X, f 𝔪} ⟶ R`.

This is inverse to `φ ↦ Spec.map φ ≫ X.fromSpecStalk (f 𝔪)`. See `SpecToEquivOfLocalRing`.
-/
noncomputable
def stalkClosedPointTo :
    X.presheaf.stalk (f ⊥) ⟶ R :=
  f.stalkMap ⊥ ≫ (stalkClosedPointIso R).hom


instance isLocalHom_stalkClosedPointTo :
    IsLocalHom (stalkClosedPointTo f).hom :=
  inferInstanceAs <| IsLocalHom (f.stalkMap ⊥ ≫ (stalkClosedPointIso R).hom).hom


/--
Copy of `isLocalHom_stalkClosedPointTo` which unbundles the comm ring.

Useful for use in combination with `CommRingCat.of K` for a field `K`.
-/
instance isLocalHom_stalkClosedPointTo' {R : Type u} [CommRing R] [IsLocalRing R]
    (f : Spec ↧R ⟶ X) :
    IsLocalHom (stalkClosedPointTo f).hom :=
  isLocalHom_stalkClosedPointTo f

@[simp]
lemma stalkMap_stalkClosedPointIso_hom :
    f.stalkMap ⊥ ≫ (stalkClosedPointIso R).hom = stalkClosedPointTo f := rfl

lemma preimage_eq_top_of_closedPoint_mem
    {U : Opens X} (hU : f ⊥ ∈ U) : f ⁻¹ᵁ U = ⊤ :=
  IsLocalRing.closed_point_mem_iff.mp hU

set_option backward.isDefEq.respectTransparency.types false in
lemma stalkClosedPointTo_comp (g : X ⟶ Y) :
    stalkClosedPointTo (f ≫ g) = g.stalkMap (f ⊥) ≫ stalkClosedPointTo f := by
  rw [stalkClosedPointTo, Scheme.Hom.stalkMap_comp]
  exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma germ_stalkClosedPointTo_Spec {R S : CommRingCat} [IsLocalRing S] (φ : R ⟶ S) :
    (Spec R).presheaf.germ ⊤ _ trivial ≫ stalkClosedPointTo (Spec.map φ) =
      (ΓSpecIso R).hom ≫ φ := by
  rw [stalkClosedPointTo, Scheme.Hom.germ_stalkMap_assoc, ← Iso.inv_comp_eq]
  refine (ΓSpecIso_inv_naturality_assoc ..).symm.trans ?_
  simp [germ_stalkClosedPointIso_hom]

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc]
lemma germ_stalkClosedPointTo (U : Opens X) (hU : f ⊥ ∈ U) :
    X.presheaf.germ U _ hU ≫ stalkClosedPointTo f = f.app U ≫
      ((Spec R).presheaf.mapIso (eqToIso (preimage_eq_top_of_closedPoint_mem f hU).symm).op ≪≫
        ΓSpecIso R).hom := by
  rw [stalkClosedPointTo, Scheme.Hom.germ_stalkMap_assoc, Iso.trans_hom]
  congr 1
  rw [← Iso.eq_comp_inv, Category.assoc, ΓSpecIso_hom_stalkClosedPointIso_inv]
  simp only [Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    TopCat.Presheaf.germ_res]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma germ_stalkClosedPointTo_Spec_fromSpecStalk
    {x : X} (f : X.presheaf.stalk x ⟶ R) [IsLocalHom f.hom] (U : Opens X) (hU) :
    X.presheaf.germ U _ hU ≫ stalkClosedPointTo (Spec.map f ≫ X.fromSpecStalk x) =
      X.presheaf.germ U x (by simpa using hU) ≫ f := by
  have : x ∈ U := by simpa using hU
  simp [- Hom.coe_comp, germ_stalkClosedPointTo, fromSpecStalk_appLE, this]

lemma stalkClosedPointTo_fromSpecStalk (x : X) :
    stalkClosedPointTo (X.fromSpecStalk x) =
      (X.presheaf.stalkCongr (by rw [fromSpecStalk_closedPoint]; rfl)).hom := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hxU ↦ ?_
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.germ_stalkSpecializes]
  have : X.fromSpecStalk x = Spec.map (𝟙 (X.presheaf.stalk x)) ≫ X.fromSpecStalk x := by simp
  convert germ_stalkClosedPointTo_Spec_fromSpecStalk (𝟙 (X.presheaf.stalk x)) U (by simpa using hxU)

@[reassoc]
lemma Spec_stalkClosedPointTo_fromSpecStalk :
    Spec.map (stalkClosedPointTo f) ≫ X.fromSpecStalk _ = f := by
  obtain ⟨U, hU, hxU⟩ := X.exists_isAffineOpen_and_mem (f ⊥)
  have := IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top _)
    (preimage_eq_top_of_closedPoint_mem f hxU).ge
  rw [IsAffineOpen.fromSpec_top, Iso.eq_inv_comp, isoSpec_Spec_hom] at this
  rw [Scheme.fromSpecStalk_def hU hxU, ← Spec.map_comp_assoc, germ_stalkClosedPointTo]
  simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Category.assoc,
    Hom.app_eq_appLE, Hom.appLE_map_assoc, Spec.map_comp_assoc]

attribute [simp, refl] Inseparable.refl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma stalkMap_fromSpecStalk (X : Scheme) {x : X} :
    (X.fromSpecStalk x).stalkMap ⊥ =
    (X.presheaf.stalkCongr (by simp)).hom ≫ (stalkClosedPointIso _).inv := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U h ↦ ?_
  simp only [Hom.germ_stalkMap, show x ∈ U by simpa using h, fromSpecStalk_app,
    ΓSpecIso_inv_naturality_assoc, Category.assoc, TopCat.Presheaf.germ_res',
    TopCat.Presheaf.stalkCongr_hom, stalkClosedPointIso_inv, ← Hom.comp_appTop_assoc,
    ← Spec.map_comp, TopCat.Presheaf.germ_stalkSpecializes]

set_option backward.isDefEq.respectTransparency.types false in
@[simp, reassoc]
theorem stalkClosedPointTo_SpecMap
    {R S : CommRingCat} (f : R ⟶ S) [IsLocalHom f.hom] [IsLocalRing R] [IsLocalRing S] :
    Scheme.stalkClosedPointTo (Spec.map f) =
      ((Spec _).presheaf.stalkCongr (.of_eq (Spec.map_bot f))).hom ≫
      (stalkClosedPointIso R).hom ≫ f := by
  rw [← Iso.inv_comp_eq, ← cancel_epi (stalkClosedPointIso _).inv]
  simp [-Iso.cancel_iso_hom_left, stalkClosedPointIso_inv, Scheme.germ_stalkClosedPointTo_Spec]

lemma stalkMap_specMap_of_isLocalHom
    {R S : CommRingCat} [IsLocalRing R] [IsLocalRing S] (f : R ⟶ S) [IsLocalHom f.hom] :
    (Spec.map f).stalkMap ⊥ =
      ((Spec R).presheaf.stalkCongr (by simp) ≪≫ stalkClosedPointIso R).hom ≫
      f ≫ (stalkClosedPointIso S).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  simp

end Scheme

end stalkClosedPointTo

variable {R}

set_option backward.isDefEq.respectTransparency false in
/--
Given a local ring `R` and point `x` on a scheme `X`,
morphisms `Spec R ⟶ X` sending the closed pont to `x`
corresponds bijectively to local ring homomorphisms `f : 𝒪_{X, x} ⟶ R`.
-/
@[simps apply_coe symm_apply_coe]
noncomputable
def stalkToEquivSpecTo (R : CommRingCat) {X : Scheme} [IsLocalRing R] (x : X) :
    { f : X.presheaf.stalk x ⟶ R // IsLocalHom f.hom } ≃
      { f : Spec R ⟶ X // f ⊥ = x } where
  toFun f := ⟨Spec.map f.val ≫ X.fromSpecStalk x, by have := f.prop; simp⟩
  invFun f := ⟨(X.presheaf.stalkCongr (.of_eq f.prop)).inv ≫
    Scheme.stalkClosedPointTo f.val, inferInstance⟩
  left_inv
  | ⟨f, hf⟩ => by
    ext1
    simp [Scheme.stalkClosedPointTo_comp]
  right_inv f := by ext1; simp [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

theorem Scheme.Hom.ext_of_isLocalRing {R : CommRingCat} {X : Scheme} [IsLocalRing R]
    (f₁ f₂ : Spec R ⟶ X) (e : f₁ ⊥ = f₂ ⊥)
    (h : Scheme.stalkClosedPointTo f₁ =
      (X.presheaf.stalkCongr (by simp [e])).hom ≫ Scheme.stalkClosedPointTo f₂) : f₁ = f₂ := by
  refine congr_arg Subtype.val
    ((stalkToEquivSpecTo R (f₂ ⊥)).symm.injective (a₁ := ⟨f₁, e⟩) (a₂ := ⟨f₂, rfl⟩) ?_)
  ext1
  simp [h]

omit [IsLocalRing R] in
/-- useful lemma for applications of `SpecToEquivOfLocalRing` -/
lemma SpecToEquivOfLocalRing_eq_iff
    {f₁ f₂ : Σ x, { f : X.presheaf.stalk x ⟶ R // IsLocalHom f.hom }} :
    f₁ = f₂ ↔ ∃ h₁ : f₁.1 = f₂.1, f₁.2.val =
      (X.presheaf.stalkCongr (by rw [h₁]; rfl)).hom ≫ f₂.2.val := by
  constructor
  · rintro rfl; simp
  · obtain ⟨x₁, ⟨f₁, h₁⟩⟩ := f₁
    obtain ⟨x₂, ⟨f₂, h₂⟩⟩ := f₂
    rintro ⟨rfl : x₁ = x₂, e : f₁ = _⟩
    simp [e]

variable (X R)

set_option backward.isDefEq.respectTransparency.types false in
/--
Given a local ring `R` and scheme `X`, morphisms `Spec R ⟶ X` corresponds to pairs
`(x, f)` where `x : X` and `f : 𝒪_{X, x} ⟶ R` is a local ring homomorphism.
-/
@[simps]
noncomputable
def SpecToEquivOfLocalRing :
    (Spec R ⟶ X) ≃ Σ x, { f : X.presheaf.stalk x ⟶ R // IsLocalHom f.hom } where
  toFun f := ⟨f ⊥, Scheme.stalkClosedPointTo f, inferInstance⟩
  invFun xf := Spec.map xf.2.val ≫ X.fromSpecStalk xf.1
  left_inv := Scheme.Spec_stalkClosedPointTo_fromSpecStalk
  right_inv xf := by
    obtain ⟨x, ⟨f, hf⟩⟩ := xf
    symm
    refine SpecToEquivOfLocalRing_eq_iff.mpr ⟨?_, ?_⟩
    · simp
    · refine TopCat.Presheaf.stalk_hom_ext _ fun U hxU ↦ ?_
      simp only [Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk,
        TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.germ_stalkSpecializes_assoc]

end AlgebraicGeometry
