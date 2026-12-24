/-
Copyright (c) 2024 Geno Racklin Asher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geno Racklin Asher
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Noetherian and Locally Noetherian Schemes

We introduce the concept of (locally) Noetherian schemes,
giving definitions, equivalent conditions, and basic properties.

## Main definitions

* `AlgebraicGeometry.IsLocallyNoetherian`: A scheme is locally Noetherian
  if the components of the structure sheaf at each affine open are Noetherian rings.

## Main results

* `AlgebraicGeometry.isLocallyNoetherian_iff_of_affine_openCover`: A scheme is locally Noetherian
  if and only if it is covered by affine opens whose sections are Noetherian rings.
* `AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace`: A locally Noetherian scheme is
  quasi-separated.

## References

* [Stacks: Noetherian Schemes](https://stacks.math.columbia.edu/tag/01OU)
* {cite "har77"}[R. Hartshorne, _Algebraic Geometry_]
-/

public section

universe u v

open Opposite AlgebraicGeometry Localization IsLocalization TopologicalSpace CategoryTheory

namespace AlgebraicGeometry

/-- A scheme `X` is locally Noetherian if `𝒪ₓ(U)` is Noetherian for all affine `U`. -/
class IsLocallyNoetherian (X : Scheme) : Prop where
  isNoetherianRing_obj : ∀ (U : X.Opens), IsAffineOpen U →
    IsNoetherianRing Γ(X, U) := by infer_instance

alias IsAffineOpen.isNoetherianRing := IsLocallyNoetherian.isNoetherianRing_obj
section localizationProps

variable {R : Type u} [CommRing R] (S : Finset R) (hS : Ideal.span (α := R) S = ⊤)
  (hN : ∀ s : S, IsNoetherianRing (Away (M := R) s))

include hS hN in
/-- Let `R` be a ring, and `f i` a finite collection of elements of `R` generating the unit ideal.
If the localization of `R` at each `f i` is Noetherian, so is `R`.

We follow the proof given in {cite "har77"}[Hartshorne 1977], Proposition II.3.2 -/
theorem isNoetherianRing_of_away : IsNoetherianRing R := by
  apply monotone_stabilizes_iff_noetherian.mp
  intro I
  let floc s := algebraMap R (Away (M := R) s)
  let suitableN s :=
    { n : ℕ | ∀ m : ℕ, n ≤ m → (Ideal.map (floc s) (I n)) = (Ideal.map (floc s) (I m)) }
  let minN s := sInf (suitableN s)
  have hSuit : ∀ s : S, minN s ∈ suitableN s := by
    intro s
    apply Nat.sInf_mem
    let f : ℕ →o Ideal (Away (M := R) s) :=
      ⟨fun n ↦ Ideal.map (floc s) (I n), fun _ _ h ↦ Ideal.map_mono (I.monotone h)⟩
    exact monotone_stabilizes_iff_noetherian.mpr (hN s) f
  let N := Finset.sup S minN
  use N
  have hN : ∀ s : S, minN s ≤ N := fun s => Finset.le_sup s.prop
  intro n hn
  rw [IsLocalization.ideal_eq_iInf_under_map_away hS (I N),
      IsLocalization.ideal_eq_iInf_under_map_away hS (I n),
      iInf_subtype', iInf_subtype']
  apply iInf_congr
  intro s
  congr 1
  rw [← hSuit s N (hN s)]
  exact hSuit s n <| Nat.le_trans (hN s) hn

end localizationProps

variable {X : Scheme}

/-- If a scheme `X` has a cover by affine opens whose sections are Noetherian rings,
then `X` is locally Noetherian. -/
theorem isLocallyNoetherian_of_affine_cover {ι} {S : ι → X.Opens} (hS : ∀ i, IsAffineOpen (S i))
    (hS_cover : IsOpenCover S)
    (hS' : ∀ i, IsNoetherianRing Γ(X, S i)) : IsLocallyNoetherian X := by
  refine ⟨fun U hU => ?_⟩
  induction U, hU using of_affine_open_cover S hS_cover hS with
  | basicOpen U hU f hN =>
    have := hU.isLocalization_basicOpen f
    exact IsLocalization.isNoetherianRing (.powers f) Γ(X, X.basicOpen f) hN
  | openCover U hU s _ hN =>
    apply isNoetherianRing_of_away s ‹_›
    intro ⟨f, hf⟩
    have : IsNoetherianRing Γ(X, X.basicOpen f) := hN f hf
    have := hU.isLocalization_basicOpen f
    have hEq := IsLocalization.algEquiv (.powers f) (Localization.Away f) Γ(X, X.basicOpen f)
    exact isNoetherianRing_of_ringEquiv Γ(X, X.basicOpen f) hEq.symm.toRingEquiv
  | hPU => exact hS' _

/-- A scheme is locally Noetherian if and only if it is covered by affine opens whose sections
are Noetherian rings.

See {cite "har77"}[Hartshorne 1977], Proposition II.3.2. -/
theorem isLocallyNoetherian_iff_of_iSup_eq_top {ι} {S : ι → X.Opens} (hS : ∀ i, IsAffineOpen (S i))
    (hS_cover : IsOpenCover S) :
    IsLocallyNoetherian X ↔ ∀ i, IsNoetherianRing Γ(X, S i) :=
  ⟨fun _ i ↦ IsLocallyNoetherian.isNoetherianRing_obj (S i) (hS i),
   isLocallyNoetherian_of_affine_cover hS hS_cover⟩

/-- A version of `isLocallyNoetherian_iff_of_iSup_eq_top` using `Scheme.OpenCover`. -/
theorem isLocallyNoetherian_iff_of_affine_openCover (𝒰 : X.OpenCover)
    [∀ i, IsAffine (𝒰.X i)] :
    IsLocallyNoetherian X ↔ ∀ (i : 𝒰.I₀), IsNoetherianRing Γ(𝒰.X i, ⊤) := by
  constructor
  · intro h i
    have := (isAffineOpen_opensRange (𝒰.f i)).isNoetherianRing
    refine isNoetherianRing_of_ringEquiv (R := Γ(X, (𝒰.f i).opensRange)) ?_
    exact (IsOpenImmersion.ΓIsoTop (𝒰.f i)).symm.commRingCatIsoToRingEquiv
  · intro hCNoeth
    exact isLocallyNoetherian_of_affine_cover (fun _ ↦ isAffineOpen_opensRange _)
      𝒰.isOpenCover_opensRange fun i ↦ isNoetherianRing_of_ringEquiv _
      (IsOpenImmersion.ΓIsoTop (𝒰.f i)).commRingCatIsoToRingEquiv

-- Also see `LocallyOfFiniteType.isLocallyNoetherian`.
lemma isLocallyNoetherian_of_isOpenImmersion {Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    [IsLocallyNoetherian Y] : IsLocallyNoetherian X where
  isNoetherianRing_obj U hU :=
    have : IsNoetherianRing ↑Γ(Y, f ''ᵁ U) :=
      (hU.image_of_isOpenImmersion f).isNoetherianRing
    isNoetherianRing_of_surjective _ _ _ (f.appIso U).commRingCatIsoToRingEquiv.surjective

instance {U : X.Opens} [IsLocallyNoetherian X] : IsLocallyNoetherian U :=
  isLocallyNoetherian_of_isOpenImmersion U.ι

instance {U : X.OpenCover} (i) [IsLocallyNoetherian X] : IsLocallyNoetherian (U.X i) :=
  isLocallyNoetherian_of_isOpenImmersion (U.f i)

set_option backward.isDefEq.respectTransparency.types false in
/-- If `𝒰` is an open cover of a scheme `X`, then `X` is locally Noetherian if and only if
`𝒰.X i` are all locally Noetherian. -/
theorem isLocallyNoetherian_iff_openCover (𝒰 : X.OpenCover) :
    IsLocallyNoetherian X ↔ ∀ i, IsLocallyNoetherian (𝒰.X i) := by
  refine ⟨fun _ ↦ inferInstance, ?_⟩
  rw [isLocallyNoetherian_iff_of_affine_openCover (𝒰 := 𝒰.affineRefinement.openCover)]
  intro h i
  exact @isNoetherianRing_of_ringEquiv _ _ _ _
    (IsOpenImmersion.ΓIsoTop (PreZeroHypercover.f _ i.2)).symm.commRingCatIsoToRingEquiv
    (isAffineOpen_opensRange _).isNoetherianRing

/-- If `R` is a Noetherian ring, `Spec R` is a Noetherian topological space. -/
instance {R : CommRingCat} [IsNoetherianRing R] :
    NoetherianSpace (Spec R) := by
  convert! PrimeSpectrum.instNoetherianSpace (R := R)

lemma noetherianSpace_of_isAffine [IsAffine X] [IsNoetherianRing Γ(X, ⊤)] :
    NoetherianSpace X :=
  (noetherianSpace_iff_of_homeomorph X.isoSpec.inv.homeomorph).mp inferInstance

lemma noetherianSpace_of_isAffineOpen (U : X.Opens) (hU : IsAffineOpen U)
    [IsNoetherianRing Γ(X, U)] :
    NoetherianSpace U := by
  have : IsNoetherianRing Γ(U, ⊤) := isNoetherianRing_of_ringEquiv _
    (Scheme.restrictFunctorΓ.app (op U)).symm.commRingCatIsoToRingEquiv
  exact @noetherianSpace_of_isAffine _ hU _

/-- Also see `noetherianSpace_of_isAffineOpen` which only requires the sections of `U` to be
noetherian. -/
lemma IsAffineOpen.noetherianSpace [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U) :
    NoetherianSpace U := by
  have := hU.isNoetherianRing
  exact noetherianSpace_of_isAffineOpen U hU

instance {R : CommRingCat} [IsNoetherianRing R] : IsLocallyNoetherian (Spec R) :=
  (isLocallyNoetherian_iff_of_affine_openCover (Scheme.coverOfIsIso.{0} (𝟙 _))).mpr
    fun _ ↦ isNoetherianRing_of_ringEquiv R (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv

@[simp]
theorem isLocallyNoetherian_Spec {R : CommRingCat} :
    IsLocallyNoetherian (Spec R) ↔ IsNoetherianRing R where
  mp _ :=
    have := IsLocallyNoetherian.isNoetherianRing_obj _ (isAffineOpen_top (Spec R))
    isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  mpr _ := inferInstance

lemma QuasiCompact.of_isInducing {Z : Scheme} [IsLocallyNoetherian X]
    {f : Z ⟶ X} (hf : Topology.IsInducing f) : QuasiCompact f := by
  apply quasiCompact_iff_forall_isAffineOpen.mpr
  intro U hU
  rw [Scheme.Hom.coe_preimage, ← Set.preimage_inter_range]
  apply hf.isCompact_preimage'
  · exact (noetherianSpace_set_iff _).mp hU.noetherianSpace _ (by simp)
  · exact Set.inter_subset_right

/-- Any open immersion `Z ⟶ X` with `X` locally Noetherian is quasi-compact. -/
@[stacks 01OX]
instance (priority := 100) {Z : Scheme} [IsLocallyNoetherian X]
    {f : Z ⟶ X} [IsOpenImmersion f] : QuasiCompact f := .of_isInducing f.isOpenEmbedding.isInducing

set_option backward.isDefEq.respectTransparency.types false in
/-- A locally Noetherian scheme is quasi-separated. -/
@[stacks 01OY]
instance (priority := 100) IsLocallyNoetherian.quasiSeparatedSpace [IsLocallyNoetherian X] :
    QuasiSeparatedSpace X := by
  apply quasiSeparatedSpace_iff_forall_affineOpens.mpr
  intro U hU V hV
  have hInd := hU.fromSpec.isOpenEmbedding.isInducing
  apply (hInd.isCompact_preimage_iff ?_).mp
  · rw [← Set.preimage_inter_range, IsAffineOpen.range_fromSpec, Set.inter_comm]
    apply hInd.isCompact_preimage'
    · exact (noetherianSpace_set_iff _).mp hU.noetherianSpace _ (by simp)
    · rw [IsAffineOpen.range_fromSpec]
      exact Set.inter_subset_left
  · rw [IsAffineOpen.range_fromSpec]
    exact Set.inter_subset_left

set_option backward.isDefEq.respectTransparency false in
theorem LocallyOfFiniteType.isLocallyNoetherian
    {X Y : Scheme} (f : X ⟶ Y) [LocallyOfFiniteType f]
    [IsLocallyNoetherian Y] : IsLocallyNoetherian X := by
  change id (IsLocallyNoetherian X) -- avoid wlog hypotheses confusing the instance synthesizer
  wlog hY : ∃ R, Y = Spec R
  · exact (isLocallyNoetherian_iff_openCover (Y.affineCover.pullback₁ f)).mpr fun i ↦
      this (Limits.pullback.snd f (Y.affineCover.f i)) ⟨_, rfl⟩
  wlog hX : ∃ S, X = Spec S
  · exact (isLocallyNoetherian_iff_openCover X.affineCover).mpr
      fun i ↦ this (X.affineCover.f i ≫ f) hY ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hY
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom]
  simp_all [Algebra.FiniteType.isNoetherianRing R]

instance {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] :
    IsLocallyNoetherian (Limits.pullback f g) :=
  LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.snd _ _)

instance {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    [IsLocallyNoetherian X] [LocallyOfFiniteType g] :
    IsLocallyNoetherian (Limits.pullback f g) :=
  LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst _ _)

instance (priority := low) {X Y : Scheme} (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] :
    LocallyOfFinitePresentation f := by
  refine ⟨fun {U hU V hV} hUV ↦ ?_⟩
  let := (f.appLE U V hUV).hom.toAlgebra
  have : IsNoetherianRing Γ(Y, U) := hU.isNoetherianRing
  exact Algebra.FinitePresentation.of_finiteType.mp (f.finiteType_appLE hU hV hUV)

lemma LocallyOfFinitePresentation.iff_locallyOfFiniteType {X Y : Scheme} {f : X ⟶ Y}
    [IsLocallyNoetherian Y] : LocallyOfFinitePresentation f ↔ LocallyOfFiniteType f :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- A Noetherian scheme has a Noetherian underlying topological space. -/
@[stacks 01OZ]
instance (priority := 100) IsNoetherian.noetherianSpace [IsLocallyNoetherian X] [CompactSpace X] :
    NoetherianSpace X := by
  apply TopologicalSpace.noetherian_univ_iff.mp
  rw [← X.affineCover.finiteSubcover.iUnion_range]
  have (i : _) :  NoetherianSpace (Set.range (X.affineCover.finiteSubcover.f i)) :=
    (isAffineOpen_opensRange _).noetherianSpace
  exact NoetherianSpace.iUnion _

/-- Any morphism of schemes `f : X ⟶ Y` with `X` Noetherian is quasi-compact. -/
@[stacks 01P0]
instance (priority := 100) quasiCompact_of_noetherianSpace_source {X Y : Scheme}
    [NoetherianSpace X] (f : X ⟶ Y) : QuasiCompact f :=
  ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩

instance [IsLocallyNoetherian X] {x : X} : IsNoetherianRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hU'⟩ := X.exists_isAffineOpen_and_mem x
  lift x to U using hU'
  have := hU.isLocalization_stalk x
  exact IsLocalization.isNoetherianRing (hU.primeIdealOf x).asIdeal.primeCompl
    (X.presheaf.stalk x) hU.isNoetherianRing

@[deprecated (since := "2026-12-15")] alias finite_irreducibleComponents_of_isNoetherian :=
NoetherianSpace.finite_irreducibleComponents

end AlgebraicGeometry
