/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Subscheme associated to an ideal sheaf

We construct the subscheme associated to an ideal sheaf.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.subscheme`: The subscheme associated to an ideal sheaf.
* `AlgebraicGeometry.Scheme.IdealSheafData.subschemeι`: The inclusion from the subscheme.
* `AlgebraicGeometry.Scheme.Hom.image`: The scheme-theoretic image of a morphism.
* `AlgebraicGeometry.Scheme.kerAdjunction`:
  The adjunction between taking kernels and taking the associated subscheme.

## Note

Some instances are in `Mathlib/AlgebraicGeometry/Morphisms/ClosedImmersion` and
`Mathlib/AlgebraicGeometry/Morphisms/Separated` because they need more API to prove.
-/

@[expose] public section

open CategoryTheory TopologicalSpace PrimeSpectrum Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

variable (I : IdealSheafData X)

/-- Given an ideal sheaf, this is the functor `U ↦ Γ(X, U)/I(U)`. -/
@[instance_reducible, simps obj map]
def sectionsFunctor : X.AffineOpensᵒᵖ ⥤ CommRingCat where
  obj U := ↧(Γ(X, U.unop) ⧸ I.ideal U.unop)
  map {U V} h := CommRingCat.ofHom (Ideal.quotientMap _ (X.presheaf.map (homOfLE
    (AffineOpens.val_monotone h.unop.le)).op).hom (I.ideal_le_comap_ideal _))
  map_comp {U V W} h₁ h₂ := by
    simp only [← CommRingCat.ofHom_comp]
    congr
    ext
    simp only [RingHom.coe_comp, Function.comp_apply, Ideal.quotientMap_mk]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

/-- Given an ideal sheaf, this is the natural transformation `Γ(X, U) ↦ Γ(X, U)/I(U)`. -/
@[simps app]
def toSectionsFunctor :
    (Scheme.AffineOpens.toOpensFunctor X).op ⋙ X.presheaf ⟶ I.sectionsFunctor where
  app U := CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U.unop))
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem coequifibered_toSectionsFunctor : I.toSectionsFunctor.Coequifibered := by
  refine AffineOpens.coequifibered_iff_forall_isLocalizationAway.mpr fun U f ↦ ?_
  dsimp
  rw [toSectionsFunctor_app, IsLocalization.Away]
  have := U.isAffineOpen.isLocalization_basicOpen f
  convert IsLocalization.of_surjective (.powers f) Γ(X, X.basicOpen f)
    (Ideal.Quotient.mk (I.ideal U)) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (I.ideal (X.affineBasicOpen f))) Ideal.Quotient.mk_surjective ?_ ?_
  · simp; rfl
  · rfl
  · rw [Ideal.mk_ker]
    refine le_of_le_of_eq ?_ (I.map_ideal_basicOpen (X.affineBasicOpen_le f)).symm
    exact (Ideal.mk_ker (I := I.ideal (X.affineBasicOpen f))).le

/-- The glue data associated to an ideal sheaf. -/
noncomputable abbrev glueData : X.directedAffineCover.RelativeGluingData :=
  Scheme.AffineOpens.relativeGluingData I.coequifibered_toSectionsFunctor

theorem range_toBase : Set.range I.glueData.toBase = I.support := by
  ext x
  obtain ⟨U, hU, hxU⟩ := X.exists_isAffineOpen_and_mem x
  rw [SetLike.mem_coe, I.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU]
  have : (⟨x, hxU⟩ ∈ Set.range ((homeoOfIso hU.isoSpec).toEquiv.symm ∘
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal ⟨U, hU⟩)))))) ↔
      x ∈ Set.range I.glueData.toBase := by
    simpa using! congr(⟨x, hxU⟩ ∈ $(image_preimage_eq_of_isPullback
      (I.glueData.isPullback_natTrans_ι_toBase ⟨U, hU⟩).flip .univ))
  rw [← this, Set.range_comp, Equiv.image_symm_eq_preimage]
  erw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
  dsimp [IsAffineOpen.isoSpec_hom]
  rw [Scheme.Opens.toSpecΓ_preimage_zeroLocus, Ideal.mk_ker]
  rfl

set_option backward.isDefEq.respectTransparency false in
instance : IsPreimmersion I.glueData.toBase := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsPreimmersion) X.directedAffineCover]
  refine fun U ↦ (MorphismProperty.cancel_left_of_respectsIso @IsPreimmersion
    (I.glueData.isPullback_natTrans_ι_toBase U).flip.isoPullback.hom _).mp ?_
  dsimp [Cover.pullbackHom]
  simp only [toSectionsFunctor_app, Functor.op_obj, AffineOpens.restrictIsoSpec_inv_app,
    IsPullback.isoPullback_hom_snd]
  have := IsPreimmersion.mk_SpecMap (f := CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))
    (PrimeSpectrum.isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective)
    (RingHom.surjectiveOnStalks_of_surjective Ideal.Quotient.mk_surjective)
  infer_instance

instance : QuasiCompact I.glueData.toBase :=
  ⟨fun _ _ ↦ (Topology.IsClosedEmbedding.isProperMap
    ⟨I.glueData.toBase.isEmbedding, I.range_toBase ▸ I.support.isClosed⟩).isCompact_preimage⟩

/-- (Implementation) The underlying space of `Spec(𝒪ₓ/I)` is homeomorphic to the support of `I`. -/
noncomputable
def gluedHomeo : I.glueData.glued ≃ₜ I.support :=
  I.glueData.toBase.isEmbedding.toHomeomorph.trans (.setCongr I.range_toBase)

/-- The subscheme associated to an ideal sheaf. -/
noncomputable def subscheme : Scheme :=
  I.glueData.glued.restrict (f := TopCat.ofHom (.ofClass I.gluedHomeo.symm))
    I.gluedHomeo.symm.isOpenEmbedding

set_option backward.isDefEq.respectTransparency false in
/-- (Implementation) The isomorphism between the subscheme and the glued scheme. -/
noncomputable
def subschemeIso : I.subscheme ≅ I.glueData.glued :=
  letI F := I.glueData.glued.ofRestrict (f := TopCat.ofHom (.ofClass I.gluedHomeo.symm))
    I.gluedHomeo.symm.isOpenEmbedding
  have : Epi F.base := ConcreteCategory.epi_of_surjective _ I.gluedHomeo.symm.surjective
  letI := IsOpenImmersion.isIso F
  asIso F

set_option backward.isDefEq.respectTransparency.types false in
/-- The inclusion from the subscheme associated to an ideal sheaf. -/
noncomputable
def subschemeι : I.subscheme ⟶ X :=
  (I.subschemeIso.hom ≫ I.glueData.toBase).copyBase Subtype.val <| by
    ext x
    change (I.gluedHomeo (I.gluedHomeo.symm x)).val = x.val
    rw [I.gluedHomeo.apply_symm_apply]

lemma subschemeι_apply (x : I.subscheme) : I.subschemeι x = x.val := rfl

private lemma subschemeι_def : I.subschemeι = I.subschemeIso.hom ≫ I.glueData.toBase :=
  Scheme.Hom.copyBase_eq _ _ _

/-- See `AlgebraicGeometry.Morphisms.ClosedImmersion` for the closed immersion version. -/
instance : IsPreimmersion I.subschemeι := by
  rw [subschemeι_def]
  infer_instance

instance : QuasiCompact I.subschemeι := by
  rw [subschemeι_def]
  infer_instance

@[simp]
lemma range_subschemeι : Set.range I.subschemeι = I.support := by
  simp [← range_toBase, I.subschemeι_def, Set.range_comp, Scheme.Hom.coe_comp]

private lemma opensRange_glueData_ι_subschemeIso_inv (U : X.AffineOpens) :
    (colimit.ι I.glueData.functor U ≫ I.subschemeIso.inv).opensRange = I.subschemeι ⁻¹ᵁ U := by
  rw [Scheme.IdealSheafData.subschemeι_def, Scheme.Hom.opensRange_comp, Scheme.Hom.comp_preimage,
    Scheme.Hom.inv_image, ← I.glueData.toBase_preimage_eq_opensRange_ι]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The subscheme associated to an ideal sheaf `I` is covered by `Spec(Γ(X, U)/I(U))`. -/
noncomputable
def subschemeCover : I.subscheme.AffineOpenCover where
  I₀ := X.AffineOpens
  X U := ↧(Γ(X, U) ⧸ I.ideal U)
  f U := colimit.ι I.glueData.functor U ≫ I.subschemeIso.inv
  idx x := X.directedAffineCover.idx x.val
  covers x := by
    let U := X.directedAffineCover.idx x.val
    obtain ⟨⟨y, hy : y ∈ U.val⟩, rfl : y = x.val⟩ := X.directedAffineCover.covers x.val
    exact (I.opensRange_glueData_ι_subschemeIso_inv U).ge hy

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma opensRange_subschemeCover_map (U : X.AffineOpens) :
    (I.subschemeCover.f U).opensRange = I.subschemeι ⁻¹ᵁ U :=
  I.opensRange_glueData_ι_subschemeIso_inv U

@[reassoc (attr := simp)]
lemma subschemeCover_subschemeIso_hom (U : X.AffineOpens) :
    I.subschemeCover.f U ≫ I.subschemeIso.hom = colimit.ι I.glueData.functor U := by
  simp [subschemeCover, -AffineOpens.relativeGluingData_functor]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma subschemeCover_subschemeι (U : X.AffineOpens) :
    I.subschemeCover.f U ≫ I.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ U.isAffineOpen.fromSpec := by
  simp [subschemeι_def, -AffineOpens.relativeGluingData_functor, I.glueData.ι_toBase]

set_option backward.isDefEq.respectTransparency false in
/-- `Γ(𝒪ₓ/I, U) ≅ 𝒪ₓ(U)/I(U)`. -/
noncomputable
def subschemeObjIso (U : X.AffineOpens) :
    Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) ≅ ↧(Γ(X, U) ⧸ I.ideal U) :=
  I.subscheme.presheaf.mapIso (eqToIso (by simp)).op ≪≫
    (I.subschemeCover.f U).appIso _ ≪≫ Scheme.ΓSpecIso ↧(Γ(X, U) ⧸ I.ideal U)

set_option backward.isDefEq.respectTransparency false in
lemma subschemeι_app (U : X.AffineOpens) : I.subschemeι.app U =
    CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)) ≫ (I.subschemeObjIso U).inv := by
  dsimp [subschemeObjIso]
  simp only [Iso.op_inv, Category.assoc, ΓSpecIso_inv_naturality_assoc]
  simp only [← Category.assoc, ← IsIso.comp_inv_eq]
  simp [← Functor.map_inv]
  simp [IsAffineOpen.fromSpec_appLE_of_le, Scheme.Hom.comp_appLE, Scheme.Hom.appTop_eq_appLE]
  rfl

lemma subschemeι_appLE (U : X.Opens) (V e) (hU : IsAffineOpen U) : I.subschemeι.appLE U V e =
    CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal ⟨U, hU⟩)) ≫ (I.subschemeObjIso ⟨U, hU⟩).inv ≫
      I.subscheme.presheaf.map (homOfLE e).op := by
  rw [← reassoc_of% subschemeι_app]
  simp

lemma subschemeι_app_surjective (U : X.AffineOpens) :
    Function.Surjective (I.subschemeι.app U) := by
  rw [I.subschemeι_app U]
  exact (I.subschemeObjIso U).commRingCatIsoToRingEquiv.symm.surjective.comp
    Ideal.Quotient.mk_surjective

set_option backward.isDefEq.respectTransparency false in
lemma ker_subschemeι_app (U : X.AffineOpens) :
    RingHom.ker (I.subschemeι.app U).hom = I.ideal U := by
  rw [subschemeι_app]
  let e : ↧(Γ(X, U) ⧸ I.ideal U) ≅ Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso _).symm ≪≫ ((I.subschemeCover.f U).appIso _).symm ≪≫
      I.subscheme.presheaf.mapIso (eqToIso (by simp)).op
  change RingHom.ker (e.commRingCatIsoToRingEquiv.toRingHom.comp
    (Ideal.Quotient.mk (I.ideal U))) = _
  rw [RingEquiv.toRingHom_eq_coe, RingHom.ker_equiv_comp, Ideal.mk_ker]

@[simp]
lemma ker_subschemeι : I.subschemeι.ker = I := by
  ext; simp [ker_subschemeι_app, -Scheme.Hom.app_eq_appLE]

instance : IsEmpty (⊤ : X.IdealSheafData).subscheme := by
  rw [← (subschemeι _).ker_eq_top_iff_isEmpty, ker_subschemeι]

/-- Given `I ≤ J`, this is the map `Spec(Γ(X, U)/J(U)) ⟶ Spec(Γ(X, U)/I(U))`. -/
@[implicit_reducible, simps]
noncomputable
def sectionsFunctorMap {I J : IdealSheafData X} (h : I ≤ J) :
    I.sectionsFunctor ⟶ J.sectionsFunctor where
  app U := CommRingCat.ofHom (Ideal.Quotient.factor (h U.unop))
  naturality {U V} h := by dsimp; ext; simp

@[simp]
lemma glueDataObjHom_id {I : IdealSheafData X} :
    sectionsFunctorMap (le_refl I) = 𝟙 _ := by
  ext U : 3; dsimp; ext; simp

@[reassoc (attr := simp)]
lemma glueDataObjHom_comp {I J K : IdealSheafData X} (hIJ : I ≤ J) (hJK : J ≤ K) :
    sectionsFunctorMap hIJ ≫ sectionsFunctorMap hJK = sectionsFunctorMap (hIJ.trans hJK) := by
  ext U : 3; dsimp; ext; simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of ideal sheaf induces an inclusion of subschemes -/
noncomputable
def inclusion {I J : IdealSheafData X} (h : I ≤ J) :
    J.subscheme ⟶ I.subscheme :=
  J.subschemeIso.hom ≫ colimMap
    (by exact Functor.whiskerRight (sectionsFunctorMap h).rightOp Scheme.Spec) ≫ I.subschemeIso.inv

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma subSchemeCover_map_inclusion {I J : IdealSheafData X} (h : I ≤ J) (U) :
    J.subschemeCover.f U ≫ inclusion h =
      Spec.map ((sectionsFunctorMap h).app (.op U)) ≫ I.subschemeCover.f U := by
  simp [inclusion]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma inclusion_subschemeι {I J : IdealSheafData X} (h : I ≤ J) :
    inclusion h ≫ I.subschemeι = J.subschemeι :=
  J.subschemeCover.openCover.hom_ext _ _ fun _ ↦ by
    simp [- Spec.map_comp, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
@[simp, reassoc]
lemma inclusion_id (I : IdealSheafData X) :
    inclusion le_rfl = 𝟙 I.subscheme :=
  I.subschemeCover.openCover.hom_ext _ _ fun _ ↦ by simp

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma inclusion_comp {I J K : IdealSheafData X} (h₁ : I ≤ J) (h₂ : J ≤ K) :
    inclusion h₂ ≫ inclusion h₁ = inclusion (h₁.trans h₂) :=
  K.subschemeCover.openCover.hom_ext _ _ fun _ ↦ by
    simp [- Spec.map_comp, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]

/-- The functor taking an ideal sheaf to its associated subscheme. -/
@[simps]
noncomputable
def subschemeFunctor (Y : Scheme.{u}) : (IdealSheafData Y)ᵒᵖ ⥤ Over Y where
  obj I := .mk I.unop.subschemeι
  map {I J} h := Over.homMk (IdealSheafData.inclusion h.unop.le)

end IdealSheafData

noncomputable section image

open Limits

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.AffineOpens)

/-- The scheme-theoretic image of a morphism. -/
abbrev Hom.image : Scheme.{u} := f.ker.subscheme

/-- The embedding from the scheme-theoretic image to the codomain. -/
abbrev Hom.imageι : f.image ⟶ Y := f.ker.subschemeι

set_option backward.isDefEq.respectTransparency false in
lemma ideal_ker_le_ker_ΓSpecIso_inv_comp :
    f.ker.ideal U ≤ RingHom.ker ((ΓSpecIso Γ(Y, ↑U)).inv ≫
      (pullback.snd f U.val.ι ≫ U.val.toSpecΓ).appTop).hom := by
  let e : Γ(X, f ⁻¹ᵁ ↑U) ≅ Γ(Limits.pullback (C := Scheme) f U.val.ι, ⊤) :=
    X.presheaf.mapIso (eqToIso (by simp [Scheme.Hom.opensRange_pullbackFst])).op
      ≪≫ (Limits.pullback.fst (C := Scheme) f U.val.ι).appIso ⊤
  have he : f.app U ≫ e.hom =
      (ΓSpecIso Γ(Y, ↑U)).inv ≫ (pullback.snd f U.val.ι ≫ U.val.toSpecΓ).appTop := by
    rw [← (Iso.inv_comp_eq _).mpr U.isAffineOpen.isoSpec_inv_appTop,
      Category.assoc, Iso.eq_inv_comp]
    simp only [Opens.topIso_hom, eqToHom_op, Hom.app_eq_appLE, Iso.trans_hom, Functor.mapIso_hom,
      Iso.op_hom, eqToIso.hom, Hom.appIso_hom, Hom.appLE_map, Hom.map_appLE, Hom.appLE_comp_appLE,
      pullback.condition, Hom.appTop_eq_appLE, Category.assoc, IsAffineOpen.toSpecΓ_isoSpec_inv, e]
    simp only [Hom.comp_appLE, Opens.ι_app]
    exact Hom.map_appLE _ _ (homOfLE le_top).op
  rw [← he]
  refine (IdealSheafData.ideal_ofIdeals_le _ _).trans_eq
    (RingHom.ker_equiv_comp _ e.commRingCatIsoToRingEquiv).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- (Implementation): Use `Hom.toImage` instead which has better def-eqs. -/
noncomputable
def Hom.toImageAux : X ⟶ f.image :=
  Cover.glueMorphisms (Y.directedAffineCover.pullback₁ f)
    (fun U ↦ (pullback.snd f U.val.ι ≫ U.val.toSpecΓ).liftQuotient _
      (by exact ideal_ker_le_ker_ΓSpecIso_inv_comp f U) ≫ f.ker.subschemeCover.f U) (by
    intro U V
    rw [← cancel_mono f.imageι]
    simp [Scheme.Hom.liftQuotient_comp_assoc,
      ← pullback.condition, ← pullback.condition_assoc])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma Hom.toImageAux_spec :
    f.toImageAux ≫ f.imageι = f := by
  apply Cover.hom_ext (Y.directedAffineCover.pullback₁ f)
  intro U
  simp only [Hom.toImageAux, Cover.ι_glueMorphisms_assoc]
  simp [Scheme.Hom.liftQuotient_comp_assoc, pullback.condition]

/-- The morphism from the domain to the scheme-theoretic image. -/
noncomputable
def Hom.toImage : X ⟶ f.image :=
  f.toImageAux.copyBase (fun x ↦ ⟨f x, f.range_subset_ker_support ⟨x, rfl⟩⟩)
    (funext fun x ↦ Subtype.ext congr($f.toImageAux_spec x))

@[reassoc (attr := simp)]
lemma Hom.toImage_imageι :
    f.toImage ≫ f.imageι = f := by
  convert f.toImageAux_spec
  exact Scheme.Hom.copyBase_eq _ _ _

instance [QuasiCompact f] : IsDominant f.toImage where
  denseRange := by
    rw [denseRange_iff_closure_range, f.imageι.isEmbedding.closure_eq_preimage_closure_image,
      ← Set.univ_subset_iff, ← Set.image_subset_iff, Set.image_univ,
      IdealSheafData.range_subschemeι, Hom.support_ker, ← Set.range_comp,
      ← Scheme.Hom.coe_comp, f.toImage_imageι]

instance [QuasiCompact f] : QuasiCompact f.toImage :=
  have : QuasiCompact (f.toImage ≫ f.imageι) := by simpa
  .of_comp _ f.imageι

instance : IsIso (IdealSheafData.subschemeι ⊥ : _ ⟶ X) :=
  ⟨Scheme.Hom.toImage (𝟙 X) ≫ IdealSheafData.inclusion bot_le,
    by simp [← cancel_mono (IdealSheafData.subschemeι _)], by simp⟩

lemma isIso_subschemeι_iff_eq_bot (I : X.IdealSheafData) : IsIso I.subschemeι ↔ I = ⊥ :=
  ⟨fun h ↦ by simp [← I.ker_subschemeι], fun h ↦ h ▸ inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
lemma Hom.toImage_app :
    f.toImage.app (f.imageι ⁻¹ᵁ U) =
      (f.ker.subschemeObjIso U).hom ≫ CommRingCat.ofHom
        (Ideal.Quotient.lift _ (f.app U.val).hom (IdealSheafData.ideal_ofIdeals_le _ _)) := by
  have := ConcreteCategory.epi_of_surjective _ (f.ker.subschemeι_app_surjective U)
  rw [← cancel_epi (f.ker.subschemeι.app U), ← Scheme.Hom.comp_app,
    Scheme.Hom.congr_app f.toImage_imageι, f.ker.subschemeι_app,
    ← IsIso.eq_comp_inv, ← Functor.map_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_op, inv_eqToHom]
  rw [← reassoc_of% CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk, CommRingCat.ofHom_hom,
    eqToHom_refl, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
lemma Hom.toImage_app_injective [QuasiCompact f] :
    Function.Injective (f.toImage.app (f.imageι ⁻¹ᵁ U)) := by
  simp only [f.toImage_app U, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp]
  exact (RingHom.lift_injective_of_ker_le_ideal _ _ (by simp)).comp
    (f.ker.subschemeObjIso U).commRingCatIsoToRingEquiv.injective

lemma Hom.stalkFunctor_toImage_injective [QuasiCompact f] (x) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor _ x).map f.toImage.c) := by
  apply TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis
    (hB := (Y.isBasis_isAffineOpen.of_isInducing f.imageι.isEmbedding.isInducing))
  rintro _ ⟨U, hU, rfl⟩
  exact f.toImage_app_injective ⟨U, hU⟩

set_option backward.defeqAttrib.useBackward true in
open IdealSheafData in
/-- The adjunction between `Y.IdealSheafData` and `(Over Y)ᵒᵖ` given by taking kernels. -/
@[simps]
noncomputable
def kerAdjunction (Y : Scheme.{u}) : (subschemeFunctor Y).rightOp ⊣ Y.kerFunctor where
  unit.app I := eqToHom (by simp)
  counit.app f := (Over.homMk f.unop.hom.toImage f.unop.hom.toImage_imageι).op
  counit.naturality _ _ _ := Quiver.Hom.unop_inj (by ext1; simp [← cancel_mono (subschemeι _)])
  left_triangle_components I := Quiver.Hom.unop_inj (by ext1; simp [← cancel_mono (subschemeι _)])

instance : (IdealSheafData.subschemeFunctor Y).Full :=
  have : IsIso Y.kerAdjunction.rightOp.counit := by
    simp [NatTrans.isIso_iff_isIso_app, CategoryTheory.instIsIsoEqToHom]
  Y.kerAdjunction.rightOp.fullyFaithfulROfIsIsoCounit.full

end image

end Scheme

end AlgebraicGeometry
