/-
Copyright (c) 2024 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The small affine Zariski site

`X.AffineZariskiSite` is the small affine Zariski site of `X`, whose elements are affine open
sets of `X`, and whose arrows are basic open sets `D(f) ⟶ U` for any `f : Γ(X, U)`.

Every presieve on `U` is then given by a `Set Γ(X, U)` (`presieveOfSections_surjective`), and
we endow `X.AffineZariskiSite` with `grothendieckTopology X`, such that `s : Set Γ(X, U)` is
a cover if and only if `Ideal.span s = ⊤` (`generate_presieveOfSections_mem_grothendieckTopology`).

This is a dense subsite of `X.Opens` (with respect to `Opens.grothendieckTopology X`) via the
inclusion functor `toOpensFunctor X`,
which gives an equivalence of categories of sheaves (`sheafEquiv`).

Note that this differs from the definition on stacks project where the arrows in the small affine
Zariski site are arbitrary inclusions.
-/

@[expose] public section

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/--
`X.AffineZariskiSite` is the small affine Zariski site of `X`, whose elements are affine open
sets of `X`, and whose arrows are basic open sets `D(f) ⟶ U` for any `f : Γ(X, U)`.

Note that this differs from the definition on stacks project where the arrows in the small affine
Zariski site are arbitrary inclusions.
-/
@[deprecated (since := "2026-12-15")]
alias Scheme.AffineZariskiSite := Scheme.AffineOpens
@[deprecated (since := "2026-12-15")]
alias Scheme.AffineZariskiSite.toOpens := Scheme.AffineOpens.val
@[deprecated (since := "2026-12-15")]
alias Scheme.AffineZariskiSite.toOpens_mono := Scheme.AffineOpens.val_monotone
@[deprecated (since := "2026-12-15")]
alias Scheme.AffineZariskiSite.toOpens_injective := Scheme.AffineOpens.ext
@[deprecated (since := "2026-12-15")]
alias Scheme.AffineZariskiSite.basicOpen := Scheme.affineBasicOpen
@[deprecated (since := "2026-12-15")]
alias Scheme.AffineZariskiSite.basicOpen_le := Scheme.affineBasicOpen_le
@[deprecated (since := "2026-12-15")]
alias Scheme.AffineOpens.property := Scheme.AffineOpens.isAffineOpen

namespace Scheme.AffineOpens

variable (X) in
/-- The inclusion functor from `X.AffineZariskiSite` to `X.Opens`. -/
@[simps! obj]
def toOpensFunctor : X.AffineOpens ⥤ X.Opens := Scheme.AffineOpens.val_monotone.functor

instance : (toOpensFunctor X).Faithful where

variable (X) in
/-- The forgetful functor from `X.AffineZariskiSite` to `Scheme` is isomorphic to `Spec Γ(X, -)`. -/
@[simps! hom_app inv_app]
def restrictIsoSpec : toOpensFunctor X ⋙ X.restrictFunctor ⋙ Over.forget _ ≅
    toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec :=
  NatIso.ofComponents (fun U ↦ U.isAffineOpen.isoSpec)
    fun _ ↦ (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map ..).symm

section GrothendieckTopology

instance : (toOpensFunctor X).IsLocallyFull (Opens.grothendieckTopology X) where
  functorPushforward_imageSieve_mem := by
    intro U V h x hx
    obtain ⟨f, hfU, hxf⟩ := V.isAffineOpen.exists_basicOpen_le ⟨x, hx⟩ (h.le hx)
    exact ⟨X.basicOpen f, homOfLE hfU, ⟨X.affineBasicOpen f,
      ⟨_, AffineOpens.ext <| ((X.basicOpen_res f h.op).trans (inf_eq_right.mpr hfU)).symm⟩, 𝟙 _,
      ⟨⟨f, rfl⟩, rfl⟩, rfl⟩, hxf⟩

instance : (toOpensFunctor X).IsCoverDense (Opens.grothendieckTopology X) where
  is_cover := by
    intro U x hx
    obtain ⟨V, hV, hxV, hVU⟩ := X.exists_isAffineOpen_and_mem_and_le hx
    exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, rfl⟩, hxV⟩

variable (X) in
/-- The Grothendieck topology on `X.AffineZariskiSite` induced from the topology on `X.Opens`.
Also see `mem_grothendieckTopology_iff_sectionsOfPresieve`. -/
def grothendieckTopology : GrothendieckTopology X.AffineOpens :=
  (toOpensFunctor X).inducedTopology (Opens.grothendieckTopology X)

lemma mem_grothendieckTopology {U : X.AffineOpens} {S : Sieve U} :
    S ∈ grothendieckTopology X U ↔
      ∀ x ∈ U, ∃ (V : _) (f : V ⟶ U), S.arrows f ∧ x ∈ V := by
  rw [grothendieckTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  apply forall₂_congr fun x hxU ↦ ⟨?_, ?_⟩
  · rintro ⟨V, f, ⟨W, g, h, hg, rfl⟩, hxV⟩
    exact ⟨W, g, hg, h.le hxV⟩
  · rintro ⟨W, g, hg, hxW⟩
    exact ⟨W.val, homOfLE (AffineOpens.val_monotone g.le), ⟨W, g, 𝟙 _, hg, rfl⟩, hxW⟩

instance : (toOpensFunctor X).IsDenseSubsite
    (grothendieckTopology X) (Opens.grothendieckTopology X) where
  functorPushforward_mem_iff := by simp [grothendieckTopology]

/-- The presieve associated to a set of sections.
This is a surjection, see `presieveOfSections_surjective`. -/
def presieveOfSections (U : X.AffineOpens) (s : Set Γ(X, U)) : Presieve U :=
  fun V _ ↦ ∃ f ∈ s, X.basicOpen f = V

/-- The set of sections associated to a presieve. -/
def sectionsOfPresieve {U : X.AffineOpens} (P : Presieve U) : Set Γ(X, U) :=
  { f | P (homOfLE (Scheme.affineBasicOpen_le _ f)) }

lemma presieveOfSections_sectionsOfPresieve {U : X.AffineOpens} (P : Presieve U) :
    presieveOfSections U (sectionsOfPresieve P) = P := by
  refine funext₂ fun ⟨V, hV⟩ ⟨f, hf⟩ ↦ eq_iff_iff.mpr ⟨?_, ?_⟩
  · rintro ⟨_, H, rfl⟩
    exact H
  · intro H
    obtain rfl : V = X.basicOpen _ := congr(($hf).val)
    exact ⟨_, H, rfl⟩

lemma presieveOfSections_surjective {U : X.AffineOpens} :
    Function.Surjective (presieveOfSections U) :=
  fun _ ↦ ⟨_, presieveOfSections_sectionsOfPresieve _⟩

lemma presieveOfSections_eq_ofArrows (U : X.AffineOpens) (s : Set Γ(X, U)) :
    presieveOfSections U s = .ofArrows _ (fun i : s ↦ homOfLE (X.affineBasicOpen_le i.val)) := by
  refine funext₂ fun ⟨V, hV⟩ ⟨f, hf⟩ ↦ eq_iff_iff.mpr ⟨?_, ?_⟩
  · rintro ⟨f, hfs, rfl⟩
    exact .mk (ι := s) ⟨f, hfs⟩
  · rintro ⟨⟨f, hfs⟩⟩
    exact ⟨f, hfs, rfl⟩

lemma generate_presieveOfSections
    {U V : X.AffineOpens} {s : Set Γ(X, U)} {f : V ⟶ U} :
    Sieve.generate (presieveOfSections U s) f ↔ ∃ f ∈ s, ∃ g, X.affineBasicOpen (f * g) = V := by
  constructor
  · rintro ⟨⟨W, hW⟩, ⟨f₁, rfl⟩, -, ⟨f₂, hf₂s, rfl⟩, rfl⟩
    obtain ⟨f₃, hf₃⟩ := U.isAffineOpen.basicOpen_basicOpen_is_basicOpen f₂ f₁
    refine ⟨f₂, hf₂s, f₃, ?_⟩
    ext1
    simp only [affineBasicOpen_val, basicOpen_mul, hf₃, inf_eq_right]
    exact X.basicOpen_le _
  · rintro ⟨f₁, hf₁s, f₂, rfl⟩
    refine ⟨X.affineBasicOpen f₁, ⟨f₂ |_ _, ?_⟩, ⟨f₁, rfl⟩, ⟨f₁, hf₁s, rfl⟩, rfl⟩
    exact AffineOpens.ext <| (X.basicOpen_mul _ _).trans (X.basicOpen_res _ _).symm

lemma generate_presieveOfSections_mem_grothendieckTopology
    {U : X.AffineOpens} {s : Set Γ(X, U)} :
    Sieve.generate (presieveOfSections U s) ∈ grothendieckTopology X U ↔ Ideal.span s = ⊤ := by
  rw [← U.isAffineOpen.self_le_iSup_basicOpen_iff, mem_grothendieckTopology, le_iff_mem_imp_mem]
  refine forall₂_congr fun x hx ↦ ?_
  simp only [exists_and_left, TopologicalSpace.Opens.iSup_mk,
    TopologicalSpace.Opens.carrier_eq_coe, Set.iUnion_coe_set, TopologicalSpace.Opens.mem_mk,
    Set.mem_iUnion, SetLike.mem_coe, exists_prop, generate_presieveOfSections,
    ↓existsAndEq, and_true, exists_const_iff, exists_and_left]
  constructor
  · rintro ⟨f, hfs, g, ⟨hV⟩, hxV⟩
    exact ⟨f, hfs, ((X.basicOpen_mul _ _).le hxV).1⟩
  · rintro ⟨f, hfs, hxf⟩
    refine ⟨f, hfs, 1, ⟨homOfLE ⟨f, by simp⟩⟩, by simpa⟩

lemma mem_grothendieckTopology_iff_sectionsOfPresieve
    {U : X.AffineOpens} {S : Sieve U} :
    S ∈ grothendieckTopology X U ↔ Ideal.span (sectionsOfPresieve S.arrows) = ⊤ := by
  rw [← generate_presieveOfSections_mem_grothendieckTopology, presieveOfSections_sectionsOfPresieve,
    Sieve.generate_sieve]

variable {A} [Category* A]
variable [∀ (U : X.Opensᵒᵖ), Limits.HasLimitsOfShape (StructuredArrow U (toOpensFunctor X).op) A]

/-- The category of sheaves on `X.AffineZariskiSite` is equivalent to the categories of sheaves
over `X`. -/
abbrev sheafEquiv : Sheaf (grothendieckTopology X) A ≌ TopCat.Sheaf A X :=
    (toOpensFunctor X).sheafInducedTopologyEquivOfIsCoverDense _ _

end GrothendieckTopology

@[deprecated (since := "2026-12-15")] alias directedCover := directedAffineCover
section PreservesLocalization

/-!
## "Quasi-coherent `𝒪ₓ`-algebras"

A presheaf `F` of rings on `X.AffineZariskiSite` with a structural morphism `α : 𝒪ₓ ⟶ F`
is said to be `Coequifibered` if `F(D(f)) = F(U)[1/f]`
for every open `U` and any section `f : Γ(X, U)`.
(See `coequifibered_iff_forall_isLocalizationAway`)

Under this condition we can construct a family of gluing data (See `relativeGluingData`) and glue
`F` into a scheme over `X` via `(relativeGluingData _).glued`,
Also see the relative gluing API in `Mathlib/AlgebraicGeometry/RelativeGluing.lean`.

This is closely related to the notion of quasi-coherent `𝒪ₓ`-algebras, and we shall link them
together once the theory of quasi-coherent `𝒪ₓ`-algebras are developed.
-/

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
variable (X) in
/-- `X` is the colimit of its affine opens. See `isColimit_cocone` below. -/
@[simps] noncomputable def cocone :
    Limits.Cocone (toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec) where
  pt := X
  ι.app U := U.isAffineOpen.fromSpec
  ι.naturality {U V} f := by dsimp; rw [V.isAffineOpen.map_fromSpec U.isAffineOpen]; simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma coequifibered_iff_forall_isLocalizationAway {F : X.AffineOpensᵒᵖ ⥤ CommRingCat}
    {α : (toOpensFunctor X).op ⋙ X.presheaf ⟶ F} :
    α.Coequifibered ↔ ∀ (U : X.AffineOpens) (f : Γ(X, U.val)),
      letI := (F.map (homOfLE (X.affineBasicOpen_le f)).op).hom.toAlgebra
      IsLocalization.Away (α.app (.op U) f) (F.obj (.op (X.affineBasicOpen f))) := by
  trans ∀ (U : X.AffineOpens) (f : Γ(X, U.val)),
    IsPushout (X.presheaf.map (homOfLE (X.basicOpen_le f)).op)
      (α.app _) (α.app (.op (X.affineBasicOpen f))) (F.map (homOfLE (X.affineBasicOpen_le f)).op)
  · refine ⟨fun H U f ↦ H (homOfLE (X.affineBasicOpen_le f)).op, fun H ⟨V⟩ ⟨U⟩ ⟨f, hf⟩ ↦ ?_⟩
    obtain rfl : X.affineBasicOpen f = U := hf.symm
    exact H V f
  refine forall₂_congr fun U f ↦ ?_
  set αU : Γ(X, U) ⟶ F.obj (.op U) := α.app (.op U)
  set αUf : Γ(X, X.basicOpen f) ⟶ F.obj (.op (X.affineBasicOpen f)) :=
    α.app (.op (X.affineBasicOpen f))
  algebraize [(X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom, αU.hom, αUf.hom, (F.map
    (X.affineBasicOpen_le f).hom.op).hom, (F.map (X.affineBasicOpen_le f).hom.op).hom.comp αU.hom]
  have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) (F.obj (.op (X.affineBasicOpen f))) :=
    .of_algebraMap_eq' congr($(α.naturality (X.affineBasicOpen_le f).hom.op).hom).symm
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := U.isAffineOpen.isLocalization_basicOpen _
  refine (CommRingCat.isPushout_iff_isPushout ..).trans ?_
  rw [Algebra.IsPushout.comm]
  refine (Algebra.isLocalization_iff_isPushout (.powers f) Γ(X, X.basicOpen f)).symm.trans ?_
  simp [RingHom.algebraMap_toAlgebra]

set_option backward.isDefEq.respectTransparency.types false in
/-- The relative gluing data associated to a quasi-coherent `𝒪ₓ` algebra. -/
@[implicit_reducible, simps]
def relativeGluingData {F : X.AffineOpensᵒᵖ ⥤ CommRingCat}
    {α : (toOpensFunctor X).op ⋙ X.presheaf ⟶ F}
    (H : α.Coequifibered) :
    X.directedAffineCover.RelativeGluingData where
  functor := F.rightOp ⋙ Scheme.Spec
  natTrans := Functor.whiskerRight α.rightOp Scheme.Spec ≫ (restrictIsoSpec X).inv
  equifibered := (H.rightOp.whiskerRight _).comp (.of_isIso _)

lemma opensRange_relativeGluingData_map (F : X.AffineOpensᵒᵖ ⥤ CommRingCat)
    (α : (toOpensFunctor X).op ⋙ X.presheaf ⟶ F)
    (H : α.Coequifibered) {U : X.AffineOpens} (r : Γ(X, U.val)) :
    ((relativeGluingData H).functor.map (homOfLE (X.affineBasicOpen_le r))).opensRange =
      PrimeSpectrum.basicOpen (α.app (.op U) r) := by
  have := coequifibered_iff_forall_isLocalizationAway.mp H U r
  let := (F.map (homOfLE (X.affineBasicOpen_le r)).op).hom.toAlgebra
  apply TopologicalSpace.Opens.coe_inj.mp ?_
  refine PrimeSpectrum.localization_away_comap_range (F.obj (.op <| X.affineBasicOpen r))
    (α.app (.op U) r)

set_option backward.isDefEq.respectTransparency false in
variable (X) in
/-- `X` is the colimit of its affine opens. -/
noncomputable def isColimitCocone : IsColimit (cocone X) :=
  letI D := relativeGluingData (X := X) (.of_isIso (𝟙 _))
  letI F := D.functor
  haveI : IsIso ((colimit.isColimit F).desc (cocone X:)) := by
    refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _)
      (X.openCoverOfIsOpenCover _ X.isOpenCover_affineOpens)).mpr fun U ↦ ?_
    change IsIso (pullback.snd (colimit.desc F (cocone X)) U.val.ι)
    let e := IsOpenImmersion.isoOfRangeEq (pullback.fst (colimit.desc F (cocone X)) U.val.ι)
      (U.isAffineOpen.isoSpec.hom ≫ colimit.ι F U) <| by
      rw [Hom.opensRange_pullbackFst, Opens.opensRange_ι, Hom.opensRange_comp_of_isIso]
      convert! D.toBase_preimage_eq_opensRange_ι U
      · delta cocone
        congr with U
        simp [D, relativeGluingData, restrictIsoSpec]
      · simp
    convert (inferInstance : IsIso e.hom)
    rw [← cancel_mono U.val.ι, ← Iso.inv_comp_eq]
    simp [e, ← pullback.condition, IsAffineOpen.isoSpec_hom]
  .ofPointIso (colimit.isColimit F)

end PreservesLocalization

end Scheme.AffineOpens

end AlgebraicGeometry
