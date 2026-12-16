/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import HopfOpenBook.Pages

/-!
# Binding, time and pages for the negative twist

This file contains the statements of `HopfOpenBook.Pages` for the homeomorphism `hopfHomeoNeg` from
the open book of the negative Dehn twist to the three-sphere. The product `z₁ z₂` is replaced by
`z₁ z̄₂`. Every statement follows from the positive case by the reflection `(r, s) ↦ (r, -s)` of the
annulus and the involution `(z₁, z₂) ↦ (z₁, z̄₂)` of the sphere.
-/

@[expose] public section

noncomputable section

namespace HopfOpenBook

open AddCircle (toCircle)
open Function Metric Set Topology unitInterval

/-- For the negative twist, the product `z₁ z̄₂` at `hopfHomeoNeg [x, t]` has argument `2 π t`. -/
theorem hopfHomeoNeg_mul (x : Annulus) (t : I) :
    (hopfHomeoNeg (.mk _ _ (x, t))).1 0 * starRingEnd ℂ ((hopfHomeoNeg (.mk _ _ (x, t))).1 1) =
      ‖(hopfHomeoNeg (.mk _ _ (x, t))).1 0 * starRingEnd ℂ ((hopfHomeoNeg (.mk _ _ (x, t))).1 1)‖ *
        (toCircle ((t : ℝ) : UnitAddCircle) : ℂ) := by
  obtain ⟨r, s⟩ := x
  simpa only [hopfHomeoNeg_mk, ThreeSphere.conjSnd_zero, ThreeSphere.conjSnd_one,
    Complex.conj_conj] using hopfHomeo_mul (r, -s) t

/-- The point `hopfHomeoNeg [x, t]` lies on the Hopf link if and only if `x` is a boundary point of
the annulus. -/
theorem hopfHomeoNeg_mk_mem_hopfLink_iff (x : Annulus) (t : I) :
    hopfHomeoNeg (.mk _ _ (x, t)) ∈ hopfLink ↔ x ∈ Annulus.boundary :=
  conjSnd_mem_hopfLink_iff.trans (hopfHomeo_mk_mem_hopfLink_iff (annulusReflection x) t)

/-- The point `hopfHomeoNeg b` lies on the Hopf link if and only if `b` lies in the binding. -/
theorem hopfHomeoNeg_mem_hopfLink_iff (b : AnnulusBook (-1)) :
    hopfHomeoNeg b ∈ hopfLink ↔ b ∈ OpenBook.binding Annulus.boundary (dehnTwist (-1)) := by
  obtain ⟨⟨x, t⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
  rw [hopfHomeoNeg_mk_mem_hopfLink_iff, OpenBook.mk_mem_binding_iff (dehnTwist_eqOn_boundary (-1))]

/-- For the negative twist the boundary circle `r = 0` of the annulus parametrizes the component
`z₁ = 0` of the Hopf link, by `s ↦ (0, e(-s))`. -/
theorem hopfHomeoNeg_mk_radius_zero (s : UnitAddCircle) (t : I) :
    hopfHomeoNeg (.mk _ _ ((0, s), t)) = .mk 0 (toCircle (-s) : ℂ) (by simp) := by
  ext <;> simp [hopfHomeoNeg_mk_coord_zero, hopfHomeoNeg_mk_coord_one]

/-- For the negative twist the boundary circle `r = 1` of the annulus parametrizes the component
`z₂ = 0` of the Hopf link, by `s ↦ (e(-s), 0)`. -/
theorem hopfHomeoNeg_mk_radius_one (s : UnitAddCircle) (t : I) :
    hopfHomeoNeg (.mk _ _ ((1, s), t)) = .mk (toCircle (-s) : ℂ) 0 (by simp) := by
  ext <;> simp [hopfHomeoNeg_mk_coord_zero, hopfHomeoNeg_mk_coord_one]

/-- The homeomorphism `hopfHomeoNeg` carries the binding onto the Hopf link. -/
theorem hopfHomeoNeg_image_binding :
    hopfHomeoNeg '' OpenBook.binding Annulus.boundary (dehnTwist (-1)) = hopfLink := by
  ext z
  rw [← hopfHomeoNeg.apply_symm_apply z, hopfHomeoNeg_mem_hopfLink_iff,
    hopfHomeoNeg.injective.mem_set_image]

/-- **The time coordinate for the negative twist.** If `x` is an interior point of the annulus, the
value of `z₁ z̄₂ / |z₁ z̄₂|` at `hopfHomeoNeg [x, t]` is `exp (2 π i t)`. -/
theorem milnorMapNeg_hopfHomeoNeg_mk {x : Annulus} (hx : x ∉ Annulus.boundary) (t : I) :
    milnorMapNeg
        ⟨hopfHomeoNeg (.mk _ _ (x, t)), (hopfHomeoNeg_mk_mem_hopfLink_iff x t).not.mpr hx⟩ =
      toCircle ((t : ℝ) : UnitAddCircle) :=
  milnorMapNeg_eq_iff.mpr (hopfHomeoNeg_mul x t)

/-- The time coordinate for the negative twist in terms of Mathlib's argument: if `x` is an interior
point of the annulus, then the argument of `z₁ z̄₂` at `hopfHomeoNeg [x, t]` is `2 π t` modulo
`2 π`. -/
theorem arg_hopfHomeoNeg_mk {x : Annulus} (hx : x ∉ Annulus.boundary) (t : I) :
    (Complex.arg ((hopfHomeoNeg (.mk _ _ (x, t))).1 0 *
      starRingEnd ℂ ((hopfHomeoNeg (.mk _ _ (x, t))).1 1)) : Real.Angle) =
        ((2 * Real.pi * t : ℝ) : Real.Angle) := by
  obtain ⟨r, s⟩ := x
  simpa only [hopfHomeoNeg_mk, ThreeSphere.conjSnd_zero, ThreeSphere.conjSnd_one,
    Complex.conj_conj] using arg_hopfHomeo_mk (x := (r, -s)) hx t

/-- The page at time `t` of the open book of the negative twist, as a map from the closed annulus to
the three-sphere. -/
def hopfPageNeg (t : I) (x : Annulus) : ThreeSphere :=
  hopfHomeoNeg (.mk _ _ (x, t))

/-- Every page of the negative open book is the image of a page of the positive one. -/
theorem hopfPageNeg_eq (t : I) :
    hopfPageNeg t = ThreeSphere.conjSnd ∘ hopfPage t ∘ annulusReflection :=
  rfl

/-- The pages of the negative open book at time `1` and at time `0` are the same subset of the
sphere, and their parametrizations differ by the negative Dehn twist. -/
theorem hopfPageNeg_one : hopfPageNeg 1 = hopfPageNeg 0 ∘ dehnTwist (-1) :=
  funext fun x => congrArg hopfHomeoNeg (OpenBook.mk_one x)

/-- Every page of the negative open book is a closed embedding of the closed annulus. -/
theorem isClosedEmbedding_hopfPageNeg (t : I) : IsClosedEmbedding (hopfPageNeg t) :=
  ThreeSphere.conjSnd.isClosedEmbedding.comp
    ((isClosedEmbedding_hopfPage t).comp annulusReflection.isClosedEmbedding)

/-- **The equation of a page for the negative twist.** The page at time `t` is the set of all points
of the three-sphere with `z₁ z̄₂ = |z₁ z̄₂| · e(t)`. -/
theorem range_hopfPageNeg (t : I) :
    range (hopfPageNeg t) = {z : ThreeSphere | z.1 0 * starRingEnd ℂ (z.1 1) =
      ‖z.1 0 * starRingEnd ℂ (z.1 1)‖ * (toCircle ((t : ℝ) : UnitAddCircle) : ℂ)} := by
  rw [hopfPageNeg_eq, range_comp, annulusReflection.surjective.range_comp, range_hopfPage,
    ThreeSphere.conjSnd.image_eq_preimage_symm]
  rfl

/-- The boundary of every page of the negative open book is the Hopf link. -/
theorem hopfPageNeg_image_boundary (t : I) : hopfPageNeg t '' Annulus.boundary = hopfLink := by
  have h : range (hopfPageNeg t) ⊇ hopfLink := fun z hz => by
    rw [range_hopfPageNeg, mem_ofPred_eq, mem_hopfLink_iff_conj.mp hz]
    simp
  have h' : hopfPageNeg t ⁻¹' hopfLink = Annulus.boundary :=
    Set.ext fun x => hopfHomeoNeg_mk_mem_hopfLink_iff x t
  rw [← h', image_preimage_eq_of_subset h]

/-- The pages of the negative open book at two different times of `ℝ / ℤ` meet exactly in the Hopf
link. -/
theorem range_hopfPageNeg_inter {t u : I}
    (h : ((t : ℝ) : UnitAddCircle) ≠ ((u : ℝ) : UnitAddCircle)) :
    range (hopfPageNeg t) ∩ range (hopfPageNeg u) = hopfLink := by
  have himage (v : I) : range (hopfPageNeg v) = ThreeSphere.conjSnd '' range (hopfPage v) := by
    rw [hopfPageNeg_eq, range_comp, annulusReflection.surjective.range_comp]
  rw [himage, himage, ← image_inter ThreeSphere.conjSnd.injective, range_hopfPage_inter h,
    ThreeSphere.conjSnd.image_eq_preimage_symm]
  exact Set.ext fun _ => conjSnd_mem_hopfLink_iff

/-- The open page at time `t` of the negative open book, as a map from the open annulus to the fiber
of `z₁ z̄₂ / |z₁ z̄₂|` over `e(t)`. -/
def openPageNeg (t : I) (x : ↥(Annulus.boundaryᶜ)) :
    ↥(milnorMapNeg ⁻¹' {toCircle ((t : ℝ) : UnitAddCircle)}) :=
  ⟨⟨hopfPageNeg t x, (hopfHomeoNeg_mk_mem_hopfLink_iff x t).not.mpr x.2⟩,
    milnorMapNeg_hopfHomeoNeg_mk x.2 t⟩

/-- The open page at time `t` of the negative open book is a homeomorphism from the open annulus to
the fiber of `z₁ z̄₂ / |z₁ z̄₂|` over `e(t)`. -/
theorem isHomeomorph_openPageNeg (t : I) : IsHomeomorph (openPageNeg t) := by
  have he : IsEmbedding fun x : ↥(Annulus.boundaryᶜ) => hopfPageNeg t x :=
    (isClosedEmbedding_hopfPageNeg t).isEmbedding.comp .subtypeVal
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨?_, ?_⟩
  · exact .of_comp ((he.continuous.subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) he
  · rintro ⟨⟨z, hz⟩, h⟩
    obtain ⟨x, rfl⟩ : z ∈ range (hopfPageNeg t) := by
      rw [range_hopfPageNeg]
      exact milnorMapNeg_eq_iff.mp h
    exact ⟨⟨x, (hopfHomeoNeg_mk_mem_hopfLink_iff x t).not.mp hz⟩, rfl⟩

/-- The complement of the Hopf link is also homeomorphic to the mapping torus of the negative Dehn
twist of the open annulus. -/
def hopfLinkComplHomeoNeg : ↥(hopfLinkᶜ) ≃ₜ MappingTorus (openDehnTwist (-1)) :=
  (hopfHomeoNeg.subtype fun b => (hopfHomeoNeg_mem_hopfLink_iff b).symm.not).symm.trans
    (OpenBook.complBindingHomeo Annulus.isClosed_boundary (dehnTwist_eqOn_boundary (-1)))

/-- The inverse of `hopfLinkComplHomeoNeg` is the restriction of `hopfHomeoNeg`. -/
theorem coe_hopfLinkComplHomeoNeg_symm_mk (x : ↥(Annulus.boundaryᶜ)) (t : I) :
    (hopfLinkComplHomeoNeg.symm (.mk _ (x, t)) : ThreeSphere) = hopfHomeoNeg (.mk _ _ (x, t)) :=
  rfl

/-- Under the homeomorphism `hopfLinkComplHomeoNeg` the time coordinate of the mapping torus is the
map `z₁ z̄₂ / |z₁ z̄₂|`. -/
theorem toCircle_time_hopfLinkComplHomeoNeg (z : ↥(hopfLinkᶜ)) :
    toCircle (hopfLinkComplHomeoNeg z).time = milnorMapNeg z := by
  obtain ⟨m, rfl⟩ := hopfLinkComplHomeoNeg.symm.surjective z
  obtain ⟨⟨x, t⟩, rfl⟩ := MappingTorus.isQuotientMap_mk.surjective m
  rw [Homeomorph.apply_symm_apply, MappingTorus.time_mk]
  exact (milnorMapNeg_hopfHomeoNeg_mk x.2 t).symm

end HopfOpenBook
