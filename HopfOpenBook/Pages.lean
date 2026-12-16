/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import HopfOpenBook.Homeomorphism
public import HopfOpenBook.HopfLink

/-!
# Binding, time and pages for the positive twist

This file describes the homeomorphism `hopfHomeo` from the open book of the positive Dehn twist to
the three-sphere in terms of the Hopf link `z₁ z₂ = 0` and the Milnor map `z₁ z₂ / |z₁ z₂|`. As
before, `e(t) = exp (2 π i t)`.

* `hopfHomeo_image_binding`: the binding goes onto the Hopf link.
* `milnorMap_hopfHomeo_mk`: off the binding, the time coordinate becomes the argument of `z₁ z₂`.
* `isClosedEmbedding_hopfPage`, `range_hopfPage`, `hopfPage_image_boundary`: the page at time `t` is
  the set `z₁ z₂ = |z₁ z₂| · e(t)`. It is an embedded closed annulus bounded by the Hopf link.
* `range_hopfPage_inter`: two different pages meet exactly in the Hopf link.
* `isHomeomorph_openPage`: the open page at time `t` is the fiber of the Milnor map over `e(t)`.
* `hopfLinkComplHomeo`: the complement of the Hopf link is the mapping torus of the Dehn twist of
  the open annulus, with the Milnor map as time coordinate.
-/

@[expose] public section

noncomputable section

namespace HopfOpenBook

open AddCircle (toCircle)
open Function Metric Set Topology unitInterval

/-! ### The binding and the time coordinate -/

/-- The product of the coordinates of `hopfHomeo [x, t]` has argument `2 π t`. -/
theorem hopfHomeo_mul (x : Annulus) (t : I) :
    (hopfHomeo (.mk _ _ (x, t))).1 0 * (hopfHomeo (.mk _ _ (x, t))).1 1 =
      ‖(hopfHomeo (.mk _ _ (x, t))).1 0 * (hopfHomeo (.mk _ _ (x, t))).1 1‖ *
        (toCircle ((t : ℝ) : UnitAddCircle) : ℂ) := by
  obtain ⟨r, s⟩ := x
  rw [hopfHomeo_mk, hopfMap_coord_mul]
  simp [abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The point `hopfHomeo [x, t]` lies on the Hopf link if and only if `x` is a boundary point of the
annulus. -/
theorem hopfHomeo_mk_mem_hopfLink_iff (x : Annulus) (t : I) :
    hopfHomeo (.mk _ _ (x, t)) ∈ hopfLink ↔ x ∈ Annulus.boundary := by
  obtain ⟨r, s⟩ := x
  have h₀ := r.2.1
  have h₁ := sub_nonneg.mpr r.2.2
  rw [mem_hopfLink, hopfHomeo_mk, hopfMap_coord_mul, mul_eq_zero,
    or_iff_left (Circle.coe_ne_zero _), Complex.ofReal_eq_zero,
    Real.sqrt_eq_zero (mul_nonneg h₀ h₁), mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    Annulus.mem_boundary]
  simp

/-- The point `hopfHomeo b` lies on the Hopf link if and only if `b` lies in the binding. -/
theorem hopfHomeo_mem_hopfLink_iff (b : AnnulusBook 1) :
    hopfHomeo b ∈ hopfLink ↔ b ∈ OpenBook.binding Annulus.boundary (dehnTwist 1) := by
  obtain ⟨⟨x, t⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
  rw [hopfHomeo_mk_mem_hopfLink_iff, OpenBook.mk_mem_binding_iff (dehnTwist_eqOn_boundary 1)]

/-- The homeomorphism `hopfHomeo` carries the binding onto the Hopf link. -/
theorem hopfHomeo_image_binding :
    hopfHomeo '' OpenBook.binding Annulus.boundary (dehnTwist 1) = hopfLink := by
  ext z
  rw [← hopfHomeo.apply_symm_apply z, hopfHomeo_mem_hopfLink_iff,
    hopfHomeo.injective.mem_set_image]

/-- The first boundary circle `r = 0` of the annulus parametrizes the component `z₁ = 0` of the Hopf
link, by `s ↦ (0, e(-s))`. -/
theorem hopfHomeo_mk_radius_zero (s : UnitAddCircle) (t : I) :
    hopfHomeo (.mk _ _ ((0, s), t)) = .mk 0 (toCircle (-s) : ℂ) (by simp) :=
  hopfMap_radius_zero s t

/-- The second boundary circle `r = 1` of the annulus parametrizes the component `z₂ = 0` of the
Hopf link, by `s ↦ (e(s), 0)`. -/
theorem hopfHomeo_mk_radius_one (s : UnitAddCircle) (t : I) :
    hopfHomeo (.mk _ _ ((1, s), t)) = .mk (toCircle s : ℂ) 0 (by simp) :=
  hopfMap_radius_one s t

/-- **The time coordinate is the Milnor map.** If `x` is an interior point of the annulus, the value
of `z₁ z₂ / |z₁ z₂|` at `hopfHomeo [x, t]` is `exp (2 π i t)`. -/
theorem milnorMap_hopfHomeo_mk {x : Annulus} (hx : x ∉ Annulus.boundary) (t : I) :
    milnorMap ⟨hopfHomeo (.mk _ _ (x, t)), (hopfHomeo_mk_mem_hopfLink_iff x t).not.mpr hx⟩ =
      toCircle ((t : ℝ) : UnitAddCircle) :=
  milnorMap_eq_iff.mpr (hopfHomeo_mul x t)

/-- The time coordinate in terms of Mathlib's argument: if `x` is an interior point of the annulus,
then the argument of `z₁ z₂` at `hopfHomeo [x, t]` is `2 π t` modulo `2 π`. -/
theorem arg_hopfHomeo_mk {x : Annulus} (hx : x ∉ Annulus.boundary) (t : I) :
    (Complex.arg ((hopfHomeo (.mk _ _ (x, t))).1 0 * (hopfHomeo (.mk _ _ (x, t))).1 1) :
      Real.Angle) = ((2 * Real.pi * t : ℝ) : Real.Angle) := by
  have h := norm_pos_iff.mpr ((hopfHomeo_mk_mem_hopfLink_iff x t).not.mpr hx)
  rw [hopfHomeo_mul, Complex.arg_real_mul _ h, AddCircle.toCircle_apply_mk, div_one,
    ← Real.Angle.toCircle_coe, Real.Angle.arg_toCircle]

/-! ### The pages -/

/-- The page at time `t`, as a map from the closed annulus to the three-sphere. -/
def hopfPage (t : I) (x : Annulus) : ThreeSphere :=
  hopfHomeo (.mk _ _ (x, t))

/-- **The monodromy of the pages.** The pages at time `1` and at time `0` are the same subset of the
sphere, and their parametrizations differ by the Dehn twist. -/
theorem hopfPage_one : hopfPage 1 = hopfPage 0 ∘ dehnTwist 1 :=
  funext fun x => congrArg hopfHomeo (OpenBook.mk_one x)

/-- Every page is a closed embedding of the closed annulus. -/
theorem isClosedEmbedding_hopfPage (t : I) : IsClosedEmbedding (hopfPage t) := by
  have hc : Continuous (hopfPage t) := hopfHomeo.continuous.comp
    (OpenBook.isQuotientMap_mk.continuous.comp (by fun_prop))
  refine hc.isClosedEmbedding fun x y h => ?_
  rcases (OpenBook.mk_eq_mk_iff (dehnTwist_eqOn_boundary 1)).mp (hopfHomeo.injective h) with
    ⟨h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩
  · exact h
  · exact absurd h one_ne_zero
  · exact absurd h zero_ne_one

/-- **The equation of a page.** The page at time `t` is the set of all points of the three-sphere
with `z₁ z₂ = |z₁ z₂| · e(t)`. It contains the Hopf link, where both sides vanish. -/
theorem range_hopfPage (t : I) :
    range (hopfPage t) = {z : ThreeSphere | z.1 0 * z.1 1 =
      ‖z.1 0 * z.1 1‖ * (toCircle ((t : ℝ) : UnitAddCircle) : ℂ)} := by
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, rfl⟩
    exact hopfHomeo_mul x t
  · obtain ⟨b, rfl⟩ := hopfHomeo.surjective z
    obtain ⟨⟨x, u⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
    by_cases hx : x ∈ Annulus.boundary
    · exact ⟨x, congrArg hopfHomeo (OpenBook.mk_eq_mk_of_mem hx t u)⟩
    · have hn := (hopfHomeo_mk_mem_hopfLink_iff x u).not.mpr hx
      have htu : ((t : ℝ) : UnitAddCircle) = ((u : ℝ) : UnitAddCircle) :=
        toCircle_injective_of_mul (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
          (hz.symm.trans (hopfHomeo_mul x u))
      obtain ⟨y, hy⟩ := OpenBook.exists_mk_eq (B := Annulus.boundary) (φ := dehnTwist 1) htu x
      exact ⟨y, congrArg hopfHomeo hy⟩

/-- The boundary of every page is the Hopf link. -/
theorem hopfPage_image_boundary (t : I) : hopfPage t '' Annulus.boundary = hopfLink := by
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hopfHomeo_mk_mem_hopfLink_iff x t).mpr hx
  · obtain ⟨x, rfl⟩ : z ∈ range (hopfPage t) := by
      rw [range_hopfPage, mem_ofPred_eq, mem_hopfLink.mp hz]
      simp
    exact ⟨x, (hopfHomeo_mk_mem_hopfLink_iff x t).mp hz, rfl⟩

/-- The pages at two different times of `ℝ / ℤ` meet exactly in the Hopf link. -/
theorem range_hopfPage_inter {t u : I}
    (h : ((t : ℝ) : UnitAddCircle) ≠ ((u : ℝ) : UnitAddCircle)) :
    range (hopfPage t) ∩ range (hopfPage u) = hopfLink := by
  apply subset_antisymm
  · rw [range_hopfPage, range_hopfPage]
    rintro z ⟨ht, hu⟩
    by_contra hz
    exact h (toCircle_injective_of_mul (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      (ht.symm.trans hu))
  · exact subset_inter (hopfPage_image_boundary t ▸ image_subset_range _ _)
      (hopfPage_image_boundary u ▸ image_subset_range _ _)

/-- The open page at time `t`, as a map from the open annulus to the fiber of `z₁ z₂ / |z₁ z₂|` over
`e(t)`. -/
def openPage (t : I) (x : ↥(Annulus.boundaryᶜ)) :
    ↥(milnorMap ⁻¹' {toCircle ((t : ℝ) : UnitAddCircle)}) :=
  ⟨⟨hopfPage t x, (hopfHomeo_mk_mem_hopfLink_iff x t).not.mpr x.2⟩, milnorMap_hopfHomeo_mk x.2 t⟩

/-- **The open pages are the fibers of the Milnor map.** The page at time `t` restricts to a
homeomorphism from the open annulus to the fiber of `z₁ z₂ / |z₁ z₂|` over `e(t)`. -/
theorem isHomeomorph_openPage (t : I) : IsHomeomorph (openPage t) := by
  have he : IsEmbedding fun x : ↥(Annulus.boundaryᶜ) => hopfPage t x :=
    (isClosedEmbedding_hopfPage t).isEmbedding.comp .subtypeVal
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨?_, ?_⟩
  · exact .of_comp ((he.continuous.subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) he
  · rintro ⟨⟨z, hz⟩, h⟩
    obtain ⟨x, rfl⟩ : z ∈ range (hopfPage t) := by
      rw [range_hopfPage]
      exact milnorMap_eq_iff.mp h
    exact ⟨⟨x, (hopfHomeo_mk_mem_hopfLink_iff x t).not.mp hz⟩, rfl⟩

/-- Every fiber of `z₁ z₂ / |z₁ z₂|` is homeomorphic to the open annulus `(0, 1) × ℝ / ℤ`. -/
theorem nonempty_fiber_homeomorph (c : Circle) :
    Nonempty (↥(milnorMap ⁻¹' {c}) ≃ₜ Ioo (0 : ℝ) 1 × UnitAddCircle) := by
  obtain ⟨a, rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective c
  obtain ⟨t, rfl⟩ := exists_unitInterval_coe_eq a
  rw [AddCircle.homeomorphCircle_apply]
  exact ⟨((isHomeomorph_openPage t).homeomorph _).symm.trans Annulus.interiorHomeo⟩

/-! ### The complement of the Hopf link -/

/-- **The complement of the Hopf link** is homeomorphic to the mapping torus of the positive Dehn
twist of the open annulus. -/
def hopfLinkComplHomeo : ↥(hopfLinkᶜ) ≃ₜ MappingTorus (openDehnTwist 1) :=
  (hopfHomeo.subtype fun b => (hopfHomeo_mem_hopfLink_iff b).symm.not).symm.trans
    (OpenBook.complBindingHomeo Annulus.isClosed_boundary (dehnTwist_eqOn_boundary 1))

/-- The inverse of `hopfLinkComplHomeo` is the restriction of `hopfHomeo`. -/
theorem coe_hopfLinkComplHomeo_symm_mk (x : ↥(Annulus.boundaryᶜ)) (t : I) :
    (hopfLinkComplHomeo.symm (.mk _ (x, t)) : ThreeSphere) = hopfHomeo (.mk _ _ (x, t)) :=
  rfl

/-- Under the homeomorphism `hopfLinkComplHomeo` the time coordinate of the mapping torus is the
Milnor map. -/
theorem toCircle_time_hopfLinkComplHomeo (z : ↥(hopfLinkᶜ)) :
    toCircle (hopfLinkComplHomeo z).time = milnorMap z := by
  obtain ⟨m, rfl⟩ := hopfLinkComplHomeo.symm.surjective z
  obtain ⟨⟨x, t⟩, rfl⟩ := MappingTorus.isQuotientMap_mk.surjective m
  rw [Homeomorph.apply_symm_apply, MappingTorus.time_mk]
  exact (milnorMap_hopfHomeo_mk x.2 t).symm

end HopfOpenBook
