/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import HopfOpenBook.Annulus
public import HopfOpenBook.Sphere

/-!
# The open book of one annulus twist is the three-sphere

Write `e(s) = exp (2 π i s)`. The class of `((r, s), t)` in the open book of the positive Dehn twist
is sent to the point

`(√r · e(s + (1 - r) t), √(1 - r) · e(-s + r t))`

of the unit sphere of `ℂ²`. The sum of the two angles is `t`, so the product of the two coordinates
is `√(r (1 - r)) · e(t)`. This map is a homeomorphism `hopfHomeo`.

The open book of the negative twist is treated by reflection: the reflection `(r, s) ↦ (r, -s)` of
the annulus exchanges the two twists. It is followed by `hopfHomeo` and by the involution
`(z₁, z₂) ↦ (z₁, z̄₂)` of the sphere, so that the product with argument `2 π t` becomes `z₁ z̄₂`.
The result is the homeomorphism `hopfHomeoNeg`, with
`[(r, s), t] ↦ (√r · e(-s + (1 - r) t), √(1 - r) · e(-s - r t))`.
-/

@[expose] public section

noncomputable section

namespace HopfOpenBook

open AddCircle (toCircle)
open Function Metric Set Topology unitInterval

/-! ### The parametrization of the sphere -/

/-- The map `((r, s), t) ↦ (√r · e(s + (1 - r) t), √(1 - r) · e(-s + r t))` from the product of the
closed annulus and the time interval to the three-sphere. -/
def hopfMap (p : Annulus × I) : ThreeSphere :=
  .mk (√p.1.1 * (toCircle (p.1.2 + (((1 - p.1.1) * p.2 : ℝ) : UnitAddCircle)) : ℂ))
    (√(1 - p.1.1) * (toCircle (-p.1.2 + ((p.1.1 * p.2 : ℝ) : UnitAddCircle)) : ℂ)) (by
      have h₀ := p.1.1.2.1
      have h₁ := sub_nonneg.mpr p.1.1.2.2
      simp [Real.sq_sqrt h₀, Real.sq_sqrt h₁])

/-- The first coordinate of `hopfMap`. -/
theorem hopfMap_coord_zero (r : I) (s : UnitAddCircle) (t : I) :
    (hopfMap ((r, s), t)).1 0 =
      √r * (toCircle (s + (((1 - r) * t : ℝ) : UnitAddCircle)) : ℂ) :=
  rfl

/-- The second coordinate of `hopfMap`. -/
theorem hopfMap_coord_one (r : I) (s : UnitAddCircle) (t : I) :
    (hopfMap ((r, s), t)).1 1 =
      √(1 - r) * (toCircle (-s + ((r * t : ℝ) : UnitAddCircle)) : ℂ) :=
  rfl

/-- The parametrization of the sphere is continuous. -/
theorem continuous_hopfMap : Continuous hopfMap := by
  have hc : Continuous fun s : UnitAddCircle => (toCircle s : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  apply ThreeSphere.continuous_mk <;> fun_prop

/-- The squared absolute value of the first coordinate is the radius in the annulus. -/
theorem norm_sq_hopfMap_coord_zero (r : I) (s : UnitAddCircle) (t : I) :
    ‖(hopfMap ((r, s), t)).1 0‖ ^ 2 = r := by
  simp [hopfMap_coord_zero, Real.sq_sqrt r.2.1]

/-- The two angles of `hopfMap` add up to the time. -/
theorem hopf_angle_add (r t : ℝ) (s : UnitAddCircle) :
    (s + (((1 - r) * t : ℝ) : UnitAddCircle)) + (-s + ((r * t : ℝ) : UnitAddCircle)) =
      ((t : ℝ) : UnitAddCircle) := by
  have h : (((1 - r) * t : ℝ) : UnitAddCircle) + ((r * t : ℝ) : UnitAddCircle) = (t : ℝ) := by
    rw [← AddCircle.coe_add]
    congr 1
    ring
  rw [← h]
  abel

/-- The product of the two coordinates is `√(r (1 - r)) · e(t)`. -/
theorem hopfMap_coord_mul (r : I) (s : UnitAddCircle) (t : I) :
    (hopfMap ((r, s), t)).1 0 * (hopfMap ((r, s), t)).1 1 =
      √(r * (1 - r)) * (toCircle ((t : ℝ) : UnitAddCircle) : ℂ) := by
  have h := congrArg (fun a => (toCircle a : ℂ)) (hopf_angle_add r t s)
  rw [← h, AddCircle.toCircle_add, Circle.coe_mul, hopfMap_coord_zero, hopfMap_coord_one,
    Real.sqrt_mul r.2.1, Complex.ofReal_mul]
  ring

/-- The parametrization is compatible with the gluing by the positive Dehn twist. -/
theorem hopfMap_glue (x : Annulus) : hopfMap (x, 1) = hopfMap (dehnTwist 1 x, 0) := by
  obtain ⟨r, s⟩ := x
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
  ext
  · simp [dehnTwist_apply, hopfMap_coord_zero]
  · simp [dehnTwist_apply, hopfMap_coord_one, h1, add_comm]

/-- On the boundary circle `r = 0` the parametrization does not depend on the time. -/
theorem hopfMap_radius_zero (s : UnitAddCircle) (t : I) :
    hopfMap ((0, s), t) = .mk 0 (toCircle (-s) : ℂ) (by simp) := by
  ext <;> simp [hopfMap_coord_zero, hopfMap_coord_one]

/-- On the boundary circle `r = 1` the parametrization does not depend on the time. -/
theorem hopfMap_radius_one (s : UnitAddCircle) (t : I) :
    hopfMap ((1, s), t) = .mk (toCircle s : ℂ) 0 (by simp) := by
  ext <;> simp [hopfMap_coord_zero, hopfMap_coord_one]

/-! ### The induced map on the open book -/

/-- The map from the open book of the positive Dehn twist to the three-sphere that is induced by
`hopfMap`. -/
def hopfQuotientMap : AnnulusBook 1 → ThreeSphere :=
  Quot.lift hopfMap (by
    rintro _ _ (⟨x⟩ | ⟨⟨r, s⟩, h | h, t, u⟩)
    · exact hopfMap_glue x
    · obtain rfl : r = 0 := h
      rw [hopfMap_radius_zero, hopfMap_radius_zero]
    · obtain rfl : r = 1 := h
      rw [hopfMap_radius_one, hopfMap_radius_one])

/-- The induced map on the open book is continuous. -/
theorem continuous_hopfQuotientMap : Continuous hopfQuotientMap :=
  OpenBook.isQuotientMap_mk.continuous_iff.mpr continuous_hopfMap

/-- Every point `z` of the three-sphere is attained: the radius is `|z₁|²`, the time is the sum of
the two angles, and the angle in the annulus is then determined by the angle of `z₁`. -/
theorem hopfQuotientMap_surjective : Surjective hopfQuotientMap := by
  intro z
  obtain ⟨a, ha⟩ := exists_eq_norm_mul_toCircle (z.1 0)
  obtain ⟨b, hb⟩ := exists_eq_norm_mul_toCircle (z.1 1)
  have hz := z.norm_sq_add_norm_sq
  let r : I := ⟨‖z.1 0‖ ^ 2, sq_nonneg _, by nlinarith [sq_nonneg ‖z.1 1‖]⟩
  have hr₀ : √(r : ℝ) = ‖z.1 0‖ := Real.sqrt_sq (norm_nonneg _)
  have hr₁ : √(1 - r : ℝ) = ‖z.1 1‖ := by
    rw [show (1 - r : ℝ) = ‖z.1 1‖ ^ 2 by linarith [show (r : ℝ) = ‖z.1 0‖ ^ 2 from rfl]]
    exact Real.sqrt_sq (norm_nonneg _)
  obtain ⟨t, ht⟩ := exists_unitInterval_coe_eq (a + b)
  let s : UnitAddCircle := a - (((1 - r) * t : ℝ) : UnitAddCircle)
  have hsa : s + (((1 - r) * t : ℝ) : UnitAddCircle) = a := sub_add_cancel _ _
  have hsb : -s + ((r * t : ℝ) : UnitAddCircle) = b :=
    add_left_cancel ((congrArg (· + _) hsa).symm.trans ((hopf_angle_add r t s).trans ht))
  refine ⟨.mk _ _ ((r, s), t), ThreeSphere.ext ?_ ?_⟩
  · exact (hopfMap_coord_zero r s t).trans (by rw [hsa, hr₀, ← ha])
  · exact (hopfMap_coord_one r s t).trans (by rw [hsb, hr₁, ← hb])

/-- Two points of the open book with the same image in the three-sphere are equal. The radius is
determined by `|z₁|²`. On the boundary circles one coordinate determines the angle, and the time is
irrelevant. In the open annulus both angles are determined, hence the time modulo one. -/
theorem hopfQuotientMap_injective : Injective hopfQuotientMap := by
  rintro ⟨⟨r, s⟩, t⟩ ⟨⟨q, a⟩, u⟩ h
  replace h : hopfMap ((r, s), t) = hopfMap ((q, a), u) := h
  change OpenBook.mk _ _ ((r, s), t) = OpenBook.mk _ _ ((q, a), u)
  obtain rfl : r = q := Subtype.ext (by
    rw [← norm_sq_hopfMap_coord_zero r s t, h, norm_sq_hopfMap_coord_zero])
  rcases eq_or_ne r 0 with rfl | hr₀
  · rw [hopfMap_radius_zero, hopfMap_radius_zero] at h
    have h₁ : (toCircle (-s) : ℂ) = (toCircle (-a) : ℂ) := congrArg (fun z => z.1 1) h
    obtain rfl := neg_injective (AddCircle.injective_toCircle one_ne_zero (Circle.ext h₁))
    exact OpenBook.mk_eq_mk_of_mem (Or.inl rfl) t u
  rcases eq_or_ne r 1 with rfl | hr₁
  · rw [hopfMap_radius_one, hopfMap_radius_one] at h
    have h₀ : (toCircle s : ℂ) = (toCircle a : ℂ) := congrArg (fun z => z.1 0) h
    obtain rfl := AddCircle.injective_toCircle one_ne_zero (Circle.ext h₀)
    exact OpenBook.mk_eq_mk_of_mem (Or.inr rfl) t u
  have h₀ : s + (((1 - r) * t : ℝ) : UnitAddCircle) = a + (((1 - r) * u : ℝ) : UnitAddCircle) :=
    toCircle_injective_of_mul
      (by simpa using (Real.sqrt_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hr₀)).ne')
      (congrArg (fun z => z.1 0) h)
  have h₁ : -s + ((r * t : ℝ) : UnitAddCircle) = -a + ((r * u : ℝ) : UnitAddCircle) :=
    toCircle_injective_of_mul
      (by simpa using
        (Real.sqrt_pos.mpr (sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hr₁))).ne')
      (congrArg (fun z => z.1 1) h)
  have ht : ((t : ℝ) : UnitAddCircle) = ((u : ℝ) : UnitAddCircle) := by
    rw [← hopf_angle_add r t s, h₀, h₁, hopf_angle_add]
  rcases unitAddCircle_coe_eq_coe_iff.mp ht with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [add_right_cancel h₀]
  · have : dehnTwist 1 (r, s) = (r, a) := Prod.ext rfl (by simpa [dehnTwist_apply] using h₀)
    exact this ▸ OpenBook.mk_one (r, s)
  · have : dehnTwist 1 (r, a) = (r, s) := Prod.ext rfl (by simpa [dehnTwist_apply] using h₀.symm)
    exact this ▸ (OpenBook.mk_one (r, a)).symm

/-! ### The homeomorphisms -/

/-- **The open book of the positive Dehn twist of the annulus is the three-sphere.** The class of
`((r, s), t)` is sent to `(√r · e(s + (1 - r) t), √(1 - r) · e(-s + r t))`, where
`e(s) = exp (2 π i s)`. -/
def hopfHomeo : AnnulusBook 1 ≃ₜ ThreeSphere :=
  (isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_hopfQuotientMap, hopfQuotientMap_injective, hopfQuotientMap_surjective⟩).homeomorph
    hopfQuotientMap

/-- The homeomorphism `hopfHomeo` is induced by the explicit map `hopfMap`. -/
theorem hopfHomeo_mk (p : Annulus × I) : hopfHomeo (.mk _ _ p) = hopfMap p :=
  rfl

/-- The first coordinate of `hopfHomeo`. -/
theorem hopfHomeo_mk_coord_zero (r : I) (s : UnitAddCircle) (t : I) :
    (hopfHomeo (.mk _ _ ((r, s), t))).1 0 =
      √r * (toCircle (s + (((1 - r) * t : ℝ) : UnitAddCircle)) : ℂ) :=
  rfl

/-- The second coordinate of `hopfHomeo`. -/
theorem hopfHomeo_mk_coord_one (r : I) (s : UnitAddCircle) (t : I) :
    (hopfHomeo (.mk _ _ ((r, s), t))).1 1 =
      √(1 - r) * (toCircle (-s + ((r * t : ℝ) : UnitAddCircle)) : ℂ) :=
  rfl

/-- **The open book of the negative Dehn twist of the annulus is the three-sphere.** The class of
`((r, s), t)` is sent to `(√r · e(-s + (1 - r) t), √(1 - r) · e(-s - r t))`, where
`e(s) = exp (2 π i s)`. This is `hopfHomeo` after the reflection of the annulus and followed by the
involution `(z₁, z₂) ↦ (z₁, z̄₂)`. -/
def hopfHomeoNeg : AnnulusBook (-1) ≃ₜ ThreeSphere :=
  ((annulusBookReflection 1).symm.trans hopfHomeo).trans ThreeSphere.conjSnd

/-- The homeomorphism for the negative twist is obtained from the one for the positive twist by
reflecting the pages and conjugating the second coordinate. -/
theorem hopfHomeoNeg_mk (r : I) (s : UnitAddCircle) (t : I) :
    hopfHomeoNeg (.mk _ _ ((r, s), t)) =
      ThreeSphere.conjSnd (hopfHomeo (.mk _ _ ((r, -s), t))) :=
  rfl

/-- The first coordinate of `hopfHomeoNeg`. -/
theorem hopfHomeoNeg_mk_coord_zero (r : I) (s : UnitAddCircle) (t : I) :
    (hopfHomeoNeg (.mk _ _ ((r, s), t))).1 0 =
      √r * (toCircle (-s + (((1 - r) * t : ℝ) : UnitAddCircle)) : ℂ) :=
  rfl

/-- The second coordinate of `hopfHomeoNeg`. -/
theorem hopfHomeoNeg_mk_coord_one (r : I) (s : UnitAddCircle) (t : I) :
    (hopfHomeoNeg (.mk _ _ ((r, s), t))).1 1 =
      √(1 - r) * (toCircle (-s - ((r * t : ℝ) : UnitAddCircle)) : ℂ) := by
  rw [hopfHomeoNeg_mk, ThreeSphere.conjSnd_one, hopfHomeo_mk_coord_one, map_mul,
    Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg, neg_add, neg_neg,
    ← sub_eq_add_neg]

end HopfOpenBook
