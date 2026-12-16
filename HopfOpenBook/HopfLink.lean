/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import HopfOpenBook.Sphere
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

/-!
# The Hopf link and two maps from its complement to the circle

The Hopf link is the subset `z₁ z₂ = 0` of the three-sphere. It is the union of the two disjoint
circles `z₁ = 0` and `z₂ = 0`. On its complement there are two maps to the unit circle,

* `milnorMap z = z₁ z₂ / |z₁ z₂|`, the Milnor map of the polynomial `z₁ z₂`, and
* `milnorMapNeg z = z₁ z̄₂ / |z₁ z̄₂|`, its analogue for `z₁ z̄₂`, which is not a holomorphic
  polynomial.

They are exchanged by the involution `(z₁, z₂) ↦ (z₁, z̄₂)`. This file proves two facts about them
that do not refer to Dehn twists.

* `milnorTrivialization`: `milnorMap` is a globally trivial fiber bundle with fiber `(0, 1) × S¹`.
* `hopfTube` and `hopfTubeSwap`: the complement of either component of the Hopf link is an open
  solid torus `S¹ × {|w| < 1}` around the other component, with coordinates in which `z₁ z₂` is a
  positive multiple of `w`. So `milnorMap` is the angular coordinate `w / |w|`.
-/

@[expose] public section

noncomputable section

namespace HopfOpenBook

open Function Metric Set Topology

/-! ### The Hopf link -/

/-- The Hopf link: the points of the three-sphere with `z₁ z₂ = 0`. -/
def hopfLink : Set ThreeSphere :=
  {z | z.1 0 * z.1 1 = 0}

/-- Membership in the Hopf link. -/
theorem mem_hopfLink {z : ThreeSphere} : z ∈ hopfLink ↔ z.1 0 * z.1 1 = 0 :=
  Iff.rfl

/-- The Hopf link is also given by the equation `z₁ z̄₂ = 0`. -/
theorem mem_hopfLink_iff_conj {z : ThreeSphere} :
    z ∈ hopfLink ↔ z.1 0 * starRingEnd ℂ (z.1 1) = 0 := by
  simp [mem_hopfLink]

/-- The Hopf link is the union of the circles `z₁ = 0` and `z₂ = 0`. -/
theorem hopfLink_eq_union :
    hopfLink = {z : ThreeSphere | z.1 0 = 0} ∪ {z : ThreeSphere | z.1 1 = 0} :=
  Set.ext fun _ => mul_eq_zero

/-- The two components `z₁ = 0` and `z₂ = 0` of the Hopf link are disjoint. -/
theorem disjoint_hopfLink_components :
    Disjoint {z : ThreeSphere | z.1 0 = 0} {z : ThreeSphere | z.1 1 = 0} := by
  refine disjoint_left.mpr fun z (h₀ : z.1 0 = 0) (h₁ : z.1 1 = 0) => ?_
  simpa [h₀, h₁] using z.norm_sq_add_norm_sq

/-- The component `z₂ = 0` of the Hopf link is homeomorphic to the unit circle by `z ↦ z₁`. -/
def hopfLinkComponentHomeo : ↥{z : ThreeSphere | z.1 1 = 0} ≃ₜ Circle where
  toFun z := ⟨z.1.1 0, mem_sphere_zero_iff_norm.mpr (by
    have h := z.1.norm_sq_add_norm_sq
    rw [show z.1.1 1 = 0 from z.2, norm_zero, zero_pow two_ne_zero, add_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h)⟩
  invFun u := ⟨.mk u 0 (by simp), rfl⟩
  left_inv z := Subtype.ext (ThreeSphere.ext rfl z.2.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun :=
    (ThreeSphere.continuous_mk (fun u : Circle => by simp) continuous_subtype_val
      continuous_const).subtype_mk _

/-- The component `z₁ = 0` of the Hopf link is homeomorphic to the unit circle by `z ↦ z₂`. -/
def hopfLinkComponentHomeoSwap : ↥{z : ThreeSphere | z.1 0 = 0} ≃ₜ Circle :=
  (ThreeSphere.swap.subtype fun _ => Iff.rfl).trans hopfLinkComponentHomeo

/-- The Hopf link is closed. -/
theorem isClosed_hopfLink : IsClosed hopfLink :=
  isClosed_eq (by fun_prop) continuous_const

/-- The first coordinate does not vanish outside the Hopf link. -/
theorem zero_ne_of_notMem_hopfLink (z : ↥(hopfLinkᶜ)) : z.1.1 0 ≠ 0 :=
  left_ne_zero_of_mul z.2

/-- The second coordinate does not vanish outside the Hopf link. -/
theorem one_ne_of_notMem_hopfLink (z : ↥(hopfLinkᶜ)) : z.1.1 1 ≠ 0 :=
  right_ne_zero_of_mul z.2

/-! ### The two maps to the circle -/

/-- The map `z ↦ z₁ z₂ / |z₁ z₂|` from the complement of the Hopf link to the unit circle. It is the
Milnor map of the polynomial `z₁ z₂`. -/
def milnorMap (z : ↥(hopfLinkᶜ)) : Circle :=
  phase (z.1.1 0 * z.1.1 1) z.2

/-- The value of the Milnor map as a complex number. -/
theorem coe_milnorMap (z : ↥(hopfLinkᶜ)) :
    (milnorMap z : ℂ) = z.1.1 0 * z.1.1 1 / ‖z.1.1 0 * z.1.1 1‖ :=
  rfl

/-- The Milnor map has the value `c` at `z` if and only if `z₁ z₂ = |z₁ z₂| c`. -/
theorem milnorMap_eq_iff {z : ↥(hopfLinkᶜ)} {c : Circle} :
    milnorMap z = c ↔ z.1.1 0 * z.1.1 1 = ‖z.1.1 0 * z.1.1 1‖ * (c : ℂ) :=
  phase_eq_iff

/-- The Milnor map is the product of the phases of the two coordinates. -/
theorem milnorMap_eq_phase_mul_phase (z : ↥(hopfLinkᶜ)) :
    milnorMap z = phase (z.1.1 0) (zero_ne_of_notMem_hopfLink z) *
      phase (z.1.1 1) (one_ne_of_notMem_hopfLink z) :=
  phase_mul _ _

/-- The Milnor map is continuous. -/
theorem continuous_milnorMap : Continuous milnorMap :=
  continuous_phase (by fun_prop) _

/-- The map `z ↦ z₁ z̄₂ / |z₁ z̄₂|` from the complement of the Hopf link to the unit circle. It is
the analogue of `milnorMap` for `z₁ z̄₂`, which is not a holomorphic polynomial. -/
def milnorMapNeg (z : ↥(hopfLinkᶜ)) : Circle :=
  phase (z.1.1 0 * starRingEnd ℂ (z.1.1 1)) (mem_hopfLink_iff_conj.not.mp z.2)

/-- The value of `milnorMapNeg` as a complex number. -/
theorem coe_milnorMapNeg (z : ↥(hopfLinkᶜ)) :
    (milnorMapNeg z : ℂ) =
      z.1.1 0 * starRingEnd ℂ (z.1.1 1) / ‖z.1.1 0 * starRingEnd ℂ (z.1.1 1)‖ :=
  rfl

/-- The map `milnorMapNeg` has the value `c` at `z` if and only if `z₁ z̄₂ = |z₁ z̄₂| c`. -/
theorem milnorMapNeg_eq_iff {z : ↥(hopfLinkᶜ)} {c : Circle} :
    milnorMapNeg z = c ↔
      z.1.1 0 * starRingEnd ℂ (z.1.1 1) = ‖z.1.1 0 * starRingEnd ℂ (z.1.1 1)‖ * (c : ℂ) :=
  phase_eq_iff

/-- The involution `(z₁, z₂) ↦ (z₁, z̄₂)` of the complement of the Hopf link. -/
def conjSndCompl : ↥(hopfLinkᶜ) ≃ₜ ↥(hopfLinkᶜ) :=
  ThreeSphere.conjSnd.subtype fun _ => mem_hopfLink_iff_conj.not

/-- The involution `(z₁, z₂) ↦ (z₁, z̄₂)` preserves the Hopf link. -/
theorem conjSnd_mem_hopfLink_iff {z : ThreeSphere} :
    ThreeSphere.conjSnd z ∈ hopfLink ↔ z ∈ hopfLink :=
  (mem_hopfLink_iff_conj (z := z)).symm

/-- The homeomorphism `conjSndCompl` is the restriction of `ThreeSphere.conjSnd`. -/
@[simp]
theorem coe_conjSndCompl (z : ↥(hopfLinkᶜ)) :
    (conjSndCompl z : ThreeSphere) = ThreeSphere.conjSnd z :=
  rfl

/-- The involution `(z₁, z₂) ↦ (z₁, z̄₂)` exchanges the two maps to the circle. -/
theorem milnorMap_conjSndCompl (z : ↥(hopfLinkᶜ)) : milnorMap (conjSndCompl z) = milnorMapNeg z :=
  rfl

/-! ### The Milnor map is a trivial bundle -/

/-- The homeomorphism `z ↦ (z₁ z₂ / |z₁ z₂|, (|z₁|², z₁ / |z₁|))` from the complement of the Hopf
link to the product of the unit circle and the open annulus `(0, 1) × S¹`. -/
def milnorTrivialization : ↥(hopfLinkᶜ) ≃ₜ Circle × (Ioo (0 : ℝ) 1 × Circle) where
  toFun z := (milnorMap z, ⟨‖z.1.1 0‖ ^ 2, by
      have h₀ := pow_pos (norm_pos_iff.mpr (zero_ne_of_notMem_hopfLink z)) 2
      have h₁ := pow_pos (norm_pos_iff.mpr (one_ne_of_notMem_hopfLink z)) 2
      have h := z.1.norm_sq_add_norm_sq
      constructor <;> linarith⟩,
    phase (z.1.1 0) (zero_ne_of_notMem_hopfLink z))
  invFun p := ⟨.mk (√p.2.1 * p.2.2) (√(1 - p.2.1) * (p.1 * p.2.2⁻¹ : Circle)) (by
      simp [Real.sq_sqrt p.2.1.2.1.le, Real.sq_sqrt (sub_pos.mpr p.2.1.2.2).le]), by
    have h₀ := (Real.sqrt_pos.mpr p.2.1.2.1).ne'
    have h₁ := (Real.sqrt_pos.mpr (sub_pos.mpr p.2.1.2.2)).ne'
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h₀) (Circle.coe_ne_zero _))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr h₁) (Circle.coe_ne_zero _))⟩
  left_inv z := by
    refine Subtype.ext (ThreeSphere.ext ?_ ?_)
    · simp only [ThreeSphere.mk_zero, Real.sqrt_sq (norm_nonneg _)]
      exact norm_mul_phase _ _
    · have h : 1 - ‖z.1.1 0‖ ^ 2 = ‖z.1.1 1‖ ^ 2 := by linarith [z.1.norm_sq_add_norm_sq]
      simp only [ThreeSphere.mk_one, h, Real.sqrt_sq (norm_nonneg _),
        milnorMap_eq_phase_mul_phase, mul_comm (phase (z.1.1 0) _), mul_inv_cancel_right]
      exact norm_mul_phase _ _
  right_inv p := by
    obtain ⟨c, r, u⟩ := p
    have h₀ : 0 < √(r : ℝ) := Real.sqrt_pos.mpr r.2.1
    have h₁ : 0 < √(1 - r : ℝ) := Real.sqrt_pos.mpr (sub_pos.mpr r.2.2)
    refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)
    · refine milnorMap_eq_iff.mpr ?_
      have hu := Circle.coe_ne_zero u
      simp only [ThreeSphere.mk_zero, ThreeSphere.mk_one, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg h₀.le, Real.norm_of_nonneg h₁.le,
        Complex.ofReal_mul]
      rw [Circle.coe_mul, Circle.coe_inv]
      field_simp
    · simp [Real.sq_sqrt r.2.1.le]
    · have hu : phase (√(r : ℝ) * u) (by simp [h₀.ne']) = u := phase_eq_of_eq_mul h₀ rfl
      exact hu
  continuous_toFun := continuous_milnorMap.prodMk
    (Continuous.prodMk (by fun_prop) (continuous_phase (by fun_prop) _))
  continuous_invFun := by
    refine (ThreeSphere.continuous_mk _ ?_ ?_).subtype_mk _ <;> fun_prop

/-- **The Milnor map is a fiber bundle.** The map `z₁ z₂ / |z₁ z₂|` on the complement of the Hopf
link is a globally trivial bundle with fiber the open annulus. -/
theorem isHomeomorphicTrivialFiberBundle_milnorMap :
    IsHomeomorphicTrivialFiberBundle (Ioo (0 : ℝ) 1 × Circle) milnorMap :=
  ⟨milnorTrivialization, fun _ => rfl⟩

/-- The map `z₁ z̄₂ / |z₁ z̄₂|` on the complement of the Hopf link is a globally trivial bundle with
fiber the open annulus. -/
theorem isHomeomorphicTrivialFiberBundle_milnorMapNeg :
    IsHomeomorphicTrivialFiberBundle (Ioo (0 : ℝ) 1 × Circle) milnorMapNeg :=
  ⟨conjSndCompl.trans milnorTrivialization, fun _ => rfl⟩

/-! ### Solid tori around the components -/

/-- The homeomorphism `z ↦ (z₁ / |z₁|, (z₁ / |z₁|) z₂)` from the complement of the circle `z₁ = 0`
to the open solid torus `S¹ × {|w| < 1}`. The circle `z₂ = 0` is the core `w = 0`. -/
def hopfTube : ↥{z : ThreeSphere | z.1 0 ≠ 0} ≃ₜ Circle × ball (0 : ℂ) 1 where
  toFun z := (phase (z.1.1 0) z.2, ⟨phase (z.1.1 0) z.2 * z.1.1 1, by
    have h₀ := pow_pos (norm_pos_iff.mpr z.2) 2
    have h := z.1.norm_sq_add_norm_sq
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul,
      ← sq_lt_one_iff₀ (norm_nonneg _)]
    linarith⟩)
  invFun p := ⟨.mk (√(1 - ‖(p.2 : ℂ)‖ ^ 2) * p.1) ((p.1⁻¹ : Circle) * p.2) (by
      have h := (sq_lt_one_iff₀ (norm_nonneg _)).mpr (mem_ball_zero_iff.mp p.2.2)
      simp [Real.sq_sqrt (sub_pos.mpr h).le]), by
    have h := (sq_lt_one_iff₀ (norm_nonneg _)).mpr (mem_ball_zero_iff.mp p.2.2)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr h)).ne')
      (Circle.coe_ne_zero _)⟩
  left_inv z := by
    refine Subtype.ext (ThreeSphere.ext ?_ ?_)
    · have h : 1 - ‖z.1.1 1‖ ^ 2 = ‖z.1.1 0‖ ^ 2 := by linarith [z.1.norm_sq_add_norm_sq]
      simp only [ThreeSphere.mk_zero, norm_mul, Circle.norm_coe, one_mul, h,
        Real.sqrt_sq (norm_nonneg _)]
      exact norm_mul_phase _ _
    · simp
  right_inv p := by
    obtain ⟨u, w⟩ := p
    have h := (sq_lt_one_iff₀ (norm_nonneg _)).mpr (mem_ball_zero_iff.mp w.2)
    have h₀ : 0 < √(1 - ‖(w : ℂ)‖ ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr h)
    have hu : phase (√(1 - ‖(w : ℂ)‖ ^ 2) * u) (by simp [h₀.ne']) = u := phase_eq_of_eq_mul h₀ rfl
    refine Prod.ext hu (Subtype.ext ?_)
    simp [hu]
  continuous_toFun := by
    have h := continuous_phase (X := ↥{z : ThreeSphere | z.1 0 ≠ 0}) (f := fun z => z.1.1 0)
      (by fun_prop) fun z => z.2
    exact h.prodMk (((continuous_subtype_val.comp h).mul (by fun_prop)).subtype_mk _)
  continuous_invFun := by
    refine (ThreeSphere.continuous_mk _ ?_ ?_).subtype_mk _ <;> fun_prop

/-- In the coordinates `(u, w)` of `hopfTube` the product `z₁ z₂` is `|z₁| w`. -/
theorem mul_eq_norm_mul_hopfTube (z : ↥{z : ThreeSphere | z.1 0 ≠ 0}) :
    z.1.1 0 * z.1.1 1 = ‖z.1.1 0‖ * ((hopfTube z).2 : ℂ) := by
  rw [← norm_mul_phase (z.1.1 0) z.2, mul_assoc, norm_mul_phase]
  rfl

/-- In the coordinates `(u, w)` of `hopfTube` the circle `z₂ = 0` is the core `w = 0`. -/
theorem hopfTube_snd_eq_zero_iff (z : ↥{z : ThreeSphere | z.1 0 ≠ 0}) :
    ((hopfTube z).2 : ℂ) = 0 ↔ z.1.1 1 = 0 :=
  mul_eq_zero.trans (or_iff_right (Circle.coe_ne_zero _))

/-- **The Milnor map near the component `z₂ = 0`.** In the coordinates `(u, w)` of `hopfTube` the
map `z₁ z₂ / |z₁ z₂|` is the angular coordinate `w / |w|`. -/
theorem milnorMap_eq_hopfTube (z : ↥(hopfLinkᶜ)) :
    (milnorMap z : ℂ) =
      (hopfTube ⟨z, zero_ne_of_notMem_hopfLink z⟩).2 /
        ‖((hopfTube ⟨z, zero_ne_of_notMem_hopfLink z⟩).2 : ℂ)‖ := by
  have h := norm_ne_zero_iff.mpr (zero_ne_of_notMem_hopfLink z)
  rw [coe_milnorMap, mul_eq_norm_mul_hopfTube ⟨z, zero_ne_of_notMem_hopfLink z⟩, norm_mul,
    Complex.norm_real, norm_norm, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr h)]

/-- The homeomorphism `z ↦ (z₂ / |z₂|, (z₂ / |z₂|) z₁)` from the complement of the circle `z₂ = 0`
to the open solid torus `S¹ × {|w| < 1}`. The circle `z₁ = 0` is the core `w = 0`. -/
def hopfTubeSwap : ↥{z : ThreeSphere | z.1 1 ≠ 0} ≃ₜ Circle × ball (0 : ℂ) 1 :=
  (ThreeSphere.swap.subtype fun _ => Iff.rfl).trans hopfTube

/-- In the coordinates `(u, w)` of `hopfTubeSwap` the circle `z₁ = 0` is the core `w = 0`. -/
theorem hopfTubeSwap_snd_eq_zero_iff (z : ↥{z : ThreeSphere | z.1 1 ≠ 0}) :
    ((hopfTubeSwap z).2 : ℂ) = 0 ↔ z.1.1 0 = 0 :=
  hopfTube_snd_eq_zero_iff _

/-- **The Milnor map near the component `z₁ = 0`.** In the coordinates `(u, w)` of `hopfTubeSwap`
the map `z₁ z₂ / |z₁ z₂|` is the angular coordinate `w / |w|`. -/
theorem milnorMap_eq_hopfTubeSwap (z : ↥(hopfLinkᶜ)) :
    (milnorMap z : ℂ) =
      (hopfTubeSwap ⟨z, one_ne_of_notMem_hopfLink z⟩).2 /
        ‖((hopfTubeSwap ⟨z, one_ne_of_notMem_hopfLink z⟩).2 : ℂ)‖ := by
  have hz : ThreeSphere.swap z ∈ hopfLinkᶜ := fun h => z.2 ((mul_comm _ _).trans h)
  rw [coe_milnorMap, mul_comm]
  exact milnorMap_eq_hopfTube ⟨ThreeSphere.swap z, hz⟩

end HopfOpenBook
