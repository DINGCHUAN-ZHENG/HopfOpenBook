/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The three-sphere in `ℂ²` and in `ℝ⁴`

The three-sphere `ThreeSphere` is the unit sphere of `EuclideanSpace ℂ (Fin 2)`. A point `z` has the
two complex coordinates `z.1 0` and `z.1 1`, written `z₁` and `z₂` in the text. Taking real and
imaginary parts identifies it with the unit sphere of `EuclideanSpace ℝ (Fin 4)`.

Points of `ℝ / ℤ` are turned into complex numbers of absolute value one by Mathlib's
`AddCircle.toCircle`, that is, by `s ↦ exp (2 π i s)`.
-/

@[expose] public section

noncomputable section

namespace HopfOpenBook

open AddCircle (toCircle)
open Function Metric Set Topology

/-! ### Polar coordinates -/

/-- The complex number `AddCircle.toCircle t` is `exp (2 π i t)`. -/
theorem coe_toCircle_coe (t : ℝ) :
    (toCircle (t : UnitAddCircle) : ℂ) = Complex.exp (2 * Real.pi * t * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
  push_cast
  rfl

/-- Every complex number is its absolute value times `exp (2 π i s)` for some `s ∈ ℝ / ℤ`. -/
theorem exists_eq_norm_mul_toCircle (z : ℂ) :
    ∃ s : UnitAddCircle, z = ‖z‖ * (toCircle s : ℂ) := by
  refine ⟨((z.arg / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  have h : 2 * Real.pi / 1 * (z.arg / (2 * Real.pi)) = z.arg := by
    field_simp
  rw [AddCircle.toCircle_apply_mk, h, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The angle in polar coordinates is unique if the radius is not zero. -/
theorem toCircle_injective_of_mul {c : ℂ} (hc : c ≠ 0) {a b : UnitAddCircle}
    (h : c * (toCircle a : ℂ) = c * (toCircle b : ℂ)) : a = b :=
  AddCircle.injective_toCircle one_ne_zero (Circle.ext (mul_left_cancel₀ hc h))

/-- The phase `w / |w|` of a nonzero complex number, as a point of the unit circle. -/
def phase (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / ‖w‖, mem_sphere_zero_iff_norm.mpr (by simpa using div_self (norm_ne_zero_iff.mpr hw))⟩

/-- The phase of `w` as a complex number. -/
theorem coe_phase (w : ℂ) (hw : w ≠ 0) : (phase w hw : ℂ) = w / ‖w‖ :=
  rfl

/-- A nonzero complex number is its absolute value times its phase. -/
theorem norm_mul_phase (w : ℂ) (hw : w ≠ 0) : (‖w‖ : ℂ) * (phase w hw : ℂ) = w :=
  mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))

/-- The phase of `w` is the only point `c` of the unit circle with `w = |w| c`. -/
theorem phase_eq_iff {w : ℂ} {hw : w ≠ 0} {c : Circle} : phase w hw = c ↔ w = ‖w‖ * (c : ℂ) := by
  rw [Circle.ext_iff, coe_phase,
    div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)), mul_comm (c : ℂ)]

/-- The phase of a positive multiple of a point `c` of the unit circle is `c`. -/
theorem phase_eq_of_eq_mul {w : ℂ} {hw : w ≠ 0} {a : ℝ} (ha : 0 < a) {c : Circle}
    (h : w = a * (c : ℂ)) : phase w hw = c :=
  phase_eq_iff.mpr (by simp [h, abs_of_pos ha])

/-- The phase is multiplicative. -/
theorem phase_mul {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    phase (v * w) (mul_ne_zero hv hw) = phase v hv * phase w hw :=
  Circle.ext (by simp [coe_phase, div_mul_div_comm])

/-- The phase depends continuously on the nonzero complex number. -/
theorem continuous_phase {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => phase (f x) (h x) :=
  (hf.div (Complex.continuous_ofReal.comp hf.norm) fun x =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h x))).subtype_mk _

/-! ### The sphere -/

/-- The three-sphere, as the unit sphere of `ℂ²` with the Hermitian norm. -/
abbrev ThreeSphere : Type :=
  sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

namespace ThreeSphere

/-- The equation `|z₁|² + |z₂|² = 1` of the three-sphere. -/
theorem mem_iff (z : EuclideanSpace ℂ (Fin 2)) :
    z ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↔ ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]

/-- The coordinates of a point of the three-sphere satisfy `|z₁|² + |z₂|² = 1`. -/
theorem norm_sq_add_norm_sq (z : ThreeSphere) : ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 = 1 :=
  (mem_iff z.1).mp z.2

/-- The point of the three-sphere with given coordinates. -/
def mk (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ThreeSphere :=
  ⟨!₂[a, b], (mem_iff _).mpr h⟩

/-- The first coordinate of `ThreeSphere.mk a b h` is `a`. -/
@[simp]
theorem mk_zero (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : (mk a b h).1 0 = a :=
  rfl

/-- The second coordinate of `ThreeSphere.mk a b h` is `b`. -/
@[simp]
theorem mk_one (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : (mk a b h).1 1 = b :=
  rfl

/-- Two points of the three-sphere with the same coordinates are equal. -/
@[ext]
theorem ext {z w : ThreeSphere} (h₀ : z.1 0 = w.1 0) (h₁ : z.1 1 = w.1 1) : z = w := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h₀
  · exact h₁

/-- The coordinates of a point of the three-sphere are continuous. -/
@[fun_prop]
theorem continuous_coord (i : Fin 2) : Continuous fun z : ThreeSphere => z.1 i :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp continuous_subtype_val

/-- A map to the three-sphere is continuous if its coordinates are. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    (h : ∀ x, ‖a x‖ ^ 2 + ‖b x‖ ^ 2 = 1) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => mk (a x) (b x) (h x) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact ha
  · exact hb

/-- The involution `(z₁, z₂) ↦ (z₁, z̄₂)` of the three-sphere. It reverses the orientation (this is
not formalized). -/
def conjSnd : ThreeSphere ≃ₜ ThreeSphere where
  toFun z := mk (z.1 0) (starRingEnd ℂ (z.1 1)) (by simpa using norm_sq_add_norm_sq z)
  invFun z := mk (z.1 0) (starRingEnd ℂ (z.1 1)) (by simpa using norm_sq_add_norm_sq z)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := continuous_mk (fun z => by simpa using norm_sq_add_norm_sq z)
    (by fun_prop) (by fun_prop)
  continuous_invFun := continuous_mk (fun z => by simpa using norm_sq_add_norm_sq z)
    (by fun_prop) (by fun_prop)

/-- The first coordinate is fixed by `ThreeSphere.conjSnd`. -/
@[simp]
theorem conjSnd_zero (z : ThreeSphere) : (conjSnd z).1 0 = z.1 0 :=
  rfl

/-- The second coordinate is conjugated by `ThreeSphere.conjSnd`. -/
@[simp]
theorem conjSnd_one (z : ThreeSphere) : (conjSnd z).1 1 = starRingEnd ℂ (z.1 1) :=
  rfl

/-- Conjugating the second coordinate twice gives the identity. -/
@[simp]
theorem conjSnd_conjSnd (z : ThreeSphere) : conjSnd (conjSnd z) = z :=
  conjSnd.left_inv z

/-- The exchange `(z₁, z₂) ↦ (z₂, z₁)` of the two coordinates of the three-sphere. -/
def swap : ThreeSphere ≃ₜ ThreeSphere where
  toFun z := mk (z.1 1) (z.1 0) ((add_comm _ _).trans (norm_sq_add_norm_sq z))
  invFun z := mk (z.1 1) (z.1 0) ((add_comm _ _).trans (norm_sq_add_norm_sq z))
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := continuous_mk _ (by fun_prop) (by fun_prop)
  continuous_invFun := continuous_mk _ (by fun_prop) (by fun_prop)

/-- The first coordinate of `ThreeSphere.swap z`. -/
@[simp]
theorem swap_zero (z : ThreeSphere) : (swap z).1 0 = z.1 1 :=
  rfl

/-- The second coordinate of `ThreeSphere.swap z`. -/
@[simp]
theorem swap_one (z : ThreeSphere) : (swap z).1 1 = z.1 0 :=
  rfl

/-! ### The real model -/

/-- The real isometry `(z₁, z₂) ↦ (Re z₁, Im z₁, Re z₂, Im z₂)` from `ℂ²` to `ℝ⁴`. -/
def complexPlaneIsometry : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun z := !₂[(z 0).re, (z 0).im, (z 1).re, (z 1).im]
  invFun x := !₂[⟨x 0, x 1⟩, ⟨x 2, x 3⟩]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp [sq, add_assoc]

/-- The three-sphere in `ℂ²` is homeomorphic to the unit sphere of `ℝ⁴`, by taking real and
imaginary parts. -/
def toReal : ThreeSphere ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  complexPlaneIsometry.toHomeomorph.subtype fun z => by simp

/-- The coordinates of a point of the three-sphere in `ℝ⁴`. -/
theorem coe_toReal (z : ThreeSphere) :
    (toReal z : EuclideanSpace ℝ (Fin 4)) =
      !₂[(z.1 0).re, (z.1 0).im, (z.1 1).re, (z.1 1).im] :=
  rfl

end ThreeSphere

end HopfOpenBook
