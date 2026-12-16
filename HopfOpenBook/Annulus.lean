/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import HopfOpenBook.OpenBook

/-!
# The annulus and its Dehn twists

The closed annulus is `[0, 1] × ℝ / ℤ`, with radius `r` and angle `s`. For an integer `n` the
`n`-fold Dehn twist is the homeomorphism `(r, s) ↦ (r, s + n (1 - r))`. It turns the circle of
radius `r` by `n (1 - r)` full turns, so it is the identity on both boundary circles `r = 0` and
`r = 1`. The twist for `n = 1` is called positive and the one for `n = -1` negative. If the annulus
is oriented by `(r, s)`, the positive twist is a right-handed Dehn twist: it maps the arc `s = 0`,
traversed in the direction of increasing `r`, to an arc which turns to the right.
-/

@[expose] public section

namespace HopfOpenBook

open Function Set Topology unitInterval

/-- The closed annulus `[0, 1] × ℝ / ℤ`. The first coordinate is the radius and the second one the
angle, measured in full turns. -/
abbrev Annulus : Type :=
  I × UnitAddCircle

/-- The boundary of the closed annulus: the two circles of radius `0` and `1`. -/
def Annulus.boundary : Set Annulus :=
  {x | x.1 = 0 ∨ x.1 = 1}

/-- The points of the two boundary circles. -/
@[simp]
theorem Annulus.mem_boundary {x : Annulus} : x ∈ Annulus.boundary ↔ x.1 = 0 ∨ x.1 = 1 :=
  Iff.rfl

/-- The boundary of the annulus is closed. -/
theorem Annulus.isClosed_boundary : IsClosed Annulus.boundary :=
  (isClosed_singleton.union isClosed_singleton).preimage continuous_fst

/-- The complement of the boundary circles is the open annulus `(0, 1) × ℝ / ℤ`. -/
def Annulus.interiorHomeo : ↥(Annulus.boundaryᶜ) ≃ₜ Ioo (0 : ℝ) 1 × UnitAddCircle where
  toFun x := (⟨x.1.1, unitInterval.pos_iff_ne_zero.mpr fun h => x.2 (Or.inl h),
    unitInterval.lt_one_iff_ne_one.mpr fun h => x.2 (Or.inr h)⟩, x.1.2)
  invFun y := ⟨(⟨y.1, y.1.2.1.le, y.1.2.2.le⟩, y.2), by
    rintro (h | h)
    · exact y.1.2.1.ne' (congrArg Subtype.val h)
    · exact y.1.2.2.ne (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The `n`-fold Dehn twist `(r, s) ↦ (r, s + n (1 - r))` of the closed annulus. -/
def dehnTwist (n : ℤ) : Annulus ≃ₜ Annulus where
  toFun x := (x.1, x.2 + ((n * (1 - x.1) : ℝ) : UnitAddCircle))
  invFun x := (x.1, x.2 - ((n * (1 - x.1) : ℝ) : UnitAddCircle))
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The formula for the Dehn twist. -/
theorem dehnTwist_apply (n : ℤ) (r : I) (s : UnitAddCircle) :
    dehnTwist n (r, s) = (r, s + ((n * (1 - r) : ℝ) : UnitAddCircle)) :=
  rfl

/-- The Dehn twist is the identity on both boundary circles. -/
theorem dehnTwist_eqOn_boundary (n : ℤ) : EqOn (dehnTwist n) id Annulus.boundary := by
  rintro ⟨r, s⟩ (h | h)
  · obtain rfl : r = 0 := h
    have : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, by simp⟩
    simp [dehnTwist_apply, this]
  · obtain rfl : r = 1 := h
    simp [dehnTwist_apply]

/-- The zero-fold Dehn twist is the identity. -/
theorem dehnTwist_zero : dehnTwist 0 = Homeomorph.refl Annulus := by
  ext1 ⟨r, s⟩
  simp [dehnTwist_apply]

/-- The `m`-fold twist followed by the `n`-fold twist is the `(m + n)`-fold twist. -/
theorem dehnTwist_trans (m n : ℤ) :
    (dehnTwist m).trans (dehnTwist n) = dehnTwist (m + n) := by
  ext1 ⟨r, s⟩
  simp only [Homeomorph.trans_apply, dehnTwist_apply, Int.cast_add, add_mul, AddCircle.coe_add,
    add_assoc]

/-- The inverse of the `n`-fold twist is the `(-n)`-fold twist. -/
theorem dehnTwist_symm (n : ℤ) : (dehnTwist n).symm = dehnTwist (-n) := by
  ext1 ⟨r, s⟩
  rw [Homeomorph.symm_apply_eq, ← Homeomorph.trans_apply, dehnTwist_trans]
  simp [dehnTwist_zero]

/-- The `n`-fold twist is the `n`-th power of the positive twist in the group of homeomorphisms of
the closed annulus, for every integer `n`. -/
theorem dehnTwist_eq_zpow (n : ℤ) : dehnTwist n = dehnTwist 1 ^ n := by
  have hmul (m k : ℤ) : dehnTwist m * dehnTwist k = dehnTwist (m + k) :=
    (dehnTwist_trans k m).trans (congrArg dehnTwist (add_comm k m))
  induction n with
  | zero => exact dehnTwist_zero
  | succ n ih => rw [zpow_add_one, ← ih, hmul]
  | pred n ih =>
    have hinv : (dehnTwist 1)⁻¹ = dehnTwist (-1) := dehnTwist_symm 1
    rw [zpow_sub_one, ← ih, hinv, hmul, sub_eq_add_neg]

/-- The map `(r, s) ↦ (r, k s)` of the annulus intertwines the `m`-fold and the `k m`-fold twist. -/
theorem dehnTwist_nsmul (k : ℕ) {m n : ℤ} (h : n = k * m) (r : I) (s : UnitAddCircle) :
    dehnTwist n (r, k • s) = (r, k • (dehnTwist m (r, s)).2) := by
  rw [dehnTwist_apply, dehnTwist_apply, smul_add, ← AddCircle.coe_nsmul, h]
  congr 3
  simp [mul_assoc]

/-- The positive twist moves the core circle `r = 1 / 2` by half a turn, so it is not the
identity. -/
theorem dehnTwist_one_ne_refl : dehnTwist 1 ≠ Homeomorph.refl Annulus := by
  intro h
  have h' := congrArg (fun f : Annulus ≃ₜ Annulus => (f (⟨1 / 2, by norm_num, by norm_num⟩, 0)).2) h
  have h₂ : ((1 / 2 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
    simpa [dehnTwist_apply, show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num] using h'
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
    (by norm_num) (by norm_num)).mp h₂
  norm_num at this

/-- The reflection `(r, s) ↦ (r, -s)` of the closed annulus. -/
def annulusReflection : Annulus ≃ₜ Annulus :=
  (Homeomorph.refl I).prodCongr (Homeomorph.neg UnitAddCircle)

/-- The formula for the reflection of the annulus. -/
@[simp]
theorem annulusReflection_apply (r : I) (s : UnitAddCircle) :
    annulusReflection (r, s) = (r, -s) :=
  rfl

/-- The reflection of the annulus conjugates the `n`-fold twist to the `(-n)`-fold twist. -/
theorem annulusReflection_dehnTwist (n : ℤ) (x : Annulus) :
    annulusReflection (dehnTwist n x) = dehnTwist (-n) (annulusReflection x) := by
  obtain ⟨r, s⟩ := x
  rw [annulusReflection_apply, dehnTwist_apply, dehnTwist_apply, annulusReflection_apply, neg_add,
    Int.cast_neg, neg_mul, AddCircle.coe_neg]

/-- The open book whose page is the closed annulus and whose monodromy is the `n`-fold Dehn
twist. -/
abbrev AnnulusBook (n : ℤ) : Type :=
  OpenBook Annulus.boundary (dehnTwist n)

/-- The map `[(r, s), t] ↦ [(r, -s), t]` is a homeomorphism between the open books of opposite
twists. It reflects every page and preserves the time. -/
def annulusBookReflection (n : ℤ) : AnnulusBook n ≃ₜ AnnulusBook (-n) :=
  OpenBook.congr annulusReflection (fun _ => Iff.rfl) (annulusReflection_dehnTwist n)

/-- The value of `annulusBookReflection` on the class of `((r, s), t)`. -/
@[simp]
theorem annulusBookReflection_mk (n : ℤ) (r : I) (s : UnitAddCircle) (t : I) :
    annulusBookReflection n (.mk _ _ ((r, s), t)) = .mk _ _ ((r, -s), t) :=
  rfl

/-- The Dehn twist of the open annulus, that is, the restriction of `dehnTwist n` to the complement
of the two boundary circles. -/
abbrev openDehnTwist (n : ℤ) : ↥(Annulus.boundaryᶜ) ≃ₜ ↥(Annulus.boundaryᶜ) :=
  OpenBook.complHomeo (dehnTwist_eqOn_boundary n)

end HopfOpenBook
