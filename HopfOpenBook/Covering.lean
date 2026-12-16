/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import HopfOpenBook.Pages
public import Mathlib.Topology.Covering.Quotient

/-!
# Multiple twists and lens spaces

The rotations `(r, s) ↦ (r, s + a)` of the annulus commute with all Dehn twists. So the group
`ℝ / ℤ` acts on every `AnnulusBook n`, and the action is free. For `k ≠ 0` the map
`[(r, s), t] ↦ [(r, k s), t]` from `AnnulusBook m` to `AnnulusBook (k m)` is the quotient by the
`k`-torsion of `ℝ / ℤ`, a cyclic group of order `k`. In particular it is a covering map.

For `m = 1` this is a covering `lensMap n` of the open book of the `n`-fold twist by the
three-sphere. The rotations act on the sphere by `(z₁, z₂) ↦ (ζ z₁, ζ⁻¹ z₂)`. Hence the open book of
the `n`-fold twist is the quotient of the three-sphere by this action of the `n`-th roots of unity,
which is a lens space.

## Main results

* `isAddQuotientCoveringMap_multiCover`: the map `AnnulusBook m → AnnulusBook (k m)` is the quotient
  covering map for the action of the `k`-torsion of `ℝ / ℤ`.
* `isCoveringMap_lensMap`, `lensMap_eq_iff`, `lensMap_mem_binding_iff`: the covering of
  `AnnulusBook n` by the three-sphere, its fibers, and the preimage of the binding.
-/

@[expose] public section

noncomputable section

namespace HopfOpenBook

open AddCircle (toCircle)
open Function Metric Set Topology unitInterval

/-- The open books of the annulus are Hausdorff. -/
instance (n : ℤ) : T2Space (AnnulusBook n) :=
  OpenBook.t2Space Annulus.isClosed_boundary (dehnTwist_eqOn_boundary n)

/-! ### Rotations -/

/-- The rotation `[(r, s), t] ↦ [(r, s + a), t]` of the open book of the `n`-fold twist. It is well
defined because the rotations of the annulus commute with the Dehn twists. -/
def rotation (n : ℤ) (a : UnitAddCircle) : AnnulusBook n ≃ₜ AnnulusBook n :=
  OpenBook.congr ((Homeomorph.refl I).prodCongr (Homeomorph.addRight a)) (fun _ => Iff.rfl)
    (fun _ => Prod.ext rfl (add_right_comm _ _ _))

/-- The circle `ℝ / ℤ` acts on the open book of the `n`-fold twist by rotations. -/
instance (n : ℤ) : AddAction UnitAddCircle (AnnulusBook n) where
  vadd a := rotation n a
  zero_vadd := by
    rintro ⟨⟨r, s⟩, t⟩
    exact congrArg (fun a => OpenBook.mk _ _ ((r, a), t)) (add_zero s)
  add_vadd a b := by
    rintro ⟨⟨r, s⟩, t⟩
    exact congrArg (fun a => OpenBook.mk _ _ ((r, a), t))
      ((congrArg (s + ·) (add_comm a b)).trans (add_assoc _ _ _).symm)

/-- The formula `a +ᵥ [(r, s), t] = [(r, s + a), t]` for the action by rotations. -/
theorem vadd_mk (n : ℤ) (a : UnitAddCircle) (r : I) (s : UnitAddCircle) (t : I) :
    a +ᵥ (.mk _ _ ((r, s), t) : AnnulusBook n) = .mk _ _ ((r, s + a), t) :=
  rfl

/-- Every rotation of the open book is continuous. -/
instance (n : ℤ) : ContinuousConstVAdd UnitAddCircle (AnnulusBook n) :=
  ⟨fun a => (rotation n a).continuous⟩

/-- **The rotations act freely.** A rotation with a fixed point is the identity. -/
theorem vadd_eq_self_iff (n : ℤ) (a : UnitAddCircle) (b : AnnulusBook n) :
    a +ᵥ b = b ↔ a = 0 := by
  refine ⟨?_, fun h => h ▸ zero_vadd _ b⟩
  obtain ⟨⟨⟨r, s⟩, t⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
  rw [vadd_mk, OpenBook.mk_eq_mk_iff (dehnTwist_eqOn_boundary n)]
  rintro (⟨h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩)
  · exact add_eq_left.mp (congrArg Prod.snd h)
  · exact absurd h one_ne_zero
  · exact absurd h zero_ne_one

/-! ### The covering maps -/

/-- The map `[(r, s), t] ↦ [(r, k s), t]` from the open book of the `m`-fold twist to the open book
of the `k m`-fold twist. -/
def multiCover (k : ℕ) {m n : ℤ} (h : n = k * m) : AnnulusBook m → AnnulusBook n :=
  Quot.map (fun p => ((p.1.1, k • p.1.2), p.2)) (by
    rintro _ _ (⟨⟨r, s⟩⟩ | ⟨⟨r, s⟩, hx, t, u⟩)
    · exact dehnTwist_nsmul k h r s ▸
        OpenBook.Rel.glue (B := Annulus.boundary) (φ := dehnTwist n) (r, k • s)
    · exact OpenBook.Rel.collapse (r, k • s) hx t u)

/-- The formula for `multiCover` on the class of `((r, s), t)`. -/
theorem multiCover_mk (k : ℕ) {m n : ℤ} (h : n = k * m) (r : I) (s : UnitAddCircle) (t : I) :
    multiCover k h (.mk _ _ ((r, s), t)) = .mk _ _ ((r, k • s), t) :=
  rfl

/-- The map `multiCover` is continuous. -/
theorem continuous_multiCover (k : ℕ) {m n : ℤ} (h : n = k * m) : Continuous (multiCover k h) :=
  OpenBook.isQuotientMap_mk.continuous_iff.mpr
    (OpenBook.isQuotientMap_mk.continuous.comp (by fun_prop))

/-- The map `multiCover` is surjective if `k ≠ 0`. -/
theorem multiCover_surjective {k : ℕ} (hk : k ≠ 0) {m n : ℤ} (h : n = k * m) :
    Surjective (multiCover k h) := by
  rintro ⟨⟨r, s⟩, t⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective s
  refine ⟨.mk _ _ ((r, ((x / k : ℝ) : UnitAddCircle)), t), ?_⟩
  rw [multiCover_mk, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hk)]
  rfl

/-- Two points have the same image under `multiCover` if and only if they differ by a rotation by a
`k`-torsion point of `ℝ / ℤ`. -/
theorem multiCover_eq_iff {k : ℕ} {m n : ℤ} (h : n = k * m) {a b : AnnulusBook m} :
    multiCover k h a = multiCover k h b ↔ ∃ c : UnitAddCircle, k • c = 0 ∧ c +ᵥ b = a := by
  constructor
  · obtain ⟨⟨⟨r, s⟩, t⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective a
    obtain ⟨⟨⟨q, a⟩, u⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
    rw [multiCover_mk, multiCover_mk, OpenBook.mk_eq_mk_iff (dehnTwist_eqOn_boundary n),
      dehnTwist_nsmul k h, dehnTwist_nsmul k h]
    rintro (⟨h, h'⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
    · obtain ⟨rfl, hs⟩ := Prod.mk.inj h
      refine ⟨s - a, by rw [smul_sub, hs, sub_self], ?_⟩
      rw [vadd_mk, add_sub_cancel, OpenBook.mk_eq_mk_iff (dehnTwist_eqOn_boundary m)]
      exact Or.inl ⟨rfl, h'.imp Eq.symm id⟩
    · obtain ⟨rfl, hs⟩ := Prod.mk.inj h
      refine ⟨(dehnTwist m (q, s)).2 - a, by rw [smul_sub, hs, sub_self], ?_⟩
      rw [vadd_mk, add_sub_cancel, OpenBook.mk_one]
      rfl
    · obtain ⟨rfl, hs⟩ := Prod.mk.inj h
      refine ⟨s - (dehnTwist m (r, a)).2, by rw [smul_sub, hs, sub_self], ?_⟩
      rw [OpenBook.mk_one, ← Prod.mk.eta (p := dehnTwist m (r, a)), vadd_mk, add_sub_cancel]
      rfl
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨⟨⟨q, a⟩, u⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
    rw [vadd_mk, multiCover_mk, multiCover_mk, smul_add, hc, add_zero]

/-- **The covering of open books.** For `k ≠ 0` the map `[(r, s), t] ↦ [(r, k s), t]` from
`AnnulusBook m` to `AnnulusBook (k m)` is the quotient covering map for the action of the
`k`-torsion of `ℝ / ℤ` by rotations. -/
theorem isAddQuotientCoveringMap_multiCover {k : ℕ} (hk : k ≠ 0) {m n : ℤ} (h : n = k * m) :
    IsAddQuotientCoveringMap (multiCover k h)
      (nsmulAddMonoidHom k : UnitAddCircle →+ UnitAddCircle).ker := by
  have : Finite (nsmulAddMonoidHom k : UnitAddCircle →+ UnitAddCircle).ker :=
    AddCircle.finite_torsion 1 (Nat.pos_of_ne_zero hk)
  have : IsCancelVAdd (nsmulAddMonoidHom k : UnitAddCircle →+ UnitAddCircle).ker (AnnulusBook m) :=
    isCancelVAdd_iff_eq_zero_of_vadd_eq.mpr fun c b hc =>
      Subtype.ext ((vadd_eq_self_iff m c b).mp hc)
  have : ContinuousConstVAdd (nsmulAddMonoidHom k : UnitAddCircle →+ UnitAddCircle).ker
      (AnnulusBook m) := ⟨fun c => (rotation m c).continuous⟩
  refine (IsQuotientMap.of_surjective_continuous (multiCover_surjective hk h)
    (continuous_multiCover k h)).isAddQuotientCoveringMap_of_properlyDiscontinuousVAdd ?_
  intro a b
  exact (multiCover_eq_iff h).trans
    ⟨fun ⟨c, hc, hb⟩ => ⟨⟨c, hc⟩, hb⟩, fun ⟨⟨c, hc⟩, hb⟩ => ⟨c, hc, hb⟩⟩

/-! ### The covering by the three-sphere -/

/-- Under `hopfHomeo` the rotation by `c` multiplies the first coordinate by `e(c)`. -/
theorem hopfHomeo_vadd_coord_zero (c : UnitAddCircle) (b : AnnulusBook 1) :
    (hopfHomeo (c +ᵥ b)).1 0 = (toCircle c : ℂ) * (hopfHomeo b).1 0 := by
  obtain ⟨⟨⟨r, s⟩, t⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
  rw [vadd_mk, hopfHomeo_mk_coord_zero, hopfHomeo_mk_coord_zero, add_right_comm,
    AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-- Under `hopfHomeo` the rotation by `c` multiplies the second coordinate by `e(c)⁻¹`. -/
theorem hopfHomeo_vadd_coord_one (c : UnitAddCircle) (b : AnnulusBook 1) :
    (hopfHomeo (c +ᵥ b)).1 1 = (toCircle c : ℂ)⁻¹ * (hopfHomeo b).1 1 := by
  obtain ⟨⟨⟨r, s⟩, t⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
  rw [vadd_mk, hopfHomeo_mk_coord_one, hopfHomeo_mk_coord_one, neg_add, add_right_comm,
    AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv]
  ring

/-- The map from the three-sphere to the open book of the `n`-fold twist which sends
`hopfHomeo [(r, s), t]` to `[(r, n s), t]`. -/
def lensMap (n : ℕ) : ThreeSphere → AnnulusBook n :=
  multiCover n (mul_one (n : ℤ)).symm ∘ hopfHomeo.symm

/-- The formula for `lensMap` in the coordinates of the open book of the positive twist. The time is
preserved. -/
theorem lensMap_hopfHomeo_mk (n : ℕ) (r : I) (s : UnitAddCircle) (t : I) :
    lensMap n (hopfHomeo (.mk _ _ ((r, s), t))) = .mk _ _ ((r, n • s), t) := by
  rw [lensMap, comp_apply, Homeomorph.symm_apply_apply, multiCover_mk]

/-- The map from the three-sphere to the open book of the `n`-fold twist is a covering map if
`n ≠ 0`. -/
theorem isCoveringMap_lensMap {n : ℕ} (hn : n ≠ 0) : IsCoveringMap (lensMap n) :=
  (isAddQuotientCoveringMap_multiCover hn _).isCoveringMap.comp_homeomorph hopfHomeo.symm

/-- The map from the three-sphere to the open book of the `n`-fold twist is surjective if
`n ≠ 0`. -/
theorem lensMap_surjective {n : ℕ} (hn : n ≠ 0) : Surjective (lensMap n) :=
  (multiCover_surjective hn _).comp hopfHomeo.symm.surjective

/-- **The fibers of the covering.** Two points of the three-sphere have the same image in the open
book of the `n`-fold twist if and only if one is `(ζ z₁, ζ⁻¹ z₂)` and the other `(z₁, z₂)`, for an
`n`-th root of unity `ζ`. -/
theorem lensMap_eq_iff {n : ℕ} (hn : n ≠ 0) {z w : ThreeSphere} :
    lensMap n z = lensMap n w ↔
      ∃ ζ : ℂ, ζ ^ n = 1 ∧ w.1 0 = ζ * z.1 0 ∧ w.1 1 = ζ⁻¹ * z.1 1 := by
  obtain ⟨b, rfl⟩ := hopfHomeo.surjective z
  obtain ⟨a, rfl⟩ := hopfHomeo.surjective w
  rw [eq_comm, lensMap, comp_apply, comp_apply, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply, multiCover_eq_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨toCircle c, ?_, hopfHomeo_vadd_coord_zero c b, hopfHomeo_vadd_coord_one c b⟩
    rw [← Circle.coe_pow, ← AddCircle.toCircle_nsmul, hc, AddCircle.toCircle_zero, Circle.coe_one]
  · rintro ⟨ζ, hζ, h₀, h₁⟩
    obtain ⟨c, hc⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective
      ⟨ζ, mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one hζ hn)⟩
    rw [AddCircle.homeomorphCircle_apply] at hc
    obtain rfl : (toCircle c : ℂ) = ζ := congrArg Subtype.val hc
    refine ⟨c, AddCircle.injective_toCircle one_ne_zero (Circle.ext ?_), hopfHomeo.injective
      (ThreeSphere.ext ?_ ?_)⟩
    · rw [AddCircle.toCircle_nsmul, Circle.coe_pow, hζ, AddCircle.toCircle_zero, Circle.coe_one]
    · rw [hopfHomeo_vadd_coord_zero, h₀]
    · rw [hopfHomeo_vadd_coord_one, h₁]

/-- The preimage of the binding under `lensMap` is the Hopf link. -/
theorem lensMap_mem_binding_iff (n : ℕ) (z : ThreeSphere) :
    lensMap n z ∈ OpenBook.binding Annulus.boundary (dehnTwist n) ↔ z ∈ hopfLink := by
  obtain ⟨b, rfl⟩ := hopfHomeo.surjective z
  obtain ⟨⟨⟨r, s⟩, t⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
  rw [lensMap_hopfHomeo_mk, OpenBook.mk_mem_binding_iff (dehnTwist_eqOn_boundary n),
    hopfHomeo_mk_mem_hopfLink_iff]
  rfl

end HopfOpenBook
