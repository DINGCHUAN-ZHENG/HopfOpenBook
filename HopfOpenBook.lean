/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import HopfOpenBook.Annulus
public import HopfOpenBook.Covering
public import HopfOpenBook.Homeomorphism
public import HopfOpenBook.HopfLink
public import HopfOpenBook.Negative
public import HopfOpenBook.OpenBook
public import HopfOpenBook.Pages
public import HopfOpenBook.Sphere
public import HopfOpenBook.SphereCriterion

/-!
# The open book of one annulus Dehn twist is the three-sphere

Let `A = [0, 1] × ℝ / ℤ` be the closed annulus and let `τ (r, s) = (r, s + (1 - r))` be the positive
Dehn twist. The open book with page `A` and monodromy `τ` is the quotient of `A × [0, 1]` by
`(x, 1) ∼ (τ x, 0)` for all `x` and `(x, t) ∼ (x, u)` for `x` on the boundary of `A`.

## Main results

* `exists_homeomorph_sphere_positive`: this space is homeomorphic to the unit sphere of `ℂ²`. The
  homeomorphism carries the binding onto the Hopf link `z₁ z₂ = 0` and the page at time `t` onto
  the set `z₁ z₂ = |z₁ z₂| exp (2 π i t)`.
* `exists_homeomorph_sphere_negative`: the same statement for the inverse twist, with `z₁ z̄₂` in
  place of `z₁ z₂`.
* `hopfHomeo` and `hopfHomeoNeg`: the homeomorphisms, given by explicit formulas.
* `hopfHomeoReal` and `hopfHomeoRealNeg`: the homeomorphisms to the unit sphere of `ℝ⁴`.
* `nonempty_annulusBook_homeomorph_sphere_iff`: the open book of the `n`-fold twist is homeomorphic
  to the three-sphere if and only if `n = 1` or `n = -1`.
* `exists_isCoveringMap_sphere`: for `n ≥ 1` the open book of the `n`-fold twist is the quotient of
  the three-sphere by the action `(z₁, z₂) ↦ (ζ z₁, ζ⁻¹ z₂)` of the `n`-th roots of unity.
-/

@[expose] public section

noncomputable section

namespace HopfOpenBook

open Function Metric Set Topology unitInterval

/-- **The open book of the positive Dehn twist of the annulus is the three-sphere.** There is a
homeomorphism `h` from the open book to the unit sphere of `ℂ²` such that
1. the binding goes onto the Hopf link `z₁ z₂ = 0`,
2. off the binding, `z₁ z₂ / |z₁ z₂| = exp (2 π i t)` at the point `h [x, t]`, and
3. the closed page at time `t` goes onto the set `z₁ z₂ = |z₁ z₂| exp (2 π i t)`.

The homeomorphism is `hopfHomeo`. -/
theorem exists_homeomorph_sphere_positive :
    ∃ h : OpenBook Annulus.boundary (dehnTwist 1) ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      h '' OpenBook.binding Annulus.boundary (dehnTwist 1) = {z | z.1 0 * z.1 1 = 0} ∧
      (∀ x ∉ Annulus.boundary, ∀ t : I, let z := (h (.mk _ _ (x, t))).1
        z 0 * z 1 / ‖z 0 * z 1‖ = Complex.exp (2 * Real.pi * t * Complex.I)) ∧
      ∀ t : I, range (fun x => h (.mk _ _ (x, t))) =
        {z | z.1 0 * z.1 1 =
          ‖z.1 0 * z.1 1‖ * Complex.exp (2 * Real.pi * t * Complex.I)} := by
  refine ⟨hopfHomeo, hopfHomeo_image_binding, ?_, fun t => ?_⟩
  · intro x hx t z
    rw [← coe_toCircle_coe, ← milnorMap_hopfHomeo_mk hx t, coe_milnorMap]
  · simp only [← coe_toCircle_coe]
    exact range_hopfPage t

/-- **The open book of the negative Dehn twist of the annulus is the three-sphere.** There is a
homeomorphism `h` from the open book to the unit sphere of `ℂ²` such that
1. the binding goes onto the Hopf link `z₁ z̄₂ = 0`,
2. off the binding, `z₁ z̄₂ / |z₁ z̄₂| = exp (2 π i t)` at the point `h [x, t]`, and
3. the closed page at time `t` goes onto the set `z₁ z̄₂ = |z₁ z̄₂| exp (2 π i t)`.

The homeomorphism is `hopfHomeoNeg`. -/
theorem exists_homeomorph_sphere_negative :
    ∃ h : OpenBook Annulus.boundary (dehnTwist (-1)) ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      h '' OpenBook.binding Annulus.boundary (dehnTwist (-1)) =
        {z | z.1 0 * starRingEnd ℂ (z.1 1) = 0} ∧
      (∀ x ∉ Annulus.boundary, ∀ t : I, let z := (h (.mk _ _ (x, t))).1
        z 0 * starRingEnd ℂ (z 1) / ‖z 0 * starRingEnd ℂ (z 1)‖ =
          Complex.exp (2 * Real.pi * t * Complex.I)) ∧
      ∀ t : I, range (fun x => h (.mk _ _ (x, t))) =
        {z | z.1 0 * starRingEnd ℂ (z.1 1) =
          ‖z.1 0 * starRingEnd ℂ (z.1 1)‖ * Complex.exp (2 * Real.pi * t * Complex.I)} := by
  refine ⟨hopfHomeoNeg, ?_, ?_, fun t => ?_⟩
  · exact hopfHomeoNeg_image_binding.trans (Set.ext fun _ => mem_hopfLink_iff_conj)
  · intro x hx t z
    rw [← coe_toCircle_coe, ← milnorMapNeg_hopfHomeoNeg_mk hx t, coe_milnorMapNeg]
  · simp only [← coe_toCircle_coe]
    exact range_hopfPageNeg t

/-- The homeomorphism from the open book of the positive Dehn twist to the unit sphere of `ℝ⁴`. -/
def hopfHomeoReal : AnnulusBook 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  hopfHomeo.trans ThreeSphere.toReal

/-- The homeomorphism from the open book of the negative Dehn twist to the unit sphere of `ℝ⁴`. -/
def hopfHomeoRealNeg : AnnulusBook (-1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  hopfHomeoNeg.trans ThreeSphere.toReal

/-- The points with coordinates `x₀, x₁, x₂, x₃` in the image of the binding under `hopfHomeoReal`
are those with `x₀ = x₁ = 0` or `x₂ = x₃ = 0`. -/
theorem hopfHomeoReal_image_binding :
    hopfHomeoReal '' OpenBook.binding Annulus.boundary (dehnTwist 1) =
      {x | (x.1 0 = 0 ∧ x.1 1 = 0) ∨ (x.1 2 = 0 ∧ x.1 3 = 0)} := by
  have h : ⇑hopfHomeoReal = ThreeSphere.toReal ∘ hopfHomeo := rfl
  rw [h, image_comp, hopfHomeo_image_binding, hopfLink_eq_union]
  ext x
  obtain ⟨z, rfl⟩ := ThreeSphere.toReal.surjective x
  rw [ThreeSphere.toReal.injective.mem_set_image]
  simp [ThreeSphere.coe_toReal, Complex.ext_iff]

/-- **Which twists give the three-sphere.** The open book of the annulus with monodromy the `n`-fold
Dehn twist is homeomorphic to the three-sphere if and only if `n` is `1` or `-1`. -/
theorem nonempty_annulusBook_homeomorph_sphere_iff {n : ℤ} :
    Nonempty (OpenBook Annulus.boundary (dehnTwist n) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ n = 1 ∨ n = -1 := by
  refine ⟨fun ⟨h⟩ => ?_, ?_⟩
  · by_contra! hn
    exact (isEmpty_annulusBook_homeomorph_sphere hn.1 hn.2).false h
  · rintro (rfl | rfl)
    · exact ⟨hopfHomeoReal⟩
    · exact ⟨hopfHomeoRealNeg⟩

/-- **The twist is needed.** The open book of the annulus with trivial monodromy is not homeomorphic
to the three-sphere. -/
theorem isEmpty_annulusBook_zero_homeomorph_sphere :
    IsEmpty (AnnulusBook 0 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  isEmpty_annulusBook_homeomorph_sphere (by decide) (by decide)

/-- The open books of the positive Dehn twist and of the identity are not homeomorphic. -/
theorem isEmpty_annulusBook_one_homeomorph_zero : IsEmpty (AnnulusBook 1 ≃ₜ AnnulusBook 0) :=
  ⟨fun e => isEmpty_annulusBook_zero_homeomorph_sphere.false (e.symm.trans hopfHomeoReal)⟩

/-- **The open book of the `n`-fold Dehn twist is a lens space.** For `n ≥ 1` there is a surjective
covering map `π` from the unit sphere of `ℂ²` to the open book such that
1. `π z = π w` if and only if `w = (ζ z₁, ζ⁻¹ z₂)` for some `ζ` with `ζ ^ n = 1`, and
2. the preimage of the binding is the Hopf link `z₁ z₂ = 0`.

The map is `lensMap n`. For the `(-n)`-fold twist compose it with `annulusBookReflection n`. -/
theorem exists_isCoveringMap_sphere {n : ℕ} (hn : n ≠ 0) :
    ∃ π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → OpenBook Annulus.boundary (dehnTwist n),
      IsCoveringMap π ∧ Surjective π ∧
      (∀ z w, π z = π w ↔ ∃ ζ : ℂ, ζ ^ n = 1 ∧ w.1 0 = ζ * z.1 0 ∧ w.1 1 = ζ⁻¹ * z.1 1) ∧
      π ⁻¹' OpenBook.binding Annulus.boundary (dehnTwist n) = {z | z.1 0 * z.1 1 = 0} :=
  ⟨lensMap n, isCoveringMap_lensMap hn, lensMap_surjective hn, fun _ _ => lensMap_eq_iff hn,
    Set.ext (lensMap_mem_binding_iff n)⟩

end HopfOpenBook
