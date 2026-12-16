/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import HopfOpenBook.Covering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Only a single twist gives the three-sphere

If `n` is neither `1` nor `-1`, the open book of the `n`-fold Dehn twist is not homeomorphic to the
three-sphere.

For the proof, write `n = k m` with a prime number `k`. For `n = 0` any prime number will do. The
map `multiCover` from `AnnulusBook m` to `AnnulusBook n` is a covering with `k` sheets. Suppose that
`AnnulusBook n` is the three-sphere. The component `r = 0` of the binding misses a point, and the
complement of this point is homeomorphic to `ℝ³`. So the covering has a section over this
complement, and in particular over the component. The covering sends the point with angle `s` of the
component `r = 0` to the point with angle `k s`. So the section gives a continuous function `a` from
`ℝ / ℤ` to itself with `k a(s) = s`. Such a function does not exist. A lift of `a` to the real line
would increase by `1 / k` on the unit interval, but the increase must be an integer.
-/

@[expose] public section

noncomputable section

namespace HopfOpenBook

open AddCircle (toCircle)
open Function Metric Set Topology unitInterval

/-- The function `[(r, s), t] ↦ (1 - r) · e(s - n r t)` on the open book of the `n`-fold twist. On
the component `r = 0` of the binding it is `e(s)`. -/
def bindingCoord (n : ℤ) : AnnulusBook n → ℂ :=
  Quot.lift (fun p => ((1 - p.1.1 : ℝ) : ℂ) *
    toCircle (p.1.2 - ((n * (p.1.1 * p.2) : ℝ) : UnitAddCircle))) (by
    rintro _ _ (⟨⟨r, s⟩⟩ | ⟨⟨r, s⟩, h | h, t, u⟩)
    · have h : ((n * (1 - r) : ℝ) : UnitAddCircle) = -((n * r : ℝ) : UnitAddCircle) := by
        have hn : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, by simp⟩
        rw [mul_sub, mul_one, AddCircle.coe_sub, hn, zero_sub]
      simp only [dehnTwist_apply, h]
      simp [sub_eq_add_neg]
    · obtain rfl : r = 0 := h
      simp
    · obtain rfl : r = 1 := h
      simp)

/-- The function `bindingCoord` is continuous. -/
theorem continuous_bindingCoord (n : ℤ) : Continuous (bindingCoord n) := by
  have hc : Continuous fun s : UnitAddCircle => (toCircle s : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact OpenBook.isQuotientMap_mk.continuous_iff.mpr (by
    change Continuous fun p : Annulus × I => ((1 - p.1.1 : ℝ) : ℂ) *
      toCircle (p.1.2 - ((n * (p.1.1 * p.2) : ℝ) : UnitAddCircle))
    fun_prop)

/-- For `k ≠ 1` there is no continuous function `a` from `ℝ / ℤ` to itself with `k a(s) = s` for all
`s`. -/
theorem not_exists_continuous_division {k : ℕ} (hk : k ≠ 1) :
    ¬ ∃ a : UnitAddCircle → UnitAddCircle, Continuous a ∧ ∀ s, k • a s = s := by
  rintro ⟨a, ha, hs⟩
  let g : C(ℝ, UnitAddCircle) := ⟨fun x => a x, ha.comp (AddCircle.continuous_mk' 1)⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts g 0 y hy
  have hF' (x : ℝ) : ((F x : ℝ) : UnitAddCircle) = a x := congrFun hF x
  have hint (x : ℝ) : k * F x - x ∈ range ((↑) : ℤ → ℝ) := by
    have h : ((k * F x - x : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, ← nsmul_eq_mul, AddCircle.coe_nsmul, hF', hs, sub_self]
    simpa using (AddCircle.coe_eq_zero_iff 1).mp h
  have hZ : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    ⟨Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology⟩
  have hconst := isPreconnected_univ.constant_of_mapsTo hZ (f := fun x : ℝ => k * F x - x)
    (by fun_prop) (fun x _ => hint x) (mem_univ 1) (mem_univ 0)
  obtain ⟨j, hj⟩ : F 1 - F 0 ∈ range ((↑) : ℤ → ℝ) := by
    have h : ((F 1 - F 0 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hF', hF', AddCircle.coe_period 1, AddCircle.coe_zero, sub_self]
    simpa using (AddCircle.coe_eq_zero_iff 1).mp h
  have h : (k * j : ℝ) = 1 := by
    rw [hj]
    linarith
  have h' : (k : ℤ) * j = 1 := by exact_mod_cast h
  exact hk (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg k) h')

/-- **Only a single twist, positive or negative, gives the three-sphere.** If `n` is neither `1` nor
`-1`, the open book of the annulus with monodromy the `n`-fold Dehn twist is not homeomorphic to the
three-sphere. -/
theorem isEmpty_annulusBook_homeomorph_sphere {n : ℤ} (h1 : n ≠ 1) (h2 : n ≠ -1) :
    IsEmpty (AnnulusBook n ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨k, hk, m, hm⟩ : ∃ k : ℕ, k.Prime ∧ ∃ m : ℤ, n = k * m := by
    obtain ⟨k, hk, hkn⟩ := Nat.exists_prime_and_dvd (n := n.natAbs) (by omega)
    exact ⟨k, hk, Int.natCast_dvd.mpr hkn⟩
  have hcov := (isAddQuotientCoveringMap_multiCover hk.ne_zero hm).isCoveringMap
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  -- The component `r = 0` of the binding misses the point `p`.
  let p := h (.mk _ _ ((1, 0), 0))
  let γ (s : UnitAddCircle) : AnnulusBook n := .mk _ _ ((0, s), 0)
  have hγ : Continuous γ := OpenBook.isQuotientMap_mk.continuous.comp (by fun_prop)
  have hp (s : UnitAddCircle) : h (γ s) ≠ p := fun hs => by
    rcases (OpenBook.mk_eq_mk_iff (dehnTwist_eqOn_boundary n)).mp (h.injective hs) with
      ⟨hx, -⟩ | ⟨h01, -⟩ | ⟨-, h01, -⟩
    · exact zero_ne_one (congrArg Prod.fst hx)
    · exact zero_ne_one h01
    · exact zero_ne_one h01
  -- The covering has a section over the complement of `p`, by stereographic projection.
  let e := stereographic' 3 p
  have he : Continuous e.symm := by
    have h := e.continuousOn_symm
    rwa [stereographic'_target, continuousOn_univ] at h
  let g : C(EuclideanSpace ℝ (Fin 3), AnnulusBook n) :=
    ⟨h.symm ∘ e.symm, h.symm.continuous.comp he⟩
  obtain ⟨a, ha⟩ := multiCover_surjective hk.ne_zero hm (g 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts g 0 a ha
  have hmem (s : UnitAddCircle) : h (γ s) ∈ e.source := by
    rw [stereographic'_source]
    exact hp s
  -- So the component `r = 0` lifts to a loop `l` in `AnnulusBook m`.
  let l (s : UnitAddCircle) : AnnulusBook m := F (e (h (γ s)))
  have hl : Continuous l :=
    F.continuous.comp (e.continuousOn.comp_continuous (h.continuous.comp hγ) hmem)
  have hlγ (s : UnitAddCircle) : multiCover k hm (l s) = γ s := by
    calc multiCover k hm (l s) = g (e (h (γ s))) := congrFun hF _
      _ = h.symm (h (γ s)) := congrArg h.symm (e.left_inv (hmem s))
      _ = γ s := h.symm_apply_apply _
  -- The angle `c s` of the point `l s` satisfies `k • c s = s`.
  have hangle (s : UnitAddCircle) :
      ∃ c : UnitAddCircle, k • c = s ∧ bindingCoord m (l s) = toCircle c := by
    obtain ⟨⟨⟨r, c⟩, t⟩, hc⟩ := OpenBook.isQuotientMap_mk.surjective (l s)
    have hs := hlγ s
    rw [← hc, multiCover_mk] at hs
    have hb : (r, k • c) = ((0, s) : Annulus) := by
      rcases (OpenBook.mk_eq_mk_iff (dehnTwist_eqOn_boundary n)).mp hs with
        ⟨hx, -⟩ | ⟨-, -, hx⟩ | ⟨-, h01, -⟩
      · exact hx
      · refine (dehnTwist n).injective ?_
        rw [← hx]
        exact (dehnTwist_eqOn_boundary n (Or.inl rfl)).symm
      · exact absurd h01 zero_ne_one
    obtain ⟨rfl, hcs⟩ := Prod.mk.inj hb
    refine ⟨c, hcs, ?_⟩
    rw [← hc]
    simp [bindingCoord, OpenBook.mk]
  choose c hcs hcl using hangle
  refine not_exists_continuous_division hk.ne_one ⟨c, ?_, hcs⟩
  have hc : Continuous fun s => toCircle (c s) := by
    refine Continuous.subtype_mk (((continuous_bindingCoord m).comp hl).congr hcl) _
  exact ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.continuous.comp hc).congr
    fun s => by
      rw [comp_apply, ← AddCircle.homeomorphCircle_apply (one_ne_zero (α := ℝ)),
        Homeomorph.symm_apply_apply]

end HopfOpenBook
