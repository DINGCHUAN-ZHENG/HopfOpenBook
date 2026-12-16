/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Mapping tori and open books

For a self-homeomorphism `φ` of a space `X` the *mapping torus* `MappingTorus φ` is the quotient of
`X × [0, 1]` by `(x, 1) ∼ (φ x, 0)`. If `B` is a subset of `X`, the *open book* `OpenBook B φ` is
the quotient of `X × [0, 1]` by the same relation and, in addition, by `(x, t) ∼ (x, u)` for
`x ∈ B`.
The intended case is that `X` is a compact surface, `B` its boundary and `φ` a homeomorphism which
fixes every point of `B`. The image of `B × [0, 1]` is the *binding*.

## Main results

* `OpenBook.mk_eq_mk_iff`: if `φ` fixes `B` pointwise, the identifications in `OpenBook B φ` are
  exactly the two kinds listed above and no others.
* `OpenBook.t2Space`: if `X` is compact and Hausdorff, `B` is closed and `φ` fixes `B` pointwise,
  then `OpenBook B φ` is a compact Hausdorff space.
* `OpenBook.congr`: conjugate homeomorphisms have homeomorphic open books.
* `OpenBook.complBindingHomeo`: if `B` is closed and fixed pointwise by `φ`, the complement of the
  binding is homeomorphic to the mapping torus of the restriction of `φ` to the complement of `B`.
-/

@[expose] public section

namespace HopfOpenBook

open Function Set Topology unitInterval

/-- Two points of `[0, 1]` have the same image in `ℝ / ℤ` if and only if they are equal or are the
two endpoints. -/
theorem unitAddCircle_coe_eq_coe_iff {t u : I} :
    ((t : ℝ) : UnitAddCircle) = ((u : ℝ) : UnitAddCircle) ↔
      t = u ∨ (t = 1 ∧ u = 0) ∨ (t = 0 ∧ u = 1) := by
  have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
    simp
  have hmem {x : I} (hx : x ≠ 1) : (x : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨x.2.1, by simpa using lt_of_le_of_ne x.2.2 fun h => hx (Subtype.ext h)⟩
  have hinj {x y : I} (hx : x ≠ 1) (hy : y ≠ 1)
      (h : ((x : ℝ) : UnitAddCircle) = ((y : ℝ) : UnitAddCircle)) : x = y :=
    Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem hx) (hmem hy)).mp h)
  refine ⟨fun h => ?_, ?_⟩
  · rcases eq_or_ne t 1 with rfl | ht <;> rcases eq_or_ne u 1 with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, hinj hu zero_ne_one (h.symm.trans h10)⟩)
    · exact Or.inr (Or.inr ⟨hinj ht zero_ne_one (h.trans h10), rfl⟩)
    · exact Or.inl (hinj ht hu h)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact h10
    · exact h10.symm

/-- Every point of `ℝ / ℤ` is represented by a point of `[0, 1]`. -/
theorem exists_unitInterval_coe_eq (a : UnitAddCircle) :
    ∃ t : I, ((t : ℝ) : UnitAddCircle) = a := by
  obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico a
  exact ⟨⟨u, hu.1, hu.2.le⟩, rfl⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The mapping torus -/

/-- The relation on `X × [0, 1]` that generates the mapping torus of `φ`. -/
inductive MappingTorus.Rel (φ : X ≃ₜ X) : X × I → X × I → Prop
  /-- The end of the cylinder is glued to its beginning by `φ`. -/
  | glue (x : X) : Rel φ (x, 1) (φ x, 0)

/-- The mapping torus of a homeomorphism `φ : X ≃ₜ X`: the quotient of `X × [0, 1]` by the
identifications `(x, 1) ∼ (φ x, 0)`, with the quotient topology. -/
def MappingTorus (φ : X ≃ₜ X) : Type _ :=
  Quot (MappingTorus.Rel φ)

namespace MappingTorus

variable {φ : X ≃ₜ X}

/-- The mapping torus carries the quotient topology. -/
instance : TopologicalSpace (MappingTorus φ) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The point of the mapping torus represented by a pair `(x, t)`. -/
def mk (φ : X ≃ₜ X) (p : X × I) : MappingTorus φ :=
  Quot.mk _ p

/-- The projection `X × [0, 1] → MappingTorus φ` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk φ) :=
  isQuotientMap_quot_mk

/-- The end of the cylinder is glued to its beginning by `φ`. -/
theorem mk_one (x : X) : mk φ (x, 1) = mk φ (φ x, 0) :=
  Quot.sound (Rel.glue x)

/-- The time coordinate `[x, t] ↦ t` of a mapping torus, with values in `ℝ / ℤ`. -/
def time : MappingTorus φ → UnitAddCircle :=
  Quot.lift (fun p => ((p.2 : ℝ) : UnitAddCircle)) (by
    rintro _ _ ⟨x⟩
    exact unitAddCircle_coe_eq_coe_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- The time coordinate of the class of `(x, t)` is the class of `t`. -/
@[simp]
theorem time_mk (x : X) (t : I) : time (mk φ (x, t)) = ((t : ℝ) : UnitAddCircle) :=
  rfl

/-- The time coordinate of a mapping torus is continuous. -/
theorem continuous_time : Continuous (time : MappingTorus φ → UnitAddCircle) :=
  isQuotientMap_mk.continuous_iff.mpr
    ((AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_snd))

end MappingTorus

/-! ### The open book -/

/-- The relation on `X × [0, 1]` that generates the open book with page `X`, boundary `B` and
monodromy `φ`. -/
inductive OpenBook.Rel (B : Set X) (φ : X ≃ₜ X) : X × I → X × I → Prop
  /-- The end of the cylinder is glued to its beginning by `φ`. -/
  | glue (x : X) : Rel B φ (x, 1) (φ x, 0)
  /-- Over a point of `B` the whole time interval is collapsed to a point. -/
  | collapse (x : X) (hx : x ∈ B) (t u : I) : Rel B φ (x, t) (x, u)

/-- The open book with page `X`, boundary `B ⊆ X` and monodromy `φ : X ≃ₜ X`: the quotient of
`X × [0, 1]` by the identifications `(x, 1) ∼ (φ x, 0)` for all `x`, and `(x, t) ∼ (x, u)` for
`x ∈ B`. It carries the quotient topology.

The definition makes sense for every `φ`. It has its usual meaning if `φ` fixes `B` pointwise, and
the theorems below assume this where it is needed. Many texts require the monodromy to be the
identity near the boundary and glue solid tori to the mapping torus. Here the time interval over `B`
is collapsed instead. The equivalence of the two constructions is not formalized. -/
def OpenBook (B : Set X) (φ : X ≃ₜ X) : Type _ :=
  Quot (OpenBook.Rel B φ)

namespace OpenBook

variable {B : Set X} {φ : X ≃ₜ X}

/-- The open book carries the quotient topology. -/
instance : TopologicalSpace (OpenBook B φ) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- An open book with compact page is compact. -/
instance [CompactSpace X] : CompactSpace (OpenBook B φ) :=
  inferInstanceAs (CompactSpace (Quot _))

/-- The point of the open book represented by a pair `(x, t)`, where `x` is a point of the page and
`t` is the time. -/
def mk (B : Set X) (φ : X ≃ₜ X) (p : X × I) : OpenBook B φ :=
  Quot.mk _ p

/-- The projection `X × [0, 1] → OpenBook B φ` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk B φ) :=
  isQuotientMap_quot_mk

/-- The end of the cylinder is glued to its beginning by `φ`. -/
theorem mk_one (x : X) : mk B φ (x, 1) = mk B φ (φ x, 0) :=
  Quot.sound (Rel.glue x)

/-- Over a point of `B` all times give the same point. -/
theorem mk_eq_mk_of_mem {x : X} (hx : x ∈ B) (t u : I) : mk B φ (x, t) = mk B φ (x, u) :=
  Quot.sound (Rel.collapse x hx t u)

/-- A homeomorphism that fixes the points of `B` preserves `B`. -/
theorem apply_mem_iff (hφ : EqOn φ id B) {x : X} : φ x ∈ B ↔ x ∈ B :=
  ⟨fun h => by rwa [φ.injective (hφ h)] at h, fun h => by rwa [hφ h]⟩

/-- **The identifications in an open book.** Let `φ` fix every point of `B`. Two pairs `(x, t)` and
`(y, u)` represent the same point of `OpenBook B φ` if and only if they are equal, or `x = y` is a
point of `B`, or they are the two ends `(x, 1)`, `(φ x, 0)` of the gluing, in either order. -/
theorem mk_eq_mk_iff (hφ : EqOn φ id B) {x y : X} {t u : I} :
    mk B φ (x, t) = mk B φ (y, u) ↔
      (x = y ∧ (t = u ∨ x ∈ B)) ∨ (t = 1 ∧ u = 0 ∧ y = φ x) ∨ (t = 0 ∧ u = 1 ∧ x = φ y) := by
  let S (p q : X × I) : Prop :=
    (p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ∈ B)) ∨ (p.2 = 1 ∧ q.2 = 0 ∧ q.1 = φ p.1) ∨
      (p.2 = 0 ∧ q.2 = 1 ∧ p.1 = φ q.1)
  have hS : Equivalence S := by
    refine ⟨fun p => Or.inl ⟨rfl, Or.inl rfl⟩, ?_, ?_⟩
    · rintro ⟨x, t⟩ ⟨y, u⟩ (⟨rfl, h⟩ | h | h)
      · exact Or.inl ⟨rfl, h.imp_left Eq.symm⟩
      · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)
      · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
    · rintro ⟨x, t⟩ ⟨y, u⟩ ⟨z, v⟩ h₁ h₂
      dsimp only [S] at h₁ h₂ ⊢
      rcases h₁ with ⟨rfl, rfl | hx⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact h₂
      · rcases h₂ with ⟨rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact Or.inl ⟨rfl, Or.inr hx⟩
        · exact Or.inl ⟨(hφ hx).symm, Or.inr hx⟩
        · exact Or.inl ⟨hφ ((apply_mem_iff hφ).mp hx), Or.inr hx⟩
      · rcases h₂ with ⟨rfl, rfl | hx⟩ | ⟨h, -, -⟩ | ⟨-, rfl, h⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · have hx' := (apply_mem_iff hφ).mp hx
          exact Or.inl ⟨(hφ hx').symm, Or.inr hx'⟩
        · exact absurd h zero_ne_one
        · exact Or.inl ⟨φ.injective h, Or.inl rfl⟩
      · rcases h₂ with ⟨rfl, rfl | hx⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -, -⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact Or.inl ⟨hφ hx, Or.inr ((apply_mem_iff hφ).mpr hx)⟩
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · exact absurd h one_ne_zero
  constructor
  · intro h
    have hle : Rel B φ ≤ S := by
      rintro _ _ (⟨x⟩ | ⟨x, hx, t, u⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, Or.inr hx⟩
    exact hS.eqvGen_iff.mp (Relation.EqvGen.mono hle _ _ (Quot.eqvGen_exact h))
  · rintro (⟨rfl, rfl | hx⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · exact mk_eq_mk_of_mem hx t u
    · exact mk_one x
    · exact (mk_one y).symm

/-- If `t` and `u` have the same image in `ℝ / ℤ`, then every point of the page at time `u` is a
point of the page at time `t`. -/
theorem exists_mk_eq {t u : I} (h : ((t : ℝ) : UnitAddCircle) = ((u : ℝ) : UnitAddCircle))
    (x : X) : ∃ y, mk B φ (y, t) = mk B φ (x, u) := by
  rcases unitAddCircle_coe_eq_coe_iff.mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨x, rfl⟩
  · exact ⟨φ.symm x, by rw [mk_one, φ.apply_symm_apply]⟩
  · exact ⟨φ x, (mk_one x).symm⟩

/-- The binding of an open book: the image of `B × [0, 1]`. -/
def binding (B : Set X) (φ : X ≃ₜ X) : Set (OpenBook B φ) :=
  mk B φ '' (B ×ˢ univ)

/-- The class of `(x, t)` lies in the binding if and only if `x ∈ B`. -/
@[simp]
theorem mk_mem_binding_iff (hφ : EqOn φ id B) {x : X} {t : I} :
    mk B φ (x, t) ∈ binding B φ ↔ x ∈ B := by
  refine ⟨?_, fun hx => ⟨(x, t), ⟨hx, mem_univ t⟩, rfl⟩⟩
  rintro ⟨⟨y, u⟩, ⟨hy : y ∈ B, -⟩, h⟩
  rcases (mk_eq_mk_iff hφ).mp h with ⟨rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact hy
  · exact (apply_mem_iff hφ).mpr hy
  · exact (apply_mem_iff hφ).mp hy

/-- The binding is closed if and only if `B` is closed. -/
theorem isClosed_binding_iff (hφ : EqOn φ id B) : IsClosed (binding B φ) ↔ IsClosed B := by
  have : mk B φ ⁻¹' binding B φ = Prod.fst ⁻¹' B := by
    ext ⟨x, t⟩
    simp [hφ]
  rw [← isQuotientMap_mk.isClosed_preimage, this]
  exact ⟨fun h => h.preimage (Continuous.prodMk_left (0 : I)), fun h => h.preimage continuous_fst⟩

/-- The binding is closed if `B` is closed. -/
theorem isClosed_binding (hB : IsClosed B) (hφ : EqOn φ id B) : IsClosed (binding B φ) :=
  (isClosed_binding_iff hφ).mpr hB

/-! ### The Hausdorff property -/

/-- **Open books are Hausdorff.** Let the page be compact and Hausdorff, let `B` be closed and let
`φ` fix every point of `B`. Then `OpenBook B φ` is a Hausdorff space. -/
theorem t2Space [CompactSpace X] [T2Space X] (hB : IsClosed B) (hφ : EqOn φ id B) :
    T2Space (OpenBook B φ) := by
  -- The identifications form a closed subset of the square of `X × [0, 1]`.
  have hK : IsClosed {p : (X × I) × (X × I) | mk B φ p.1 = mk B φ p.2} := by
    have h : {p : (X × I) × (X × I) | mk B φ p.1 = mk B φ p.2} =
        {p | (p.1.1 = p.2.1 ∧ (p.1.2 = p.2.2 ∨ p.1.1 ∈ B)) ∨
          (p.1.2 = 1 ∧ p.2.2 = 0 ∧ p.2.1 = φ p.1.1) ∨
          (p.1.2 = 0 ∧ p.2.2 = 1 ∧ p.1.1 = φ p.2.1)} :=
      Set.ext fun _ => mk_eq_mk_iff hφ
    have h₁ := hB.preimage (continuous_fst.comp continuous_fst : Continuous
      fun p : (X × I) × (X × I) => p.1.1)
    rw [h]
    exact (((isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).union h₁)).union
        (((isClosed_eq (by fun_prop) (by fun_prop)).inter
          ((isClosed_eq (by fun_prop) (by fun_prop)).inter
            (isClosed_eq (by fun_prop) (by fun_prop)))).union
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          ((isClosed_eq (by fun_prop) (by fun_prop)).inter
            (isClosed_eq (by fun_prop) (by fun_prop))))))
  -- Hence the projection is a closed map.
  have hq : IsClosedMap (mk B φ) := fun C hC => by
    rw [← isQuotientMap_mk.isClosed_preimage]
    have h : mk B φ ⁻¹' (mk B φ '' C) =
        Prod.snd '' ({p : (X × I) × (X × I) | mk B φ p.1 = mk B φ p.2} ∩ Prod.fst ⁻¹' C) := by
      ext p
      exact ⟨fun ⟨c, hc, h⟩ => ⟨(c, p), ⟨h, hc⟩, rfl⟩, fun ⟨⟨c, _⟩, ⟨h, hc⟩, hp⟩ => hp ▸ ⟨c, hc, h⟩⟩
    rw [h]
    exact ((hK.inter (hC.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  -- Two different fibers have disjoint neighborhoods, which can be taken saturated.
  have hfib (p : X × I) : IsCompact (mk B φ ⁻¹' {mk B φ p}) :=
    (hK.preimage (Continuous.prodMk_left p)).isCompact
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨p, rfl⟩ := isQuotientMap_mk.surjective a
  obtain ⟨q, rfl⟩ := isQuotientMap_mk.surjective b
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hfib p) (hfib q)
    ((disjoint_singleton.mpr hab).preimage _)
  refine ⟨(mk B φ '' Uᶜ)ᶜ, (mk B φ '' Vᶜ)ᶜ, (hq _ hU.isClosed_compl).isOpen_compl,
    (hq _ hV.isClosed_compl).isOpen_compl, ?_, ?_, disjoint_left.mpr fun c hc hc' => ?_⟩
  · rintro ⟨x, hx, h⟩
    exact hx (hpU h)
  · rintro ⟨x, hx, h⟩
    exact hx (hqV h)
  · obtain ⟨x, rfl⟩ := isQuotientMap_mk.surjective c
    exact disjoint_left.mp hUV (not_not.mp fun h => hc ⟨x, h, rfl⟩)
      (not_not.mp fun h => hc' ⟨x, h, rfl⟩)

/-! ### Conjugate monodromies -/

/-- A homeomorphism `e` of pages which matches the boundaries and conjugates `φ` to `ψ` induces a
homeomorphism of open books, `[x, t] ↦ [e x, t]`. -/
def congr {C : Set Y} {ψ : Y ≃ₜ Y} (e : X ≃ₜ Y) (hB : ∀ x, x ∈ B ↔ e x ∈ C)
    (he : ∀ x, e (φ x) = ψ (e x)) : OpenBook B φ ≃ₜ OpenBook C ψ where
  toFun := Quot.map (Prod.map e id) (by
    rintro _ _ (⟨x⟩ | ⟨x, hx, t, u⟩)
    · simpa only [Prod.map, he] using! Rel.glue (B := C) (φ := ψ) (e x)
    · exact Rel.collapse (e x) ((hB x).mp hx) t u)
  invFun := Quot.map (Prod.map e.symm id) (by
    rintro _ _ (⟨y⟩ | ⟨y, hy, t, u⟩)
    · have : e.symm (ψ y) = φ (e.symm y) := by
        rw [e.symm_apply_eq, he, e.apply_symm_apply]
      simpa only [Prod.map, this] using! Rel.glue (B := B) (φ := φ) (e.symm y)
    · exact Rel.collapse (e.symm y) ((hB _).mpr (by rwa [e.apply_symm_apply])) t u)
  left_inv := by
    rintro ⟨x, t⟩
    exact congrArg (mk B φ) (Prod.ext (e.symm_apply_apply x) rfl)
  right_inv := by
    rintro ⟨y, t⟩
    exact congrArg (mk C ψ) (Prod.ext (e.apply_symm_apply y) rfl)
  continuous_toFun := isQuotientMap_mk.continuous_iff.mpr
    (isQuotientMap_mk.continuous.comp (e.continuous.prodMap continuous_id))
  continuous_invFun := isQuotientMap_mk.continuous_iff.mpr
    (isQuotientMap_mk.continuous.comp (e.symm.continuous.prodMap continuous_id))

/-- The value of `OpenBook.congr` on the class of `(x, t)`. -/
@[simp]
theorem congr_mk {C : Set Y} {ψ : Y ≃ₜ Y} (e : X ≃ₜ Y) (hB : ∀ x, x ∈ B ↔ e x ∈ C)
    (he : ∀ x, e (φ x) = ψ (e x)) (x : X) (t : I) :
    congr e hB he (mk B φ (x, t)) = mk C ψ (e x, t) :=
  rfl

/-! ### The complement of the binding -/

/-- The restriction of `φ` to the complement of `B`, if `φ` fixes the points of `B`. -/
def complHomeo (hφ : EqOn φ id B) : ↥(Bᶜ) ≃ₜ ↥(Bᶜ) :=
  φ.subtype fun _ => (apply_mem_iff hφ).not.symm

/-- The value of `OpenBook.complHomeo`. -/
@[simp]
theorem coe_complHomeo (hφ : EqOn φ id B) (x : ↥(Bᶜ)) : (complHomeo hφ x : X) = φ x :=
  rfl

/-- The map `[x, t] ↦ [x, t]` from the mapping torus over the complement of `B` to the complement of
the binding. It is a homeomorphism by `OpenBook.isHomeomorph_ofMappingTorus`. -/
def ofMappingTorus (hφ : EqOn φ id B) : MappingTorus (complHomeo hφ) → ↥((binding B φ)ᶜ) :=
  Quot.lift (fun p => ⟨mk B φ (p.1, p.2), (mk_mem_binding_iff hφ).not.mpr p.1.2⟩) (by
    rintro _ _ ⟨x⟩
    exact Subtype.ext (mk_one (x : X)))

/-- The mapping torus over the complement of `B` is homeomorphic to the complement of the
binding. -/
theorem isHomeomorph_ofMappingTorus (hB : IsClosed B) (hφ : EqOn φ id B) :
    IsHomeomorph (ofMappingTorus hφ) := by
  have hmk (p : ↥(Bᶜ) × I) : ((ofMappingTorus hφ (.mk _ p) : ↥((binding B φ)ᶜ)) : OpenBook B φ) =
      mk B φ (p.1, p.2) := rfl
  rw [isHomeomorph_iff_isQuotientMap_injective]
  constructor
  · -- The cylinder over the complement of `B` is an open saturated subset of `X × [0, 1]`.
    let e : ↥(Bᶜ) × I ≃ₜ ↥(mk B φ ⁻¹' (binding B φ)ᶜ) :=
      { toFun := fun p => ⟨(p.1, p.2), (mk_mem_binding_iff hφ).not.mpr p.1.2⟩
        invFun := fun p => (⟨p.1.1, (mk_mem_binding_iff (t := p.1.2) hφ).not.mp p.2⟩, p.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hq := (isQuotientMap_mk (B := B) (φ := φ)).restrictPreimage_isOpen
      (isClosed_binding hB hφ).isOpen_compl
    have hcont : Continuous (ofMappingTorus hφ) :=
      MappingTorus.isQuotientMap_mk.continuous_iff.mpr (hq.comp e.isQuotientMap).continuous
    exact (hq.comp e.isQuotientMap).of_comp MappingTorus.isQuotientMap_mk.continuous hcont
  · rintro ⟨x, t⟩ ⟨y, u⟩ h
    have h' : mk B φ (x, t) = mk B φ (y, u) := congrArg Subtype.val h
    rcases (mk_eq_mk_iff hφ).mp h' with ⟨hxy, rfl | hx⟩ | ⟨rfl, rfl, hy⟩ | ⟨rfl, rfl, hx⟩
    · rw [Subtype.ext hxy]
    · exact absurd hx x.2
    · obtain rfl : y = complHomeo hφ x := Subtype.ext hy
      exact MappingTorus.mk_one x
    · obtain rfl : x = complHomeo hφ y := Subtype.ext hx
      exact (MappingTorus.mk_one y).symm

/-- **The complement of the binding.** If `B` is closed and `φ` fixes it pointwise, then the
complement of the binding in `OpenBook B φ` is homeomorphic to the mapping torus of the restriction
of `φ` to the complement of `B`. -/
noncomputable def complBindingHomeo (hB : IsClosed B) (hφ : EqOn φ id B) :
    ↥((binding B φ)ᶜ) ≃ₜ MappingTorus (complHomeo hφ) :=
  ((isHomeomorph_ofMappingTorus hB hφ).homeomorph _).symm

/-- The inverse of `OpenBook.complBindingHomeo` is `[x, t] ↦ [x, t]`. -/
@[simp]
theorem coe_complBindingHomeo_symm_mk (hB : IsClosed B) (hφ : EqOn φ id B) (x : ↥(Bᶜ)) (t : I) :
    ((complBindingHomeo hB hφ).symm (.mk _ (x, t)) : OpenBook B φ) = mk B φ (x, t) :=
  rfl

end OpenBook

end HopfOpenBook
