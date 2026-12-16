# HopfOpenBook

Take the closed annulus, let time run from 0 to 1, glue the end to the beginning by one Dehn twist, and collapse the time interval over every boundary point. The result is homeomorphic to the three-sphere. This Lean library gives the homeomorphism by an explicit formula and proves that it carries the two boundary circles onto the Hopf link and the time coordinate to the argument of z₁z₂. It also shows that n twists in place of one give the three-sphere only for n = 1 and n = −1, and that for n ≥ 1 they give a quotient of the three-sphere by the n-th roots of unity, a lens space.

## The space

The closed annulus is `Annulus = [0,1] × ℝ/ℤ`, with radius r and angle s. The n-fold Dehn twist is the homeomorphism

```text
dehnTwist n (r, s) = (r, s + n(1 − r))
```

It is the identity on both boundary circles (`dehnTwist_eqOn_boundary`), and twists compose by adding the integers n (`dehnTwist_trans`). So `dehnTwist n` is the n-th power of `dehnTwist 1` in the group of homeomorphisms (`dehnTwist_eq_zpow`).

For any homeomorphism φ of a topological space X and any subset B of X, `OpenBook B φ` is the quotient of X × [0,1], with the quotient topology, by the relations

- (x, 1) ∼ (φ(x), 0) for all x in X,
- (x, t) ∼ (x, u) for all x in B and all times t, u.

If φ fixes B pointwise, these are the only identifications (`OpenBook.mk_eq_mk_iff`). If moreover X is compact and Hausdorff and B is closed, then `OpenBook B φ` is compact and Hausdorff (`OpenBook.t2Space`). The *binding* is the image of B × [0,1]. `AnnulusBook n` is the case X = `Annulus`, B its boundary, φ = `dehnTwist n`.

## What is proved

Write e(s) = exp(2πis), and let S³ be the unit sphere of `EuclideanSpace ℂ (Fin 2)`. All hypotheses are stated.

**The homeomorphism.** `hopfHomeo : AnnulusBook 1 ≃ₜ ThreeSphere` sends the class of ((r, s), t) to

```math
\left( \sqrt{r}\, e(s + (1-r)t),\ \sqrt{1-r}\, e(-s + rt) \right).
```

`hopfHomeoNeg : AnnulusBook (-1) ≃ₜ ThreeSphere` sends it to

```math
\left( \sqrt{r}\, e(-s + (1-r)t),\ \sqrt{1-r}\, e(-s - rt) \right).
```

`hopfHomeoReal` and `hopfHomeoRealNeg` take values in the unit sphere of `EuclideanSpace ℝ (Fin 4)`.

**Binding, time and pages.** The table uses P = z₁z₂ for the positive twist and P = z₁z̄₂ for the negative twist. The *page* at time t is the image of `Annulus` × {t}.

| Statement | Positive twist | Negative twist |
| --- | --- | --- |
| The binding goes onto the Hopf link {P = 0} | `hopfHomeo_image_binding` | `hopfHomeoNeg_image_binding` |
| P/\|P\| = e(t) at the image of (x, t), for x not on the boundary | `milnorMap_hopfHomeo_mk` | `milnorMapNeg_hopfHomeoNeg_mk` |
| The same with `Complex.arg`, modulo 2π | `arg_hopfHomeo_mk` | `arg_hopfHomeoNeg_mk` |
| The page at time t is a closed embedding of the closed annulus | `isClosedEmbedding_hopfPage` | `isClosedEmbedding_hopfPageNeg` |
| Its image is {P = \|P\| e(t)} | `range_hopfPage` | `range_hopfPageNeg` |
| Its boundary goes onto the Hopf link | `hopfPage_image_boundary` | `hopfPageNeg_image_boundary` |
| Pages at different times in ℝ/ℤ meet exactly in the Hopf link | `range_hopfPage_inter` | `range_hopfPageNeg_inter` |
| The open page at time t is homeomorphic to the fiber of P/\|P\| over e(t) | `isHomeomorph_openPage` | `isHomeomorph_openPageNeg` |

The theorems `exists_homeomorph_sphere_positive` and `exists_homeomorph_sphere_negative` in the main module collect the first, second and fifth row in one statement. Apart from Mathlib notions it uses only the annulus with its boundary, `dehnTwist`, and `OpenBook` with its projection and binding.

**The complement of the Hopf link.** `MappingTorus φ` is the quotient of X × [0,1] by the first relation alone. If B is closed and fixed pointwise by φ, the complement of the binding in `OpenBook B φ` is homeomorphic to the mapping torus of the restriction of φ to the complement of B (`OpenBook.complBindingHomeo`). Hence S³ minus the Hopf link is homeomorphic to the mapping torus of the Dehn twist of the open annulus, with z₁z₂/|z₁z₂| as time coordinate (`hopfLinkComplHomeo`, `toCircle_time_hopfLinkComplHomeo`, and `hopfLinkComplHomeoNeg`, `toCircle_time_hopfLinkComplHomeoNeg` for z₁z̄₂).

**The fibration.** The map z₁z₂/|z₁z₂| from the complement of the Hopf link to the circle, the Milnor map of the polynomial z₁z₂, is a fiber bundle with fiber the open annulus. It is even globally trivial in the sense of Mathlib's `IsHomeomorphicTrivialFiberBundle` (`isHomeomorphicTrivialFiberBundle_milnorMap`). Around each component of the Hopf link there is an open solid torus with coordinates (u, w), |u| = 1 and |w| < 1, in which the component is w = 0 and the map is w/|w| (`milnorMap_eq_hopfTube`, `milnorMap_eq_hopfTubeSwap`). The same holds for z₁z̄₂ after applying the involution (z₁, z₂) ↦ (z₁, z̄₂) (`milnorMap_conjSndCompl`).

**Other twists.** For an integer n, the space `AnnulusBook n` is homeomorphic to the three-sphere if and only if n = 1 or n = −1 (`nonempty_annulusBook_homeomorph_sphere_iff`). In particular the open book with trivial monodromy is not the three-sphere (`isEmpty_annulusBook_zero_homeomorph_sphere`).

For n ≥ 1 there is a surjective covering map π from S³ to `AnnulusBook n` such that π(z) = π(w) if and only if w = (ζz₁, ζ⁻¹z₂) for some ζ with ζⁿ = 1. The preimage of the binding is the Hopf link (`exists_isCoveringMap_sphere`). The map π is `lensMap n`, which sends `hopfHomeo` [(r, s), t] to [(r, ns), t] (`lensMap_hopfHomeo_mk`). So `AnnulusBook n` is the lens space L(n, n − 1), if L(p, q) denotes the quotient of S³ by the maps (z₁, z₂) ↦ (ζz₁, ζ^q z₂) with ζ^p = 1. For n ≤ −1 the reflection of the next section reduces to this case.

The covering comes from the maps [(r, s), t] ↦ [(r, ks), t] from `AnnulusBook m` to `AnnulusBook (k * m)`. For every k ≥ 1 and every integer m this is the quotient covering map for the rotations of the annulus by the k-torsion of ℝ/ℤ, in the sense of Mathlib's `IsAddQuotientCoveringMap` (`isAddQuotientCoveringMap_multiCover`).

## The sign of the twist

The equations z₁z₂ = 0 and z₁z̄₂ = 0 define the same subset of S³. The two cases differ in the pages, not in the binding as a set. The reflection (r, s) ↦ (r, −s) of the annulus gives a homeomorphism between `AnnulusBook n` and `AnnulusBook (-n)` that preserves the time (`annulusBookReflection`). The map `hopfHomeoNeg` is this reflection, followed by `hopfHomeo` and by the involution (z₁, z₂) ↦ (z₁, z̄₂) of the sphere. Without the last step one would obtain a homeomorphism from `AnnulusBook (-1)` to the sphere with the pages of z₁z₂. So the sign of the twist has a meaning only relative to orientations.

The library does not define orientations. Here is the computation by hand. With the annulus oriented by (r, s), `dehnTwist 1` is a right-handed Dehn twist, and (|z₁|², arg z₁, arg z₂) is the orientation of S³ as the boundary of the unit ball in ℂ². For fixed r, the angles of z₁ and z₂ depend on (s, t) through the matrices

```math
\begin{pmatrix} 1 & 1-r \\ -1 & r \end{pmatrix}, \qquad
\begin{pmatrix} -1 & 1-r \\ -1 & -r \end{pmatrix}
```

for the positive and the negative twist. Both have determinant 1. So the two formulas preserve orientation when the open book is oriented by (r, s, t) and the sphere in this way.

## What is not proved

This is one explicit model, not a theory of open books. In particular:

- The homeomorphisms are topological. Smoothness off the binding is not stated, and orientations are not formalized.
- Many texts ask the monodromy to be the identity near the boundary and glue solid tori to the mapping torus. Here it fixes only the boundary pointwise, and the time interval over the boundary is collapsed. The equivalence of the two constructions is not formalized.
- Apart from elementary facts (the identifications, the Hausdorff property, the closed binding and its complement, and invariance under conjugation, `OpenBook.congr`), nothing is proved about `OpenBook B φ` for other pages or monodromies. It is not shown that it is a manifold.
- For |n| ≥ 2 the open book of the n-fold twist is described as a quotient of the sphere and distinguished from the sphere. Its fundamental group is not computed, and the open books for different |n| ≠ 1 are not distinguished from each other. The open book for n = 0 is only shown to be different from the sphere.
- There is no statement about plumbing, stabilization, contact structures, other knots and links, or uniqueness of open books. The Milnor fibration theorem for general polynomials is not used or proved.

## Module guide

- [OpenBook](HopfOpenBook/OpenBook.lean) defines mapping tori and open books and proves the general facts.
- [Annulus](HopfOpenBook/Annulus.lean) defines the annulus, its Dehn twists and the reflection.
- [Sphere](HopfOpenBook/Sphere.lean) contains polar coordinates, the sphere in ℂ² and its real model in ℝ⁴.
- [Homeomorphism](HopfOpenBook/Homeomorphism.lean) constructs `hopfHomeo` and `hopfHomeoNeg`.
- [HopfLink](HopfOpenBook/HopfLink.lean) treats the Hopf link, the two maps to the circle, the trivial bundle and the solid tori. It does not use open books.
- [Pages](HopfOpenBook/Pages.lean) and [Negative](HopfOpenBook/Negative.lean) prove the statements of the table and the results on the complement.
- [Covering](HopfOpenBook/Covering.lean) treats the rotations of the open books, the coverings between them and the covering by the sphere.
- [SphereCriterion](HopfOpenBook/SphereCriterion.lean) proves that only n = 1 and n = −1 give the sphere.
- [The main module](HopfOpenBook.lean) states the two summary theorems, the real version and the results for n twists.

## How the proof works

The two angles in the formula for `hopfHomeo` add up to t, so the product of the coordinates is √(r(1 − r)) e(t). This gives all statements about the time and the pages. At time 1 the formula agrees with its value at time 0 after the twist, because e(1) = 1. At r = 0 and r = 1 one coordinate vanishes and the other does not depend on t. So the formula defines a continuous map on the quotient.

Conversely, a point of S³ determines r = |z₁|². If 0 < r < 1, it determines both angles, hence t modulo 1 and then s. If r is 0 or 1, it determines s, and t does not matter. So the map is a bijection from a compact space to a Hausdorff space, hence a homeomorphism.

The map (r, s) ↦ (r, ks) of the annulus intertwines the m-fold and the km-fold twist, so it induces a map from `AnnulusBook m` to `AnnulusBook (k * m)`. Its fibers are the orbits of the rotations by the k-torsion of ℝ/ℤ, which act freely. Hence it is a covering with k sheets. For m = 1 the covering space is S³, and the rotation by a becomes (z₁, z₂) ↦ (e(a)z₁, e(−a)z₂).

If n is neither 1 nor −1, then n = km for a prime number k and an integer m. Suppose that `AnnulusBook n` were S³. The boundary circle r = 0 misses a point, and the complement of this point is ℝ³. So the covering by `AnnulusBook m` has a section over the circle. This section is a continuous function a from ℝ/ℤ to itself with k·a(s) = s. A lift of a to ℝ increases by 1/k on the unit interval, but the increase must be an integer.

## Example

```lean
import HopfOpenBook

open HopfOpenBook Metric Set unitInterval

/-- The open book of the positive twist is the unit sphere of `ℝ⁴`. -/
example : Nonempty (OpenBook Annulus.boundary (dehnTwist 1) ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨hopfHomeoReal⟩

/-- Every point of the three-sphere lies on one of the pages `z₁ z₂ = |z₁ z₂| exp (2 π i t)`. -/
example (z : ThreeSphere) : ∃ t : I, z.1 0 * z.1 1 =
    ‖z.1 0 * z.1 1‖ * Complex.exp (2 * Real.pi * t * Complex.I) := by
  obtain ⟨b, rfl⟩ := hopfHomeo.surjective z
  obtain ⟨⟨x, t⟩, rfl⟩ := OpenBook.isQuotientMap_mk.surjective b
  exact ⟨t, by simpa only [coe_toCircle_coe] using hopfHomeo_mul x t⟩

/-- At time zero the first coordinate of the image of the core circle is `√(1/2) e(s)`. -/
example (s : UnitAddCircle) :
    (hopfHomeo (.mk _ _ ((⟨1 / 2, by norm_num, by norm_num⟩, s), 0))).1 0 =
      √(1 / 2) * (AddCircle.toCircle s : ℂ) := by
  simp [hopfHomeo_mk_coord_zero]

/-- Two twists do not give the three-sphere. -/
example : ¬ Nonempty (OpenBook Annulus.boundary (dehnTwist 2) ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  simp [nonempty_annulusBook_homeomorph_sphere_iff]
```

## Boundary cases

- On the boundary circles the point does not depend on the time. For `hopfHomeo` it is (0, e(−s)) at r = 0 and (e(s), 0) at r = 1 (`hopfHomeo_mk_radius_zero`, `hopfHomeo_mk_radius_one`). For `hopfHomeoNeg` it is (0, e(−s)) at r = 0 and (e(−s), 0) at r = 1 (`hopfHomeoNeg_mk_radius_zero`, `hopfHomeoNeg_mk_radius_one`). The two components of the Hopf link are disjoint circles (`disjoint_hopfLink_components`, `hopfLinkComponentHomeo`, `hopfLinkComponentHomeoSwap`).
- The equation P = |P| e(t) of a closed page also holds on the Hopf link, where both sides are zero. The fibers of P/|P| are the open pages.
- The times 0 and 1 give the same page as a subset of S³, with parametrizations that differ by the twist (`hopfPage_one`, `hopfPageNeg_one`).
- The bundle over the complement of the Hopf link is trivial because the twist of the open annulus can be undone if the boundary is allowed to turn. The twist is visible in the closed annulus, whose boundary circles are fixed. The spaces `AnnulusBook 1` and `AnnulusBook 0` are not homeomorphic (`isEmpty_annulusBook_one_homeomorph_zero`).
- `OpenBook B φ` is defined without the assumption that φ fixes B. The results that need this assumption state it explicitly. If φ fixes B pointwise, the binding is closed if and only if B is closed (`OpenBook.isClosed_binding_iff`).
- For k = 0 the map [(r, s), t] ↦ [(r, ks), t] is defined but not surjective, and the theorems on coverings assume k ≠ 0.

## Related work

The open book of the three-sphere with binding a Hopf link and monodromy a Dehn twist is one of the standard first examples in the subject, see Etnyre, [*Lectures on open book decompositions and contact structures*](https://arxiv.org/abs/math/0409402). The map z₁z₂/|z₁z₂| is the Milnor fibration of the singularity z₁z₂ = 0.

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Topology/SurfaceMappingClass/DehnTwist.lean#L222) defines Dehn twists along annular collars in a space, and [also describes](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/LowDimTopology/ThreeManifold/SolidTorusNeighborhood/HopfShell.lean#L11) the complement of the Hopf link as a torus times an interval, with its fundamental group. Mapping tori have been formalized in several public Lean projects, for example in [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/Topology/MappingTorus/Refl.lean). This library combines a twist, the collapse of the binding and the sphere in one explicit homeomorphism. None of these projects is a dependency.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 68 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. The earlier project was developed with the assistance of other AI agents; its records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **HopfOpenBook**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
