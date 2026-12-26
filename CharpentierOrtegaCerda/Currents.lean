/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Currents.Form.Lemma25Form
public import CharpentierOrtegaCerda.Currents.Theorem21Prime

/-!
# Theorem 1′ and Lemmas 3 and 4 for general forms and currents

The results of §2 of the paper in their generality; the divisor forms are `COC.theorem1'`,
`COC.lemma3` and `COC.lemma4`. The paper is part of chapter 2 of the thesis of J. Ortega-Cerdà
(MR2714969), where these are Theorem 2.1′, Lemmas 2.5 and 2.6; the files in `Currents/` come from
its formalization and keep the numbers of the thesis (`VENDORED.md`).

* A current `Θ` is given by its coefficients `θ_jk` (`ZB.ClosedPositiveCurrent`), and
  `i∂∂̄u = Θ` holds in the sense of distributions (`ZB.IsSolution`).
* `κ₁ z₂` and `κ₂ z₁` are the slices `θ₁₁(·, z₂)` and `θ₂₂(z₁, ·)` (`ZB.IsSlicing`). They exist for
  every current (`ZB.exists_isSlicing`) and are determined for almost every `z₂` and `z₁`: the
  bounds (b) and (b') are for almost every `z`.
* `Currents.blaschkeMass κ₁ κ₂` is the mass `∫ δ (θ₁₁ + θ₂₂)`, with `δ` the distance to the boundary
  of the bidisc. It is comparable to the mass `∫ δ |θ|` of (c).
-/

public section

open MeasureTheory Metric Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace COC

/-- **Theorem 1′** for closed positive currents, with the bound in `L¹(D²)` that its proof
gives. Hypotheses: (a) `θ₁₂` vanishes near the tori `T_{r¹_n} × T_{r²_n}`; (b) near these tori the
masses of the slices are at most `M`; (c) `∫ δ |θ| ≤ A`. -/
theorem theorem1'_current : ∃ C : ℝ≥0, ∀ (Θ : ZB.ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ)
    (r₁ r₂ : ℕ → ℝ) (M A : ℝ≥0), ZB.IsSlicing Θ κ₁ κ₂ → (∀ n, r₁ n < 1) → (∀ n, r₂ n < 1) →
      Tendsto r₁ atTop (𝓝 1) → Tendsto r₂ atTop (𝓝 1) →
        (∀ n, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ torus (r₁ n) (r₂ n) ⊆ U ∧
          Currents.VanishesOn Θ U) →
        (∀ n, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ torus (r₁ n) (r₂ n) ⊆ U ∧
          ∀ᵐ z ∂volume.restrict U, κ₁ z.2 (ball 0 (r₁ n)) + κ₂ z.1 (ball 0 (r₂ n)) ≤ M) →
        Currents.blaschkeMass κ₁ κ₂ ≤ A → ∃ u, ZB.IsSolution Θ u ∧
          (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
            ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ C * (M + A) :=
  Currents.theorem2_1_prime

/-- **Lemma 3** for every closed real `(1,1)`-form `θ` with coefficients in `C^∞(D̄²)`: the
equation `i∂∂̄v = θ` has a solution, smooth up to the boundary, with explicit values on the torus.
The sign of the term over `Δ = {|ξ₁| = |ξ₂|}` is corrected; as the form integrated there is exact,
the term is written as an integral over the torus `∂Δ` (`Currents.formTorusTerm`). -/
theorem lemma3_current {θ : Fin 2 → Fin 2 → ℂ × ℂ → ℂ} (hθ : Currents.IsClosedRealForm θ) :
    ∃ v : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ∀ j k, Currents.leviCoeff v j k z = θ j k z) ∧
        ∀ z ∈ torus 1 1, v z = Currents.formSlicePotential θ z + Currents.formTorusTerm θ z :=
  Currents.lemma2_5_form hθ

/-- **Lemma 4** (Rudin's theorem with bounds) for closed positive currents. Hypotheses: (a') `θ₁₂`
vanishes in `{|z₁| > r, |z₂| > r}`; (b') there the masses of the slices are at most `M`; (c')
`∫ δ |θ| ≤ A`. The constant is absolute. -/
theorem lemma4_current : ∃ C : ℝ≥0, ∀ (Θ : ZB.ClosedPositiveCurrent) (κ₁ κ₂ : Kernel ℂ ℂ) (r : ℝ)
    (M A : ℝ≥0), ZB.IsSlicing Θ κ₁ κ₂ → r < 1 → Currents.VanishesOn Θ (corner r) →
      (∀ᵐ z ∂volume.restrict (corner r), κ₁ z.2 ZB.disc + κ₂ z.1 ZB.disc ≤ M) →
        Currents.blaschkeMass κ₁ κ₂ ≤ A → ∃ u, ZB.IsSolution Θ u ∧
          (∀ᵐ z ∂volume.restrict (ZB.bidisc : Set (ℂ × ℂ)), u z ≤ 0) ∧
            ∫⁻ z in (ZB.bidisc : Set (ℂ × ℂ)), ‖u z‖ₑ ≤ C * (M + A) :=
  Currents.lemma2_6

end COC
