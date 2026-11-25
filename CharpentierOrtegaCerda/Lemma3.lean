/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Basic
import CharpentierOrtegaCerda.Laurent
import CharpentierOrtegaCerda.Lemma3.Slice
import CharpentierOrtegaCerda.Polydisc

/-!
# M07 — Lemma 3 (divisor form)

Explicit boundary values on `T²` of a solution of `i∂∂̄u = θ_H` (blueprint `M07_Lemma3.md`).

The paper proves Lemma 3 with Andersson's minimal-`L²(T²)` solution operator and Stokes' formula
on `Δ = {|ξ₁| = |ξ₂|}`.  At the divisor level we use a Laurent-series argument instead.  On a
product of annuli `A × A` around `T²` (`A = {s₀ < |w| < R}`), `H = z₁ ^ m z₂ ^ n e^Φ`
(`exists_log_prod_annulus`).  Put
`G = -P₁⁺P₂⁺Φ + conj (P₁⁻P₂⁻Φ (1/z̄₁, 1/z̄₂)) + i Im P₁⁺P₂⁺Φ(0)` (`lemma3Correction`).  On `T²`,
`I - P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻` gives `log |H| + Re G = Re P₁⁻Φ + Re P₂⁻Φ`, and
`Re P₁⁻Φ(·, z₂) = Σ_a log |z₁ - a|` over the zeros of `H(·, z₂)` (`re_lminus_eq_finsum`).
-/

open Metric Set Filter Topology Complex ComplexConjugate
open scoped Real

namespace COC

/-- The holomorphic correction `G` of Lemma 3, built from a logarithm `Φ` of `H / (z₁^m z₂^n)` on a
product of annuli containing the tori of radii `ρ < 1 < ρ'`:
`G = -P₁⁺P₂⁺Φ + reflectMinus ρ Φ + i · Im (P₁⁺P₂⁺Φ (0))`. -/
noncomputable def lemma3Correction (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  -lplus₁ ρ' (lplus₂ ρ' Φ) z + reflectMinus ρ Φ z + I * ((lplus₁ ρ' (lplus₂ ρ' Φ) 0).im : ℂ)

/-- The real part of the iterated circle mean of `Φ` over `T²` is the torus mean of `Re Φ`. -/
theorem re_circleAverage_circleAverage {Φ : ℂ × ℂ → ℂ}
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1)) :
    (Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1) 0 1).re =
      torusAverage (fun z ↦ (Φ z).re) 1 1 := by
  sorry

/-- On `T²`, `log |z₁ ^ m z₂ ^ n e^{Φ(z)}| = Re Φ(z)`. -/
theorem log_norm_eq_re_of_eq {H Φ : ℂ × ℂ → ℂ} {m n : ℤ} {z : ℂ × ℂ} (hz : z ∈ torus 1 1)
    (h : H z = z.1 ^ m * z.2 ^ n * exp (Φ z)) : Real.log ‖H z‖ = (Φ z).re := by
  sorry

/-- The value of the correction at the origin. -/
theorem lemma3Correction_zero (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) :
    lemma3Correction ρ ρ' Φ 0 = ((-(lplus₁ ρ' (lplus₂ ρ' Φ) 0).re : ℝ) : ℂ) := by
  sorry

/-- The correction is holomorphic on the polydisc of radius `min ρ' ρ⁻¹`. -/
theorem differentiableOn_lemma3Correction {Φ : ℂ × ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hΦρ : ContinuousOn Φ (sphere (0 : ℂ) ρ ×ˢ sphere (0 : ℂ) ρ))
    (hΦρ' : ContinuousOn Φ (sphere (0 : ℂ) ρ' ×ˢ sphere (0 : ℂ) ρ')) :
    DifferentiableOn ℂ (lemma3Correction ρ ρ' Φ) (ball 0 (min ρ' ρ⁻¹)) := by
  sorry

/-- The real part of the correction on `T²`. -/
theorem re_lemma3Correction (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lemma3Correction ρ ρ' Φ z).re =
      -(lplus₁ ρ' (lplus₂ ρ' Φ) z).re + (lminus₁ ρ (lminus₂ ρ Φ) z).re := by
  sorry

/-- The slice identity in the first variable: `Re P₁⁻Φ(z) = Σ_a log |z₁ - a|` on `T²`, the sum
over the zeros of `H(·, z₂)` in `D`. -/
theorem re_lminus₁_eq_finsum {H Φ : ℂ × ℂ → ℂ} {R s ρ : ℝ} {m n : ℤ} (hR : 1 < R) (hs : 0 < s)
    (hsρ : s < ρ) (hρ : ρ < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hΦ : DifferentiableOn ℂ Φ (annulus s R ×ˢ annulus s R))
    (hHΦ : ∀ z ∈ annulus s R ×ˢ annulus s R, H z = z.1 ^ m * z.2 ^ n * exp (Φ z))
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lminus₁ ρ Φ z).re =
      ∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
        Real.log ‖z.1 - a‖ := by
  sorry

/-- The slice identity in the second variable: `Re P₂⁻Φ(z) = Σ_b log |z₂ - b|` on `T²`, the sum
over the zeros of `H(z₁, ·)` in `D`. -/
theorem re_lminus₂_eq_finsum {H Φ : ℂ × ℂ → ℂ} {R s ρ : ℝ} {m n : ℤ} (hR : 1 < R) (hs : 0 < s)
    (hsρ : s < ρ) (hρ : ρ < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hΦ : DifferentiableOn ℂ Φ (annulus s R ×ˢ annulus s R))
    (hHΦ : ∀ z ∈ annulus s R ×ˢ annulus s R, H z = z.1 ^ m * z.2 ^ n * exp (Φ z))
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lminus₂ ρ Φ z).re =
      ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
        Real.log ‖z.2 - b‖ := by
  sorry

/-- **Lemma 3** (p. 334, divisor form).  If `H` is holomorphic near the closed bidisc and has no
zeros near `T²`, there is a solution `ũ = log |H| + Re G` of `i∂∂̄ũ = θ_H` (`G` holomorphic near
`D̄²`) whose boundary values on `T²` are the explicit expression
`(1/π) ∫ log |1 - ξ₁ z̄₁| θ₁₁(ξ₁, z₂) + (1/π) ∫ log |1 - ξ̄₂ z₂| θ₂₂(z₁, ξ₂)`, i.e. the sums over
the zeros of the slices of `log |z₁ - a|` and `log |z₂ - b|`; normalized by
`G(0) = -∫_{T²} log |H| dσ`. -/
theorem lemma3 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) :
    ∃ G : ℂ × ℂ → ℂ, (∃ R' > 1, DifferentiableOn ℂ G (ball 0 R')) ∧
      G 0 = ((-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1 : ℝ) : ℂ) ∧
      ∀ z ∈ torus 1 1, Real.log ‖H z‖ + (G z).re =
        (∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
            Real.log ‖z.1 - a‖) +
          ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
            Real.log ‖z.2 - b‖ := by
  sorry

end COC
