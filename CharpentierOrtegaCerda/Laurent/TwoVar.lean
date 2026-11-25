/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Laurent.Projection
import CharpentierOrtegaCerda.Defs

/-!
# M04 (part 3) — Laurent projections in two variables

The one-variable projections `lplus`, `lminus` act on a function `Φ` of two variables in the first
(`lplus₁`, `lminus₁`) or in the second (`lplus₂`, `lminus₂`) variable, the other variable being a
parameter.  Iterated projections are always nested **outer = first variable, inner = second
variable**, e.g. `lplus₁ ρ' (lplus₂ ρ' Φ) z = ∮∮ ξ₁/(ξ₁ - z₁) · ξ₂/(ξ₂ - z₂) · Φ(ξ₁, ξ₂)`, which is
the order of `COC.torusAverage`; with this convention no change of the order of integration is
needed anywhere.

Main facts, for `Φ` holomorphic on a product of annuli `A × A`, `A = {r₁ < |w| < r₂}`,
`r₁ < ρ < 1 < ρ' < r₂`:

* `sub_lminus₁_sub_lminus₂`: on `ρ < |z₁|, |z₂| < ρ'`,
  `Φ - P₁⁻Φ - P₂⁻Φ = P₁⁺P₂⁺Φ - P₁⁻P₂⁻Φ` (the identity `I - P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻`);
* `differentiableOn_lplus₁_lplus₂`: `P₁⁺P₂⁺Φ` is holomorphic on `D_{ρ'} × D_{ρ'}`;
* `reflectMinus ρ Φ`, the function `z ↦ conj (P₁⁻P₂⁻Φ (1/z̄₁, 1/z̄₂))` written as a torus integral,
  is holomorphic on `D_{1/ρ} × D_{1/ρ}` (`differentiableOn_reflectMinus`), vanishes at `0`, and
  equals `conj (P₁⁻P₂⁻Φ)` on `T²` (`reflectMinus_eq_conj`);
* `lplus₁_lplus₂_zero`: `P₁⁺P₂⁺Φ(0)` is the mean of `Φ` over `T²`.

Blueprint `M04_Laurent.md`, §3.3.
-/

open Metric Set Filter Topology Complex ComplexConjugate
open scoped Real

namespace COC

/-- `P₁⁺` at radius `ρ`: `lplus` in the first variable. -/
noncomputable def lplus₁ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lplus ρ (fun ξ ↦ Φ (ξ, z.2)) z.1

/-- `P₂⁺` at radius `ρ`: `lplus` in the second variable. -/
noncomputable def lplus₂ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lplus ρ (fun ξ ↦ Φ (z.1, ξ)) z.2

/-- `P₁⁻` at radius `ρ`: `lminus` in the first variable. -/
noncomputable def lminus₁ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lminus ρ (fun ξ ↦ Φ (ξ, z.2)) z.1

/-- `P₂⁻` at radius `ρ`: `lminus` in the second variable. -/
noncomputable def lminus₂ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lminus ρ (fun ξ ↦ Φ (z.1, ξ)) z.2

/-- The kernel `z ξ̄ / (1 - z ξ̄)` of the reflected projection: on `|z| = 1` it is
`conj (ξ / (z - ξ))`, and it is holomorphic in `z` for `|z| < 1/|ξ|`. -/
noncomputable def reflKernel (z ξ : ℂ) : ℂ :=
  z * conj ξ / (1 - z * conj ξ)

/-- The reflected term `z ↦ conj (P₁⁻ P₂⁻ Φ (1/z̄₁, 1/z̄₂))` of Lemma 3, as a torus integral over
`|ξ₁| = |ξ₂| = ρ` (outer variable `ξ₁`):
`∮∮ ξ̄₁z₁/(1 - ξ̄₁z₁) · ξ̄₂z₂/(1 - ξ̄₂z₂) · conj Φ(ξ₁, ξ₂) dσ(ξ₂) dσ(ξ₁)`. -/
noncomputable def reflectMinus (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  Real.circleAverage (fun ξ₁ ↦ Real.circleAverage
    (fun ξ₂ ↦ reflKernel z.1 ξ₁ * reflKernel z.2 ξ₂ * conj (Φ (ξ₁, ξ₂))) 0 ρ) 0 ρ

/-- Holomorphy in the first variable of `ξ ↦ P₂⁺Φ(ξ, z₂)` on the annulus. -/
theorem differentiableOn_lplus₂_left {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z₂ : ℂ} (hz₂ : ‖z₂‖ ≠ ρ) :
    DifferentiableOn ℂ (fun ξ ↦ lplus₂ ρ Φ (ξ, z₂)) (annulus r₁ r₂) := by
  sorry

/-- Holomorphy in the first variable of `ξ ↦ P₂⁻Φ(ξ, z₂)` on the annulus. -/
theorem differentiableOn_lminus₂_left {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z₂ : ℂ} (hz₂ : ‖z₂‖ ≠ ρ) :
    DifferentiableOn ℂ (fun ξ ↦ lminus₂ ρ Φ (ξ, z₂)) (annulus r₁ r₂) := by
  sorry

/-- **The operator identity** `I - P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻`, at points of the product of the
annuli `ρ < |z_i| < ρ'`. -/
theorem sub_lminus₁_sub_lminus₂ {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ' < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z : ℂ × ℂ} (hz₁ : ρ < ‖z.1‖) (hz₁' : ‖z.1‖ < ρ') (hz₂ : ρ < ‖z.2‖) (hz₂' : ‖z.2‖ < ρ') :
    Φ z - lminus₁ ρ Φ z - lminus₂ ρ Φ z =
      lplus₁ ρ' (lplus₂ ρ' Φ) z - lminus₁ ρ (lminus₂ ρ Φ) z := by
  sorry

/-- `P₁⁺P₂⁺Φ` is holomorphic on the polydisc `D_{ρ'} × D_{ρ'}`. -/
theorem differentiableOn_lplus₁_lplus₂ {Φ : ℂ × ℂ → ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) ρ' ×ˢ sphere (0 : ℂ) ρ')) :
    DifferentiableOn ℂ (lplus₁ ρ' (lplus₂ ρ' Φ)) (ball 0 ρ') := by
  sorry

/-- The reflected term is holomorphic on the polydisc `D_{1/ρ} × D_{1/ρ}`. -/
theorem differentiableOn_reflectMinus {Φ : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) ρ ×ˢ sphere (0 : ℂ) ρ)) :
    DifferentiableOn ℂ (reflectMinus ρ Φ) (ball 0 ρ⁻¹) := by
  sorry

/-- The reflected term vanishes at the origin. -/
theorem reflectMinus_zero (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) : reflectMinus ρ Φ 0 = 0 := by
  sorry

/-- On `T²` the reflected term is `conj (P₁⁻P₂⁻Φ)`. -/
theorem reflectMinus_eq_conj (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    reflectMinus ρ Φ z = conj (lminus₁ ρ (lminus₂ ρ Φ) z) := by
  sorry

/-- `P₁⁺P₂⁺Φ(0)` is the mean of `Φ` over the torus `T²` (radius independence, inner variable
first). -/
theorem lplus₁_lplus₂_zero {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ' : ℝ} (hr₁ : 0 ≤ r₁) (h1 : r₁ < 1)
    (h1' : 1 < r₂) (hρ' : r₁ < ρ') (hρ'' : ρ' < r₂)
    (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂)) :
    lplus₁ ρ' (lplus₂ ρ' Φ) 0 =
      Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1) 0 1 := by
  sorry

end COC
