/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Laurent
import CharpentierOrtegaCerda.Polydisc

/-!
# M07 — Lemma 3 (divisor form)

Explicit boundary values on `T²` of a solution of `i∂∂̄u = θ_H` (blueprint `M07_Lemma3.md`).
-/

open Metric Set Filter Topology

namespace COC

/-- **Lemma 3** (p. 334, divisor form).  If `H` is holomorphic near the closed bidisc and has no zeros near
`T²`, there is a solution `ũ = log |H| + Re G` of `i∂∂̄ũ = θ_H` (`G` holomorphic near `D̄²`) whose boundary
values on `T²` are the explicit expression
`(1/π) ∫ log |1 - ξ₁ z̄₁| θ₁₁(ξ₁, z₂) + (1/π) ∫ log |1 - ξ̄₂ z₂| θ₂₂(z₁, ξ₂)`, i.e. the sums over the zeros of
the slices of `log |z₁ - a|` and `log |z₂ - b|`; normalized by `G(0) = -∫_{T²} log |H| dσ`. -/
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
