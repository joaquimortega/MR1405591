/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.OneVar

/-!
# M05 — Lemma 1

Constancy of the slice counts along the curve of tori (blueprint `M05_Lemma1.md`).
-/

open Metric Set Filter Topology

namespace COC

/-- **Lemma 1** (p. 331, divisor form).  Under the hypotheses of Theorem 1 the numbers of zeros of the
slices, `∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂) = M` and `∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂) = N`, do not depend on `t` nor on
`z` in a neighbourhood `ϑ_t` of the torus `T_{η₁(t)} × T_{η₂(t)}`. -/
theorem lemma1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ M N : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ torus (η₁ t) (η₂ t) ⊆ U ∧
      U ⊆ ball 0 1 ∧ ∀ z ∈ U, zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M ∧
        zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N := by
  sorry

end COC
