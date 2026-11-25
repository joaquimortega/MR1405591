/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma1

/-!
# M06 — Lemma 2

Jensen's formula along the curve of tori (blueprint `M06_Lemma2.md`).
-/

open Metric Set Filter Topology

namespace COC

/-- **Lemma 2, identity (6)** (p. 333).  With the constant slice counts `M, N` of Lemma 1, the means of
`log |h|` over the tori of the curve satisfy
`I(t) - I(t₀) = M log (η₁(t)/η₁(t₀)) + N log (η₂(t)/η₂(t₀))`. -/
theorem lemma2_jensen {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t), zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t), zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (h₁ : 0 < η₁ t₀) (h₂ : 0 < η₂ t₀)
    (h₁' : 0 < η₁ t) (h₂' : 0 < η₂ t) :
    torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) -
        torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t₀) (η₂ t₀) =
      M * Real.log (η₁ t / η₁ t₀) + N * Real.log (η₂ t / η₂ t₀) := by
  sorry

/-- **Lemma 2** (p. 332, torus-mean form).  The means of `log |h|` over the tori `T_{η₁(t)} × T_{η₂(t)}` and over
`T_r × T_r` are bounded above.  (The paper deduces from the latter the Blaschke condition
`∫ δ |θ| < ∞` by [Ch1]; that step is not formalized.) -/
theorem lemma2 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ C : ℝ, (∀ t ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) ≤ C) ∧
      ∀ r ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) r r ≤ C := by
  sorry

end COC
