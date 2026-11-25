/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma2
import CharpentierOrtegaCerda.Theorem1Prime

/-!
# M10 — Theorem 1

Theorem 1 from Lemmas 1, 2 and Theorem 1′; Remark 1 (blueprint `M10_Theorem1.md`).
-/

open Metric Set Filter Topology

namespace COC

/-- **Theorem 1** (p. 328).  If the support of the divisor of `h` does not meet the tori
`T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`, then it is the divisor of a bounded holomorphic function. -/
theorem theorem1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

/-- **Chee's theorem for `n = 2`** (Remark 1 after Theorem 1, p. 328): if the zero set of `h` satisfies
Zarantonello's condition `|z₂| ≤ η(|z₁|)` in `{|z₁| ≥ r, |z₂| ≥ r}`, then the divisor of `h` is the divisor of
a bounded holomorphic function. -/
theorem chee {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) {η : ℝ → ℝ} (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

end COC
