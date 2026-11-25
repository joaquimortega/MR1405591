/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma4

/-!
# M09 — Theorem 1′ (divisor form)

Dilation and limit (§2.3; blueprint `M09_Theorem1Prime.md`).
-/

open Metric Set Filter Topology

namespace COC

/-- **Theorem 1′** (p. 334, divisor form).  (a) `h` has no zeros on the tori `T_{r₁ n} × T_{r₂ n}`;
(b) the slice counts on these tori are bounded by `M`; (c) the means of `log |h|` over these tori are
bounded above.  Then there is a negative solution `u = log |f|` of `i∂∂̄u = θ_h`: `|f| ≤ 1` and `f` defines
the divisor of `h`. -/
theorem theorem1' {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ}
    (hr₁ : ∀ n, r₁ n ∈ Ioo (0 : ℝ) 1) (hr₂ : ∀ n, r₂ n ∈ Ioo (0 : ℝ) 1)
    (hr₁1 : Tendsto r₁ atTop (𝓝 1)) (hr₂1 : Tendsto r₂ atTop (𝓝 1))
    (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0)
    (hb : ∃ M : ℕ, ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n),
      zeroCount (fun w ↦ h (w, z.2)) (r₁ n) + zeroCount (fun w ↦ h (z.1, w)) (r₂ n) ≤ M)
    (hc : ∃ A : ℝ, ∀ n, torusAverage (fun z ↦ Real.log ‖h z‖) (r₁ n) (r₂ n) ≤ A) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f z‖ ≤ 1) ∧
      SameDivisorOn f h (ball 0 1) := by
  sorry

end COC
