/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Theorem1

/-!
# M11 — Section 3: Rudin's theorem with lower bound, Proposition 2 and Theorem 3 (analytic core)

Blueprint `M11_SectionIII.md`.
-/

open Metric Set Filter Topology

namespace COC

/-- **Rudin's theorem in the bidisc** ([Ru1]; Remark 1 after Theorem 1, p. 328), with the lower bound near
`T²` used in the proof of Proposition 2 (p. 344: "moreover `1/h₂` is bounded in a neighbourhood of `Tⁿ`"). -/
theorem rudin {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) ∧
      ∃ r' < 1, ∃ c > 0, ∀ z ∈ corner r', c ≤ ‖f z‖ := by
  sorry

end COC
