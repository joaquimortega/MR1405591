/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.OneVar.Jensen

/-!
# M00/M03 — Monotonicity of torus means of `log |h|` (helpers)

Blueprint `M00_Defs.md`, §4.7.  Mathlib has no subharmonic functions; monotonicity of circle means
of `log |g|` in the radius comes from Jensen's formula (`circleAverage_log_norm_mono`).  For torus
means, the inner mean is monotone pointwise; the outer mean needs the inner means to be circle
integrable, and changing the outer radius needs Fubini.  Both are easy when `h` has no zeros on
the tori involved (`torusAverage_log_norm_mono_snd`, `torusAverage_log_norm_mono_fst`: continuous
integrands).  The general statement `torusAverage_log_norm_mono` (zeros on the tori allowed) needs
the integrability of `log |h|` on tori and is **hard** (see the blueprint).
-/

open Metric Set Filter Topology

namespace COC

/-- Torus means of `log |h|` are nondecreasing in the second radius, when `h` has no zeros on the
two tori. -/
theorem torusAverage_log_norm_mono_snd {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {r₁ r₂ r₂' : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (h₂ : r₂ ≤ r₂')
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ = r₁ → ‖z.2‖ ≤ r₂' → z ∈ U)
    (hne : ∀ z ∈ torus r₁ r₂ ∪ torus r₁ r₂', h z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂' := by
  sorry

/-- Torus means of `log |h|` are nondecreasing in the first radius, when `h` has no zeros on the
two tori. -/
theorem torusAverage_log_norm_mono_fst {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {r₁ r₁' r₂ : ℝ} (hr₁ : 0 < r₁) (h₁ : r₁ ≤ r₁') (hr₂ : 0 ≤ r₂)
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁' → ‖z.2‖ = r₂ → z ∈ U)
    (hne : ∀ z ∈ torus r₁ r₂ ∪ torus r₁' r₂, h z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      torusAverage (fun z ↦ Real.log ‖h z‖) r₁' r₂ := by
  sorry

/-- **Monotonicity of torus means of `log |h|`** in both radii (general case: `h` may vanish on
the tori).  The radii must be positive (`Real.log 0 = 0`).  HARD: needs the integrability of
`log |h|` on tori meeting the zero set (blueprint `M00_Defs.md`, §4.7). -/
theorem torusAverage_log_norm_mono {h : ℂ × ℂ → ℂ} {R : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 R)) {r₁ r₂ r₁' r₂' : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') (hR₁ : r₁' < R) (hR₂ : r₂' < R) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      torusAverage (fun z ↦ Real.log ‖h z‖) r₁' r₂' := by
  sorry

end COC
