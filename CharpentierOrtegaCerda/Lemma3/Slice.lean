/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Laurent
import CharpentierOrtegaCerda.OneVar

/-!
# M07 (part 1) — The negative Laurent part of a slice

Let `g` be holomorphic on `D_R` (`R > 1`) without zeros on `s < |w| < R`, and let `φ` be a
continuous function on a circle `|w| = ρ` (`s < ρ < 1`) with `g(w) = w ^ k · exp φ(w)` there.
Then `Re P⁻φ(w) = Σ_{g(a) = 0, |a| < 1} ord_a g · log |w - a|` for `|w| = 1`
(`re_lminus_eq_finsum`).  Proof: `g = P · e` with `P` monic (roots = zeros of `g`) and `e = exp ℓ`
zero-free on `D_R`; `P(w) = w ^ (deg P) · exp (polyLog P w)` with
`polyLog P w = Σ_a log (1 - a/w)` holomorphic on `|w| > s` and `→ 0` at `∞`; hence
`exp (φ - polyLog P - ℓ) = w ^ (deg P - k)` on the circle, so `k = deg P` and
`φ = polyLog P + ℓ + c` there; finally `P⁻φ = polyLog P`.

This is step 3 of the proof of Lemma 3 in the blueprint (`M07_Lemma3.md`, §3, step S).
-/

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- `Σ_{a ∈ roots P} log (1 - a/w)` (roots with multiplicity, principal branch): for a monic `P`
with roots in `|a| ≤ s` it is a holomorphic logarithm of `P(w)/w^{deg P}` on `|w| > s`, vanishing
at `∞`. -/
noncomputable def polyLog (P : Polynomial ℂ) (w : ℂ) : ℂ :=
  (P.roots.map fun a ↦ log (1 - a / w)).sum

theorem differentiableOn_polyLog {P : Polynomial ℂ} {s : ℝ}
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) :
    DifferentiableOn ℂ (polyLog P) {w | s < ‖w‖} := by
  sorry

theorem tendsto_polyLog (P : Polynomial ℂ) : Tendsto (polyLog P) (cocompact ℂ) (𝓝 0) := by
  sorry

theorem exp_polyLog {P : Polynomial ℂ} (hP : P.Monic) {s : ℝ} (hs : 0 ≤ s)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) {w : ℂ} (hw : s < ‖w‖) :
    exp (polyLog P w) = P.eval w / w ^ P.natDegree := by
  sorry

/-- **The negative Laurent part of a slice.**  If `g` is holomorphic on `D_R` without zeros on
`s < |w| < R` and `g = w ^ k · exp φ` on the circle `|w| = ρ` (`0 ≤ s < ρ < 1 < R`), then on the
unit circle `Re P⁻φ(w) = Σ_{|a| < 1} ord_a g · log |w - a|`. -/
theorem re_lminus_eq_finsum {g φ : ℂ → ℂ} {s R ρ : ℝ} {k : ℤ} (hs : 0 ≤ s) (hsρ : s < ρ)
    (hρ1 : ρ < 1) (hR : 1 < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) (hφ : ContinuousOn φ (sphere 0 ρ))
    (hgφ : ∀ w ∈ sphere (0 : ℂ) ρ, g w = w ^ k * exp (φ w)) {w : ℂ} (hw : ‖w‖ = 1) :
    (lminus ρ φ w).re =
      ∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖ := by
  sorry

end COC
