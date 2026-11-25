/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma3

/-!
# M08 — Lemma 4 (divisor form)

Rudin's theorem with bounds, regularized situation (blueprint `M08_Lemma4.md`).
-/

open Metric Set Filter Topology

namespace COC

/-- **Lemma 4** (p. 341, divisor form, in the regularized situation of its proof).  If `H` is holomorphic near
`D̄²`, has no zeros near `T²` and its slice counts are at most `M` on `T²`, then `H` times a holomorphic
unit `E` is bounded by `2^M` on `D²` (`u = log |H E| - M log 2 ≤ 0`), with `E(0) = exp(-∫_{T²} log |H| dσ)`
(this normalization replaces the `L¹` bound (ii)). -/
theorem lemma4 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1, zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M) :
    ∃ E : ℂ × ℂ → ℂ, DifferentiableOn ℂ E (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, E z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖H z * E z‖ ≤ 2 ^ M) ∧
      E 0 = (Real.exp (-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1) : ℂ) := by
  sorry

/-- Strong form of `lemma4` used in §2.3 and §3: `E` is holomorphic and zero-free on a neighbourhood of
`D̄²`, and `|H E|` is also bounded below on `T²` (the zeros of the slices lie in `|w| ≤ s`). -/
theorem lemma4_strong {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs0 : 0 ≤ s) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M) :
    ∃ R' > 1, ∃ E : ℂ × ℂ → ℂ, DifferentiableOn ℂ E (ball 0 R') ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) R', E z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖H z * E z‖ ≤ 2 ^ M) ∧
      (∀ z ∈ torus 1 1, (1 - s) ^ M ≤ ‖H z * E z‖) ∧
      E 0 = (Real.exp (-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1) : ℂ) := by
  sorry

end COC
