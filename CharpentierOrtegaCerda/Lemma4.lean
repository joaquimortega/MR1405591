/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma3

/-!
# M08 — Lemma 4 (divisor form)

Rudin's theorem with bounds, regularized situation (blueprint `M08_Lemma4.md`).

With `G` from `lemma3` and `E = exp G`: on `T²`, `log |H E| = Σ_a log |z₁ - a| + Σ_b log |z₂ - b|`
(zeros of the slices, all in `|a|, |b| ≤ s`), so `(1 - s)^M ≤ |H E| ≤ 2^M` there; the maximum
principle on the closed bidisc (`norm_le_of_forall_mem_torus`) gives `|H E| ≤ 2^M` on `D̄²`, and
`E(0) = exp(-∫_{T²} log |H| dσ)`.  The paper's `L¹` bound (ii) is replaced by this normalization.
-/

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- Lower bound for a monic polynomial with roots in `|a| ≤ s ≤ 1` on the unit circle:
`(1 - s)^{deg P} ≤ |P(w)|`.  (The case `|w| = 1` of `pow_sub_le_norm_eval`.) -/
theorem one_sub_pow_le_norm_eval {P : Polynomial ℂ} (hP : P.Monic) {s : ℝ} (hs : s ≤ 1)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) {w : ℂ} (hw : ‖w‖ = 1) :
    (1 - s) ^ P.natDegree ≤ ‖P.eval w‖ := by
  have := pow_sub_le_norm_eval hP hroots (hw ▸ hs : s ≤ ‖w‖)
  rwa [hw] at this

/-- The two-sided bound on `T²` for `H · exp G` when `G` satisfies the boundary identity of
`lemma3`: with `d = zeroCount (H(·, z₂)) 1 + zeroCount (H(z₁, ·)) 1`,
`(1 - s)^d ≤ |H(z) e^{G(z)}| ≤ 2^d`. -/
theorem norm_mul_exp_bounds {H G : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hG : ∀ z ∈ torus 1 1, Real.log ‖H z‖ + (G z).re =
      (∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
          Real.log ‖z.1 - a‖) +
        ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
          Real.log ‖z.2 - b‖)
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    ‖H z * exp (G z)‖ ≤
        2 ^ (zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1) ∧
      (1 - s) ^ (zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1) ≤
        ‖H z * exp (G z)‖ := by
  sorry

/-- Strong form of `lemma4` used in §2.3 and §3: `E` is holomorphic and zero-free on a
neighbourhood of `D̄²`, and `|H E|` is also bounded below on `T²` (the zeros of the slices lie in
`|w| ≤ s`). -/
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

/-- **Lemma 4** (p. 341, divisor form, in the regularized situation of its proof).  If `H` is
holomorphic near `D̄²`, has no zeros near `T²` and its slice counts are at most `M` on `T²`, then
`H` times a holomorphic unit `E` is bounded by `2^M` on `D²` (`u = log |H E| - M log 2 ≤ 0`), with
`E(0) = exp(-∫_{T²} log |H| dσ)` (this normalization replaces the `L¹` bound (ii)). -/
theorem lemma4 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M) :
    ∃ E : ℂ × ℂ → ℂ, DifferentiableOn ℂ E (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, E z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖H z * E z‖ ≤ 2 ^ M) ∧
      E 0 = (Real.exp (-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1) : ℂ) := by
  obtain ⟨R', hR', E, hE, hE0, hbound, -, hnorm⟩ :=
    lemma4_strong hR (le_max_right s 0) (max_lt hs one_pos) hH
      (fun z h₁ h₁' h₂ h₂' ↦ hne z ((le_max_left s 0).trans_lt h₁) h₁'
        ((le_max_left s 0).trans_lt h₂) h₂') hM
  have hsub : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 R' := ball_subset_ball hR'.le
  exact ⟨E, hE.mono hsub, fun z hz ↦ hE0 z (hsub hz),
    fun z hz ↦ hbound z (ball_subset_closedBall hz), hnorm⟩

end COC
