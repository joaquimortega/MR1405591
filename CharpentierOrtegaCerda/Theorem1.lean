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

* `COC.theorem1` (p. 328): choose `t_n → 1⁻` with `η_i(t_n) > 0` and apply `theorem1'` to the
  radii `r^i_n = η_i(t_n)`: (a) is the hypothesis, (b) holds with `M + N` from `lemma1`, (c) is the
  first half of `lemma2`.
* `COC.theorem1_of_corner` (Remark 1: Rudin's theorem in `D²`, without the lower bound near `T²`
  of `COC.rudin`): the curve `η₁ = η₂ = rudinRadius r`.
* `COC.chee` (Remark 1: Zarantonello–Chee for `n = 2`): the curve
  `η₁ = cheeRadius₁ r`, `η₂ = cheeRadius₂ r η`.

The helpers live in the namespace `COC.Theorem1` to avoid name clashes with other modules.
-/

open Metric Set Filter Topology

namespace COC

namespace Theorem1

/-- A sequence of parameters `t_n ∈ [0, 1)`, `t_n → 1⁻`, with `η₁(t_n) > 0` and `η₂(t_n) > 0`. -/
theorem exists_seq_radii {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ico (0 : ℝ) 1 ∧ 0 < η₁ (t n) ∧ 0 < η₂ (t n)) ∧
      Tendsto t atTop (𝓝[<] 1) := by
  sorry

/-- The radii of Remark 1 for Rudin varieties: `t ↦ (1 + r')/2 + (1 - r') t / 2`,
`r' = max r 0`; it maps `[0, 1)` onto `[(1 + r')/2, 1)`. -/
noncomputable def rudinRadius (r t : ℝ) : ℝ :=
  (1 + max r 0) / 2 + (1 - max r 0) * t / 2

theorem isRadiusCurve_rudinRadius {r : ℝ} (hr : r < 1) :
    IsRadiusCurve (rudinRadius r) (rudinRadius r) := by
  sorry

theorem avoidsTori_rudinRadius {h : ℂ × ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) : AvoidsTori h (rudinRadius r) (rudinRadius r) := by
  sorry

/-- The first radius of Remark 1 for Zarantonello–Chee varieties: `t ↦ r + (1 - r) t`; it maps
`[0, 1)` onto `[r, 1)`. -/
def cheeRadius₁ (r t : ℝ) : ℝ :=
  r + (1 - r) * t

/-- The second radius of Remark 1 for Zarantonello–Chee varieties:
`t ↦ max (t, (1 + η(r + (1 - r) t))/2)`.  The term `(1 + η)/2` lies strictly between the bound
`η(|z₁|)` of Zarantonello's condition and `1`; the `max` with `t` forces the limit `1`. -/
noncomputable def cheeRadius₂ (r : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  max t ((1 + η (cheeRadius₁ r t)) / 2)

theorem isRadiusCurve_cheeRadius {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {η : ℝ → ℝ}
    (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1)) :
    IsRadiusCurve (cheeRadius₁ r) (cheeRadius₂ r η) := by
  sorry

theorem avoidsTori_cheeRadius {h : ℂ × ℂ → ℂ} {r : ℝ} (hr : r < 1) {η : ℝ → ℝ}
    (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    AvoidsTori h (cheeRadius₁ r) (cheeRadius₂ r η) := by
  sorry

end Theorem1

/-- **Theorem 1** (p. 328).  If the support of the divisor of `h` does not meet the tori
`T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`, then it is the divisor of a bounded holomorphic function. -/
theorem theorem1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

/-- **Rudin's theorem in the bidisc** (Remark 1 after Theorem 1, p. 328; [Ru1]), as a corollary of
Theorem 1: if `h` has no zeros on a corner `{r < |z₁| < 1, r < |z₂| < 1}`, the divisor of `h` is
the divisor of a bounded holomorphic function.  (`COC.rudin` adds a lower bound near `T²`.) -/
theorem theorem1_of_corner {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr : r < 1) (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

/-- **Chee's theorem for `n = 2`** (Remark 1 after Theorem 1, p. 328): if the zero set of `h`
satisfies Zarantonello's condition `|z₂| ≤ η(|z₁|)` in `{|z₁| ≥ r, |z₂| ≥ r}`, then the divisor of
`h` is the divisor of a bounded holomorphic function. -/
theorem chee {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) {η : ℝ → ℝ} (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

end COC
