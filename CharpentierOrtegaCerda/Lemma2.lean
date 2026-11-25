/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma1
import CharpentierOrtegaCerda.Lemma2.Torus

/-!
# M06 — Lemma 2

Jensen's formula along the curve of tori (blueprint `M06_Lemma2.md`).

Write `I(t)` for the mean of `log |h|` over the torus `T_{η₁(t)} × T_{η₂(t)}` and
`F(t) = I(t) - M log η₁(t) - N log η₂(t)` (`jensenDefect`).  Identity (6) of the paper says that
`F` is constant on `[0, 1)`.  We prove that `F` is locally constant (one step of the staircase,
`torusAverage_log_norm_step`, between `t` and nearby `t'`, inside a radial neighbourhood of the
torus without zeros, `exists_radial_nhds`) and conclude by `IsPreconnected.induction₂` on
`[0, 1)`; this replaces the paper's fine partition `t₀ < t₁ < ⋯ < t_n = t`.  Lean's convention
`Real.log 0 = 0` is harmless: if `η₁` vanishes somewhere then `M = 0`
(`count_eq_zero_of_eta_fst_eq_zero`).

The bound on `I(t)` follows since `log η_i(t) ≤ 0`; the bound on the means over `T_r × T_r` uses
the monotonicity of torus means in each radius (`torusAverage_log_norm_le`).

## Main statements

* `COC.lemma2_jensen`: identity (6) (p. 333).
* `COC.lemma2`: Lemma 2 (p. 332), torus-mean form.
-/

open Metric Set Filter Topology

namespace COC

/-- `F(t) = I(t) - M log η₁(t) - N log η₂(t)`, where `I(t)` is the mean of `log |h|` over the
torus `T_{η₁(t)} × T_{η₂(t)}`.  Identity (6) says that `F` is constant. -/
noncomputable def jensenDefect (h : ℂ × ℂ → ℂ) (η₁ η₂ : ℝ → ℝ) (M N : ℕ) (t : ℝ) : ℝ :=
  torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) - M * Real.log (η₁ t) -
    N * Real.log (η₂ t)

/-- If `η₁` vanishes at some `s`, the first count is `0` (it is a zero count in an empty disc). -/
theorem count_eq_zero_of_eta_fst_eq_zero {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) {M : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h0 : η₁ s = 0) : M = 0 := by
  sorry

/-- If `η₂` vanishes at some `s`, the second count is `0`. -/
theorem count_eq_zero_of_eta_snd_eq_zero {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) {N : ℕ}
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h0 : η₂ s = 0) : N = 0 := by
  sorry

/-- `M log (x/y) = M log x - M log y` when `x, y ≠ 0` or `M = 0`. -/
theorem natCast_mul_log_div {M : ℕ} {x y : ℝ} (h : (x ≠ 0 ∧ y ≠ 0) ∨ M = 0) :
    (M : ℝ) * Real.log (x / y) = M * Real.log x - M * Real.log y := by
  sorry

/-- **Local constancy of `F`.**  For `s ∈ [0, 1)` and `s' ∈ [0, 1)` close to `s`, the closed
rectangle between the radii of `T_s` and `T_{s'}` has no zeros of `h`
(`exists_radial_nhds`, continuity of `η`), and one step of the staircase
(`torusAverage_log_norm_step`, with `N` from the hypothesis at `s` and `M` from the hypothesis at
`s'`) gives `F(s') = F(s)`. -/
theorem eventually_jensenDefect_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ s' in 𝓝[Ico (0 : ℝ) 1] s, jensenDefect h η₁ η₂ M N s' = jensenDefect h η₁ η₂ M N s := by
  sorry

/-- **Identity (6), defect form**: `F` is constant on `[0, 1)` (`IsPreconnected.induction₂`).
No positivity of the radii is needed and `t < t₀` is allowed. -/
theorem jensenDefect_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    jensenDefect h η₁ η₂ M N t = jensenDefect h η₁ η₂ M N t₀ := by
  sorry

/-- **Lemma 2, identity (6)** (p. 333).  With the constant slice counts `M, N` of Lemma 1, the
means of `log |h|` over the tori of the curve satisfy
`I(t) - I(t₀) = M log (η₁(t)/η₁(t₀)) + N log (η₂(t)/η₂(t₀))`. -/
theorem lemma2_jensen {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) -
        torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t₀) (η₂ t₀) =
      M * Real.log (η₁ t / η₁ t₀) + N * Real.log (η₂ t / η₂ t₀) := by
  sorry

/-- The conclusion of Lemma 1 restricted to the tori: constant counts `M`, `N` on every torus of
the curve. -/
theorem exists_counts_on_tori {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ M N : ℕ,
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
        zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
        zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N := by
  sorry

/-- For every `r < 1` some torus of the curve has both radii `≥ r` (since `η_i(t) → 1`). -/
theorem exists_le_eta {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) {r : ℝ} (hr : r < 1) :
    ∃ t ∈ Ico (0 : ℝ) 1, r ≤ η₁ t ∧ r ≤ η₂ t := by
  sorry

/-- **Lemma 2** (p. 332, torus-mean form).  The means of `log |h|` over the tori
`T_{η₁(t)} × T_{η₂(t)}` and over `T_r × T_r` are bounded above.  (The paper deduces from the
latter the Blaschke condition `∫ δ |θ| < ∞` by [Ch1]; that step is not formalized.) -/
theorem lemma2 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ C : ℝ, (∀ t ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) ≤ C) ∧
      ∀ r ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) r r ≤ C := by
  sorry

end COC
