/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma1
import CharpentierOrtegaCerda.Lemma2.Jensen

/-!
# M06 — Lemma 2, torus means of `log |h|`

Tools on the torus means `torusAverage u r₁ r₂` (iterated circle averages) used in the proof of
Lemma 2 (blueprint `M06_Lemma2.md`, §4):

* the parametrization `torusParam r₁ r₂ : ℝ × ℝ → ℂ × ℂ` and Fubini
  (`torusAverage_swap_of_integrableOn`);
* continuity of `log |h|` on a torus without zeros, hence integrability of the inner means;
* the two moves of the staircase: moving the second radius (`torusAverage_log_norm_sub_snd`,
  Jensen in the second variable for each fixed first variable) and the first radius
  (`torusAverage_log_norm_sub_fst`, by Fubini and symmetry), and their combination
  `torusAverage_log_norm_step` across a closed "rectangle" `S` without zeros;
* a radial neighbourhood of a torus without zeros (`exists_radial_nhds`);
* the comparison of torus means `torusAverage_log_norm_le` (monotonicity in each radius), valid
  also for tori through zeros of `h`, through a Tonelli argument
  (`integrableOn_log_norm_torusParam`).
-/

open Metric Set Filter Topology MeasureTheory Interval
open scoped Real

namespace COC

/-! ### Parametrization and Fubini -/

/-- The parametrization `(θ₁, θ₂) ↦ (r₁ e^{iθ₁}, r₂ e^{iθ₂})` of the torus `T_{r₁} × T_{r₂}`. -/
noncomputable def torusParam (r₁ r₂ : ℝ) (θ : ℝ × ℝ) : ℂ × ℂ :=
  (circleMap 0 r₁ θ.1, circleMap 0 r₂ θ.2)

theorem continuous_torusParam (r₁ r₂ : ℝ) : Continuous (torusParam r₁ r₂) := by
  sorry

theorem torusParam_mem_torus {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (θ : ℝ × ℝ) :
    torusParam r₁ r₂ θ ∈ torus r₁ r₂ := by
  sorry

/-- The torus mean as an iterated interval integral (unfolding `Real.circleAverage`). -/
theorem torusAverage_eq_intervalIntegral (u : ℂ × ℂ → ℝ) (r₁ r₂ : ℝ) :
    torusAverage u r₁ r₂ = (2 * π)⁻¹ * ∫ θ₁ in (0 : ℝ)..2 * π,
      (2 * π)⁻¹ * ∫ θ₂ in (0 : ℝ)..2 * π, u (torusParam r₁ r₂ (θ₁, θ₂)) := by
  sorry

/-- **Fubini for torus means.**  If `u ∘ torusParam r₁ r₂` is integrable on `(0, 2π]²`, the two
iterated means agree. -/
theorem torusAverage_swap_of_integrableOn {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : IntegrableOn (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π))) :
    torusAverage u r₁ r₂ = torusAverage (fun z ↦ u z.swap) r₂ r₁ := by
  sorry

/-- Fubini for torus means of a function continuous on the torus. -/
theorem torusAverage_swap_of_continuous {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : Continuous (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))) :
    torusAverage u r₁ r₂ = torusAverage (fun z ↦ u z.swap) r₂ r₁ := by
  sorry

/-- If `u` is continuous on the torus, the inner mean `w₁ ↦ ∫_{T_{r₂}} u(w₁, ·) dσ` is integrable
on the circle `T_{r₁}` (it is continuous there). -/
theorem circleIntegrable_circleAverage_of_continuous {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : Continuous (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))) :
    CircleIntegrable (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ u (w₁, w₂)) 0 r₂) 0 r₁ := by
  sorry

/-- If `u ∘ torusParam r₁ r₂` is integrable on `(0, 2π]²`, the inner mean in the *first*
variable, `w₂ ↦ ∫_{T_{r₁}} u(·, w₂) dσ`, is integrable on the circle `T_{r₂}`. -/
theorem circleIntegrable_circleAverage_fst {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : IntegrableOn (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π))) :
    CircleIntegrable (fun w₂ ↦ Real.circleAverage (fun w₁ ↦ u (w₁, w₂)) 0 r₁) 0 r₂ := by
  sorry

/-- `log |h|` is continuous on a torus (inside the bidisc) on which `h` has no zeros. -/
theorem continuous_log_norm_torusParam {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ < 1)
    (hne : ∀ z ∈ torus r₁ r₂, h z ≠ 0) :
    Continuous (fun θ : ℝ × ℝ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖) := by
  sorry

/-! ### The two moves of the staircase -/

/-- **Moving the second radius** (the term `B` of the paper, (4)).  If `h` has no zeros on
`{|z₁| = a, min b b' ≤ |z₂| ≤ max b b'}` and the slices `h(w₁, ·)`, `|w₁| = a`, have `N` zeros in
`D_b`, then the torus mean of `log |h|` changes by `N log (b'/b)`.  (Jensen on annuli in the second
variable for each fixed `w₁`, then average in `w₁`.) -/
theorem torusAverage_log_norm_sub_snd {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a b b' : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hb' : 0 ≤ b')
    (hb1' : b' < 1)
    (hne : ∀ z : ℂ × ℂ, ‖z.1‖ = a → min b b' ≤ ‖z.2‖ → ‖z.2‖ ≤ max b b' → h z ≠ 0) {N : ℕ}
    (hN : ∀ w₁ : ℂ, ‖w₁‖ = a → zeroCount (fun w ↦ h (w₁, w)) b = N) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a b' - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      N * Real.log (b' / b) := by
  sorry

/-- **Moving the first radius** (the term `A` of the paper, (5)).  If `h` has no zeros on
`{min a a' ≤ |z₁| ≤ max a a', |z₂| = b}` and the slices `h(·, w₂)`, `|w₂| = b`, have `M` zeros in
`D_{a'}` (the count at the *target* radius: this is how the paper's "just like before" is
justified, with the hypothesis at `t_{i+1}`), then the torus mean of `log |h|` changes by
`M log (a'/a)`.  (Fubini on the two tori and `torusAverage_log_norm_sub_snd` for
`h ∘ Prod.swap`.) -/
theorem torusAverage_log_norm_sub_fst {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a a' b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ha' : 0 ≤ a') (ha1' : a' < 1) (hb : 0 ≤ b)
    (hb1 : b < 1)
    (hne : ∀ z : ℂ × ℂ, min a a' ≤ ‖z.1‖ → ‖z.1‖ ≤ max a a' → ‖z.2‖ = b → h z ≠ 0) {M : ℕ}
    (hM : ∀ w₂ : ℂ, ‖w₂‖ = b → zeroCount (fun w ↦ h (w, w₂)) a' = M) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a' b - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      M * Real.log (a' / a) := by
  sorry

/-- **One step of the staircase** ((3)–(5) of the paper).  If `h` has no zeros on the closed
"rectangle" `S = {min a a' ≤ |z₁| ≤ max a a', min b b' ≤ |z₂| ≤ max b b'}`, the slices
`h(w₁, ·)`, `|w₁| = a`, have `N` zeros in `D_b` and the slices `h(·, w₂)`, `|w₂| = b'`, have `M`
zeros in `D_{a'}`, then `I(a', b') - I(a, b) = M log (a'/a) + N log (b'/b)`.  (Path
`(a, b) → (a, b') → (a', b')` through the corner torus `T_a × T_{b'}`.) -/
theorem torusAverage_log_norm_step {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a a' b b' : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ha' : 0 ≤ a') (ha1' : a' < 1) (hb : 0 ≤ b)
    (hb1 : b < 1) (hb' : 0 ≤ b') (hb1' : b' < 1)
    (hne : ∀ z : ℂ × ℂ, min a a' ≤ ‖z.1‖ → ‖z.1‖ ≤ max a a' → min b b' ≤ ‖z.2‖ →
      ‖z.2‖ ≤ max b b' → h z ≠ 0) {M N : ℕ}
    (hN : ∀ w₁ : ℂ, ‖w₁‖ = a → zeroCount (fun w ↦ h (w₁, w)) b = N)
    (hM : ∀ w₂ : ℂ, ‖w₂‖ = b' → zeroCount (fun w ↦ h (w, w₂)) a' = M) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a' b' - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      M * Real.log (a' / a) + N * Real.log (b' / b) := by
  sorry

/-! ### A radial neighbourhood of a torus without zeros -/

/-- Every `w` is at distance `| |w| - r |` from some point of the circle of radius `r ≥ 0`. -/
theorem exists_norm_eq_norm_sub_eq (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w' : ℂ, ‖w'‖ = r ∧ ‖w - w'‖ = |‖w‖ - r| := by
  sorry

/-- **A radial neighbourhood without zeros.**  If `h` (holomorphic on the bidisc) has no zeros on
the torus `T_a × T_b` (`0 ≤ a, b < 1`), it has no zeros on the product of closed annuli
`{| |z₁| - a | ≤ δ, | |z₂| - b | ≤ δ}` for some `δ > 0`.  (Compactness of the torus,
`IsCompact.exists_thickening_subset_open`.) -/
theorem exists_radial_nhds {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {a b : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hne : ∀ z ∈ torus a b, h z ≠ 0) :
    ∃ δ > 0, ∀ z : ℂ × ℂ, |‖z.1‖ - a| ≤ δ → |‖z.2‖ - b| ≤ δ → h z ≠ 0 := by
  sorry

/-! ### Monotonicity of torus means, also through zeros of `h` -/

/-- Slices of `log |h|` are integrable on circles inside the bidisc (Mathlib's
`MeromorphicOn.circleIntegrable_log_norm`; also when the slice vanishes identically, since
`Real.log 0 = 0`). -/
theorem circleIntegrable_log_norm_slice {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    CircleIntegrable (fun w ↦ Real.log ‖h (w₁, w)‖) 0 r := by
  sorry

/-- The inner mean `θ₁ ↦ ∫_{T_{r₂}} log |h(r₁ e^{iθ₁}, ·)| dσ` is measurable (parametric integral
of a measurable function, `StronglyMeasurable.integral_prod_right'`). -/
theorem aestronglyMeasurable_circleAverage_log_norm {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂)
    (h₂' : r₂ < 1) :
    AEStronglyMeasurable
      (fun θ : ℝ ↦ Real.circleAverage (fun w₂ ↦ Real.log ‖h (circleMap 0 r₁ θ, w₂)‖) 0 r₂)
      (volume.restrict (Ι 0 (2 * π))) := by
  sorry

/-- **Integrability of `log |h|` on a torus (Tonelli).**  If the inner mean
`w₁ ↦ ∫_{T_{r₂}} log |h(w₁, ·)| dσ` is integrable on `T_{r₁}`, then `log |h| ∘ torusParam r₁ r₂`
is integrable on `(0, 2π]²`.  (`log |h| ≤ K` on the torus, all slices are integrable, and
`integrable_prod_iff`.) -/
theorem integrableOn_log_norm_torusParam {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ < 1)
    (hint : CircleIntegrable
      (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ Real.log ‖h (w₁, w₂)‖) 0 r₂) 0 r₁) :
    IntegrableOn (fun θ : ℝ × ℝ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖)
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π)) := by
  sorry

/-- **Monotonicity of torus means in each radius** ("by the subharmonicity", p. 333).  If
`0 < r₁ ≤ a < 1`, `0 < r₂ ≤ b < 1` and `h` has no zeros on `T_a × T_b`, then
`∫_{T_{r₁} × T_{r₂}} log |h| dσ ≤ max (∫_{T_a × T_b} log |h| dσ) 0`.  The torus `T_{r₁} × T_{r₂}`
may meet the zeros of `h`; the `max … 0` absorbs the case where the inner mean is not integrable
on `T_{r₁}` (then the Lean value of the left side is `0`). -/
theorem torusAverage_log_norm_le {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁a : r₁ ≤ a) (hr₂b : r₂ ≤ b) (ha1 : a < 1)
    (hb1 : b < 1) (hne : ∀ z ∈ torus a b, h z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      max (torusAverage (fun z ↦ Real.log ‖h z‖) a b) 0 := by
  sorry

end COC
