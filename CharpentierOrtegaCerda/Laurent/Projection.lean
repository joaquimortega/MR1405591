/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Laurent.Parametric

/-!
# M04 (part 2) — Laurent projections in one variable

For `F` holomorphic on an annulus `{r₁ < |w| < r₂}` and radii `r₁ < ρ < ρ' < r₂`,

* `lplus ρ' F w = (2πi)⁻¹ ∮_{|ξ| = ρ'} F(ξ)/(ξ - w) dξ` (the part with nonnegative powers,
  holomorphic on `|w| < ρ'`),
* `lminus ρ F w = -(2πi)⁻¹ ∮_{|ξ| = ρ} F(ξ)/(ξ - w) dξ` (the part with negative powers,
  holomorphic on `|w| > ρ`, tending to `0` at `∞`),

and `F = lplus ρ' F + lminus ρ F` on `ρ < |w| < ρ'` (Cauchy's formula on an annulus).
Both are written as circle averages (`Real.circleAverage`), since
`(2πi)⁻¹ dξ/(ξ - w) = (2π)⁻¹ ξ/(ξ - w) dθ` on `ξ = ρ e^{iθ}`; this matches the shape of
`COC.torusAverage` and of the parametric lemmas of `Laurent/Parametric.lean`.

Blueprint `M04_Laurent.md`, §3.2.
-/

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- The open annulus `{w : r₁ < |w| < r₂}`. -/
def annulus (r₁ r₂ : ℝ) : Set ℂ :=
  {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂}

/-- Laurent projection onto the nonnegative powers, computed on the circle `|ξ| = ρ`:
`lplus ρ F w = (2πi)⁻¹ ∮_{|ξ|=ρ} F(ξ)/(ξ - w) dξ`. -/
noncomputable def lplus (ρ : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ξ ↦ ξ / (ξ - w) * F ξ) 0 ρ

/-- Laurent projection onto the negative powers, computed on the circle `|ξ| = ρ`:
`lminus ρ F w = -(2πi)⁻¹ ∮_{|ξ|=ρ} F(ξ)/(ξ - w) dξ`. -/
noncomputable def lminus (ρ : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ξ ↦ ξ / (w - ξ) * F ξ) 0 ρ

theorem isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂) := by
  sorry

theorem mem_annulus {r₁ r₂ : ℝ} {w : ℂ} : w ∈ annulus r₁ r₂ ↔ r₁ < ‖w‖ ∧ ‖w‖ < r₂ :=
  Iff.rfl

/-- An open annulus is preconnected (for `r₁ < 0` it is the disc `D_{r₂}`; for `0 ≤ r₁` it is the
image of `(r₁, r₂) × ℝ` under polar coordinates). -/
theorem isPreconnected_annulus (r₁ r₂ : ℝ) : IsPreconnected (annulus r₁ r₂) := by
  rcases lt_or_ge r₁ 0 with h | h
  · have : annulus r₁ r₂ = ball (0 : ℂ) r₂ := by
      ext w
      simp only [annulus, mem_ofPred_eq, mem_ball, dist_zero_right]
      exact ⟨fun hw ↦ hw.2, fun hw ↦ ⟨h.trans_le (norm_nonneg w), hw⟩⟩
    rw [this]
    exact (convex_ball 0 r₂).isPreconnected
  · have : annulus r₁ r₂ =
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp (p.2 * I)) '' (Ioo r₁ r₂ ×ˢ univ) := by
      ext w
      simp only [annulus, mem_ofPred_eq, mem_image, mem_prod, mem_Ioo, mem_univ, and_true,
        Prod.exists]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨‖w‖, arg w, ⟨h1, h2⟩, norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨r, θ, ⟨h1, h2⟩, rfl⟩
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (h.trans h1.le)]
        exact ⟨h1, h2⟩
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The circle `|ξ| = ρ` lies in the annulus `{r₁ < |ξ| < r₂}` when `r₁ < ρ < r₂`. -/
theorem sphere_subset_annulus {r₁ r₂ ρ : ℝ} (h₁ : r₁ < ρ) (h₂ : ρ < r₂) :
    sphere (0 : ℂ) ρ ⊆ annulus r₁ r₂ := by
  sorry

/-- `lplus` as a Cauchy integral. -/
theorem lplus_eq_circleIntegral {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℂ) (w : ℂ) :
    lplus ρ F w = (2 * π * I)⁻¹ • ∮ ξ in C(0, ρ), (ξ - w)⁻¹ • F ξ := by
  sorry

/-- `lminus` as a Cauchy integral. -/
theorem lminus_eq_neg_circleIntegral {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℂ) (w : ℂ) :
    lminus ρ F w = -((2 * π * I)⁻¹ • ∮ ξ in C(0, ρ), (ξ - w)⁻¹ • F ξ) := by
  sorry

/-- At the centre, `lplus` is the circle mean. -/
theorem lplus_zero {ρ : ℝ} (hρ : ρ ≠ 0) (F : ℂ → ℂ) :
    lplus ρ F 0 = Real.circleAverage F 0 ρ := by
  sorry

/-- `lplus ρ F` only depends on the values of `F` on the circle `|ξ| = ρ`. -/
theorem lplus_congr {ρ : ℝ} {F G : ℂ → ℂ} (h : EqOn F G (sphere 0 |ρ|)) (w : ℂ) :
    lplus ρ F w = lplus ρ G w := by
  sorry

/-- `lminus ρ F` only depends on the values of `F` on the circle `|ξ| = ρ`. -/
theorem lminus_congr {ρ : ℝ} {F G : ℂ → ℂ} (h : EqOn F G (sphere 0 |ρ|)) (w : ℂ) :
    lminus ρ F w = lminus ρ G w := by
  sorry

/-- Additivity of `lplus` (off the circle). -/
theorem lplus_add {ρ : ℝ} (hρ : 0 ≤ ρ) {F G : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 ρ))
    (hG : ContinuousOn G (sphere 0 ρ)) {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    lplus ρ (fun ξ ↦ F ξ + G ξ) w = lplus ρ F w + lplus ρ G w := by
  sorry

/-- Additivity of `lminus` (off the circle). -/
theorem lminus_add {ρ : ℝ} (hρ : 0 ≤ ρ) {F G : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 ρ))
    (hG : ContinuousOn G (sphere 0 ρ)) {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    lminus ρ (fun ξ ↦ F ξ + G ξ) w = lminus ρ F w + lminus ρ G w := by
  sorry

/-- `lplus ρ F` is holomorphic inside the circle. -/
theorem differentiableOn_lplus {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 ρ)) : DifferentiableOn ℂ (lplus ρ F) (ball 0 ρ) := by
  sorry

/-- `lminus ρ F` is holomorphic outside the circle. -/
theorem differentiableOn_lminus {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 ρ)) :
    DifferentiableOn ℂ (lminus ρ F) {w | ρ < ‖w‖} := by
  sorry

/-- **Cauchy's formula on an annulus**: `F = P⁺F + P⁻F` between the two circles. -/
theorem lplus_add_lminus {F : ℂ → ℂ} {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 ≤ r₁) (h₁ : r₁ < ρ)
    (h₂ : ρ' < r₂) (hF : DifferentiableOn ℂ F (annulus r₁ r₂)) {w : ℂ} (hρw : ρ < ‖w‖)
    (hwρ' : ‖w‖ < ρ') :
    lplus ρ' F w + lminus ρ F w = F w := by
  sorry

/-- `P⁻` kills functions holomorphic on a disc containing the circle. -/
theorem lminus_eq_zero {F : ℂ → ℂ} {r ρ : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hF : DifferentiableOn ℂ F (ball 0 r)) {w : ℂ} (hw : ρ < ‖w‖) :
    lminus ρ F w = 0 := by
  sorry

/-- `P⁻F = F` for `F` holomorphic outside a disc and tending to `0` at `∞`. -/
theorem lminus_eq_self {F : ℂ → ℂ} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hF : DifferentiableOn ℂ F {w | r < ‖w‖}) (hlim : Tendsto F (cocompact ℂ) (𝓝 0)) {w : ℂ}
    (hw : ρ < ‖w‖) :
    lminus ρ F w = F w := by
  sorry

/-- The circle means of a function holomorphic on an annulus do not depend on the radius. -/
theorem circleAverage_eq_of_annulus {F : ℂ → ℂ} {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ₁) (h₁' : ρ₁ < r₂) (h₂ : r₁ < ρ₂) (h₂' : ρ₂ < r₂)
    (hF : DifferentiableOn ℂ F (annulus r₁ r₂)) :
    Real.circleAverage F 0 ρ₁ = Real.circleAverage F 0 ρ₂ := by
  sorry

end COC
