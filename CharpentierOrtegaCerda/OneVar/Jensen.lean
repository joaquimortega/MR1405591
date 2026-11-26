/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.OneVar.Factorization

/-!
# M03 — Circle means of `log |g|` and the argument principle

Blueprint `M03_OneVar.md`, §3.4, §3.5 and §3.8:

* `circleAverage_log_norm_eq_natDegree_mul`: in the factorized situation `g = P · e` on `D_R`
  (roots of `P` in `|a| ≤ s`), the circle mean of `log |g|` over `|w| = r ∈ (s, R)` is
  `deg P · log r + log |e(0)|`;
* `circleAverage_log_norm_sub`: Jensen's formula on a zero-free annulus (contract; it is used by
  `OneVar/LocalConstancy.lean`);
* `circleAverage_log_norm_mono`: circle means of `log |g|` are nondecreasing in the radius
  (for radii `> 0`; the radius `0` is excluded because `Real.log 0 = 0`);
* `zeroCount_eq_circleIntegral`: the argument principle (contract).
-/

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- Circle means of `log |P · e|` in the factorized situation of `exists_eq_polynomial_mul`. -/
theorem circleAverage_log_norm_eq_natDegree_mul {g e : ℂ → ℂ} {P : Polynomial ℂ} {s R : ℝ}
    (hP : P.Monic) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) (he : DifferentiableOn ℂ e (ball 0 R))
    (he0 : ∀ w ∈ ball (0 : ℂ) R, e w ≠ 0) (hgPe : ∀ w ∈ ball (0 : ℂ) R, g w = P.eval w * e w)
    (hs : 0 ≤ s) {r : ℝ} (hsr : s < r) (hrR : r < R) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r =
      P.natDegree * Real.log r + Real.log ‖e 0‖ := by
  sorry

/-- **Jensen's formula on an annulus.**  If `g` is holomorphic on a neighbourhood of the closed
disc `|w| ≤ ρ'` and has no zeros in the closed annulus `ρ ≤ |w| ≤ ρ'` (`0 < ρ ≤ ρ'`), then the
circle means of `log |g|` satisfy
`∫_{T_{ρ'}} log |g| dσ - ∫_{T_ρ} log |g| dσ = (number of zeros in D_ρ) · log (ρ'/ρ)`. -/
theorem circleAverage_log_norm_sub {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ')
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall (0 : ℂ) ρ' ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ ≤ ρ' → g w ≠ 0) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ' -
        Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ =
      zeroCount g ρ * Real.log (ρ' / ρ) := by
  sorry

/-- **Monotonicity of circle means of `log |g|`** in the radius (sub-mean value property of the
subharmonic function `log |g|`), for `0 < r ≤ r'`.  False for `r = 0` when `g 0 = 0`, because
`Real.log 0 = 0`. -/
theorem circleAverage_log_norm_mono {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r')
    (hr'U : closedBall (0 : ℂ) r' ⊆ U) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r ≤
      Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r' := by
  sorry

/-- **Argument principle.**  If `g` is holomorphic on a neighbourhood of the closed disc
`|w| ≤ ρ` (`0 ≤ ρ`) and has no zeros on the circle `|w| = ρ`, then the number of its zeros in
`D_ρ` is `(2πi)⁻¹ ∮_{|w| = ρ} g'/g`. -/
theorem zeroCount_eq_circleIntegral {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closedBall (0 : ℂ) ρ ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w ∈ sphere (0 : ℂ) ρ, g w ≠ 0) :
    (zeroCount g ρ : ℂ) = (2 * π * I)⁻¹ * ∮ w in C(0, ρ), deriv g w / g w := by
  sorry

end COC
