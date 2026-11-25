/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.OneVar.LocalConstancy
import CharpentierOrtegaCerda.OneVar.TorusMean

/-!
# M03 — One-variable tools: zero counts, factorization, Jensen on annuli (interface)

These are the one-variable facts used on the slices `h(·, z₂)`, `h(z₁, ·)` of a holomorphic
function of two variables (blueprint `M03_OneVar.md`):

* finiteness of the zeros and the factorization `g = P · e` on a disc, `P` a monic polynomial
  whose roots are the zeros of `g` (with multiplicity) and `e` holomorphic without zeros;
* the argument principle `zeroCount g ρ = (2πi)⁻¹ ∮ g'/g`;
* local constancy of the zero count of a slice under perturbation of the slice and of the radius;
* Jensen's formula on an annulus without zeros.
-/

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- **Factorization on a disc.**  If `g` is holomorphic on the disc `D_R` and has no zeros in the
annulus `s < |w| < R` (with `s < R`), then `g = P · e` on `D_R` where `P` is a monic polynomial
whose roots lie in the closed disc `|a| ≤ s`, with multiplicities the orders of vanishing of `g`
in `D_R`,
and `e` is holomorphic and zero-free on `D_R`.  In particular `zeroCount g ρ = deg P` for every
`ρ ∈ (s, R)`.  (`g` is assumed not identically zero through the existence of a zero-free point.) -/
theorem exists_eq_polynomial_mul {g : ℂ → ℂ} {s R : ℝ} (hsR : s < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) :
    ∃ P : Polynomial ℂ, P.Monic ∧ (∀ a ∈ P.roots, ‖a‖ ≤ s) ∧
      (∀ a ∈ ball (0 : ℂ) R, P.rootMultiplicity a = analyticOrderNatAt g a) ∧
      (∀ ρ, s < ρ → ρ < R → zeroCount g ρ = P.natDegree) ∧
      ∃ e : ℂ → ℂ, DifferentiableOn ℂ e (ball 0 R) ∧ (∀ w ∈ ball (0 : ℂ) R, e w ≠ 0) ∧
        ∀ w ∈ ball (0 : ℂ) R, g w = P.eval w * e w :=
  exists_eq_polynomial_mul' hsR hg hne

/-- `log |P(w)|` as a sum over the zeros of `g`, in the setting of `exists_eq_polynomial_mul`. -/
theorem log_norm_eval_eq_finsum {g : ℂ → ℂ} {s R : ℝ} {P : Polynomial ℂ} (hP : P.Monic)
    (hPg : ∀ a ∈ ball (0 : ℂ) R, P.rootMultiplicity a = analyticOrderNatAt g a)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) {w : ℂ} (hw : s < ‖w‖) {ρ : ℝ} (hsρ : s < ρ)
    (hρR : ρ ≤ R) :
    Real.log ‖P.eval w‖ =
      ∑ᶠ a ∈ ball (0 : ℂ) ρ, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖ :=
  log_norm_eval_eq_finsum' hP hPg hroots hw hsρ hρR

/-- **Argument principle.**  If `g` is holomorphic on a neighbourhood of the closed disc
`|w| ≤ ρ` (`0 ≤ ρ`) and has no zeros on the circle `|w| = ρ`, then the number of its zeros in
`D_ρ` is `(2πi)⁻¹ ∮_{|w| = ρ} g'/g`. -/
theorem zeroCount_eq_circleIntegral {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closedBall (0 : ℂ) ρ ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w ∈ sphere (0 : ℂ) ρ, g w ≠ 0) :
    (zeroCount g ρ : ℂ) = (2 * π * I)⁻¹ * ∮ w in C(0, ρ), deriv g w / g w :=
  zeroCount_eq_circleIntegral' hρ hU hρU hg hne

/-- **Local constancy of the zero count of a slice.**  Let `h` be holomorphic on an open set
`U ⊆ ℂ × ℂ`, `ρ₀ : ℝ`, and suppose the closed disc `{|w| ≤ ρ₀} × {c₀}` lies in `U` and `h` has
no zeros on the circle `{|w| = ρ₀} × {c₀}`.  Then for `(c, ρ)` close to `(c₀, ρ₀)`
the slice `h(·, c)` has as many zeros in `D_ρ` as `h(·, c₀)` in `D_{ρ₀}`. -/
theorem eventually_zeroCount_eq {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀),
      zeroCount (fun w ↦ h (w, p.1)) p.2 = zeroCount (fun w ↦ h (w, c₀)) ρ₀ :=
  eventually_zeroCount_eq' hU hh hsub hne

/-- **Jensen's formula on an annulus.**  If `g` is holomorphic on a neighbourhood of the closed
disc `|w| ≤ ρ'` and has no zeros in the closed annulus `ρ ≤ |w| ≤ ρ'` (`0 < ρ ≤ ρ'`), then the
circle means of `log |g|` satisfy
`∫_{T_{ρ'}} log |g| dσ - ∫_{T_ρ} log |g| dσ = (number of zeros in D_ρ) · log (ρ'/ρ)`. -/
theorem circleAverage_log_norm_sub {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ')
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall (0 : ℂ) ρ' ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ ≤ ρ' → g w ≠ 0) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ' -
        Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ =
      zeroCount g ρ * Real.log (ρ' / ρ) :=
  circleAverage_log_norm_sub' hρ hρρ' hU hρU hg hne

/-- For `|w| = 1` and roots in the closed unit disc, `|P(w)| ≤ 2^{deg P}` for a monic `P`. -/
theorem norm_eval_le_two_pow {P : Polynomial ℂ} (hP : P.Monic) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1)
    {w : ℂ} (hw : ‖w‖ = 1) : ‖P.eval w‖ ≤ 2 ^ P.natDegree :=
  norm_eval_le_two_pow' hP hroots hw

end COC
