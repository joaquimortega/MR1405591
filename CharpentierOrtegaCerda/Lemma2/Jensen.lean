/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Basic
import CharpentierOrtegaCerda.OneVar
import CharpentierOrtegaCerda.OneVar.Jensen

/-!
# M06 — Lemma 2, one-variable tools

One-variable facts used in the proof of Lemma 2 (blueprint `M06_Lemma2.md`, §4):

* `zeroCount_eq_of_forall_ne_zero_min_max`: the zero count does not change across a closed annulus
  without zeros, radii in either order (symmetric form of `zeroCount_eq_of_forall_ne_zero` of
  `Basic.lean`);
* `circleAverage_log_norm_sub_of_nonneg`: Jensen's formula on an annulus without zeros, for radii
  in either order and allowing radius `0` (where it is the mean value property of the harmonic
  function `log |g|`).

Also used: `zeroCount_of_nonpos`, `analyticOrderNatAt_eq_zero_of_ne_zero`,
`zeroCount_eq_of_forall_ne_zero` (`Basic.lean`, M00) and the monotonicity of circle means
`circleAverage_log_norm_mono` (`OneVar/Jensen.lean`, M03; a proof is in `M06_Lemma2.md`,
Appendix).  These are variants of contract lemmas of M00 and M03; they can be moved to
`OneVar/` later.
-/

open Metric Set Filter Topology

namespace COC

/-- The zero count does not change across a closed annulus without zeros (radii in either
order). -/
theorem zeroCount_eq_of_forall_ne_zero_min_max {g : ℂ → ℂ} {ρ ρ' : ℝ}
    (hne : ∀ w : ℂ, min ρ ρ' ≤ ‖w‖ → ‖w‖ ≤ max ρ ρ' → g w ≠ 0) :
    zeroCount g ρ = zeroCount g ρ' := by
  sorry

/-- **Jensen's formula on an annulus, signed version.**  For radii `ρ, ρ' ≥ 0` in either order,
if `g` is holomorphic on a neighbourhood of the closed disc of radius `max ρ ρ'` and has no zeros
in the closed annulus `min ρ ρ' ≤ |w| ≤ max ρ ρ'`, then
`∫_{T_{ρ'}} log |g| dσ - ∫_{T_ρ} log |g| dσ = (number of zeros in D_ρ) · log (ρ'/ρ)`.
(If one radius is `0` both sides vanish: mean value property, `Real.log 0 = 0`.) -/
theorem circleAverage_log_norm_sub_of_nonneg {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall (0 : ℂ) (max ρ ρ') ⊆ U)
    (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, min ρ ρ' ≤ ‖w‖ → ‖w‖ ≤ max ρ ρ' → g w ≠ 0) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ' -
        Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ =
      zeroCount g ρ * Real.log (ρ' / ρ) := by
  sorry

end COC
