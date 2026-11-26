/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Basic
import CharpentierOrtegaCerda.Osgood
import CharpentierOrtegaCerda.Polydisc.Harnack
import CharpentierOrtegaCerda.Polydisc.Slices

/-!
# M02 — Holomorphic functions on polydiscs (interface)

Two-variable facts obtained from one-variable ones (blueprint `M02_Polydisc.md`):

* the maximum principle on a closed polydisc, with the distinguished boundary (a torus);
* a holomorphic function on `D²` bounded on a corner (a neighbourhood of `T²`) is bounded;
* locally uniform limits of holomorphic functions of two variables are holomorphic;
* Montel's theorem in two variables, in ultrafilter form;
* Harnack's inequality for `log |e|`, `e` holomorphic without zeros on a polydisc.

Recall that the norm of `ℂ × ℂ` is the sup norm: `ball (0 : ℂ × ℂ) R` is the polydisc
`D_R × D_R` and `closedBall (0 : ℂ × ℂ) R` its closure.
-/

open Metric Set Filter Topology

namespace COC

/-- **Maximum principle on a closed polydisc.**  If `f` is holomorphic on an open set containing
the closed polydisc `{|z₁| ≤ r₁, |z₂| ≤ r₂}` and `|f| ≤ C` on the torus `T_{r₁} × T_{r₂}`, then
`|f| ≤ C` on the closed polydisc. -/
theorem norm_le_of_forall_mem_torus {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {r₁ r₂ : ℝ}
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ → ‖z.2‖ ≤ r₂ → z ∈ U) {C : ℝ}
    (hC : ∀ z ∈ torus r₁ r₂, ‖f z‖ ≤ C) {z : ℂ × ℂ} (hz₁ : ‖z.1‖ ≤ r₁) (hz₂ : ‖z.2‖ ≤ r₂) :
    ‖f z‖ ≤ C := by
  sorry

/-- A holomorphic function on the bidisc which is bounded on a corner `corner r` is bounded on the
bidisc (by the same bound). -/
theorem norm_le_of_forall_mem_corner {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r C : ℝ} (hr : r < 1) (hC : ∀ z ∈ corner r, ‖f z‖ ≤ C) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) 1) :
    ‖f z‖ ≤ C := by
  sorry

/-- A locally uniform limit of holomorphic functions on an open subset of `ℂ × ℂ` is
holomorphic. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hlim : TendstoLocallyUniformlyOn F f l U) :
    DifferentiableOn ℂ f U := by
  sorry

/-- **Montel's theorem in two variables (ultrafilter form).**  A family of holomorphic functions
on an open set `U ⊆ ℂ × ℂ`, bounded by a continuous function `M`, converges locally uniformly on
`U` along any ultrafilter, to a holomorphic function bounded by `M`. -/
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter {ι : Type*} (𝒰 : Ultrafilter ι)
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : ι → ℂ × ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    {M : ℂ × ℂ → ℝ} (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ M z) ∧
      TendstoLocallyUniformlyOn F f (𝒰 : Filter ι) U := by
  sorry

/-- **Harnack's inequality for `log |e|` on a polydisc.**  Let `e` be holomorphic and zero-free on
the polydisc `D_R × D_R` with `log |e| ≤ B` there.  Then on the closed polydisc of radius
`ρ < R`, `B - log |e(z)| ≤ ((R + ρ)/(R - ρ))² (B - log |e(0)|)`. -/
theorem harnack_log_norm {e : ℂ × ℂ → ℂ} {R ρ B : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (he : DifferentiableOn ℂ e (ball 0 R)) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) R, e z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ × ℂ) R, Real.log ‖e z‖ ≤ B) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ × ℂ) ρ) :
    B - Real.log ‖e z‖ ≤ ((R + ρ) / (R - ρ)) ^ 2 * (B - Real.log ‖e 0‖) := by
  sorry

end COC
