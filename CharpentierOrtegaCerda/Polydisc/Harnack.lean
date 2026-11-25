/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Defs

/-!
# M02 helpers — Harnack's inequality in one variable

Helper statements for `COC.harnack_log_norm` (blueprint `M02_Polydisc.md`, §4):

* `B - log ‖g‖` is harmonic where `g` is holomorphic and zero-free
  (Mathlib: `AnalyticAt.harmonicAt_log_norm`);
* Harnack's inequality `u w ≤ (R + |w|)/(R - |w|) · u 0` for a nonnegative harmonic function on
  the disc `D_R`, from Mathlib's Poisson formula on the circles `|ζ| = s < R`
  (`InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul`), the kernel bound
  `re_herglotzRieszKernel_le` and the limit `s → R⁻`;
* the same with the uniform constant `(R + ρ)/(R - ρ)` on `|w| ≤ ρ`.
-/

open Metric Set Filter Topology

namespace COC

/-- `B - log ‖g‖` is harmonic on an open set where `g` is holomorphic and zero-free. -/
theorem harmonicOnNhd_const_sub_log_norm {g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) (hg0 : ∀ w ∈ V, g w ≠ 0) (B : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun w ↦ B - Real.log ‖g w‖) V := by
  sorry

/-- **Harnack's inequality** on the disc `D_R` (one variable): a nonnegative harmonic function `u`
on `D_R` satisfies `u w ≤ (R + |w|)/(R - |w|) · u 0` for `|w| < R`. -/
theorem harnack_disc {u : ℂ → ℝ} {R : ℝ} (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 R))
    (hu0 : ∀ w ∈ ball (0 : ℂ) R, 0 ≤ u w) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    u w ≤ (R + ‖w‖) / (R - ‖w‖) * u 0 := by
  sorry

/-- **Harnack's inequality** on the disc `D_R`, uniform form: for `|w| ≤ ρ < R`,
`u w ≤ (R + ρ)/(R - ρ) · u 0`. -/
theorem harnack_disc_of_norm_le {u : ℂ → ℝ} {R ρ : ℝ} (hρR : ρ < R)
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 R))
    (hu0 : ∀ w ∈ ball (0 : ℂ) R, 0 ≤ u w) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    u w ≤ (R + ρ) / (R - ρ) * u 0 := by
  sorry

end COC
