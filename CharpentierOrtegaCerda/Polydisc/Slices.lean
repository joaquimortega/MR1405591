/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Defs

/-!
# M02 helpers — slices, the one-variable maximum principle, Lipschitz bounds on polydiscs

Helper statements for `CharpentierOrtegaCerda/Polydisc.lean` (blueprint `M02_Polydisc.md`, §4):

* the slices `w ↦ f (w, b)`, `w ↦ f (a, w)` of a complex differentiable function of two
  variables are complex differentiable;
* the maximum principle on a closed disc `|w| ≤ r` centred at `0` (also for `r = 0`), for a
  function complex differentiable at every point of the closed disc;
* the Lipschitz bound `C / r` on `D(c, r)` for a function bounded by `C` on `D̄(c, 2r)` (Cauchy
  estimate), and its two-variable version `2 C / r` on a polydisc (one variable at a time).
-/

open Metric Set Filter Topology

namespace COC

/-- The first slice of a complex differentiable function of two variables is complex
differentiable. -/
theorem differentiableAt_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} {a b : ℂ} (hf : DifferentiableAt ℂ f (a, b)) :
    DifferentiableAt ℂ (fun w ↦ f (w, b)) a := by
  sorry

/-- The second slice of a complex differentiable function of two variables is complex
differentiable. -/
theorem differentiableAt_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} {a b : ℂ} (hf : DifferentiableAt ℂ f (a, b)) :
    DifferentiableAt ℂ (fun w ↦ f (a, w)) b := by
  sorry

/-- **Maximum principle on a closed disc** `|w| ≤ r` (one variable; `r = 0` allowed).  If `g` is
complex differentiable at every point of the closed disc and `‖g‖ ≤ C` on the circle `|w| = r`,
then `‖g‖ ≤ C` on the closed disc. -/
theorem norm_le_of_forall_mem_sphere_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {r C : ℝ}
    (hg : ∀ w : ℂ, ‖w‖ ≤ r → DifferentiableAt ℂ g w) (hC : ∀ w : ℂ, ‖w‖ = r → ‖g w‖ ≤ C)
    {w : ℂ} (hw : ‖w‖ ≤ r) : ‖g w‖ ≤ C := by
  sorry

/-- **Lipschitz bound from the Cauchy estimate** (one variable).  If `g` is complex differentiable
on the closed disc `D̄(c, 2r)` and bounded by `C` there, then `g` is `C / r`-Lipschitz on the open
disc `D(c, r)`. -/
theorem norm_sub_le_of_ball {g : ℂ → ℂ} {c : ℂ} {r C : ℝ} (hr : 0 < r)
    (hg : ∀ w ∈ closedBall c (2 * r), DifferentiableAt ℂ g w)
    (hC : ∀ w ∈ closedBall c (2 * r), ‖g w‖ ≤ C) {a a' : ℂ} (ha : a ∈ ball c r)
    (ha' : a' ∈ ball c r) : ‖g a - g a'‖ ≤ C / r * ‖a - a'‖ := by
  sorry

/-- **Lipschitz bound on a polydisc** (two variables).  If `g` is holomorphic on an open set
containing the closed polydisc `D̄(x, 2r)` (sup norm) and bounded by `C` there, then `g` is
`2 C / r`-Lipschitz on the open polydisc `D(x, r)`. -/
theorem norm_sub_le_of_polydisc {g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {x : ℂ × ℂ} {r C : ℝ} (hr : 0 < r)
    (hsub : closedBall x (2 * r) ⊆ U) (hC : ∀ y ∈ closedBall x (2 * r), ‖g y‖ ≤ C)
    {y y' : ℂ × ℂ} (hy : y ∈ ball x r) (hy' : y' ∈ ball x r) :
    ‖g y - g y'‖ ≤ 2 * (C / r) * ‖y - y'‖ := by
  sorry

end COC
