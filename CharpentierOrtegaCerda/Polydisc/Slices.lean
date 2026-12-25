/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs

/-!
# M02 helpers — slices, the one-variable maximum principle

Helper statements for `CharpentierOrtegaCerda/Polydisc.lean` (blueprint `M02_Polydisc.md`, §4):

* the slices `w ↦ f (w, b)`, `w ↦ f (a, w)` of a complex differentiable function of two
  variables are complex differentiable;
* the maximum principle on a closed disc `|w| ≤ r` centred at `0` (also for `r = 0`), for a
  function complex differentiable at every point of the closed disc.
-/

@[expose] public section

open Metric Set Filter Topology

namespace COC

/-- The first slice of a complex differentiable function of two variables is complex
differentiable. -/
theorem differentiableAt_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} {a b : ℂ} (hf : DifferentiableAt ℂ f (a, b)) :
    DifferentiableAt ℂ (fun w ↦ f (w, b)) a :=
  hf.comp a (differentiableAt_id.prodMk (differentiableAt_const b))

/-- The second slice of a complex differentiable function of two variables is complex
differentiable. -/
theorem differentiableAt_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} {a b : ℂ} (hf : DifferentiableAt ℂ f (a, b)) :
    DifferentiableAt ℂ (fun w ↦ f (a, w)) b :=
  hf.comp b ((differentiableAt_const a).prodMk differentiableAt_id)

/-- **Maximum principle on a closed disc** `|w| ≤ r` (one variable; `r = 0` allowed).  If `g` is
complex differentiable at every point of the closed disc and `‖g‖ ≤ C` on the circle `|w| = r`,
then `‖g‖ ≤ C` on the closed disc. -/
theorem norm_le_of_forall_mem_sphere_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {r C : ℝ}
    (hg : ∀ w : ℂ, ‖w‖ ≤ r → DifferentiableAt ℂ g w) (hC : ∀ w : ℂ, ‖w‖ = r → ‖g w‖ ≤ C)
    {w : ℂ} (hw : ‖w‖ ≤ r) : ‖g w‖ ≤ C := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hC w (le_antisymm hw (norm_nonneg w))
  have hd : DiffContOnCl ℂ g (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ (hg z ?_).differentiableWithinAt
    rw [closure_ball 0 hr, mem_closedBall_zero_iff] at hz
    exact hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun z hz ↦ ?_) ?_
  · rw [frontier_ball 0 hr, mem_sphere_zero_iff_norm] at hz
    exact hC z hz
  · rw [closure_ball 0 hr, mem_closedBall_zero_iff]
    exact hw

end COC
