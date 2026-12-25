/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Defs

/-!
# The logarithm of `∏ (1 - a / ζ)`

For a multiset `M` of points of `|a| ≤ r`, `rootLog M ζ = ∑ log (1 - a / ζ)` is holomorphic on
`|ζ| > r`, tends to `0` at infinity, and `∏ (ζ - a) = ζ ^ card M * exp (rootLog M ζ)`.  It is used
for the roots of a polynomial in Lemma 3 and in the proof of Proposition 2.
-/

@[expose] public section

open Metric Set Filter Topology Complex

namespace COC

variable {r : ℝ}

/-- The logarithm of `∏ (1 - a / ζ)` for roots `a` in `|a| ≤ r`. -/
noncomputable def rootLog (M : Multiset ℂ) (ζ : ℂ) : ℂ := (M.map fun a ↦ log (1 - a / ζ)).sum

theorem rootLog_cons (a : ℂ) (M : Multiset ℂ) :
    rootLog (a ::ₘ M) = fun ζ ↦ log (1 - a / ζ) + rootLog M ζ := by
  funext ζ
  simp [rootLog]

theorem norm_div_lt_one_of_le (hr : 0 ≤ r) {a ζ : ℂ} (ha : ‖a‖ ≤ r) (hζ : r < ‖ζ‖) :
    ‖a / ζ‖ < 1 := by
  rw [norm_div, div_lt_one (hr.trans_lt hζ)]
  exact ha.trans_lt hζ

theorem one_sub_div_mem_slitPlane (hr : 0 ≤ r) {a ζ : ℂ} (ha : ‖a‖ ≤ r) (hζ : r < ‖ζ‖) :
    1 - a / ζ ∈ slitPlane := by
  refine Or.inl ?_
  have h := (re_le_norm (a / ζ)).trans_lt (norm_div_lt_one_of_le hr ha hζ)
  simpa using h

theorem differentiableOn_rootLog (hr : 0 ≤ r) {M : Multiset ℂ} (hM : ∀ a ∈ M, ‖a‖ ≤ r) :
    DifferentiableOn ℂ (rootLog M) {ζ | r < ‖ζ‖} := by
  induction M using Multiset.induction_on with
  | empty =>
    have : rootLog 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [rootLog]
    rw [this]
    exact differentiableOn_const _
  | cons a M ih =>
    rw [rootLog_cons]
    refine DifferentiableOn.add (fun ζ hζ ↦ ?_) (ih fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb))
    have h0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans_lt hζ)
    have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦ 1 - a / ζ) ζ :=
      (differentiableAt_const (c := (1 : ℂ))).sub
        ((differentiableAt_const (c := a)).div differentiableAt_id h0)
    exact (hd.clog (one_sub_div_mem_slitPlane hr (hM a (Multiset.mem_cons_self a M)) hζ))
      |>.differentiableWithinAt

theorem tendsto_rootLog (M : Multiset ℂ) : Tendsto (rootLog M) (cocompact ℂ) (𝓝 0) := by
  have h1 : ∀ a : ℂ, Tendsto (fun ζ : ℂ ↦ log (1 - a / ζ)) (cocompact ℂ) (𝓝 0) := by
    intro a
    have h2 : Tendsto (fun ζ : ℂ ↦ 1 - a / ζ) (cocompact ℂ) (𝓝 1) := by
      have h3 : Tendsto (fun ζ : ℂ ↦ ζ⁻¹) (cocompact ℂ) (𝓝 0) := by
        rw [← cobounded_eq_cocompact]
        exact tendsto_inv₀_cobounded
      simpa [div_eq_mul_inv] using (h3.const_mul a).const_sub 1
    have h4 := (continuousAt_clog one_mem_slitPlane).tendsto.comp h2
    rwa [log_one] at h4
  induction M using Multiset.induction_on with
  | empty =>
    have : rootLog 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [rootLog]
    rw [this]
    exact tendsto_const_nhds
  | cons a M ih =>
    rw [rootLog_cons]
    simpa using (h1 a).add ih

theorem prod_sub_eq_pow_mul_exp_rootLog (hr : 0 ≤ r) {M : Multiset ℂ} (hM : ∀ a ∈ M, ‖a‖ ≤ r)
    {ζ : ℂ} (hζ : r < ‖ζ‖) :
    (M.map fun a ↦ ζ - a).prod = ζ ^ M.card * exp (rootLog M ζ) := by
  have h0 : ζ ≠ 0 := norm_pos_iff.1 (hr.trans_lt hζ)
  induction M using Multiset.induction_on with
  | empty => simp [rootLog]
  | cons a M ih =>
    have hne := slitPlane_ne_zero
      (one_sub_div_mem_slitPlane hr (hM a (Multiset.mem_cons_self a M)) hζ)
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb),
      rootLog_cons, Multiset.card_cons]
    simp only [exp_add, exp_log hne]
    field_simp
    ring

end COC
