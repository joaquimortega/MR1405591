/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Laurent
public import CharpentierOrtegaCerda.OneVar
public import CharpentierOrtegaCerda.OneVar.RootLog

/-!
# M07 (part 1) — The negative Laurent part of a slice

Let `g` be holomorphic on `D_R` (`R > 1`) without zeros on `s < |w| < R`, and let `φ` be a
continuous function on a circle `|w| = ρ` (`s < ρ < 1`) with `g(w) = w ^ k · exp φ(w)` there.
Then `Re P⁻φ(w) = Σ_{g(a) = 0, |a| < 1} ord_a g · log |w - a|` for `|w| = 1`
(`re_lminus_eq_finsum`).  Proof: `g = P · e` with `P` monic (roots = zeros of `g`) and `e = exp ℓ`
zero-free on `D_R`; `P(w) = w ^ (deg P) · exp (polyLog P w)` with
`polyLog P w = Σ_a log (1 - a/w)` holomorphic on `|w| > s` and `→ 0` at `∞`; hence
`exp (φ - polyLog P - ℓ) = w ^ (deg P - k)` on the circle, so `k = deg P` and
`φ = polyLog P + ℓ + c` there; finally `P⁻φ = polyLog P`.

This is step 3 of the proof of Lemma 3 in the blueprint (`M07_Lemma3.md`, §3, step S).
-/

@[expose] public section

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- `Σ_{a ∈ roots P} log (1 - a/w)` (roots with multiplicity, principal branch): for a monic `P`
with roots in `|a| ≤ s` it is a holomorphic logarithm of `P(w)/w^{deg P}` on `|w| > s`, vanishing
at `∞`. -/
noncomputable def polyLog (P : Polynomial ℂ) : ℂ → ℂ := rootLog P.roots

theorem differentiableOn_polyLog {P : Polynomial ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) :
    DifferentiableOn ℂ (polyLog P) {w | s < ‖w‖} :=
  differentiableOn_rootLog hs hroots

theorem tendsto_polyLog (P : Polynomial ℂ) : Tendsto (polyLog P) (cocompact ℂ) (𝓝 0) :=
  tendsto_rootLog P.roots

theorem exp_polyLog {P : Polynomial ℂ} (hP : P.Monic) {s : ℝ} (hs : 0 ≤ s)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) {w : ℂ} (hw : s < ‖w‖) :
    exp (polyLog P w) = P.eval w / w ^ P.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hs.trans_lt hw)
  have hcard : P.natDegree = Multiset.card P.roots :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots
  have hprod : P = (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard.symm).symm
  have hev : P.eval w = (P.roots.map fun a ↦ w - a).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  rw [polyLog, hev, prod_sub_eq_pow_mul_exp_rootLog hs hroots hw, hcard,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hw0)]

/-- Reduction of the slice identity: the logarithm `φ` agrees on the circle with
`polyLog P + (ℓ + c)`, where `g = P · exp ℓ`. -/
theorem exists_const_of_exp_eq {φ ℓ : ℂ → ℂ} {P : Polynomial ℂ} {s R ρ : ℝ} {k : ℤ} {g : ℂ → ℂ}
    (hP : P.Monic) (hs : 0 ≤ s) (hsρ : s < ρ) (hρR : ρ < R)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) (hℓ : DifferentiableOn ℂ ℓ (ball 0 R))
    (hφ : ContinuousOn φ (sphere 0 ρ))
    (hge : ∀ w ∈ sphere (0 : ℂ) ρ, g w = P.eval w * exp (ℓ w))
    (hgφ : ∀ w ∈ sphere (0 : ℂ) ρ, g w = w ^ k * exp (φ w)) :
    ∃ c : ℂ, ∀ w ∈ sphere (0 : ℂ) ρ, φ w = polyLog P w + (ℓ w + c) := by
  have hρ0 : 0 < ρ := hs.trans_lt hsρ
  have hsph : sphere (0 : ℂ) ρ ⊆ {w | s < ‖w‖} := fun w hw ↦ by
    rw [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hw]; exact hsρ
  have hsphR : sphere (0 : ℂ) ρ ⊆ ball 0 R := fun w hw ↦ by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]; exact hρR
  have hψ : ContinuousOn (fun w ↦ φ w - polyLog P w - ℓ w) (sphere 0 ρ) :=
    (hφ.sub ((differentiableOn_polyLog hs hroots).continuousOn.mono hsph)).sub
      (hℓ.continuousOn.mono hsphR)
  have hexp : ∀ w ∈ sphere (0 : ℂ) ρ,
      exp (φ w - polyLog P w - ℓ w) = w ^ ((P.natDegree : ℤ) - k) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl; rw [mem_sphere_zero_iff_norm, norm_zero] at hw; exact hρ0.ne hw
    have h1 := exp_polyLog hP hs hroots (hsph hw)
    have h2 : w ^ k * exp (φ w) = P.eval w * exp (ℓ w) := (hgφ w hw).symm.trans (hge w hw)
    rw [eq_div_iff (pow_ne_zero _ hw0)] at h1
    rw [exp_sub, exp_sub, zpow_sub₀ hw0, zpow_natCast, div_div,
      div_eq_div_iff (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) (zpow_ne_zero _ hw0)]
    rw [← h1] at h2
    linear_combination h2
  have hk : (P.natDegree : ℤ) - k = 0 := eq_zero_of_exp_eq_zpow hρ0 hψ hexp
  have hpre : IsPreconnected (sphere (0 : ℂ) ρ) :=
    isPreconnected_sphere (by simp) 0 ρ
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq (g := fun _ ↦ (0 : ℂ)) hpre hψ continuousOn_const
    fun w hw ↦ by rw [hexp w hw, hk]; simp
  refine ⟨n * (2 * π * I), fun w hw ↦ ?_⟩
  have := hn w hw
  simp only [zero_add] at this
  linear_combination this

/-- **The negative Laurent part of a slice.**  If `g` is holomorphic on `D_R` without zeros on
`s < |w| < R` and `g = w ^ k · exp φ` on the circle `|w| = ρ` (`0 ≤ s < ρ < 1 < R`), then on the
unit circle `Re P⁻φ(w) = Σ_{|a| < 1} ord_a g · log |w - a|`. -/
theorem re_lminus_eq_finsum {g φ : ℂ → ℂ} {s R ρ : ℝ} {k : ℤ} (hs : 0 ≤ s) (hsρ : s < ρ)
    (hρ1 : ρ < 1) (hR : 1 < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) (hφ : ContinuousOn φ (sphere 0 ρ))
    (hgφ : ∀ w ∈ sphere (0 : ℂ) ρ, g w = w ^ k * exp (φ w)) {w : ℂ} (hw : ‖w‖ = 1) :
    (lminus ρ φ w).re =
      ∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖ := by
  have hsR : s < R := hsρ.trans (hρ1.trans hR)
  have hρ0 : 0 < ρ := hs.trans_lt hsρ
  obtain ⟨P, hP, hroots, hmult, -, e, he, he0, hge⟩ := exists_eq_polynomial_mul hsR hg hne
  obtain ⟨ℓ, hℓ, hℓe⟩ := exists_log_of_convex isOpen_ball (convex_ball (0 : ℂ) R) he he0
  have hsphR : sphere (0 : ℂ) ρ ⊆ ball 0 R := fun w hw ↦ by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hw]; exact hρ1.trans hR
  obtain ⟨c, hc⟩ := exists_const_of_exp_eq (g := g) hP hs hsρ (hρ1.trans hR) hroots hℓ hφ
    (fun w hw ↦ by rw [hge w (hsphR hw), hℓe w (hsphR hw)]) hgφ
  have hsph : sphere (0 : ℂ) ρ ⊆ {w | s < ‖w‖} := fun w hw ↦ by
    rw [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hw]; exact hsρ
  have hw1 : ρ < ‖w‖ := by rw [hw]; exact hρ1
  have hcont1 : ContinuousOn (polyLog P) (sphere 0 ρ) :=
    (differentiableOn_polyLog hs hroots).continuousOn.mono hsph
  have hcont2 : ContinuousOn (fun w ↦ ℓ w + c) (sphere 0 ρ) :=
    (hℓ.continuousOn.mono hsphR).add continuousOn_const
  have habs : |ρ| = ρ := abs_of_pos hρ0
  have hlm : lminus ρ φ w = polyLog P w := by
    rw [lminus_congr (G := fun w ↦ polyLog P w + (ℓ w + c))
      (fun x hx ↦ hc x (by rwa [habs] at hx)) w,
      lminus_add hρ0.le hcont1 hcont2 hw1.ne',
      lminus_eq_self hs hsρ (differentiableOn_polyLog hs hroots) (tendsto_polyLog P) hw1,
      lminus_eq_zero (F := fun w ↦ ℓ w + c) hρ0.le (hρ1.trans hR)
        (hℓ.add (differentiableOn_const c)) hw1, add_zero]
  have hwA : s < ‖w‖ := by rw [hw]; exact hsρ.trans hρ1
  have hre : (polyLog P w).re = Real.log ‖P.eval w‖ := by
    have h1 := exp_polyLog hP hs hroots hwA
    have h2 : (polyLog P w).re = Real.log ‖exp (polyLog P w)‖ := by
      rw [Complex.norm_exp, Real.log_exp]
    rw [h2, h1, norm_div, norm_pow, hw]; simp
  rw [hlm, hre]
  exact log_norm_eval_eq_finsum hP hmult hroots hwA (ρ := 1) (hsρ.trans hρ1) hR.le

end COC
