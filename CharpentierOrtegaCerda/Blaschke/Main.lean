/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Blaschke.Slices
public import CharpentierOrtegaCerda.Currents.Defs
public import CharpentierOrtegaCerda.Currents.LemmaK

/-!
# Lemma 2: the Blaschke condition

The divisor of Lemma 2 (p. 332) satisfies the Blaschke condition `∫ δ |θ| < ∞`, where `δ` is the
distance to the boundary of the bidisc. The current is `θ = i∂∂̄ log |h|` (`ZB.IsSolution`), and the
mass is written in terms of its slices (`ZB.IsSlicing`, `COC.Currents.blaschkeMass`); it is
comparable to `∫ δ |θ|`, because `2 |θ₁₂| ≤ θ₁₁ + θ₂₂` (this comparison is not formalized).
Such a current and such slices exist (`ZB.isSolution_logCurrent`, `ZB.exists_isSlicing`).

The paper deduces the condition from the bound of the means of `log |h|` over the tori by [Ch1].
Here only Jensen's formula in one variable is used, on the slices, and the result is stronger:
`∫ (1 - |ζ_j|) θ_jj < ∞` for `j = 1, 2`. The code comes from the formalization of the thesis of
J. Ortega-Cerdà (`VENDORED.md`).
-/

open MeasureTheory Metric Set Filter ProbabilityTheory Real
open scoped ENNReal Topology

public noncomputable section

namespace COC.Blaschke

/-- A function that avoids the tori is not identically zero. -/
theorem exists_ne_zero_of_avoidsTori {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ z ∈ ZB.bidisc, h z ≠ 0 := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.2 zero_lt_one
  have h1 := hη.mapsTo_fst h0
  have h2 := hη.mapsTo_snd h0
  obtain ⟨z, hz⟩ := torus_nonempty h1.1 h2.1
  refine ⟨z, ?_, hE 0 h0 z hz⟩
  change z ∈ (ZB.bidisc : Set (ℂ × ℂ))
  rw [← Currents.ball_eq_bidisc]
  exact torus_subset_ball h1.2 h2.2 hz

/-- `log (1 / max x b)` dominates a multiple of `1 - x` on `[0, 1)`. -/
theorem min_mul_one_sub_le_log {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hb1 : b < 1) (hx1 : x < 1) :
    min 1 (log b⁻¹) * (1 - x) ≤ log (1 / max x b) := by
  rw [one_div]
  rcases le_total x b with h | h
  · rw [max_eq_right h]
    exact (mul_le_of_le_one_right (le_min zero_le_one
      (log_nonneg ((one_le_inv₀ hb).2 hb1.le))) (by linarith)).trans (min_le_right _ _)
  · rw [max_eq_left h]
    have hx0 : 0 < x := hb.trans_le h
    have h2 := log_le_sub_one_of_pos hx0
    calc min 1 (log b⁻¹) * (1 - x) ≤ 1 * (1 - x) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      _ ≤ log x⁻¹ := by rw [log_inv]; linarith

/-- The condition `∫ (1 - |ζ|) θ₂₂(w, ζ) < ∞`, for a kernel whose measures are those of the zeros of
the slices `h(w, ·)`. -/
theorem lintegral_slices_lt_top {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂)
    (κ : Kernel ℂ ℂ)
    (hκ : ∀ᵐ w ∂volume.restrict ZB.disc, κ w = ZB.zeroMeasure fun s ↦ h (w, s)) :
    ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ w < ⊤ := by
  obtain ⟨C, hC, -⟩ := lemma2 hh hη hE
  obtain ⟨M, N, hM, -⟩ := exists_counts_on_tori hh hη hE
  obtain ⟨τ₀, hτ₀, ha, hb⟩ := exists_le_eta hη (r := 1 / 2) (by norm_num)
  set a := η₁ τ₀
  set b := η₂ τ₀
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have ha1 : a < 1 := (hη.mapsTo_fst hτ₀).2
  have hb1 : b < 1 := (hη.mapsTo_snd hτ₀).2
  set K := ENNReal.ofReal (π / 2) * ENNReal.ofReal
    (π * (C - torusAverage (fun z ↦ log ‖h z‖) a b) + 2 * π * M)
  -- radii tending to `1`
  have hrad : ∀ n : ℕ, max (1 - 1 / ((n : ℝ) + 2)) b < 1 := fun n ↦ by
    refine max_lt ?_ hb1
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  choose τ hτ hτ1 hτ2 using fun n ↦ exists_le_eta hη (hrad n)
  set R : ℕ → ℝ := fun n ↦ η₁ (τ n)
  set r : ℕ → ℝ := fun n ↦ η₂ (τ n)
  have hlim : ∀ u : ℕ → ℝ, (∀ n : ℕ, max (1 - 1 / ((n : ℝ) + 2)) b ≤ u n) → (∀ n, u n < 1) →
      Tendsto u atTop (𝓝 1) := by
    intro u h1 h2
    have h3 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h5 := h4.const_sub 1
      rw [sub_zero] at h5
      refine h5.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds
      (fun n ↦ (le_max_left _ _).trans (h1 n)) fun n ↦ (h2 n).le
  have hR1 : ∀ n, R n < 1 := fun n ↦ (hη.mapsTo_fst (hτ n)).2
  have hr1 : ∀ n, r n < 1 := fun n ↦ (hη.mapsTo_snd (hτ n)).2
  have hRlim := hlim R hτ1 hR1
  have hrlim := hlim r hτ2 hr1
  have hbound : ∀ n, ∫⁻ w in ball (0 : ℂ) (R n),
      ∫⁻ ζ, ENNReal.ofReal (log (r n / max ‖ζ‖ b)) ∂κ w ≤ K := fun n ↦
    lintegral_slices_le hh hκ ha0 ha1 hb0 hb1 (hE τ₀ hτ₀) (fun z hz ↦ hM τ₀ hτ₀ z hz)
      (hC τ₀ hτ₀) (hη.mapsTo_fst (hτ n)).1 (hR1 n) ((le_max_right _ _).trans (hτ2 n)) (hr1 n)
      (hE (τ n) (hτ n)) (hC (τ n) (hτ n))
  -- the limit
  set G : ℕ → ℂ → ℝ≥0∞ := fun n ↦ (ball (0 : ℂ) (R n)).indicator fun w ↦
    ∫⁻ ζ, ENNReal.ofReal (log (r n / max ‖ζ‖ b)) ∂κ w
  have hm : ∀ n, Measurable fun ζ : ℂ ↦ ENNReal.ofReal (log (r n / max ‖ζ‖ b)) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (measurable_const.div (measurable_norm.max measurable_const)))
  have hGm : ∀ n, Measurable (G n) := fun n ↦
    ((hm n).lintegral_kernel).indicator measurableSet_ball
  have hpt : ∀ w ∈ ZB.disc,
      ∫⁻ ζ, ENNReal.ofReal (log (1 / max ‖ζ‖ b)) ∂κ w ≤ liminf (fun n ↦ G n w) atTop := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa [ZB.disc] using hw
    have h1 : ∀ᶠ n in atTop, G n w = ∫⁻ ζ, ENNReal.ofReal (log (r n / max ‖ζ‖ b)) ∂κ w := by
      filter_upwards [hRlim.eventually (lt_mem_nhds hw1)] with n hn
      exact indicator_of_mem (mem_ball_zero_iff.2 hn) _
    rw [liminf_congr h1]
    refine le_trans (lintegral_mono fun ζ ↦ ?_) (lintegral_liminf_le hm)
    have hmax : 0 < max ‖ζ‖ b := lt_max_of_lt_right hb0
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal (log (r n / max ‖ζ‖ b))) atTop
        (𝓝 (ENNReal.ofReal (log (1 / max ‖ζ‖ b)))) :=
      ENNReal.tendsto_ofReal ((hrlim.div_const _).log (div_ne_zero one_ne_zero hmax.ne'))
    exact h2.liminf_eq.ge
  have hfin : ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (log (1 / max ‖ζ‖ b)) ∂κ w ≤ K := by
    refine (setLIntegral_mono' measurableSet_ball hpt).trans
      ((lintegral_liminf_le hGm).trans (liminf_le_of_frequently_le' ?_))
    refine Eventually.frequently (Eventually.of_forall fun n ↦ ?_)
    refine le_trans (setLIntegral_le_lintegral _ _) ?_
    simp only [G]
    rw [lintegral_indicator measurableSet_ball]
    exact hbound n
  set c := min 1 (log b⁻¹)
  have hc : 0 < c := lt_min one_pos (log_pos ((one_lt_inv₀ hb0).2 hb1))
  have hle : ENNReal.ofReal c * ∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ w ≤ K := by
    refine le_trans ?_ hfin
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hκ] with w hw
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hw, ZB.lintegral_zeroMeasure,
      ZB.lintegral_zeroMeasure]
    refine mul_le_mul_right (tsum_le_tsum fun x ↦ mul_le_mul_right ?_ _) _
    have hx1 : ‖(x : ℂ)‖ < 1 := by simpa [ZB.disc] using x.property
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (min_mul_one_sub_le_log (norm_nonneg _) hb0 hb1 hx1)
  have hK : K < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  by_contra htop
  rw [not_lt_top_iff] at htop
  rw [htop, ENNReal.mul_top (by simpa using hc)] at hle
  exact absurd (hle.trans_lt hK) (lt_irrefl _)

end COC.Blaschke

namespace COC

open Blaschke

variable {Θ : ZB.ClosedPositiveCurrent} {κ₁ κ₂ : Kernel ℂ ℂ}

/-- **Lemma 2** (p. 332), the Blaschke condition: with `δ` the distance to the boundary of the
bidisc, `∫ δ |θ| < ∞`, in terms of the slices of the current `θ = i∂∂̄ log |h|`: `κ₁ z₂` and `κ₂ z₁`
are the slices `θ₁₁(·, z₂)` and `θ₂₂(z₁, ·)`; `θ` and its slices exist for every such `h`
(`ZB.isSolution_logCurrent`, `ZB.exists_isSlicing`). The third conclusion is
`∫ δ (θ₁₁ + θ₂₂) < ∞`, which is comparable to the integral of the paper, since `2 |θ₁₂| ≤ θ₁₁ + θ₂₂`
by positivity (the comparison is not formalized); the first two, `∫ (1 - |ζ_j|) θ_jj < ∞`, are
stronger. -/
theorem lemma2_blaschke {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂)
    (hΘ : ZB.IsSolution Θ fun z ↦ Real.log ‖h z‖) (hκ : ZB.IsSlicing Θ κ₁ κ₂) :
    (∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ₁ w) < ⊤ ∧
      (∫⁻ w in ZB.disc, ∫⁻ ζ, ENNReal.ofReal (1 - ‖ζ‖) ∂κ₂ w) < ⊤ ∧
        Currents.blaschkeMass κ₁ κ₂ < ⊤ := by
  have h0 := exists_ne_zero_of_avoidsTori hη hE
  have hh' : DifferentiableOn ℂ h ZB.bidisc := Currents.ball_eq_bidisc ▸ hh
  obtain ⟨s1, s2⟩ := ZB.ae_slice_eq hh' h0 hΘ hκ
  have h2 := lintegral_slices_lt_top hh hη hE κ₂ s2
  have h1 := lintegral_slices_lt_top (differentiableOn_comp_swap_ball hh) hη.swap hE.swap
    κ₁ s1
  refine ⟨h1, h2, ENNReal.add_lt_top.2 ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_lt (lintegral_mono fun w ↦ lintegral_mono fun ζ ↦ ?_) h1
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · refine lt_of_le_of_lt (lintegral_mono fun w ↦ lintegral_mono fun ζ ↦ ?_) h2
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

end COC
