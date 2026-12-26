/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Polar
public import CharpentierOrtegaCerda.Lemma2
public import CharpentierOrtegaCerda.Blaschke.Jensen

/-!
# The integral of `S - log |h|` over a torus

The integral of `S - log |h|` over the torus `T_t × T_ρ`, where `S` is an upper bound of `log |h|`,
and its lower and upper bounds, for the Blaschke condition of Lemma 2 (p. 332). The code comes from
the formalization of the thesis of J. Ortega-Cerdà (`VENDORED.md`).
-/

open MeasureTheory Metric Set Filter Real
open scoped ENNReal Topology

public noncomputable section

namespace COC.Blaschke

/-- `log |g|` is integrable on the circles of radius `ρ < 1`. -/
theorem circleIntegrable_log_norm_disc {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) : CircleIntegrable (fun w ↦ log ‖g w‖) 0 ρ := by
  refine MeromorphicOn.circleIntegrable_log_norm
    ((hg.analyticOnNhd isOpen_ball).mono fun z hz ↦ ?_).meromorphicOn
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hρ] at hz
  simpa using hz.trans_lt hρ1

/-- The integral on the circle of radius `ρ` of `S - log |g|`. -/
theorem lintegral_circle_sub_log {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {ρ S : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hS : ∀ z ∈ sphere (0 : ℂ) ρ, log ‖g z‖ ≤ S) :
    ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (S - log ‖g (circleMap 0 ρ θ)‖) =
      ENNReal.ofReal (2 * π * (S - circleAverage (fun w ↦ log ‖g w‖) 0 ρ)) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hint := circleIntegrable_log_norm_disc hg hρ hρ1
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le h2π] at hint
  have hc : IntegrableOn (fun _ : ℝ ↦ S) (Ioc 0 (2 * π)) := integrableOn_const measure_Ioc_lt_top.ne
  have hsub : IntegrableOn (fun θ ↦ S - log ‖g (circleMap 0 ρ θ)‖) (Ioc 0 (2 * π)) := hc.sub hint
  rw [← ofReal_integral_eq_lintegral_ofReal hsub (Eventually.of_forall fun θ ↦ ?_)]
  · congr 1
    rw [integral_sub hc hint, circleAverage_def, intervalIntegral.integral_of_le h2π,
      setIntegral_const, Real.volume_real_Ioc_of_le h2π, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp
  · have hm : circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := circleMap_mem_sphere _ hρ θ
    exact sub_nonneg.2 (hS _ hm)

/-- The slice `h(w, ·)`, for `w` in the disc. -/
theorem differentiableOn_slice {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {w : ℂ}
    (hw : ‖w‖ < 1) : DifferentiableOn ℂ (fun s ↦ h (w, s)) (ball 0 1) :=
  hh.comp ((differentiableOn_const w).prodMk differentiableOn_id) fun s hs ↦ by
    simp only [mem_ball_zero_iff, Prod.norm_mk] at hs ⊢; exact max_lt hw hs

/-- The slice `h(·, s)`, for `s` in the disc. -/
theorem differentiableOn_slice' {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {s : ℂ}
    (hs : ‖s‖ < 1) : DifferentiableOn ℂ (fun w ↦ h (w, s)) (ball 0 1) :=
  hh.comp (differentiableOn_id.prodMk (differentiableOn_const s)) fun w hw ↦ by
    simp only [mem_ball_zero_iff, Prod.norm_mk] at hw ⊢; exact max_lt hw hs

/-- The integral over the torus `T_t × T_ρ` of `S - log |h|`, without normalization. -/
@[expose] def torusDeficit (h : ℂ × ℂ → ℂ) (S t ρ : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ φ in Ioc 0 (2 * π),
    ENNReal.ofReal (S - log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖)

section

variable {h : ℂ × ℂ → ℂ} {S t ρ : ℝ}

private theorem mem_ball_torus (ht : 0 ≤ t) (ht1 : t < 1) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (θ φ : ℝ) :
    (circleMap 0 t θ, circleMap 0 ρ φ) ∈ ball (0 : ℂ × ℂ) 1 := by
  rw [mem_ball_zero_iff, Prod.norm_mk, norm_circleMap_zero, norm_circleMap_zero, abs_of_nonneg ht,
    abs_of_nonneg hρ]
  exact max_lt ht1 hρ1

/-- The order of integration in `torusDeficit`. -/
theorem torusDeficit_swap (hh : DifferentiableOn ℂ h (ball 0 1)) (ht : 0 ≤ t) (ht1 : t < 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) : torusDeficit h S t ρ =
      ∫⁻ φ in Ioc 0 (2 * π), ∫⁻ θ in Ioc 0 (2 * π),
        ENNReal.ofReal (S - log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖) := by
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  have hc : Continuous fun p : ℝ × ℝ ↦ h (circleMap 0 t p.1, circleMap 0 ρ p.2) :=
    hh.continuousOn.comp_continuous
      (((continuous_circleMap 0 t).comp continuous_fst).prodMk
        ((continuous_circleMap 0 ρ).comp continuous_snd))
      fun p ↦ mem_ball_torus ht ht1 hρ hρ1 _ _
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.sub (Real.measurable_log.comp hc.norm.measurable))

/-- On a torus without zeros, `torusDeficit` is given by the torus mean of `log |h|`. -/
theorem torusDeficit_eq (hh : DifferentiableOn ℂ h (ball 0 1)) (ht : 0 ≤ t) (ht1 : t < 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hne : ∀ z ∈ torus t ρ, h z ≠ 0)
    (hS : ∀ z ∈ torus t ρ, log ‖h z‖ ≤ S) :
    torusDeficit h S t ρ = ENNReal.ofReal
      (4 * π ^ 2 * (S - torusAverage (fun z ↦ log ‖h z‖) t ρ)) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hmem : ∀ θ φ, (circleMap 0 t θ, circleMap 0 ρ φ) ∈ torus t ρ := fun θ φ ↦
    ⟨by simp [abs_of_nonneg ht], by simp [abs_of_nonneg hρ]⟩
  have hc : Continuous fun p : ℝ × ℝ ↦ log ‖h (circleMap 0 t p.1, circleMap 0 ρ p.2)‖ := by
    refine (hh.continuousOn.comp_continuous
      (((continuous_circleMap 0 t).comp continuous_fst).prodMk
        ((continuous_circleMap 0 ρ).comp continuous_snd))
      fun p ↦ mem_ball_torus ht ht1 hρ hρ1 _ _).norm.log fun p ↦ ?_
    exact norm_ne_zero_iff.2 (hne _ (hmem _ _))
  set A : ℝ → ℝ := fun θ ↦
    circleAverage (fun s ↦ log ‖h (circleMap 0 t θ, s)‖) 0 ρ
  have hin : ∀ θ, ∫⁻ φ in Ioc 0 (2 * π),
      ENNReal.ofReal (S - log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖) =
        ENNReal.ofReal (2 * π * (S - A θ)) := by
    intro θ
    have hw : ‖circleMap 0 t θ‖ < 1 := by simpa [abs_of_nonneg ht] using ht1
    refine lintegral_circle_sub_log (differentiableOn_slice hh hw) hρ hρ1 fun s hs ↦ hS _ ?_
    exact ⟨by simp [abs_of_nonneg ht], by simpa using hs⟩
  have hAc : Continuous A := by
    have h1 : Continuous fun θ ↦
        ∫ φ in (0 : ℝ)..2 * π, log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun θ φ ↦ log ‖h (circleMap 0 t θ, circleMap 0 ρ φ)‖) hc 0 (2 * π)
    exact h1.const_smul (2 * π)⁻¹
  have hAS : ∀ θ, A θ ≤ S := by
    intro θ
    have hw : ‖circleMap 0 t θ‖ < 1 := by simpa [abs_of_nonneg ht] using ht1
    have hci : CircleIntegrable (fun s ↦ log ‖h (circleMap 0 t θ, s)‖) 0 ρ :=
      circleIntegrable_log_norm_slice hh hw hρ hρ1
    refine circleAverage_mono_on_of_le_circle hci fun s hs ↦ hS _ ?_
    exact ⟨by simp [abs_of_nonneg ht], by simpa [abs_of_nonneg hρ] using hs⟩
  unfold torusDeficit
  simp_rw [hin]
  have hint : IntegrableOn (fun θ ↦ 2 * π * (S - A θ)) (Ioc 0 (2 * π)) :=
    (continuous_const.mul (continuous_const.sub hAc)).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun θ ↦ mul_nonneg h2π (sub_nonneg.2 (hAS θ)))]
  congr 1
  have hAi : IntegrableOn A (Ioc 0 (2 * π)) := hAc.integrableOn_Ioc
  have hav : torusAverage (fun z ↦ log ‖h z‖) t ρ =
      (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), A θ := by
    rw [← intervalIntegral.integral_of_le h2π]
    rfl
  have hcS : IntegrableOn (fun _ : ℝ ↦ S) (Ioc 0 (2 * π)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  rw [hav, integral_const_mul, integral_sub hcS hAi, setIntegral_const,
    Real.volume_real_Ioc_of_le h2π, sub_zero, smul_eq_mul]
  field_simp
  ring

end

/-- `∫_0^R t dt = R² / 2`, as a Lebesgue integral. -/
theorem lintegral_Ioo_id {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ t in Ioo 0 R, ENNReal.ofReal t = ENNReal.ofReal (R ^ 2 / 2) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t) (Ioc 0 R) :=
    (continuous_id' : Continuous fun t : ℝ ↦ t).integrableOn_Ioc
  have h2 := ofReal_integral_eq_lintegral_ofReal h1
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ht.1.le)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← h2, ← intervalIntegral.integral_of_le hR]
  simp

/-- The lower bound of `torusDeficit` on the circle of radius `r` in the second variable. -/
theorem le_torusDeficit {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {R r S C : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hneR : ∀ z ∈ torus R r, h z ≠ 0)
    (hC : torusAverage (fun z ↦ log ‖h z‖) R r ≤ C)
    (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R → ‖z.2‖ ≤ r → log ‖h z‖ ≤ S) {t : ℝ} (ht0 : 0 < t)
    (htR : t ≤ R) : ENNReal.ofReal (4 * π ^ 2 * (S - C)) ≤ torusDeficit h S t r := by
  have ht1 : t < 1 := htR.trans_lt hR1
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h4 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  have h2 : torusDeficit h S R r ≤ torusDeficit h S t r := by
    rw [torusDeficit_swap hh hR hR1 hr0 hr1, torusDeficit_swap hh ht0.le ht1 hr0 hr1]
    refine lintegral_mono fun φ ↦ ?_
    have hs : ‖circleMap 0 r φ‖ < 1 := by simpa [abs_of_nonneg hr0] using hr1
    have hg := differentiableOn_slice' hh hs
    have hb' : ∀ x : ℝ, 0 ≤ x → x ≤ R → ∀ z ∈ sphere (0 : ℂ) x,
        log ‖h (z, circleMap 0 r φ)‖ ≤ S := fun x _ hx z hz ↦
      hS (z, circleMap 0 r φ) (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le.trans hx)
        (by simp [abs_of_nonneg hr0])
    rw [lintegral_circle_sub_log hg hR hR1 (hb' R hR le_rfl),
      lintegral_circle_sub_log hg ht0.le ht1 (hb' t ht0.le htR)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _)
      h2π.le)
    exact circleAverage_log_norm_mono isOpen_ball hg ht0 htR
      (closedBall_subset_ball hR1)
  refine le_trans ?_ h2
  rw [torusDeficit_eq hh hR hR1 hr0 hr1 hneR fun z hz ↦ hS z hz.1.le hz.2.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_sub_left hC _) h4)

/-- The upper bound of `torusDeficit` on the circle of radius `b` in the second variable. -/
theorem mul_torusDeficit_le {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a b S : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) {M : ℕ}
    (hne : ∀ z ∈ torus a b, h z ≠ 0)
    (hM : ∀ z ∈ torus a b, zeroCount (fun w ↦ h (w, z.2)) a = M)
    (hFS : torusAverage (fun z ↦ log ‖h z‖) a b ≤ S) {t : ℝ}
    (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ max t a → ‖z.2‖ ≤ b → log ‖h z‖ ≤ S) (ht0 : 0 < t)
    (ht1 : t < 1) : ENNReal.ofReal t * torusDeficit h S t b ≤
      ENNReal.ofReal (4 * π ^ 2) * (ENNReal.ofReal
          (S - torusAverage (fun z ↦ log ‖h z‖) a b) * ENNReal.ofReal t +
        ENNReal.ofReal M) := by
  set Fab := torusAverage (fun z ↦ log ‖h z‖) a b
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have h4 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  set L := max (log (a / t)) 0 with hLdef
  have hL : 0 ≤ L := le_max_right _ _
  have htL : t * L ≤ 1 := by
    rcases le_or_gt (log (a / t)) 0 with h0 | h0
    · rw [hLdef, max_eq_right h0, mul_zero]; exact zero_le_one
    rw [hLdef, max_eq_left h0.le]
    have h2 := log_le_sub_one_of_pos (div_pos ha ht0)
    have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ ht0.ne'] at h3
    linarith [ht0]
  have h2 : torusDeficit h S t b ≤
      torusDeficit h S a b + ENNReal.ofReal (4 * π ^ 2 * (M * L)) := by
    have hconst : ENNReal.ofReal (4 * π ^ 2 * (M * L)) =
        ∫⁻ _ in Ioc 0 (2 * π), ENNReal.ofReal (2 * π * (M * L)) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [torusDeficit_swap hh ht0.le ht1 hb.le hb1, torusDeficit_swap hh ha.le ha1 hb.le hb1,
      hconst, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun φ ↦ ?_
    have hs : ‖circleMap 0 b φ‖ < 1 := by simpa [abs_of_nonneg hb.le] using hb1
    have hg := differentiableOn_slice' hh hs
    have hb' : ∀ x : ℝ, 0 ≤ x → x ≤ max t a → ∀ z ∈ sphere (0 : ℂ) x,
        log ‖h (z, circleMap 0 b φ)‖ ≤ S := fun x _ hx z hz ↦
      hS (z, circleMap 0 b φ) (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le.trans hx)
        (by simp [abs_of_nonneg hb.le])
    rw [lintegral_circle_sub_log hg ht0.le ht1 (hb' t ht0.le (le_max_left t a)),
      lintegral_circle_sub_log hg ha.le ha1 (hb' a ha.le (le_max_right t a)),
      ← ENNReal.ofReal_add _ (by positivity)]
    swap
    · refine mul_nonneg h2π.le (sub_nonneg.2 (circleAverage_mono_on_of_le_circle
        (circleIntegrable_log_norm_disc hg ha.le ha1) fun z hz ↦
          hb' a ha.le (le_max_right t a) z ?_))
      rwa [abs_of_pos ha] at hz
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h2π.le
    have htor : ((a : ℂ), circleMap 0 b φ) ∈ torus a b :=
      ⟨by simp [abs_of_pos ha], by simp [abs_of_pos hb]⟩
    have hmean : circleAverage (fun z ↦ log ‖h (z, circleMap 0 b φ)‖) 0 a - M * L ≤
        circleAverage (fun z ↦ log ‖h (z, circleMap 0 b φ)‖) 0 t := by
      rcases le_or_gt t a with hta | hta
      · have hga := hg.analyticOnNhd isOpen_ball
        have hfin : ∀ x ∈ ZB.disc, analyticOrderAt (fun z ↦ h (z, circleMap 0 b φ)) x ≠ ⊤ :=
          ZB.order_ne_top hga (a := (a : ℂ)) (by simpa [ZB.disc, abs_of_pos ha] using ha1)
            (hne _ htor)
        have h3 := circleAverage_log_norm_ge hga hfin ht0 hta ha1
        rw [hM _ htor] at h3
        have h4 : (M : ℝ) * log (a / t) ≤ M * L :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
        linarith
      · have h3 := circleAverage_log_norm_mono isOpen_ball hg ha hta.le
          (closedBall_subset_ball ht1)
        have h4 : (0 : ℝ) ≤ M * L := mul_nonneg (Nat.cast_nonneg _) hL
        linarith
    linarith
  rw [torusDeficit_eq hh ha.le ha1 hb.le hb1 hne
      (fun z hz ↦ hS z (hz.1.le.trans (le_max_right _ _)) hz.2.le),
    ← ENNReal.ofReal_add (mul_nonneg h4 (sub_nonneg.2 hFS)) (by positivity)] at h2
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (sub_nonneg.2 hFS),
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hFS) ht0.le) (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul h4]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (M : ℝ) * (t * L) ≤ M := by
    simpa using mul_le_mul_of_nonneg_left htL (Nat.cast_nonneg (α := ℝ) M)
  have h6 := mul_le_mul_of_nonneg_left h5 h4
  linear_combination h6

end COC.Blaschke
