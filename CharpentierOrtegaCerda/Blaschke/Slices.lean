/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Blaschke.Deficit

/-!
# The estimate of the slices on a torus without zeros

Jensen's formula in one variable on the slices `h(w, ·)`, integrated in `w`, between a fixed torus
of the curve and a torus near the distinguished boundary. This gives the Blaschke condition of
Lemma 2 (p. 332). The code comes from the formalization of the thesis of J. Ortega-Cerdà
(`VENDORED.md`).
-/

open MeasureTheory Metric Set Filter ProbabilityTheory Real
open scoped ENNReal Topology

public noncomputable section

namespace COC.Blaschke

/-- The mean over the circle of radius `ρ` of `S - log |H (w, ·)|`, as a function of `w`. -/
private def sliceDefect (H : ℂ × ℂ → ℂ) (S ρ : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * π)⁻¹ *
    ∫⁻ φ in Ioc 0 (2 * π), ENNReal.ofReal (S - log ‖H (w, circleMap 0 ρ φ)‖)

/-- The mean defect of the slices is measurable. -/
private theorem measurable_sliceDefect {H : ℂ × ℂ → ℂ} (hHm : Measurable H) (S ρ : ℝ) :
    Measurable (sliceDefect H S ρ) := by
  refine Measurable.const_mul (Measurable.lintegral_prod_right ?_) _
  have h1 : Measurable fun p : ℂ × ℝ ↦ H (p.1, circleMap 0 ρ p.2) :=
    hHm.comp (measurable_fst.prodMk ((continuous_circleMap 0 ρ).measurable.comp measurable_snd))
  exact ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_log.comp h1.norm))

/-- The integral over a disc of the mean defect of the slices, in polar coordinates. -/
private theorem lintegral_sliceDefect_eq_torusDeficit {h H : ℂ × ℂ → ℂ} (hHm : Measurable H)
    (hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s)) {S R ρ : ℝ} (hR1 : R < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S ρ w = ENNReal.ofReal (2 * π)⁻¹ *
      ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * torusDeficit h S t ρ := by
  rw [AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap 0 R (measurable_sliceDefect hHm S ρ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht1 : t < 1 := ht.2.trans hR1
  have h1 : ∫⁻ θ in Ioc 0 (2 * π), sliceDefect H S ρ (circleMap 0 t θ) =
      ENNReal.ofReal (2 * π)⁻¹ * torusDeficit h S t ρ := by
    unfold torusDeficit
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ ↦ ?_
    have hw : ‖circleMap 0 t θ‖ < 1 := by simpa [abs_of_nonneg ht.1.le] using ht1
    simp only [sliceDefect]
    congr 1
    refine lintegral_congr fun φ ↦ ?_
    rw [hH _ _ hw (by simpa [abs_of_nonneg hρ0] using hρ1)]
  rw [h1, mul_left_comm]

/-- The lower bound of the integral of the mean defect on the circle of radius `r`. -/
private theorem le_lintegral_sliceDefect {h H : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hHm : Measurable H)
    (hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s)) {R r S C : ℝ} (hR : 0 ≤ R)
    (hR1 : R < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hneR : ∀ z ∈ torus R r, h z ≠ 0)
    (hC : torusAverage (fun z ↦ log ‖h z‖) R r ≤ C)
    (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R → ‖z.2‖ ≤ r → log ‖h z‖ ≤ S) :
    ENNReal.ofReal (π * R ^ 2 * (S - C)) ≤ ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S r w := by
  have h1 : ∀ t ∈ Ioo 0 R, ENNReal.ofReal (4 * π ^ 2 * (S - C)) ≤ torusDeficit h S t r :=
    fun t ht ↦ le_torusDeficit hh hR hR1 hr0 hr1 hneR hC hS ht.1 ht.2.le
  have h3 : ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * ENNReal.ofReal (4 * π ^ 2 * (S - C)) ≤
      ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * torusDeficit h S t r :=
    setLIntegral_mono' measurableSet_Ioo fun t ht ↦ mul_le_mul_right (h1 t ht) _
  rw [lintegral_sliceDefect_eq_torusDeficit hHm hH hR1 hr0 hr1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h3 _)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_id hR,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The upper bound of the integral of the mean defect on the circle of radius `b`. -/
private theorem lintegral_sliceDefect_le {h H : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hHm : Measurable H)
    (hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s)) {a b S C R : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) {M : ℕ}
    (hne : ∀ z ∈ torus a b, h z ≠ 0)
    (hM : ∀ z ∈ torus a b, zeroCount (fun w ↦ h (w, z.2)) a = M)
    (hCab : torusAverage (fun z ↦ log ‖h z‖) a b ≤ C) (hCS : C ≤ S) (hR : 0 ≤ R)
    (hR1 : R < 1) (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ max R a → ‖z.2‖ ≤ b → log ‖h z‖ ≤ S) :
    ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S b w ≤
      ENNReal.ofReal (π * R ^ 2 * (S - C)) + ENNReal.ofReal
        (π * (C - torusAverage (fun z ↦ log ‖h z‖) a b) + 2 * π * M) := by
  set Fab := torusAverage (fun z ↦ log ‖h z‖) a b
  have h4 : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  have hFS : Fab ≤ S := hCab.trans hCS
  have h1 : ∀ t ∈ Ioo 0 R, ENNReal.ofReal t * torusDeficit h S t b ≤
      ENNReal.ofReal (4 * π ^ 2) * (ENNReal.ofReal (S - Fab) * ENNReal.ofReal t +
        ENNReal.ofReal M) := fun t ht ↦
    mul_torusDeficit_le hh ha ha1 hb hb1 hne hM hFS
      (fun z h1 h2 ↦ hS z (h1.trans (max_le_max ht.2.le le_rfl)) h2)
      ht.1 (ht.2.trans hR1)
  have h2 : ∫⁻ t in Ioo 0 R, ENNReal.ofReal t * torusDeficit h S t b ≤
      ENNReal.ofReal (4 * π ^ 2) * ENNReal.ofReal ((S - Fab) * (R ^ 2 / 2) + M * R) := by
    refine (setLIntegral_mono' measurableSet_Ioo h1).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_id hR, setLIntegral_const,
      Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (sub_nonneg.2 hFS),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add
        (mul_nonneg (sub_nonneg.2 hFS) (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) hR)]
  rw [lintegral_sliceDefect_eq_torusDeficit hHm hH hR1 hb.le hb1]
  refine (mul_le_mul_right h2 _).trans ?_
  rw [← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have h3 : (2 * π)⁻¹ * (4 * π ^ 2 * ((S - Fab) * (R ^ 2 / 2) + M * R)) =
      π * R ^ 2 * (S - C) + (π * (C - Fab) * R ^ 2 + 2 * π * M * R) := by
    field_simp
    ring
  rw [h3]
  have h5 : π * (C - Fab) * R ^ 2 ≤ π * (C - Fab) :=
    mul_le_of_le_one_right (mul_nonneg pi_pos.le (sub_nonneg.2 hCab))
      (pow_le_one₀ hR hR1.le)
  have h6 : 2 * π * M * R ≤ 2 * π * M := mul_le_of_le_one_right (by positivity) hR1.le
  linarith

/-- Jensen's formula on the slices, integrated over a disc: the mass of the slices between the
radii `b` and `r` is `π / 2` times the difference of the mean defects. -/
private theorem lintegral_log_add_sliceDefect {h H : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hHm : Measurable H)
    (hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s)) {κ : Kernel ℂ ℂ}
    (hκ : ∀ᵐ w ∂volume.restrict ZB.disc, κ w = ZB.zeroMeasure fun s ↦ h (w, s))
    {a b r R S : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hne : ∀ z ∈ torus a b, h z ≠ 0) (hbr : b ≤ r) (hr1 : r < 1) (hR1 : R < 1)
    (hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R → ‖z.2‖ ≤ r → log ‖h z‖ ≤ S) :
    (∫⁻ w in ball (0 : ℂ) R, ∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ b)) ∂κ w) +
      ENNReal.ofReal (π / 2) * (∫⁻ w in ball (0 : ℂ) R, sliceDefect H S r w) =
        ENNReal.ofReal (π / 2) * ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S b w := by
  have hr : 0 < r := hb.trans_le hbr
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hr0 := hr.le
  have hfeq : ∀ ρ, 0 ≤ ρ → ρ ≤ r → ∀ w : ℂ, ‖w‖ ≤ R → sliceDefect H S ρ w =
      ENNReal.ofReal (S - circleAverage (fun s ↦ log ‖h (w, s)‖) 0 ρ) := by
    intro ρ hρ0 hρ w hw
    have hρ1 := hρ.trans_lt hr1
    have hw1 := hw.trans_lt hR1
    have h1 : ∀ φ, H (w, circleMap 0 ρ φ) = h (w, circleMap 0 ρ φ) := fun φ ↦
      hH _ _ hw1 (by simpa [abs_of_nonneg hρ0] using hρ1)
    have h2 := lintegral_circle_sub_log (differentiableOn_slice hh hw1) hρ0 hρ1 (S := S)
      fun s hs ↦ hS (w, s) hw (by rw [mem_sphere_zero_iff_norm] at hs; exact hs.le.trans hρ)
    simp only [sliceDefect, h1]
    rw [h2, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ h2π.ne']
  have hbn : ∀ᵐ w ∂volume.restrict ZB.disc, h (w, b) ≠ 0 := by
    have hg := differentiableOn_slice' hh (s := (b : ℂ)) (by simpa [abs_of_pos hb] using hb1)
    exact ZB.ae_disc_ne_zero (hg.analyticOnNhd isOpen_ball) (a := (a : ℂ))
      (by simpa [ZB.disc, abs_of_pos ha] using ha1)
      (hne _ ⟨by simp [abs_of_pos ha], by simp [abs_of_pos hb]⟩)
  have hsubR : ball (0 : ℂ) R ⊆ ZB.disc := ball_subset_ball hR1.le
  have hjensen : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) R),
      (∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ b)) ∂κ w) +
          ENNReal.ofReal (π / 2) * sliceDefect H S r w
        = ENNReal.ofReal (π / 2) * sliceDefect H S b w := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubR hκ,
      ae_restrict_of_ae_restrict_of_subset hsubR hbn, ae_restrict_mem measurableSet_ball]
      with w hw hwb hwR
    have hwm : ‖w‖ ≤ R := (mem_ball_zero_iff.1 hwR).le
    have hw1 := hwm.trans_lt hR1
    have hg := differentiableOn_slice hh hw1
    have hga := hg.analyticOnNhd isOpen_ball
    have hfin : ∀ x ∈ ZB.disc, analyticOrderAt (fun s ↦ h (w, s)) x ≠ ⊤ :=
      ZB.order_ne_top hga (a := (b : ℂ)) (by simpa [ZB.disc, abs_of_pos hb] using hb1) hwb
    have hmono := circleAverage_log_norm_mono isOpen_ball hg hb hbr
      (closedBall_subset_ball hr1)
    have hle : circleAverage (fun s ↦ log ‖h (w, s)‖) 0 r ≤ S := by
      refine circleAverage_mono_on_of_le_circle
        (circleIntegrable_log_norm_slice hh hw1 hr0 hr1) fun s hs ↦ hS (w, s) hwm ?_
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hs
      exact hs.le
    rw [hw, lintegral_zeroMeasure_log hga hfin hb hbr hr1, hfeq r hr0 le_rfl w hwm,
      hfeq b hb.le hbr w hwm, ← mul_add,
      ← ENNReal.ofReal_add (sub_nonneg.2 hmono) (sub_nonneg.2 hle)]
    congr 2
    ring
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ ((measurable_sliceDefect hHm S r).const_mul _)]
  exact lintegral_congr_ae hjensen

/-- The estimate of the slices on a torus `T_R × T_r` without zeros, uniform in `R` and `r`. -/
theorem lintegral_slices_le {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {κ : Kernel ℂ ℂ}
    (hκ : ∀ᵐ w ∂volume.restrict ZB.disc, κ w = ZB.zeroMeasure fun s ↦ h (w, s))
    {a b C : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) {M : ℕ}
    (hne : ∀ z ∈ torus a b, h z ≠ 0)
    (hM : ∀ z ∈ torus a b, zeroCount (fun w ↦ h (w, z.2)) a = M)
    (hCab : torusAverage (fun z ↦ log ‖h z‖) a b ≤ C)
    {R r : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (hbr : b ≤ r) (hr1 : r < 1)
    (hneR : ∀ z ∈ torus R r, h z ≠ 0)
    (hC : torusAverage (fun z ↦ log ‖h z‖) R r ≤ C) :
    ∫⁻ w in ball (0 : ℂ) R, ∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ b)) ∂κ w ≤
      ENNReal.ofReal (π / 2) * ENNReal.ofReal
        (π * (C - torusAverage (fun z ↦ log ‖h z‖) a b) + 2 * π * M) := by
  classical
  set Fab := torusAverage (fun z ↦ log ‖h z‖) a b
  have hr : 0 < r := hb.trans_le hbr
  -- an upper bound of `log |h|`
  set ρm := max (max R r) (max a b)
  have hρm : ρm < 1 := max_lt (max_lt hR1 hr1) (max_lt ha1 hb1)
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ × ℂ) ρm).exists_bound_of_continuousOn
    (hh.continuousOn.mono (closedBall_subset_ball hρm))
  set S := max (max K₀ C) 0
  have hCS : C ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hS : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρm → ‖z.2‖ ≤ ρm → log ‖h z‖ ≤ S := by
    intro z h1 h2
    have hz : z ∈ closedBall (0 : ℂ × ℂ) ρm := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le h1 h2
    exact (log_le_self (norm_nonneg _)).trans ((hK₀ z hz).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have haρ : a ≤ ρm := (le_max_left _ _).trans (le_max_right _ _)
  have hbρ : b ≤ ρm := (le_max_right _ _).trans (le_max_right _ _)
  have hRρ : R ≤ ρm := (le_max_left _ _).trans (le_max_left _ _)
  have hrρ : r ≤ ρm := (le_max_right _ _).trans (le_max_left _ _)
  -- the means of `S - log |h|` over the circles in the second variable
  set H : ℂ × ℂ → ℂ := (ball (0 : ℂ × ℂ) 1).piecewise h 0
  have hHm : Measurable H :=
    hh.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have hH : ∀ w s : ℂ, ‖w‖ < 1 → ‖s‖ < 1 → H (w, s) = h (w, s) := by
    intro w s hw hs
    refine piecewise_eq_of_mem _ _ _ ?_
    rw [mem_ball_zero_iff, Prod.norm_mk]; exact max_lt hw hs
  -- the circles of radii `r` and `b` in the second variable
  have hlow := le_lintegral_sliceDefect hh hHm hH hR hR1 hr.le hr1 hneR hC
    fun z h1 h2 ↦ hS z (h1.trans hRρ) (h2.trans hrρ)
  have hupp := lintegral_sliceDefect_le hh hHm hH ha ha1 hb hb1 hne hM hCab hCS hR hR1
    fun z h1 h2 ↦ hS z (h1.trans (max_le hRρ haρ)) (h2.trans hbρ)
  -- Jensen's formula on each slice
  have hsum := lintegral_log_add_sliceDefect hh hHm hH hκ ha ha1 hb hb1 hne hbr hr1 hR1
    fun z h1 h2 ↦ hS z (h1.trans hRρ) (h2.trans hrρ)
  refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (π / 2) *
    ENNReal.ofReal (π * R ^ 2 * (S - C)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).1 ?_
  calc _ ≤ (∫⁻ w in ball (0 : ℂ) R, ∫⁻ ζ, ENNReal.ofReal (log (r / max ‖ζ‖ b)) ∂κ w) +
        ENNReal.ofReal (π / 2) * (∫⁻ w in ball (0 : ℂ) R, sliceDefect H S r w) := by gcongr
    _ = ENNReal.ofReal (π / 2) * ∫⁻ w in ball (0 : ℂ) R, sliceDefect H S b w := hsum
    _ ≤ _ := by
      rw [add_comm (ENNReal.ofReal (π / 2) * _), ← mul_add]
      gcongr

end COC.Blaschke
