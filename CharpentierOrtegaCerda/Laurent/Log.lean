/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Laurent.Projection

/-!
# M04 (part 4) — Holomorphic logarithms on convex sets and on products of annuli

* `exists_int_of_exp_eq`: two continuous logarithms of the same function on a preconnected set
  differ by a constant in `2πiℤ`.
* `differentiableAt_of_continuousAt_of_exp`: a continuous logarithm of a holomorphic function is
  holomorphic.
* `exists_log_of_convex`: a zero-free holomorphic function on a convex open subset of a complex
  normed space has a holomorphic logarithm (Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp`
  on a contractible, hence simply connected, set).
* `eq_zero_of_exp_eq_zpow`: `w ↦ w ^ k` has a continuous logarithm on a circle only if `k = 0`.
* `exists_log_prod_annulus`: a zero-free holomorphic `H` on a product of annuli is
  `z₁ ^ m * z₂ ^ n * exp Φ` with `Φ` holomorphic (pull back by `exp × exp` to a product of strips,
  take a logarithm there, compute its periods, subtract `m w₁ + n w₂` and descend).

Blueprint `M04_Laurent.md`, §3.4.
-/

open Metric Set Filter Topology Complex
open scoped Real

namespace COC

/-- The multiples of `2πi` form a discrete subset of `ℂ`. -/
theorem isDiscrete_range_int_mul_two_pi_I :
    IsDiscrete (range (fun n : ℤ ↦ (n : ℂ) * (2 * π * I))) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro _ ⟨n, rfl⟩
  refine ⟨ball ((n : ℂ) * (2 * π * I)) π, isOpen_ball, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_ball, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨hy, m, rfl⟩
    have h : ‖(((m - n : ℤ) : ℂ)) * (2 * π * I)‖ < π := by
      rw [dist_eq_norm] at hy; push_cast; rwa [sub_mul]
    rw [norm_mul, Complex.norm_intCast] at h
    have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2] at h
    have h3 : |((m - n : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg ((m - n : ℤ) : ℝ)]
    have h4 : |m - n| < 1 := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    have := Int.abs_lt_one_iff.mp h4
    simp [show m = n by omega]
  · rintro rfl; exact ⟨by simp [Real.pi_pos], n, rfl⟩

/-- Two continuous logarithms of the same function on a preconnected set differ by a constant
integer multiple of `2πi`. -/
theorem exists_int_of_exp_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f g : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfg : ∀ x ∈ S, exp (f x) = exp (g x)) :
    ∃ n : ℤ, ∀ x ∈ S, f x = g x + n * (2 * π * I) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  have hmaps : MapsTo (fun x ↦ f x - g x) S (range (fun n : ℤ ↦ (n : ℂ) * (2 * π * I))) := by
    intro x hx
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (hfg x hx)
    exact ⟨n, by simp only; rw [hn]; ring⟩
  obtain ⟨n, hn⟩ := hmaps hx₀
  refine ⟨n, fun x hx ↦ ?_⟩
  have := hS.constant_of_mapsTo isDiscrete_range_int_mul_two_pi_I (hf.sub hg) hmaps hx hx₀
  simp only [Pi.sub_apply] at this hn
  linear_combination this - hn

/-- An integer multiple of `2πi` of norm `< 2π` is zero. -/
theorem int_eq_zero_of_norm_lt {n : ℤ} (h : ‖(n : ℂ) * (2 * π * I)‖ < 2 * π) : n = 0 := by
  rw [norm_mul, Complex.norm_intCast] at h
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2] at h
  have h3 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (n : ℝ)]
  have h4 : |n| < 1 := by rw [← Int.cast_abs] at h3; exact_mod_cast h3
  exact Int.abs_lt_one_iff.mp h4

/-- A continuous logarithm of a holomorphic function is holomorphic: if `Ψ` is continuous at `x`
and `exp ∘ Ψ` is complex differentiable at `x`, so is `Ψ`. -/
theorem differentiableAt_of_continuousAt_of_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ψ : E → ℂ} {x : E} (hc : ContinuousAt Ψ x)
    (hd : DifferentiableAt ℂ (fun y ↦ exp (Ψ y)) x) : DifferentiableAt ℂ Ψ x := by
  set c := Ψ x
  set L : E → ℂ := fun y ↦ c + log (exp (Ψ y) * exp (-c))
  have h1 : exp (Ψ x) * exp (-c) = 1 := by rw [← exp_add]; simp [c]
  have hslit : exp (Ψ x) * exp (-c) ∈ slitPlane := by rw [h1]; exact one_mem_slitPlane
  have hLexp : ∀ y, exp (L y) = exp (Ψ y) := by
    intro y
    simp only [L]
    rw [exp_add, exp_log (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)), mul_comm,
      mul_assoc, ← exp_add]
    simp
  have hLx : L x = c := by simp only [L]; rw [h1, log_one, add_zero]
  have hLd : DifferentiableAt ℂ L x :=
    (differentiableAt_const _).add ((hd.mul_const (exp (-c))).clog hslit)
  have hev : ∀ᶠ y in 𝓝 x, Ψ y = L y := by
    have hA : ∀ᶠ y in 𝓝 x, dist (Ψ y) c < π := hc.eventually (ball_mem_nhds _ Real.pi_pos)
    have hB : ∀ᶠ y in 𝓝 x, dist (L y) c < π := by
      have := hLd.continuousAt
      rw [ContinuousAt, hLx] at this
      exact this.eventually (ball_mem_nhds _ Real.pi_pos)
    filter_upwards [hA, hB] with y hy1 hy2
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (hLexp y).symm
    have : n = 0 := by
      apply int_eq_zero_of_norm_lt
      have : (n : ℂ) * (2 * π * I) = (Ψ y - c) - (L y - c) := by rw [hn]; ring
      rw [this]
      calc ‖(Ψ y - c) - (L y - c)‖ ≤ ‖Ψ y - c‖ + ‖L y - c‖ := norm_sub_le _ _
        _ < π + π := by rw [← dist_eq_norm, ← dist_eq_norm]; exact add_lt_add hy1 hy2
        _ = 2 * π := by ring
    rw [hn, this]; simp
  exact hLd.congr_of_eventuallyEq hev

/-- **Holomorphic logarithm on a convex open set.** -/
theorem exists_log_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hUo : IsOpen U) (hUc : Convex ℝ U) {K : E → ℂ} (hK : DifferentiableOn ℂ K U)
    (hK0 : ∀ x ∈ U, K x ≠ 0) :
    ∃ Ψ : E → ℂ, DifferentiableOn ℂ Ψ U ∧ ∀ x ∈ U, exp (Ψ x) = K x := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  have : ContractibleSpace U := hUc.contractibleSpace hne
  have hsc : IsSimplyConnected U := SimplyConnectedSpace.ofContractible U
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_continuousOn_eqOn_exp_comp hsc hUo hK.continuousOn
    (by rintro ⟨w, hw, h⟩; exact hK0 w hw h)
  refine ⟨Ψ, fun x hx ↦ ?_, fun x hx ↦ hΨ hx⟩
  have hd : DifferentiableAt ℂ (fun y ↦ exp (Ψ y)) x := by
    refine ((hK.differentiableAt (hUo.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hx] with y hy using hΨ hy
  exact (differentiableAt_of_continuousAt_of_exp
    (hΨc.continuousAt (hUo.mem_nhds hx)) hd).differentiableWithinAt

/-- `w ↦ w ^ k` has a continuous logarithm on the circle `|w| = ρ` only if `k = 0`. -/
theorem eq_zero_of_exp_eq_zpow {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {k : ℤ}
    (hg : ContinuousOn g (sphere 0 ρ)) (h : ∀ w ∈ sphere (0 : ℂ) ρ, exp (g w) = w ^ k) :
    k = 0 := by
  sorry

/-- The product of vertical strips `{a < Re w₁ < b} × {a < Re w₂ < b}`; `exp × exp` maps it onto
the product of annuli `{e^a < |z_i| < e^b}`. -/
def stripProd (a b : ℝ) : Set (ℂ × ℂ) :=
  {w | a < w.1.re ∧ w.1.re < b ∧ a < w.2.re ∧ w.2.re < b}

theorem isOpen_stripProd (a b : ℝ) : IsOpen (stripProd a b) := by
  sorry

theorem convex_stripProd (a b : ℝ) : Convex ℝ (stripProd a b) := by
  sorry

/-- The periods of a continuous logarithm on the product of strips are constant. -/
theorem exists_periods {Ψ : ℂ × ℂ → ℂ} {a b : ℝ} (hΨ : ContinuousOn Ψ (stripProd a b))
    (h₁ : ∀ w ∈ stripProd a b, exp (Ψ (w.1 + 2 * π * I, w.2)) = exp (Ψ w))
    (h₂ : ∀ w ∈ stripProd a b, exp (Ψ (w.1, w.2 + 2 * π * I)) = exp (Ψ w)) :
    ∃ m n : ℤ, ∀ w ∈ stripProd a b, Ψ (w.1 + 2 * π * I, w.2) = Ψ w + m * (2 * π * I) ∧
      Ψ (w.1, w.2 + 2 * π * I) = Ψ w + n * (2 * π * I) := by
  sorry

/-- **Descent.**  A holomorphic function on the product of strips which is `2πi`-periodic in each
variable is `Φ ∘ (exp × exp)`, with `Φ(z) = Ψ(log z₁, log z₂)` holomorphic on the product of
annuli. -/
theorem differentiableOn_comp_log_of_periodic {Ψ : ℂ × ℂ → ℂ} {a b : ℝ}
    (hΨ : DifferentiableOn ℂ Ψ (stripProd a b))
    (h₁ : ∀ w ∈ stripProd a b, Ψ (w.1 + 2 * π * I, w.2) = Ψ w)
    (h₂ : ∀ w ∈ stripProd a b, Ψ (w.1, w.2 + 2 * π * I) = Ψ w) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ Ψ (log z.1, log z.2))
      (annulus (Real.exp a) (Real.exp b) ×ˢ annulus (Real.exp a) (Real.exp b)) := by
  sorry

/-- **Logarithm on a product of annuli.**  A zero-free holomorphic function on
`{r₁ < |z₁| < r₂} × {r₁ < |z₂| < r₂}` (`0 < r₁`) is `z₁ ^ m * z₂ ^ n * exp Φ` with `m, n ∈ ℤ` and
`Φ` holomorphic. -/
theorem exists_log_prod_annulus {H : ℂ × ℂ → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hH : DifferentiableOn ℂ H (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    (hne : ∀ z ∈ annulus r₁ r₂ ×ˢ annulus r₁ r₂, H z ≠ 0) :
    ∃ m n : ℤ, ∃ Φ : ℂ × ℂ → ℂ, DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂) ∧
      ∀ z ∈ annulus r₁ r₂ ×ˢ annulus r₁ r₂, H z = z.1 ^ m * z.2 ^ n * exp (Φ z) := by
  sorry

end COC
