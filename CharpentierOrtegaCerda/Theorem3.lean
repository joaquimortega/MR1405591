/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.Factorization.Gluing
public import CharpentierOrtegaCerda.Theorem1
public import CharpentierOrtegaCerda.SectionIII
public import CharpentierOrtegaCerda.VanishingOrder

/-!
# Theorem 3

`X = div F`, `Y = div h`, `h ∈ H^∞(D²)`, and `X = Y` on `Δ_r = {r < |z₁| = |z₂| < 1}`.  Then `X` is
contained in the divisor of a bounded holomorphic function (p. 330, proof pp. 345–346).

The paper separates the irreducible components of `X` that meet `Δ_r` from the others.  Here the
components are replaced by the factorization without common factors `F B = h A`
(`Factorization.exists_coprime_factorization`): `div A` consists of the components of `X` that are
not in `Y`, with the excess of multiplicity.

1. `A` has no zeros on `Δ_r` outside the origin (`ne_zero_of_vanishingOrder_le`).  Such a zero
   `p` is not isolated in `Z(A) ∩ Δ` ("a curve, not a point", `frequently_eq_zero_of_norm_eq`), and
   the common zeros of `A` and `B` are isolated.  So there is `q ∈ Δ_r` with `A q = 0`, `B q ≠ 0`,
   and there the multiplicity of `X` is larger than the one of `Y`.
2. Theorem 1 gives a bounded function `a = c A`, `c` without zeros, and `f = a h = c F B`.

Step 2 and the use of the factorization are adapted from the formalization of J. Ortega-Cerdà's
thesis (see `VENDORED.md`).
-/

open Set Metric Filter Complex
open scoped Topology

public section

namespace COC

/-- A point of `Δ_r` belongs to the bidisc. -/
private lemma mem_ball_of_norm_eq {p : ℂ × ℂ} (h2 : ‖p.1‖ = ‖p.2‖) (h3 : ‖p.1‖ < 1) :
    p ∈ ball (0 : ℂ × ℂ) 1 := by
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact max_lt h3 (h2 ▸ h3)

/-- If the multiplicities of `F` on `Δ_r` are at most those of `h ≢ 0`, then `F ≢ 0`. -/
private lemma exists_ne_zero_of_vanishingOrder_le {F h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) {r : ℝ}
    (hr : r < 1) (hFh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ →
      vanishingOrder F z ≤ vanishingOrder h z) :
    ∃ z ∈ ball (0 : ℂ × ℂ) 1, F z ≠ 0 := by
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt hr one_pos)
  have hn : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg ((le_max_right r 0).trans ht.le)]
  have hp : ((t : ℂ), (t : ℂ)) ∈ ball (0 : ℂ × ℂ) 1 :=
    mem_ball_of_norm_eq rfl (by simpa only [hn] using ht1)
  have hlt := (hFh (t, t) hp (by simpa only [hn] using (le_max_left r 0).trans_lt ht) rfl).trans_lt
    (vanishingOrder_lt_top isOpen_ball (convex_ball _ _) hh hh0 hp)
  by_contra! hcon
  have hF0 : F =ᶠ[𝓝 ((t : ℂ), (t : ℂ))] fun _ ↦ 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) hcon
  refine hlt.ne (iInf_eq_top.2 fun v ↦ ?_)
  rw [analyticOrderAt_line_congr hF0 v]
  exact analyticOrderAt_eq_top.2 (.of_forall fun _ ↦ rfl)

/-- The factor `A` of the factorization `F B = h A` without common factors has no zeros on `Δ_r`
(outside the origin). -/
private lemma ne_zero_of_vanishingOrder_le {F h A B : ℂ × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) (hA : DifferentiableOn ℂ A (ball 0 1))
    (hB : DifferentiableOn ℂ B (ball 0 1))
    (hAB : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z * B z = h z * A z) {r : ℝ}
    (hFh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ →
      vanishingOrder F z ≤ vanishingOrder h z) {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 1)
    (hiso : ∀ᶠ z in 𝓝[≠] p, A z ≠ 0 ∨ B z ≠ 0) (hpr : r < ‖p.1‖) (hpn : ‖p.1‖ = ‖p.2‖)
    (hp0 : p.2 ≠ 0) : A p ≠ 0 := by
  intro hAp
  have hrn : ∀ᶠ z : ℂ × ℂ in 𝓝 p, z ∈ ball (0 : ℂ × ℂ) 1 ∧ r < ‖z.1‖ :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hp)
      ((continuous_fst.norm.tendsto p).eventually (lt_mem_nhds hpr))
  obtain ⟨q, ⟨hAq, hqn⟩, hAB0, hq, hqr⟩ :=
    ((frequently_eq_zero_of_norm_eq isOpen_ball hA hp hAp hpn hp0).and_eventually
      (hiso.and (nhdsWithin_le_nhds hrn))).exists
  have h1 := vanishingOrder_add_one_le (isOpen_ball.mem_nhds hq) hF hh hA hB hAB hAq
    (hAB0.resolve_left (not_not.2 hAq))
  exact ((ENat.add_one_le_iff
    (vanishingOrder_lt_top isOpen_ball (convex_ball _ _) hh hh0 hq).ne).1 h1).not_ge
      (hFh q hq hqr hqn)

/-- **Theorem 3** with an inequality: it is enough that on `Δ_r` the multiplicities of `X = div F`
are at most those of `Y = div h`. -/
theorem theorem3_of_le {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : IsBoundedHolomorphicOn h (ball 0 1)) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) {r : ℝ}
    (hr : r < 1) (hFh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ →
      vanishingOrder F z ≤ vanishingOrder h z) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, f z ≠ 0) ∧ DivisorLEOn F f (ball 0 1) := by
  have hF0 := exists_ne_zero_of_vanishingOrder_le hh.1 hh0 hr hFh
  obtain ⟨A, B, hA, hB, ⟨z₀, hz₀, hAz₀⟩, -, hAB, hiso⟩ :=
    Factorization.exists_coprime_factorization hF hh.1 hF0 hh0
  obtain ⟨a, ha, c, hc, hc0, hac⟩ := theorem1 hA (Theorem1.isRadiusCurve_rudinRadius hr)
    (η₂ := Theorem1.rudinRadius r) (by
      intro t ht z hz
      have hr' : max r 0 < 1 := max_lt hr one_pos
      have h1 : max r 0 < Theorem1.rudinRadius r t := by
        simp only [Theorem1.rudinRadius]; nlinarith [ht.1, ht.2]
      have h2 : Theorem1.rudinRadius r t < 1 := by
        simp only [Theorem1.rudinRadius]; nlinarith [ht.1, ht.2]
      have hzb := mem_ball_of_norm_eq (hz.1.trans hz.2.symm) (hz.1 ▸ h2)
      exact ne_zero_of_vanishingOrder_le hF hh.1 hh0 hA hB hAB hFh hzb (hiso z hzb)
        (hz.1 ▸ (le_max_left _ _).trans_lt h1) (hz.1.trans hz.2.symm)
        (norm_pos_iff.1 (hz.2 ▸ (le_max_right _ _).trans_lt h1)))
  refine ⟨fun z ↦ a z * h z, ha.mul hh, exists_mul_ne_zero_of_ne_zero ha.1 hh.1 hz₀
    (by rw [hac z₀ hz₀]; exact mul_ne_zero (hc0 z₀ hz₀) hAz₀) hh0,
    fun z ↦ c z * B z, hc.mul hB, fun z hz ↦ ?_⟩
  have := hAB z hz
  simp only [hac z hz]
  linear_combination -c z * this

/-- **Theorem 3** (p. 330).  Let `X` be the divisor of the holomorphic function `F` in the bidisc
and `Y` the divisor of `h ∈ H^∞(D²)`, `h ≢ 0`.  Suppose that `X = Y` on
`Δ_r = {r < |z₁| = |z₂| < 1}`, `r < 1`, that is, `X` and `Y` have the same multiplicity at each
point of `Δ_r`.  Then `X` is contained in the divisor of a bounded holomorphic function
`f ≢ 0`. -/
theorem theorem3 {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : IsBoundedHolomorphicOn h (ball 0 1)) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) {r : ℝ}
    (hr : r < 1) (hFh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ →
      vanishingOrder F z = vanishingOrder h z) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, f z ≠ 0) ∧ DivisorLEOn F f (ball 0 1) :=
  theorem3_of_le hF hh hh0 hr fun z hz h1 h2 ↦ (hFh z hz h1 h2).le

end COC
