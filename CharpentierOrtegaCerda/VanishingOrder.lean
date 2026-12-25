/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CharpentierOrtegaCerda.OneVar.LocalConstancy
public import CharpentierOrtegaCerda.Osgood

/-!
# Multiplicities, and zeros on `Δ = {|z₁| = |z₂|}`

Two facts for the proof of Theorem 3.

* The order of vanishing `vanishingOrder f p`: it is finite if `f ≢ 0`, it does not change if `f` is
  multiplied by a function without zeros, and `F B = h A` with `A q = 0`, `B q ≠ 0` gives
  `ord_q h < ord_q F`.
* `frequently_eq_zero_of_norm_eq` ("a curve, not a point", p. 345): if a holomorphic function `A`
  vanishes at a point `p` of `Δ` other than the origin, then `p` is not an isolated point of
  `Z(A) ∩ Δ`.  The set `Δ` is the union of the discs `{z₁ = c e^{iτ} z₂}`, `|c| = 1`; the number of
  zeros of `A` near `p` in these discs is locally constant (Hurwitz), so `A` vanishes near `p` also
  in the discs with `τ ≠ 0` small.
-/

open Set Metric Filter Topology Complex

public section

namespace COC

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The restriction of a holomorphic function to a complex line is analytic. -/
theorem analyticAt_line {f : E → ℂ} {V : Set E} {p : E} (hV : V ∈ 𝓝 p)
    (hf : DifferentiableOn ℂ f V) (v : E) :
    AnalyticAt ℂ (fun t : ℂ ↦ f (p + t • v)) 0 := by
  have hc : ContinuousAt (fun t : ℂ ↦ p + t • v) 0 := by fun_prop
  have h0 : V ∈ 𝓝 (p + (0 : ℂ) • v) := by simpa using hV
  exact (hf.comp (t := V) (s := (fun t : ℂ ↦ p + t • v) ⁻¹' V) (by fun_prop)
    (mapsTo_preimage _ _)).analyticAt (hc h0)

/-- Along each line, a factor without zero at `p` does not change the order. -/
theorem analyticOrderAt_line_eq_zero {f : E → ℂ} {V : Set E} {p : E} (hV : V ∈ 𝓝 p)
    (hf : DifferentiableOn ℂ f V) (h0 : f p ≠ 0) (v : E) :
    analyticOrderAt (fun t : ℂ ↦ f (p + t • v)) 0 = 0 :=
  (analyticAt_line hV hf v).analyticOrderAt_eq_zero.2 (by simpa using h0)

/-- Functions that agree near `p` have the same order along each line through `p`. -/
theorem analyticOrderAt_line_congr {f g : E → ℂ} {p : E} (h : f =ᶠ[𝓝 p] g) (v : E) :
    analyticOrderAt (fun t : ℂ ↦ f (p + t • v)) 0 =
      analyticOrderAt (fun t : ℂ ↦ g (p + t • v)) 0 := by
  have hc : Tendsto (fun t : ℂ ↦ p + t • v) (𝓝 0) (𝓝 p) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact analyticOrderAt_congr (hc.eventually h)

/-- The order along each line through `p` of a product of holomorphic functions. -/
theorem analyticOrderAt_line_mul {f g : E → ℂ} {V : Set E} {p : E} (hV : V ∈ 𝓝 p)
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V) (v : E) :
    analyticOrderAt (fun t : ℂ ↦ f (p + t • v) * g (p + t • v)) 0 =
      analyticOrderAt (fun t : ℂ ↦ f (p + t • v)) 0 +
        analyticOrderAt (fun t : ℂ ↦ g (p + t • v)) 0 :=
  analyticOrderAt_mul (analyticAt_line hV hf v) (analyticAt_line hV hg v)

/-- Functions with the same divisor near `p` have the same order of vanishing at `p`. -/
theorem SameDivisorOn.vanishingOrder_eq {f h : E → ℂ} {V : Set E} {p : E} (hV : V ∈ 𝓝 p)
    (hh : DifferentiableOn ℂ h V) (hfh : SameDivisorOn f h V) :
    vanishingOrder f p = vanishingOrder h p := by
  obtain ⟨g, hg, hg0, hgf⟩ := hfh
  refine iInf_congr fun v ↦ ?_
  rw [analyticOrderAt_line_congr (g := fun z ↦ g z * h z) (eventually_of_mem hV hgf) v,
    analyticOrderAt_line_mul hV hg hh,
    analyticOrderAt_line_eq_zero hV hg (hg0 p (mem_of_mem_nhds hV)), zero_add]

/-- If `F B = h A` near `q`, `A q = 0` and `B q ≠ 0`, then `ord_q F ≥ ord_q h + 1`. -/
theorem vanishingOrder_add_one_le {F h A B : E → ℂ} {V : Set E} {q : E} (hV : V ∈ 𝓝 q)
    (hF : DifferentiableOn ℂ F V) (hh : DifferentiableOn ℂ h V) (hA : DifferentiableOn ℂ A V)
    (hB : DifferentiableOn ℂ B V) (hAB : ∀ z ∈ V, F z * B z = h z * A z) (hAq : A q = 0)
    (hBq : B q ≠ 0) : vanishingOrder h q + 1 ≤ vanishingOrder F q := by
  refine le_iInf fun v ↦ ?_
  have h1 := analyticOrderAt_line_mul hV hF hB v
  rw [analyticOrderAt_line_congr (f := fun z ↦ F z * B z) (g := fun z ↦ h z * A z)
    (eventually_of_mem hV hAB) v, analyticOrderAt_line_mul hV hh hA,
    analyticOrderAt_line_eq_zero hV hB hBq, add_zero] at h1
  rw [← h1]
  refine add_le_add (iInf_le _ v) (Order.one_le_iff_ne_zero.2 ?_)
  rw [(analyticAt_line hV hA v).analyticOrderAt_ne_zero]
  simpa using hAq

/-- The order of vanishing of a holomorphic function `f ≢ 0` on a convex open set is finite. -/
theorem vanishingOrder_lt_top {f : E → ℂ} {V : Set E} (hVo : IsOpen V) (hVc : Convex ℝ V)
    (hf : DifferentiableOn ℂ f V) (hf0 : ∃ z ∈ V, f z ≠ 0) {p : E} (hp : p ∈ V) :
    vanishingOrder f p < ⊤ := by
  obtain ⟨z, hz, hz0⟩ := hf0
  refine (iInf_le _ (z - p)).trans_lt (lt_top_iff_ne_top.2 fun htop ↦ hz0 ?_)
  set S : Set ℂ := (fun t : ℂ ↦ p + t • (z - p)) ⁻¹' V
  have hSo : IsOpen S := hVo.preimage (by fun_prop)
  have hSc : Convex ℝ S := by
    intro a ha b hb x y hx hy hxy
    have := hVc ha hb hx hy hxy
    refine mem_preimage.2 (?_ : p + (x • a + y • b) • (z - p) ∈ V)
    convert this using 1
    rw [add_smul, smul_add, smul_add, smul_assoc, smul_assoc]
    nth_rewrite 1 [← one_smul ℝ p]
    rw [← hxy, add_smul]
    abel
  have han : AnalyticOnNhd ℂ (fun t : ℂ ↦ f (p + t • (z - p))) S :=
    (hf.comp (t := V) (by fun_prop) (mapsTo_preimage _ _)).analyticOnNhd hSo
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected
    (z₀ := 0) (by simpa [S] using hp) (analyticOrderAt_eq_top.1 htop) (x := 1)
    (by simpa [S] using hz)
  simpa using this

end Order

/-- **"A curve, not a point"** (p. 345).  If `A` is holomorphic near `p`, `A p = 0`, `|p₁| = |p₂|`
and `p ≠ 0`, then `p` is an accumulation point of `{q | A q = 0, |q₁| = |q₂|}`. -/
theorem frequently_eq_zero_of_norm_eq {A : ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)} (hVo : IsOpen V)
    (hA : DifferentiableOn ℂ A V) {p : ℂ × ℂ} (hp : p ∈ V) (hAp : A p = 0)
    (hpn : ‖p.1‖ = ‖p.2‖) (hp0 : p.2 ≠ 0) :
    ∃ᶠ q in 𝓝[≠] p, A q = 0 ∧ ‖q.1‖ = ‖q.2‖ := by
  by_contra hcon
  rw [not_frequently, eventually_nhdsWithin_iff] at hcon
  -- the leaves `z₁ = (p₁/p₂) e^s z₂` (in `Δ` for `s` imaginary)
  set c : ℂ := p.1 / p.2 with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_div, hpn, div_self (norm_ne_zero_iff.2 hp0)]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hcp : c * p.2 = p.1 := div_mul_cancel₀ _ hp0
  set Ψ : ℂ × ℂ → ℂ × ℂ := fun x ↦ (c * exp x.2 * (p.2 + x.1), p.2 + x.1) with hΨ
  have hΨc : Continuous Ψ := by fun_prop
  have hΨ0 : Ψ 0 = p := by simp [hΨ, hcp]
  have hΨd : Differentiable ℂ Ψ := by fun_prop
  have hev : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), Ψ x ∈ V ∧ (Ψ x ≠ p → ¬(A (Ψ x) = 0 ∧
      ‖(Ψ x).1‖ = ‖(Ψ x).2‖)) :=
    (hΨc.tendsto' 0 p hΨ0).eventually (Filter.Eventually.and (hVo.mem_nhds hp) hcon)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hε₀ one_pos)
  have hε1 : ε < 1 := hεlt.trans_le (min_le_right _ _)
  have hin : ∀ w s : ℂ, ‖w‖ ≤ ε → ‖s‖ ≤ ε → (w, s) ∈ ball (0 : ℂ × ℂ) ε₀ := fun w s hw hs ↦ by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact (max_le hw hs).trans_lt (hεlt.trans_le (min_le_left _ _))
  have hnorm : ∀ (w : ℂ) (τ : ℝ), ‖(Ψ (w, τ * I)).1‖ = ‖(Ψ (w, τ * I)).2‖ := fun w τ ↦ by
    simp only [hΨ, norm_mul, hc1, norm_exp_ofReal_mul_I, one_mul]
  -- no zeros on the leaves near `p`, other than `p`
  have hne : ∀ (w : ℂ) (τ : ℝ), ‖w‖ ≤ ε → |τ| ≤ ε → (w ≠ 0 ∨ τ ≠ 0) →
      A (Ψ (w, τ * I)) ≠ 0 := by
    intro w τ hw hτ hor hzero
    refine (hball _ (hin w (τ * I) hw (by simpa using hτ))).2 (fun h ↦ ?_) ⟨hzero, hnorm w τ⟩
    have hw0 : w = 0 := by simpa [hΨ] using congrArg Prod.snd h
    have hτ0 : τ ≠ 0 := hor.resolve_left (not_not.2 hw0)
    have h1 : c * exp (τ * I) * p.2 = c * p.2 := by
      have := congrArg Prod.fst h
      simpa [hΨ, hw0, hcp] using this
    have h2 : exp (τ * I) = 1 := mul_left_cancel₀ hc0 (by rw [mul_right_cancel₀ hp0 h1, mul_one])
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    have h3 : τ = n * (2 * Real.pi) := by
      have : (τ : ℂ) * I = ((n * (2 * Real.pi) : ℝ) : ℂ) * I := by rw [hn]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ I_ne_zero this
    have hn0 : n ≠ 0 := by rintro rfl; exact hτ0 (by simpa using h3)
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [h3, abs_mul, abs_of_pos Real.two_pi_pos] at hτ
    nlinarith [Real.pi_gt_three]
  have hd : DifferentiableOn ℂ (fun x ↦ A (Ψ x)) (Ψ ⁻¹' V) :=
    hA.comp hΨd.differentiableOn (mapsTo_preimage _ _)
  have hlc := eventually_zeroCount_eq (h := fun x ↦ A (Ψ x)) (hVo.preimage hΨc) hd (c₀ := 0)
    (ρ₀ := ε) (fun w hw ↦ (hball _ (hin w 0 hw (by simpa using hε.le))).1) (fun w hw ↦ by
      have := hne w 0 hw.le (by simpa using hε.le) (.inl (norm_pos_iff.1 (hw ▸ hε)))
      simpa using this)
  -- the leaf through `p` has a zero, the leaves near it have none
  have hzero : zeroCount (fun w ↦ A (Ψ (w, 0))) ε = 0 := by
    have ht : Tendsto (fun τ : ℝ ↦ ((τ : ℂ) * I, ε)) (𝓝[≠] 0) (𝓝 ((0 : ℂ), ε)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    have hsmall : ∀ᶠ τ : ℝ in 𝓝[≠] 0, |τ| ≤ ε :=
      nhdsWithin_le_nhds (by
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε] with τ hτ
        simpa using hτ)
    obtain ⟨τ, h1, h2, h3⟩ := ((ht.eventually hlc).and
      (hsmall.and eventually_mem_nhdsWithin)).exists
    rw [← h1]
    exact zeroCount_eq_zero_of_forall_ne_zero fun w hw ↦ hne w τ hw.le h2 (.inr h3)
  have hana : AnalyticOnNhd ℂ (fun w ↦ A (Ψ (w, 0))) (closedBall 0 ε) := by
    have hsl : DifferentiableOn ℂ (fun w ↦ A (Ψ (w, 0))) ((fun w : ℂ ↦ Ψ (w, 0)) ⁻¹' V) :=
      hA.comp (by fun_prop) (mapsTo_preimage _ _)
    exact (hsl.analyticOnNhd (hVo.preimage (by fun_prop))).mono fun w hw ↦
      (hball _ (hin w 0 (by simpa using hw) (by simpa using hε.le))).1
  have hA0 : A (Ψ (0, 0)) = 0 := by rw [show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, hΨ0, hAp]
  have hne0 : ∀ w : ℂ, ‖w‖ ≤ ε → w ≠ 0 → A (Ψ (w, 0)) ≠ 0 := fun w hw hw0 ↦ by
    simpa using hne w 0 hw (by simpa using hε.le) (.inl hw0)
  have hcount : zeroCount (fun w ↦ A (Ψ (w, 0))) ε =
      analyticOrderNatAt (fun w ↦ A (Ψ (w, 0))) 0 := by
    unfold zeroCount
    rw [finsum_eq_single _ (0 : ℂ) fun w hw0 ↦ ?_]
    · simp [hε]
    · by_cases hw : w ∈ ball (0 : ℂ) ε
      · simpa [hw] using analyticOrderNatAt_eq_zero_of_ne_zero
          (g := fun w ↦ A (Ψ (w, 0))) (hne0 w (mem_ball_zero_iff.1 hw).le hw0)
      · simp [hw]
  have han0 : AnalyticAt ℂ (fun w ↦ A (Ψ (w, 0))) 0 := hana 0 (mem_closedBall_self hε.le)
  rw [hcount, analyticOrderNatAt, ENat.toNat_eq_zero] at hzero
  rcases hzero with h | h
  · exact han0.analyticOrderAt_ne_zero.2 hA0 h
  · obtain ⟨δ, hδ, hδA⟩ := Metric.eventually_nhds_iff_ball.1 (analyticOrderAt_eq_top.1 h)
    set t : ℝ := min ε (δ / 2)
    have ht : 0 < t := lt_min hε (by linarith)
    have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact hne0 t (htn.trans_le (min_le_left _ _)) (ofReal_ne_zero.2 ht.ne')
      (hδA t (mem_ball_zero_iff.2 (by rw [htn]; linarith [min_le_right ε (δ / 2)])))

end COC
