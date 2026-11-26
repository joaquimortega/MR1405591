/-- **Lemma 1** (p. 331, divisor form).  Under the hypotheses of Theorem 1 the numbers of zeros of
the slices, `∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂) = M` and `∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂) = N`, do not depend on
`t` nor on `z` in a neighbourhood `ϑ_t` of the torus `T_{η₁(t)} × T_{η₂(t)}`. -/
theorem lemma1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ M N : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ torus (η₁ t) (η₂ t) ⊆ U ∧
      U ⊆ ball 0 1 ∧ ∀ z ∈ U, zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M ∧
        zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N := by
  sorry

/-- **Lemma 2, identity (6)** (p. 333).  With the constant slice counts `M, N` of Lemma 1, the
means of `log |h|` over the tori of the curve satisfy
`I(t) - I(t₀) = M log (η₁(t)/η₁(t₀)) + N log (η₂(t)/η₂(t₀))`. -/
theorem lemma2_jensen {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) -
        torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t₀) (η₂ t₀) =
      M * Real.log (η₁ t / η₁ t₀) + N * Real.log (η₂ t / η₂ t₀) := by
  sorry

/-- **Lemma 2** (p. 332, torus-mean form).  The means of `log |h|` over the tori
`T_{η₁(t)} × T_{η₂(t)}` and over `T_r × T_r` are bounded above.  (The paper deduces from the
latter the Blaschke condition `∫ δ |θ| < ∞` by [Ch1]; that step is not formalized.) -/
theorem lemma2 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ C : ℝ, (∀ t ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) ≤ C) ∧
      ∀ r ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) r r ≤ C := by
  sorry

/-- **Lemma 3** (p. 334, divisor form).  If `H` is holomorphic near the closed bidisc and has no
zeros near `T²`, there is a solution `ũ = log |H| + Re G` of `i∂∂̄ũ = θ_H` (`G` holomorphic near
`D̄²`) whose boundary values on `T²` are the explicit expression
`(1/π) ∫ log |1 - ξ₁ z̄₁| θ₁₁(ξ₁, z₂) + (1/π) ∫ log |1 - ξ̄₂ z₂| θ₂₂(z₁, ξ₂)`, i.e. the sums over
the zeros of the slices of `log |z₁ - a|` and `log |z₂ - b|`; normalized by
`G(0) = -∫_{T²} log |H| dσ`. -/
theorem lemma3 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) :
    ∃ G : ℂ × ℂ → ℂ, (∃ R' > 1, DifferentiableOn ℂ G (ball 0 R')) ∧
      G 0 = ((-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1 : ℝ) : ℂ) ∧
      ∀ z ∈ torus 1 1, Real.log ‖H z‖ + (G z).re =
        (∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
            Real.log ‖z.1 - a‖) +
          ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
            Real.log ‖z.2 - b‖ := by
  sorry

/-- **Lemma 4** (p. 341, divisor form, in the regularized situation of its proof).  If `H` is
holomorphic near `D̄²`, has no zeros near `T²` and its slice counts are at most `M` on `T²`, then
`H` times a holomorphic unit `E` is bounded by `2^M` on `D²` (`u = log |H E| - M log 2 ≤ 0`), with
`E(0) = exp(-∫_{T²} log |H| dσ)` (this normalization replaces the `L¹` bound (ii)). -/
theorem lemma4 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M) :
    ∃ E : ℂ × ℂ → ℂ, DifferentiableOn ℂ E (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, E z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖H z * E z‖ ≤ 2 ^ M) ∧
      E 0 = (Real.exp (-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1) : ℂ) := by
  sorry

/-- **Theorem 1′** (p. 334, divisor form).  Let `r^i_n ∈ [0, 1)`, `r^i_n → 1`.  (a) `h` has no
zeros on the tori `T_{r₁ n} × T_{r₂ n}`; (b) the slice counts on these tori are bounded by `M`;
(c) the means of `log |h|` over these tori are bounded above.  Then there is a negative solution
`u = log |f|` of `i∂∂̄u = θ_h`: `|f| ≤ 1` and `f` defines the divisor of `h`.  (In the paper, (a)
only asks that `Supp θ₁₂` avoid the tori, (b) is asked near the tori, and (c) is the Blaschke
condition `∫ δ |θ| < ∞`; see NOTEBOOK D-05, D-06.) -/
theorem theorem1' {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ}
    (hr₁ : ∀ n, r₁ n ∈ Ico (0 : ℝ) 1) (hr₂ : ∀ n, r₂ n ∈ Ico (0 : ℝ) 1)
    (hr₁1 : Tendsto r₁ atTop (𝓝 1)) (hr₂1 : Tendsto r₂ atTop (𝓝 1))
    (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0)
    (hb : ∃ M : ℕ, ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n),
      zeroCount (fun w ↦ h (w, z.2)) (r₁ n) + zeroCount (fun w ↦ h (z.1, w)) (r₂ n) ≤ M)
    (hc : ∃ A : ℝ, ∀ n, torusAverage (fun z ↦ Real.log ‖h z‖) (r₁ n) (r₂ n) ≤ A) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f z‖ ≤ 1) ∧
      SameDivisorOn f h (ball 0 1) := by
  sorry

/-- **Theorem 1** (p. 328).  If the support of the divisor of `h` does not meet the tori
`T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`, then it is the divisor of a bounded holomorphic function. -/
theorem theorem1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

/-- **Chee's theorem for `n = 2`** (Remark 1 after Theorem 1, p. 328): if the zero set of `h`
satisfies Zarantonello's condition `|z₂| ≤ η(|z₁|)` in `{|z₁| ≥ r, |z₂| ≥ r}`, then the divisor of
`h` is the divisor of a bounded holomorphic function. -/
theorem chee {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) {η : ℝ → ℝ} (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

/-- **Rudin's theorem in the bidisc** ([Ru1]; Remark 1 after Theorem 1, p. 328), with the lower
bound near `T²` used in the proof of Proposition 2 (p. 345: "moreover `1/h₂` is bounded in a
neighbourhood of `Tⁿ`"). -/
theorem rudin {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) ∧
      ∃ r' < 1, ∃ c > 0, ∀ z ∈ corner r', c ≤ ‖f z‖ := by
  sorry
