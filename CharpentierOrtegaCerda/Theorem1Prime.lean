/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma4

/-!
# M09 — Theorem 1′ (divisor form)

Dilation and limit (§2.3, p. 345; blueprint `M09_Theorem1Prime.md`).

For every `n` the dilated function `h_n(w) = h(r¹_n w₁, r²_n w₂)` is holomorphic on a polydisc
`D_R × D_R`, `R > 1`, and has no zeros on a product of annuli around `T²` (compactness of the torus
`T_{r¹_n} × T_{r²_n}`); its slice counts on `T²` are those of `h` on `T_{r¹_n} × T_{r²_n}` and its
torus mean over `T²` is the mean of `log |h|` over `T_{r¹_n} × T_{r²_n}`.  `lemma4_strong` gives a
unit `E_n`; rescaled back, `e_n(z) = E_n(z₁/r¹_n, z₂/r²_n)` is a unit on `D_{r¹_n} × D_{r²_n}` with
`|h e_n| ≤ 2^M` and `log |e_n(0)| ≥ -A`.  The maximum principle on the tori `T_{r¹_m} × T_{r²_m}`
(where `|h| ≥ c_m > 0`) and Harnack's inequality give two-sided bounds for `e_n` on every ball
`ball 0 (min r¹_m r²_m)`, `n` large; Montel's theorem along an ultrafilter finer than `atTop`
gives a holomorphic limit `g`, zero-free by the lower bound, with `|h g| ≤ 2^M`.  Then
`f = 2^{-M} g h`.

## Main statements

* `COC.theorem1'`: Theorem 1′, divisor form (statement frozen; see `blueprint/README.md` §4),
  reduced to `COC.theorem1'_of_pos` (radii in `(0, 1)`) by dropping finitely many radii.
* `COC.Theorem1Prime.exists_unit_polydisc`: Lemma 4 (strong form) on a polydisc
  `D_{ρ₁} × D_{ρ₂}`, by dilation (reusable in §3, module M11).
* `COC.Theorem1Prime.exists_tendsto_of_eventually_bounded`: Montel + gluing on `D²`.
* `COC.Theorem1Prime.exists_limit_unit`: the limit unit of §2.3.

The helpers live in the namespace `COC.Theorem1Prime` to avoid name clashes with helpers of
other modules written in parallel; they can be moved (e.g. to `Polydisc.lean`) later.
-/

open Metric Set Filter Topology

namespace COC

namespace Theorem1Prime

/-! ### Polydiscs, tori, dilations -/

/-- The open polydisc `D_{ρ₁} × D_{ρ₂}`. -/
noncomputable def polydisc (ρ₁ ρ₂ : ℝ) : Set (ℂ × ℂ) :=
  ball (0 : ℂ) ρ₁ ×ˢ ball (0 : ℂ) ρ₂

@[simp]
theorem mem_polydisc {ρ₁ ρ₂ : ℝ} {z : ℂ × ℂ} :
    z ∈ polydisc ρ₁ ρ₂ ↔ ‖z.1‖ < ρ₁ ∧ ‖z.2‖ < ρ₂ := by
  sorry

theorem isOpen_polydisc (ρ₁ ρ₂ : ℝ) : IsOpen (polydisc ρ₁ ρ₂) := by
  sorry

/-- The dilation `(w₁, w₂) ↦ (ρ₁ w₁, ρ₂ w₂)`. -/
noncomputable def dilate (ρ₁ ρ₂ : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  ((ρ₁ : ℂ) * w.1, (ρ₂ : ℂ) * w.2)

@[simp]
theorem dilate_apply (ρ₁ ρ₂ : ℝ) (w : ℂ × ℂ) :
    dilate ρ₁ ρ₂ w = ((ρ₁ : ℂ) * w.1, (ρ₂ : ℂ) * w.2) := by
  sorry

theorem differentiable_dilate (ρ₁ ρ₂ : ℝ) : Differentiable ℂ (dilate ρ₁ ρ₂) := by
  sorry

theorem dilate_dilate_inv {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (z : ℂ × ℂ) :
    dilate ρ₁ ρ₂ (dilate ρ₁⁻¹ ρ₂⁻¹ z) = z := by
  sorry

/-- A continuous function without zeros on a compact set is bounded below there by a positive
constant. -/
theorem exists_pos_le_norm {h : ℂ × ℂ → ℂ} {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hc : ContinuousOn h K) (hne : ∀ z ∈ K, h z ≠ 0) : ∃ c > 0, ∀ z ∈ K, c ≤ ‖h z‖ := by
  sorry

/-! ### A zero-free product of annuli around `T²` -/

/-- A point whose coordinates have moduli `δ`-close to `1` is `δ`-close to `T²` (sup norm): a
nearest point is `(z₁/|z₁|, z₂/|z₂|)` (in a coordinate where `z_i = 0`, every point of the unit
circle is at distance `1 = |‖z_i‖ - 1|`). -/
theorem mem_thickening_torus_one {δ : ℝ} {z : ℂ × ℂ} (h₁ : |‖z.1‖ - 1| < δ)
    (h₂ : |‖z.2‖ - 1| < δ) : z ∈ thickening δ (torus 1 1) := by
  sorry

/-- If `H` is continuous on `D_{R₀} × D_{R₀}` (`R₀ > 1`) and has no zeros on `T²`, then it has no
zeros on a product of annuli `{s < |z_i| < R}` with `0 ≤ s < 1 < R ≤ R₀`.  (With `δ` from
`IsCompact.exists_thickening_subset_open`: `s = 1 - δ'`, `R = 1 + δ'`,
`δ' = min (min δ (R₀ - 1)) (1/2)`.) -/
theorem exists_annuli_ne_zero {H : ℂ × ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hH : ContinuousOn H (ball 0 R₀)) (hT : ∀ z ∈ torus 1 1, H z ≠ 0) :
    ∃ s R : ℝ, 0 ≤ s ∧ s < 1 ∧ 1 < R ∧ R ≤ R₀ ∧
      ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0 := by
  sorry

/-! ### Rescaling of zero counts and torus means -/

/-- The order of vanishing is invariant under the dilation `w ↦ c w`, `c ≠ 0`. -/
theorem analyticOrderNatAt_comp_mul {g : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    analyticOrderNatAt (fun w ↦ g (c * w)) a = analyticOrderNatAt g (c * a) := by
  sorry

/-- The zeros of `w ↦ g(c w)` in `D_ρ` are those of `g` in `D_{cρ}` (`c > 0`). -/
theorem zeroCount_comp_mul {g : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    zeroCount (fun w ↦ g ((c : ℂ) * w)) ρ = zeroCount g (c * ρ) := by
  sorry

/-- The mean of `u ∘ dilate ρ₁ ρ₂` over `T²` is the mean of `u` over `T_{ρ₁} × T_{ρ₂}`. -/
theorem torusAverage_comp_dilate (u : ℂ × ℂ → ℝ) (ρ₁ ρ₂ : ℝ) :
    torusAverage (fun z ↦ u (dilate ρ₁ ρ₂ z)) 1 1 = torusAverage u ρ₁ ρ₂ := by
  sorry

/-! ### Lemma 4 on a polydisc -/

/-- The dilation `h ∘ dilate ρ₁ ρ₂` of a holomorphic function on `D²` is holomorphic on
`D_R × D_R` when `R ρ_i ≤ 1`. -/
theorem differentiableOn_comp_dilate {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ R : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hRρ₁ : R * ρ₁ ≤ 1) (hRρ₂ : R * ρ₂ ≤ 1) :
    DifferentiableOn ℂ (fun w ↦ h (dilate ρ₁ ρ₂ w)) (ball 0 R) := by
  sorry

/-- **Lemma 4 on a polydisc** (strong form, by dilation).  Let `0 < ρ_i`, `0 ≤ s < 1 < R`,
`R ρ_i ≤ 1`, and suppose that the dilation `w ↦ h(ρ₁ w₁, ρ₂ w₂)` has no zeros on the product of
annuli `{s < |w_i| < R}` and that the slice counts of `h` on `T_{ρ₁} × T_{ρ₂}` are at most `M`.
Then there is a holomorphic unit `e` on a neighbourhood `D_{R' ρ₁} × D_{R' ρ₂}` of the closed
polydisc with `|h e| ≤ 2^M` on the closed polydisc, `|h e| ≥ (1 - s)^M` on `T_{ρ₁} × T_{ρ₂}` and
`log |e(0)| = -∫_{T_{ρ₁} × T_{ρ₂}} log |h| dσ`.  (`e = E ∘ dilate ρ₁⁻¹ ρ₂⁻¹`, `E` from
`lemma4_strong` applied to `h ∘ dilate ρ₁ ρ₂`.) -/
theorem exists_unit_polydisc {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ s R : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hs0 : 0 ≤ s) (hs : s < 1) (hR : 1 < R)
    (hRρ₁ : R * ρ₁ ≤ 1) (hRρ₂ : R * ρ₂ ≤ 1)
    (hne : ∀ w : ℂ × ℂ, s < ‖w.1‖ → ‖w.1‖ < R → s < ‖w.2‖ → ‖w.2‖ < R →
      h (dilate ρ₁ ρ₂ w) ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus ρ₁ ρ₂,
      zeroCount (fun w ↦ h (w, z.2)) ρ₁ + zeroCount (fun w ↦ h (z.1, w)) ρ₂ ≤ M) :
    ∃ R' > 1, ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (polydisc (R' * ρ₁) (R' * ρ₂)) ∧
      (∀ z ∈ polydisc (R' * ρ₁) (R' * ρ₂), e z ≠ 0) ∧
      (∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρ₁ → ‖z.2‖ ≤ ρ₂ → ‖h z * e z‖ ≤ 2 ^ M) ∧
      (∀ z ∈ torus ρ₁ ρ₂, (1 - s) ^ M ≤ ‖h z * e z‖) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ₁ ρ₂ := by
  sorry

/-- **One step of §2.3.**  If `h` has no zeros on the torus `T_{ρ₁} × T_{ρ₂}` (`0 < ρ_i < 1`) and
its slice counts there are at most `M`, there is a holomorphic unit `e` on `D_{ρ₁} × D_{ρ₂}` with
`|h e| ≤ 2^M` and `log |e(0)| = -∫_{T_{ρ₁} × T_{ρ₂}} log |h| dσ`. -/
theorem exists_unit_of_torus {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1) (hρ₂ : ρ₂ ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ z ∈ torus ρ₁ ρ₂, h z ≠ 0) {M : ℕ}
    (hb : ∀ z ∈ torus ρ₁ ρ₂,
      zeroCount (fun w ↦ h (w, z.2)) ρ₁ + zeroCount (fun w ↦ h (z.1, w)) ρ₂ ≤ M) :
    ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (polydisc ρ₁ ρ₂) ∧
      (∀ z ∈ polydisc ρ₁ ρ₂, e z ≠ 0) ∧ (∀ z ∈ polydisc ρ₁ ρ₂, ‖h z * e z‖ ≤ 2 ^ M) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ₁ ρ₂ := by
  sorry

/-! ### Two-sided local bounds -/

/-- **Upper bound** (maximum principle on a torus where `|h| ≥ c`): if `e` is holomorphic on `U`
and `|h e| ≤ C`, `|h| ≥ c > 0` on `T_{ρ₁} × T_{ρ₂}`, then `|e| ≤ C / c` on the closed
polydisc. -/
theorem norm_le_div_of_forall_mem_torus {h e : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (he : DifferentiableOn ℂ e U) {ρ₁ ρ₂ c C : ℝ}
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρ₁ → ‖z.2‖ ≤ ρ₂ → z ∈ U) (hc : 0 < c)
    (hhc : ∀ z ∈ torus ρ₁ ρ₂, c ≤ ‖h z‖) (hC : ∀ z ∈ torus ρ₁ ρ₂, ‖h z * e z‖ ≤ C) {z : ℂ × ℂ}
    (hz₁ : ‖z.1‖ ≤ ρ₁) (hz₂ : ‖z.2‖ ≤ ρ₂) : ‖e z‖ ≤ C / c := by
  sorry

/-- **Lower bound** (Harnack): a holomorphic unit `e` on `D_R × D_R` with `|e| ≤ B` and
`log |e(0)| ≥ -A` satisfies `|e(z)| ≥ exp(log B - ((R + |z|)/(R - |z|))² (log B + A))`. -/
theorem exp_le_norm_of_harnack {e : ℂ × ℂ → ℂ} {R B A : ℝ}
    (he : DifferentiableOn ℂ e (ball 0 R)) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) R, e z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖e z‖ ≤ B) (hA : -A ≤ Real.log ‖e 0‖) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) R) :
    Real.exp (Real.log B - ((R + ‖z‖) / (R - ‖z‖)) ^ 2 * (Real.log B + A)) ≤ ‖e z‖ := by
  sorry

/-! ### The limit -/

/-- **Montel and gluing.**  Let `R_m → 1` and let `e_n` be holomorphic and bounded by `B_m` on
`ball 0 R_m` for `n ≥ N_m`.  Along an ultrafilter `𝒰 ≤ atTop`, `e_n` converges pointwise on `D²`
to a holomorphic function.  (Montel on each `ball 0 R_m` for the family `e_{max n N_m}`; the
limits agree with `z ↦ limUnder 𝒰 (e · z)`.) -/
theorem exists_tendsto_of_eventually_bounded (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {e : ℕ → ℂ × ℂ → ℂ} {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 1)) {N : ℕ → ℕ} {B : ℕ → ℝ}
    (he : ∀ m n, N m ≤ n → DifferentiableOn ℂ (e n) (ball 0 (R m)))
    (hB : ∀ m n, N m ≤ n → ∀ z ∈ ball (0 : ℂ × ℂ) (R m), ‖e n z‖ ≤ B m) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (g z)) := by
  sorry

/-- **The limit unit of §2.3.**  Under (a) and the conclusions of `exists_unit_of_torus` for every
`n` (`|h e_n| ≤ B`, with `B = 2^M`, and `log |e_n(0)| ≥ -A`, from (c)), the units `e_n` converge
pointwise along any ultrafilter `𝒰 ≤ atTop` to a holomorphic unit `g` on `D²` with `|h g| ≤ B`.
Of the radii only `r_i n < 1` and `r_i n → 1` are used (the polydiscs with `r_i n ≤ 0` are empty).
(Also the interface for §3, module M11: pointwise convergence lets further bounds pass to `g`.) -/
theorem exists_limit_unit (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ n, r₁ n < 1)
    (hr₂ : ∀ n, r₂ n < 1) (hr₁1 : Tendsto r₁ atTop (𝓝 1))
    (hr₂1 : Tendsto r₂ atTop (𝓝 1)) (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0) {B A : ℝ}
    {e : ℕ → ℂ × ℂ → ℂ} (he : ∀ n, DifferentiableOn ℂ (e n) (polydisc (r₁ n) (r₂ n)))
    (he0 : ∀ n, ∀ z ∈ polydisc (r₁ n) (r₂ n), e n z ≠ 0)
    (hbd : ∀ n, ∀ z ∈ polydisc (r₁ n) (r₂ n), ‖h z * e n z‖ ≤ B)
    (hA : ∀ n, -A ≤ Real.log ‖e n 0‖) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, g z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖h z * g z‖ ≤ B) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (g z)) := by
  sorry

end Theorem1Prime

/-- **Theorem 1′ for positive radii**: `theorem1'` with `r^i_n ∈ (0, 1)`.  (`theorem1'` reduces
to it: since `r^i_n → 1`, only finitely many radii vanish.)  Proof: the units `e_n` of
`Theorem1Prime.exists_unit_of_torus`, the limit unit `g` of `Theorem1Prime.exists_limit_unit`,
and `f = 2^{-M} g h`. -/
theorem theorem1'_of_pos {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ}
    (hr₁ : ∀ n, r₁ n ∈ Ioo (0 : ℝ) 1) (hr₂ : ∀ n, r₂ n ∈ Ioo (0 : ℝ) 1)
    (hr₁1 : Tendsto r₁ atTop (𝓝 1)) (hr₂1 : Tendsto r₂ atTop (𝓝 1))
    (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0)
    (hb : ∃ M : ℕ, ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n),
      zeroCount (fun w ↦ h (w, z.2)) (r₁ n) + zeroCount (fun w ↦ h (z.1, w)) (r₂ n) ≤ M)
    (hc : ∃ A : ℝ, ∀ n, torusAverage (fun z ↦ Real.log ‖h z‖) (r₁ n) (r₂ n) ≤ A) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f z‖ ≤ 1) ∧
      SameDivisorOn f h (ball 0 1) := by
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
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hr₁1.eventually_const_lt zero_lt_one).and
    (hr₂1.eventually_const_lt zero_lt_one))
  obtain ⟨M, hM⟩ := hb
  obtain ⟨A, hA⟩ := hc
  exact theorem1'_of_pos hh (r₁ := fun n ↦ r₁ (n + N)) (r₂ := fun n ↦ r₂ (n + N))
    (fun n ↦ ⟨(hN _ (Nat.le_add_left _ _)).1, (hr₁ _).2⟩)
    (fun n ↦ ⟨(hN _ (Nat.le_add_left _ _)).2, (hr₂ _).2⟩)
    (hr₁1.comp (tendsto_add_atTop_nat N)) (hr₂1.comp (tendsto_add_atTop_nat N))
    (fun n ↦ ha _) ⟨M, fun n ↦ hM _⟩ ⟨A, fun n ↦ hA _⟩

end COC
