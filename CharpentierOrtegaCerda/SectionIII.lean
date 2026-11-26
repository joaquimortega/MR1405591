/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Theorem1

/-!
# M11 — Section 3: Rudin's theorem with lower bound, Proposition 2 and Theorem 3 (analytic core)

Blueprint `M11_SectionIII.md`.

* `rudin`: Rudin's theorem in the bidisc, with the lower bound `|f| ≥ c` on a smaller corner that
  the proof of Proposition 2 uses without proof (p. 345, "moreover `1/h₂` is bounded in a
  neighbourhood of `Tⁿ`").  Proof: along the radii `ρ_n = rudinRadius r (1 - 1/(n+2))`, the units
  `e_n` of `Theorem1Prime.exists_unit_polydisc` (dilated `lemma4_strong`) satisfy a lower bound
  `|h e_n| ≥ c` on the closed corner `{b ≤ |z_i| ≤ ρ_n}` that does not depend on `n`
  (`le_norm_mul_of_corner`, from `lemma4_corner`); the limit unit of
  `Theorem1Prime.exists_limit_unit` inherits it.
* `prop2_core`, `theorem3_core` (and `theorem3_core'`, the paper's wording): the analytic core of
  the proofs of Proposition 2 (`n = 2`) and Theorem 3 (pp. 345–346).  The decomposition of the
  divisors into irreducible components and the identification of the components meeting `ϑ(T²)`
  (resp. `Δ_r`) are **not** formalized: they are replaced by explicit factorizations `F = F′ F″`,
  `h = h′ h″` of the defining functions, with `F′ ∼ h′` (`SameDivisorOn`) on the whole bidisc.

Uses from other modules: `lemma1`, `lemma2` (M05, M06), `Theorem1.rudinRadius` and its lemmas
(M10), `Theorem1Prime.exists_unit_polydisc`, `Theorem1Prime.exists_limit_unit`,
`Theorem1Prime.dilate`, `Theorem1Prime.zeroCount_comp_mul` (M09), `theorem1` (M10),
`exists_eq_polynomial_mul`, `norm_eval_le_two_pow`, `pow_sub_le_norm_eval`,
`eventually_zeroCount_eq_snd` (M03), `isPreconnected_annulus` (M04),
`norm_le_of_forall_mem_corner` (M02), `analyticOnNhd_of_differentiableOn` (M01) and the API of
`Basic.lean` (M00).
-/

open Metric Set Filter Topology

namespace COC

/-! ### One-variable lower bound -/

/-- **One-variable lower bound.**  Let `g` be holomorphic on `D_R` (`R > 1`) without zeros in
`s < |w| < R` (`0 ≤ s`), with at most `d` zeros in `D`, and let `φ` be holomorphic and zero-free on
`D_{R'}` (`R' > 1`).  If `c ≤ |g φ|` on the unit circle, then `c ((a - s)/2)^d ≤ |g φ|` on the
closed annulus `a ≤ |w| ≤ 1` (`s < a`).  (Factor `g = P e`; the minimum principle for the zero-free
`e φ` on the closed disc; `|P(w)| ≥ (|w| - s)^{deg P}`, `|P| ≤ 2^{deg P}` on the circle.) -/
theorem le_norm_mul_of_sphere {g φ : ℂ → ℂ} {R R' s : ℝ} (hR : 1 < R) (hR' : 1 < R')
    (hs : 0 ≤ s) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) {d : ℕ} (hd : zeroCount g 1 ≤ d)
    (hφ : DifferentiableOn ℂ φ (ball 0 R')) (hφ0 : ∀ w ∈ ball (0 : ℂ) R', φ w ≠ 0) {c : ℝ}
    (hc : ∀ w : ℂ, ‖w‖ = 1 → c ≤ ‖g w * φ w‖) {a : ℝ} (ha : s < a) {w : ℂ} (hw : a ≤ ‖w‖)
    (hw1 : ‖w‖ ≤ 1) :
    c * ((a - s) / 2) ^ d ≤ ‖g w * φ w‖ := by
  sorry

/-! ### The lower bound on a closed corner -/

/-- The number of zeros in `D` of the slice `H(c, ·)` does not depend on `c` in the annulus
`s < |c| < R` (local constancy, `eventually_zeroCount_eq_snd`, and connectedness of the annulus,
`isPreconnected_annulus`). -/
theorem zeroCount_snd_eq_of_annulus {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs0 : 0 ≤ s)
    (hs : s < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {c c' : ℂ}
    (hc : s < ‖c‖) (hcR : ‖c‖ < R) (hc' : s < ‖c'‖) (hc'R : ‖c'‖ < R) :
    zeroCount (fun w ↦ H (c, w)) 1 = zeroCount (fun w ↦ H (c', w)) 1 := by
  sorry

/-- **Lower bound on a closed corner** (complement to `lemma4_strong`, regularized situation).
In the setting of `lemma4_strong`, if `E` is holomorphic and zero-free near `D̄²` and `c ≤ |H E|`
on `T²`, then `c ((a - s)/2)^{2M} ≤ |H E|` on `{a ≤ |z₁| ≤ 1, a ≤ |z₂| ≤ 1}` (`s < a`).  This
replaces the "maximum principle on a product of annuli" of README §3.7, whose inner and mixed
boundary tori are not controlled by `lemma4_strong`. -/
theorem lemma4_corner {H E : ℂ × ℂ → ℂ} {R R' s : ℝ} (hR : 1 < R) (hR' : 1 < R') (hs0 : 0 ≤ s)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M)
    (hE : DifferentiableOn ℂ E (ball 0 R')) (hE0 : ∀ z ∈ ball (0 : ℂ × ℂ) R', E z ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ torus 1 1, c ≤ ‖H z * E z‖) {a : ℝ} (ha : s < a) {z : ℂ × ℂ}
    (hz₁ : a ≤ ‖z.1‖) (hz₁' : ‖z.1‖ ≤ 1) (hz₂ : a ≤ ‖z.2‖) (hz₂' : ‖z.2‖ ≤ 1) :
    c * ((a - s) / 2) ^ (2 * M) ≤ ‖H z * E z‖ := by
  sorry

/-- **Lower bound on a closed corner at radius `ρ`** (`lemma4_corner` transported by the dilation
`Theorem1Prime.dilate ρ ρ`).  Let `h` be holomorphic on `D²` without zeros on `corner s`
(`0 ≤ s < ρ < 1`) with slice counts at most `K` on `T_ρ × T_ρ`, and `e` holomorphic and zero-free
on `D_{ρ'} × D_{ρ'}` (`ρ < ρ'`).  If `c ≤ |h e|` on `T_ρ × T_ρ`, then `c ((a - s)/2)^{2K} ≤ |h e|`
on `{a ≤ |z_i| ≤ ρ}` (`s < a`). -/
theorem le_norm_mul_of_corner {h e : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {s ρ ρ' : ℝ} (hs : 0 ≤ s) (hsρ : s < ρ) (hρ : ρ < 1) (hρρ' : ρ < ρ')
    (hne : ∀ z ∈ corner s, h z ≠ 0) {K : ℕ}
    (hK : ∀ z ∈ torus ρ ρ,
      zeroCount (fun w ↦ h (w, z.2)) ρ + zeroCount (fun w ↦ h (z.1, w)) ρ ≤ K)
    (he : DifferentiableOn ℂ e (ball 0 ρ')) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) ρ', e z ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ torus ρ ρ, c ≤ ‖h z * e z‖) {a : ℝ} (ha : s < a) {z : ℂ × ℂ}
    (hz₁ : a ≤ ‖z.1‖) (hz₁' : ‖z.1‖ ≤ ρ) (hz₂ : a ≤ ‖z.2‖) (hz₂' : ‖z.2‖ ≤ ρ) :
    c * ((a - s) / 2) ^ (2 * K) ≤ ‖h z * e z‖ := by
  sorry

/-! ### Rudin's theorem with lower bound -/

/-- **Rudin's theorem in the bidisc** ([Ru1]; Remark 1 after Theorem 1, p. 328), with the lower
bound near `T²` used in the proof of Proposition 2 (p. 345: "moreover `1/h₂` is bounded in a
neighbourhood of `Tⁿ`"). -/
theorem rudin {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) ∧
      ∃ r' < 1, ∃ c > 0, ∀ z ∈ corner r', c ≤ ‖f z‖ := by
  sorry

/-! ### Proposition 2 and Theorem 3: analytic core -/

/-- **Proposition 2, analytic core** (`n = 2`; p. 329, proof p. 345).  `X = div F`, `Y = div h`
with `h ∈ H^∞(D²)`.  The components of `X` (resp. `Y`) meeting `ϑ(T²)` form `X′ = div F′` (resp.
`Y′ = div h′`), the others `X″ = div F″` (resp. `Y″ = div h″`); the paper shows `X′ = Y′`.  Given
these factorizations, `F′ ∼ h′` on `D²`, and `F″`, `h″` zero-free on a corner, `X` is the divisor
of a bounded holomorphic function (`f = f₂ h / h₂`, `f₂`, `h₂` from `rudin`). -/
theorem prop2_core {F F' F'' h h' h'' : ℂ × ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z = F' z * F'' z)
    (hh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = h' z * h'' z)
    (hhb : IsBoundedHolomorphicOn h (ball 0 1)) (hh' : DifferentiableOn ℂ h' (ball 0 1))
    (hF'' : DifferentiableOn ℂ F'' (ball 0 1)) (hh'' : DifferentiableOn ℂ h'' (ball 0 1))
    (hX' : SameDivisorOn F' h' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF''r : ∀ z ∈ corner r, F'' z ≠ 0) (hh''r : ∀ z ∈ corner r, h'' z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f F (ball 0 1) := by
  sorry

/-- **Theorem 3, analytic core** (p. 330, proof pp. 345–346).  `X = div F`, `Y = div h` with
`h ∈ H^∞(D²)`.  The components of `X` meeting `Δ_r = {r < |z₁| = |z₂| < 1}` form `X′ = div F′`,
the others `X″ = div F″`; the paper shows that `X′` is a sub-divisor `Y′ = div h′` of `Y`,
`h = h′ h″`.  Given these factorizations, `F′ ∼ h′` on `D²` and `F″` zero-free on `Δ_r`, `X` is
contained (with multiplicities) in the divisor of a bounded holomorphic function `f`
(`f = f₂ h`, `f₂` from `theorem1`); precisely, `div f = X + Y″`: `f ∼ F h″` on `D²`.  (This
exact form is not trivial: `f = 0` is possible only if `F h″ ≡ 0`.  The paper's wording is
`theorem3_core'`.) -/
theorem theorem3_core {F F' F'' h h' h'' : ℂ × ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z = F' z * F'' z)
    (hh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = h' z * h'' z)
    (hhb : IsBoundedHolomorphicOn h (ball 0 1))
    (hF'' : DifferentiableOn ℂ F'' (ball 0 1))
    (hX' : SameDivisorOn F' h' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF''Δ : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ → F'' z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      SameDivisorOn f (fun z ↦ F z * h'' z) (ball 0 1) := by
  sorry

/-- A product `f₂ h` of holomorphic functions on `D²` with `f₂ (z₀) ≠ 0` and `h ≢ 0` is not
identically zero (identity theorem in `ℂ²`, via Osgood). -/
theorem exists_mul_ne_zero_of_ne_zero {f₂ h : ℂ × ℂ → ℂ} (hf₂ : DifferentiableOn ℂ f₂ (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ × ℂ) 1)
    (hf₂z₀ : f₂ z₀ ≠ 0) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) :
    ∃ z ∈ ball (0 : ℂ × ℂ) 1, f₂ z * h z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₁, hz₁, hz₁0⟩ := hh0
  have hev : h =ᶠ[𝓝 z₀] 0 := by
    have h1 : ∀ᶠ z in 𝓝 z₀, f₂ z ≠ 0 :=
      (hf₂.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)).eventually_ne hf₂z₀
    filter_upwards [h1, isOpen_ball.mem_nhds hz₀] with z hz hzD
    have := hcon z hzD
    simpa [hz] using this
  have hhan := analyticOnNhd_of_differentiableOn isOpen_ball hh
  exact hz₁0 (hhan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ × ℂ) 1).isPreconnected hz₀ hev hz₁)

/-- **Theorem 3, analytic core, in the paper's wording** (p. 330): with `Y = div h` a divisor
(`h ≢ 0`), `X` is contained in the divisor of a bounded holomorphic function `f ≢ 0`.  (From
`theorem3_core`: `f ∼ F h″` and `F h″ ∼ (F″ ⋅ unit) h`, which is `≢ 0` by
`exists_mul_ne_zero_of_ne_zero`.) -/
theorem theorem3_core' {F F' F'' h h' h'' : ℂ × ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z = F' z * F'' z)
    (hh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = h' z * h'' z)
    (hhb : IsBoundedHolomorphicOn h (ball 0 1)) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0)
    (hF'' : DifferentiableOn ℂ F'' (ball 0 1)) (hh'' : DifferentiableOn ℂ h'' (ball 0 1))
    (hX' : SameDivisorOn F' h' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF''Δ : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ → F'' z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, f z ≠ 0) ∧ DivisorLEOn F f (ball 0 1) := by
  obtain ⟨f, hf, u, hu, hu0, hfu⟩ := theorem3_core hF hh hhb hF'' hX' hr hF''Δ
  obtain ⟨v, hv, hv0, hF'v⟩ := hX'
  -- a point `z₀ = (ρ, ρ)` of `Δ_r`
  set ρ := (max r 0 + 1) / 2
  have hm1 : max r 0 < 1 := max_lt hr one_pos
  have hρ0 : 0 ≤ ρ := by have := le_max_right r 0; simp only [ρ]; linarith
  have hρr : r < ρ := by have := le_max_left r 0; simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  set z₀ : ℂ × ℂ := ((ρ : ℂ), (ρ : ℂ))
  have hz₀ : z₀ ∈ ball (0 : ℂ × ℂ) 1 := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    simp [z₀, abs_of_nonneg hρ0, hρ1]
  have hF''z₀ : F'' z₀ ≠ 0 := hF''Δ z₀ hz₀ (by simp [z₀, abs_of_nonneg hρ0, hρr]) rfl
  obtain ⟨z, hz, hz0⟩ := exists_mul_ne_zero_of_ne_zero (f₂ := fun z ↦ u z * v z * F'' z)
    ((hu.mul hv).mul hF'') hhb.1 hz₀
    (mul_ne_zero (mul_ne_zero (hu0 z₀ hz₀) (hv0 z₀ hz₀)) hF''z₀) hh0
  refine ⟨f, hf, ⟨z, hz, ?_⟩, ⟨fun z ↦ u z * h'' z, hu.mul hh'', fun z hz ↦ ?_⟩⟩
  · rw [hfu z hz]
    convert hz0 using 1
    dsimp only
    rw [hF z hz, hF'v z hz, hh z hz]
    ring
  · rw [hfu z hz]
    ring

end COC
