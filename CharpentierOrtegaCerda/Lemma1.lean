/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Basic
import CharpentierOrtegaCerda.OneVar

/-!
# M05 — Lemma 1

Constancy of the slice counts along the curve of tori (blueprint `M05_Lemma1.md`).

Let `h` be holomorphic on the bidisc and suppose that `h` has no zeros on the tori
`T_t = T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`.  The number of zeros of the slice `h(·, c)` in the
disc `D_{η₁(t)}` is locally constant in `(t, c)` near `{(t, c) : t ∈ [0,1), |c| = η₂(t)}`
(argument principle, `COC.eventually_zeroCount_eq`), and this parameter set is preconnected
(image of `[0, 1) × ℝ` under `(t, θ) ↦ (t, η₂(t) e^{iθ})`), so the count is a constant `M`.
The second count `N` is obtained by applying the same result to `h ∘ Prod.swap`.  The
neighbourhood `U` of the torus is the product of the interiors of the two sets where the counts
take the values `M`, `N`, intersected with the bidisc.

Degenerate radii `η_i(t) = 0` need no special treatment: `eventually_zeroCount_eq` allows
`ρ₀ = 0` (the zero count in a disc of radius `0` is `0`).

## Main statements

* `COC.eventually_zeroCount_fst_eq`: local constancy of the first count in `(t, c)`.
* `COC.zeroCount_fst_eq_of_mem_torus`: the first count is constant on the curve of tori.
* `COC.lemma1`: Lemma 1 (p. 331), divisor form.
-/

open Metric Set Filter Topology

namespace COC

/-! ### Symmetry -/

/-- The hypotheses on the radii are symmetric in `η₁, η₂`. -/
theorem IsRadiusCurve.swap {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) : IsRadiusCurve η₂ η₁ := by
  sorry

/-- If `h` avoids the tori `T_{η₁(t)} × T_{η₂(t)}`, then `h ∘ Prod.swap` avoids the tori
`T_{η₂(t)} × T_{η₁(t)}`. -/
theorem AvoidsTori.swap {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ} (hE : AvoidsTori h η₁ η₂) :
    AvoidsTori (fun z : ℂ × ℂ ↦ h z.swap) η₂ η₁ := by
  sorry

/-- `h ∘ Prod.swap` is holomorphic on the bidisc if `h` is (`differentiableOn_comp_swap` and
`preimage_swap_ball` of `Basic.lean`). -/
theorem differentiableOn_comp_swap_ball {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ h z.swap) (ball 0 1) := by
  sorry

/-! ### Local constancy and constancy of the first count -/

/-- **Local constancy of the first slice count along the curve of tori.**  For `t₀ ∈ [0, 1)` and
`|c₀| = η₂(t₀)`, the number of zeros of `h(·, c)` in `D_{η₁(t)}` equals that of `h(·, c₀)` in
`D_{η₁(t₀)}` for `(t, c)` close to `(t₀, c₀)` with `t ∈ [0, 1)`.  (From `eventually_zeroCount_eq`
composed with `(t, c) ↦ (c, η₁(t))`.) -/
theorem eventually_zeroCount_fst_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) {c₀ : ℂ} (hc₀ : ‖c₀‖ = η₂ t₀) :
    ∀ᶠ p in 𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t₀, c₀),
      zeroCount (fun w ↦ h (w, p.2)) (η₁ p.1) = zeroCount (fun w ↦ h (w, c₀)) (η₁ t₀) := by
  sorry

/-- **The first slice count is constant on the curve of tori**: for `t ∈ [0, 1)` and
`|c| = η₂(t)` it equals its value at `t = 0`, `c = η₂(0)`.  (Preconnectedness of
`[0, 1) × ℝ` and `IsPreconnected.constant`.) -/
theorem zeroCount_fst_eq_of_mem_torus {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {c : ℂ} (hc : ‖c‖ = η₂ t) :
    zeroCount (fun w ↦ h (w, c)) (η₁ t) = zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0) := by
  sorry

/-- The first slice count keeps its constant value near each point of the circle
`|c| = η₂(t)`, for fixed `t`. -/
theorem eventually_zeroCount_fst_eq_of_mem_torus {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂)
    (hE : AvoidsTori h η₁ η₂) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {c : ℂ} (hc : ‖c‖ = η₂ t) :
    ∀ᶠ c' in 𝓝 c,
      zeroCount (fun w ↦ h (w, c')) (η₁ t) = zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0) := by
  sorry

/-! ### Lemma 1 -/

/-- **Lemma 1** (p. 331, divisor form).  Under the hypotheses of Theorem 1 the numbers of zeros of
the slices, `∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂) = M` and `∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂) = N`, do not depend on
`t` nor on `z` in a neighbourhood `ϑ_t` of the torus `T_{η₁(t)} × T_{η₂(t)}`. -/
theorem lemma1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ M N : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ torus (η₁ t) (η₂ t) ⊆ U ∧
      U ⊆ ball 0 1 ∧ ∀ z ∈ U, zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M ∧
        zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N := by
  sorry

end COC
