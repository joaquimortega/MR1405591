/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.OneVar.Jensen

/-!
# M03 — Local constancy of the zero counts of slices

Blueprint `M03_OneVar.md`, §3.6.  The number of zeros of the slice `h(·, c)` in `D_ρ` is locally
constant in `(c, ρ)` near a point `(c₀, ρ₀)` such that `h(·, c₀)` has no zeros on `|w| = ρ₀`.

The proof does not use the argument principle (which would need the joint continuity of
`∂h/∂z₁`): the radius is moved across a zero-free annulus combinatorially
(`zeroCount_eq_of_forall_ne_zero`), and at a fixed pair of radii the zero count is
`(A₂(c) - A₁(c)) / log (ρ₂/ρ₁)` (Jensen on the annulus), where `A_i(c)` is the circle mean of
`log |h(·, c)|` over `|w| = ρ_i`, a continuous function of `c`.
-/

open Metric Set Filter Topology

namespace COC

/-- **Tube lemma** for the closed disc `{|w| ≤ ρ₀} × {c₀}` and the circle `{|w| = ρ₀} × {c₀}`. -/
theorem exists_tube {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hh : ContinuousOn h U)
    {c₀ : ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U)
    (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∃ δ > 0, δ < ρ₀ ∧ (∀ w c : ℂ, ‖w‖ ≤ ρ₀ + δ → ‖c - c₀‖ ≤ δ → (w, c) ∈ U) ∧
      ∀ w c : ℂ, ρ₀ - δ ≤ ‖w‖ → ‖w‖ ≤ ρ₀ + δ → ‖c - c₀‖ ≤ δ → h (w, c) ≠ 0 := by
  sorry

/-- **Local constancy of the zero count of a slice.**  Let `h` be holomorphic on an open set
`U ⊆ ℂ × ℂ`, `ρ₀ : ℝ`, and suppose the closed disc `{|w| ≤ ρ₀} × {c₀}` lies in `U` and `h` has
no zeros on the circle `{|w| = ρ₀} × {c₀}`.  Then for `(c, ρ)` close to `(c₀, ρ₀)`
the slice `h(·, c)` has as many zeros in `D_ρ` as `h(·, c₀)` in `D_{ρ₀}`. -/
theorem eventually_zeroCount_eq {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀),
      zeroCount (fun w ↦ h (w, p.1)) p.2 = zeroCount (fun w ↦ h (w, c₀)) ρ₀ := by
  sorry

/-- Local constancy of the zero count of the slices in the second variable. -/
theorem eventually_zeroCount_eq_snd {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (c₀, w) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (c₀, w) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀),
      zeroCount (fun w ↦ h (p.1, w)) p.2 = zeroCount (fun w ↦ h (c₀, w)) ρ₀ :=
  eventually_zeroCount_eq (h := fun z ↦ h z.swap) (hU.preimage continuous_swap)
    (differentiableOn_comp_swap hh) hsub hne

end COC
