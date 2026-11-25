/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.OneVar
import CharpentierOrtegaCerda.Examples.LocalL2

/-!
# M12 — Examples of the introduction

Finite-area example (pp. 328–329) and Amar's example (Remark 2 after Theorem 3, pp. 330–331);
blueprint `M12_Examples.md`.

* The **Blaschke condition** for bounded holomorphic functions in the disc (`summable_blaschke`,
  with multiplicities; `summable_one_sub_norm_of_injective`, for distinct zeros), from Mathlib's
  Jensen formula.
* **Finite-area example**: no bounded holomorphic function on `D²` has zero set exactly
  `⋃ᵢ {z₁ + z₂ = 2aᵢ}` when `Σ (1 - |aᵢ|) = ∞` (`finiteArea_example`); restrict to the diagonal.
  Optional: two-sided bounds `√3 ε^{3/2} ≤ |D ∩ D(2a, 1)| ≤ 8 ε^{3/2}`, `ε = 1 - |a|`, for the
  planar lens whose area is half the area of `{z₁ + z₂ = 2a} ∩ D²`.
* **Amar's example**: the Bergman estimate, the bound `|k| ≤ 16 ‖f‖_{L²(D)}` for
  `k(z) = f((z₁ + z₂²)/2) (z₂² - z₁)²`, the zero set and divisor relations of `k` and
  `g(z) = f((z₁ + z₂²)/2)`, and the non-existence of a bounded `h` with `Z(h) = Z(g)` (set level
  and divisor level).  The existence of `f ∈ L²(D) ∩ H(D)` with non-Blaschke zeros is a
  hypothesis, not formalized.
* The infinite-area example (p. 329, [Ga, Thm 6.6]) is not formalized.

The `L²(D)` norm is that of Lebesgue measure on `ℂ`: `‖f‖²_{L²(D)} = ∫⁻_{D} |f|²`; statements
take an upper bound `L ≥ 0` of `‖f‖_{L²(D)}` (no junk values).
-/

open Metric Set Filter Topology MeasureTheory

namespace COC

/-! ### The Blaschke condition in the disc -/

/-- **Blaschke condition** (with multiplicities).  The zeros `a` of a bounded holomorphic function
`g` on the unit disc, counted with multiplicity, satisfy `Σ (1 - |a|) < ∞`.  (No hypothesis
`g ≢ 0` is needed: if `g ≡ 0` every `analyticOrderNatAt g a` is `0`.) -/
theorem summable_blaschke {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : ℝ}
    (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) :
    Summable (fun a : ball (0 : ℂ) 1 ↦ (analyticOrderNatAt g a : ℝ) * (1 - ‖(a : ℂ)‖)) := by
  sorry

/-- **Blaschke condition** for distinct zeros: if `g` is bounded, holomorphic and not identically
zero on the unit disc and vanishes at the distinct points `x i` of the disc, then
`Σ (1 - |x i|) < ∞`. -/
theorem summable_one_sub_norm_of_injective {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {C : ℝ} (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) (hne : ∃ w ∈ ball (0 : ℂ) 1, g w ≠ 0)
    {x : ℕ → ℂ} (hx : Function.Injective x) (hxD : ∀ i, x i ∈ ball (0 : ℂ) 1)
    (hx0 : ∀ i, g (x i) = 0) :
    Summable (fun i ↦ 1 - ‖x i‖) := by
  sorry

/-! ### The finite-area example (pp. 328–329) -/

/-- Core of the finite-area example: a bounded holomorphic function on `D²` vanishing at the points
`(aᵢ, aᵢ)` of the lines `z₁ + z₂ = 2aᵢ`, with `aᵢ` distinct and `Σ (1 - |aᵢ|) = ∞`, vanishes on the
whole diagonal. -/
theorem finiteArea_core {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hinj : Function.Injective a)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) {f : ℂ × ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn f (ball 0 1)) (hE : ∀ i, f (a i, a i) = 0) :
    ∀ w ∈ ball (0 : ℂ) 1, f (w, w) = 0 := by
  sorry

/-- **The finite-area example** (pp. 328–329).  If the `aᵢ ∈ D` are distinct and
`Σ (1 - |aᵢ|) = ∞`, no bounded holomorphic function on `D²` has zero set exactly
`E = ⋃ᵢ {z₁ + z₂ = 2aᵢ} ∩ D²`. -/
theorem finiteArea_example {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hinj : Function.Injective a)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) :
    ¬ ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | f z = 0} =
        ⋃ i, {z ∈ ball (0 : ℂ × ℂ) 1 | z.1 + z.2 = 2 * a i} := by
  sorry

/-- The finite-area example needs `Z(f) = E` (or `f(z, z) ≢ 0`), not just "`f` vanishes on `E`":
for `f ∈ L²(D) ∩ H(D)`, `F(z) = f((z₁ + z₂)/2) (z₁ - z₂)²` satisfies `|F| ≤ 16 ‖f‖_{L²(D)}` on `D²`
and vanishes on `{z₁ + z₂ = 2a}` for every zero `a` of `f` (Amar's mechanism; if the zeros of `f`
are not Blaschke, `F ≢ 0` is a bounded function vanishing on such an `E`, and `F(z, z) ≡ 0`). -/
theorem finiteArea_vanishing {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2)) :
    (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f ((z.1 + z.2) / 2) * (z.1 - z.2) ^ 2‖ ≤ 16 * L) ∧
      ∀ a : ℂ, f a = 0 → ∀ z : ℂ × ℂ, z.1 + z.2 = 2 * a →
        f ((z.1 + z.2) / 2) * (z.1 - z.2) ^ 2 = 0 := by
  sorry

/-- (Optional.)  Upper bound for the planar lens `D ∩ D(2a, 1)`, `|a| < 1`.  The piece
`{z₁ + z₂ = 2a} ∩ D²` of a complex line is the image of `{v : |a + v| < 1, |a - v| < 1}`, a
translate of this lens by `-a`, under `v ↦ (a + v, a - v)`, which multiplies areas by `2`. -/
theorem volume_ball_inter_ball_le {a : ℂ} (ha : ‖a‖ < 1) :
    volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) ≤ 8 * (1 - ‖a‖) ^ (3 / 2 : ℝ) := by
  sorry

/-- (Optional.)  Lower bound for the planar lens `D ∩ D(2a, 1)`, `|a| < 1`. -/
theorem le_volume_ball_inter_ball {a : ℂ} (ha : ‖a‖ < 1) :
    Real.sqrt 3 * (1 - ‖a‖) ^ (3 / 2 : ℝ) ≤ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) := by
  sorry

/-- (Optional.)  "`E` has finite area": if `Σ (1 - |aᵢ|)^{3/2} < ∞`, the areas of the lenses are
summable. -/
theorem summable_volume_ball_inter_ball {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hsum : Summable (fun i ↦ (1 - ‖a i‖) ^ (3 / 2 : ℝ))) :
    Summable (fun i ↦ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a i) 1)) := by
  sorry

/-! ### Amar's example (Remark 2 after Theorem 3, pp. 330–331) -/

/-- **Bergman's estimate** ([Ru2, Thm 7.2.5]; p. 330): for `f` holomorphic on `D` with
`‖f‖_{L²(D)} ≤ L`, `|f(z)| ≤ 4 L (1 - |z|²)⁻¹`.  (From
`π (1 - |z|)² |f(z)|² ≤ ∫_{D(z, 1-|z|)} |f|²`; the sharp constant is `π^{-1/2}`.) -/
theorem bergman_estimate {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 4 * L / (1 - ‖z‖ ^ 2) := by
  sorry

/-- Amar's example: `|k(z)| ≤ 16 ‖f‖_{L²(D)}` on `D²` for `k(z) = f((z₁ + z₂²)/2) (z₂² - z₁)²`
(p. 330; `|z₂² - z₁|² ≤ 4 (1 - |(z₁ + z₂²)/2|²)` by the parallelogram law). -/
theorem amar_norm_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) 1) :
    ‖f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2‖ ≤ 16 * L := by
  sorry

/-- Amar's example: for `f ∈ L²(D) ∩ H(D)`, `k` is a bounded holomorphic function on `D²`. -/
theorem amar_isBoundedHolomorphicOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hL2 : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≠ ⊤) :
    IsBoundedHolomorphicOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
      (ball 0 1) := by
  sorry

/-- Amar's example: `Z(k) = V ∪ {z₂² = z₁}` as sets, `V = Z(g)`. -/
theorem amar_zeroSet (f : ℂ → ℂ) :
    {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2 = 0} =
      {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0} ∪
        {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 = z.1} := by
  sorry

/-- Amar's example: `V ⊂ Z(k)` with multiplicities (`div g ≤ div k`). -/
theorem amar_divisorLE (f : ℂ → ℂ) :
    DivisorLEOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2))
      (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2) (ball 0 1) := by
  sorry

/-- Amar's example: `div k = div g` outside `{z₂² = z₁}`. -/
theorem amar_sameDivisorOn (f : ℂ → ℂ) :
    SameDivisorOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
      (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2)) {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1} := by
  sorry

/-- Amar's example: `Δ_r = {r < |z₁| = |z₂| < 1}` (`r ≥ 0`) does not meet `{z₂² = z₁}`, so
`div g` and `div k` agree on a neighbourhood of `Δ_r` (the hypothesis of Theorem 3). -/
theorem amar_Delta_subset {r : ℝ} (hr : 0 ≤ r) :
    {z ∈ ball (0 : ℂ × ℂ) 1 | r < ‖z.1‖ ∧ ‖z.1‖ = ‖z.2‖} ⊆
      {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1} := by
  sorry

/-- Amar's example, **set level** (p. 330): if `f ≢ 0` vanishes at distinct points `aᵢ ∈ D` with
`Σ (1 - |aᵢ|) = ∞`, no bounded holomorphic `h` on `D²` has `Z(h) = Z(g)`, `g = f((z₁ + z₂²)/2)`.
(`H(ξ) = h(ξ², ξ)` is bounded on `D` and vanishes at `±√aᵢ`.) -/
theorem amar_not_zeroSet {f : ℂ → ℂ} (hf0 : ∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) {a : ℕ → ℂ}
    (hinj : Function.Injective a) (haD : ∀ i, a i ∈ ball (0 : ℂ) 1) (ha0 : ∀ i, f (a i) = 0)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) :
    ¬ ∃ h : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn h (ball 0 1) ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | h z = 0} =
        {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0} := by
  sorry

/-- Amar's example, **divisor level**: if the zeros of `f ∈ H(D)`, counted with multiplicity, do
not satisfy the Blaschke condition, the divisor of `g = f((z₁ + z₂²)/2)` is not the divisor of a
bounded holomorphic function on `D²`. -/
theorem amar_not_divisor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hB : ¬ Summable (fun a : ball (0 : ℂ) 1 ↦
      (analyticOrderNatAt f a : ℝ) * (1 - ‖(a : ℂ)‖))) :
    ¬ ∃ h : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn h (ball 0 1) ∧
      SameDivisorOn h (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2)) (ball 0 1) := by
  sorry

end COC
