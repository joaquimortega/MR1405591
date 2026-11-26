# M04 — Laurent projections and logarithms on products of annuli

Paper: none directly. This module provides the tools that replace the paper's proof of Lemma 3
(journal pp. 334–340, TeX lines 520–920: Andersson's minimal-`L²(T²)` solution operator, the
Szegő projection, Stokes' formula on `Δ = {|ξ₁| = |ξ₂|}`). The new argument is in
`M07_Lemma3.md` §3.

Lean files: `CharpentierOrtegaCerda/Laurent.lean` (umbrella: imports only) and
`CharpentierOrtegaCerda/Laurent/{Parametric,Projection,TwoVar,Log}.lean`.

Depends on:
- M01 `COC.differentiableOn_of_separately` (Osgood). It is used only in
  `differentiableOn_circleAverage_prod`.
- M00 `COC.torus`.
- Mathlib (the names listed in §4 were checked with `#check` on Mathlib v4.36.0; generic
  calculus/topology names in the steps, e.g. `isOpen_lt`, `DifferentiableOn.div`, are standard).

Used by: M07 (`Lemma3.lean`, `Lemma3/Slice.lean`), and through them M08.

Status of the scaffold: `Laurent/Parametric.lean` is **fully proved** (modulo the Osgood contract),
and so are five lemmas of `Laurent/Log.lean` (`isDiscrete_range_int_mul_two_pi_I`,
`exists_int_of_exp_eq`, `int_eq_zero_of_norm_lt`, `differentiableAt_of_continuousAt_of_exp`,
`exists_log_of_convex`). Every other statement is `sorry`.

## 1. What the paper does, and what replaces it

**The paper's route (pp. 334–341).** `S` is the Szegő projection `L²(T²) → H²(T²)`,
`S̄φ = conj (S conj φ)`, `S⁰φ = (Sφ)(0)`, and `Π = S + S̄ − S⁰` is the projection onto pluriharmonic
boundary values. The minimal solution is `M(θ) = u − Πu` (eq. (7), T 581–584), written with the
one-variable kernels (8)–(10) (T 640–681) and then modified by pluriharmonic functions, using
Stokes on `{|ξ₂| < |ξ₁|}` and `{|ξ₁| < |ξ₂|}` ((11)–(22), T 712–905). The result is `M̃(θ)`.

**Laurent dictionary.** On `T²` write `φ = Σ φ̂(j,k) z₁^j z₂^k`. The one-variable projections
`P_i⁺` keep the terms with `j ≥ 0` (resp. `k ≥ 0`); the `P_i⁻` keep `j < 0` (resp. `k < 0`).
Then `S = P₁⁺P₂⁺` on boundary values, `S̄` keeps the terms with `j, k ≤ 0`, and `I − Π` keeps the
mixed-sign terms. For a holomorphic `Φ` on a product of annuli these projections are Cauchy
integrals over circles **inside the domain**, so no boundary regularity is needed. That is the
reason to use them instead of `L²(T²)` theory.

**What this module provides.**
1. Parametric circle averages (`Parametric.lean`): continuity, and one- and two-variable
   holomorphy of `z ↦ ∮ f(z, ξ) dσ(ξ)`.
2. One-variable projections (`Projection.lean`): `lplus ρ F`, `lminus ρ F` as circle averages;
   Cauchy's formula on an annulus `F = P⁺F + P⁻F`; `P⁻F = 0` for `F` holomorphic on a disc;
   `P⁻F = F` for `F` holomorphic outside a disc with `F → 0` at `∞`; radius independence of circle
   means.
3. Two-variable projections (`TwoVar.lean`): `lplus₁`, `lplus₂`, `lminus₁`, `lminus₂`; the identity
   `Φ − P₁⁻Φ − P₂⁻Φ = P₁⁺P₂⁺Φ − P₁⁻P₂⁻Φ` on `ρ < |z_i| < ρ'`; the reflected term `reflectMinus`;
   the value `P₁⁺P₂⁺Φ(0)` = mean of `Φ` over `T²`.
4. Logarithms (`Log.lean`): a holomorphic log on convex sets; `w^k` has no log on a circle unless
   `k = 0`; `H = z₁^m z₂^n e^Φ` on a product of annuli.

### 1.1 Design choices and the alternatives considered

1. **Definition of the projections: circle averages vs `∮`.** Chosen: `Real.circleAverage` of
   `ξ/(ξ−w)·F` (resp. `ξ/(w−ξ)·F`). Reasons:
   - It has the same shape as `COC.torusAverage`, so `P₁⁺P₂⁺Φ(0)` *is* an iterated circle mean
     (M04 step 20, M07 normalization) with no conversion.
   - `conj` and `Re` commute with it through `intervalIntegral_conj` and
     `ContinuousLinearMap.circleAverage_comp_comm`.
   - One generic parametric lemma (`Parametric.lean`) covers every holomorphy claim.

   The `∮` form, needed for Mathlib's Cauchy theorems, is recovered once
   (`lplus_eq_circleIntegral`) via `Real.circleAverage_eq_circleIntegral`. Defining via `∮`
   instead would need the converse conversion at every mean value and every `Re`/`conj` step.
2. **Logarithm: descend from the strips vs work on the universal cover throughout.** Chosen:
   descent.
   - On the cover `S` (product of strips) the projections become Fourier projections in `Im w`.
     This would require redoing the annulus Cauchy formula in strip coordinates, losing Mathlib's
     circle API.
   - The frozen statement of `lemma3` is phrased with `torusAverage` and points of `T²`, so one
     would have to come back to `ℂ × ℂ` anyway.
   - The descent costs one local lemma (step 27, ~80 lines).
3. **Avoiding the 2D logarithm.** Rejected, for three reasons:
   - (a) *Slice-wise logs* `log H(·, z₂)` with constants chosen continuously in `z₂` is a
     parametric covering-space argument, harder than the 2D one that Mathlib already provides
     (`Complex.exists_continuousOn_eqOn_exp_comp` on the convex strip product).
   - (b) *Working with `∂₁H/H`, `∂₂H/H`* (single-valued, no log). These determine `P₁⁻Φ`,
     `P₂⁻Φ`, `P₁⁻P₂⁻Φ`, but `P₁⁺P₂⁺Φ` only up to the constant term, and rebuilding `G` needs
     primitives of Laurent parts; more code.
   - (c) *A real-variable Herglotz formula for* `log|H| − Σ log|z₁ − a| − Σ log|z₂ − b|`. Proving
     that its mixed Fourier coefficients vanish is exactly the Laurent argument again.

   With the 2D log the only topology needed is the Mathlib lifting on a convex set plus periods
   (steps 21–28).
4. **Parametric holomorphy: dominated differentiation vs Cauchy + Fubini.** Chosen: dominated
   differentiation with Cauchy estimates (proved, step 2). Cauchy + Fubini (the Cauchy formula in
   the parameter, swap, then `hasFPowerSeriesOn_cauchy_integral`) is a working fallback but needs
   more scalar bookkeeping.
5. **No Fubini anywhere** (see §2 conventions). This removes the "commutation by Fubini" lemmas
   that README §3.3 planned.

## 2. Formal statements

Conventions:
- `Real.circleAverage f c R = (2π)⁻¹ • ∫ θ in 0..2π, f (circleMap c R θ)`.
- `ball (0 : ℂ × ℂ) r` is the polydisc `D_r × D_r` (sup norm).
- `annulus r₁ r₂ = {r₁ < |w| < r₂}`.
- Iterated projections are always nested **outer = variable 1, inner = variable 2**, the order of
  `COC.torusAverage`. With this convention **no change of the order of integration (Fubini) is
  needed anywhere**. (README §3.3 mentions "they commute by Fubini"; that is not needed.)

`CharpentierOrtegaCerda/Laurent/Parametric.lean`:

```lean
theorem continuousOn_circleAverage {X : Type*} [TopologicalSpace X] {f : X → ℂ → ℂ}
    {U : Set X} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ContinuousOn (fun p : X × ℂ ↦ f p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ)) :
    ContinuousOn (fun x ↦ Real.circleAverage (f x) 0 ρ) U

theorem differentiableOn_circleAverage {f : ℂ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hc : ContinuousOn (fun p : ℂ × ℂ ↦ f p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ))
    (hd : ∀ ξ ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z ↦ f z ξ) U) :
    DifferentiableOn ℂ (fun z ↦ Real.circleAverage (f z) 0 ρ) U

theorem differentiableOn_circleAverage_prod {f : ℂ × ℂ → ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ContinuousOn (fun p : (ℂ × ℂ) × ℂ ↦ f p.1 p.2) (U ×ˢ sphere (0 : ℂ) ρ))
    (hd : ∀ ξ ∈ sphere (0 : ℂ) ρ, DifferentiableOn ℂ (fun z ↦ f z ξ) U) :
    DifferentiableOn ℂ (fun z ↦ Real.circleAverage (f z) 0 ρ) U

theorem differentiableOn_circleAverage_circleAverage {f : ℂ × ℂ → ℂ → ℂ → ℂ}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hc : ContinuousOn (fun p : (ℂ × ℂ) × ℂ × ℂ ↦ f p.1 p.2.1 p.2.2)
      (U ×ˢ (sphere (0 : ℂ) ρ₁ ×ˢ sphere (0 : ℂ) ρ₂)))
    (hd : ∀ ξ₁ ∈ sphere (0 : ℂ) ρ₁, ∀ ξ₂ ∈ sphere (0 : ℂ) ρ₂,
      DifferentiableOn ℂ (fun z ↦ f z ξ₁ ξ₂) U) :
    DifferentiableOn ℂ
      (fun z ↦ Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (f z ξ₁) 0 ρ₂) 0 ρ₁) U
```

`CharpentierOrtegaCerda/Laurent/Projection.lean`:

```lean
def annulus (r₁ r₂ : ℝ) : Set ℂ :=
  {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂}

noncomputable def lplus (ρ : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ξ ↦ ξ / (ξ - w) * F ξ) 0 ρ

noncomputable def lminus (ρ : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ξ ↦ ξ / (w - ξ) * F ξ) 0 ρ

theorem isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂)

theorem mem_annulus {r₁ r₂ : ℝ} {w : ℂ} : w ∈ annulus r₁ r₂ ↔ r₁ < ‖w‖ ∧ ‖w‖ < r₂

theorem sphere_subset_annulus {r₁ r₂ ρ : ℝ} (h₁ : r₁ < ρ) (h₂ : ρ < r₂) :
    sphere (0 : ℂ) ρ ⊆ annulus r₁ r₂

theorem lplus_eq_circleIntegral {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℂ) (w : ℂ) :
    lplus ρ F w = (2 * π * I)⁻¹ • ∮ ξ in C(0, ρ), (ξ - w)⁻¹ • F ξ

theorem lminus_eq_neg_circleIntegral {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℂ) (w : ℂ) :
    lminus ρ F w = -((2 * π * I)⁻¹ • ∮ ξ in C(0, ρ), (ξ - w)⁻¹ • F ξ)

theorem lplus_zero {ρ : ℝ} (hρ : ρ ≠ 0) (F : ℂ → ℂ) :
    lplus ρ F 0 = Real.circleAverage F 0 ρ

theorem lplus_congr {ρ : ℝ} {F G : ℂ → ℂ} (h : EqOn F G (sphere 0 |ρ|)) (w : ℂ) :
    lplus ρ F w = lplus ρ G w

theorem lminus_congr {ρ : ℝ} {F G : ℂ → ℂ} (h : EqOn F G (sphere 0 |ρ|)) (w : ℂ) :
    lminus ρ F w = lminus ρ G w

theorem lplus_add {ρ : ℝ} (hρ : 0 ≤ ρ) {F G : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 ρ))
    (hG : ContinuousOn G (sphere 0 ρ)) {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    lplus ρ (fun ξ ↦ F ξ + G ξ) w = lplus ρ F w + lplus ρ G w

theorem lminus_add {ρ : ℝ} (hρ : 0 ≤ ρ) {F G : ℂ → ℂ} (hF : ContinuousOn F (sphere 0 ρ))
    (hG : ContinuousOn G (sphere 0 ρ)) {w : ℂ} (hw : ‖w‖ ≠ ρ) :
    lminus ρ (fun ξ ↦ F ξ + G ξ) w = lminus ρ F w + lminus ρ G w

theorem differentiableOn_lplus {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 ρ)) : DifferentiableOn ℂ (lplus ρ F) (ball 0 ρ)

theorem differentiableOn_lminus {ρ : ℝ} (hρ : 0 ≤ ρ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (sphere 0 ρ)) :
    DifferentiableOn ℂ (lminus ρ F) {w | ρ < ‖w‖}

theorem lplus_add_lminus {F : ℂ → ℂ} {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 ≤ r₁) (h₁ : r₁ < ρ)
    (h₂ : ρ' < r₂) (hF : DifferentiableOn ℂ F (annulus r₁ r₂)) {w : ℂ} (hρw : ρ < ‖w‖)
    (hwρ' : ‖w‖ < ρ') :
    lplus ρ' F w + lminus ρ F w = F w

theorem lminus_eq_zero {F : ℂ → ℂ} {r ρ : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hF : DifferentiableOn ℂ F (ball 0 r)) {w : ℂ} (hw : ρ < ‖w‖) :
    lminus ρ F w = 0

theorem lminus_eq_self {F : ℂ → ℂ} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ)
    (hF : DifferentiableOn ℂ F {w | r < ‖w‖}) (hlim : Tendsto F (cocompact ℂ) (𝓝 0)) {w : ℂ}
    (hw : ρ < ‖w‖) :
    lminus ρ F w = F w

theorem circleAverage_eq_of_annulus {F : ℂ → ℂ} {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ₁) (h₁' : ρ₁ < r₂) (h₂ : r₁ < ρ₂) (h₂' : ρ₂ < r₂)
    (hF : DifferentiableOn ℂ F (annulus r₁ r₂)) :
    Real.circleAverage F 0 ρ₁ = Real.circleAverage F 0 ρ₂
```

`CharpentierOrtegaCerda/Laurent/TwoVar.lean`:

```lean
noncomputable def lplus₁ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lplus ρ (fun ξ ↦ Φ (ξ, z.2)) z.1

noncomputable def lplus₂ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lplus ρ (fun ξ ↦ Φ (z.1, ξ)) z.2

noncomputable def lminus₁ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lminus ρ (fun ξ ↦ Φ (ξ, z.2)) z.1

noncomputable def lminus₂ (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  lminus ρ (fun ξ ↦ Φ (z.1, ξ)) z.2

noncomputable def reflKernel (z ξ : ℂ) : ℂ :=
  z * conj ξ / (1 - z * conj ξ)

noncomputable def reflectMinus (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  Real.circleAverage (fun ξ₁ ↦ Real.circleAverage
    (fun ξ₂ ↦ reflKernel z.1 ξ₁ * reflKernel z.2 ξ₂ * conj (Φ (ξ₁, ξ₂))) 0 ρ) 0 ρ

theorem differentiableOn_lplus₂_left {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z₂ : ℂ} (hz₂ : ‖z₂‖ ≠ ρ) :
    DifferentiableOn ℂ (fun ξ ↦ lplus₂ ρ Φ (ξ, z₂)) (annulus r₁ r₂)

theorem differentiableOn_lminus₂_left {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z₂ : ℂ} (hz₂ : ‖z₂‖ ≠ ρ) :
    DifferentiableOn ℂ (fun ξ ↦ lminus₂ ρ Φ (ξ, z₂)) (annulus r₁ r₂)

theorem sub_lminus₁_sub_lminus₂ {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 ≤ r₁)
    (h₁ : r₁ < ρ) (h₂ : ρ' < r₂) (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    {z : ℂ × ℂ} (hz₁ : ρ < ‖z.1‖) (hz₁' : ‖z.1‖ < ρ') (hz₂ : ρ < ‖z.2‖) (hz₂' : ‖z.2‖ < ρ') :
    Φ z - lminus₁ ρ Φ z - lminus₂ ρ Φ z =
      lplus₁ ρ' (lplus₂ ρ' Φ) z - lminus₁ ρ (lminus₂ ρ Φ) z

theorem differentiableOn_lplus₁_lplus₂ {Φ : ℂ × ℂ → ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) ρ' ×ˢ sphere (0 : ℂ) ρ')) :
    DifferentiableOn ℂ (lplus₁ ρ' (lplus₂ ρ' Φ)) (ball 0 ρ')

theorem differentiableOn_reflectMinus {Φ : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) ρ ×ˢ sphere (0 : ℂ) ρ)) :
    DifferentiableOn ℂ (reflectMinus ρ Φ) (ball 0 ρ⁻¹)

theorem reflectMinus_zero (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) : reflectMinus ρ Φ 0 = 0

theorem reflectMinus_eq_conj (ρ : ℝ) (Φ : ℂ × ℂ → ℂ) {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    reflectMinus ρ Φ z = conj (lminus₁ ρ (lminus₂ ρ Φ) z)

theorem lplus₁_lplus₂_zero {Φ : ℂ × ℂ → ℂ} {r₁ r₂ ρ' : ℝ} (hr₁ : 0 ≤ r₁) (h1 : r₁ < 1)
    (h1' : 1 < r₂) (hρ' : r₁ < ρ') (hρ'' : ρ' < r₂)
    (hΦ : DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂)) :
    lplus₁ ρ' (lplus₂ ρ' Φ) 0 =
      Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1) 0 1
```

`CharpentierOrtegaCerda/Laurent/Log.lean`:

```lean
theorem isDiscrete_range_int_mul_two_pi_I :
    IsDiscrete (range (fun n : ℤ ↦ (n : ℂ) * (2 * π * I)))

theorem exists_int_of_exp_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f g : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfg : ∀ x ∈ S, exp (f x) = exp (g x)) :
    ∃ n : ℤ, ∀ x ∈ S, f x = g x + n * (2 * π * I)

theorem int_eq_zero_of_norm_lt {n : ℤ} (h : ‖(n : ℂ) * (2 * π * I)‖ < 2 * π) : n = 0

theorem differentiableAt_of_continuousAt_of_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ψ : E → ℂ} {x : E} (hc : ContinuousAt Ψ x)
    (hd : DifferentiableAt ℂ (fun y ↦ exp (Ψ y)) x) : DifferentiableAt ℂ Ψ x

theorem exists_log_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hUo : IsOpen U) (hUc : Convex ℝ U) {K : E → ℂ} (hK : DifferentiableOn ℂ K U)
    (hK0 : ∀ x ∈ U, K x ≠ 0) :
    ∃ Ψ : E → ℂ, DifferentiableOn ℂ Ψ U ∧ ∀ x ∈ U, exp (Ψ x) = K x

theorem eq_zero_of_exp_eq_zpow {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {k : ℤ}
    (hg : ContinuousOn g (sphere 0 ρ)) (h : ∀ w ∈ sphere (0 : ℂ) ρ, exp (g w) = w ^ k) :
    k = 0

def stripProd (a b : ℝ) : Set (ℂ × ℂ) :=
  {w | a < w.1.re ∧ w.1.re < b ∧ a < w.2.re ∧ w.2.re < b}

theorem isOpen_stripProd (a b : ℝ) : IsOpen (stripProd a b)

theorem convex_stripProd (a b : ℝ) : Convex ℝ (stripProd a b)

theorem exists_periods {Ψ : ℂ × ℂ → ℂ} {a b : ℝ} (hΨ : ContinuousOn Ψ (stripProd a b))
    (h₁ : ∀ w ∈ stripProd a b, exp (Ψ (w.1 + 2 * π * I, w.2)) = exp (Ψ w))
    (h₂ : ∀ w ∈ stripProd a b, exp (Ψ (w.1, w.2 + 2 * π * I)) = exp (Ψ w)) :
    ∃ m n : ℤ, ∀ w ∈ stripProd a b, Ψ (w.1 + 2 * π * I, w.2) = Ψ w + m * (2 * π * I) ∧
      Ψ (w.1, w.2 + 2 * π * I) = Ψ w + n * (2 * π * I)

theorem differentiableOn_comp_log_of_periodic {Ψ : ℂ × ℂ → ℂ} {a b : ℝ}
    (hΨ : DifferentiableOn ℂ Ψ (stripProd a b))
    (h₁ : ∀ w ∈ stripProd a b, Ψ (w.1 + 2 * π * I, w.2) = Ψ w)
    (h₂ : ∀ w ∈ stripProd a b, Ψ (w.1, w.2 + 2 * π * I) = Ψ w) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ Ψ (log z.1, log z.2))
      (annulus (Real.exp a) (Real.exp b) ×ˢ annulus (Real.exp a) (Real.exp b))

theorem exists_log_prod_annulus {H : ℂ × ℂ → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hH : DifferentiableOn ℂ H (annulus r₁ r₂ ×ˢ annulus r₁ r₂))
    (hne : ∀ z ∈ annulus r₁ r₂ ×ˢ annulus r₁ r₂, H z ≠ 0) :
    ∃ m n : ℤ, ∃ Φ : ℂ × ℂ → ℂ, DifferentiableOn ℂ Φ (annulus r₁ r₂ ×ˢ annulus r₁ r₂) ∧
      ∀ z ∈ annulus r₁ r₂ ×ˢ annulus r₁ r₂, H z = z.1 ^ m * z.2 ^ n * exp (Φ z)
```

How each formalizes the plan (README §3.3):
- `lplus ρ F w = (2πi)⁻¹ ∮_{|ξ|=ρ} F(ξ)/(ξ−w) dξ` and `lminus ρ F w = −(same)`. Because of
  `dξ = iξ dθ`, both are circle averages of `ξ/(ξ−w)·F` and `ξ/(w−ξ)·F`; see
  `lplus_eq_circleIntegral`.
- `lplus₁ ρ Φ z` applies `lplus` to `ξ ↦ Φ(ξ, z₂)` at `z₁`; the others are analogous.
- `reflectMinus ρ Φ z = conj (P₁⁻P₂⁻Φ (1/z̄₁, 1/z̄₂))`, written as a torus integral. In this form
  it is visibly holomorphic on `D_{1/ρ}²` and vanishes at `0`. At `z_i = 0` the expression with
  `1/z̄` would be meaningless.

## 3. Detailed proofs

Throughout: `c θ := circleMap 0 ρ θ = ρ e^{iθ}`, `circleMap_mem_sphere 0 hρ θ : c θ ∈ sphere 0 ρ`
(for `0 ≤ ρ`), and `range_circleMap : range (circleMap c R) = sphere c |R|`.

### 3.1 `Parametric.lean` (done)

1. `continuousOn_circleAverage` (**proved**).
   - Rewrite with `continuousOn_iff_continuous_domRestrict`.
   - On the subtype `U × ℝ`, `(x, θ) ↦ f x (c θ)` is continuous: compose `hf` with
     `(x, θ) ↦ (x, c θ)`.
   - Apply `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, then
     `.const_smul (2π)⁻¹`.
   - The interval-integral lemma needs **global** continuity in `θ`. That holds because `c θ` lies
     on the circle for every `θ`; no `projIcc` is needed.
2. `differentiableOn_circleAverage` (**proved**; dominated differentiation).
   - Fix `z₀ ∈ U`. Choose `r` with `closedBall z₀ (2r) ⊆ U`.
   - Let `C` bound `|f|` on the compact set `closedBall z₀ (2r) × sphere 0 ρ`
     (`IsCompact.exists_bound_of_continuousOn`).
   - For `z ∈ ball z₀ r`, the Cauchy estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`
     with `DifferentiableOn.diffContOnCl_ball`) gives `|∂_z f(z, c θ)| ≤ C/r`.
   - The derivative is a.e.-strongly measurable in `θ`: it is the pointwise limit of the slopes
     at `z₀ + r/(n+2)`, which are continuous in `θ` (`aestronglyMeasurable_of_tendsto_ae`,
     `hasDerivAt_iff_tendsto_slope`).
   - Conclude with `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
   - (A fallback route, not needed: the Cauchy formula in `z` plus Fubini, then
     `hasFPowerSeriesOn_cauchy_integral`.)
3. `differentiableOn_circleAverage_prod` (**proved**).
   - Apply `COC.differentiableOn_of_separately`. Continuity comes from step 1.
   - For holomorphy in `z₁` at `z`, apply step 2 on the open slice `{w | (w, z₂) ∈ U}` with the
     integrand `(w, ξ) ↦ f (w, z₂) ξ`; the variable `z₂` is symmetric.
   - Write the inner maps explicitly in `hc.comp (Continuous.continuousOn (by fun_prop)
     (f := fun p ↦ ((p.1, z.2), p.2)))`; leaving them implicit makes `fun_prop` time out.
4. `differentiableOn_circleAverage_circleAverage` (**proved**).
   - Apply step 3 to `F z ξ₁ = ∮ f z ξ₁ ξ₂ dσ(ξ₂)`.
   - Continuity of `F` on `U × sphere` is step 1 with parameter space `(ℂ × ℂ) × ℂ`.
   - Holomorphy of `F(·, ξ₁)` is step 3 again.

### 3.2 `Projection.lean`

Each step below uses the same conversion. By `Real.circleAverage_eq_circleIntegral` (for
`R ≠ 0`), `circleAverage g 0 ρ = (2πi)⁻¹ • ∮ ξ in C(0,ρ), ξ⁻¹ • g ξ`. On the circle,
`ξ⁻¹ · ξ/(ξ−w) = (ξ−w)⁻¹`, so `circleIntegral.integral_congr` applies.

5. `isOpen_annulus`: `{w | r₁ < ‖w‖} ∩ {w | ‖w‖ < r₂}`, using `isOpen_lt` with `continuous_norm`.
   `sphere_subset_annulus`: unfold `mem_sphere_zero_iff_norm`.
6. `lplus_eq_circleIntegral`, `lminus_eq_neg_circleIntegral`.
   - Use the conversion above.
   - For `ξ` on the circle, `ξ ≠ 0` (since `0 < ρ`), and `ξ⁻¹ * (ξ / (ξ - w) * F ξ) =
     (ξ - w)⁻¹ * F ξ` by `field_simp` when `ξ ≠ w`; when `ξ = w` both sides are `0`.
   - For `lminus`, rewrite the integrand pointwise as `(-1 : ℂ) • (ξ/(ξ−w) * F ξ)` (`neg_div`,
     `neg_sub`) and pull the sign out with `Real.circleAverage_fun_smul` (`a = -1`); then use the
     `lplus` case.
7. `lplus_zero`: `Real.circleAverage_congr_sphere`, since `ξ/(ξ−0) = 1` for `ξ ≠ 0`.
   `lplus_congr`, `lminus_congr`: `Real.circleAverage_congr_sphere` (sphere of radius `|ρ|`).
8. `lplus_add`, `lminus_add`: `Real.circleAverage_fun_add` after `mul_add`. Integrability:
   `ContinuousOn.circleIntegrable hρ`. The kernel `ξ/(ξ−w)` is continuous on the circle because
   `‖w‖ ≠ ρ`.
9. `differentiableOn_lplus`, `differentiableOn_lminus`.
   - Apply `differentiableOn_circleAverage` with `U = ball 0 ρ` (resp. `{ρ < ‖w‖}`, open by
     `isOpen_lt continuous_const continuous_norm`) and `f w ξ = ξ/(ξ−w) * F ξ`.
   - Joint continuity: `ξ − w ≠ 0` because `‖w‖ ≠ ‖ξ‖ = ρ`. Holomorphy in `w`: a rational function.
10. **`lplus_add_lminus`** (Cauchy's formula on an annulus).
    - Set `g := dslope F w`. Since `annulus r₁ r₂ ∈ 𝓝 w`, `differentiableOn_dslope` makes `g`
      holomorphic on the annulus.
    - Apply `circleIntegral_eq_of_differentiable_on_annulus_off_countable` (countable set `∅`,
      radii `ρ ≤ ρ'`, centre `0`), with `ContinuousOn g (closedBall 0 ρ' \ ball 0 ρ)`. This gives
      `∮_{ρ'} g = ∮_{ρ} g`. The closed annulus `ρ ≤ |ξ| ≤ ρ'` lies in the open one because
      `r₁ < ρ` and `ρ' < r₂`.
    - On both circles `ξ ≠ w`, so `g ξ = (ξ−w)⁻¹ • (F ξ − F w)` (`dslope_of_ne`,
      `slope_def_module`). By `circleIntegral.integral_sub` and integrability from continuity:
      `∮_{ρ'} (ξ−w)⁻¹F − F w ∮_{ρ'} (ξ−w)⁻¹ = ∮_ρ (ξ−w)⁻¹F − F w ∮_ρ (ξ−w)⁻¹`.
    - `∮_{ρ'} (ξ−w)⁻¹ = 2πi` (`circleIntegral.integral_sub_inv_of_mem_ball`, as `‖w‖ < ρ'`).
    - `∮_ρ (ξ−w)⁻¹ = 0` (`circleIntegral_eq_zero_of_differentiable_on_off_countable`: `(ξ−w)⁻¹` is
      holomorphic on `closedBall 0 ρ` because `ρ < ‖w‖`).
    - Hence `2πi F(w) = ∮_{ρ'} (ξ−w)⁻¹F − ∮_ρ (ξ−w)⁻¹F`. Multiply by `(2πi)⁻¹` and use step 6.
11. `lminus_eq_zero`.
    - If `ρ = 0`, the circle average is the value at the centre, `0/(w−0)·F 0 = 0`.
    - If `ρ > 0`, use step 6. The function `ξ ↦ (ξ−w)⁻¹ • F ξ` is holomorphic on
      `closedBall 0 ρ ⊆ ball 0 r` (as `ρ < r`), and `w ∉ closedBall 0 ρ`. Conclude with
      `circleIntegral_eq_zero_of_differentiable_on_off_countable`.
12. **`lminus_eq_self`** (exterior functions; the risky step of this file).
    - Let `D := F w − lminus ρ F w`.
    - For every `R₁ > ‖w‖`, step 10 on `annulus r (R₁ + 1)` (radii `ρ < ‖w‖ < R₁`) gives
      `lplus R₁ F w = D`. The annulus lies in `{r < ‖ξ‖}`, where `F` is holomorphic.
    - Bound: for `|ξ| = R₁`, `‖ξ/(ξ−w)‖ ≤ R₁/(R₁ − ‖w‖) ≤ 2` once `R₁ ≥ 2‖w‖`. With
      `Real.norm_circleAverage_le_circleAverage_norm` and `Real.circleAverage_mono_on_of_le_circle`,
      `‖D‖ ≤ 2 sup_{|ξ| = R₁} ‖F ξ‖`.
    - `hlim` with `Metric.cobounded_eq_cocompact` (cocompact = cobounded in `ℂ`) gives: for every
      `ε > 0` there is `R_ε` with `‖F ξ‖ ≤ ε` for `‖ξ‖ ≥ R_ε`.
    - So `‖D‖ ≤ 2ε` for all `ε`, hence `D = 0`.
    - Do **not** use inversion `w ↦ 1/w`; the radius-limit argument is shorter in Lean.
13. `circleAverage_eq_of_annulus`.
    - WLOG `ρ₁ ≤ ρ₂` (`le_total`). Both are `> 0` because `0 ≤ r₁ < ρ_i`.
    - Rewrite both with `Real.circleAverage_eq_circleIntegral`.
    - Apply `circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable`
      (centre `0`, countable set `∅`) to `F`, on the closed annulus `ρ₁ ≤ |ξ| ≤ ρ₂` inside
      `annulus r₁ r₂`.

### 3.3 `TwoVar.lean`

Common setting: `Φ` is holomorphic on `A × A`, `A = annulus r₁ r₂`, `0 ≤ r₁`. Then `Φ` is
continuous on `A × A` (`DifferentiableOn.continuousOn`), and for `η ∈ A` the slices
`ξ ↦ Φ(ξ, η)` and `ξ ↦ Φ(η, ξ)` are holomorphic on `A`: compose with
`differentiableOn_id.prodMk (differentiableOn_const _)` and use `MapsTo`.

14. `differentiableOn_lplus₂_left` (and `_lminus₂_left`).
    - Unfold: `lplus₂ ρ Φ (ξ, z₂) = ∮ η/(η−z₂)·Φ(ξ, η) dσ(η)` on `|η| = ρ`.
    - Apply `differentiableOn_circleAverage` with `U = A` and `f ξ η = η/(η−z₂) * Φ (ξ, η)`.
    - Joint continuity on `A × sphere 0 ρ`: the circle lies in `A` because `r₁ < ρ < r₂`, and
      `η ≠ z₂` because `‖z₂‖ ≠ ρ`. Holomorphy in `ξ`: the slice of `Φ`, times a constant.
15. **`sub_lminus₁_sub_lminus₂`** (the operator identity). Fix `z` with `ρ < |z_i| < ρ'`; then
    `z_i ∈ A`.
    - (a) Splitting in variable 1, step 10 for `F = Φ(·, z₂)` at `w = z₁`:
      `Φ z = lplus₁ ρ' Φ z + lminus₁ ρ Φ z`.
    - (b) For each `ξ₁` with `|ξ₁| = ρ'` (so `ξ₁ ∈ A`), step 10 for `F = Φ(ξ₁, ·)` at `w = z₂`:
      `Φ(ξ₁, z₂) = lplus₂ ρ' Φ (ξ₁, z₂) + lminus₂ ρ Φ (ξ₁, z₂)`.
      - Rewrite `lplus₁ ρ' Φ z` with `lplus_congr` (an `EqOn` on `sphere 0 |ρ'|`), then apply
        `lplus_add` (step 8). The continuity of `ξ₁ ↦ lplus₂ ρ' Φ (ξ₁, z₂)` and
        `ξ₁ ↦ lminus₂ ρ Φ (ξ₁, z₂)` on `sphere 0 ρ'` comes from step 14, since `‖z₂‖ ≠ ρ', ρ`.
      - Result: `lplus₁ ρ' Φ z = lplus₁ ρ' (lplus₂ ρ' Φ) z + lplus₁ ρ' (lminus₂ ρ Φ) z`. All three
        are `lplus` at `z₁` of functions of `ξ₁`, by definition of `lplus₁`.
    - (c) Step 10 for `F = fun ξ ↦ lminus₂ ρ Φ (ξ, z₂)` (holomorphic on `A` by step 14) at
      `w = z₁`: `lminus₂ ρ Φ z = lplus₁ ρ' (lminus₂ ρ Φ) z + lminus₁ ρ (lminus₂ ρ Φ) z`.
    - (d) `Φ − P₁⁻Φ − P₂⁻Φ = P₁⁺Φ − P₂⁻Φ` by (a), `= (P₁⁺P₂⁺Φ + P₁⁺P₂⁻Φ) − (P₁⁺P₂⁻Φ + P₁⁻P₂⁻Φ)`
      by (b) and (c). Finish with `ring`/`abel`. No Fubini: the mixed term `P₁⁺P₂⁻Φ` appears twice
      with the same nesting.
16. `differentiableOn_lplus₁_lplus₂`.
    - Unfold: `lplus₁ ρ' (lplus₂ ρ' Φ) z = ∮ (ξ₁/(ξ₁−z₁)) · (∮ ξ₂/(ξ₂−z₂) Φ(ξ₁,ξ₂) dσ) dσ`.
    - Move the constant `ξ₁/(ξ₁−z₁)` inside the inner average (`Real.circleAverage_fun_smul`,
      `smul_eq_mul`, unconditional).
    - Apply `differentiableOn_circleAverage_circleAverage` with `U = ball 0 ρ'` and
      `f z ξ₁ ξ₂ = ξ₁/(ξ₁−z.1) * (ξ₂/(ξ₂−z.2) * Φ (ξ₁, ξ₂))`.
    - Continuity: `‖z_i‖ < ρ' = ‖ξ_i‖` (sup norm: `z ∈ ball 0 ρ' ↔ ‖z.1‖ < ρ' ∧ ‖z.2‖ < ρ'`, by
      `Prod.norm_def`/`max_lt_iff`), and `hΦ`. Holomorphy in `z`: rational in `z.1`, `z.2`
      (`fun_prop`-style `DifferentiableOn.div` with `differentiableOn_fst`/`snd`).
17. `differentiableOn_reflectMinus`.
    - Apply `differentiableOn_circleAverage_circleAverage` directly with `U = ball 0 ρ⁻¹`.
    - `1 − z_i conj ξ_i ≠ 0` because `‖z_i conj ξ_i‖ < ρ⁻¹ ρ = 1`.
    - `conj ∘ Φ` is continuous (`Complex.continuous_conj`). The kernel is holomorphic in `z`:
      `z ↦ z * a / (1 − z * a)` with `a = conj ξ` constant.
18. `reflectMinus_zero`: `reflKernel 0 ξ = 0`, so the integrand is `0`; `Real.circleAverage_const`
    (or `simp [reflectMinus, reflKernel]`).
19. `reflectMinus_eq_conj` (no continuity hypothesis is needed).
    - Unfold both sides. `conj` commutes with circle averages unconditionally: unfold
      `Real.circleAverage_def` and use `intervalIntegral.intervalIntegral_conj` and
      `conj ((2π)⁻¹ • x) = (2π)⁻¹ • conj x`. Apply this to the outer, then the inner average.
    - Pull the constant `conj (ξ₁/(z₁−ξ₁))` into the inner average (`Real.circleAverage_fun_smul`).
    - Pointwise, for `|z| = 1`: `conj (ξ/(z−ξ)) = conj ξ/(conj z − conj ξ) = z conj ξ/(1 − z conj ξ)`,
      using `conj z = z⁻¹` (`Complex.inv_def`, `Complex.mul_conj`, `‖z‖ = 1`). Both sides are `0`
      when the denominator vanishes, so no case split on `ρ = 1` is needed (check with
      `div_eq_div_iff` or `field_simp` after `by_cases`).
    - Use `circleAverage_congr_sphere` only if needed: the identity holds for every `ξ`.
20. `lplus₁_lplus₂_zero`.
    - `lplus₁ ρ' (lplus₂ ρ' Φ) 0 = ∮ (∮ Φ(ξ₁, ξ₂) dσ_{ρ'}(ξ₂)) dσ_{ρ'}(ξ₁)` by `lplus_zero` twice
      (`ρ' ≠ 0` since `0 ≤ r₁ < ρ'`).
    - Inner radius change: for each `ξ₁ ∈ A`, step 13 for `Φ(ξ₁, ·)` with radii `ρ'` and `1`.
      Rewrite inside the outer average with `Real.circleAverage_congr_sphere`; the sphere of
      radius `ρ'` lies in `A`.
    - Outer radius change: `ξ₁ ↦ ∮ Φ(ξ₁, ξ₂) dσ_1(ξ₂)` is holomorphic on `A`
      (`differentiableOn_circleAverage` with `f ξ₁ ξ₂ = Φ(ξ₁, ξ₂)`; the unit circle lies in `A`).
      Apply step 13 with radii `ρ'` and `1`.

### 3.4 `Log.lean`

21. `isDiscrete_range_int_mul_two_pi_I`, `exists_int_of_exp_eq`, `int_eq_zero_of_norm_lt`
    (**proved**).
    - The values `f − g` lie in the discrete set `{n·2πi}` (`Complex.exp_eq_exp_iff_exists_int`).
    - `IsPreconnected.constant_of_mapsTo` makes `f − g` constant.
    - Discreteness: `isDiscrete_iff_forall_mem_exists_isOpen` with balls of radius `π`.
22. `differentiableAt_of_continuousAt_of_exp` (**proved**).
    - Let `c = Ψ x`, `L y = c + log (exp(Ψ y) · e^{−c})`. `L` is differentiable at `x` by
      `DifferentiableAt.clog`, since `exp(Ψ x) e^{−c} = 1 ∈ slitPlane`.
    - `exp ∘ L = exp ∘ Ψ`, and `L x = c`.
    - Near `x`, both `Ψ` and `L` are within `π` of `c`, so `Ψ − L ∈ 2πiℤ` has norm `< 2π`; hence
      `Ψ = L` there (`int_eq_zero_of_norm_lt`).
    - Conclude with `DifferentiableAt.congr_of_eventuallyEq`.
23. `exists_log_of_convex` (**proved**).
    - If `U = ∅`, take `Ψ = 0`.
    - Otherwise `Convex.contractibleSpace`, then `SimplyConnectedSpace.ofContractible U` gives
      `IsSimplyConnected U`.
    - `Complex.exists_continuousOn_eqOn_exp_comp` gives a continuous log; step 22 makes it
      holomorphic.
24. `eq_zero_of_exp_eq_zpow`.
    - Let `a(θ) := g (circleMap 0 ρ θ)` and `b(θ) := k · (Real.log ρ + iθ)` (as complex numbers).
    - Both are continuous on `ℝ`. Moreover
      `exp b(θ) = ρ^k e^{ikθ} = (circleMap 0 ρ θ)^k = exp a(θ)`, using `Complex.exp_int_mul`,
      `circleMap_zero`, `Complex.ofReal_exp`, and `Real.exp_log hρ`.
    - Step 21 on `S = univ` (`isPreconnected_univ`) gives `a = b + n·2πi`.
    - Evaluate at `θ = 2π` and `θ = 0`: `a(2π) = a(0)` (`periodic_circleMap`), so
      `b(2π) = b(0)`, i.e. `2πik = 0`, so `k = 0`.
25. `isOpen_stripProd`, `convex_stripProd`.
    - Open: intersection of four `isOpen_lt` with the continuous `re ∘ fst`, `re ∘ snd`.
    - Convex: an intersection of half-spaces defined by the ℝ-linear maps `re ∘ fst`, `re ∘ snd`
      (`convex_halfSpace_gt`, `convex_halfSpace_lt` and `Convex.inter`, or by hand with
      `Convex` unfolded: real parts of convex combinations).
26. `exists_periods`.
    - Translation by `(2πi, 0)` maps `stripProd a b` to itself, since real parts are unchanged.
    - `D₁ w := Ψ(w₁ + 2πi, w₂)` is continuous on the strip product, with `exp D₁ = exp Ψ` (`h₁`).
    - Step 21, with `S = stripProd a b` (preconnected because convex: `Convex.isPreconnected`),
      gives `D₁ = Ψ + m·2πi`. Same for the second variable.
27. `differentiableOn_comp_log_of_periodic` (descent).
    - Fix `z₀` in the product of annuli, so `z₀ᵢ ≠ 0`. Let `ℓᵢ(ζ) = log (ζ / z₀ᵢ) + log z₀ᵢ`.
    - `ℓᵢ` is holomorphic near `z₀ᵢ`: `ζ/z₀ᵢ` is near `1 ∈ slitPlane`. Also `exp (ℓᵢ ζ) = ζ` and
      `Re ℓᵢ(ζ) = log |ζ|` (`Complex.log_re`, `Complex.exp_log`).
    - So `(ℓ₁ z₁, ℓ₂ z₂) ∈ stripProd a b` for `z` in the annuli (log is monotone,
      `Real.log_exp`).
    - Both `log zᵢ` and `ℓᵢ zᵢ` exponentiate to `zᵢ`, so they differ by `kᵢ · 2πi`.
    - Iterate `h₁`, `h₂` over integers (induction on `ℤ`, `Int.induction_on`; the strip product is
      invariant under the translations): `Ψ (log z₁, log z₂) = Ψ (ℓ₁ z₁, ℓ₂ z₂)`.
    - Hence `Φ = Ψ ∘ (ℓ₁ × ℓ₂)` near `z₀`, which is differentiable (`DifferentiableAt.comp`,
      `DifferentiableAt.prodMap`). Conclude with `DifferentiableAt.congr_of_eventuallyEq`.
28. `exists_log_prod_annulus`. Let `a = log r₁`, `b = log r₂` (if `r₂ ≤ r₁` everything is empty;
    take `m = n = 0`, `Φ = 0`).
    - `K w := H (exp w₁, exp w₂)` is holomorphic and zero-free on `stripProd a b`, because
      `|exp wᵢ| = e^{Re wᵢ} ∈ (r₁, r₂)` (`Complex.norm_exp`, `Real.exp_log`).
    - Step 23 gives `Ψ` with `exp ∘ Ψ = K`.
    - `K` is `2πi`-periodic in each variable (`Complex.exp_periodic`), so step 26 applies
      (`h₁`, `h₂` from `exp Ψ = K`) and gives `m, n`.
    - `Ψ̃ w := Ψ w − m w₁ − n w₂` is periodic, and `exp Ψ̃ w = K w · (exp w₁)^{−m} (exp w₂)^{−n}`
      (`Complex.exp_sub`, `Complex.exp_int_mul`).
    - `Φ z := Ψ̃ (log z₁, log z₂)` is holomorphic by step 27.
    - For `z` in the annuli, `exp (log zᵢ) = zᵢ`, hence `exp Φ z = H z · z₁^{−m} z₂^{−n}`, i.e.
      `H z = z₁^m z₂^n exp Φ z` (`zpow_neg`, `field_simp` with `zᵢ ≠ 0`).

## 4. Lean proof plan

| File | Content | Now | Expected final size |
|---|---|---|---|
| `Laurent/Parametric.lean` | steps 1–4 | proved | ≈ 150 |
| `Laurent/Projection.lean` | steps 5–13 | statements | 350–450 |
| `Laurent/TwoVar.lean` | steps 14–20 | statements | 350–450 |
| `Laurent/Log.lean` | steps 21–28 | 21–23 proved | 350–450 |

Total M04 ≈ 1300–1500 lines, every file < 600.

Risky steps:
- **Step 12** (`lminus_eq_self`, the limit `R₁ → ∞`): write a helper
  `norm_lplus_le (hR : 2‖w‖ ≤ R₁) (hF : ∀ ξ ∈ sphere 0 R₁, ‖F ξ‖ ≤ ε) : ‖lplus R₁ F w‖ ≤ 2 ε`.
- **Step 27** (descent): the integer-translation invariance must be proved inside the strip product.
  Prove it once as `∀ k : ℤ, ∀ w ∈ stripProd a b, Ψ (w.1 + k * (2πi), w.2) = Ψ w`
  (`Int.induction_on`, with the strip product invariant under `± 2πi`).
- **Step 19**: `conj` with `circleAverage` (no Mathlib lemma `Real.circleAverage_conj`; prove a
  local `circleAverage_conj` from `intervalIntegral.intervalIntegral_conj`).
- **Step 10**: continuity of `dslope F w` on the closed annulus. It follows from differentiability
  on the open annulus (`(differentiableOn_dslope _).2 hF |>.continuousOn.mono`).

Mathlib names used (all checked): `Real.circleAverage_eq_circleIntegral`,
`Real.circleAverage_congr_sphere`, `Real.circleAverage_fun_add`, `Real.circleAverage_fun_smul`,
`Real.norm_circleAverage_le_circleAverage_norm`, `Real.circleAverage_mono_on_of_le_circle`,
`Real.circleAverage_const`, `ContinuousLinearMap.circleAverage_comp_comm`,
`circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable`,
`circleIntegral_eq_of_differentiable_on_annulus_off_countable`,
`circleIntegral_eq_zero_of_differentiable_on_off_countable`,
`circleIntegral.integral_sub_inv_of_mem_ball`, `circleIntegral.integral_congr`,
`circleIntegral.integral_sub`, `ContinuousOn.circleIntegrable`, `differentiableOn_dslope`,
`dslope_of_ne`, `slope_def_module`, `Complex.exists_continuousOn_eqOn_exp_comp`,
`Convex.contractibleSpace`, `SimplyConnectedSpace.ofContractible`,
`Complex.exp_eq_exp_iff_exists_int`, `IsPreconnected.constant_of_mapsTo`,
`isDiscrete_iff_forall_mem_exists_isOpen`, `DifferentiableAt.clog`, `Complex.one_mem_slitPlane`,
`Complex.mem_slitPlane_of_norm_lt_one`, `Complex.exp_log`, `Complex.log_re`, `Complex.norm_exp`,
`Complex.exp_int_mul`, `continuousAt_clog`, `intervalIntegral.intervalIntegral_conj`,
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`,
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `DifferentiableOn.diffContOnCl_ball`,
`aestronglyMeasurable_of_tendsto_ae`, `hasDerivAt_iff_tendsto_slope`,
`IsCompact.exists_bound_of_continuousOn`, `continuousOn_iff_continuous_domRestrict`
(`continuousOn_iff_continuous_restrict` is deprecated), `circleMap_mem_sphere`,
`range_circleMap`, `periodic_circleMap`, `Metric.cobounded_eq_cocompact`,
`Filter.tendsto_inv₀_cobounded`.

## Implementation notes (projections, part A)

`Laurent/Projection.lean` and `Laurent/TwoVar.lean` are fully proved (no `sorry`, no warnings).
Deviations from §3.2/§3.3 and tips for the next reader:

- **Step 6** (`lplus_eq_circleIntegral`): follows tip M04-1 (`congrArg` + `integral_congr`, `by_cases
  ξ - w = 0`). `lminus` is handled through the new lemma `lminus_eq_neg_lplus`
  (`lminus ρ F w = -lplus ρ F w`, pointwise, from `Real.circleAverage_fun_smul` with `a = -1`).
- **`fun_prop`/unification.** `ContinuousOn.div` and `DifferentiableOn.div` must get explicit
  `(f := …) (g := …)` (resp. `(c := …) (d := …)`, `(s := …)`), otherwise elaboration times out at
  `whnf`. `DifferentiableOn.div` is only for functions on the field itself: for parameters in `ℂ × ℂ`
  the kernels are first proved holomorphic in one variable (`differentiableOn_kernel_ball`,
  `differentiableOn_reflKernel`) and composed with `fst`/`snd` (`fst_mem_ball`, `snd_mem_ball`).
- **Step 10** (`lplus_add_lminus`): as in the doc, with the helper `circleIntegral_dslope`
  (`∮ dslope F w = ∮ (ξ-w)⁻¹ • F ξ - (∮ (ξ-w)⁻¹) • F w`; the `∮` notation must be parenthesized).
- **Step 12** (`lminus_eq_self`): the helper `norm_lplus_le` bounds `‖lplus R F w‖ ≤ 2ε` for
  `2‖w‖ ≤ R` (integrability of the norm from continuity on the circle, M04-4). The decay is
  extracted from `hlim` via `mem_cocompact` and `IsCompact.isBounded.subset_closedBall`, not through
  `Metric.cobounded_eq_cocompact`.
- **Step 15** (`sub_lminus₁_sub_lminus₂`): exactly as in the doc: three splittings, then
  `linear_combination -ha + hb + hc`. Slice holomorphy is `differentiableOn_laurentSlice_fst/snd`.
- **Step 16/17**: the identity `lplus₁ ρ' (lplus₂ ρ' Φ) = fun z ↦ ∮∮ ξ₁/(ξ₁-z₁)·(ξ₂/(ξ₂-z₂)·Φ)` is
  proved by `simp only [lplus₁, lplus₂, lplus, circleAverage_const_mul]`
  (`circleAverage_const_mul` is a new `ℂ`-linear form of `Real.circleAverage_fun_smul`; using
  `congrArg`/`congr` here times out).
- **Step 19** (`reflectMinus_eq_conj`): no case split is needed at all.
  `conj_div_sub_eq_reflKernel` (`‖z‖ = 1`) uses `z * conj z = 1`, the factorization
  `1 - z conj ξ = z (conj z - conj ξ)` and `mul_div_mul_left`; it holds also when `ξ = z`
  (tip M04-3 superseded). `circleAverage_conj` is proved from `intervalIntegral_conj`.
- **Step 20**: as in the doc (inner radius change by `Real.circleAverage_congr_sphere`, outer by
  `circleAverage_eq_of_annulus` applied to the holomorphic `ξ₁ ↦ ∮ Φ(ξ₁, ·)`).
- `isPreconnected_annulus` (rv6 D5) was already in the scaffold; the rv6 §1.10 README graph fix
  (`M04 ◄─ M00 M01`) is not touched here.

## Implementation notes (logarithm, part B)

- New helpers in `Laurent/Log.lean`: `add_mem_stripProd_fst`, `add_mem_stripProd_snd`, `periodic_fst_int`,
  `periodic_snd_int`, `re_eq_log_norm_of_exp_eq`, `mem_stripProd_of_exp`, `periodic_eq_of_exp`.
- Descent: `mem_stripProd_of_exp` puts every logarithm of a point of the product of annuli in the product of strips
  (`Re u = log ‖ζ‖` from `exp u = ζ`, via `norm_exp` and `Real.log_exp`).
- `isOpen_stripProd`: intersection of four `isOpen_lt`; `convex_stripProd`: `convex_halfSpace_gt`/`_lt` with
  `IsLinearMap`.
- The descent theorem avoids `set` for local definitions (heartbeat timeouts); `obtain ⟨ℓ, hℓ⟩` instead.

## 5. Notebook items

- **D (divergence, method).** Lemma 3 is proved at the divisor level by Laurent projections on a
  product of annuli, not by Andersson's kernel and Stokes' formula on `Δ`. Dictionary:
  `S = P₁⁺P₂⁺` on boundary values, `I − Π` = the mixed-sign Laurent part.
- **S (simplification).** With the nesting outer = variable 1, inner = variable 2, the identity
  `I − P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻` needs three one-variable Cauchy splittings and no Fubini.
  README §3.3 said "they commute by Fubini"; that is not needed.
- **S.** The projections are taken on circles strictly inside the annulus (radii `ρ < 1 < ρ'`).
  So all integrals are of continuous functions on compact circles. No `H²(T²)` theory and no
  boundary regularity are used.
