# M07 — Lemma 3 (divisor form)

Paper: §2.1 (heading T 517); Lemma 3 (label `Szego`), statement pp. 334–335 (TeX 528–545); proof
pp. 335–341 (TeX 547–916), printed equations (7)–(22) (TeX labels `2`–`17`, printed = label + 5).
Checked against the PDF renders of pp. 334–335 and 340–341. Pages 336–339 were read from the TeX
only.

Lean files: `CharpentierOrtegaCerda/Lemma3.lean` (main statement `lemma3`, the correction `G`, the
assembly) and `CharpentierOrtegaCerda/Lemma3/Slice.lean` (the one-variable slice identity).

Depends on:
- M03: `COC.exists_eq_polynomial_mul`, `COC.log_norm_eval_eq_finsum`.
- M04: `annulus`, `lplus`, `lminus`, `lminus_congr`, `lminus_add`, `lminus_eq_zero`,
  `lminus_eq_self`, `lplus₁`, `lplus₂`, `lminus₁`, `lminus₂`, `reflectMinus`,
  `sub_lminus₁_sub_lminus₂`, `differentiableOn_lplus₁_lplus₂`, `differentiableOn_reflectMinus`,
  `reflectMinus_zero`, `reflectMinus_eq_conj`, `lplus₁_lplus₂_zero`, `continuousOn_circleAverage`,
  `exists_int_of_exp_eq`, `exists_log_of_convex`, `eq_zero_of_exp_eq_zpow`,
  `exists_log_prod_annulus`.
- M00: `torus`, `torusAverage`, and `COC.torusAverage_congr` (from `Basic.lean`).

Used by: M08 (`lemma4_strong`, through `lemma3` and `norm_mul_exp_bounds`).

## 1. The paper's statement and proof

**Statement** (pp. 334–335, T 528–545):

> **Lemma 3.** Let `θ` be a closed `(1,1)` real form with coefficients in `C^∞(D̄²)`. Then the
> function `M̃(θ)` defined on `T²` by
> `M̃(θ)(z₁,z₂) = −(1/2π²) Re{ i ∫_{ξ∈Δ} d(log(1 − ξ₁z̄₁) log(1 − ξ̄₂z₂) θ(ξ₁,ξ₂)) }`
> `+ (1/π){ ∫_{|ξ₁|≤1} log|1 − ξ₁z̄₁| iθ₁₁(ξ₁,z₂) dξ₁∧dξ̄₁ + ∫_{|ξ₂|≤1} log|1 − ξ̄₂z₂| iθ₂₂(z₁,ξ₂) dξ₂∧dξ̄₂ }`
> is the boundary values on `T²` of a solution (still denoted `M̃(θ)`) of the equation
> `i∂∂̄u = θ` that belongs to `C^∞(D̄²)`.

Here `Δ = {(ξ₁,ξ₂) ∈ D² : |ξ₁| = |ξ₂|}` (T 766–767).

**Proof** (pp. 335–341):
1. Start from the minimal-`L²(T²)` solution `M(θ) = u − Πu`, `Π = S + S̄ − S⁰` ((7), T 569).
   Decompose `M` into one-variable operators ((10), (11), T 607–628). Write it with the
   one-variable kernels: Szegő and `S⁰` ((12), T 638–643), Poisson–Jensen ((13), T 647–650),
   Cauchy–Green ((14), T 653–655), `T` ((15), T 658–660).
2. Restrict to `T²` (T 692–708):
   `M(θ) = −(1/2π²) Re{ i ∫_{D²} dξ₁/(z₁−ξ₁) ∧ dξ̄₂/(z̄₂−ξ̄₂) ∧ θ }`.
3. Split `D²` into `{|ξ₂| < |ξ₁|}` and `{|ξ₁| < |ξ₂|}` ((16), T 715–723). On each piece use a
   kernel identity ((17), (19), T 727–735, 833–840) and Stokes' formula, with an `ε`-excision
   around `ξ₁ = z₁` (T 746–791, residue limit T 793–802, result (18), T 806–816).
4. This produces ((20), (21), T 852–879):
   - the `Δ`-boundary terms;
   - the terms `2πi ∫ log(1 − ξ̄₂z₂) iθ₂₂` and `2πi ∫ log(1 − ξ₁z̄₁) iθ₁₁`;
   - boundary values of `A^∞(D²)` functions `f_j, g_j, h_j` ((20), (21)).
5. Add ((22), T 884–898) and discard the pluriharmonic part `(1/2π²) Re{i Σ(f_j + g_j + h_j)}`
   (T 899–916).

**The divisor case.** For `θ = θ_H = i∂∂̄ log|H|` (the paper's normalization (1); for a divisor,
`θ_H = π[Z(H)]`), with `H` holomorphic near `D̄²` and zero-free on `A × A`,
`A = {s < |w| < R}`:
- *The `θ₁₁`-term.* `θ₁₁(·, z₂) = ∂₁∂̄₁ log|H(·, z₂)| = (π/2) Σ_a ord_a δ_a` and
  `i dξ∧dξ̄ = 2 dλ`. So `(1/π) ∫ log|1 − ξ₁z̄₁| iθ₁₁ dξ₁∧dξ̄₁ = Σ_a ord_a log|1 − a z̄₁|`, summed over
  the zeros of `H(·, z₂)` in `D`. For `|z₁| = 1`, `|1 − a z̄₁| = |z₁ − a|`.
- *The `θ₂₂`-term* is the same: `|1 − b̄ z₂| = |z₂ − b|` for `|z₂| = 1`.
- These are the two `finsum`s of `lemma3`. The `1/π` of the paper and the "bare" masses `∫ θ_jj`
  of Lemmas 1, 2 differ by the constants of N4. The formalization counts zeros directly
  (`analyticOrderNatAt`, `zeroCount`), so no constant appears.
- *The `Δ`-term vanishes.* `θ_H ≡ 0` on `A × A`, which contains `Δ ∩ {s < |ξ| ≤ 1}`. For
  `s < s' < 1`, Stokes on the cone `Δ ∩ {|ξ| ≤ s'}` reduces its part to the torus
  `|ξ₁| = |ξ₂| = s'`, where `θ_H = 0`.
- So the regularized hypothesis "`θ₁₂ = 0` near `T²`" of Lemma 4 holds in the strong form
  "`θ = 0` near `T²`", and flags S1 and H7 (orientation of `Δ`; vanishing of the `Δ`-term) are
  moot at the divisor level.
- `θ_H` is not smooth on `D̄²`, so the paper's Lemma 3 does not literally apply. `lemma3` is its
  divisor analogue, proved directly.
- Normalization. A solution with given boundary values on `T²` is determined up to the imaginary
  constant of `G`. `G(0) = −∫_{T²} log|H| dσ` fixes `Im G(0) = 0`, and its real part is forced:
  the `T²`-mean of the right side of (★) is `0`, because `∫_T log|z − a| dσ(z) = 0` for `|a| < 1`.

## 2. Formal statements

`CharpentierOrtegaCerda/Lemma3/Slice.lean`:

```lean
noncomputable def polyLog (P : Polynomial ℂ) : ℂ → ℂ := rootLog P.roots

theorem differentiableOn_polyLog {P : Polynomial ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) :
    DifferentiableOn ℂ (polyLog P) {w | s < ‖w‖}

theorem tendsto_polyLog (P : Polynomial ℂ) : Tendsto (polyLog P) (cocompact ℂ) (𝓝 0)

theorem exp_polyLog {P : Polynomial ℂ} (hP : P.Monic) {s : ℝ} (hs : 0 ≤ s)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) {w : ℂ} (hw : s < ‖w‖) :
    exp (polyLog P w) = P.eval w / w ^ P.natDegree

theorem re_lminus_eq_finsum {g φ : ℂ → ℂ} {s R ρ : ℝ} {k : ℤ} (hs : 0 ≤ s) (hsρ : s < ρ)
    (hρ1 : ρ < 1) (hR : 1 < R) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) (hφ : ContinuousOn φ (sphere 0 ρ))
    (hgφ : ∀ w ∈ sphere (0 : ℂ) ρ, g w = w ^ k * exp (φ w)) {w : ℂ} (hw : ‖w‖ = 1) :
    (lminus ρ φ w).re =
      ∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖
```

`CharpentierOrtegaCerda/Lemma3.lean`:

```lean
noncomputable def lemma3Correction (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  -lplus₁ ρ' (lplus₂ ρ' Φ) z + reflectMinus ρ Φ z + I * ((lplus₁ ρ' (lplus₂ ρ' Φ) 0).im : ℂ)

theorem re_circleAverage_circleAverage {Φ : ℂ × ℂ → ℂ}
    (hΦ : ContinuousOn Φ (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1)) :
    (Real.circleAverage (fun ξ₁ ↦ Real.circleAverage (fun ξ₂ ↦ Φ (ξ₁, ξ₂)) 0 1) 0 1).re =
      torusAverage (fun z ↦ (Φ z).re) 1 1

theorem log_norm_eq_re_of_eq {H Φ : ℂ × ℂ → ℂ} {m n : ℤ} {z : ℂ × ℂ} (hz : z ∈ torus 1 1)
    (h : H z = z.1 ^ m * z.2 ^ n * exp (Φ z)) : Real.log ‖H z‖ = (Φ z).re

theorem lemma3Correction_zero (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) :
    lemma3Correction ρ ρ' Φ 0 = ((-(lplus₁ ρ' (lplus₂ ρ' Φ) 0).re : ℝ) : ℂ)

theorem differentiableOn_lemma3Correction {Φ : ℂ × ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hΦρ : ContinuousOn Φ (sphere (0 : ℂ) ρ ×ˢ sphere (0 : ℂ) ρ))
    (hΦρ' : ContinuousOn Φ (sphere (0 : ℂ) ρ' ×ˢ sphere (0 : ℂ) ρ')) :
    DifferentiableOn ℂ (lemma3Correction ρ ρ' Φ) (ball 0 (min ρ' ρ⁻¹))

theorem re_lemma3Correction (ρ ρ' : ℝ) (Φ : ℂ × ℂ → ℂ) {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lemma3Correction ρ ρ' Φ z).re =
      -(lplus₁ ρ' (lplus₂ ρ' Φ) z).re + (lminus₁ ρ (lminus₂ ρ Φ) z).re

theorem re_lminus₁_eq_finsum {H Φ : ℂ × ℂ → ℂ} {R s ρ : ℝ} {m n : ℤ} (hR : 1 < R) (hs : 0 < s)
    (hsρ : s < ρ) (hρ : ρ < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hΦ : DifferentiableOn ℂ Φ (annulus s R ×ˢ annulus s R))
    (hHΦ : ∀ z ∈ annulus s R ×ˢ annulus s R, H z = z.1 ^ m * z.2 ^ n * exp (Φ z))
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lminus₁ ρ Φ z).re =
      ∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
        Real.log ‖z.1 - a‖

theorem re_lminus₂_eq_finsum {H Φ : ℂ × ℂ → ℂ} {R s ρ : ℝ} {m n : ℤ} (hR : 1 < R) (hs : 0 < s)
    (hsρ : s < ρ) (hρ : ρ < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hΦ : DifferentiableOn ℂ Φ (annulus s R ×ˢ annulus s R))
    (hHΦ : ∀ z ∈ annulus s R ×ˢ annulus s R, H z = z.1 ^ m * z.2 ^ n * exp (Φ z))
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    (lminus₂ ρ Φ z).re =
      ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
        Real.log ‖z.2 - b‖

theorem lemma3 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) :
    ∃ G : ℂ × ℂ → ℂ, (∃ R' > 1, DifferentiableOn ℂ G (ball 0 R')) ∧
      G 0 = ((-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1 : ℝ) : ℂ) ∧
      ∀ z ∈ torus 1 1, Real.log ‖H z‖ + (G z).re =
        (∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
            Real.log ‖z.1 - a‖) +
          ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
            Real.log ‖z.2 - b‖
```

- `lemma3` is the frozen statement (unchanged; only its docstring was reflowed to 100 columns).
  `G` holomorphic on `ball 0 R'`, `R' > 1`, is "`G` holomorphic near `D̄²`". The identity on
  `torus 1 1` is (★). The two `finsum`s are the divisor form of the `θ₁₁`, `θ₂₂` terms (§1).
- `re_lminus_eq_finsum` is the slice identity: the negative Laurent part of a logarithm of a slice
  has real part `Σ_a log|w − a|` on the unit circle. It needs `φ` only on one circle.
- `lemma3Correction ρ ρ' Φ` is the explicit `G` of README §3.3, with `i·Im P₁⁺P₂⁺Φ(0)` added.

## 3. Detailed proof

### 3.0 Verdict on README §3.3

The argument is **correct**. To make it formalizable, fix the following points:
1. *`s` may be `< 0` or `0`.* Replace `s` by `s₀ := max s (1/2) ∈ [1/2, 1)` at the start. The
   hypothesis `hne` for `s₀` follows from `hne` for `s`. `s₀ > 0` is needed for the strips
   (`log s₀`), and `s₀ ≥ 0` for `polyLog` and `lminus_eq_self`.
2. *Nesting and no Fubini.* Take `P₁⁺P₂⁺Φ := lplus₁ ρ' (lplus₂ ρ' Φ)` and
   `P₁⁻P₂⁻Φ := lminus₁ ρ (lminus₂ ρ Φ)` (outer = variable 1). Then the identity needs no
   commutation (M04 step 15), and `P₁⁺P₂⁺Φ(0)` has the shape of `torusAverage` (M04 step 20).
3. *The reflected term* `conj(P₁⁻P₂⁻Φ(1/z̄₁, 1/z̄₂))` is defined directly as the torus integral
   `reflectMinus ρ Φ z = ∮∮ (z₁ξ̄₁/(1 − z₁ξ̄₁)) (z₂ξ̄₂/(1 − z₂ξ̄₂)) conj Φ(ξ₁,ξ₂) dσ dσ`, so that
   holomorphy on `D_{1/ρ}²` and `= 0` at `0` are immediate.
   - Check: `P⁻F(w) = ∮ ξ/(w−ξ) F(ξ) dσ`. For `w = 1/z̄`, `ξ/(1/z̄ − ξ) = ξz̄/(1 − ξz̄)`. Conjugating
     gives `ξ̄z/(1 − ξ̄z) = reflKernel z ξ`.
   - On `|z| = 1`, `conj (ξ/(z − ξ)) = reflKernel z ξ` directly (`z̄ = 1/z`).
4. *Slices.* `Φ(·, z₂) = L + ℓ + c` is only needed **on the circle `|w| = ρ`**, because `P⁻` only
   sees that circle.
   - `m = M` is a by-product: `exp(Φ(·,z₂) + n log z₂ − L − ℓ) = w^{M−m}` on the circle, and
     `eq_zero_of_exp_eq_zpow` forces `M = m`. There `M = deg P` is the zero count.
   - The constant `c ∈ 2πiℤ` and `n log z₂` disappear because `P⁻` kills constants.
5. *Normalization.* `G(0) = −P₁⁺P₂⁺Φ(0) + 0 + i Im P₁⁺P₂⁺Φ(0) = −Re P₁⁺P₂⁺Φ(0)` (real).
   - `P₁⁺P₂⁺Φ(0) = ∮_T∮_T Φ dσ dσ` by radius independence of circle means of holomorphic functions
     on annuli (M04 step 13, inner variable first).
   - `Re Φ = log|H|` on `T²`, so `G(0) = −∫_{T²} log|H| dσ`. (No Jensen needed.)
6. *README example.* `H = z₁z₂ − 1/2` is zero-free on `A × A` only for `s ≥ 1/√2`, since its zeros
   satisfy `|z₁z₂| = 1/2`. README says "check in the module doc": both sides of (★) equal
   `2 log|z₁z₂ − 1/2|` (§3.2).
7. *Contract issue (M03), now fixed.* The first draft of `exists_eq_polynomial_mul` asserted
   `∀ a : ℂ, P.rootMultiplicity a = analyticOrderNatAt g a`.
   - This is false for `‖a‖ ≥ R`, where `g` is unconstrained. Example: `g w = w − 2R` has order
     `1` at `2R`, while `P` has no root there.
   - The current contract restricts the conjunct (and `hPg` of `log_norm_eval_eq_finsum`) to
     `a ∈ ball 0 R`, and has dropped the hypothesis `0 ≤ s`. The steps below use this current
     form.

### 3.1 The operator identity (sign check)

`I = (P₁⁺ + P₁⁻)(P₂⁺ + P₂⁻)` on functions holomorphic on a product of annuli, at points between
the two circles. Hence `Φ − P₁⁻Φ − P₂⁻Φ = P₁⁺P₂⁺Φ − P₁⁻P₂⁻Φ` (M04 `sub_lminus₁_sub_lminus₂`).
With `G = −P₁⁺P₂⁺Φ + Q + iκ` (`κ ∈ ℝ`) and `Re Q = Re P₁⁻P₂⁻Φ` on `T²` (`Q = conj P₁⁻P₂⁻Φ` there):
`Re Φ + Re G = Re Φ − Re P₁⁺P₂⁺Φ + Re P₁⁻P₂⁻Φ = Re P₁⁻Φ + Re P₂⁻Φ`.
Since `|z_i| = 1`, `log|H| = log|z₁^m z₂^n e^Φ| = Re Φ` on `T²`. This gives (★).

### 3.2 Examples (worked by hand; they test every Laurent sector)

1. `H = z₁ − a`, `|a| ≤ s < 1`.
   - Slice counts: `M = 1` (zero `a`) and `N = 0`.
   - On `A × A`, `H = z₁ (1 − a/z₁)`. So `m = 1`, `n = 0`, and `Φ = log(1 − a/z₁) = −Σ_{k≥1} a^k z₁^{−k}/k`.
     This lies in the `(−, 0)` sector, so `P₁⁻Φ = Φ` and `P₂⁻Φ = 0`.
   - `P₁⁺P₂⁺Φ = 0` (`P₁⁺Φ = 0`) and `P₁⁻P₂⁻Φ = 0` (`P₂⁻` of a function of `z₁` alone).
   - `G = 0`. (★) reads `log|z₁ − a| = log|z₁ − a|`, and `G(0) = 0 = −∫_T log|z₁ − a| dσ`.
2. `H = z₁z₂ − 1/2`, `s ∈ [1/√2, 1)`.
   - Slice zeros: `a = 1/(2z₂)` and `b = 1/(2z₁)`, both of modulus `1/2`, so `M = N = 1`.
   - On `A × A`, `|1/(2z₁z₂)| < 1`, `m = n = 1`, and `Φ = log(1 − 1/(2z₁z₂))`. This is purely
     `(−,−)`: `P₁⁻Φ = P₂⁻Φ = P₁⁻P₂⁻Φ = Φ` and `P₁⁺P₂⁺Φ = 0`.
   - `G(z) = conj Φ(1/z̄₁, 1/z̄₂) = log(1 − z₁z₂/2)`, holomorphic on `|z₁z₂| < 2`, with `G(0) = 0`.
   - On `T²`, `|1 − z₁z₂/2| = |conj(z₁z₂) − 1/2| = |z₁z₂ − 1/2|`. So the left side is
     `2 log|z₁z₂ − 1/2|`, and the right side is
     `log|z₁ − 1/(2z₂)| + log|z₂ − 1/(2z₁)| = 2 log|z₁z₂ − 1/2|`.
3. `H = z₁z₂ − (z₁ + z₂)/4` (irreducible), `s ∈ [1/2, 1)`.
   - Slice zeros: `a(z₂) = (z₂/4)/(z₂ − 1/4)` and `b(z₁) = (z₁/4)/(z₁ − 1/4)`, both of modulus
     `≤ 1/3`, so `M = N = 1`.
   - With `u = 1/(4z₁)` and `v = 1/(4z₂)`: `H = z₁z₂ (1 − u − v)` and `|u| + |v| < 1/(2s) ≤ 1` on
     `A × A`. So `H` is zero-free there, `m = n = 1`, and `Φ = log(1 − u − v)`.
   - Laurent sectors: `(−,0)` part `log(1 − u)`, `(0,−)` part `log(1 − v)`, and `(−,−)` part
     `log(1 − uv/((1−u)(1−v)))`. `P₁⁺P₂⁺Φ = 0`.
   - `G = log(1 − (z₁+z₂)/4) − log(1 − z₁/4) − log(1 − z₂/4)`, and `G(0) = 0`.
   - On `T²`, `|H| = |1 − (z₁+z₂)/4|`, `|z₂ − 1/4| = |1 − z₂/4|`, and
     `log|z₁ − a| = log|1 − (z₁+z₂)/4| − log|1 − z₂/4|` (symmetrically for `b`). Both sides
     equal `2 log|1 − (z₁+z₂)/4| − log|1 − z₁/4| − log|1 − z₂/4|`.
   - `−∫_{T²} log|H| = −∫_{T²} log|1 − (z₁+z₂)/4| = 0`, since it is pluriharmonic near `D̄²`.
4. `H = z₁ e^{z₂}`: `Φ = z₂`, `P₁⁺P₂⁺Φ = z₂`, `G = −z₂`. (★) reads `0 = log|z₁ − 0| = 0` on `T²`.
   This tests the `(+,+)` sector.
5. `H = (z₁ − z₂/2)(z₂ − z₁/3)`, with `R ∈ (1, 2)` and `s ∈ (R/2, 1)` (zero-free on `A × A`).
   - `Φ = log(1 − z₂/(2z₁)) + log(1 − z₁/(3z₂))` lies in the mixed sectors `(−,+)` and `(+,−)`.
   - `G = 0`; (★) is the factorization itself (zeros `a = z₂/2` and `b = z₁/3`).

### 3.3 The slice identity (`Lemma3/Slice.lean`)

`polyLog P w = Σ_{a ∈ P.roots} log(1 − a/w)` (multiset sum, principal `Complex.log`).

- **P1** `differentiableOn_polyLog`.
  - For a root `a` (`‖a‖ ≤ s`) and `s < ‖w‖`: `w ≠ 0` and `‖a/w‖ < 1`, so `1 − a/w ∈ slitPlane`
    (`Complex.mem_slitPlane_of_norm_lt_one` applied to `−a/w`).
  - Then `w ↦ log(1 − a/w)` is differentiable at `w` (`DifferentiableAt.clog`).
  - For the multiset sum, prove a small helper by `Multiset.induction_on`
    (`Multiset.map_cons`, `Multiset.sum_cons`, `DifferentiableOn.add`):
    `(∀ a ∈ m, DifferentiableOn ℂ (f a) U) → DifferentiableOn ℂ (fun w ↦ (m.map (f · w)).sum) U`.
- **P2** `tendsto_polyLog`.
  - `w⁻¹ → 0` along `cocompact ℂ`: `Filter.tendsto_inv₀_cobounded` with
    `Metric.cobounded_eq_cocompact`.
  - `ζ ↦ log(1 − aζ)` is continuous at `0` (`continuousAt_clog` at `1 ∈ slitPlane`), and
    `log 1 = 0`.
  - Rewrite `a/w = a * w⁻¹`, then do the same multiset induction with `Tendsto.add`; the sum of
    zeros is `0`.
- **P3** `exp_polyLog`.
  - `Complex.exp_multiset_sum` and `Multiset.map_map` give `exp(polyLog P w) = Π_a exp(log(1 − a/w))`.
    Each factor is `1 − a/w` (`Complex.exp_log`; nonzero since it lies in `slitPlane`).
  - `P = Π_{a∈roots}(X − C a)`: `Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP`,
    with `card roots = natDegree` from `(IsAlgClosed.splits P).natDegree_eq_card_roots`.
  - So `P.eval w = Π (w − a)` (`Polynomial.eval_multiset_prod`).
  - By multiset induction, `Π(1 − a/w) · w^{card} = Π(w − a)`. Divide by `w^{natDegree}` (`w ≠ 0`).
- **S** `re_lminus_eq_finsum`. Let `d = P.natDegree`.
  1. `exists_eq_polynomial_mul (s < R) hg hne` gives `P` (monic, roots `‖a‖ ≤ s`, multiplicities
     = orders on `D_R`) and `e` (holomorphic, zero-free on `D_R`) with `g = P·e` on `D_R`.
  2. `exists_log_of_convex isOpen_ball (convex_ball 0 R)` applied to `e` gives `ℓ` holomorphic on
     `D_R` with `exp ℓ = e`.
  3. For `|w| = ρ` (so `w ≠ 0`, `s < ‖w‖ < R`):
     `w^k exp φ(w) = g w = P(w) e(w) = w^d exp(polyLog P w) exp ℓ(w)` (P3).
     Hence `exp(φ w − polyLog P w − ℓ w) = w^{(d:ℤ) − k}`
     (`Complex.exp_sub`, `zpow_natCast`, `zpow_sub₀`, `div_eq_iff`).
  4. `ψ := φ − polyLog P − ℓ` is continuous on the circle. `eq_zero_of_exp_eq_zpow` gives
     `(d:ℤ) − k = 0`, so `exp ψ = 1 = exp 0` there.
  5. The circle is preconnected: `range_circleMap` with `isPreconnected_univ.image` and
     `continuous_circleMap`. `exists_int_of_exp_eq` (with `g := 0`) gives a constant `c` with
     `φ = polyLog P + (ℓ + c)` on the circle.
  6. `lminus ρ φ w = lminus ρ (polyLog P) w + lminus ρ (ℓ + c) w` (`lminus_congr`, `lminus_add`;
     `‖w‖ = 1 ≠ ρ`). This equals `polyLog P w + 0`, by `lminus_eq_self` (P1, P2, `s < ρ < 1`) and
     `lminus_eq_zero` (`r = R`, `ℓ + c` holomorphic on `D_R`).
  7. `Re polyLog P w = Real.log ‖exp(polyLog P w)‖` (`Complex.norm_exp`, `Real.log_exp`)
     `= Real.log ‖P.eval w / w^d‖ = Real.log ‖P.eval w‖` (P3, `‖w‖ = 1`).
  8. `log_norm_eval_eq_finsum hP hPg hroots (s < ‖w‖ = 1) (s < 1) (1 ≤ R)` converts this into the
     `finsum` over `ball 0 1`.

### 3.4 Helpers of `Lemma3.lean`

- **H1** (torus congruence): use `COC.torusAverage_congr` from `Basic.lean` (M00), whose hypothesis
  is `EqOn u v (torus |r₁| |r₂|)`; rewrite `|1| = 1` with `abs_one`. (An earlier local copy of this
  lemma was removed to avoid a name clash.)
- **H2** `re_circleAverage_circleAverage`.
  - `Complex.reCLM` and `ContinuousLinearMap.circleAverage_comp_comm` twice.
  - Integrability: the outer integrand `ξ₁ ↦ ∮ Φ(ξ₁,·)` is continuous on `sphere 0 1`
    (`continuousOn_circleAverage`), and the inner `Φ(ξ₁,·)` too (`hΦ`).
  - Use `Real.circleAverage_congr_sphere` on the outer average to rewrite the inner averages.
- **H3** `log_norm_eq_re_of_eq`: `norm_mul`, `norm_zpow`, `‖z_i‖ = 1`, `one_zpow`,
  `Complex.norm_exp`, `Real.log_exp`.
- **H4** `lemma3Correction_zero`: `reflectMinus_zero`, then `Complex.ext` (`simp` with `Complex.ext_iff`,
  `Complex.mul_re`, `Complex.I_re`, …): `−x + 0 + i Im x = −Re x`.
- **H5** `differentiableOn_lemma3Correction`: `(differentiableOn_lplus₁_lplus₂ hρ' hΦρ').neg`, plus
  `differentiableOn_reflectMinus hρ hΦρ`, plus a constant, restricted with
  `ball_subset_ball (min_le_left/right)`.
- **H6** `re_lemma3Correction`: `reflectMinus_eq_conj`, `Complex.conj_re`, and `re (I * ↑t) = 0`.
- **H7** `re_lminus₁_eq_finsum`. Apply **S** with `g = fun w ↦ H (w, z.2)`,
  `φ = fun w ↦ Φ (w, z.2) + n * log z.2`, and `k = m`.
  - `g` is holomorphic on `D_R`: `(w, z₂) ∈ ball 0 R` iff `‖w‖ < R`, since `‖z₂‖ = 1 < R` (sup
    norm). Compose `hH` with `w ↦ (w, z₂)`.
  - `hne` for `g`: from `hne` with `s < 1 = ‖z₂‖ < R`.
  - `hgφ`: `hHΦ` at `(w, z₂) ∈ annulus s R ×ˢ annulus s R` (`s < ρ = ‖w‖ < R`), and
    `z₂^n = exp(n log z₂)` (`Complex.exp_int_mul`, `Complex.exp_log`, `z₂ ≠ 0`).
  - Finally `lminus ρ φ z₁ = lminus₁ ρ Φ z + lminus ρ (const) z₁ = lminus₁ ρ Φ z`, by `lminus_add`
    (`‖z₁‖ = 1 ≠ ρ`) and `lminus_eq_zero` for the constant.
- **H8** `re_lminus₂_eq_finsum`: the same with `g = fun w ↦ H (z.1, w)`,
  `φ = fun w ↦ Φ (z.1, w) + m * log z.1`, and `k = n` (`mul_comm` to put `w^n` first).

### 3.5 `lemma3`

1. Set `s₀ := max s (1/2)`. Then `0 < s₀ < 1` and `s ≤ s₀`. `hne₀` (for `s₀`) follows from `hne`.
   Put `ρ := (s₀ + 1)/2 ∈ (s₀, 1)` and `ρ' := (1 + R)/2 ∈ (1, R)`.
2. `exists_log_prod_annulus` (`r₁ = s₀`, `r₂ = R`) gives `m, n, Φ` with `Φ` holomorphic on
   `A × A`, `A = annulus s₀ R`, and `H = z₁^m z₂^n e^Φ` there.
   - `hH.mono`: `A × A ⊆ ball 0 R` (sup norm, `Prod.norm_def`).
   - Zero-freeness: `hne₀`.
3. Take `G := lemma3Correction ρ ρ' Φ` and `R' := min ρ' ρ⁻¹ > 1` (`one_lt_inv₀`, `lt_min`).
4. *Holomorphy*: H5. `Φ` is continuous on the tori of radii `ρ`, `ρ'`, which lie in `A × A`
   (`sphere_subset_annulus`).
5. *Normalization*:
   - `G 0 = ↑(−(P₁⁺P₂⁺Φ 0).re)` (H4).
   - `P₁⁺P₂⁺Φ 0 = ∮∮_{T²} Φ` (`lplus₁_lplus₂_zero` with `r₁ = s₀`, `r₂ = R`).
   - The real part of that is `torusAverage (Re Φ) 1 1` (H2).
   - This equals `torusAverage (log‖H‖) 1 1` (H1, using H3 on `torus 1 1`).
6. *Boundary identity*: for `z ∈ torus 1 1`,
   - `log‖H z‖ + (G z).re = (Φ z).re − (P₁⁺P₂⁺Φ z).re + (P₁⁻P₂⁻Φ z).re` (H3, H6);
   - `= (lminus₁ ρ Φ z + lminus₂ ρ Φ z).re` (`sub_lminus₁_sub_lminus₂`, `ρ < 1 < ρ'`; take real
     parts of `Φ − P₁⁺P₂⁺Φ + P₁⁻P₂⁻Φ = P₁⁻Φ + P₂⁻Φ`, obtained with `linear_combination`);
   - `=` the two `finsum`s (H7, H8 with `s := s₀`).

## 4. Lean proof plan

| File | Content | Expected size |
|---|---|---|
| `Lemma3/Slice.lean` | P1–P3, S (+ multiset helpers) | 250–300 |
| `Lemma3.lean` | H1–H8, `lemma3` | 250–350 |

Risky steps:
- **S3** (algebra with `zpow` and `exp`). Keep everything as `exp(φ w) * w^k = …` and use
  `zpow_sub₀`, `zpow_natCast`; the case `w = 0` cannot occur on the circle.
- **P3** (polynomial as a product over roots). Use the multiset form throughout and avoid
  `Finset` with counts.
- **H2** (integrability side conditions of `circleAverage_comp_comm`): get them all from continuity
  with `ContinuousOn.circleIntegrable`.
- **Step 5** of `lemma3` assembles real/complex casts. State the intermediate equality
  `(P₁⁺P₂⁺Φ 0).re = torusAverage (fun z ↦ Real.log ‖H z‖) 1 1` first.

## 5. Notebook items (pp. 334–341)

- **D (divergence).** Lemma 3 is formalized in divisor form only, with a Laurent-projection proof
  (M04) instead of Andersson's kernel and Stokes' formula on `Δ`.
  - Our `u = log|H| + Re G` has the boundary values `M̃(θ_H)` on `T²`: the `Δ`-term vanishes since
    `θ_H = 0` near `T²`.
  - `u` differs from the minimal solution `M(θ_H) = u − Πu` by a pluriharmonic function.
- **S (simplification).** At the divisor level the paper's regularity issues do not arise: all
  integrals are over circles strictly inside the domain of holomorphy.
- **G (gaps in the paper's proof of Lemma 3; none affects the divisor form).**
  1. The minimal-`L²(T²)` kernel is obtained "formally" from Andersson's weighted kernels by
     letting `α_j → −1` (T 551–553); the limit is not justified.
  2. `M(θ) ∈ C^∞(D̄²)` is asserted (T 693), though the kernels `m₀, m₁, m₂` are singular.
  3. Stokes is applied on `{|ξ₂| < |ξ₁|}`, whose boundary `Δ` is a cone, singular at `0`, with a
     singular kernel. The excision only treats `ξ₁ = z₁` for `z ∈ D²`. The passage to `T²` is by
     "`C^∞` up to the boundary" (T 746–750, 822–826).
  4. The orientation of `Δ` is never fixed (S1 in `fixed/SOURCE_DIFFERENCES.md`); the sign of the
     `Δ`-term in (22) is then ambiguous. This is immaterial since the term vanishes in the
     application.
  5. The existence of some smooth solution `u` of `i∂∂̄u = θ` on `D̄²`, needed to define `M(θ)` by
     (7), is used tacitly.
- **E2** (p. 336, T 605): `I₁K₁(∂̄₂u)` should be `I₁K₂(∂̄₂u)` (confirmed in the TeX; the term
  comes from `I₁(I₂ − S₂)u`).
- **E8** (p. 339, (18), T 815–816): `dξ₂ dξ̄₂` should be `dξ₂ ∧ dξ̄₂`.
- **E3** (p. 340, (21), T 877): `dξ₁ ∧ dξ₁` should be `dξ₁ ∧ dξ̄₁` (confirmed on the render).
- **E13** (p. 334, T 534–535): the `∧` before `θ` is missing in the statement (confirmed on the
  render).
- **H1** (p. 334 vs pp. 341–342): `|ξ_j| ≤ 1` in the statement vs `< 1` in (22). This is immaterial;
  in divisor form all zeros of the slices lie in `|a| ≤ s < 1`.
- **S1** (orientation of `Δ`) and **H7** (vanishing of the `Δ`-term): moot at the divisor level,
  where `θ = 0` near `T²` (§1).
- **N4** (normalization of `∫ θ_jj`): the formalization counts zeros, so no constant appears. The
  paper's `(1/π) ∫ ⋯ iθ₁₁ dξ₁∧dξ̄₁` equals `Σ_a ord_a log|1 − a z̄₁|` exactly.
- **README corrections.**
  - §3.3 "they commute by Fubini" is not needed, given the nesting convention.
  - The example `H = z₁z₂ − 1/2` needs `s ≥ 1/√2`; both sides of (★) equal `2 log|z₁z₂ − 1/2|`.
- **Contract issue (M03), fixed meanwhile.** The first draft of `exists_eq_polynomial_mul` was false
  (multiplicity conjunct for `‖a‖ ≥ R`). The current contract restricts it to `a ∈ ball 0 R`
  (§3.0 item 7).

## Implementation notes

**December 2026.** `polyLog P` is now `rootLog P.roots`, with `rootLog` in `OneVar/RootLog.lean`, shared with the proof of Proposition 2
(M13). P1–P3 follow from the lemmas on `rootLog`; `differentiableOn_polyLog` has the hypothesis `0 ≤ s`.

- All declarations of `Lemma3/Slice.lean` and `Lemma3.lean` are proved without deviation from §3.
- New helper in `Slice.lean`: `exists_const_of_exp_eq` (steps S3–S5: the logarithm `φ` equals
  `polyLog P + (ℓ + c)` on the circle). `Slice.lean` imports `OneVar` for `M03`.
- `lemma3` follows the referee's compiled assembly (`scratch/rv2/Assembly.lean`); `re_lminus₁_eq_finsum`
  and `re_lminus₂_eq_finsum` follow `SliceGlue.lean`.

