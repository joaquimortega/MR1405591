# M16. Theorem 1′ and Lemmas 3, 4 for general forms and currents

Paper: §2.1–2.3 (pp. 334–345). Lean: `CharpentierOrtegaCerda/Currents.lean` (the three theorems), `CharpentierOrtegaCerda/Currents/` (namespace `COC.Currents`), library `ZeroSetsBidisk/`.
The files are copies from the formalizations of the thesis (MR2714969), of which this paper is a part, and of MR1611181 (`VENDORED.md`); they keep the numbers of the thesis: Theorem 2.1′ = Theorem 1′, Lemma 2.5 = Lemma 3, Lemma 2.6 = Lemma 4, Lemma 2.7 = the formula of
Jensen type in the bidisc. Independent of M04, M07–M09, which prove the divisor forms by another argument.

## 1. Statements
* `theorem1'_current`: a closed positive current `Θ` with (a), (b), (c) has a solution `u ≤ 0` of `i∂∂̄u = Θ`, and `∫_{D²}|u| ≤ C(M+A)` with `C` absolute.
* `lemma3_current`: a closed real `(1,1)`-form with coefficients in `C^∞(D̄²)` (restrictions of functions of `C^∞(ℂ²)`) has a solution in `C^∞(D̄²)` with the boundary values of Lemma 3.
* `lemma4_current`: Lemma 4, with (a'), (b'), (c').

**Encoding.** `Θ` is given by its coefficients `θ_jk = ∂_j∂̄_k u`, functionals on test functions, with positivity and `∂Θ = ∂̄Θ = 0` (`ZB.ClosedPositiveCurrent`). The slices `θ₁₁(·,z₂)`, `θ₂₂(z₁,·)` are measures `κ₁(z₂)`, `κ₂(z₁)` defined for almost every `z₂`, `z₁`
(`ZB.IsSlicing`; they exist and are unique a.e.), so (b), (b') are for almost every `z`: it is the only meaning they can have for a current. (c) is `∫δ(θ₁₁+θ₂₂) ≤ A`, comparable with `∫δ|θ|` as `2|θ₁₂| ≤ θ₁₁+θ₂₂`. `r_n = 0` is allowed.

## 2. Lemma 3
1. *A smooth potential* (`Currents/Form/`). `a_k(z) = ∫₀¹ tΣ_j z_jθ_jk(tz)dt` satisfies `∂̄_l a_k = ∂̄_k a_l` and `∂_j a_k + conj(∂_k a_j) = θ_jk` in `D̄²` (the second one is `∫₀¹ d/dt[t²θ_jk(tz)]dt`). If `∂̄v = Σa_k dz̄_k` in `D̄²`, `u = 2Re v` has `∂_j∂̄_k u = θ_jk`.
2. *`∂̄v = a` smooth up to the boundary.* `v₁` = Cauchy transform of `χa₁` in the first variable. `b = a₂ - ∂̄₂v₁` is holomorphic in `z₁` for `|z₂| ≤ 1`. Its Taylor coefficients `b_n(z₂)`, given by integrals over `|z₁| = 1`, make sense for all `z₂` and decrease rapidly with their derivatives;
   `β = Σχ(z₂)b_n(z₂)z₁ⁿη(n(|z₁|²-1))` is in `C^∞(ℂ²)`, equal to `b` in `D̄²` and holomorphic in `z₁` for `|z₁| < 1` and every `z₂`. `v₂` = Cauchy transform of `χβ` in the second variable; `v = v₁+v₂`.
3. *Boundary values* (`Lemma25*.lean`). With Fourier series on `T²`: let `a = ξ₁ξ̄₂θ₁₂`, `W₁(z) = (4/π)∫_D log|1-ζ̄z₁| θ₁₁(ζ,z₂)dm(ζ)`, `W₂(z) = (4/π)∫_D log|1-ζ̄z₂| θ₂₂(z₁,ζ)dm(ζ)` (so `½(W₁+W₂)` is the second term of Lemma 3) and `V(z) = (1/2π²)Re∫_{T²}log(1-ξ̄₁z₁)log(1-ξ₂z̄₂)(a-ā)dφ₁dφ₂`. The Fourier coefficients of `u - ½(W₁+W₂) - V` of frequency `(m,n)`, `mn < 0`, vanish (Green's formula in each
   variable). So this function is on `T²` the real part of a holomorphic function `G`, smooth up to the boundary, and `ũ = u - Re G` is the solution.
4. *The term over `Δ`.* On `T²`, `θ = i(a-ā)dφ₁∧dφ₂`. The form integrated over `Δ` is exact, so with `Δ` oriented as the boundary of `{|ξ₂|<|ξ₁|}`, the orientation that (18)–(21) need, `V = +(1/2π²)Re{i∫_Δ d(…∧θ)}`: the printed sign is wrong for that orientation (N-30). Lean has the form over `T²`; the
   passage to `Δ` is this remark.

## 3. Lemma 4 (`Lemma26*.lean`)
1. There is `w ∈ L¹(D²)` with `i∂∂̄w = Θ`, by (b'), (c') (`ZB.theorem24`, MR1611181). `w_ε(z) = (w*χ_ε)((1-2ε)z)` is smooth near `D̄²`; `θ^ε₁₂ = 0` near `T²`; the masses of its slices on `T²` are averages of those of `Θ` over the corner, so `≤ M`.
2. Lemma 3 for `w_ε`: `V = 0`, `ũ_ε ≤ C₀M` on `T²`, hence in `D²`. `U = C₀M - ũ_ε ≥ 0`.
3. Lemma 2.7. Let `X_t = (D_t×T_t) ∪ (T_t×D_t)` with the measure `dm×dφ`, and `m(s) = ∫_{D_s×D_s}(θ^ε₁₁+θ^ε₂₂)`. As `i∂∂̄U = -θ^ε`, `∫_{X_1}U = 2∫_t^1 s(∫∫U(se^{iα},se^{iβ})dαdβ)ds + ∫_{X_t}U - 4∫_t^1 m(s)ds/s`. As `U ≥ 0`,
   `t∫_{X_t}U ≤ t∫_{X_1}U + 4∫_0^1 m(s)ds = t∫_{X_1}U + 4∫(1-‖z‖)(θ^ε₁₁+θ^ε₂₂)`, and `∫_{D²}U = ∫_0^1 t(∫_{X_t}U)dt ≤ ½∫_{X_1}U + 4∫(1-‖z‖)(θ^ε₁₁+θ^ε₂₂)`. Finally `∫_{X_1}U ≤ ∫_{T²}U + 2πM = 4π²C₀M + 2πM`, `C₀ = 2 log 2/π`. No reduction to `θ = 0` near `0` is needed.
4. `h_ε = w_ε - ũ_ε` is pluriharmonic and bounded in `L¹`: locally uniform limit along a sequence.

## 4. Theorem 1′ (`PullBack.lean`, `Theorem21Prime.lean`)
The pull-backs of `Θ` by `(r¹_nξ₁, r²_nξ₂)` (with the factors `r^j_n r^k_n` in `θ_jk`: without them they are not closed if `r¹_n ≠ r²_n`) satisfy (a'), (b'), (c') with `A_n ≤ 4A`. The solutions `v_n`, scaled back, have a limit: their differences `v_n - v_N` are pluriharmonic on the smaller bidiscs and converge locally uniformly along an ultrafilter.

## 5. Notebook items
N-26 (none of the five steps occurs in this proof; the potential of step 4 is constructed), N-30 (sign of the `Δ`-term), N-32, N-34, N-38, N-40; D-01, D-02.
