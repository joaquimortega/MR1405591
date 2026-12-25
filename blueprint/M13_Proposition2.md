# M13. Proposition 2 and Rudin's theorem in `Dⁿ`

Paper: Proposition 2 (p. 329, proof p. 345) and Rudin's theorem ([Ru1], quoted on p. 327 and used on p. 345).
Lean: `CharpentierOrtegaCerda/Rudin/{Defs,Corner,Logarithm,Projection,Moments,SlicePoles}.lean` (namespace `COC.Rudin`) and `Proposition2.lean`.
Depends on M03 (factorization on a disc) and M04 (`exists_log_of_convex`, `lminus`). Adapted from the formalization of the thesis (`VENDORED.md`).

## 1. Statements
```lean
theorem proposition2 {F h : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : IsBoundedHolomorphicOn h (ball 0 1)) {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hTU : {z | ∀ j, ‖z j‖ = 1} ⊆ U) (hFh : SameDivisorOn F h (U ∩ ball 0 1)) :
    ∃ f : (Fin n → ℂ) → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f F (ball 0 1)

theorem proposition2_bidisc {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : IsBoundedHolomorphicOn h (ball 0 1)) {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hTU : torus 1 1 ⊆ U) (hFh : SameDivisorOn F h (U ∩ ball 0 1)) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f F (ball 0 1)

theorem rudin_polydisc {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hTU : {z | ∀ j, ‖z j‖ = 1} ⊆ U)
    (hF0 : ∀ z ∈ U ∩ ball 0 1, F z ≠ 0) :
    ∃ f : (Fin n → ℂ) → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f F (ball 0 1) ∧
      ∃ r' < (1 : ℝ), ∃ c > (0 : ℝ), ∀ z : Fin n → ℂ, (∀ j, r' < ‖z j‖ ∧ ‖z j‖ < 1) →
        c ≤ ‖f z‖
```
`X = div F`, `Y = div h`. "`X = Y` in the neighbourhood `U` of `Tⁿ`" is an equality of divisors in the open set `U ∩ Dⁿ` (N-06). That a divisor of `Dⁿ` is
given by one function `F` is part of the encoding (D-01); for `n = 2` it is proved (M14).

**Difference with the paper.** The paper splits `X = X′ + X″`, `Y = Y′ + Y″` into the irreducible components that meet `ϑ(Tⁿ)` and the others, and applies Rudin's theorem, which it quotes, to
`X″` and `Y″`. Here `q = F/h` is studied directly near `Tⁿ`: `q = z^m e^g`, and `g` is a holomorphic function in `Dⁿ` plus a bounded one. No components are needed, and Rudin's theorem, with its lower bound (N-46), is the case `h = 1`.
In what follows `H` is `F`, `corner r = {z : r < |z_j| < 1 for all j}`; every neighbourhood of `Tⁿ` contains a corner in `Dⁿ` (`exists_corner_subset`).

## 2. Proof

**Step 0. Reductions.** `n = 0`: `e = 1`. If `h ≡ 0`: `f = 0`, `e = 1`. Replace `r` by `max(r,½)`. So `n ≥ 1`, `h ≢ 0`, `0 < r < 1`. `A_r = {r < |ζ| < 1}`; `C' = A_r^{n-1}`.
*Identity theorem, for Lean:* for `F` holomorphic on a connected open set of a normed space, zero near a point: the interior of the zero set is closed in the domain (if `p` is in its closure take a ball around `p`, a point of the interior in it, and the complex lines through that point).
No analyticity in several variables is needed.

**Step 1. Logarithm.** `S = {w : log r < Re w_j < 0}` is convex, so `q(e^{w₁},…,e^{w_n}) = e^{G(w)}`, `G` holomorphic. `G(w+2πi e_j)-G(w) ∈ 2πiℤ` is continuous, so it is a constant `2πi m_j`. `G(w)-∑m_jw_j` is periodic, so it is `g(e^{w₁},…)` with `g` holomorphic on `corner r`, and
`q = z^me^g`. (`COC.exists_log_prod_annulus` is this for `n = 2`.)

**Step 2. Lemma A (uniform denominators).** *For each `j` there is `N` such that for **every** `z' ∈ C'` there are a polynomial `A ≠ 0` of degree `≤ N` and `E` holomorphic in `D` with `A(ζ)q(ζ,z') = E(ζ)` on `A_r`* (`ζ` in the place `j`).
*Proof.* Fix `s₀ ∈ (r,1)`, `c_k(z') = (1/2πi)∮_{|ζ|=s₀}ζ^kq(ζ,z')dζ`, `k ≥ 0`: holomorphic in `C'`, independent of `s₀`. For `N ∈ ℕ` and `i : Fin(N+1) → ℕ` let `d_{N,i} = det(c_{i(a)+b})_{0≤a,b≤N}`, and `Z_N = {z' ∈ C' : d_{N,i}(z') = 0 for all i}`.
1. *If `α ∈ ℂ^{N+1}`, `α ≠ 0`, and `∑_bα_bc_{k+b}(z') = 0` for all `k ≥ 0`, then `z' ∈ Z_N`* (`Matrix.exists_mulVec_eq_zero_iff`). *Conversely, if `z' ∈ Z_N` there is such an `α`:* the rows `w_k = (c_k,…,c_{k+N})` do not span `ℂ^{N+1}`, because from a spanning family one could extract `N+1`
   independent rows, with determinant `≠ 0`; take a nonzero linear form that vanishes on their span.
2. *`α` as in 1 gives the lemma at `z'`.* `A = ∑α_bζ^b`, `F = Aq(·,z')`: `∮ζ^kF = 0` for all `k ≥ 0`, so for `|w| > s₀`, `∮F(ζ)(ζ-w)^{-1}dζ = -∑_kw^{-k-1}∮ζ^kF = 0`. The negative Laurent part of `F` is `0` and `F` is equal to its nonnegative part, which is holomorphic in `D`.
3. *Good slices.* Let `h(·,z') ≢ 0`. There are `r < r₂ < R < 1` with `h(·,z') ≠ 0` for `r₂ < |ζ| < R`, and `h(·,z') = Pv` on `|ζ| < R`, `P` monic, `v` holomorphic and zero-free (`COC.exists_annulus_ne_zero`, `COC.exists_eq_polynomial_mul`). On `r < |ζ| < R`, `Pvq = H`, and `Pq = H/v` there (both sides are continuous and
   agree outside the zeros). So `∮_{|ζ|=s}ζ^kPq = 0` for `r < s < R`, and `z' ∈ Z_N` with `N = deg P`. Common zeros of `H` and `h` play no role.
4. *Baire.* `C'* = {z' ∈ C' : h(·,z') ≢ 0}` is open in `ℂ^{n-1}` and nonempty. By 3 `C'* = ⋃_N(C'* ∩ Z_N)`, closed in `C'*`; by `IsOpen.baireSpace` and `nonempty_interior_of_iUnion_of_closed` some `Z_N` contains a nonempty open set.
5. The `d_{N,i}` are holomorphic in the connected set `C'` and vanish on an open set, so `Z_N = C'`. Now 1 and 2 for every `z'`. ∎
*Instead of Baire:* near a good `z₀'` the degree of `P` is constant (`COC.eventually_zeroCount_eq_snd`, stated for a parameter in `ℂ`; to be generalized). Baire costs less.

**Step 3. Lemma B.** *With `N` from Lemma A and `m = m_j`, for every `z' ∈ C'`: on `A_r`, `q(ζ,z') = ζ^m·∏_{i≤p}(1-a_i/ζ)·∏_{i≤l}(1-b_i/ζ)^{-1}·v(ζ)`, `|a_i|,|b_i| ≤ r`, `l ≤ N`, `p = l+m`, `v` holomorphic and zero-free in `D`. Hence for `r < s < 1`*
`|L⁻_jg| ≤ (2N+|m|)·log(1/(1-r/s))` *on `{z ∈ corner r : |z_j| > s}`.*
*Proof.* `A = A₁A₂`, `A₁` monic with the roots in `|ζ| ≤ r`, `A₂` the rest. `E₁ = A₁q` on `A_r`, `E₁ = E/A₂` on `|ζ| < r+ε` (no roots of `A₂` there): they agree on the overlap, so `E₁` is holomorphic in `D`; it has no zeros in `A_r`. So `E₁ = Pv`, `P` monic with the roots in `|ζ| ≤ r`, `v` zero-free in `D`.
With `p = deg P`, `l = deg A₁`: `q = ζ^{p-l}∏(1-a_i/ζ)∏(1-b_i/ζ)^{-1}v`. The three last factors have holomorphic logarithms on `A_r` and so does `ζ^{-m}q` (it is `e^g` times a constant), so `ζ^{p-l-m}` has one, and `p-l = m` (`COC.eq_zero_of_exp_eq_zpow`). Then
`g(·,z') = ∑Log(1-a_i/ζ)-∑Log(1-b_i/ζ)+V+const`, `V` holomorphic in `D`; `L⁻` kills `V+const` and fixes `Log(1-a/ζ)` (holomorphic for `|ζ| > |a|`, `0` at `∞`), and `|Log(1-w)| ≤ log(1/(1-|w|))`. ∎
(No study of `1/q` and no density argument: roots common to `P` and `A₁` cancel in the sum.)

**Step 4. One variable at a time**. `L⁺_jF(z) = (1/2πi)∮_{|ζ|=σ}F(…,ζ,…)(ζ-z_j)^{-1}dζ`, any `σ ∈ (r,1)` with `σ > |z_j|`; `L⁻_jF(z) = -(1/2πi)∮_{|ζ|=σ}(same)`, `σ ∈ (r,|z_j|)`; `F = L⁺_jF+L⁻_jF`. Let `U_j = {z ∈ Dⁿ : |z_i| > r for i > j}`, `g⁽⁰⁾ = g` on `U₀ = corner r`,
`g⁽ʲ⁾ = L⁺_jg⁽ʲ⁻¹⁾`, holomorphic on `U_j` (parametric integral; two values of `σ` agree). *Claim:* there are `r < r₁ < … < r_n < 1` with `g-g⁽ʲ⁾` bounded on `corner r_j`. Indeed
`g-g⁽ʲ⁾ = (g-g⁽ʲ⁻¹⁾)+L⁻_jg-L⁻_j(g-g⁽ʲ⁻¹⁾)`; the first is bounded by the induction, the second by Lemma B, and if `|g-g⁽ʲ⁻¹⁾| ≤ M` on `corner r_{j-1}` (`r₀ = r`, `M = 0` for `j = 1`), then with `σ = (r_{j-1}+r_j)/2` the third is `≤ Mσ/(r_j-σ)` on `corner r_j`, because moving `z_j` to `|ζ| = σ` stays
in `corner r_{j-1}`. So `g₊ = g⁽ⁿ⁾` is holomorphic on `U_n = Dⁿ` and `|g-g₊| ≤ M'` on `corner r'`, `r' = r_n`. No commutation, no sets `S`, no Laurent series in `n` variables.

**Step 5. End.** `e = e^{-g₊}`, `f = He`; on `corner r'`, `|f| = |h||z^m||e^{g-g₊}| ≤ C∏r'^{-|m_j|}e^{M'}`. For `z ∈ Dⁿ` take `ρ` with `max(r',|z_j|) < ρ < 1` and the maximum principle in each variable. If `h = 1`, `|f| ≥ ∏r'^{|m_j|}e^{-M'} > 0` on `corner r'` (for `m_j ≥ 0`, `|z_j|^{m_j} ≥ r'^{m_j}`; for
`m_j < 0` it is `≥ 1`). ∎

## 3. Lean names
Step 1 `exists_log_corner`; step 2 `exists_denominator`; step 3 `norm_lminus_le_of_denominator`; step 4 `exists_sub_bounded`; steps 0 and 5 `exists_bounded_mul_exp`,
`norm_le_of_le_on_corner`, `exists_bounded_of_corner`, `exists_bounded_of_nhds`, `Rudin.rudin_polydisc_nhds`.
