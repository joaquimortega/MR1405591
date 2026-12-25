# M15. Theorem 3

Paper: Theorem 3 (p. 330, proof pp. 345–346).
Lean: `CharpentierOrtegaCerda/Factorization/{Coprime,Gluing}.lean` (namespace `COC.Factorization`, adapted from the formalization of the thesis, `VENDORED.md`), `VanishingOrder.lean`, `Theorem3.lean`.
Depends on M10 (Theorem 1), M03 (local constancy of the zero counts), M14 (Cousin II).

## 1. Statement
```lean
theorem theorem3 {F h : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hh : IsBoundedHolomorphicOn h (ball 0 1)) (hh0 : ∃ z ∈ ball (0 : ℂ × ℂ) 1, h z ≠ 0) {r : ℝ}
    (hr : r < 1) (hFh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ →
      vanishingOrder F z = vanishingOrder h z) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ × ℂ) 1, f z ≠ 0) ∧ DivisorLEOn F f (ball 0 1)
```
`X = div F`, `Y = div h`. "`X = Y` on `Δ_r`" is reading (ii) of N-07: the same multiplicity at each point of `Δ_r`, where the multiplicity is `vanishingOrder`, the smallest order at `t = 0` of `t ↦ f(p + tv)`, `v ∈ ℂ²`.
`theorem3_of_le` only asks `ord F ≤ ord h` on `Δ_r`. `h ≢ 0` and `f ≢ 0` are implicit in the paper (D-07).

## 2. Factorization without common factors
**Proposition.** `F, h` holomorphic in `D²`, `≢ 0`. There are `A, B` holomorphic in `D²`, `≢ 0`, with `F B = h A`, whose common zeros are isolated (`exists_coprime_factorization`).
1. *Local* (`Coprime.lean`). At `p`, after a linear change of variables, `F(p₁,·) ≢ 0` and `h(p₁,·) ≢ 0`. By the Weierstrass preparation theorem `F = uP`, `h = vQ`, with `P, Q` monic polynomials in the second variable and `u, v` without zeros. Divide `P` and `Q` by their
   greatest common divisor in `K[X]`, `K` the field of meromorphic germs in the first variable at `p₁`, and clear the denominators: `P B = Q A`, where `UA + VB = 1` in `K[X]`. So the common zeros of `A, B` near `p` have first coordinate `p₁`, and, after dividing the
   coefficients by a power of `z₁ - p₁`, there are finitely many.
2. *Gluing* (`Gluing.lean`). Two such pairs satisfy `A B′ = A′ B`, so `A/A′ = B/B′` is holomorphic without zeros outside isolated points; by Hartogs' theorem it extends to them, and so does its inverse. These units are the data of a second Cousin problem; its solution
   (M14) corrects the local pairs to a global one.

`div A` is the sum of the components of `X`, each with the excess of its multiplicity over the one in `Y`. This replaces the splitting `X = X′ + X″` of the paper.

## 3. "A curve, not a point"
**Lemma** (`frequently_eq_zero_of_norm_eq`). `A` holomorphic near `p`, `A(p) = 0`, `|p₁| = |p₂|`, `p ≠ 0`. Then `p` is an accumulation point of `{A = 0} ∩ Δ`, `Δ = {|z₁| = |z₂|}`.

*Proof.* Let `c = p₁/p₂`, `|c| = 1`, `Ψ(w,s) = (c e^s(p₂+w), p₂+w)`. For real `τ` the disc `Ψ(·,iτ)` is contained in `Δ`. Suppose `p` is isolated. Then there is `ε ∈ (0,1)` such that `A(Ψ(w,iτ)) ≠ 0` for `|w| ≤ ε`, `|τ| ≤ ε`, `(w,τ) ≠ (0,0)`:
indeed `Ψ(w,iτ) = p` forces `w = 0` and `e^{iτ} = 1`, so `τ = 0`. The function `w ↦ A(Ψ(w,0))` has in `|w| < ε` the only zero `w = 0`, of finite order `≥ 1`. By the local constancy of the number of zeros (`eventually_zeroCount_eq`, M03),
`w ↦ A(Ψ(w,iτ))` has zeros in `|w| < ε` for small `τ ≠ 0`: contradiction. ∎

The paper says that the two sides of `Δ` are pseudoconvex, which is not the reason (N-48); the correction in the notebook uses that `log|z₁/z₂|` is harmonic on the component. This proof uses that `Δ` is a union of complex discs, and needs no component.

## 4. Orders of vanishing
1. `f ≢ 0` in a convex open set: `ord_p f < ∞` (restrict to the line from `p` to a point where `f ≠ 0`; `vanishingOrder_lt_top`).
2. `F B = h A` near `q`, `A(q) = 0`, `B(q) ≠ 0`: on each line `ord F = ord F + ord B = ord h + ord A ≥ ord_q h + 1`. So `ord_q F ≥ ord_q h + 1` (`vanishingOrder_add_one_le`).
3. If `f = gh` with `g` holomorphic without zeros near `p`, `ord_p f = ord_p h` (`SameDivisorOn.vanishingOrder_eq`).

## 5. Proof of Theorem 3
1. `F ≢ 0`: at a point of `Δ_r` its order is at most the finite order of `h`. Take `A, B` from 2.
2. `A ≠ 0` at the points of `Δ_r` other than the origin. If `A(p) = 0`, by 3 there are points `q ∈ Δ_r`, `q ≠ p`, as near to `p` as we want, with `A(q) = 0`; the common zeros are isolated, so `B(q) ≠ 0` for some of them. By 4.2 `ord_q F > ord_q h`: contradiction.
3. The tori `|z₁| = |z₂| = rudinRadius r t` lie in `Δ_r` and do not contain the origin. Theorem 1 gives a bounded `a = cA`, `c` holomorphic without zeros.
4. `f = ah = cAh = (cB)F` is bounded, `≢ 0`, and `F` divides it. ∎
