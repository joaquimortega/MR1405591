# M14. Every divisor of the bidisc is principal

Paper: used without comment (p. 331, "there is an holomorphic function `h`, such that defines `E`").
Lean: `CharpentierOrtegaCerda/Cousin/{Defs,Principal,One,Splitting,Two}.lean` (namespace `COC.Cousin`). Adapted from the formalization of the thesis (`VENDORED.md`).
Used by M15 (Cousin II for the global factorization). It also justifies the encoding D-01.

## 1. Statement
```lean
theorem divisor_principal {ι : Type v} {U : ι → Set (ℂ × ℂ)} {f : ι → ℂ × ℂ → ℂ}
    (hf : IsCousinDatum (ball (0 : ℂ × ℂ) 1) U f) :
    IsPrincipal (ball (0 : ℂ × ℂ) 1) U f
```
`IsCousinDatum Ω U f`: the `U i` are an open cover of `Ω`, `f i` is holomorphic in `U i` and not zero in any nonempty open subset, and `f i / f j` is holomorphic without zeros in `U i ∩ U j`.
`IsPrincipal Ω U f`: there is `F` holomorphic in `Ω` with `F / f i` holomorphic without zeros in each `U i`. That an analytic set of pure dimension 1 has reduced local equations is not formalized.

## 2. Cousin II ⇒ every divisor is principal
A Cousin datum is a cover `U i` of `Ω` with `f i` holomorphic in `U i`, not zero in any open subset, and `f i = g f j` on `U i ∩ U j` with `g` holomorphic without zeros.
Choose `g i j`. On `U i ∩ U j ∩ U k` the relation `g i j · g j k · g k i = 1` holds where `f i ≠ 0`, a dense set, so everywhere by continuity; likewise
`g i j · g j i = 1`. Cousin II gives `G i` with `g i j = G i / G j`; `F = f i / G i` is well defined, holomorphic, and `F ∼ f i` on `U i`.

## 3. Cousin I in the bidisc
1. If `∂̄u = ω` is solvable in `Ω` for every smooth closed `(0,1)`-form (`DbarSolvable Ω`): partition of unity `ρ_k`, `g_i = ∑_k ρ_k f_{ik}`, `ω = ∂̄g_i`, `∂̄u = ω`; the functions `g_i - u` solve the
   problem (`cousinOne_of_dbarSolvable`).
2. The bidisc has this property (`dbarSolvable_bidisc`), by the theorem of Tau Ceti for polydiscs.

## 4. Cousin II in the bidisc
Cousin's original method, instead of `H²(D²,ℤ) = 0`. For `K ⊆ D²`, **`Solved K`**: there are `N` open, `K ⊆ N ⊆ D²`, and `g i` holomorphic without zeros on `U i ∩ N` with `f i j = g i / g j` on `U i ∩ U j ∩ N`.
1. *Local.* If `K ⊆ U k`, then `Solved K`: `N = U k`, `g i = f i k`.
2. *Splitting.* `D₁, D₂, W ⊆ ℂ` open, `h` holomorphic in `(D₁ ∩ D₂) × W`: near a compact product contained in `(D₁ ∪ D₂) × W`, `h = h₁ - h₂`, `h_j` holomorphic in `D_j × W`. With a smooth partition `χ₁ + χ₂ = 1`, `v₁ = χ₂h`,
   `v₂ = -χ₁h`, `∂̄v₁ = ∂̄v₂` is a closed form in `(D₁ ∪ D₂) × W`; if `∂̄u` is this form near the compact product, `h_j = v_j - u`.
3. *Merging.* `A₁, A₂, B` compact and convex with `Solved (A₁ × B)`, `Solved (A₂ × B)`: `Solved ((A₁ ∪ A₂) × B)`. Near `(A₁ ∩ A₂) × B` the quotient of the two solutions does not depend on the index and has no zeros, so it is `e^h`; split `h`. The same in the
   other variable, by the symmetry `(z,w) ↦ (w,z)`.
4. *Compact products.* `Solved (A × B)` for `A, B ⊆ D` compact and convex: subdivide a box of `ℝ⁴` (`BoxIntegral.Box.subbox_induction_on'`), with 1 for the small pieces and 3 for the unions.
5. *Exhaustion.* `P_n = ball 0 (1 - 1/(n+2))`, `gⁿ` solutions on `P_n`, `g^{n+1}_i = e^{h_n}gⁿ_i`, and for `n ≤ m` let `S_m - S_n` be the sum of the `h_j`, `n ≤ j < m`, on `P_n`. These functions are an additive cocycle for the cover `{P_n}`; Cousin I gives `k_n` with `S_m - S_n = k_m - k_n`,
   and `G_i = gⁿ_i e^{-k_n}` does not depend on `n` and solves the problem.
