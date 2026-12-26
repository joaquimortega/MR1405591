# M08 — Lemma 4 (divisor form)

Paper: §2.2 (heading T 919); Lemma 4 (label `Rudin`), statement pp. 341–342 (TeX 925–952); proof
pp. 342–344 (TeX 956–1115), printed equations (23) (label `18`, T 989–1000), (24) (`Lvora`),
(25) (`green`). Checked against the PDF renders of
pp. 341–344.

Lean file: `CharpentierOrtegaCerda/Lemma4.lean`.

Depends on:
- M07: `COC.lemma3`.
- M03: `COC.exists_eq_polynomial_mul`, `COC.log_norm_eval_eq_finsum`,
  `COC.norm_eval_le_two_pow`.
- M02: `COC.norm_le_of_forall_mem_torus`.
- M00: `torus`, `torusAverage`, `zeroCount`.

Used by: M09 (`theorem1'`, through `lemma4_strong` or `lemma4`) and M11 (`rudin`, lower bound,
through `lemma4_strong`).

## 1. The paper's statement and proof

**Statement** (pp. 341–342, T 925–952):

> **Lemma 4.** Let `θ = i Σ θ_ij dξ_i ∧ dξ̄_j` be a closed positive `(1,1)` current in `D²` which
> satisfies
> - (a′) there exists `r ∈ (0,1)` such that the support of `θ₁₂` is contained in
>   `D × D_r ∪ D_r × D`;
> - (b′) `sup_{|z₁|>r, |z₂|>r} { ∫_{|ξ₁|<1} θ₁₁(ξ₁,z₂) + ∫_{|ξ₂|<1} θ₂₂(z₁,ξ₂) } ≤ M`;
> - (c′) `A = ∫_{D²} δ_{∂D²} |θ| < ∞`.
>
> Then there exists a solution `u` to the equation `i∂∂̄u = θ` such that
> (i) `u ≤ 0`; (ii) `‖u‖_{L¹(D²)} ≤ C(M + A)`, `C` being a universal constant.

**Proof** (pp. 342–344):
1. Regularize: `θ^ε = (θ ∗ χ_ε)((1 − ε)z)`, so `θ^ε ∈ C^∞(D̄²)` and
   `Supp θ^ε₁₂ ⊂ D × D_{r₁} ∪ D_{r₁} × D`.
2. Take `u^ε = M̃(θ^ε)` from Lemma 3. On `T²` it is given by (23). Its `Δ`-term vanishes
   (T 1001–1013).
3. Bound `u^ε ≤ (log 2/π){∫ iθ^ε₁₁ dξ₁∧dξ̄₁ + ∫ iθ^ε₂₂ dξ₂∧dξ̄₂} ≤ CM`, using
   `log|1 − ξ₁z̄₁| ≤ log 2`. The bound extends to `D²` since `u^ε` is psh.
4. Then come the `L¹(T²)` bound, Poisson–Jensen on `D × T` ((24)), the Green function estimate
   ((25)), and the `L¹(D²)` bound `C(M + A)`.
5. Pass to a weak limit `v`, and take `u = v − M`.

**The divisor form.** `θ = θ_H` with `H` holomorphic near `D̄²` and zero-free on a product of
annuli `{s < |z_i| < R}`. This is the regularized situation of the proof, with (a′) in the strong
form "`θ = 0` near `T²`". The counts on `T²` stand in for (b′).
- `u := log|H E| − M log 2` with `E = e^G` from Lemma 3.
- On `T²`, step 3 is exact: `(1/π) ∫ log|1 − ξ₁z̄₁| iθ₁₁ dξ₁∧dξ̄₁ = Σ_a log|z₁ − a| ≤ (#zeros) log 2`.
  So `|H E| ≤ 2^M`, i.e. `u ≤ 0`, with the sharp constant `log 2`.
- The maximum principle replaces "psh, so only `T²` matters".
- **The `L¹` bound (ii) is replaced by the normalization** `E(0) = exp(−∫_{T²} log|H| dσ)`, i.e.
  `u(0) = log|H(0)| − ∫_{T²} log|H| dσ − M log 2`. In the limit of Theorem 1′ (M09) this lower
  bound at the origin plus Harnack (`COC.harnack_log_norm`) gives the needed control. That is what
  (ii) is used for in the paper; there the `L¹` bound feeds the weak compactness of `u^ε`.
- `lemma4_strong` also records `(1 − s)^M ≤ |H E|` on `T²` (used for the lower bound in `rudin`,
  M11).

## 2. Formal statements

`CharpentierOrtegaCerda/Lemma4.lean`:

```lean
theorem slice_bounds {g : ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 2 ^ zeroCount g 1 ∧ (1 - s) ^ zeroCount g 1 ≤ x ∧
      Real.log x = ∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖

theorem norm_mul_exp_bounds {H G : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0)
    (hG : ∀ z ∈ torus 1 1, Real.log ‖H z‖ + (G z).re =
      (∑ᶠ a ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (w, z.2)) a : ℝ) *
          Real.log ‖z.1 - a‖) +
        ∑ᶠ b ∈ ball (0 : ℂ) 1, (analyticOrderNatAt (fun w ↦ H (z.1, w)) b : ℝ) *
          Real.log ‖z.2 - b‖)
    {z : ℂ × ℂ} (hz : z ∈ torus 1 1) :
    ‖H z * exp (G z)‖ ≤
        2 ^ (zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1) ∧
      (1 - s) ^ (zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1) ≤
        ‖H z * exp (G z)‖

theorem lemma4_strong {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs0 : 0 ≤ s) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M) :
    ∃ R' > 1, ∃ E : ℂ × ℂ → ℂ, DifferentiableOn ℂ E (ball 0 R') ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) R', E z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖H z * E z‖ ≤ 2 ^ M) ∧
      (∀ z ∈ torus 1 1, (1 - s) ^ M ≤ ‖H z * E z‖) ∧
      E 0 = (Real.exp (-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1) : ℂ)

theorem lemma4 {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R) (hs : s < 1)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M) :
    ∃ E : ℂ × ℂ → ℂ, DifferentiableOn ℂ E (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, E z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖H z * E z‖ ≤ 2 ^ M) ∧
      E 0 = (Real.exp (-torusAverage (fun z ↦ Real.log ‖H z‖) 1 1) : ℂ)
```

- `lemma4`, `lemma4_strong` are the frozen statements (unchanged; docstrings reflowed).
- `lemma4` is derived from `lemma4_strong` (**proved in the scaffold**): apply it with `max s 0`,
  restrict from `ball 0 R'` to `ball 0 1`, and from `closedBall 0 1` to `ball 0 1`.
- `slice_bounds` (one slice: a positive `x` with `(1 − s)^d ≤ x ≤ 2^d` and
  `log x = Σ_a ord_a g · log |w − a|`) replaces the planned standalone lemma
  `one_sub_pow_le_norm_eval` (removed in the quality pass: the lower bound is the public
  `pow_sub_le_norm_eval` of `OneVar/Factorization.lean`, M03, applied inside `slice_bounds`).
- `norm_mul_exp_bounds` isolates the computation on `T²` from (★).

## 3. Detailed proof

### 3.1 The lower bound `(1 − s)^deg P ≤ |P(w)|` on `|w| = 1` (now `pow_sub_le_norm_eval`, M03)

(Planned as `one_sub_pow_le_norm_eval`; removed in the quality pass, see Implementation notes.)

1. `P = (P.roots.map (X − C ·)).prod`:
   `Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP h`, with
   `h : card P.roots = P.natDegree` from `(IsAlgClosed.splits P).natDegree_eq_card_roots`
   (`.symm` as needed).
2. `P.eval w = (P.roots.map (w − ·)).prod` (`Polynomial.eval_multiset_prod`, `Multiset.map_map`,
   `eval_sub`, `eval_X`, `eval_C`), and `P.natDegree = card P.roots`.
3. Prove `∀ m : Multiset ℂ, (∀ a ∈ m, ‖a‖ ≤ s) → (1 − s)^(card m) ≤ ‖(m.map (w − ·)).prod‖` by
   `Multiset.induction_on`.
   - Step case: `‖(w − a) · p‖ = ‖w − a‖ ‖p‖` (`norm_mul`).
   - `‖w − a‖ ≥ ‖w‖ − ‖a‖ ≥ 1 − s ≥ 0` (`norm_sub_norm_le`, `hs`).
   - Conclude with `mul_le_mul` and `pow_succ`.
   - (Alternative: `Multiset.norm_prod` and `Multiset.prod_map_le_prod_map₀`.)

### 3.2 `norm_mul_exp_bounds`

Fix `z ∈ torus 1 1`, so `‖z.1‖ = ‖z.2‖ = 1`.
1. Let `g₁ := fun w ↦ H (w, z.2)`. It is holomorphic on `D_R`: `(w, z.2) ∈ ball 0 R ↔ ‖w‖ < R`
   (sup norm, `‖z.2‖ = 1 < R`). It has no zeros on `s < |w| < R` (`hne`, with `s < 1 = ‖z.2‖ < R`).
   - `exists_eq_polynomial_mul (hs.trans hR) …` gives `P₁` (monic, roots in `‖a‖ ≤ s`,
     multiplicities = orders on `D_R`) and `zeroCount g₁ 1 = P₁.natDegree` (`s < 1 < R`).
   - `log_norm_eval_eq_finsum hP₁ hPg₁ hroots₁ (s < ‖z.1‖) (s < 1) (1 ≤ R)` gives
     `finsum₁ = Real.log ‖P₁.eval z.1‖`.
2. Same with `g₂ := fun w ↦ H (z.1, w)`, `P₂`, `finsum₂ = Real.log ‖P₂.eval z.2‖`.
3. `H z ≠ 0` (`hne`). `P_i.eval z_i ≠ 0`: otherwise `z_i ∈ P_i.roots` (`Polynomial.mem_roots`,
   `P_i ≠ 0` since monic), so `1 = ‖z_i‖ ≤ s < 1`.
4. `‖H z * exp (G z)‖ = ‖H z‖ * Real.exp (G z).re` (`norm_mul`, `Complex.norm_exp`)
   `= Real.exp (Real.log ‖H z‖ + (G z).re)` (`Real.exp_add`, `Real.exp_log (norm_pos_iff.2 _)`)
   `= Real.exp (Real.log ‖P₁.eval z.1‖ + Real.log ‖P₂.eval z.2‖)` (`hG z hz`, steps 1–2)
   `= ‖P₁.eval z.1‖ * ‖P₂.eval z.2‖` (same lemmas backwards, step 3).
5. Upper bound: `norm_eval_le_two_pow` (roots have `‖a‖ ≤ s ≤ 1`) for each factor, `pow_add`, and
   `zeroCount g_i 1 = P_i.natDegree`.
6. Lower bound: `pow_sub_le_norm_eval` (with `‖w‖ = 1`) for each factor, then `mul_le_mul`
   (nonnegativity from `sub_nonneg.2 hs.le`) and `pow_add`.

### 3.3 `lemma4_strong`

1. `lemma3 hR hs hH hne` gives `G`, `⟨R₀, hR₀, hGd⟩`, `hG0` and `hGT` (★).
2. `R' := min R R₀ > 1` (`lt_min`) and `E := fun z ↦ exp (G z)`.
3. Holomorphy: `(hGd.mono (ball_subset_ball (min_le_right _ _))).cexp`. Zero-freeness:
   `Complex.exp_ne_zero`.
4. On `torus 1 1`, `norm_mul_exp_bounds … hGT hz` gives `2^d` and `(1 − s)^d` with
   `d = zeroCount₁ + zeroCount₂ ≤ M` (`hM z hz`):
   - `2^d ≤ 2^M`: `pow_le_pow_right₀ one_le_two`;
   - `(1 − s)^M ≤ (1 − s)^d`: `pow_le_pow_of_le_one (sub_nonneg.2 hs.le) (by linarith)`, using
     `hs0`.
5. Bound on `closedBall 0 1`: `norm_le_of_forall_mem_torus isOpen_ball hHE hsub hC hz₁ hz₂` with
   `U = ball 0 R'` (current contract, without the radius hypotheses).
   - `hHE`: `(hH.mono (ball_subset_ball (min_le_left _ _))).mul` (step 3).
   - `hsub`: `‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 → z ∈ ball 0 R'` (`mem_ball_zero_iff`, `Prod.norm_def`,
     `max_le`, `1 < R'`).
   - `hz_i`: `norm_fst_le`/`norm_snd_le` with `mem_closedBall_zero_iff`.
6. `E 0 = exp (G 0) = exp (↑(−avg)) = ↑(Real.exp (−avg))` (`hG0`, `Complex.ofReal_exp`).

### 3.4 `lemma4` (done)

Apply `lemma4_strong` with `max s 0`:
- `le_max_right`; `max_lt hs one_pos`;
- `hne` transported by `le_max_left`;
- restrict to `ball 0 1 ⊆ ball 0 R'` (`ball_subset_ball hR'.le`) and
  `ball_subset_closedBall`.

## 4. Lean proof plan

A single file, `Lemma4.lean`, of 150–220 lines. Risky steps:
- Step 3.2.4 (`Real.exp`/`Real.log` bookkeeping): state the identity
  `‖H z * exp (G z)‖ = ‖P₁.eval z.1‖ * ‖P₂.eval z.2‖` as a `have` first.
- The sup-norm membership facts: use `Prod.norm_def`, `max_lt_iff`
  (no local helper was needed).

## 5. Notebook items (pp. 341–344)

- **D (divergence).** (ii) `‖u‖_{L¹(D²)} ≤ C(M + A)` is replaced by the normalization
  `E(0) = exp(−∫_{T²} log|H| dσ)`. The `L¹(T²)`, `L¹(∂D²)`, `L¹(D²)` estimates ((24), (25)), the
  regularization and the weak limit are not formalized here (for currents see M16). The limit is done in M09 by Montel plus
  Harnack.
- **S (simplification, sharp constant).** At the divisor level the paper's bound
  `u^ε ≤ (log 2/π){…}` is exact. It gives `|H E| ≤ 2^M` with `M` the sup of the slice counts on
  `T²`: the constant `C` of "`u^ε ≤ CM`" is `log 2`.
- **E4** (p. 343, T 1012): `log(1 − ξ₂z₂)` should be `log(1 − ξ̄₂z₂)` (confirmed on the render).
- **E5** (p. 343, T 1019–1021): `iθ^ε₂₂(z₁,ξ₂) ∧ dξ̄₂` should be `iθ^ε₂₂(z₁,ξ₂) dξ₂ ∧ dξ̄₂`
  (confirmed).
- **E6** (p. 343, T 1026–1027), confirmed:
  - the second `sup` has `θ₁₁(z₁,ξ₂)` for `θ₂₂(z₁,ξ₂)`;
  - `θ` is written for `θ^ε`;
  - the domains change from `< 1` to `≤ 1`;
  - the normalization changes from `∫ iθ dξ∧dξ̄` to `∫ θ` (N6).
- **N3** (p. 342, T 963): `χ_ε(z) = ε⁻¹ χ(z/ε)` should be `ε⁻⁴ χ(z/ε)` in `ℂ² = ℝ⁴` (confirmed).
- **N1** (p. 344, T 1088): the displayed `Δf` is not an equality; the correct value has the extra
  term `8 (b²|z₁|² + a²|z₂|²)/(a+b)³ ≥ 0` (see `fixed/SOURCE_DIFFERENCES.md`). `Δf ≥ 1` still holds.
- **N2** (p. 344, T 1113–1114): "`v ≤ M`… `u = v − M`" should be `v ≤ CM`, `u = v − CM`. This is
  harmless.
- **H7** (p. 343, T 1001–1013): the first equality `∫_Δ = ∫_{Δ∖{ρ>r₁}}` is justified only by "the
  support of `θ^ε₁₂`"; on `Δ ∩ {ρ > r₁}` the integrand need not vanish pointwise.
  - *Fix for currents (N-34; in `lemma4_current` the term is over `T²` and vanishes at once):* apply Stokes on `Δ ∩ {ρ > r₁}`. Its boundary consists of the tori `ρ = r₁`
    and `ρ = 1`; at `ρ = 1` the log singularity at `ξ = z` needs an excision.
  - On a torus `|ξ₁| = |ξ₂| = const` only the `θ₁₂`, `θ₂₁` components restrict nontrivially, and
    these vanish for `|ξ₁|, |ξ₂| ≥ r₁`. So the whole `Δ`-term vanishes.
  - *At the divisor level* the point is moot: `θ_H = 0` near `Δ ∩ {ρ > s}`.
- **S1** (sign of the `Δ`-term in (23)): moot, since the term vanishes.
- **H5** (pp. 342–345): the passage (a),(b),(c) ⇒ (a′),(b′),(c′) for the dilations is not proved
  in the paper. At the divisor level M09 applies `lemma4_strong` directly to the dilations
  `h(r¹_n z₁, r²_n z₂)`, which are zero-free on a product of annuli by compactness.
- **E7** (p. 345, T 1126; in §2.3, M09): `∂∂̄u^n = θ^n` should be `i∂∂̄u^n = θ^n`.
- **E10, E11, E12** (pp. 342–343): cosmetic (`ξ ∈ D` for `ξ₁ ∈ D`, `L¹_{T²}`, `u` for `u^ε`).

## Implementation notes

- `pow_sub_le_norm_eval` is public in `OneVar/Factorization.lean`; the planned corollary
  `one_sub_pow_le_norm_eval` was removed in the quality pass (its uses go through `slice_bounds`).
- New helper `slice_bounds` (Lemma4.lean): for one slice, a positive `x` with
  `(1 - s)^d ≤ x ≤ 2^d` and `log x = Σ_a ord_a g · log |w - a|`; `norm_mul_exp_bounds` multiplies the
  two slice bounds, using `|H e^G| = x · y` on `T²`.
- `lemma4_strong` follows the referee's compiled assembly (`scratch/rv2/Assembly.lean`).

