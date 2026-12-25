# M12 — Examples of the introduction (finite-area example, Amar's example)

Paper: finite-area example pp. 328–329 (TeX 184–211); infinite-area example p. 329 (TeX 212–231); Remark 2 after
Theorem 3 (Amar's example) pp. 330–331 (TeX 270–300). Checked against the renders of PDF pages 2–5.

Lean files: `CharpentierOrtegaCerda/Examples.lean` (statements); `CharpentierOrtegaCerda/Examples/LocalL2.lean`
(polar coordinates and the local `L²` estimate, **already proved**, copied from `../MR1682065`, namespace
`COC.LocalL2`).

Depends on:
- Mathlib: Jensen's formula `MeromorphicOn.circleAverage_log_norm` (`Analysis/Complex/JensenFormula.lean`), divisors
  (`MeromorphicOn.AnalyticOnNhd.divisor_apply`, `MeromorphicOn.AnalyticOnNhd.divisor_nonneg`), analytic order of compositions
  (`analyticOrderAt_comp_of_deriv_ne_zero`, `AnalyticAt.analyticOrderAt_comp`), the maximum modulus principle.
- `LocalL2.norm_sq_le_lintegral_ball`.
- M00 `Defs.lean` (`IsBoundedHolomorphicOn`, `SameDivisorOn`, `DivisorLEOn`). `OneVar.lean` is imported but not
  needed.

Used by: nothing. These are end results that illustrate the main theorems.

**Scope (README §1, §3.8).** Formalized: the elementary claims of the finite-area example and of Amar's example.
In the statements of `Examples.lean` the function `f` of Amar's example is a hypothesis; it is constructed, and the hypothesis
removed, in addition A at the end (`amar_example`). The infinite-area example is in addition B.

---

## 1. The paper's text

**Finite-area example** (pp. 328–329, TeX 184–211). "As the following example shows, the condition of finite area
of `E` is not sufficient for the existence of a bounded holomorphic function which vanishes on `E`. Let `a_i` be a
sequence in `D` such that `Σ(1 − |a_i|)^{3/2} < +∞` but `Σ(1 − |a_i|) = +∞`. Consider `E = ⋃ E_i` with
`E_i = {(z₁, z₂) ∈ D² s.t. z₁ + z₂ = 2a_i}`. Then the area of `E` is comparable to `Σ(1 − |a_i|)^{3/2}`. If there
were a function `f ∈ H^∞(D²)` such that `f` vanished on `E`, then `g : D → D`, `g(z) = f(z, z)` is bounded and its
zeros are `{a_i}` which do not satisfy the Blaschke condition. This example was previously considered in [Ch1]. …
in this particular example, which consists of a union of hyperplanes, the finite area condition is also necessary to
assure the existence of a function in the Nevanlinna class with zeros the hyperplanes."

**Infinite-area example** (p. 329, TeX 212–231). The analytic disc `z ↦ (z, g(z)/2)`, `g` inner and not a finite
Blaschke product. It stays in `|z₂| ≤ 1/2`, so it is a Rudin variety. "The area of the variety is comparable to the
sum of the areas of the projections on the axis (counting multiplicity)." By [Ga, Thm 6.6] there is `L ⊂ D` of
logarithmic capacity `0` with `card g⁻¹(z) = ∞` for `z ∈ D ∖ L`. Hence the projection to the `z₂`-axis covers
`D_{1/2}` with infinite multiplicity, and the area is infinite.

**Amar's example** (Remark 2 after Theorem 3, pp. 330–331, TeX 270–300). Let `f ∈ L²(D) ∩ H(D)` have zeros `a_n`
with `Σ(1 − |a_i|) = ∞`. Put `g(z₁, z₂) = f((z₁ + z₂²)/2)` and `V = Z(g)`.
- If `h` were bounded with `V = Z(h)`, then `H(ξ) = h(ξ², ξ)` would be bounded holomorphic in the disc with zeros
  not satisfying the Blaschke condition (`H(ξ) = 0 ⟺ ξ² = a_i`). So no such `h` exists.
- Put `k(z₁, z₂) = f((z₁ + z₂²)/2)(z₂² − z₁)²`. "As `|f(z)| ≤ 4‖f‖_{L²(D)}(1 − |z|²)^{-1}`, see for instance
  theorem 7.2.5 of [Ru2]. Then
  `|k(z₁, z₂)| ≤ 4‖f‖_{L²(D)} |z₂² − z₁|² (1 − |(z₁ + z₂²)/2|²)^{-1} ≤ 16‖f‖_{L²(D)}`."
- "So `k` is a bounded holomorphic function and `Z(k) = V ∪ 2{z₂² = z₁}`. So `V` is contained in the zero set of
  `k`. Note that it intersects `Δ` in the same set as `Z(k)`. In fact it coincides with `Z(k)` outside
  `{z₂² = z₁}`."

---

## 2. Formal statements (verbatim from `Examples.lean`)

Conventions. `‖f‖²_{L²(D)} = ∫⁻_{D} |f|² d(Lebesgue)`. To avoid junk values, statements about `‖f‖_{L²}` take a real
`L ≥ 0` with `∫⁻_D |f|² ≤ L²`. "Zeros with multiplicity" are encoded by `analyticOrderNatAt` on the subtype
`ball (0 : ℂ) 1`; "distinct zeros" by an injective sequence.

### 2.1 Blaschke condition

```lean
theorem summable_blaschke {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : ℝ}
    (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) :
    Summable (fun a : ball (0 : ℂ) 1 ↦ (analyticOrderNatAt g a : ℝ) * (1 - ‖(a : ℂ)‖))

theorem summable_one_sub_norm_of_injective {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    {C : ℝ} (hC : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ C) (hne : ∃ w ∈ ball (0 : ℂ) 1, g w ≠ 0)
    {x : ℕ → ℂ} (hx : Function.Injective x) (hxD : ∀ i, x i ∈ ball (0 : ℂ) 1)
    (hx0 : ∀ i, g (x i) = 0) :
    Summable (fun i ↦ 1 - ‖x i‖)
```
The first statement needs no hypothesis `g ≢ 0`: if `g ≡ 0`, every `analyticOrderNatAt g a = (⊤ : ℕ∞).toNat = 0`.

### 2.2 Finite-area example

```lean
theorem finiteArea_core {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hinj : Function.Injective a)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) {f : ℂ × ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn f (ball 0 1)) (hE : ∀ i, f (a i, a i) = 0) :
    ∀ w ∈ ball (0 : ℂ) 1, f (w, w) = 0

theorem finiteArea_example {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1) (hinj : Function.Injective a)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) :
    ¬ ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | f z = 0} =
        ⋃ i, {z ∈ ball (0 : ℂ × ℂ) 1 | z.1 + z.2 = 2 * a i}

theorem finiteArea_vanishing {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2)) :
    (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f ((z.1 + z.2) / 2) * (z.1 - z.2) ^ 2‖ ≤ 16 * L) ∧
      ∀ a : ℂ, f a = 0 → ∀ z : ℂ × ℂ, z.1 + z.2 = 2 * a →
        f ((z.1 + z.2) / 2) * (z.1 - z.2) ^ 2 = 0
```
- `finiteArea_example` is the paper's claim, read as "`E` is not the zero set of a bounded holomorphic function".
  Injectivity is necessary: for `a_i ≡ 0`, `Σ(1 − |a_i|) = ∞` but `E = {z₁ + z₂ = 0} = Z(z₁ + z₂)`.
- `finiteArea_core` is the restriction argument: only the points `(a_i, a_i)` of `E` are used, and the conclusion is
  that `f` vanishes on the whole diagonal.
- `finiteArea_vanishing` shows that the literal wording ("no bounded holomorphic function vanishes on `E`") is wrong
  (G1 below).

Optional: area of the lens.

```lean
theorem volume_ball_inter_ball_le {a : ℂ} (ha : ‖a‖ < 1) :
    volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1) ≤ 8 * (1 - ‖a‖) ^ (3 / 2 : ℝ)

theorem le_volume_ball_inter_ball {a : ℂ} (ha : ‖a‖ < 1) :
    Real.sqrt 3 * (1 - ‖a‖) ^ (3 / 2 : ℝ) ≤ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a) 1)

theorem summable_volume_ball_inter_ball {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hsum : Summable (fun i ↦ (1 - ‖a i‖) ^ (3 / 2 : ℝ))) :
    Summable (fun i ↦ volume.real (ball (0 : ℂ) 1 ∩ ball (2 * a i) 1))
```
**How "area of `E`" is meant.** `E_i` is the image of `{v : |a_i + v| < 1, |a_i − v| < 1}` under `v ↦ (a_i + v,
a_i − v)`. That set is the lens `D ∩ D(2a_i, 1)` translated by `−a_i`. The map is `√2` times a linear isometry
`ℂ → ℂ²` (Euclidean metric). By Wirtinger, the area of a complex curve is also the sum of the areas of its two
coordinate projections; both projections of `E_i` are copies of the lens. So
`area(E_i) = 2 |D ∩ D(2a_i, 1)|`. The `E_i` are pairwise disjoint (parallel lines), so
`area(E) = Σ_i area(E_i) ≍ Σ_i (1 − |a_i|)^{3/2}` with constants `2√3` and `16`.

**Decision.** Formalize only the planar lens bounds and their summability. Do not formalize `area(E)` itself:
Mathlib's `ℂ × ℂ` carries the sup norm, so `μH[2]` there is not the Euclidean area. A faithful definition would need
`EuclideanSpace ℂ (Fin 2)`, the area formula for a linear isometric embedding, and the equality of `μH[2]` with
Lebesgue measure on `ℂ`, which is out of proportion for a side claim. The three optional statements can be dropped
without affecting anything else. (`ha : ‖a‖ < 1` is not strictly needed: for `‖a‖ ≥ 1` the lens is empty and
the `rpow` of a negative base with exponent `3/2` is `0` in Mathlib. It is kept for readability.)

### 2.3 Amar's example

```lean
theorem bergman_estimate {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ 4 * L / (1 - ‖z‖ ^ 2)

theorem amar_norm_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≤ ENNReal.ofReal (L ^ 2))
    {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) 1) :
    ‖f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2‖ ≤ 16 * L

theorem amar_isBoundedHolomorphicOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hL2 : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) ≠ ⊤) :
    IsBoundedHolomorphicOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
      (ball 0 1)

theorem amar_zeroSet (f : ℂ → ℂ) :
    {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2 = 0} =
      {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0} ∪
        {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 = z.1}

theorem amar_divisorLE (f : ℂ → ℂ) :
    DivisorLEOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2))
      (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2) (ball 0 1)

theorem amar_sameDivisorOn (f : ℂ → ℂ) :
    SameDivisorOn (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2) * (z.2 ^ 2 - z.1) ^ 2)
      (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2)) {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1}

theorem amar_Delta_subset {r : ℝ} (hr : 0 ≤ r) :
    {z ∈ ball (0 : ℂ × ℂ) 1 | r < ‖z.1‖ ∧ ‖z.1‖ = ‖z.2‖} ⊆
      {z ∈ ball (0 : ℂ × ℂ) 1 | z.2 ^ 2 ≠ z.1}

theorem amar_not_zeroSet {f : ℂ → ℂ} (hf0 : ∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) {a : ℕ → ℂ}
    (hinj : Function.Injective a) (haD : ∀ i, a i ∈ ball (0 : ℂ) 1) (ha0 : ∀ i, f (a i) = 0)
    (hdiv : ¬ Summable (fun i ↦ 1 - ‖a i‖)) :
    ¬ ∃ h : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn h (ball 0 1) ∧
      {z ∈ ball (0 : ℂ × ℂ) 1 | h z = 0} =
        {z ∈ ball (0 : ℂ × ℂ) 1 | f ((z.1 + z.2 ^ 2) / 2) = 0}

theorem amar_not_divisor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hB : ¬ Summable (fun a : ball (0 : ℂ) 1 ↦
      (analyticOrderNatAt f a : ℝ) * (1 - ‖(a : ℂ)‖))) :
    ¬ ∃ h : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn h (ball 0 1) ∧
      SameDivisorOn h (fun z : ℂ × ℂ ↦ f ((z.1 + z.2 ^ 2) / 2)) (ball 0 1)
```
How the Remark is covered:
- **Theorem 3's hypothesis holds for `X = div g`, `Y = div k`.** `amar_sameDivisorOn` and `amar_Delta_subset` show
  that the divisors agree on a neighbourhood of `Δ_r` for `r ≥ 0`, the strongest reading of `X|_{Δ_r} = Y|_{Δ_r}`.
  `k` is bounded by `amar_isBoundedHolomorphicOn`.
- **Theorem 3's conclusion cannot be improved to equality.** `X` is not the divisor of a bounded function
  (`amar_not_divisor`, with multiplicities; `amar_not_zeroSet`, as sets).
- **The two versions of non-existence.** Each has its hypothesis at the level of its conclusion.
  - A multiplicity-weighted non-Blaschke hypothesis with the set-level conclusion would be false: take
    `h = B((z₁ + z₂²)/2)` with `B` the Blaschke product on the distinct zeros.
  - The set-level version needs `f ≢ 0`; otherwise `h ≡ 0` is a counterexample.
  - The set-level version does not need `f` to be holomorphic or in `L²`.

---

## 3. Detailed proofs

### 3.1 `summable_blaschke`

Write `ord a := analyticOrderNatAt g a` and `T a := ord a * (1 − ‖a‖)` for `a ∈ D` (`T a ≥ 0`).
1. *Analyticity.* `hg.analyticOnNhd isOpen_ball : AnalyticOnNhd ℂ g (ball 0 1)` (`DifferentiableOn.analyticOnNhd`).
   For `0 < R < 1`: `AnalyticOnNhd ℂ g (closedBall 0 |R|)` by `.mono` (`closedBall_subset_ball`), hence
   `MeromorphicOn` (`AnalyticOnNhd.meromorphicOn`).
2. *Trivial case.* If `analyticOrderAt g 0 = ⊤`, then all orders on `D` are `⊤`
   (`AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected` with `(convex_ball 0 1).isPreconnected`, by
   contraposition). Then `ord a = 0` for all `a` (`ENat.toNat_top`), `T = 0`, and `summable_zero` applies.
   Otherwise all orders are finite on `D`. Put `n₀ := ord 0`, `t := meromorphicTrailingCoeffAt g 0 ≠ 0`
   (`MeromorphicAt.meromorphicTrailingCoeffAt_ne_zero`; `meromorphicOrderAt g 0 ≠ ⊤` from
   `AnalyticAt.meromorphicOrderAt_eq` and the finite analytic order).
3. *Jensen.* `C' := max C 1`. For `0 < R < 1`, `MeromorphicOn.circleAverage_log_norm (R ≠ 0)` gives
   `circleAverage (log ‖g ·‖) 0 R = Σᶠ u, d_R u * log (R * ‖0 − u‖⁻¹) + d_R 0 * log R + log ‖t‖`,
   with `d_R := divisor g (closedBall 0 |R|)`. The left side is `≤ log C'`
   (`Real.circleAverage_mono_on_of_le_circle`, integrability from `MeromorphicOn.circleIntegrable_log_norm`,
   pointwise `log ‖g w‖ ≤ log C'`; the case `g w = 0` uses `log 0 = 0 ≤ log C'`). Also `d_R 0 = n₀`
   (`MeromorphicOn.AnalyticOnNhd.divisor_apply`, finite order).
4. *Finite sums.* Let `S` be a finite set of points of `D ∖ {0}` and `R ∈ (max_{u ∈ S} ‖u‖, 1)`.
   - Every summand of `Σᶠ u, d_R u log(R/‖u‖)` is `≥ 0`. If `u ∉ closedBall 0 R`, then `d_R u = 0`. If `u = 0`, the
     term is `log (R * 0⁻¹) = log 0 = 0`. If `0 < ‖u‖ ≤ R`, both factors are `≥ 0` (`MeromorphicOn.AnalyticOnNhd.divisor_nonneg`,
     `Real.log_nonneg`).
   - The support is finite (`Function.locallyFinsuppWithin.finiteSupport` on the compact `closedBall`).
   - So `Σ_{u ∈ S} ord u · log (R/‖u‖) ≤ log C' − n₀ log R − log ‖t‖` (`Finset.sum_le_sum_of_subset_of_nonneg` on a finset containing the support,
     `d_R u = ord u` on `S`).
5. *Let `R → 1⁻`.* Both sides are continuous in `R`; the left side is a finite sum. Hence
   `Σ_{u ∈ S} ord u · log (1/‖u‖) ≤ K := log C' − log ‖t‖` (`le_of_tendsto` along `𝓝[<] 1`, or
   `le_of_forall_pos_lt_add` with an explicit `R`).
6. *Compare.* `1 − x ≤ log(1/x) = −log x` for `0 < x ≤ 1` (`Real.log_le_sub_one_of_pos`). So
   `Σ_{u ∈ S} T u ≤ K`. Adding the point `0` (term `n₀ · 1`): `Σ_{u ∈ S'} T u ≤ K + n₀` for every finite
   `S' ⊆ D` (a `Finset` of the subtype).
7. `summable_of_sum_le (fun a ↦ T_nonneg a) (fun S' ↦ …)`.

### 3.2 `summable_one_sub_norm_of_injective`

1. From `hne` and the identity theorem, `analyticOrderAt g a ≠ ⊤` for all `a ∈ D`. At `x i`,
   `analyticOrderAt g (x i) ≠ 0` (`analyticOrderAt_ne_zero`: analytic and `g (x i) = 0`), so `1 ≤ ord (x i)`.
2. `ι : ℕ → ball (0 : ℂ) 1`, `ι i := ⟨x i, hxD i⟩`, is injective. By `(summable_blaschke hg hC).comp_injective`,
   `Summable (T ∘ ι)`.
3. `0 ≤ 1 − ‖x i‖ ≤ ord (x i) · (1 − ‖x i‖)` (`le_mul_of_one_le_left`). Conclude with `Summable.of_nonneg_of_le`.

### 3.3 `finiteArea_core`, `finiteArea_example`

`finiteArea_core`.
1. `G w := f (w, w)`. It is holomorphic on `D`: `hf.1.comp` with `w ↦ (w, w)` (`differentiable_id.prodMk
   differentiable_id`), and `MapsTo` holds because `‖(w, w)‖ = ‖w‖` (`Prod.norm_def`, `max_self`). It is bounded by
   the same `C`.
2. By contradiction, suppose `G w₀ ≠ 0` for some `w₀ ∈ D`. Then `summable_one_sub_norm_of_injective` with `x := a`
   (`a i ∈ D` by `ha`, `G (a i) = f (a i, a i) = 0`) contradicts `hdiv`.

`finiteArea_example`.
1. Suppose `f` exists. `(a i, a i) ∈ E_i` (`a i + a i = 2 * a i`, `two_mul`; `‖(a i, a i)‖ < 1`), hence it lies in
   the zero set, so `f (a i, a i) = 0`. By `finiteArea_core`, `f (w, w) = 0` for all `w ∈ D`.
2. Then `(w, w)` lies in the zero set, hence in some `E_i`: `2 w = 2 a i`, so `w = a i`. Thus `D ⊆ range a`.
3. `(Set.countable_range a).dense_compl ℝ` (`Set.Countable.dense_compl`) gives a point of `(range a)ᶜ` in the open
   nonempty `ball 0 1` (`Dense.inter_open_nonempty`). This is a contradiction.

### 3.4 `finiteArea_vanishing`, `bergman_estimate`, `amar_norm_le`, `amar_isBoundedHolomorphicOn`

`bergman_estimate`.
1. `δ := 1 − ‖z‖ > 0`, and `ball z δ ⊆ ball 0 1` (triangle inequality).
2. `LocalL2.norm_sq_le_lintegral_ball (hδ) (hf.mono _)` gives
   `ofReal (π δ² ‖f z‖²) ≤ ∫⁻_{ball z δ} ≤ ∫⁻_{ball 0 1} ≤ ofReal (L²)` (`lintegral_mono_set`). By
   `ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)`, `π δ² ‖f z‖² ≤ L²`.
3. `1 − ‖z‖² = δ (1 + ‖z‖) ≤ 2δ`. It suffices to show `‖f z‖ ≤ 2L/δ`, i.e. `δ² ‖f z‖² ≤ 4 L²`. This holds because
   `π ≥ 1/4` (`Real.pi_gt_three`) and step 2. Conclude with `nlinarith` and `le_div_iff₀`.
   (The sharp constant is `π^{-1/2}`.)

`amar_norm_le`.
1. `w := (z.1 + z.2²)/2`. Then `‖w‖ ≤ (‖z.1‖ + ‖z.2‖²)/2 < 1` (`norm_add_le`, `norm_pow`, `pow_lt_one₀`).
2. Parallelogram law (`parallelogram_law_with_norm ℝ (z.2^2) z.1`): `‖z.2² + z.1‖² + ‖z.2² − z.1‖² =
   2(‖z.2‖⁴ + ‖z.1‖²) ≤ 4`. Since `‖z.2² + z.1‖ = 2‖w‖`, this gives `‖z.2² − z.1‖² ≤ 4 (1 − ‖w‖²)`.
3. `‖k z‖ = ‖f w‖ ‖z.2² − z.1‖² ≤ (4 L / (1 − ‖w‖²)) · 4 (1 − ‖w‖²) = 16 L` (`bergman_estimate`, `1 − ‖w‖² > 0`).

`finiteArea_vanishing`. The same proof with `w := (z.1 + z.2)/2` and `parallelogram_law_with_norm ℝ z.1 z.2`:
`‖z.1 − z.2‖² = 2(‖z.1‖² + ‖z.2‖²) − 4‖w‖² ≤ 4(1 − ‖w‖²)`. Vanishing: if `z.1 + z.2 = 2a`, then
`(z.1 + z.2)/2 = a` (`mul_div_cancel_left₀`), so `f (…) = 0` and `zero_mul`.

`amar_isBoundedHolomorphicOn`.
- Holomorphic: `hf.comp` with `z ↦ (z.1 + z.2²)/2` (polynomial, `fun_prop`). `MapsTo` holds by step 1 of
  `amar_norm_le`. Multiply by the polynomial `(z.2² − z.1)²` (`DifferentiableOn.mul`).
- Bounded: `L := √((∫⁻ …).toReal)`. Then `L² = (∫⁻ …).toReal` and `ENNReal.ofReal_toReal hL2` give
  `hL : ∫⁻ … ≤ ofReal (L²)`. Apply `amar_norm_le`.

### 3.5 `amar_zeroSet`, `amar_divisorLE`, `amar_sameDivisorOn`, `amar_Delta_subset`

- `amar_zeroSet`: `ext z`; `simp only [mem_setOf_eq, mem_union, mul_eq_zero, pow_eq_zero_iff, sub_eq_zero]`, then
  `tauto` (mind `z.2 ^ 2 = z.1` vs `z.1 = z.2 ^ 2`: `eq_comm`).
- `amar_divisorLE`: witness `fun z ↦ (z.2 ^ 2 - z.1) ^ 2` (`fun_prop`/`Differentiable.differentiableOn`), and
  `mul_comm`.
- `amar_sameDivisorOn`: the same witness. It is nonzero on the set: `pow_ne_zero`, `sub_ne_zero`.
- `amar_Delta_subset`: suppose `z.2² = z.1`. Then `‖z.2‖² = ‖z.1‖ = ‖z.2‖` (`norm_pow`), so `‖z.2‖ (‖z.2‖ − 1) = 0`.
  But `‖z.2‖ = ‖z.1‖ > r ≥ 0` and `‖z.2‖ < 1` (`z ∈ ball 0 1`), a contradiction (`nlinarith`).

### 3.6 `amar_not_zeroSet`

1. Suppose `h` exists, with bound `C`. `Hf ξ := h (ξ², ξ)` is holomorphic on `D` (composition; `‖(ξ², ξ)‖ =
   max (‖ξ‖²) ‖ξ‖ < 1`) and bounded by `C`.
2. For `ξ ∈ D`: `(ξ², ξ) ∈ ball 0 1`, so by the zero-set equality `Hf ξ = 0 ↔ f ((ξ² + ξ²)/2) = 0 ↔ f (ξ²) = 0`
   (`add_self_div_two`).
3. `sq a := a ^ (2⁻¹ : ℂ)` satisfies `(sq a)² = a` (`Complex.cpow_nat_inv_pow a two_ne_zero`), hence
   `‖sq a‖² = ‖a‖` and `‖sq a‖ < 1` when `‖a‖ < 1`.
4. `Hf ≢ 0`: `Hf (sq w₀) ≠ 0`, since `f ((sq w₀)²) = f w₀ ≠ 0`.
5. `x i := sq (a i)` is injective (`(x i)² = a i`, `hinj`), lies in `D`, and `Hf (x i) = 0` by step 2.
   `summable_one_sub_norm_of_injective` gives `Summable (fun i ↦ 1 − ‖x i‖)`.
6. `1 − ‖a i‖ = (1 − ‖x i‖)(1 + ‖x i‖) ≤ 2 (1 − ‖x i‖)`, and `0 ≤ 1 − ‖a i‖`. So `(summable).mul_left 2` and
   `Summable.of_nonneg_of_le` contradict `hdiv`.

### 3.7 `amar_not_divisor`

1. Suppose `h` exists: `h = u · g` on `D²` with `u` holomorphic and zero-free, and `h` bounded by `C`. Put
   `Hf ξ := h (ξ², ξ)` (bounded holomorphic on `D`, as in §3.6), `U ξ := u (ξ², ξ)` (holomorphic, zero-free) and
   `φ ξ := f (ξ²)` (holomorphic on `D`). Then `Hf = U · φ` on `D` (`add_self_div_two`).
2. *Orders.* For `ζ ∈ D`, `analyticOrderAt Hf ζ = analyticOrderAt U ζ + analyticOrderAt φ ζ = analyticOrderAt φ ζ`
   (`analyticOrderAt_congr` with the local equality, `analyticOrderAt_mul`, and `analyticOrderAt_eq_zero` since
   `U ζ ≠ 0`). Moreover `analyticOrderAt φ ζ = analyticOrderAt f (ζ²) * analyticOrderAt (· ^ 2 − ζ²) ζ`
   (`AnalyticAt.analyticOrderAt_comp`). The second factor is `≥ 1`: it vanishes at `ζ` and is not locally zero;
   it equals `1` for `ζ ≠ 0` (`analyticOrderAt_comp_of_deriv_ne_zero`, `deriv = 2ζ`) and `2` for `ζ = 0`.
3. *Comparison.* Write `ord_f a`, `ord_H ζ` for the `toNat` orders.
   - If `analyticOrderAt f a = ⊤`, then `ord_f a = 0`.
   - Otherwise both orders are finite, and `ord_f a ≤ ord_H (sq a)` by step 2 with `ζ = sq a`, `ζ² = a`.
   - `1 − ‖a‖ ≤ 2 (1 − ‖sq a‖)` (as in §3.6).
   - Hence `T_f a ≤ 2 · T_H (ι a)` for all `a ∈ D`, where `ι : D → D`, `a ↦ ⟨sq a, _⟩`, is injective.
4. `summable_blaschke` for `Hf`, then `.comp_injective`, `.mul_left 2` and `Summable.of_nonneg_of_le`. This
   contradicts `hB`.

### 3.8 Optional: lens bounds

Let `ε := 1 − ‖a‖ ∈ (0, 1]` and `d := 2‖a‖ = 2 − 2ε`. Write `Λ(a) := ball 0 1 ∩ ball (2a) 1`.
1. *Rotation.* Choose `u : Circle` with `a = ‖a‖ u` (`u := a/‖a‖` if `a ≠ 0`, else `1`). The map
   `rotation u` is a linear isometry, hence measure preserving (`LinearIsometryEquiv.measurePreserving`; the volume
   of `ℂ` is the inner-product-space volume, `Complex.volume_preserving_equiv_pi` and the module doc of
   `MeasureTheory/Measure/Lebesgue/Complex.lean`). It maps `Λ(‖a‖)` onto `Λ(a)`. So
   `volume Λ(a) = volume Λ(‖a‖)`, and it suffices to treat `a = d/2 ∈ [0, 1)` real.
2. *Coordinates.* Transfer to `ℝ × ℝ` with `Complex.volume_preserving_equiv_real_prod` (`z ↦ (re, im)`). Then
   `Λ = {(x, y) : x² + y² < 1, (x − d)² + y² < 1}`.
3. *Upper bound.* `Λ ⊆ Ioo (d − 1) 1 ×ˢ Ioo (−2√ε) (2√ε)`.
   - From `(x − d)² < 1` we get `x > d − 1`, and `x < 1`. Then `y² < 1 − x² = (1 − x)(1 + x) ≤ 2 · 2ε` because
     `1 − x < 2 − d = 2ε` and `1 + x ≤ 2`.
   - The volume of the rectangle is `(2ε)(4√ε) = 8 ε^{3/2}` (`Measure.prod_prod`, `Real.volume_Ioo`,
     `Real.sqrt_eq_rpow`, `rpow_add`/`rpow_natCast`).
4. *Lower bound.* `Icc (1 − 3ε/2) (1 − ε/2) ×ˢ Ioo (−√(3ε)/2) (√(3ε)/2) ⊆ Λ`.
   - For such `x`, `|x| ≤ 1 − ε/2` and `|x − d| ≤ 1 − ε/2`, using `ε ≤ 1`.
   - `y² < 3ε/4 ≤ ε − ε²/4 = 1 − (1 − ε/2)²`, so `x² + y² < 1` and `(x − d)² + y² < 1`.
   - Volume `ε · √(3ε) = √3 ε^{3/2}`.
5. `summable_volume_ball_inter_ball`: `Summable.of_nonneg_of_le` with `8 ·` the summable family.

---

## 4. Lean proof plan

| Declaration | Lines | Risk |
|---|---|---|
| `LocalL2` (copied, done) | 150 | none (compiles, no `sorry`) |
| `summable_blaschke` | 120 | **medium–high** (Jensen's formula API: `divisor`, trailing coefficient, `finsum` comparison, limit `R → 1`) |
| `summable_one_sub_norm_of_injective` | 35 | low |
| `finiteArea_core`, `finiteArea_example` | 50 | low |
| `finiteArea_vanishing` | 30 | low (copy of `amar_norm_le`) |
| `bergman_estimate` | 40 | low |
| `amar_norm_le`, `amar_isBoundedHolomorphicOn` | 60 | low |
| `amar_zeroSet`, `amar_divisorLE`, `amar_sameDivisorOn`, `amar_Delta_subset` | 40 | low |
| `amar_not_zeroSet` | 55 | low–medium (`cpow` square roots) |
| `amar_not_divisor` | 90 | medium (orders of compositions and products, `toNat` at `⊤`) |
| optional lens bounds (3 statements) | 150 | medium (rotation invariance, rectangles in `ℝ × ℝ`, `rpow`) |
| **Total** | **≈ 570 + 150 optional** (+150 copied) | |

Risky steps.
1. **`summable_blaschke`**, step 3. Mathlib's Jensen formula is stated with `divisor f (closedBall c |R|)` and
   `meromorphicTrailingCoeffAt`. A simpler alternative for the case `g 0 ≠ 0` is `AnalyticOnNhd.circleAverage_log_norm`.
   Reducing to that case by dividing by `w^{n₀}` requires showing that the quotient is bounded on `D`, which is
   *not* simpler. Use the meromorphic version, where the term `d_R 0 * log R` is harmless because it tends to `0`.
2. `amar_not_divisor`, step 2: `analyticOrderAt_mul` needs both factors analytic at `ζ`. Use the local equality
   `Hf =ᶠ[𝓝 ζ] U * φ` (`analyticOrderAt_congr`).
3. Lens bounds: if rotation invariance is awkward, the optional statements may be dropped (nothing depends on them).

---

## 5. Notebook items

* **G1 (finite-area example, p. 328, TeX 184–186 and 201–203; H for the gap, M–H for the counterexample).** The
  claim "the condition of finite area of `E` is not sufficient for the existence of a bounded holomorphic function
  *which vanishes on `E`*", and the proof "if `f` vanished on `E`, then `g(z) = f(z, z)` … its zeros are `{a_i}`",
  need `g ≢ 0`. This holds if `Z(f) = E`, but not if `f` only vanishes on `E`.
  - Under the literal reading the claim is false, given D1 (the existence of a Bergman-space function with
    non-Blaschke zeros, which is also the hypothesis of Amar's example). Let `f ∈ L²(D) ∩ H(D)` have
    non-Blaschke zeros `a_i`.
  - Such zeros automatically satisfy `Σ(1 − |a_i|)^{3/2} < ∞`. Jensen with `|f(z)| ≲ (1 − |z|)^{-1}` gives
    `n(r) ≲ (1 − r)^{-1} log(1/(1 − r))`.
  - Then `F(z) = f((z₁ + z₂)/2)(z₁ − z₂)²` is bounded on `D²` (`|F| ≤ 16‖f‖`, by `|z₁ − z₂|² ≤ 4(1 − |w|²)`), not
    identically zero, and vanishes on `E` (`finiteArea_vanishing`), while `F(z, z) ≡ 0`.
  - The correct statement is that `E` is not the zero set of a bounded holomorphic function (`finiteArea_example`),
    or, more generally, that a bounded `f` vanishing on `E` vanishes on the diagonal (`finiteArea_core`).
* **G2 (p. 328, repeated `a_i`).** "its zeros are `{a_i}` which do not satisfy the Blaschke condition" needs the
  `a_i` distinct, or zeros counted with multiplicity. With `a_i ≡ 0`, `E = Z(z₁ + z₂)`. Formalized with
  `Function.Injective a`.
* **G3 (p. 329, "the area of `E` is comparable to `Σ(1 − |a_i|)^{3/2}`").** No proof is given. With
  `area(E_i) = 2|D ∩ D(2a_i, 1)|` (§2.2), the lens estimate gives the constants
  `2√3 ≤ area(E_i)/(1 − |a_i|)^{3/2} ≤ 16`; asymptotically `area(E_i) ≈ (16√2/3)(1 − |a_i|)^{3/2}`. The planar
  estimate is formalized; Hausdorff area in `ℂ²` is not (Mathlib's `ℂ × ℂ` has the sup metric).
* **G4 (p. 329, [Ch2] references).** "in this particular example … the finite area condition is also necessary …
  Nevanlinna class": cited, not formalized.
* **T1 (H3). p. 330, TeX 273–276.** "with zeros `a_n`" is followed by `Σ_{i}(1 − |a_i|)` and `ξ² = a_i`, an index
  mismatch.
* **G5 (p. 330, Bergman estimate).** "`|f(z)| ≤ 4‖f‖_{L²(D)}(1 − |z|²)^{-1}`, see for instance theorem 7.2.5 of
  [Ru2]": the citation is not verified (fixed/SOURCE_DIFFERENCES.md, bibliography). The estimate follows from the
  area sub-mean-value property: `|f(z)| ≤ ‖f‖_{L²}/(√π (1 − |z|))`. The constant `4` is not sharp but is valid for
  Lebesgue measure (sharp `π^{-1/2}`) and for normalized area measure (sharp `1`). We use Lebesgue measure.
* **G6 (infinite-area example, p. 329, TeX 212–231).** Formalized without Frostman's theorem: addition B (`infiniteArea_example`).
  - The paper's argument needs Frostman's theorem ([Ga, Thm 6.6]: for an inner `g`, `(g − w)/(1 − w̄g)` is a Blaschke product for
    `w` outside a set of logarithmic capacity `0`), the notion of capacity, inner functions, and Wirtinger's
    formula "area of a complex curve = sum of the areas of its projections with multiplicity".
  - The part that *is* elementary is trivial. `h(z) = z₂ − g(z₁)/2` is itself bounded and holomorphic and has no
    zeros on `corner (1/2)`, so the variety is a Rudin variety, and even the divisor of a bounded function, without
    Theorem 1.
* **G7 (Amar's example, p. 331, "it intersects `Δ` in the same set as `Z(k)`").** `{z₂² = z₁} ∩ Δ ∩ D² = {(0,0)}`,
  because `|z₂|² = |z₂|` forces `|z₂| ∈ {0, 1}`. So `V ∩ Δ = Z(k) ∩ Δ` holds iff `f(0) = 0`. For `Δ_r` with
  `r ≥ 0`, which is what Theorem 3 uses, the origin is excluded and the divisors agree on a neighbourhood of `Δ_r`
  (`amar_Delta_subset`, `amar_sameDivisorOn`).
* **G8 (Amar's example, "`V = Z(h)`").** The Blaschke argument needs either distinct zeros of `f` (set level,
  `amar_not_zeroSet`, plus `f ≢ 0`) or equality of divisors (`amar_not_divisor`, multiplicities). It must also
  count both square roots `±√a_i` of each zero. One root suffices, since `1 − |√a| ≥ (1 − |a|)/2`.
* **D1.** In `amar_not_zeroSet` and `amar_not_divisor` the function `f` (Horowitz) is a hypothesis; `amar_example` (addition A) has none.

---

## Implementation notes

All declarations of `Examples.lean` are proved (no `sorry`), statements unchanged. Helper files in
`Examples/`: `Blaschke.lean`, `Bergman.lean`, `Amar.lean`, `Lens.lean` (and `LocalL2.lean`).
- `summable_blaschke`: no case split on `analyticOrderAt g 0 = ⊤` and no `t ≠ 0`; the Jensen bound
  holds with `log ‖t‖` for any value of the trailing coefficient, and `toNat` agrees with the
  divisor also at `⊤`. The limit `R → 1⁻` uses `le_of_tendsto_of_tendsto` along `𝓝[<] 1`; the
  point `0` is added by hand (`sum_order_mul_le`). The former helper `divisor_eq_orderNat_aux`
  was removed in the quality pass (M03's `divisor_apply_eq_analyticOrderNatAt` is used instead).
- `bergman_estimate`, the common bound `norm_mul_sq_sub_le` (`|f((a+b)/2)(a-b)²| ≤ 16L`) live in
  `Bergman.lean` (`bergman_bound`), since `finiteArea_vanishing` precedes `bergman_estimate`.
  `amar_norm_le` and `finiteArea_vanishing` are both instances of `norm_mul_sq_sub_le`.
- `amar_not_zeroSet` / `amar_not_divisor`: square root `csq a = a ^ (2⁻¹ : ℂ)`
  (`Complex.cpow_nat_inv_pow`). In `amar_not_divisor` the case `Hf ≡ 0` on `D` is handled
  separately (then `f ≡ 0` and all orders are `0`); otherwise `Hf` has finite order everywhere
  (`analyticOrderAt_ne_top_of_isPreconnected`), and `ord_{ζ²} f ≤ ord_ζ Hf` follows from
  `AnalyticAt.analyticOrderAt_comp` and `ord (ξ² - ζ²) ≥ 1`.
- Lens bounds: reduction to real `a` by `z ↦ c z`, `c = conj a / |a|`
  (`rotation`, measure preserving); rectangles via `Complex.volume_preserving_equiv_real_prod`.
  `Λ ⊆ (2t-1,1) × (-2√ε, 2√ε)` and `(1-3ε/2, 1-ε/2) × (-√(3ε)/2, √(3ε)/2) ⊆ Λ`, `t = |a|`.

---

# Addition of December 2026: the examples without hypotheses

## A. Amar's function
```lean
theorem exists_amar_function :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ) (L : ℝ), DifferentiableOn ℂ f (ball 0 1) ∧
      (∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) ∧ 0 ≤ L ∧
      (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2)) ≤ ENNReal.ofReal (L ^ 2) ∧
      Function.Injective a ∧ (∀ i, a i ∈ ball (0 : ℂ) 1) ∧ (∀ i, f (a i) = 0) ∧
      ¬ Summable (fun i ↦ 1 - ‖a i‖)

theorem amar_example :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∃ w ∈ ball (0 : ℂ) 1, f w ≠ 0) ∧
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖f w‖ ^ 2) < ∞ ∧
      (∃ a : ℕ → ℂ, Function.Injective a ∧ (∀ i, a i ∈ ball (0 : ℂ) 1) ∧ (∀ i, f (a i) = 0) ∧
        ¬ Summable fun i ↦ 1 - ‖a i‖) ∧
      ∃ g k : ℂ × ℂ → ℂ, (∀ z, g z = f ((z.1 + z.2 ^ 2) / 2)) ∧
        (∀ z, k z = g z * (z.2 ^ 2 - z.1) ^ 2) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
        (¬ ∃ h : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn h (ball 0 1) ∧
          {z ∈ ball (0 : ℂ × ℂ) 1 | h z = 0} = {z ∈ ball (0 : ℂ × ℂ) 1 | g z = 0}) ∧
        (¬ ∃ h : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn h (ball 0 1) ∧
          SameDivisorOn h g (ball 0 1)) ∧
        IsBoundedHolomorphicOn k (ball 0 1) ∧ (∃ z ∈ ball (0 : ℂ × ℂ) 1, k z ≠ 0) ∧
        DivisorLEOn g k (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ × ℂ) 1, 0 < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ →
          vanishingOrder g z = vanishingOrder k z
```
Lean: `Examples/{CircleSum,AmarFunction}.lean`, adapted from the formalization of the thesis (`VENDORED.md`); `amar_example` is new.

`f(z) = ∏_{k≥0}(1 + (3/2) z^{4^k})`.
1. The product converges locally uniformly in `D`, so `f` is holomorphic, and `f(0) = 1`.
2. `∏_{k<N} = ∑_S (3/2)^{|S|} z^{e(S)}`, `S ⊆ {0,…,N-1}`, `e(S) = ∑_{k∈S}4^k`, with different exponents. The monomials are orthogonal on circles (`CircleSum.lean`), so the square of the `L²` norm is `π∑_S (9/4)^{|S|}/(e(S)+1)`. The sets with largest element `k` contribute at most
   `(9/4)4^{-k}(1+9/4)^k`, and `13/4 < 4`: the norms of the partial products are bounded, and so is the one of `f`, by Fatou's lemma.
3. For each `k` the `4^k` roots of `z^{4^k} = -2/3` are zeros of `f`, of modulus `(2/3)^{4^{-k}}`, and `1 - (2/3)^x ≥ x/3` for `0 ≤ x ≤ 1`. So each `k` contributes at least `1/3` to `∑(1-|a_i|)`, which diverges. Roots of different `k` have different moduli.
4. `amar_example`: `amar_not_zeroSet`, `amar_isBoundedHolomorphicOn`, `amar_divisorLE` and `amar_sameDivisorOn` with this `f`. The multiplicities on `Δ₀` agree because `z₂² ≠ z₁` there.

## B. The infinite-area example
Lean: `Examples/{InfiniteAreaParseval,InfiniteArea}.lean`, same source. `infiniteArea_example`: `g` inner and not a finite Blaschke product; `E = {z₂ = g(z₁)/2}` is the zero set of a bounded function, `|z₂| ≤ 1/2` on `E`, and `∫_D (1 + |g′|²/4) = ∞`, which is the area of
`E` (Wirtinger; the identification with a Hausdorff measure is not formalized). `exists_innerFunction_not_finiteBlaschke`: `exp(-(1+z)/(1-z))` is such a function.

*Proof.* Suppose `d = ∫_D|g′|² < ∞`. For `z ∈ D`, `φ_z(η) = (z-η)/(1-z̄η)`, `0 < r < 1` and `h(η) = g(rφ_z(η)) - g(rz)`, Parseval's identity gives `mean_T|h|² ≤ 4^N max_{|η|=1/2}|h|² + d/(π(N+1))` for every `N`. For large `N` the second term is small, and for `|z|` near 1 the first one is small, because `(1-|z|)|g′(z)| → 0`.
As `mean_T|g(rφ_z)|² = |g(rz)|² + mean_T|h|²` tends to `|g(z)|²` plus this small quantity, and to 1 when `r → 1`, `|g| → 1` uniformly at the circle. So `g` has finitely many zeros, and if `P` is their Blaschke product, `g/P` and `P/g` are at most 1 in modulus by the maximum principle: `g` is a finite Blaschke product. ∎
The paper quotes Frostman's theorem [Ga, Thm 6.6] instead.
