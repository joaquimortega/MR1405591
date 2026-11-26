# M03 — One-variable tools: factorization, Jensen on annuli, argument principle, local constancy

Paper: no statement of its own; the one-variable facts used in Lemma 1 (p. 331, TeX 323–350:
argument principle, continuity of the slice counts), Lemma 2 (p. 332, eq. (2), TeX 383–388:
Jensen's formula), Lemma 4 (p. 343, TeX 1015–1031: `log|1 − ξ z̄| ≤ log 2`) and the route of
README §3.3 (factorization of the slices).
Lean files: contract `CharpentierOrtegaCerda/OneVar.lean` (coordinator, not edited); helpers (new):
`OneVar/Factorization.lean`, `OneVar/Jensen.lean`, `OneVar/LocalConstancy.lean`,
`OneVar/TorusMean.lean` (the last one is documented in `M00_Defs.md` §4.7).
Depends on: Mathlib; `COC.zeroCount_eq_of_forall_ne_zero`, `COC.zeroCount_of_nonpos`,
`COC.zeroCount_eq_zero_of_forall_ne_zero`, `COC.differentiableOn_slice_fst`,
`COC.isOpen_slice_fst`, `COC.continuousOn_circleAverage_fst`, `COC.differentiableOn_comp_swap`
(`Basic.lean`, M00). No Osgood (M01) is needed.
Used by: M04 (Laurent: factorization of slices), M05 (Lemma 1: `eventually_zeroCount_eq`), M06
(Lemma 2: `circleAverage_log_norm_sub`, monotonicity), M07–M08 (Lemma 3/4: factorization,
`log_norm_eval_eq_finsum`, `norm_eval_le_two_pow`), M09, M11, M12.

## 1. The paper's uses

* Lemma 1 (TeX 326–338): "`n₁(z₁,t) = (2πi)⁻¹ ∫_{|ξ₂|=η₂(t)} h_{z₂}(z₁,ξ₂)/h(z₁,ξ₂) dξ₂`" (argument
  principle) and (TeX 340–346) "both functions `n₁(z₁,t)` and `n₂(z₂,t)` are continuous in `z_i` and
  in `t` because `h(ξ₁,ξ₂) ≠ 0` when `(ξ₁,ξ₂) ∈ ϑ_t` … As they are integer valued functions, … are
  constant" (local constancy; gap H6 of `SOURCE_DIFFERENCES`).
* Lemma 2, eq. (2) (TeX 386–388): "`∫_{T_r} log|u| dσ − ∫_{T_{r₀}} log|u| dσ =
  ∫_{r₀}^r (dt/t)(∫_{D_t} Δ(log|u|))`" — Jensen; with zero counts and no zeros between the circles
  this is `circleAverage_log_norm_sub` (the constant `1/2π` is missing in the paper, N5).
* Lemma 4 (TeX 1017–1031): `u^ε ≤ (log 2/π){∫ iθ₁₁ … + …}` from `log|1 − ξ₁z̄₁| ≤ log 2`; in the
  divisor form this is `norm_eval_le_two_pow` (`|P(w)| ≤ 2^{deg P}` on `T`).

## 2. Formal statements

### 2.1 Contract (`OneVar.lean`, verbatim) and its problems

```lean
theorem exists_eq_polynomial_mul {g : ℂ → ℂ} {s R : ℝ} (hs : 0 ≤ s) (hsR : s < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) :
    ∃ P : Polynomial ℂ, P.Monic ∧ (∀ a ∈ P.roots, ‖a‖ ≤ s) ∧
      (∀ a : ℂ, P.rootMultiplicity a = analyticOrderNatAt g a) ∧
      (∀ ρ, s < ρ → ρ < R → zeroCount g ρ = P.natDegree) ∧
      ∃ e : ℂ → ℂ, DifferentiableOn ℂ e (ball 0 R) ∧ (∀ w ∈ ball (0 : ℂ) R, e w ≠ 0) ∧
        ∀ w ∈ ball (0 : ℂ) R, g w = P.eval w * e w
```
**FALSE as drafted.** The clause `∀ a : ℂ, …` ranges outside `D_R`, where `g` is unconstrained.
Counterexample: `g w = w − 5`, `s = 0`, `R = 1` (no zeros in `D_1`); the roots of `P` satisfy
`‖a‖ ≤ 0`, so `P.rootMultiplicity 5 = 0 ≠ 1 = analyticOrderNatAt g 5`.
**Fix:** `(∀ a ∈ ball (0 : ℂ) R, P.rootMultiplicity a = analyticOrderNatAt g a)`. Also `hs : 0 ≤ s`
is not needed (if `s < 0`, `g` is zero-free on `D_R` and `P = 1`); with the helper proof it is unused.
The corrected statement is `exists_eq_polynomial_mul` (proved). Non-identical vanishing of `g`
is implied by `hne` when `s < R`: the point `w₀ = (max s 0 + R)/2` lies in the annulus if `R > 0`
(and `D_R = ∅` if `R ≤ 0`).

```lean
theorem log_norm_eval_eq_finsum {g : ℂ → ℂ} {s R : ℝ} {P : Polynomial ℂ} (hP : P.Monic)
    (hPg : ∀ a : ℂ, P.rootMultiplicity a = analyticOrderNatAt g a)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) {w : ℂ} (hw : s < ‖w‖) {ρ : ℝ} (hsρ : s < ρ)
    (hρR : ρ ≤ R) :
    Real.log ‖P.eval w‖ =
      ∑ᶠ a ∈ ball (0 : ℂ) ρ, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖
```
True, but `R` and `hρR` are dead (the statement holds without them) and `hPg` can never be supplied
by the corrected `exists_eq_polynomial_mul`. **Fix:** `hPg : ∀ a ∈ ball (0 : ℂ) R, …` — then `hρR` is
used. Corrected statement: `log_norm_eval_eq_finsum` (proved).

```lean
theorem zeroCount_eq_circleIntegral {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closedBall (0 : ℂ) ρ ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w ∈ sphere (0 : ℂ) ρ, g w ≠ 0) :
    (zeroCount g ρ : ℂ) = (2 * π * I)⁻¹ * ∮ w in C(0, ρ), deriv g w / g w
```
True; also true for `ρ = 0` (both sides `0`), so `hρ` could be `0 ≤ ρ` (helper
`zeroCount_eq_circleIntegral`). Not needed by the route below (M05 uses local constancy only).

```lean
theorem eventually_zeroCount_eq {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀), 0 ≤ p.2 →
      zeroCount (fun w ↦ h (w, p.1)) p.2 = zeroCount (fun w ↦ h (w, c₀)) ρ₀
```
True, including `ρ₀ = 0` (then `h (0, c₀) ≠ 0` and both counts vanish near `(c₀, 0)`). `hρ₀` and
the guard `0 ≤ p.2 →` are not needed (negative radii give empty discs; for `ρ₀ < 0` eventually
`p.2 < 0`). Helper `eventually_zeroCount_eq` drops both; `eventually_zeroCount_eq_snd` is the
second-variable version (for `N` in Lemma 1).

```lean
theorem circleAverage_log_norm_sub {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ')
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall (0 : ℂ) ρ' ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ ≤ ρ' → g w ≠ 0) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ' -
        Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ =
      zeroCount g ρ * Real.log (ρ' / ρ)
```
True as stated (helper copy `circleAverage_log_norm_sub`, needed earlier in the import order).

```lean
theorem norm_eval_le_two_pow {P : Polynomial ℂ} (hP : P.Monic) (hroots : ∀ a ∈ P.roots, ‖a‖ < 1)
    {w : ℂ} (hw : ‖w‖ = 1) : ‖P.eval w‖ ≤ 2 ^ P.natDegree
```
True; `‖a‖ ≤ 1` suffices (helper `norm_eval_le_two_pow`, proved).

### 2.2 Helper statements (new files; verbatim, each preceded by `-- ✓ proved` or `-- sorry`)

`OneVar/Factorization.lean` (imports `Basic`):
```lean
-- ✓ proved
theorem analyticOrderNatAt_eq_rootMultiplicity_of_eventuallyEq {g e : ℂ → ℂ} {P : Polynomial ℂ}
    {a : ℂ} (hP : P ≠ 0) (he : AnalyticAt ℂ e a) (hea : e a ≠ 0)
    (hg : g =ᶠ[𝓝 a] fun w ↦ P.eval w * e w) :
    analyticOrderNatAt g a = P.rootMultiplicity a
-- ✓ proved
theorem eqOn_of_eventuallyEq_codiscreteWithin {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hfg : f =ᶠ[codiscreteWithin U] g) :
    EqOn f g U
-- ✓ proved
theorem finprod_sub_zpow_eq_eval {d : ℂ → ℤ} (hd : d.support.Finite) (hd0 : 0 ≤ d) :
    (∏ᶠ u, (· - u) ^ d u) = fun w ↦
      (∏ u ∈ hd.toFinset, (Polynomial.X - Polynomial.C u) ^ (d u).toNat).eval w
-- ✓ proved
theorem divisor_apply_eq_analyticOrderNatAt {g : ℂ → ℂ} {U : Set ℂ} (hg : AnalyticOnNhd ℂ g U)
    {a : ℂ} (ha : a ∈ U) (hfin : analyticOrderAt g a ≠ ⊤) :
    MeromorphicOn.divisor g U a = (analyticOrderNatAt g a : ℤ)
-- ✓ proved
theorem exists_eq_polynomial_mul {g : ℂ → ℂ} {s R : ℝ} (hsR : s < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) :
    ∃ P : Polynomial ℂ, P.Monic ∧ (∀ a ∈ P.roots, ‖a‖ ≤ s) ∧
      (∀ a ∈ ball (0 : ℂ) R, P.rootMultiplicity a = analyticOrderNatAt g a) ∧
      (∀ ρ, s < ρ → ρ < R → zeroCount g ρ = P.natDegree) ∧
      ∃ e : ℂ → ℂ, DifferentiableOn ℂ e (ball 0 R) ∧ (∀ w ∈ ball (0 : ℂ) R, e w ≠ 0) ∧
        ∀ w ∈ ball (0 : ℂ) R, g w = P.eval w * e w
-- ✓ proved
theorem eval_eq_prod_toFinset {P : Polynomial ℂ} (hP : P.Monic) (w : ℂ) :
    P.eval w = ∏ a ∈ P.roots.toFinset, (w - a) ^ P.rootMultiplicity a
-- ✓ proved
theorem log_norm_eval_eq_finsum {g : ℂ → ℂ} {s R : ℝ} {P : Polynomial ℂ} (hP : P.Monic)
    (hPg : ∀ a ∈ ball (0 : ℂ) R, P.rootMultiplicity a = analyticOrderNatAt g a)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) {w : ℂ} (hw : s < ‖w‖) {ρ : ℝ} (hsρ : s < ρ)
    (hρR : ρ ≤ R) :
    Real.log ‖P.eval w‖ =
      ∑ᶠ a ∈ ball (0 : ℂ) ρ, (analyticOrderNatAt g a : ℝ) * Real.log ‖w - a‖
-- ✓ proved
theorem norm_eval_le_two_pow {P : Polynomial ℂ} (hP : P.Monic)
    (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1) {w : ℂ} (hw : ‖w‖ = 1) : ‖P.eval w‖ ≤ 2 ^ P.natDegree
-- sorry
theorem exists_annulus_ne_zero {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : ContinuousOn g U)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ') (hρU : closedBall (0 : ℂ) ρ' ⊆ U)
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ ≤ ρ' → g w ≠ 0) :
    ∃ s R : ℝ, 0 ≤ s ∧ s < ρ ∧ ρ' < R ∧ ball (0 : ℂ) R ⊆ U ∧
      ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0
```
`OneVar/Jensen.lean` (imports `Factorization`):
```lean
-- sorry
theorem circleAverage_log_norm_eq_natDegree_mul {g e : ℂ → ℂ} {P : Polynomial ℂ} {s R : ℝ}
    (hP : P.Monic) (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ s) (he : DifferentiableOn ℂ e (ball 0 R))
    (he0 : ∀ w ∈ ball (0 : ℂ) R, e w ≠ 0) (hgPe : ∀ w ∈ ball (0 : ℂ) R, g w = P.eval w * e w)
    (hs : 0 ≤ s) {r : ℝ} (hsr : s < r) (hrR : r < R) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r =
      P.natDegree * Real.log r + Real.log ‖e 0‖
-- sorry
theorem circleAverage_log_norm_sub {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ')
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall (0 : ℂ) ρ' ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ ≤ ρ' → g w ≠ 0) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ' -
        Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ =
      zeroCount g ρ * Real.log (ρ' / ρ)
-- sorry
theorem circleAverage_log_norm_mono {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r')
    (hr'U : closedBall (0 : ℂ) r' ⊆ U) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r ≤
      Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r'
-- sorry
theorem zeroCount_eq_circleIntegral {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {U : Set ℂ}
    (hU : IsOpen U) (hρU : closedBall (0 : ℂ) ρ ⊆ U) (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w ∈ sphere (0 : ℂ) ρ, g w ≠ 0) :
    (zeroCount g ρ : ℂ) = (2 * π * I)⁻¹ * ∮ w in C(0, ρ), deriv g w / g w
```
`OneVar/LocalConstancy.lean` (imports `Jensen`):
```lean
-- sorry
theorem exists_tube {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hh : ContinuousOn h U)
    {c₀ : ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U)
    (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∃ δ > 0, δ < ρ₀ ∧ (∀ w c : ℂ, ‖w‖ ≤ ρ₀ + δ → ‖c - c₀‖ ≤ δ → (w, c) ∈ U) ∧
      ∀ w c : ℂ, ρ₀ - δ ≤ ‖w‖ → ‖w‖ ≤ ρ₀ + δ → ‖c - c₀‖ ≤ δ → h (w, c) ≠ 0
-- sorry
theorem eventually_zeroCount_eq {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀),
      zeroCount (fun w ↦ h (w, p.1)) p.2 = zeroCount (fun w ↦ h (w, c₀)) ρ₀
-- ✓ proved
theorem eventually_zeroCount_eq_snd {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {c₀ : ℂ} {ρ₀ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ ≤ ρ₀ → (c₀, w) ∈ U) (hne : ∀ w : ℂ, ‖w‖ = ρ₀ → h (c₀, w) ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀, ρ₀),
      zeroCount (fun w ↦ h (p.1, w)) p.2 = zeroCount (fun w ↦ h (c₀, w)) ρ₀
```

## 3. Detailed proofs

### 3.1 Bridges (all proved in `Factorization.lean`)

* **B1** `analyticOrderNatAt_eq_rootMultiplicity_of_eventuallyEq`. Let `k = rootMultiplicity a P`,
  `Q = P /ₘ (X − C a)^k`. Then `(X − C a)^k * Q = P` (`Polynomial.pow_mul_divByMonic_rootMultiplicity_eq`)
  and `Q.eval a ≠ 0` (`Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a hP`). Near `a`,
  `g w = (w − a)^k • (Q.eval w * e w)` with `Q.eval · * e` analytic (`Polynomial.differentiable`,
  `Differentiable.analyticAt`) and nonzero at `a`; `AnalyticAt.analyticOrderAt_eq_natCast` gives
  `analyticOrderAt g a = k`. (Mathlib has no lemma relating `analyticOrderAt` and
  `rootMultiplicity`; this is it.)
* **B2** `eqOn_of_eventuallyEq_codiscreteWithin`. `eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE`
  gives `f =ᶠ[𝓝[≠] z] g` at `z ∈ U` (U open); `ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE`
  upgrades to `𝓝 z`; `.eq_of_nhds`.
* **B3** `finprod_sub_zpow_eq_eval`. `Function.FactorizedRational.finprod_eq_fun`, then
  `finprod_eq_prod_of_mulSupport_subset` on `hd.toFinset`, `Polynomial.eval_prod`, and
  `zpow_natCast` + `Int.toNat_of_nonneg`.
* **B4** `divisor_apply_eq_analyticOrderNatAt`. `MeromorphicOn.AnalyticOnNhd.divisor_apply` (note the
  namespace), then `lift` the finite order to `ℕ`.

### 3.2 `exists_eq_polynomial_mul` (proved, 110 lines)

1. If `R ≤ 0`: `ball 0 R = ∅`; take `P = 1`, `e = 1`; `zeroCount g ρ = 0` (`ρ < R ≤ 0`).
2. `U = ball 0 R`, `g` analytic on `U` (`DifferentiableOn.analyticOnNhd`). The real point
   `m = (max s 0 + R)/2` lies in the annulus, so `g m ≠ 0`; by
   `AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected` (`U` convex) every order on `U` is finite.
3. `D = MeromorphicOn.divisor g U`. `D a = analyticOrderNatAt g a` on `U` (B4). Support: a point of
   the support is a zero, hence `‖a‖ ≤ s` (`hne`). Finite: choose `max s 0 < s' < R`; the support is
   contained in the support of `divisor g (closedBall 0 s')` (same values by B4), finite by
   `Function.locallyFinsuppWithin.finiteSupport` (compact). `0 ≤ D` (`MeromorphicOn.AnalyticOnNhd.divisor_nonneg`).
4. `MeromorphicOn.extract_zeros_poles` (orders `≠ ⊤` via `AnalyticAt.meromorphicOrderAt_eq`): `e`
   analytic and zero-free on `U`, `g =ᶠ[codiscreteWithin U] (∏ᶠ u, (· − u)^{D u}) • e`.
5. `P = ∏_{u ∈ supp D} (X − C u)^{(D u).toNat}`, monic (`Polynomial.monic_prod_of_monic`). By B3 and
   B2 (both sides continuous on `U`), `g = P.eval · * e` on `U`.
6. Roots: `P.eval a = 0` ⇒ `a = u` for some `u ∈ supp D` (`Finset.prod_eq_zero_iff`,
   `pow_eq_zero_iff'`) ⇒ `‖a‖ ≤ s`.
7. Multiplicities on `U`: B1 with the local identity `g = P.eval · * e` (U open).
8. Count, `s < ρ < R`: `finsum_mem_eq_sum_of_subset` with `t = P.roots.toFinset` (support ⊆ roots by
   7 and `Polynomial.rootMultiplicity_pos`; roots ⊆ `ball 0 ρ` as `‖a‖ ≤ s < ρ`), then 7,
   `Polynomial.count_roots`, `Multiset.toFinset_sum_count_eq`,
   `(IsAlgClosed.splits P).natDegree_eq_card_roots`.

### 3.3 `eval_eq_prod_toFinset`, `log_norm_eval_eq_finsum` (proved)

`(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP`, `Finset.prod_multiset_map_count`,
`Polynomial.count_roots`. Then `norm_prod`, `Real.log_prod` (factors `≠ 0` since `‖a‖ ≤ s < ‖w‖`),
`norm_pow`, `Real.log_pow`, and the same `finsum_mem_eq_sum_of_subset` as in 3.2.8. (Recommended
extra helper for 3.6: `log_norm_eval_eq_sum`: for `P.eval w ≠ 0`,
`Real.log ‖P.eval w‖ = ∑ a ∈ P.roots.toFinset, (P.rootMultiplicity a : ℝ) * Real.log ‖w - a‖` —
the first half of this proof.)

### 3.4 `norm_eval_le_two_pow` (proved)

`eval_eq_prod_toFinset`, `norm_prod`, `natDegree_eq_card_roots`, `← Multiset.toFinset_sum_count_eq`,
`← Finset.prod_pow_eq_pow_sum`, `Finset.prod_le_prod₀`, `pow_le_pow_left₀`,
`‖w − a‖ ≤ ‖w‖ + ‖a‖ ≤ 2`. Contract: `norm_eval_le_two_pow hP (fun a ha ↦ (hroots a ha).le) hw`.

### 3.5 `exists_annulus_ne_zero` (40 lines)

1. `K = {w | ρ ≤ ‖w‖} ∩ closedBall 0 ρ'` is compact (`isCompact_closedBall.inter_left`,
   closed by `isClosed_le continuous_const continuous_norm`).
2. `V = U ∩ g ⁻¹' {0}ᶜ` is open (`hg.isOpen_inter_preimage hU isOpen_compl_singleton`), `K ⊆ V`.
3. `IsCompact.exists_thickening_subset_open` gives `δ₁ > 0`, `thickening δ₁ K ⊆ V`; the same for
   `closedBall 0 ρ' ⊆ U` gives `δ₂`, and `thickening_closedBall δ₂ (le of ρ' ≥ 0)` identifies
   `thickening δ₂ (closedBall 0 ρ') = ball 0 (δ₂ + ρ')`.
4. `δ = min (min δ₁ δ₂) ρ / 2`, `s = ρ − δ` (`0 < s`), `R = ρ' + δ`. Then `ball 0 R ⊆ U` (step 3).
5. Zero-free: let `s < ‖w‖ < R`. If `w ∈ K` done. Else `w ≠ 0` and the radial point
   `w' = ((t / ‖w‖ : ℝ) : ℂ) * w` with `t = ρ` (if `‖w‖ < ρ`) or `t = ρ'` (if `‖w‖ > ρ'`) lies in `K`
   (`‖w'‖ = t`) and `‖w − w'‖ = |‖w‖ − t| < δ < δ₁` (factor `w − w' = (1 − t/‖w‖) • w`,
   `norm_smul`, `abs_sub_comm`), so `w ∈ thickening δ₁ K` (`Metric.mem_thickening_iff`).
   Isolate the radial computation as a private lemma: for `w ≠ 0`, `0 ≤ t`:
   `‖((t / ‖w‖ : ℝ) : ℂ) * w‖ = t ∧ ‖w - ((t / ‖w‖ : ℝ) : ℂ) * w‖ = |‖w‖ - t|`.

### 3.6 `circleAverage_log_norm_eq_natDegree_mul` (40 lines)

1. `0 < r`; `closedBall 0 r ⊆ ball 0 R`; on `sphere 0 r`: `‖w‖ = r > s`, so `P.eval w ≠ 0` (else
   `w ∈ P.roots`, `Polynomial.mem_roots hP.ne_zero`, `‖w‖ ≤ s`) and `e w ≠ 0`.
2. `Real.circleAverage_congr_sphere` (with `|r| = r`): on the sphere
   `log‖g w‖ = ∑ a ∈ P.roots.toFinset, μ a * log‖w − a‖ + log‖e w‖` (`hgPe`, `norm_mul`,
   `Real.log_mul`, helper `log_norm_eval_eq_sum`), `μ a = P.rootMultiplicity a`.
3. `Real.circleAverage_add`, `Real.circleAverage_sum`, `Real.circleAverage_fun_smul` (scalar `μ a`);
   integrability of `log‖· − a‖` and `log‖e ·‖` on the circle: `ContinuousOn.circleIntegrable`
   (continuous where nonzero) or `MeromorphicOn.circleIntegrable_log_norm`.
4. `circleAverage_log_norm_sub_const_of_mem_closedBall` (`a ∈ closedBall 0 |r|`): each mean is
   `log r`. `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero` (e analytic zero-free on
   `closedBall 0 |r| ⊆ ball 0 R`): `CA_r log‖e‖ = log‖e 0‖`.
5. `∑ μ a * log r = (∑ μ a) log r = natDegree * log r` (`Finset.sum_mul`, `count_roots`,
   `Multiset.toFinset_sum_count_eq`, `natDegree_eq_card_roots`), `push_cast`.

### 3.7 `circleAverage_log_norm_sub` (15 lines)

1. `exists_annulus_ne_zero hU hg.continuousOn hρ hρρ' hρU hne`: `s, R`.
2. `exists_eq_polynomial_mul (hg.mono hball)`: `P`, `e`, `zeroCount g ρ = P.natDegree`.
3. 3.6 at `r = ρ'` and `r = ρ`; subtract; `Real.log_div hρ'.ne' hρ.ne'`; `ring`.

### 3.8 `zeroCount_eq_circleIntegral` (argument principle, 60 lines)

1. `ρ = 0`: `zeroCount_of_nonpos`, `circleIntegral.integral_radius_zero`; `simp`.
2. `ρ > 0`: `exists_annulus_ne_zero` with `ρ' = ρ` (`hne` gives zero-freeness for `ρ ≤ ‖w‖ ≤ ρ`)
   and `exists_eq_polynomial_mul`: `P, e` on `ball 0 R`, `zeroCount g ρ = natDegree`.
3. For `w ∈ sphere 0 ρ`: `g =ᶠ[𝓝 w] (P.eval · * e ·)` (open ball), so
   `deriv g w = P.derivative.eval w * e w + P.eval w * deriv e w`
   (`Filter.EventuallyEq.deriv_eq`, `deriv_mul`, `Polynomial.deriv`); dividing by
   `g w = P.eval w * e w ≠ 0`: `deriv g w / g w = P.derivative.eval w / P.eval w + deriv e w / e w`
   (`field_simp`), and `P.derivative.eval w / P.eval w = (P.roots.map fun z ↦ 1 / (w - z)).sum`
   (`(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero`).
4. `circleIntegral.integral_congr hρ.le` to the sum; `circleIntegral.integral_add` (continuity on
   the sphere ⇒ `ContinuousOn.circleIntegrable`).
5. Helper (by `Multiset.induction_on`, 20 lines): if `∀ z ∈ m, ‖z‖ < ρ` then
   `∮ w in C(0, ρ), (m.map fun z ↦ 1 / (w - z)).sum = 2 * π * I * Multiset.card m`
   (`Multiset.map_cons`, `Multiset.sum_cons`, `circleIntegral.integral_add`, `one_div`,
   `circleIntegral.integral_sub_inv_of_mem_ball`; the empty case by `simp [circleIntegral]`).
6. `∮ deriv e / e = 0`: `circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le
   Set.countable_empty`, continuity on `closedBall 0 ρ ⊆ ball 0 R` and differentiability on
   `ball 0 ρ` of `deriv e / e` (`DifferentiableOn.deriv he isOpen_ball`, `DifferentiableOn.div`).
7. `(2πi)⁻¹ (2πi · card roots) = natDegree` (`natDegree_eq_card_roots`, `field_simp` with
   `Real.pi_ne_zero`, `Complex.I_ne_zero`).

### 3.9 `circleAverage_log_norm_mono` (Jensen route, 50 lines)

No factorization is needed (and `g ≡ 0` is allowed). `g` is analytic, hence meromorphic, on
`closedBall 0 r'` (`hg.analyticOnNhd hU |>.mono hr'U`). For `ρ ∈ {r, r'}` (`ρ > 0`,
`|ρ| = ρ`), `MeromorphicOn.circleAverage_log_norm` gives
`CA_ρ = ∑ᶠ u, D_ρ u * log (ρ * ‖0 − u‖⁻¹) + D_ρ 0 * log ρ + log‖meromorphicTrailingCoeffAt g 0‖`,
`D_ρ = MeromorphicOn.divisor g (closedBall 0 ρ)`.
1. `D_r u = D_{r'} u` for `u ∈ closedBall 0 r` (`MeromorphicOn.divisor_apply` on both sides gives the
   same `(meromorphicOrderAt g u).untop₀`); `D_r u = 0` off `closedBall 0 r`
   (`supportWithinDomain`); `0 ≤ D_ρ` (`MeromorphicOn.AnalyticOnNhd.divisor_nonneg`); finite supports
   (`finiteSupport`, compact).
2. Termwise `φ_r u ≤ φ_{r'} u`, `φ_ρ u = D_ρ u * log (ρ * ‖u‖⁻¹)`: `u = 0`: both are `log 0 = 0`
   (`norm_zero`, `inv_zero`, `mul_zero`, `Real.log_zero`); `0 < ‖u‖ ≤ r`: same coefficient `≥ 0`
   and `Real.log_le_log`; `‖u‖ > r`: left side `0`, right side `≥ 0` (`log (r'/‖u‖) ≥ 0` if
   `‖u‖ ≤ r'`, coefficient `0` otherwise).
3. `finsum_le_finsum` (supports ⊆ supports of `D_ρ`), and `D_r 0 * log r ≤ D_{r'} 0 * log r'`.
   The trailing-coefficient terms are equal. `linarith`.
(Do **not** use `ValueDistribution.logCounting_monotoneOn`: it needs `Meromorphic g` on `ℂ`.)

### 3.10 `exists_tube` (50 lines)

Same pattern as 3.5 in `ℂ × ℂ` (sup norm, `Prod.dist_eq`):
1. `K₁ = closedBall 0 ρ₀ ×ˢ {c₀}` compact `⊆ U`; `K₂ = sphere 0 ρ₀ ×ˢ {c₀}` compact
   `⊆ V = U ∩ h ⁻¹' {0}ᶜ` (open: `hh.isOpen_inter_preimage`).
2. Thickenings `δ₁`, `δ₂` (`IsCompact.exists_thickening_subset_open`); `δ = min (min δ₁ δ₂) ρ₀ / 2`.
3. `‖w‖ ≤ ρ₀ + δ`, `‖c − c₀‖ ≤ δ` ⇒ `dist (w, c) (w', c₀) ≤ δ < δ₁` with `w' = w` or the radial point
   of radius `ρ₀` (3.5.5), so `(w, c) ∈ thickening δ₁ K₁ ⊆ U`.
4. `ρ₀ − δ ≤ ‖w‖ ≤ ρ₀ + δ` ⇒ radial point `w'` of radius `ρ₀`, `dist ≤ δ < δ₂`, so `h (w, c) ≠ 0`.

### 3.11 `eventually_zeroCount_eq` (100 lines)

*Why not the paper's argument.* Continuity of `c ↦ ∮ ∂₁h(w,c)/h(w,c) dw` needs joint continuity of
`∂₁h`, i.e. two-variable regularity (Osgood/Cauchy). Instead the count is expressed through Jensen:
only continuity of `h` is used. The radius is decoupled from the parameter (no reparametrization of
moving circles).

*Case `ρ₀ < 0`.* Eventually `p.2 < 0` (`(continuous_snd.tendsto _).eventually (gt_mem_nhds hρ₀)`);
both sides are `0` (`zeroCount_of_nonpos`).

*Case `ρ₀ = 0`.* `h (0, c₀) ≠ 0` (`hne 0`), `(0, c₀) ∈ U`; `h` is continuous at `(0, c₀)`, so there is
`ε > 0` with `h ≠ 0` on `ball (0, c₀) ε` (`ContinuousAt.eventually_ne`, `Metric.eventually_nhds_iff`).
For `dist p (c₀, 0) < ε` and `‖w‖ < p.2`: `dist (w, p.1) (0, c₀) < ε`, so
`zeroCount_eq_zero_of_forall_ne_zero` gives `0`; the right side is `zeroCount _ 0 = 0`.

*Case `ρ₀ > 0`.*
1. `exists_tube` (with `hh.continuousOn`): `δ ∈ (0, ρ₀)`; put `ρ₁ = ρ₀ − δ > 0`, `ρ₂ = ρ₀ + δ`,
   `B = closedBall c₀ δ`.
2. For `c ∈ B`, `g_c = fun w ↦ h (w, c)` is holomorphic on the open set `{w | (w, c) ∈ U}`
   (`differentiableOn_slice_fst`, `isOpen_slice_fst`) containing `closedBall 0 ρ₂`, and zero-free on
   `ρ₁ ≤ ‖w‖ ≤ ρ₂`.
3. *Radius change.* For `c ∈ B` and `ρ ∈ (ρ₁, ρ₂)`: `zeroCount g_c ρ = zeroCount g_c ρ₀`
   (`zeroCount_eq_of_forall_ne_zero`, applied with `(min ρ ρ₀, max ρ ρ₀)`); also
   `zeroCount g_c ρ₁ = zeroCount g_c ρ₀`.
4. *Jensen.* `circleAverage_log_norm_sub` on `g_c`, radii `ρ₁ ≤ ρ₂`:
   `(zeroCount g_c ρ₀ : ℝ) = (A₂ c − A₁ c) / L`, `A_i c = circleAverage (log‖h (·, c)‖) 0 ρ_i`,
   `L = log (ρ₂/ρ₁) > 0` (`Real.log_pos`, `one_lt_div`).
5. *Continuity.* `A_i` is `ContinuousOn B`: `continuousOn_circleAverage_fst` with `K = B` and
   `u = fun z ↦ log‖h z‖`, continuous on `sphere 0 ρ_i ×ˢ B` (`⊆ U`, `h ≠ 0` there:
   `ContinuousOn.log`, `ContinuousOn.norm`). Hence `n c := (zeroCount g_c ρ₀ : ℝ)` is `ContinuousOn B`
   (`ContinuousOn.congr`), so `ContinuousAt` at `c₀` (`closedBall_mem_nhds`).
6. *Integer values.* `Metric.tendsto_nhds` gives eventually `dist (n c) (n c₀) < 1`; by
   `Nat.pairwise_one_le_dist` (and `Nat.dist_cast_real`) the counts are equal.
7. *Combine.* In `𝓝 (c₀, ρ₀)` (sup metric): eventually `‖p.1 − c₀‖ < δ`, `|p.2 − ρ₀| < δ`, and
   `n p.1 = n c₀` (pull back 6 by `continuous_fst.tendsto`); then 3 and 6.

### 3.12 Contract theorems

The helper names are now the contract names (no primed copies): the contract statements are proved
directly in the helper files (`OneVar/Factorization.lean`, `Jensen.lean`, `LocalConstancy.lean`).
`exists_eq_polynomial_mul` has no `hs` and its multiplicity clause is on `ball 0 R`;
`zeroCount_eq_circleIntegral` takes `0 ≤ ρ`; `eventually_zeroCount_eq` has no `hρ₀`.

## 4. Lean proof plan

| File | Content | Status | Remaining size |
|---|---|---|---|
| `Basic.lean` (M00) | API | compiles; slice/zeroCount helpers used here proved | — |
| `OneVar/Factorization.lean` | B1–B4, 3.2–3.5 | all proved except `exists_annulus_ne_zero` | 40 |
| `OneVar/Jensen.lean` | 3.6–3.9 (+ helpers `log_norm_eval_eq_sum`, multiset circle integral) | `sorry` | 200 |
| `OneVar/LocalConstancy.lean` | 3.10, 3.11, `_snd` (proved) | `sorry` | 150 |
| `OneVar/TorusMean.lean` | M00 §4.7 | `sorry` | 30 (+ 400 general case) |

Risky steps.
* 3.11.5: `continuousOn_circleAverage_fst` is proved (the parametric-integral step); the remaining
  risk is bookkeeping of `|ρ_i|` vs `ρ_i` and of the sets `sphere 0 ρ_i ×ˢ B ⊆ U`.
* 3.9: the `u = 0` term of Jensen's finsum is `log 0 = 0` by Lean's conventions (`‖0‖⁻¹ = 0`); check
  with `simp` early.
* 3.8.3: the product rule must be taken for the function `fun x ↦ P.eval x * e x`, not for `g`;
  rewrite `deriv g w` first with `Filter.EventuallyEq.deriv_eq`.
* 3.5/3.10: the radial projection lemma; write it once (private) in `Factorization.lean`.

## 5. Notebook items

* **E (contract)** `exists_eq_polynomial_mul`: multiplicity clause over all of `ℂ` is false (§2.1);
  fixed to `a ∈ ball 0 R`; `0 ≤ s` unneeded.
* **S** `log_norm_eval_eq_finsum`: `R`, `hρR` dead as drafted; restrict `hPg` to the disc.
* **S** `eventually_zeroCount_eq`: `0 ≤ ρ₀` and the guard `0 ≤ p.2` unneeded;
  `zeroCount_eq_circleIntegral` holds for `ρ = 0`; `norm_eval_le_two_pow` holds for `‖a‖ ≤ 1`.
* **G (H6), p. 331, TeX 340–346**: the continuity of `n₁(z₁, t)` in `(z₁, t)` asserted in Lemma 1 is
  proved here as `eventually_zeroCount_eq` (moving radius handled combinatorially across a zero-free
  annulus; the parameter handled by Jensen, i.e. by continuity of circle means of `log|h|`, not by
  the argument principle).
* **D** The argument principle of Lemma 1 (TeX 326–338) is formalized (`zeroCount_eq_circleIntegral`)
  but not used by the route.
* **N5, p. 332, TeX 386–388**: Jensen (2) is stated with zero counts: no `1/2π` issue.

## Implementation notes

* All `sorry`s are proved; statements are unchanged.
* Contract names replace the primed helper names (see §3.12).
* `exists_annulus_ne_zero` and `exists_tube` use a shared radial lemma (`norm_radial_mul` in
  `Factorization.lean`; `exists_near_sphere` in `LocalConstancy.lean`).
* `circleAverage_log_norm_mono` is the compiled proof from M06 Appendix A5 (Jensen route, as in
  §3.9).
* The argument principle needs two small helpers (`circleIntegrable_sum_inv_sub`,
  `circleIntegral_sum_inv_sub`); `ρ = 0` is handled by `zeroCount_of_nonpos`.
* `eventually_zeroCount_eq` is split into `eventually_zeroCount_eq_of_pos` (case `ρ₀ > 0`) plus the
  cases `ρ₀ < 0`, `ρ₀ = 0`; helpers `zeroCount_eq_of_mem_Icc`, `nat_eq_of_abs_sub_lt_one`.
* §2.1 displays pre-fix statements; the Lean files are authoritative.
