# M06 — Lemma 2

Paper: Lemma 2 and its proof, pp. 332–333 (PDF pages 6–7), TeX `literature/charpen.tex` lines 361–479 (label
`Blas`; equations (2) = `Je`, (3) = `monstre`, (4) = `B`, (5) = `A`, (6) = `C`).
Lean files: `CharpentierOrtegaCerda/Lemma2.lean` (main statements), `CharpentierOrtegaCerda/Lemma2/Jensen.lean`
(one-variable tools), `CharpentierOrtegaCerda/Lemma2/Torus.lean` (torus means).
Depends on: M00 (`Defs.lean`: `torus`, `zeroCount`, `torusAverage`, `IsRadiusCurve`, `AvoidsTori`; `Basic.lean`:
`zeroCount_of_nonpos`, `analyticOrderNatAt_eq_zero_of_ne_zero`, `zeroCount_eq_of_forall_ne_zero`, `mem_torus`,
`torus_eq_prod`, `isCompact_torus`, `torus_subset_ball`); M03 (contract `COC.circleAverage_log_norm_sub`; helper
`COC.circleAverage_log_norm_mono` of `OneVar/Jensen.lean`); M05 (`COC.lemma1`, `COC.differentiableOn_comp_swap_ball`).
Used by: M10 (`COC.theorem1` uses the first half of `lemma2` for hypothesis (c) of Theorem 1′).

## 1. The paper's statement and proof

Quoted from the TeX and checked against the PDF renders of pp. 332–333 (no mathematical difference between print and
TeX, `fixed/SOURCE_DIFFERENCES.md`).

> **Lemma 2.** *If we have a divisor `E` with associated `(1,1)` current `θ` such that it satisfies the conclusion of
> Lemma 1, i.e.* `∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂) = M, ∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂) = N, ∀ (z₁, z₂) ∈ ϑ_t` *and the support
> of `θ` does not intersect `ϑ_t`, then the divisor `E` satisfies the Blaschke condition, i.e. if `δ_{∂D²}` is the
> distance to the boundary of `D²`:* `∫_{D²} δ_{∂D²} |θ| < ∞`.   (TeX 361–376, p. 332)

*Proof* (TeX 378–479, pp. 332–333), summarised with the displays quoted:

1. (TeX 378–383) "Let `f` be an holomorphic function such that it defines the divisor `E`, i.e. `θ = i∂∂̄ log|f|`, by
   [Ch1], it suffices to prove that `sup_{r<1} ∫_{T_r × T_r} log|f| dσ < +∞`."
2. (TeX 384–389) Jensen: for `u` holomorphic in `D`, `0 < r₀ < r < 1`,
   `(2)  ∫_{T_r} log|u| dσ − ∫_{T_{r₀}} log|u| dσ = ∫_{r₀}^{r} (dt/t) (∫_{D_t} Δ(log|u|))`.
3. (TeX 390–399) "Now, we fix `t₀`, and take `t` big enough, such that `0 < t₀ < t < 1` and `η_j(t) > η_j(t₀)`,
   `j = 1, 2`. We make a partition of the parameter interval `t₀ < ⋯ < t_n = t` such that for any `0 ≤ i < n` the set
   `S_i = {(z₁, z₂); min(η_j(t_i), η_j(t_{i+1})) ≤ |z_j| ≤ max(η_j(t_i), η_j(t_{i+1})), j = 1, 2}` does not intersect
   the suport of `θ`."
4. (TeX 399–415) The staircase: `(3)` writes the difference of the means over `T_{η₁(t_{i+1})} × T_{η₂(t_{i+1})}` and
   `T_{η₁(t_i)} × T_{η₂(t_i)}` as `A + B` through the corner torus `T_{η₁(t_i)} × T_{η₂(t_{i+1})}`:
   `A` = (mean over `T_{η₁(t_{i+1})} × T_{η₂(t_{i+1})}`) − (mean over `T_{η₁(t_i)} × T_{η₂(t_{i+1})}`),
   `B` = (mean over `T_{η₁(t_i)} × T_{η₂(t_{i+1})}`) − (mean over `T_{η₁(t_i)} × T_{η₂(t_i)}`).
5. (TeX 421–438) `B = ∫_{ξ₁ ∈ T_{η₁(t_i)}} {∫_{η₂(t_i)}^{η₂(t_{i+1})} (ds/s) (∫_{ξ₂∈D_s} θ₂₂(ξ₁, ξ₂))}`; "As the support
   of `θ` does not intersect `S_i` then for any `|ξ₁| = |η₁(t_i)|` [sic] and any `s` between `η₂(t_i)`,
   `η₂(t_{i+1})`, `∫_{D_s} θ₂₂(ξ₁, ξ₂) = ∫_{D_{η₂(t_i)}} θ₂₂(ξ₁, ξ₂)`. Thus, because of the hypothesis of the lemma we
   get `(4)  B = N ∫_{η₂(t_i)}^{η₂(t_{i+1})} ds/s`."
6. (TeX 439–448) `A = ∫_{ξ₂ ∈ T_{η₂(t_{i+1})}} {∫_{η₁(t_i)}^{η₁(t_{i+1})} (ds/s)(∫_{ξ₁∈D_s} θ₁₁(ξ₁, ξ₂))}`. "Just like
   before we get `(5)  A = M ∫_{η₁(t_i)}^{η₁(t_{i+1})} ds/s`."
7. (TeX 449–469) Telescoping over `i` gives
   `(6)  ∫_{T_{η₁(t)} × T_{η₂(t)}} log|f| dσ − ∫_{T_{η₁(t₀)} × T_{η₂(t₀)}} log|f| dσ
        = M ∫_{η₁(t₀)}^{η₁(t)} ds/s + N ∫_{η₂(t₀)}^{η₂(t)} ds/s ≤ M log(1/η₁(t₀)) + N log(1/η₂(t₀))`.
8. (TeX 471–479) "Define `η(t) = min(η₁(t), η₂(t))`. Then, by the subharmonicity and using (6) we obtain
   `∫_{T_{η(t)} × T_{η(t)}} log|f| ≤ ∫_{T_{η₁(t)} × T_{η₂(t)}} log|f| ≤ C(η₁(t₀), η₂(t₀)) (M + N +
   ∫_{T_{η₁(t₀)} × T_{η₂(t₀)}} log|f|) ≤ C < +∞`." ∎

## 2. Formal statements

Divisor level (README §1): `f = h` is the defining function; `θ₁₁`-masses are zero counts. The Blaschke condition
`∫ δ|θ| < ∞` is a separate theorem, `lemma2_blaschke` (§6), which does not use [Ch1]; `lemma2` is the torus-mean form
`sup_t I(t) < ∞`, `sup_{r<1} ∫_{T_r × T_r} log|h| < ∞`, which is what the proof establishes and what Theorem 1′ (c)
needs. `I(t) := torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t)` is the normalised mean over
`T_{η₁(t)} × T_{η₂(t)}`. Note the Lean conventions: `Real.log 0 = 0`, and `Real.circleAverage f c R = 0` when `f` is
not circle integrable (`Real.circleAverage.integral_undef`).

Main statements (frozen; verbatim from `Lemma2.lean`):

```lean
theorem lemma2_jensen {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) -
        torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t₀) (η₂ t₀) =
      M * Real.log (η₁ t / η₁ t₀) + N * Real.log (η₂ t / η₂ t₀)

theorem lemma2 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ C : ℝ, (∀ t ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) ≤ C) ∧
      ∀ r ∈ Ico (0 : ℝ) 1, torusAverage (fun z ↦ Real.log ‖h z‖) r r ≤ C
```

* `lemma2_jensen` is identity (6) (with `∫_a^b ds/s = log(b/a)`). Its hypotheses `hM`, `hN` are the conclusion of
  Lemma 1 restricted to the tori (no neighbourhood needed). It holds for `t < t₀` too. No positivity hypotheses (removed, README §3.9; see C6 and L2-G2).
* `lemma2`, first conclusion: `sup_t I(t) < ∞` (from (6) and `η_i ≤ 1`). Second conclusion: the paper's
  `sup_{r<1} ∫_{T_r × T_r} log|f| dσ < ∞`. It is **true with Lean's conventions** but its proof needs the
  integrability of `log |h|` on tori that meet the zero set of `h` (§3, B16–B19, a Tonelli argument). It is not used
  downstream (M10 uses only the first half). Tori through zeros cannot be avoided: for
  `h = (z₁ − r e^{iKz₂})(z₂ − r e^{iKz₁})` with `0 < r`, `r e^K < 1`, every torus `T_r × T_s` and `T_s × T_r`
  (`0 ≤ s < 1`) meets the zero set (take `z₂ = ±s`, resp. `z₁ = ±s`), while the curve `η₁ = η₂ = r e^K + (1 − r e^K)t`
  avoids it; so any monotone comparison of `T_r × T_r` with a curve torus passes through tori meeting the zeros. The
  `max … 0` in `torusAverage_log_norm_le` avoids the hard lower bound (`log |h| ∈ L¹` on *every* torus, needed for
  the planned `OneVar/TorusMean.lean`, not built): only the integrability of the inner mean that is
  already known, plus Tonelli, is used.

Helper statements. Used from other modules (not restated; `Lemma2/Jensen.lean` imports `Basic.lean` and
`OneVar/Jensen.lean`):

```lean
-- Basic.lean (M00)
theorem zeroCount_of_nonpos (g : ℂ → ℂ) {ρ : ℝ} (hρ : ρ ≤ 0) : zeroCount g ρ = 0
theorem analyticOrderNatAt_eq_zero_of_ne_zero {g : ℂ → ℂ} {a : ℂ} (ha : g a ≠ 0) :
    analyticOrderNatAt g a = 0
theorem zeroCount_eq_of_forall_ne_zero {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρρ' : ρ ≤ ρ')
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ < ρ' → g w ≠ 0) : zeroCount g ρ' = zeroCount g ρ
theorem torus_eq_prod (r₁ r₂ : ℝ) : torus r₁ r₂ = sphere (0 : ℂ) r₁ ×ˢ sphere (0 : ℂ) r₂
theorem isCompact_torus (r₁ r₂ : ℝ) : IsCompact (torus r₁ r₂)
theorem torus_subset_ball {r₁ r₂ R : ℝ} (h₁ : r₁ < R) (h₂ : r₂ < R) :
    torus r₁ r₂ ⊆ ball (0 : ℂ × ℂ) R
-- OneVar/Jensen.lean (M03); proof: Appendix
theorem circleAverage_log_norm_mono {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r')
    (hr'U : closedBall (0 : ℂ) r' ⊆ U) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r ≤
      Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 r'
```

`Lemma2/Jensen.lean` (one variable):

```lean
theorem zeroCount_eq_of_forall_ne_zero_min_max {g : ℂ → ℂ} {ρ ρ' : ℝ}
    (hne : ∀ w : ℂ, min ρ ρ' ≤ ‖w‖ → ‖w‖ ≤ max ρ ρ' → g w ≠ 0) :
    zeroCount g ρ = zeroCount g ρ'

theorem circleAverage_log_norm_sub_of_nonneg {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    {U : Set ℂ} (hU : IsOpen U) (hρU : closedBall (0 : ℂ) (max ρ ρ') ⊆ U)
    (hg : DifferentiableOn ℂ g U)
    (hne : ∀ w : ℂ, min ρ ρ' ≤ ‖w‖ → ‖w‖ ≤ max ρ ρ' → g w ≠ 0) :
    Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ' -
        Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 ρ =
      zeroCount g ρ * Real.log (ρ' / ρ)
```

`Lemma2/Torus.lean` (torus means; `open MeasureTheory Interval`, `open scoped Real`):

```lean
noncomputable def torusParam (r₁ r₂ : ℝ) (θ : ℝ × ℝ) : ℂ × ℂ :=
  (circleMap 0 r₁ θ.1, circleMap 0 r₂ θ.2)

theorem continuous_torusParam (r₁ r₂ : ℝ) : Continuous (torusParam r₁ r₂)

theorem torusParam_mem_torus {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (θ : ℝ × ℝ) :
    torusParam r₁ r₂ θ ∈ torus r₁ r₂

theorem torusAverage_eq_intervalIntegral (u : ℂ × ℂ → ℝ) (r₁ r₂ : ℝ) :
    torusAverage u r₁ r₂ = (2 * π)⁻¹ * ∫ θ₁ in (0 : ℝ)..2 * π,
      (2 * π)⁻¹ * ∫ θ₂ in (0 : ℝ)..2 * π, u (torusParam r₁ r₂ (θ₁, θ₂))

theorem torusAverage_swap_of_integrableOn {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : IntegrableOn (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π))) :
    torusAverage u r₁ r₂ = torusAverage (fun z ↦ u z.swap) r₂ r₁

theorem torusAverage_swap_of_continuous_param {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : Continuous (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))) :
    torusAverage u r₁ r₂ = torusAverage (fun z ↦ u z.swap) r₂ r₁

theorem circleIntegrable_circleAverage_of_continuous {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : Continuous (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))) :
    CircleIntegrable (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ u (w₁, w₂)) 0 r₂) 0 r₁

theorem circleIntegrable_circleAverage_fst {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ}
    (hu : IntegrableOn (fun θ : ℝ × ℝ ↦ u (torusParam r₁ r₂ θ))
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π))) :
    CircleIntegrable (fun w₂ ↦ Real.circleAverage (fun w₁ ↦ u (w₁, w₂)) 0 r₁) 0 r₂

theorem continuous_log_norm_torusParam {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ < 1)
    (hne : ∀ z ∈ torus r₁ r₂, h z ≠ 0) :
    Continuous (fun θ : ℝ × ℝ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖)

theorem torusAverage_log_norm_sub_snd {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a b b' : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hb' : 0 ≤ b')
    (hb1' : b' < 1)
    (hne : ∀ z : ℂ × ℂ, ‖z.1‖ = a → min b b' ≤ ‖z.2‖ → ‖z.2‖ ≤ max b b' → h z ≠ 0) {N : ℕ}
    (hN : ∀ w₁ : ℂ, ‖w₁‖ = a → zeroCount (fun w ↦ h (w₁, w)) b = N) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a b' - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      N * Real.log (b' / b)

theorem torusAverage_log_norm_sub_fst {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a a' b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ha' : 0 ≤ a') (ha1' : a' < 1) (hb : 0 ≤ b)
    (hb1 : b < 1)
    (hne : ∀ z : ℂ × ℂ, min a a' ≤ ‖z.1‖ → ‖z.1‖ ≤ max a a' → ‖z.2‖ = b → h z ≠ 0) {M : ℕ}
    (hM : ∀ w₂ : ℂ, ‖w₂‖ = b → zeroCount (fun w ↦ h (w, w₂)) a' = M) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a' b - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      M * Real.log (a' / a)

theorem torusAverage_log_norm_step {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {a a' b b' : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (ha' : 0 ≤ a') (ha1' : a' < 1) (hb : 0 ≤ b)
    (hb1 : b < 1) (hb' : 0 ≤ b') (hb1' : b' < 1)
    (hne : ∀ z : ℂ × ℂ, min a a' ≤ ‖z.1‖ → ‖z.1‖ ≤ max a a' → min b b' ≤ ‖z.2‖ →
      ‖z.2‖ ≤ max b b' → h z ≠ 0) {M N : ℕ}
    (hN : ∀ w₁ : ℂ, ‖w₁‖ = a → zeroCount (fun w ↦ h (w₁, w)) b = N)
    (hM : ∀ w₂ : ℂ, ‖w₂‖ = b' → zeroCount (fun w ↦ h (w, w₂)) a' = M) :
    torusAverage (fun z ↦ Real.log ‖h z‖) a' b' - torusAverage (fun z ↦ Real.log ‖h z‖) a b =
      M * Real.log (a' / a) + N * Real.log (b' / b)

theorem exists_norm_eq_norm_sub_eq (w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w' : ℂ, ‖w'‖ = r ∧ ‖w - w'‖ = |‖w‖ - r|

theorem exists_radial_nhds {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {a b : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (hne : ∀ z ∈ torus a b, h z ≠ 0) :
    ∃ δ > 0, ∀ z : ℂ × ℂ, |‖z.1‖ - a| ≤ δ → |‖z.2‖ - b| ≤ δ → h z ≠ 0

theorem circleIntegrable_log_norm_slice {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {w₁ : ℂ} (hw₁ : ‖w₁‖ < 1) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    CircleIntegrable (fun w ↦ Real.log ‖h (w₁, w)‖) 0 r

theorem aestronglyMeasurable_circleAverage_log_norm {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂)
    (h₂' : r₂ < 1) :
    AEStronglyMeasurable
      (fun θ : ℝ ↦ Real.circleAverage (fun w₂ ↦ Real.log ‖h (circleMap 0 r₁ θ, w₂)‖) 0 r₂)
      (volume.restrict (Ι 0 (2 * π)))

theorem integrableOn_log_norm_torusParam {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁' : r₁ < 1) (h₂ : 0 ≤ r₂) (h₂' : r₂ < 1)
    (hint : CircleIntegrable
      (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ Real.log ‖h (w₁, w₂)‖) 0 r₂) 0 r₁) :
    IntegrableOn (fun θ : ℝ × ℝ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖)
      (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π))

theorem torusAverage_log_norm_le {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {r₁ r₂ a b : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁a : r₁ ≤ a) (hr₂b : r₂ ≤ b) (ha1 : a < 1)
    (hb1 : b < 1) (hne : ∀ z ∈ torus a b, h z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      max (torusAverage (fun z ↦ Real.log ‖h z‖) a b) 0
```

`Lemma2.lean` (besides the two main statements):

```lean
noncomputable def jensenDefect (h : ℂ × ℂ → ℂ) (η₁ η₂ : ℝ → ℝ) (M N : ℕ) (t : ℝ) : ℝ :=
  torusAverage (fun z ↦ Real.log ‖h z‖) (η₁ t) (η₂ t) - M * Real.log (η₁ t) -
    N * Real.log (η₂ t)

theorem count_eq_zero_of_eta_fst_eq_zero {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) {M : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h0 : η₁ s = 0) : M = 0

theorem count_eq_zero_of_eta_snd_eq_zero {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) {N : ℕ}
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (h0 : η₂ s = 0) : N = 0

theorem natCast_mul_log_div {M : ℕ} {x y : ℝ} (h : (x ≠ 0 ∧ y ≠ 0) ∨ M = 0) :
    (M : ℝ) * Real.log (x / y) = M * Real.log x - M * Real.log y

theorem eventually_jensenDefect_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ s' in 𝓝[Ico (0 : ℝ) 1] s, jensenDefect h η₁ η₂ M N s' = jensenDefect h η₁ η₂ M N s

theorem jensenDefect_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {M N : ℕ}
    (hM : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M)
    (hN : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
      zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    jensenDefect h η₁ η₂ M N t = jensenDefect h η₁ η₂ M N t₀

theorem exists_counts_on_tori {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ M N : ℕ,
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
        zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t),
        zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N

theorem exists_le_eta {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) {r : ℝ} (hr : r < 1) :
    ∃ t ∈ Ico (0 : ℝ) 1, r ≤ η₁ t ∧ r ≤ η₂ t
```

How they formalize the paper: `torusAverage_log_norm_sub_snd` is (4) (the term `B`), `torusAverage_log_norm_sub_fst`
is (5) (the term `A`), `torusAverage_log_norm_step` is (3)+(4)+(5) for one step `t_i → t_{i+1}` (with the closed
rectangle `S_i` as hypothesis `hne`), `exists_radial_nhds` replaces the existence of the partition, and
`jensenDefect_eq` is (6) in the form "`F(t) = I(t) − M log η₁(t) − N log η₂(t)` is constant", obtained by local
constancy + connectedness instead of a finite partition. `torusAverage_log_norm_le` is the paper's "by the
subharmonicity".

## 3. Detailed proof

Notation: `u := fun z ↦ Real.log ‖h z‖`; for radii `ρ`, `inner ρ w₁ := Real.circleAverage (fun w₂ ↦ u (w₁, w₂)) 0 ρ`
(mean in the second variable) and `inner' ρ w₂ := Real.circleAverage (fun w₁ ↦ u (w₁, w₂)) 0 ρ` (mean in the first
variable). By definition `torusAverage u r₁ r₂ = Real.circleAverage (inner r₂) 0 r₁` (`rfl`). For `t ∈ Ico 0 1`,
`hη.mapsTo_fst ht : η₁ t ∈ Ico 0 1` (so `0 ≤ η₁ t < 1`), same for `η₂`. For a real `r ≥ 0`,
`‖(r : ℂ)‖ = r` (`Complex.norm_of_nonneg`). `z ∈ torus a b ↔ ‖z.1‖ = a ∧ ‖z.2‖ = b` (`Iff.rfl`).
Slices: for `‖w₁‖ < 1`, `g := fun w ↦ h (w₁, w)` is `DifferentiableOn ℂ g (ball 0 1)`:
`hh.comp ((differentiableOn_const w₁).prodMk differentiableOn_id) hmaps` with `‖(w₁, w)‖ = max ‖w₁‖ ‖w‖ < 1`
(`DifferentiableOn.prodMk`, `Prod.norm_mk`); same for `fun w ↦ h (w, w₂)`.

### A. One-variable tools (`Lemma2/Jensen.lean`)

**A1 `zeroCount_of_nonpos`** (proved in `Basic.lean`). `ball 0 ρ = ∅` (`Metric.ball_eq_empty.mpr hρ`); `simp [zeroCount, this]`
(`finsum_mem_empty`).

**A2 `analyticOrderNatAt_eq_zero_of_ne_zero`** (proved in `Basic.lean`). `analyticOrderAt g a = 0` by `analyticOrderAt_eq_zero.mpr (Or.inr ha)`;
`analyticOrderNatAt g a = (analyticOrderAt g a).toNat` (`analyticOrderNatAt`, by `rfl`/`unfold`); `simp`.

**A3 `zeroCount_eq_of_forall_ne_zero_min_max`** (symmetric form of `Basic.lean`'s
`zeroCount_eq_of_forall_ne_zero`, which can also be used after `rcases le_total ρ ρ'`). `unfold zeroCount`; apply `finsum_mem_inter_support_eq'` (additive version
of `finprod_mem_inter_mulSupport_eq'`): it suffices that for `x` with `analyticOrderNatAt g x ≠ 0` (so `g x = 0` by
A2, contrapositive) `x ∈ ball 0 ρ ↔ x ∈ ball 0 ρ'`. Both directions by contradiction: if `‖x‖ < ρ` and
`ρ' ≤ ‖x‖` then `min ρ ρ' ≤ ‖x‖ ≤ max ρ ρ'` (`min_le_right`, `le_max_left`, linarith), so `g x ≠ 0` by `hne`;
symmetrically. (`mem_ball_zero_iff`.) No analyticity or finiteness is needed.

**A4 `circleAverage_log_norm_sub_of_nonneg`** (signed Jensen). Write `avg ρ := Real.circleAverage (fun w ↦ log ‖g w‖) 0 ρ`.
Cases (`rcases le_total ρ ρ'`, then `eq_or_lt_of_le` on the smaller radius):
1. `0 < ρ ≤ ρ'`: this is the contract `COC.circleAverage_log_norm_sub hρpos hle hU (by simpa [max_eq_right hle] using
   hρU) hg (by simpa [min_eq_left hle, max_eq_right hle] using hne)`.
2. `0 < ρ' < ρ`: the contract with `(ρ', ρ)` gives `avg ρ − avg ρ' = zeroCount g ρ' * log (ρ/ρ')`. By A3,
   `zeroCount g ρ' = zeroCount g ρ`. By `Real.log_inv` and `inv_div`, `log (ρ/ρ') = − log (ρ'/ρ)`. `linarith`.
3. smaller radius `= 0`: then `g` has no zeros on `closedBall 0 (max ρ ρ')` (from `hne`, since `min ρ ρ' = 0 ≤ ‖w‖`).
   Mean value property: `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero` (Mathlib, `JensenFormula.lean`) with
   `h₁g := (hg.analyticOnNhd hU).mono (closedBall_subset ...)` (`DifferentiableOn.analyticOnNhd`; `|R| = R`) gives
   `avg R = log ‖g 0‖` for `R ∈ {ρ, ρ'}`; also `avg 0 = log ‖g 0‖` (`Real.circleAverage_zero`). So the left side is `0`.
   Right side: if `ρ = 0`, `zeroCount g 0 = 0` (A1); if `ρ' = 0`, `ρ'/ρ = 0` and `Real.log_zero`. `simp`.

**A5 `circleAverage_log_norm_mono`** (stated in `OneVar/Jensen.lean`, M03; argument order
`hU hg hr hrr' hr'U`; subharmonicity, Lean conventions). Let `hA : AnalyticOnNhd ℂ g (closedBall 0 R)
:= (hg.analyticOnNhd hU).mono hRU`, so `g` is `MeromorphicOn` on `closedBall 0 |r|` and `closedBall 0 |R|`
(`AnalyticOnNhd.meromorphicOn`, `abs_of_pos`). `open MeromorphicOn`; write `D ρ := divisor g (closedBall 0 |ρ|)`.
1. Jensen (`MeromorphicOn.circleAverage_log_norm`, `hR : ρ ≠ 0`), for `ρ = r` and `ρ = R`:
   `avg ρ = ∑ᶠ u, D ρ u * log (ρ * ‖0 − u‖⁻¹) + D ρ 0 * log ρ + log ‖meromorphicTrailingCoeffAt g 0‖`.
   (This formula holds in all cases, including zeros on the circle and `g` vanishing near `0`; the last term does not
   depend on `ρ`.)
2. `D r 0 = D R 0 ≥ 0`: both equal the order of `g` at `0` (`MeromorphicOn.AnalyticOnNhd.divisor_apply`, `0` lies in both
   balls), nonnegative by `MeromorphicOn.AnalyticOnNhd.divisor_nonneg`; and `log r ≤ log R` (`Real.log_le_log`). So
   `D r 0 * log r ≤ D R 0 * log R` (`mul_le_mul_of_nonneg_left`).
3. Termwise, for every `u : ℂ`: `D r u * log (r * ‖u‖⁻¹) ≤ D R u * log (R * ‖u‖⁻¹)` (`‖0 − u‖ = ‖u‖`, `zero_sub`,
   `norm_neg`):
   * `u = 0`: both sides `0` (`norm_zero`, `inv_zero`, `mul_zero`, `Real.log_zero`);
   * `u ∈ closedBall 0 r`, `u ≠ 0`: `D r u = D R u ≥ 0` (as in 2) and `log (r/‖u‖) ≤ log (R/‖u‖)`
     (`Real.log_le_log`, positivity);
   * `u ∉ closedBall 0 r`: `D r u = 0` (`Function.locallyFinsuppWithin.apply_eq_zero_of_notMem`); if
     `u ∈ closedBall 0 R` then `D R u ≥ 0` and `R * ‖u‖⁻¹ ≥ 1` so `log ≥ 0` (`Real.log_nonneg`); else `D R u = 0`.
4. `finsum_le_finsum` (supports finite: contained in the supports of `D r`, `D R`, finite by
   `Function.locallyFinsuppWithin.finiteSupport _ (isCompact_closedBall _ _)`); add 2; `linarith`.
   (Model: the `calc` inside `AnalyticOnNhd.sum_divisor_le` in `Mathlib/Analysis/Complex/JensenFormula.lean`, and
   `Function.locallyFinsuppWithin.logCounting_mono`.)
   Tested proof in the Appendix (≈ 45 lines).
   *Alternative:* build `D' : Function.locallyFinsupp ℂ ℤ` from `D R` (finite support, extended by `0`), show
   `avg ρ = logCounting D' ρ + log ‖meromorphicTrailingCoeffAt g 0‖` for `0 < ρ ≤ R` and use
   `Function.locallyFinsuppWithin.logCounting_mono`.

Remark: A5 is false for `r = 0` when `g 0 = 0` (Lean value `log 0 = 0`), which is why `lemma2`'s constant is chosen
`≥ log ‖h 0‖` (C9).

### B. Torus means (`Lemma2/Torus.lean`)

**B1–B4.** (`torus_eq_prod`, `isCompact_torus` are in `Basic.lean`.) `continuous_torusParam`: `unfold torusParam; fun_prop` (or `(continuous_circleMap 0 r₁).comp
continuous_fst |>.prodMk ((continuous_circleMap 0 r₂).comp continuous_snd)`). `torusParam_mem_torus`:
`⟨by simp [torusParam, norm_circleMap_zero, abs_of_nonneg h₁], ...⟩`.

**B5 `torusAverage_eq_intervalIntegral`.** `simp only [torusAverage, Real.circleAverage_def, smul_eq_mul, torusParam]`
(definitional).

**B6 `torusAverage_swap_of_integrableOn`** (Fubini; the general `torusAverage_swap` planned for `Basic.lean` was not built, see
Implementation notes). Rewrite both sides with B5. On the right,
`u ((torusParam r₂ r₁ (θ₂, θ₁)).swap) = u (torusParam r₁ r₂ (θ₁, θ₂))` (`Prod.swap_prod_mk`, `rfl`). Pull the constants
out of the outer integrals (`intervalIntegral.integral_const_mul`), then
`MeasureTheory.intervalIntegral_intervalIntegral_swap` with `F θ₁ θ₂ := u (torusParam r₁ r₂ (θ₁, θ₂))`; its hypothesis
`IntegrableOn F.uncurry (uIoc 0 (2π) ×ˢ uIoc 0 (2π))` is `hu` after `uIoc_of_le (by positivity)` (`F.uncurry` is
definitionally `fun θ ↦ u (torusParam r₁ r₂ θ)`). Tested proof in the Appendix.

**B7 `torusAverage_swap_of_continuous_param`.** `hu.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)`
(`ContinuousOn.integrableOn_compact`), then `.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)`; apply B6.

**B8 `circleIntegrable_circleAverage_of_continuous`.** Unfold `CircleIntegrable` (`circleIntegrable_def`): we need
`IntervalIntegrable (fun θ₁ ↦ (2π)⁻¹ • ∫ θ₂ in 0..2π, u (torusParam r₁ r₂ (θ₁, θ₂))) volume 0 (2π)`; the function is
continuous by `(intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu 0 (2π)).const_smul _`, so
`Continuous.intervalIntegrable`. (Same pattern as Mathlib's `ContinuousOn.circleAverage`; the scalar must be
annotated, `.const_smul ((2 * π)⁻¹ : ℝ)`; tested proof in the Appendix.)

**B9 `circleIntegrable_circleAverage_fst`.** Turn `hu` into `Integrable F ((volume.restrict (Ioc 0 (2π))).prod
(volume.restrict (Ioc 0 (2π))))` (`IntegrableOn`, `Measure.volume_eq_prod`, `Measure.prod_restrict`).
`MeasureTheory.Integrable.integral_prod_right` gives integrability on `Ioc 0 (2π)` of
`θ₂ ↦ ∫ θ₁ in Ioc 0 (2π), F (θ₁, θ₂)`; convert to the interval integral (`intervalIntegral.integral_of_le`), multiply by
`(2π)⁻¹` (`Integrable.const_mul`) and conclude with `intervalIntegrable_iff_integrableOn_Ioc_of_le`.

**B10 `continuous_log_norm_torusParam`.** `hc : Continuous (fun θ ↦ h (torusParam r₁ r₂ θ)) :=
hh.continuousOn.comp_continuous (continuous_torusParam _ _) (fun θ ↦ torus_subset_ball h₁' h₂' (torusParam_mem_torus h₁ h₂ θ))`
(`ContinuousOn.comp_continuous`); then `hc.norm.log (fun θ ↦ norm_ne_zero_iff.mpr (hne _ (torusParam_mem_torus h₁ h₂ θ)))`
(`Continuous.log`).

**B11 `torusAverage_log_norm_sub_snd`** (term `B`, (4)).
1. For `w₁` with `‖w₁‖ = a`, apply A4 to `g := fun w ↦ h (w₁, w)`, `ρ := b`, `ρ' := b'`, `U := ball 0 1`
   (`closedBall 0 (max b b') ⊆ ball 0 1` since `max b b' < 1`, `closedBall_subset_ball`), `hne' w hw hw' := hne (w₁, w)
   hw₁ hw hw'`. With `hN w₁ hw₁`: `inner b' w₁ − inner b w₁ = N * log (b'/b)`.
2. Hence `Set.EqOn (inner b') (fun w₁ ↦ inner b w₁ + N * log (b'/b)) (sphere 0 |a|)` (`abs_of_nonneg ha`,
   `mem_sphere_zero_iff_norm`).
3. `hint : CircleIntegrable (inner b) 0 a` by B8 + B10 at `(a, b)` (the torus `T_a × T_b` is in the zero-free set:
   `‖z.2‖ = b` lies between `min b b'` and `max b b'`).
4. `torusAverage u a b' = Real.circleAverage (inner b') 0 a = Real.circleAverage (fun w₁ ↦ inner b w₁ + N log(b'/b)) 0 a`
   (`Real.circleAverage_congr_sphere`) `= torusAverage u a b + N log (b'/b)` (`Real.circleAverage_fun_add hint
   (circleIntegrable_const _ _ _)`, `Real.circleAverage_const`). `linarith`.
   (Radius `a = 0` needs no special case: `sphere 0 0 = {0}` and everything above holds.)

**B12 `torusAverage_log_norm_sub_fst`** (term `A`, (5)). Let `h' := fun z : ℂ × ℂ ↦ h z.swap`
(`differentiableOn_comp_swap_ball hh`, M05).
1. Fubini on the two tori: `torusAverage u a' b = torusAverage (fun z ↦ u z.swap) b a'` and the same with `a`
   (B7 + B10 at `(a', b)` and `(a, b)`, zero-free by `hne` since `min a a' ≤ a, a' ≤ max a a'`).
   `fun z ↦ u z.swap` is `fun z ↦ Real.log ‖h' z‖`.
2. Apply B11 to `h'` with outer radius `b` and inner radii `a → a'`: `hne'' z hz₁ hz₂ hz₃ := hne z.swap hz₂ hz₃ hz₁`.
   Count at the starting radius `a`: for `‖w₂‖ = b`, `zeroCount (fun w ↦ h' (w₂, w)) a` is definitionally
   `zeroCount (fun w ↦ h (w, w₂)) a`, which equals `zeroCount (fun w ↦ h (w, w₂)) a'` (A3 with `hne`) `= M` (`hM`).
3. Conclude.

**B13 `torusAverage_log_norm_step`** (one step of the staircase, (3)). Path `(a, b) → (a, b') → (a', b')` through the
corner torus `T_a × T_{b'}`:
`I(a', b') − I(a, b) = [I(a', b') − I(a, b')] + [I(a, b') − I(a, b)]`. The second bracket is B11 (outer radius `a`;
`hne` applies because `min a a' ≤ a ≤ max a a'`; count `N` from `hN`). The first bracket is B12 (second radius `b'`;
`hne` applies because `min b b' ≤ b' ≤ max b b'`; count `M` from `hM`, at the target radius `a'`). `linarith`.
This is where the paper's "just like before" is made precise (notebook L2-G3): the count at the corner radii comes
from the hypothesis on the torus at `t_{i+1}` plus the zero-free `S_i`, not from a neighbourhood version of Lemma 1.

**B14 `exists_norm_eq_norm_sub_eq`.** If `w = 0`: `w' := (r : ℂ)`, `‖0 − r‖ = r = |0 − r|`. Else
`w' := ((r / ‖w‖ : ℝ) : ℂ) * w`: `‖w'‖ = r / ‖w‖ * ‖w‖ = r` and `w − w' = ((1 − r/‖w‖ : ℝ) : ℂ) * w`, so
`‖w − w'‖ = |1 − r/‖w‖| * ‖w‖ = |‖w‖ − r|` (`norm_mul`, `Complex.norm_real`, `abs_mul`, `field_simp`).

**B15 `exists_radial_nhds`.**
1. `W := ball 0 1 ∩ h ⁻¹' {0}ᶜ` is open: `hh.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton`
   (`ContinuousOn.isOpen_inter_preimage`).
2. `torus a b ⊆ W` (`torus_subset_ball`, `hne`), compact (B4); `IsCompact.exists_thickening_subset_open` gives `δ' > 0`
   with `thickening δ' (torus a b) ⊆ W`. Take `δ := δ'/2`.
3. For `z` with `|‖z.1‖ − a| ≤ δ`, `|‖z.2‖ − b| ≤ δ`: B14 gives `z'₁`, `z'₂` on the circles with `‖z.i − z'_i‖ ≤ δ`; then
   `z' := (z'₁, z'₂) ∈ torus a b` and `dist z z' = max ‖z.1 − z'₁‖ ‖z.2 − z'₂‖ ≤ δ < δ'` (`Prod.dist_eq`, `dist_eq_norm`),
   so `z ∈ thickening δ' (torus a b)` (`Metric.mem_thickening_iff`), hence `z ∈ W` and `h z ≠ 0`.

**B16 `circleIntegrable_log_norm_slice`.** `g := fun w ↦ h (w₁, w)` is `AnalyticOnNhd ℂ g (ball 0 1)`
(`DifferentiableOn.analyticOnNhd`, `isOpen_ball`), so `MeromorphicOn g (sphere 0 |r|)` (`.mono`, `sphere ⊆ ball`;
`AnalyticOnNhd.meromorphicOn`); conclude with `MeromorphicOn.circleIntegrable_log_norm`. (Covers `g ≡ 0` too.)

**B17 `aestronglyMeasurable_circleAverage_log_norm`.** `F θ := Real.log ‖h (torusParam r₁ r₂ θ)‖` is measurable:
`Real.measurable_log.comp (hc.norm.measurable)` with `hc` as in B10 (only `torus ⊆ ball` is needed, not zero-freeness).
The function in question is `θ₁ ↦ (2π)⁻¹ • ∫ θ₂ in Ioc 0 (2π), F (θ₁, θ₂)` (`Real.circleAverage_def`,
`intervalIntegral.integral_of_le`); it is strongly measurable by
`MeasureTheory.StronglyMeasurable.integral_prod_right'` (applied to `F.stronglyMeasurable` via
`Measurable.stronglyMeasurable`, with `ν := volume.restrict (Ioc 0 (2π))`) and `.const_smul`; take
`.aestronglyMeasurable`.

**B18 `integrableOn_log_norm_torusParam`** (Tonelli). Let `F` as in B17, `μ := volume.restrict (Ioc 0 (2π))`.
1. Upper bound: `K` with `‖h z‖ ≤ K` on `torus r₁ r₂` (`(isCompact_torus r₁ r₂).exists_bound_of_continuousOn`); then
   `F θ ≤ K` for all `θ` (`Real.log_le_self (norm_nonneg _)`), so `‖F θ‖ ≤ 2 * |K| − F θ` (case on the sign of `F θ`).
2. Goal ⇔ `Integrable F (μ.prod μ)` (`IntegrableOn`, `Measure.volume_eq_prod`, `Measure.prod_restrict`). Use
   `MeasureTheory.integrable_prod_iff` (measurability from B17's `F`):
   * slices: for every `θ₁`, `Integrable (fun θ₂ ↦ F (θ₁, θ₂)) μ`: B16 at `w₁ := circleMap 0 r₁ θ₁`
     (`‖w₁‖ = r₁ < 1`), via `intervalIntegrable_iff_integrableOn_Ioc_of_le`;
   * `Integrable (fun θ₁ ↦ ∫ θ₂, ‖F (θ₁, θ₂)‖ ∂μ) μ`: `Integrable.mono'` with the bound
     `G θ₁ := 2 * |K| * (2 * π) − 2 * π * inner r₂ (circleMap 0 r₁ θ₁)`, integrable by `hint`
     (`intervalIntegrable_iff_integrableOn_Ioc_of_le`, constants integrable on a finite measure); measurability of the
     left function by `StronglyMeasurable.integral_prod_right'` on `‖F‖`; pointwise
     `‖∫ ‖F(θ₁,·)‖‖ = ∫ ‖F(θ₁,·)‖ ≤ ∫ (2|K| − F(θ₁,·)) = 2|K|·2π − ∫ F(θ₁,·) = G θ₁`
     (`integral_nonneg`, `integral_mono` with the slice integrability, `integral_sub`, `integral_const`,
     `Real.volume_Ioc`, and `∫ F(θ₁,·) ∂μ = 2π · inner r₂ (circleMap 0 r₁ θ₁)` from `Real.circleAverage_def`).
   Tested proof in the Appendix (≈ 50 lines).

**B19 `torusAverage_log_norm_le`** (monotonicity in each radius, also through zeros). Recall `r₂ ≤ b < 1`, `r₁ ≤ a < 1`.
1. If `¬ CircleIntegrable (inner r₂) 0 r₁`: the left side is `0` (`Real.circleAverage.integral_undef`) `≤ max _ 0`
   (`le_max_right`).
2. Otherwise (`hint₂`):
   1. pointwise, for `w₁ ∈ sphere 0 |r₁|`: `inner r₂ w₁ ≤ inner b w₁` by A5
      (`circleAverage_log_norm_mono isOpen_ball hg hr₂ hr₂b hsub` with `g := fun w ↦ h (w₁, w)`,
      `hsub : closedBall 0 b ⊆ ball 0 1`);
   2. for `w₁ ∈ sphere 0 |r₁|`: `inner b w₁ ≤ K` with `‖h‖ ≤ K` on `torus r₁ b`
      (`Real.circleAverage_mono_on_of_le_circle` with B16; `Real.log_le_self`);
   3. `CircleIntegrable (inner b) 0 r₁`: as `IntegrableOn` on `Ι 0 (2π)` (= `Ioc 0 (2π)`), by `Integrable.mono'` with
      bound `|inner r₂ (circleMap 0 r₁ θ)| + |K|` (integrable by `hint₂`), measurability B17, pointwise from 2.1–2.2
      (`circleMap_mem_sphere'`, `abs_le`);
   4. `torusAverage u r₁ r₂ ≤ torusAverage u r₁ b`: `Real.circleAverage_mono hint₂ (2.3) (2.1)`;
   5. `hF := integrableOn_log_norm_torusParam … (2.3)` (B18 at `(r₁, b)`); B6 (`torusAverage_swap_of_integrableOn`) gives
      `torusAverage u r₁ b = Real.circleAverage (inner' r₁) 0 b` and B9 gives `CircleIntegrable (inner' r₁) 0 b`;
   6. pointwise, for `w₂ ∈ sphere 0 |b|`: `inner' r₁ w₂ ≤ inner' a w₂` by A5 (`g := fun w ↦ h (w, w₂)`, `0 < r₁ ≤ a`);
   7. `CircleIntegrable (inner' a) 0 b`: B8 for `u ∘ swap` on `(b, a)`; continuity: the integrand is the function of
      B10 at `(a, b)` composed with `Prod.swap` (`continuous_swap`);
   8. `Real.circleAverage (inner' r₁) 0 b ≤ Real.circleAverage (inner' a) 0 b = torusAverage u a b`
      (`Real.circleAverage_mono`; the equality is B7 + B10 at `(a, b)`, read backwards);
   9. chain 2.4, 2.5, 2.8 and `le_max_left`.

### C. Lemma 2 (`Lemma2.lean`)

**C1 `count_eq_zero_of_eta_fst_eq_zero`.** `z := ((0 : ℂ), (η₂ s : ℂ)) ∈ torus (η₁ s) (η₂ s)` (`norm_zero`, `h0`,
`Complex.norm_of_nonneg (hη.mapsTo_snd hs).1`). `M = zeroCount _ (η₁ s) = zeroCount _ 0 = 0`
(`(hM s hs z hz).symm`, `h0`, A1). **C2** is symmetric (`z := ((η₁ s : ℂ), 0)`).

**C3 `natCast_mul_log_div`.** `rcases h with ⟨hx, hy⟩ | rfl`; `rw [Real.log_div hx hy]; ring`; `simp`.

**C4 `eventually_jensenDefect_eq`** (local constancy).
1. `a := η₁ s`, `b := η₂ s` (in `[0,1)`), `δ` from B15 with `hne := hE s hs`.
2. `filter_upwards [self_mem_nhdsWithin, (hη.continuousOn_fst s hs).eventually (Metric.ball_mem_nhds _ hδ),
   (hη.continuousOn_snd s hs).eventually (Metric.ball_mem_nhds _ hδ)] with s' hs' h1 h2` (`ContinuousWithinAt`
   is `Tendsto … (𝓝[Ico 0 1] s) (𝓝 (η₁ s))`; `Real.dist_eq` turns `h1` into `|η₁ s' − a| < δ`).
3. `a' := η₁ s'`, `b' := η₂ s'` (in `[0,1)` since `hs'`). Rectangle: for `z` with `min a a' ≤ ‖z.1‖ ≤ max a a'`,
   `|‖z.1‖ − a| ≤ |a' − a| < δ` (cases `le_total a a'`, `min_eq_left`/`max_eq_right`, `abs_le`, linarith); same for
   `z.2`; so `h z ≠ 0` by the property of `δ`.
4. Counts: `hN' w₁ hw := hN s hs (w₁, (b : ℂ)) ⟨hw, Complex.norm_of_nonneg hb⟩` (count `N` at `(a, b)`) and
   `hM' w₂ hw := hM s' hs' ((a' : ℂ), w₂) ⟨Complex.norm_of_nonneg ha', hw⟩` (count `M` at `(a', b')`).
5. B13: `I(s') − I(s) = M log (a'/a) + N log (b'/b)`.
6. `M log (a'/a) = M log a' − M log a` by C3, where the disjunction is: `a' ≠ 0 ∧ a ≠ 0`, or else `M = 0` by C1 (at `s`
   if `a = 0`, at `s'` if `a' = 0`). Same for `N` (C2).
7. `unfold jensenDefect; linarith`.

**C5 `jensenDefect_eq`.** `isPreconnected_Ico.induction₂ (fun x y ↦ jensenDefect h η₁ η₂ M N x = jensenDefect h η₁ η₂ M N y)
(fun x hx ↦ (C4 hx).mono fun y hy ↦ hy.symm) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) ht ht₀`
(`IsPreconnected.induction₂`, `Mathlib/Topology/Connected/Clopen.lean`). This is (6), for `t` on either side of
`t₀` and without positivity.

**C6 `lemma2_jensen`.** From C5: `I(t) − I(t₀) = M (log η₁ t − log η₁ t₀) + N (log η₂ t − log η₂ t₀)` (unfold
`jensenDefect`, `linarith`); rewrite with C3. As in C4 step 6, the
disjunction is `η₁ t ≠ 0 ∧ η₁ t₀ ≠ 0` or else `M = 0` by C1 (applied at `t` if `η₁ t = 0`, at `t₀` if
`η₁ t₀ = 0`). Same for `N` with C2.

**C7 `exists_counts_on_tori`.** `obtain ⟨M, N, hMN⟩ := lemma1 hh hη hE`; for `t`, `z ∈ torus …`:
`obtain ⟨U, -, hTU, -, hU⟩ := hMN t ht; exact (hU z (hTU hz)).1` (resp. `.2`).

**C8 `exists_le_eta`.** `((hη.tendsto_fst.eventually (lt_mem_nhds hr)).and ((hη.tendsto_snd.eventually (lt_mem_nhds
hr)).and (Ioo_mem_nhdsLT zero_lt_one))).exists` (the filter `𝓝[<] (1 : ℝ)` is `NeBot`); `Ioo_subset_Ico_self`,
`le_of_lt`.

**C9 `lemma2`.** `obtain ⟨M, N, hM, hN⟩ := C7`. Let `C₀ := jensenDefect h η₁ η₂ M N 0` and
`C := max (max C₀ 0) (Real.log ‖h 0‖)`.
1. For `t ∈ Ico 0 1`: `I(t) = jensenDefect … t + M log η₁ t + N log η₂ t` (unfold), `jensenDefect … t = C₀` (C5 with
   `t₀ := 0`, `left_mem_Ico.mpr zero_lt_one`), and `M log η₁ t ≤ 0` (`mul_nonpos_of_nonneg_of_nonpos`,
   `Nat.cast_nonneg`, `Real.log_nonpos` with `0 ≤ η₁ t ≤ 1`), same for `N`. So `I(t) ≤ C₀ ≤ C`.
2. For `r ∈ Ico 0 1`: if `r = 0`, `torusAverage u 0 0 = Real.log ‖h 0‖` (`torusAverage`, `Real.circleAverage_zero`
   twice, `Prod.mk_zero_zero`) `≤ C`. If `0 < r`: C8 gives `t` with `r ≤ η₁ t`, `r ≤ η₂ t`; B19 with `r₁ = r₂ = r`,
   `a := η₁ t`, `b := η₂ t`, `hne := hE t ht`: `torusAverage u r r ≤ max (I t) 0 ≤ max C₀ 0 ≤ C` (by 1,
   `max_le_max`, `le_max_left`).

## 4. Lean proof plan

| File | Content | Lines (est.) |
|---|---|---|
| `Lemma2/Jensen.lean` | A3 (20), A4 (50) (A1, A2 in `Basic.lean`; A5 in `OneVar/Jensen.lean`, ≈ 45) | ≈ 70 |
| `Lemma2/Torus.lean` | B1–B10 (120), B11–B13 (95), B14–B15 (55), B16–B19 (170) | ≈ 440 |
| `Lemma2.lean` | C1–C3 (25), C4 (60), C5 (10), C6 (15), C7–C8 (20), C9 (35) | ≈ 165 |

Total ≈ 680 lines (+ 45 for A5 in M03). Import chain: `Basic`, `OneVar`, `OneVar/Jensen` → `Lemma2/Jensen`; `Lemma2/Torus` imports `Lemma1` (for
`torus_subset_ball`, `differentiableOn_comp_swap`) and `Lemma2/Jensen`; `Lemma2` imports `Lemma1` and `Lemma2/Torus`.

Contract dependencies: `COC.circleAverage_log_norm_sub` (A4). Mathlib's Jensen formula
(`MeromorphicOn.circleAverage_log_norm`, `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero`) for A4/A5.

Risky steps (in decreasing order). A1–A3, A5, B5, B6, B8, B10, B16, B18, C3, C5, C8 have been compiled against the
scaffold (Appendix), which removes most of the risk of A5 and B18. (A1, A2 are already proved in `Basic.lean`; A5 is
the statement of `OneVar/Jensen.lean`, whose author can use the Appendix proof.)
1. **B19** (the chain of nine small steps; interval integrability on `Ι 0 (2π)` vs. `CircleIntegrable`; the
   definitional identification of `fun z ↦ u z.swap` slices). Only needed for the second conclusion of `lemma2`
   (`T_r × T_r`), which is not used downstream. Budget ≈ 70 lines.
2. **B11/B12** (the `EqOn` on the sphere and `Real.circleAverage_fun_add`; the swap bookkeeping in B12).
3. **C4** (filters and the `min`/`max` arithmetic of the rectangle).
4. **B17** (measurability of the parametric integral; same pattern as in B18's `hFm.norm.integral_prod_right'`).

## 5. Notebook items

* **L2-D1 (D, p. 332, TeX 371–383).** The paper derives the Blaschke condition `∫_{D²} δ|θ| < ∞` from
  `sup_{r<1} ∫_{T_r×T_r} log|f| dσ < ∞` "by [Ch1]". `lemma2` stops at the torus-mean bounds, which is what the divisor
  form of Theorem 1′ (c) needs; the Blaschke condition is `lemma2_blaschke`, proved by another route (§6).
* **L2-D2 (D, p. 332, TeX 361–370).** Lemma 2 assumes the conclusion of Lemma 1 and "the support of `θ` does not
  intersect `ϑ_t`"; the proof really uses the hypothesis of Theorem 1 (the tori avoid `Supp θ`) to build the `S_i`. The
  formal `lemma2` assumes Theorem 1's hypotheses; `lemma2_jensen` assumes the counts on the tori only.
* **L2-E2 (E, normalisation; p. 332, eq. (2), TeX 386–388)** = `SOURCE_DIFFERENCES` N5: with the normalised `dσ`, the right side of (2)
  needs a factor `1/(2π)`; combined with the bare `∫θ_jj` of (4)–(5) (N4) the constants are only correct up to
  normalisation. Immaterial; the formalization uses Jensen on annuli with zero counts (`circleAverage_log_norm_sub`),
  where no normalisation enters.
* **L2-S1 (S, p. 332, TeX 390–391).** "take `t` big enough, such that `0 < t₀ < t < 1` and `η_j(t) > η_j(t₀)`" is
  unnecessary: (6) holds for all `t, t₀ ∈ [0,1)`, in either order (the `min`/`max` in `S_i` already handle
  non-monotone `η`). Formal: `jensenDefect_eq`.
* **L2-G1 (G, p. 332, TeX 393–399).** The existence of a partition with `S_i ∩ Supp θ = ∅` is asserted without proof; it
  needs a uniform radial neighbourhood (compactness of `⋃_{s∈[t₀,t]} T_s`) and the uniform continuity of `η` on
  `[t₀, t]`. The formalization avoids the partition: `F(t) = I(t) − M log η₁(t) − N log η₂(t)` is locally constant
  (one torus compact, `exists_radial_nhds`, continuity of `η` at one point) and `[0,1)` is preconnected
  (`IsPreconnected.induction₂`).
* **L2-G2 (G, pp. 332–333, TeX 421–448, 462–468).** Degenerate radii: Theorem 1 allows `η_j(t) = 0`; then
  `∫_{η_j(t_i)} ds/s` and `log η_j(t₀)` are infinite. In that case the corresponding count is `0` (Lemma 1, empty disc;
  formal `count_eq_zero_of_eta_fst_eq_zero`) and the term is `0`. The formal staircase allows radius `0` (signed Jensen
  `circleAverage_log_norm_sub_of_nonneg`, mean value property) and Lean's `Real.log 0 = 0`; positivity is needed only
  to state (6) with `log(η(t)/η(t₀))` (and even there it is not needed with `log 0 = 0`).
* **L2-G3 (G, p. 333, TeX 439–448), "Just like before".** For `A` one needs, for `|ξ₂| = η₂(t_{i+1})`, that
  `∫_{D_s} θ₁₁(·, ξ₂) = M` for `s` between `η₁(t_i)` and `η₁(t_{i+1})`. Constancy in `s` follows from `S_i ∩ Supp θ = ∅`;
  the value `M` must be taken from the hypothesis at `t_{i+1}` (the circle `|ξ₁| = η₁(t_{i+1})`, `|ξ₂| = η₂(t_{i+1})`
  lies on `T_{t_{i+1}}`). Copying the computation of `B` literally (hypothesis at `t_i`) would need the corner torus
  `T_{η₁(t_i)} × T_{η₂(t_{i+1})}` inside `ϑ_{t_i}`, which is not given. No neighbourhood version of Lemma 1 is needed
  (contrary to the guess in README §3.2). Formal: `torusAverage_log_norm_sub_fst` takes the count at the target radius.
* **L2-T1 (T, p. 333, TeX 428)** = `SOURCE_DIFFERENCES` E9: `|ξ₁| = |η₁(t_i)|` should be `|ξ₁| = η₁(t_i)`.
* **L2-E1 (E, p. 333, TeX 474–478)** = `SOURCE_DIFFERENCES` N7: the last display
  `≤ C(η₁(t₀), η₂(t₀)) (M + N + ∫_{T_{η₁(t₀)}×T_{η₂(t₀)}} log|f|)` is sloppy (it needs `C ≥ 1` and a nonnegative
  integral). What (6) gives is the additive bound `M log(1/η₁(t₀)) + N log(1/η₂(t₀)) + ∫_{T_{η₁(t₀)}×T_{η₂(t₀)}} log|f|`.
  Formal: `C₀ = I(0) − M log η₁(0) − N log η₂(0)` (no choice of `t₀`).
* **L2-G4 (G, p. 333, TeX 471–475), "by the subharmonicity".** The inequality
  `∫_{T_{η(t)}×T_{η(t)}} log|f| ≤ ∫_{T_{η₁(t)}×T_{η₂(t)}} log|f|` is the monotonicity of torus means in each radius:
  Fubini (requires `log|f| ∈ L¹` on tori, which may meet `Supp θ`) plus the one-variable sub-mean value property between
  two circles. Moreover the paper bounds only `∫_{T_{η(t)}²}`; for `sup_{r<1}` one needs, for each `r`, a `t` with
  `η(t) ≥ r` (exists since `η_i → 1`) and monotonicity from `T_r × T_r` up to `T_{η₁(t)} × T_{η₂(t)}`. Formal:
  `torusAverage_log_norm_le` (with the Tonelli lemma `integrableOn_log_norm_torusParam` for tori through zeros) and
  `exists_le_eta`. With Lean's conventions the constant must also be `≥ 0` (non-integrable inner means give `0`) and
  `≥ log ‖h 0‖` (the torus `T_0 × T_0 = {0}`; A5 fails at radius `0` if `h(0) = 0`).
* **L2-S2 (S).** The bound on `I(t)` needs no `t₀` with positive radii: `I(t) = F(0) + M log η₁(t) + N log η₂(t) ≤ F(0)`.

## Appendix: proof snippets compiled against the scaffold (2026-11-25)

These proofs were checked with `lake env lean` against the scaffold (other helpers still `sorry`). They can be pasted
in place of the corresponding `sorry` (replace `push_neg` by `push Not` if the deprecation warning matters).

A3, C3 (A1, A2 are proved in `Basic.lean`):

```lean
-- zeroCount_eq_of_forall_ne_zero_min_max
  unfold zeroCount
  apply finsum_mem_inter_support_eq'
  intro x hx
  have hgx : g x = 0 := by
    by_contra h
    exact hx (analyticOrderNatAt_eq_zero_of_ne_zero h)
  simp only [mem_ball_zero_iff]
  constructor
  · intro h1; by_contra h2; push Not at h2
    exact hne x (by simp [min_le_iff]; right; exact h2) (by simp [le_max_iff]; left; exact h1.le) hgx
  · intro h1; by_contra h2; push Not at h2
    exact hne x (by simp [min_le_iff]; left; exact h2) (by simp [le_max_iff]; right; exact h1.le) hgx
-- natCast_mul_log_div
  rcases h with ⟨hx, hy⟩ | rfl
  · rw [Real.log_div hx hy]; ring
  · simp
```

A5 `circleAverage_log_norm_mono` (proves the statement of `OneVar/Jensen.lean`; there the names are `r'`, `hrr'`,
`hr'U` for `R`, `hrR`, `hRU` below: start with `rename_i` or substitute):

```lean
  have hR : 0 < R := hr.trans_le hrR
  have hA : AnalyticOnNhd ℂ g (closedBall 0 R) := (hg.analyticOnNhd hU).mono hRU
  have hsub : closedBall (0 : ℂ) |r| ⊆ closedBall 0 |R| := by
    rw [abs_of_pos hr, abs_of_pos hR]; exact closedBall_subset_closedBall hrR
  have hAR : AnalyticOnNhd ℂ g (closedBall 0 |R|) := by rwa [abs_of_pos hR]
  have hAr : AnalyticOnNhd ℂ g (closedBall 0 |r|) := hAR.mono hsub
  rw [hAr.meromorphicOn.circleAverage_log_norm hr.ne',
    hAR.meromorphicOn.circleAverage_log_norm hR.ne']
  set Dr := MeromorphicOn.divisor g (closedBall 0 |r|)
  set DR := MeromorphicOn.divisor g (closedBall 0 |R|)
  have hDR0 : 0 ≤ DR := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAR
  have heq : ∀ u ∈ closedBall (0 : ℂ) |r|, Dr u = DR u := fun u hu ↦ by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAr hu,
      MeromorphicOn.AnalyticOnNhd.divisor_apply hAR (hsub hu)]
  have h0 : Dr 0 = DR 0 := heq 0 (by simp)
  have hsum : ∑ᶠ u, (Dr u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) ≤
      ∑ᶠ u, (DR u : ℝ) * Real.log (R * ‖0 - u‖⁻¹) := by
    apply finsum_le_finsum
    · exact (Dr.finiteSupport (isCompact_closedBall _ _)).subset (fun u hu ↦ by
        simp only [Function.mem_support] at hu ⊢; intro h; apply hu; simp [h])
    · exact (DR.finiteSupport (isCompact_closedBall _ _)).subset (fun u hu ↦ by
        simp only [Function.mem_support] at hu ⊢; intro h; apply hu; simp [h])
    · intro u
      by_cases hu0 : u = 0
      · simp [hu0]
      have hu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      simp only [zero_sub, norm_neg]
      by_cases hur : u ∈ closedBall (0 : ℂ) |r|
      · rw [heq u hur]
        apply mul_le_mul_of_nonneg_left _ (Int.cast_nonneg (hDR0 u))
        apply Real.log_le_log (by positivity)
        gcongr
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hur]
        simp only [Int.cast_zero, zero_mul]
        by_cases huR : u ∈ closedBall (0 : ℂ) |R|
        · apply mul_nonneg (Int.cast_nonneg (hDR0 u))
          apply Real.log_nonneg
          rw [mem_closedBall_zero_iff, abs_of_pos hR] at huR
          rw [le_mul_inv_iff₀ hu]; simpa using huR
        · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huR]
  have hlog : (Dr 0 : ℝ) * Real.log r ≤ DR 0 * Real.log R := by
    rw [h0]; exact mul_le_mul_of_nonneg_left (Real.log_le_log hr hrR) (Int.cast_nonneg (hDR0 0))
  linarith
```

B5, B6 (Fubini; do **not** use `congr 1` on the unfolded integrals — it times out):

```lean
-- torusAverage_eq_intervalIntegral
  simp only [torusAverage, Real.circleAverage_def, smul_eq_mul, torusParam]
-- torusAverage_swap_of_integrableOn
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have key := intervalIntegral_intervalIntegral_swap
    (F := fun θ₁ θ₂ ↦ u (circleMap 0 r₁ θ₁, circleMap 0 r₂ θ₂)) (a := 0) (b := 2 * π) (c := 0)
    (d := 2 * π) (by simpa [uIoc_of_le h2π, torusParam, Function.uncurry_def] using hu)
  simp only [torusAverage, Real.circleAverage_def, smul_eq_mul, Prod.swap_prod_mk,
    intervalIntegral.integral_const_mul]
  rw [key]
```

B8, B10, B16:

```lean
-- circleIntegrable_circleAverage_of_continuous
  rw [circleIntegrable_def]
  apply Continuous.intervalIntegrable
  simp only [Real.circleAverage_def]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun θ₁ θ₂ ↦ u (torusParam r₁ r₂ (θ₁, θ₂))) hu 0 (2 * π)).const_smul ((2 * π)⁻¹ : ℝ)
-- continuous_log_norm_torusParam
  have hc : Continuous (fun θ ↦ h (torusParam r₁ r₂ θ)) :=
    hh.continuousOn.comp_continuous (continuous_torusParam _ _)
      (fun θ ↦ torus_subset_ball h₁' h₂' (torusParam_mem_torus h₁ h₂ θ))
  exact hc.norm.log (fun θ ↦ norm_ne_zero_iff.mpr (hne _ (torusParam_mem_torus h₁ h₂ θ)))
-- circleIntegrable_log_norm_slice
  have hg : DifferentiableOn ℂ (fun w ↦ h (w₁, w)) (ball 0 1) :=
    hh.comp ((differentiableOn_const w₁).prodMk differentiableOn_id) (fun w hw ↦ by
      simp only [mem_ball_zero_iff, Prod.norm_mk] at hw ⊢; exact max_lt hw₁ hw)
  have hA := hg.analyticOnNhd isOpen_ball
  apply MeromorphicOn.circleIntegrable_log_norm
  exact (hA.mono (fun w hw ↦ by
    simp only [mem_sphere_zero_iff_norm, abs_of_nonneg hr] at hw
    simpa [hw] using hr1)).meromorphicOn
```

B18 `integrableOn_log_norm_torusParam` (Tonelli):

```lean
  set F : ℝ × ℝ → ℝ := fun θ ↦ Real.log ‖h (torusParam r₁ r₂ θ)‖ with hFdef
  set μ := volume.restrict (Ioc (0 : ℝ) (2 * π)) with hμ
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hc : Continuous (fun θ ↦ h (torusParam r₁ r₂ θ)) :=
    hh.continuousOn.comp_continuous (continuous_torusParam _ _)
      (fun θ ↦ torus_subset_ball h₁' h₂' (torusParam_mem_torus h₁ h₂ θ))
  have hFm : StronglyMeasurable F :=
    (Real.measurable_log.comp hc.norm.measurable).stronglyMeasurable
  obtain ⟨K, hK⟩ := (isCompact_torus r₁ r₂).exists_bound_of_continuousOn
    (hh.continuousOn.mono (torus_subset_ball h₁' h₂'))
  have hFK : ∀ θ, F θ ≤ K := fun θ ↦
    (Real.log_le_self (norm_nonneg _)).trans (hK _ (torusParam_mem_torus h₁ h₂ θ))
  have hnorm : ∀ θ, ‖F θ‖ ≤ 2 * |K| - F θ := fun θ ↦ by
    have := hFK θ; rw [Real.norm_eq_abs]
    cases abs_cases (F θ) <;> cases abs_cases K <;> linarith
  have hvol : volume.restrict (Ioc (0 : ℝ) (2 * π) ×ˢ Ioc 0 (2 * π)) = μ.prod μ := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [IntegrableOn, hvol, integrable_prod_iff hFm.aestronglyMeasurable]
  have hslice : ∀ θ₁, Integrable (fun θ₂ ↦ F (θ₁, θ₂)) μ := fun θ₁ ↦ by
    have := circleIntegrable_log_norm_slice hh (w₁ := circleMap 0 r₁ θ₁)
      (by simp [abs_of_nonneg h₁, h₁']) h₂ h₂'
    rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le h2π] at this
    exact this
  refine ⟨Eventually.of_forall hslice, ?_⟩
  have hout : Integrable (fun θ₁ ↦ ∫ θ₂, F (θ₁, θ₂) ∂μ) μ := by
    have := hint
    rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le h2π] at this
    have heq : ∀ θ₁, ∫ θ₂, F (θ₁, θ₂) ∂μ = (2 * π) *
        Real.circleAverage (fun w₂ ↦ Real.log ‖h (circleMap 0 r₁ θ₁, w₂)‖) 0 r₂ := by
      intro θ₁
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
      rfl
    simp_rw [heq]; exact this.const_mul _
  refine Integrable.mono' ((integrable_const (2 * |K| * (2 * π))).sub hout)
    (hFm.norm.integral_prod_right').aestronglyMeasurable (Eventually.of_forall fun θ₁ ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ θ₂, ‖F (θ₁, θ₂)‖ ∂μ ≤ ∫ θ₂, (2 * |K| - F (θ₁, θ₂)) ∂μ :=
        integral_mono (hslice θ₁).norm ((integrable_const _).sub (hslice θ₁)) (fun θ₂ ↦ hnorm _)
    _ = 2 * |K| * (2 * π) - ∫ θ₂, F (θ₁, θ₂) ∂μ := by
        rw [integral_sub (integrable_const _) (hslice θ₁), integral_const]
        simp [μ, h2π]; ring
```

C5, C8:

```lean
-- jensenDefect_eq (with hF := fun s hs ↦ eventually_jensenDefect_eq hh hη hE hM hN hs)
  isPreconnected_Ico.induction₂ (fun x y ↦ jensenDefect h η₁ η₂ M N x = jensenDefect h η₁ η₂ M N y)
    (fun x hx ↦ (hF x hx).mono fun _ hy ↦ hy.symm) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
    (fun _ _ _ _ h ↦ h.symm) ht ht₀
-- exists_le_eta
  obtain ⟨t, h1, h2, h3⟩ := ((hη.tendsto_fst.eventually (lt_mem_nhds hr)).and
    ((hη.tendsto_snd.eventually (lt_mem_nhds hr)).and (Ioo_mem_nhdsLT zero_lt_one))).exists
  exact ⟨t, Ioo_subset_Ico_self h3, h1.le, h2.le⟩
```

## Implementation notes

Proofs are the referee's compiled ones (`scratch/rv3/`), with these deviations:
* `torusAverage_swap_of_continuous` (B7) was renamed `torusAverage_swap_of_continuous_param` and kept as a helper in
  `Lemma2/Torus.lean` (proved from `torusAverage_swap_of_integrableOn`); there is no `Basic.torusAverage_swap`
  (the general swap lemma and `OneVar/TorusMean.lean` of M00 §4 were not built).
* B11, B12, B19: the explicit-`u`, separate-`have` forms of the rv3 glue are used (the literal transcription times
  out); C6 is the no-positivity version of the referee's review of M05–M06.
* Flexible `simp` in A2 replaced by `min_le_iff.2`/`le_max_iff.2`; two unused `set ... with` names removed.

## 6. The Blaschke condition (`Blaschke/`, `lemma2_blaschke`)

The code comes from the formalization of the thesis (`VENDORED.md`). Hypotheses: those of Theorem 1, a current `θ` with
`i∂∂̄ log|h| = θ` (`ZB.IsSolution`) and its slices `κ₁, κ₂` (`ZB.IsSlicing`). Conclusion: `∫ (1 - |ζ_j|) θ_jj < ∞`,
`j = 1, 2`, and `∫ δ (θ₁₁ + θ₂₂) < ∞` (`Currents.blaschkeMass`).

By Lelong–Poincaré (`ZB.ae_slice_eq`), `κ₂ w = (π/2) Σ ord_a h(w, ·) δ_a` for almost every `w`. It is enough to treat one
variable; the other one follows by exchanging the variables.

1. **Jensen between two radii** (`Jensen.lean`): for `0 < b ≤ r < 1` and a slice `g = h(w, ·)`,
   `∫ log(r / max(|ζ|, b)) κ₂ w = (π/2) (M_r g - M_b g)`, where `M_ρ` is the mean of `log|g|` on the circle of radius `ρ`.
2. **Deficit** (`Deficit.lean`): take `S ≥ log|h|` on a compact polydisc and write `D(t, ρ)` for the integral of
   `S - log|h|` over `T_t × T_ρ`. On a torus without zeros `D` is given by the torus mean; monotonicity of circle means in
   the other variable gives `D(t, r) ≥ 4π² (S - C)` for `t ≤ R` if the mean on `T_R × T_r` is at most `C`; an upper bound of
   `D(t, b)` comes from a fixed torus `T_a × T_b` of the curve, on which the slices have `M` zeros.
3. **Integration** (`Slices.lean`): integrate 1 in `w` over `|w| < R` in polar coordinates. The terms with `S` cancel and
   `∫_{|w|<R} ∫ log(r / max(|ζ|, b)) κ₂ w ≤ (π/2) (π (C - I_{ab}) + 2π M)`, uniformly in `R` and `r`, where `I_{ab}` is
   the mean on `T_a × T_b`.
4. **Limit** (`Main.lean`): take `(R, r) = (η₁(τ_n), η₂(τ_n)) → (1, 1)`, with `C` from `lemma2`; Fatou gives
   `∫_D ∫ log(1 / max(|ζ|, b)) κ₂ w < ∞`, and `log(1 / max(x, b)) ≥ min(1, log(1/b)) (1 - x)`.

