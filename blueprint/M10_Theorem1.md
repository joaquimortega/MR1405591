# M10 — Theorem 1 and Remark 1 (Rudin; Zarantonello–Chee for `n = 2`)

**Paper.** Rudin's and Zarantonello's theorems, Chee's answer: p. 327, TeX 108–133. Theorem 1: p. 328, TeX 161–173.
Remark 1: p. 328, TeX 176–180. "Using Lemma 1 and 2, Theorem 1 is a special case of the following theorem": p. 334,
TeX 482–483. Lemma 1: p. 331; Lemma 2: pp. 332–333. Quotations checked against the renders of PDF pages 1, 2, 8.

**Lean.** `CharpentierOrtegaCerda/Theorem1.lean` (≈ 175 lines when proved, see the Appendix). Helpers live in the
namespace `COC.Theorem1`; the results `COC.theorem1`, `COC.theorem1_of_corner`, `COC.chee` are in `COC`.

**Depends on.** M05 `lemma1`; M06 `lemma2` (first half of its conclusion only); M09 `theorem1'`. Defs: `IsRadiusCurve`,
`AvoidsTori`, `corner`, `torus`, `IsBoundedHolomorphicOn`, `SameDivisorOn`.

**Used by.** The comparator (main results `theorem1`, `chee`); M11 (`theorem3_core` applies `theorem1`).

---

## 1. The paper's statements

**Rudin** (p. 327, TeX 108–118): if an analytic set `E ⊂ Dⁿ` does not meet a neighbourhood of `Tⁿ`, then `E` is the
zero set (counting multiplicity) of a bounded holomorphic function.

**Zarantonello's condition** (p. 327, TeX 120–128; render of PDF p. 1): there are `r ∈ (0,1)` and a continuous
`η : [r, 1) → [r, 1)` such that for all `z ∈ E ∩ {z ∈ Dⁿ / |z_i| ≥ r, 1 ≤ i ≤ n}`
`|z_n| ≤ η((|z₁| + ⋯ + |z_{n-1}|)/(n - 1))`. Zarantonello: then `E` is the zero set of a Nevanlinna function; Chee
(1976): of a bounded one.

**Theorem 1** (p. 328, TeX 161–173). *Let `E` be an analytic subset of `D²` with multiplicities, i.e. a divisor in
`D²`. Suppose that there exist two continuous functions `η₁, η₂ : [0,1) → [0,1)`, `lim_{t→1} η_i(t) = 1` such that
`Supp E ∩ {(z₁, z₂) ∈ D² / |z₁| = η₁(t), |z₂| = η₂(t), t ∈ [0,1)} = ∅`; then `E` is the divisor associated to a
bounded holomorphic function in `D²`.*

**Remark 1** (p. 328, TeX 178–180). *Observe that any Rudin variety satisfies the hypothesis of Theorem 1 and also the
varieties considered by Zarantonello and Chee.*

**Proof of Theorem 1 in the paper** (p. 334, TeX 482–483): "Using Lemma 1 and 2, Theorem 1 is a special case of the
following theorem" (Theorem 1′).

---

## 2. Formal statements (verbatim from the scaffold)

```lean
namespace COC

namespace Theorem1

/-- A sequence of parameters `t_n ∈ [0, 1)`, `t_n → 1⁻`, with `η₁(t_n) > 0` and `η₂(t_n) > 0`. -/
theorem exists_seq_radii {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ico (0 : ℝ) 1 ∧ 0 < η₁ (t n) ∧ 0 < η₂ (t n)) ∧
      Tendsto t atTop (𝓝[<] 1) := by
  sorry

/-- The radii of Remark 1 for Rudin varieties: `t ↦ (1 + r')/2 + (1 - r') t / 2`,
`r' = max r 0`; it maps `[0, 1)` onto `[(1 + r')/2, 1)`. -/
noncomputable def rudinRadius (r t : ℝ) : ℝ :=
  (1 + max r 0) / 2 + (1 - max r 0) * t / 2

theorem isRadiusCurve_rudinRadius {r : ℝ} (hr : r < 1) :
    IsRadiusCurve (rudinRadius r) (rudinRadius r) := by
  sorry

theorem avoidsTori_rudinRadius {h : ℂ × ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) : AvoidsTori h (rudinRadius r) (rudinRadius r) := by
  sorry

/-- The first radius of Remark 1 for Zarantonello–Chee varieties: `t ↦ r + (1 - r) t`; it maps
`[0, 1)` onto `[r, 1)`. -/
def cheeRadius₁ (r t : ℝ) : ℝ :=
  r + (1 - r) * t

/-- The second radius of Remark 1 for Zarantonello–Chee varieties:
`t ↦ max (t, (1 + η(r + (1 - r) t))/2)`.  The term `(1 + η)/2` lies strictly between the bound
`η(|z₁|)` of Zarantonello's condition and `1`; the `max` with `t` forces the limit `1`. -/
noncomputable def cheeRadius₂ (r : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  max t ((1 + η (cheeRadius₁ r t)) / 2)

theorem isRadiusCurve_cheeRadius {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {η : ℝ → ℝ}
    (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1)) :
    IsRadiusCurve (cheeRadius₁ r) (cheeRadius₂ r η) := by
  sorry

theorem avoidsTori_cheeRadius {h : ℂ × ℂ → ℂ} {r : ℝ} (hr : r < 1) {η : ℝ → ℝ}
    (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    AvoidsTori h (cheeRadius₁ r) (cheeRadius₂ r η) := by
  sorry

end Theorem1

/-- **Theorem 1** (p. 328).  If the support of the divisor of `h` does not meet the tori
`T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`, then it is the divisor of a bounded holomorphic function. -/
theorem theorem1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

/-- **Rudin's theorem in the bidisc** (Remark 1 after Theorem 1, p. 328; [Ru1]), as a corollary of
Theorem 1: if `h` has no zeros on a corner `{r < |z₁| < 1, r < |z₂| < 1}`, the divisor of `h` is
the divisor of a bounded holomorphic function.  (`COC.rudin` adds a lower bound near `T²`.) -/
theorem theorem1_of_corner {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr : r < 1) (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

/-- **Chee's theorem for `n = 2`** (Remark 1 after Theorem 1, p. 328): if the zero set of `h`
satisfies Zarantonello's condition `|z₂| ≤ η(|z₁|)` in `{|z₁| ≥ r, |z₂| ≥ r}`, then the divisor of
`h` is the divisor of a bounded holomorphic function. -/
theorem chee {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) {η : ℝ → ℝ} (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  sorry

end COC
```

One sentence each:
- `Theorem1.exists_seq_radii`: parameters `t_n ∈ [0,1)`, `t_n → 1⁻`, with `η₁(t_n), η₂(t_n) > 0` (so that
  `r^i_n := η_i(t_n) ∈ (0,1)` as `theorem1'` requires).
- `Theorem1.rudinRadius r t = (1 + r')/2 + (1 - r') t/2`, `r' = max r 0`; `isRadiusCurve_rudinRadius` and
  `avoidsTori_rudinRadius` (its tori lie in `corner r`).
- `Theorem1.cheeRadius₁ r t = r + (1 - r) t`, `cheeRadius₂ r η t = max t ((1 + η (cheeRadius₁ r t))/2)`;
  `isRadiusCurve_cheeRadius` and `avoidsTori_cheeRadius`.
- `theorem1`: Theorem 1 (frozen).
- `theorem1_of_corner`: Rudin's theorem in `D²` without the lower bound, as a corollary of Theorem 1 (Remark 1); same
  hypotheses as `COC.rudin` (M11).
- `chee`: Zarantonello–Chee for `n = 2` (frozen).

---

## 3. Detailed proofs

### 3.1 `exists_seq_radii`

1. `P t := t ∈ Ico 0 1 ∧ 0 < η₁ t ∧ 0 < η₂ t` holds eventually in `𝓝[<] 1`: `Ico_mem_nhdsLT zero_lt_one` (as an
   `∀ᶠ` statement; write it as `have h0 : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ico (0:ℝ) 1 := Ico_mem_nhdsLT zero_lt_one`),
   and `hη.tendsto_fst.eventually_const_lt zero_lt_one`, same for `snd`; combine with `Filter.Eventually.and`.
2. `𝓝[<] 1` is `NeBot` and countably generated: `Filter.exists_seq_forall_of_frequently h.frequently` gives
   `t : ℕ → ℝ` with `Tendsto t atTop (𝓝[<] 1)` and `∀ n, P (t n)`.

### 3.2 `theorem1`

1. `t` from 3.1 (`htl : Tendsto t atTop (𝓝[<] 1)`).
2. `lemma1 hh hη hE` gives `M N : ℕ` and for each `t ∈ [0,1)` an open `U ⊇ torus (η₁ t) (η₂ t)` on which the counts are
   `M` and `N`.
3. `lemma2 hh hη hE` gives `C` with `torusAverage log|h| (η₁ t) (η₂ t) ≤ C` for `t ∈ [0,1)` (first conjunct).
4. Apply `theorem1'` with `r₁ n := η₁ (t n)`, `r₂ n := η₂ (t n)`:
   - `r_i n ∈ Ioo 0 1`: `0 < η_i (t n)` from 3.1 and `< 1` from `hη.mapsTo_fst/snd`;
   - `r_i n → 1`: `hη.tendsto_fst.comp htl` (composition along `𝓝[<] 1`);
   - (a): `hE (t n) (ht n).1`;
   - (b): with the constant `M + N`: for `z ∈ torus`, rewrite with the two counts from step 2 (`le_refl` after `rw`);
   - (c): `⟨C, fun n ↦ hC (t n) (ht n).1⟩`.
5. `theorem1'` gives `f` holomorphic, `‖f‖ ≤ 1`, `SameDivisorOn f h`; `IsBoundedHolomorphicOn f D²` is `⟨hf, 1, hf1⟩`.

### 3.3 Rudin varieties (`theorem1_of_corner`)

`r' := max r 0 ∈ [0, 1)` (`max_lt hr one_pos`), `η₁ = η₂ = rudinRadius r`, `ρ(t) = (1 + r')/2 + (1 - r') t/2`.
- *Continuity:* affine (`fun_prop`).
- *Values:* for `t ∈ [0,1)`, `(1 + r')/2 ≤ ρ(t) < (1 + r')/2 + (1 - r')/2 = 1`, and `(1 + r')/2 > r' ≥ max(r, 0)`. So
  `ρ` maps `[0,1)` into `[0,1)` and `r < ρ(t) < 1` (`nlinarith`).
- *Limit:* `ρ(1) = 1`; `(hc.tendsto 1).mono_left nhdsWithin_le_nhds` and `ring`.
- *Avoidance:* `z ∈ torus (ρ t) (ρ t)` has `r < |z_i| = ρ(t) < 1`, i.e. `z ∈ corner r`, where `h ≠ 0`.
(`max r 0` is needed: for `r < -1`, `(1 + r)/2 < 0` would leave `[0,1)`.) Then `theorem1`.

### 3.4 Zarantonello–Chee varieties (`chee`)

`η₁ t = r + (1 - r) t`, `η₂ t = max(t, (1 + η(η₁ t))/2)`.
- *`η₁`:* continuous (affine); for `t ∈ [0,1)`: `r ≤ η₁ t < 1` (since `(1 - r) t ∈ [0, 1 - r)`), so `η₁` maps
  `[0,1)` into `[r,1) ⊆ [0,1)` (uses `0 ≤ r`); `η₁(1) = 1`, so `η₁ → 1`.
- *`η₂` continuous on `[0,1)`:* `η ∘ η₁` is continuous on `[0,1)` (`hηc.comp hc₁.continuousOn hm₁`, where `hm₁` is
  the `MapsTo` into `[r,1)`, the domain of continuity of `η`), then `ContinuousOn.sup continuousOn_id (...)`
  (Mathlib's name is `sup`, not `max`).
- *Values:* for `t ∈ [0,1)`, `η(η₁ t) ∈ [r, 1)` (`hηm`), so `(1 + η(η₁ t))/2 ∈ [(1+r)/2, 1)`; with `t < 1`:
  `0 ≤ t ≤ η₂ t < 1`.
- *Limit:* squeeze (`tendsto_of_tendsto_of_tendsto_of_le_of_le'`) between `t ↦ t` (→ 1) and the constant `1`, with
  `t ≤ η₂ t` everywhere (`le_max_left`) and `η₂ t ≤ 1` for `t ∈ [0,1)`, which is eventual in `𝓝[<] 1`. (The `max`
  with `t` is essential: `η ∘ η₁` need not tend to `1`, e.g. `η ≡ r`.)
- *Avoidance:* let `t ∈ [0,1)`, `|z₁| = η₁ t`, `|z₂| = η₂ t`, and suppose `h z = 0`. Then
  `z ∈ D²` (`η₁ t < 1`, `η₂ t < 1`), `r ≤ |z₁|` (`η₁ t ≥ r`; this covers the boundary case `|z₁| = r`, `t = 0`, because
  the hypothesis is stated with `r ≤ ‖z.1‖`), and `r ≤ |z₂|` (`η₂ t ≥ (1 + η(η₁ t))/2 ≥ (1 + r)/2 ≥ r`). Zarantonello's
  condition gives `|z₂| ≤ η(|z₁|) = η(η₁ t)`, but `|z₂| = η₂ t ≥ (1 + η(η₁ t))/2 > η(η₁ t)` because `η(η₁ t) < 1`.
  Contradiction. (The case "`η(|z₁|)` close to 1" is harmless: `(1 + η)/2` stays strictly between `η` and `1`. The
  case "the zero set meets `{|z₁| = r}`" is handled by the non-strict `r ≤ ‖z.1‖` in the hypothesis; zeros with
  `|z₁| < r` or `|z₂| < r` are never on the tori, since `η₁ ≥ r` and `η₂ ≥ (1 + r)/2 ≥ r`.)
Then `theorem1`.

### 3.5 Is `chee`'s hypothesis Zarantonello's condition for `n = 2`?

Yes. For `n = 2` the average `(|z₁| + ⋯ + |z_{n-1}|)/(n - 1)` is `|z₁|`, and the condition reads: `r ∈ (0,1)`,
`η : [r,1) → [r,1)` continuous, `|z₂| ≤ η(|z₁|)` for all `z ∈ E` with `|z₁| ≥ r`, `|z₂| ≥ r`. In `chee`:
`η : ℝ → ℝ` with `ContinuousOn η (Ico r 1)` and `MapsTo η (Ico r 1) (Ico r 1)` is exactly a continuous
`η : [r,1) → [r,1)` (values outside `[r,1)` never enter: for `z ∈ D²` with `r ≤ |z₁|`, `|z₁| ∈ [r,1)`); `hE` is the
inequality on `E ∩ {|z_i| ≥ r}` with `E = h⁻¹(0) ∩ D² = Supp` of the divisor. The only difference is `0 ≤ r` instead
of `0 < r` (more general). The conclusion is the divisor version (multiplicities), as in Rudin's and Chee's results.
(`0 ≤ r` is even removable: with `r' = max r 0` in `cheeRadius₁` the same proof works for `r < 0`; kept, as it is
harmless and faithful.)

### 3.6 Remark: corner form of Rudin's hypothesis

"`E` does not meet a neighbourhood `V` of `T²`" implies "`h ≠ 0` on some corner `corner r`": `V ⊇ thickening δ T²`
(compactness, `IsCompact.exists_thickening_subset_open`) and `corner (1 - δ) ⊆ thickening δ T²` (as in
`mem_thickening_torus_one`, M09). `theorem1_of_corner` (and `COC.rudin`) take the corner form directly.

---

## 4. Lean proof plan

All proofs were written and compile against the scaffold (statements identical, no warnings with the Mathlib linter
set): see the Appendix.

| Helper | Uses | ≈ lines |
|---|---|---|
| `exists_seq_radii` | `Ico_mem_nhdsLT`, `Tendsto.eventually_const_lt`, `Filter.exists_seq_forall_of_frequently` | 8 |
| `isRadiusCurve_rudinRadius` | `fun_prop`, `nlinarith`, `Continuous.tendsto`, `nhdsWithin_le_nhds` | 14 |
| `avoidsTori_rudinRadius` | `nlinarith` | 11 |
| `isRadiusCurve_cheeRadius` | `ContinuousOn.comp`, `ContinuousOn.sup`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'` | 28 |
| `avoidsTori_cheeRadius` | `linarith` | 14 |
| `theorem1` | `lemma1`, `lemma2`, `theorem1'` | 17 |
| `theorem1_of_corner`, `chee` | `theorem1` | 2 + 2 |

Risky steps: none (the dependencies `lemma1`, `lemma2`, `theorem1'` are used exactly in their frozen forms). Traps:
`Ico_mem_nhdsLT` is a set-membership statement, use it as `∀ᶠ` through a type ascription before `.and`;
`ContinuousOn.max` does not exist (`ContinuousOn.sup`); `Set.mem_setOf_eq` is deprecated (`Set.mem_ofPred_eq`).

---

## 5. Notebook items

- **G, p. 334, TeX 482–483 ("Using Lemma 1 and 2, Theorem 1 is a special case of the following theorem").** Implicit:
  choose any `t_n → 1⁻` and `r^i_n = η_i(t_n)` (then `r^i_n → 1` by hypothesis); (a) holds because `Supp E` misses the
  tori (hence so does `Supp θ₁₂`); (b) holds with the constant `M + N` of Lemma 1; (c) is Lemma 2 (via [Ch1]). In the
  formalization (c) is directly the torus-mean bound of `lemma2` on the curve tori (NOTEBOOK D-05); the second half of
  `lemma2` (tori `T_r × T_r`) is not needed for Theorem 1. To keep `r^i_n ∈ (0,1)` (D in M09) we choose
  `η_i(t_n) > 0`, possible since `η_i → 1`.
- **E (minor), p. 331, TeX 310–312.** Lemma 1: "there exist two constants `M > 0`, `N > 0`". They can be `0` (e.g.
  `h ≡ 1`); read `M, N ≥ 0`. (`lemma1` has `M N : ℕ`.) Harmless.
- **G, p. 328, TeX 178–180 (Remark 1).** No curves are given. Rudin varieties: by compactness of `T²` a neighbourhood
  of `T²` contains a corner `{r < |z_i| < 1}`; `η₁ = η₂ = (1 + r')/2 + (1 - r')t/2`, `r' = max(r, 0)`. Zarantonello–Chee
  (`n = 2`): `η₁(t) = r + (1 - r)t`, `η₂(t) = max(t, (1 + η(η₁(t)))/2)`. The tempting `η₂ = η ∘ η₁` fails twice:
  Zarantonello's inequality is non-strict, so zeros with `|z₂| = η(|z₁|)` may lie on the tori
  `T_{η₁(t)} × T_{η(η₁(t))}`; and `η ∘ η₁` need not tend to `1` (e.g. `η ≡ r`). For `n ≥ 3` Theorem 1 is not
  available (Remark 2), so the remark only covers Chee's theorem for `n = 2`.
- **D.** `chee` assumes `0 ≤ r < 1` (Zarantonello: `0 < r < 1`); otherwise its hypothesis is exactly Zarantonello's
  condition for `n = 2` (§3.5).
- **D.** `theorem1_of_corner` is Rudin's theorem in `D²` in corner form ("`h ≠ 0` on `{r < |z_i| < 1}`"), without the
  lower bound near `T²` that §3.1 uses (SD H4; `COC.rudin`, M11).
- **S.** Theorem 1 is obtained with the explicit bound `|f| ≤ 1` (the negative solution `u = log|f|` of Theorem 1′).

---

## Appendix — verified proofs (`Theorem1.lean` with all proofs; compiles against the scaffold, 2026-11-25)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma2
import CharpentierOrtegaCerda.Theorem1Prime

/-!
# M10 — Theorem 1

Theorem 1 from Lemmas 1, 2 and Theorem 1′; Remark 1 (blueprint `M10_Theorem1.md`).

* `COC.theorem1` (p. 328): choose `t_n → 1⁻` with `η_i(t_n) > 0` and apply `theorem1'` to the
  radii `r^i_n = η_i(t_n)`: (a) is the hypothesis, (b) holds with `M + N` from `lemma1`, (c) is the
  first half of `lemma2`.
* `COC.theorem1_of_corner` (Remark 1: Rudin's theorem in `D²`, without the lower bound near `T²`
  of `COC.rudin`): the curve `η₁ = η₂ = rudinRadius r`.
* `COC.chee` (Remark 1: Zarantonello–Chee for `n = 2`): the curve
  `η₁ = cheeRadius₁ r`, `η₂ = cheeRadius₂ r η`.

The helpers live in the namespace `COC.Theorem1` to avoid name clashes with other modules.
-/

open Metric Set Filter Topology

namespace COC

namespace Theorem1

/-- A sequence of parameters `t_n ∈ [0, 1)`, `t_n → 1⁻`, with `η₁(t_n) > 0` and `η₂(t_n) > 0`. -/
theorem exists_seq_radii {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ico (0 : ℝ) 1 ∧ 0 < η₁ (t n) ∧ 0 < η₂ (t n)) ∧
      Tendsto t atTop (𝓝[<] 1) := by
  have h0 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 ∧ 0 < η₁ t ∧ 0 < η₂ t :=
    h0.and
      ((hη.tendsto_fst.eventually_const_lt zero_lt_one).and
        (hη.tendsto_snd.eventually_const_lt zero_lt_one))
  obtain ⟨t, ht, hP⟩ := Filter.exists_seq_forall_of_frequently hev.frequently
  exact ⟨t, hP, ht⟩

/-- The radii of Remark 1 for Rudin varieties: `t ↦ (1 + r')/2 + (1 - r') t / 2`,
`r' = max r 0`; it maps `[0, 1)` onto `[(1 + r')/2, 1)`. -/
noncomputable def rudinRadius (r t : ℝ) : ℝ :=
  (1 + max r 0) / 2 + (1 - max r 0) * t / 2

theorem isRadiusCurve_rudinRadius {r : ℝ} (hr : r < 1) :
    IsRadiusCurve (rudinRadius r) (rudinRadius r) := by
  have hr' : max r 0 < 1 := max_lt hr one_pos
  have h0 : 0 ≤ max r 0 := le_max_right _ _
  have hc : Continuous (rudinRadius r) := by unfold rudinRadius; fun_prop
  have hm : MapsTo (rudinRadius r) (Ico 0 1) (Ico 0 1) := by
    intro t ht
    simp only [rudinRadius, mem_Ico] at ht ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  have ht : Tendsto (rudinRadius r) (𝓝[<] 1) (𝓝 1) := by
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    convert this using 2
    simp only [rudinRadius]; ring
  exact ⟨hc.continuousOn, hc.continuousOn, hm, hm, ht, ht⟩

theorem avoidsTori_rudinRadius {h : ℂ × ℂ → ℂ} {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) : AvoidsTori h (rudinRadius r) (rudinRadius r) := by
  intro t ht z hz
  apply hne
  have hr' : max r 0 < 1 := max_lt hr one_pos
  have hle : r ≤ max r 0 := le_max_left _ _
  have h1 : r < rudinRadius r t := by
    simp only [rudinRadius]; nlinarith [ht.1, ht.2]
  have h2 : rudinRadius r t < 1 := by
    simp only [rudinRadius]; nlinarith [ht.1, ht.2]
  simp only [corner, mem_ofPred_eq, hz.1, hz.2]
  exact ⟨h1, h2, h1, h2⟩

/-- The first radius of Remark 1 for Zarantonello–Chee varieties: `t ↦ r + (1 - r) t`; it maps
`[0, 1)` onto `[r, 1)`. -/
def cheeRadius₁ (r t : ℝ) : ℝ :=
  r + (1 - r) * t

/-- The second radius of Remark 1 for Zarantonello–Chee varieties:
`t ↦ max (t, (1 + η(r + (1 - r) t))/2)`.  The term `(1 + η)/2` lies strictly between the bound
`η(|z₁|)` of Zarantonello's condition and `1`; the `max` with `t` forces the limit `1`. -/
noncomputable def cheeRadius₂ (r : ℝ) (η : ℝ → ℝ) (t : ℝ) : ℝ :=
  max t ((1 + η (cheeRadius₁ r t)) / 2)

theorem isRadiusCurve_cheeRadius {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {η : ℝ → ℝ}
    (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1)) :
    IsRadiusCurve (cheeRadius₁ r) (cheeRadius₂ r η) := by
  have hc1 : Continuous (cheeRadius₁ r) := by unfold cheeRadius₁; fun_prop
  have hm1 : MapsTo (cheeRadius₁ r) (Ico 0 1) (Ico r 1) := by
    intro t ht
    simp only [cheeRadius₁, mem_Ico] at ht ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  have hηlt : ∀ t ∈ Ico (0 : ℝ) 1, η (cheeRadius₁ r t) < 1 := fun t ht ↦ (hηm (hm1 ht)).2
  refine ⟨hc1.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.sup continuousOn_id (((continuousOn_const.add
      (hηc.comp hc1.continuousOn hm1))).div_const 2)
  · intro t ht
    have := hm1 ht
    exact ⟨hr0.trans this.1, this.2⟩
  · intro t ht
    simp only [cheeRadius₂, mem_Ico]
    have := hηlt t ht
    exact ⟨ht.1.trans (le_max_left _ _), max_lt ht.2 (by linarith)⟩
  · have := (hc1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    convert this using 2
    simp [cheeRadius₁]
  · have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun t ↦ le_max_left _ _) ?_
    · exact (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with t ht
      exact max_le ht.2.le (by linarith [hηlt t ht])

theorem avoidsTori_cheeRadius {h : ℂ × ℂ → ℂ} {r : ℝ} (hr : r < 1) {η : ℝ → ℝ}
    (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    AvoidsTori h (cheeRadius₁ r) (cheeRadius₂ r η) := by
  intro t ht z hz h0
  have hm1 : cheeRadius₁ r t ∈ Ico r 1 := by
    simp only [cheeRadius₁, mem_Ico]
    constructor <;> nlinarith [ht.1, ht.2]
  have hη := hηm hm1
  have h2 : (1 + η (cheeRadius₁ r t)) / 2 ≤ cheeRadius₂ r η t := le_max_right _ _
  have h2' : cheeRadius₂ r η t < 1 := max_lt ht.2 (by linarith [hη.2])
  have hball : z ∈ ball (0 : ℂ × ℂ) 1 := by
    rw [mem_ball_zero_iff, Prod.norm_def, hz.1, hz.2]
    exact max_lt hm1.2 h2'
  have := hE z hball h0 (hz.1 ▸ hm1.1) (by rw [hz.2]; linarith [hη.1])
  rw [hz.1, hz.2] at this
  linarith [hη.2]

end Theorem1

/-- **Theorem 1** (p. 328).  If the support of the divisor of `h` does not meet the tori
`T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`, then it is the divisor of a bounded holomorphic function. -/
theorem theorem1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  obtain ⟨t, ht, htl⟩ := Theorem1.exists_seq_radii hη
  obtain ⟨M, N, hMN⟩ := lemma1 hh hη hE
  obtain ⟨C, hC, -⟩ := lemma2 hh hη hE
  obtain ⟨f, hf, hf1, hfh⟩ := theorem1' hh (r₁ := fun n ↦ η₁ (t n)) (r₂ := fun n ↦ η₂ (t n))
    (fun n ↦ ⟨(ht n).2.1, (hη.mapsTo_fst (ht n).1).2⟩)
    (fun n ↦ ⟨(ht n).2.2, (hη.mapsTo_snd (ht n).1).2⟩)
    (hη.tendsto_fst.comp htl) (hη.tendsto_snd.comp htl)
    (fun n ↦ hE (t n) (ht n).1)
    ⟨M + N, fun n z hz ↦ by
      obtain ⟨U, -, hTU, -, hU⟩ := hMN (t n) (ht n).1
      rw [(hU z (hTU hz)).1, (hU z (hTU hz)).2]⟩
    ⟨C, fun n ↦ hC (t n) (ht n).1⟩
  exact ⟨f, ⟨hf, 1, hf1⟩, hfh⟩

/-- **Rudin's theorem in the bidisc** (Remark 1 after Theorem 1, p. 328; [Ru1]), as a corollary of
Theorem 1: if `h` has no zeros on a corner `{r < |z₁| < 1, r < |z₂| < 1}`, the divisor of `h` is
the divisor of a bounded holomorphic function.  (`COC.rudin` adds a lower bound near `T²`.) -/
theorem theorem1_of_corner {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ}
    (hr : r < 1) (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  exact theorem1 hh (Theorem1.isRadiusCurve_rudinRadius hr) (Theorem1.avoidsTori_rudinRadius hr hne)

/-- **Chee's theorem for `n = 2`** (Remark 1 after Theorem 1, p. 328): if the zero set of `h`
satisfies Zarantonello's condition `|z₂| ≤ η(|z₁|)` in `{|z₁| ≥ r, |z₂| ≥ r}`, then the divisor of
`h` is the divisor of a bounded holomorphic function. -/
theorem chee {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) {η : ℝ → ℝ} (hηc : ContinuousOn η (Ico r 1)) (hηm : MapsTo η (Ico r 1) (Ico r 1))
    (hE : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = 0 → r ≤ ‖z.1‖ → r ≤ ‖z.2‖ → ‖z.2‖ ≤ η ‖z.1‖) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) := by
  exact theorem1 hh (Theorem1.isRadiusCurve_cheeRadius hr0 hr hηc hηm)
    (Theorem1.avoidsTori_cheeRadius hr hηm hE)

end COC
```

## Implementation notes

- All declarations proved exactly as in the Appendix (no deviation); statements unchanged from the scaffold.
  Both files build without warnings (apart from `sorry` warnings of other modules).
