# M11 — Section 3: Rudin's theorem with lower bound, Proposition 2 and Theorem 3 (analytic core)

Paper: Rudin's theorem as quoted p. 327 (TeX 109–118) and Remark 1 after Theorem 1 p. 328 (TeX 176–183);
Alexander's question p. 329 (TeX 233–241); Proposition 2 pp. 329–330 (TeX 243–252); Theorem 3 and its Remarks
pp. 330–331 (TeX 254–300); §3 "Proof of Proposition 2 and Theorem 3" pp. 345–346 (TeX 1136–1181; render of PDF
pages 19–20).

Lean file: `CharpentierOrtegaCerda/SectionIII.lean` (one file, ≈ 500 lines when proved).

Depends on:
- M09 `Theorem1Prime.lean` (namespace `COC.Theorem1Prime`): `exists_unit_polydisc` (dilated `lemma4_strong` on the
  polydisc of radii `ρ₁, ρ₂`, with the lower bound `(1 - s)^M` on `T_{ρ₁} × T_{ρ₂}`), `exists_limit_unit` (the limit of
  §2.3 with pointwise convergence along a given ultrafilter `𝒰 ≤ atTop`), `dilate`, `dilate_dilate_inv`,
  `differentiableOn_comp_dilate`, `zeroCount_comp_mul`, `polydisc`, `mem_polydisc`.
- M10 `Theorem1.lean`: `theorem1`; namespace `COC.Theorem1`: `rudinRadius`, `isRadiusCurve_rudinRadius`,
  `avoidsTori_rudinRadius`.
- M05 `lemma1`, M06 `lemma2` (counts and torus means along the curve `rudinRadius r`).
- M08 `lemma4_strong` (through M09 only).
- M02 `Polydisc.lean`: `norm_le_of_forall_mem_corner`.
- M03 `OneVar.lean`: `exists_eq_polynomial_mul`, `eventually_zeroCount_eq`, `norm_eval_le_two_pow`.
- M00 `Basic.lean` (ball/torus API, `differentiableOn_slice_fst/snd`, `differentiableOn_comp_swap`,
  `corner_anti`, `torus_subset_corner`) and `OneVar/LocalConstancy.lean` (`eventually_zeroCount_eq_snd`, the
  second-variable version of `eventually_zeroCount_eq`) are reached transitively through `Lemma1`.
- Mathlib: see §3.

Used by: nothing inside the project (end results).

---

## 1. The paper's statements and proofs (checked against the PDF render, pp. 327–331, 345–346)

**Rudin's theorem** (p. 327, TeX 109–118): "if `E` is an analytic set in the polydisc `Dⁿ` such that the
intersection of `E` with a neighbourhood of `Tⁿ` … is empty then `E` is the zero set of a bounded holomorphic
function in `Dⁿ` (counting multiplicity)." Remark 1 after Theorem 1 (p. 328): "any Rudin variety satisfies the
hypothesis of Theorem 1".

**Alexander's question** (p. 329, TeX 233–241): Rudin's result says that a divisor `X` of `D²` which near `T²` equals
the trivial divisor (of the function `1`) is defined by a bounded function; "H. Alexander asked us whether the same
result is true if we substitute the function 1 by any bounded holomorphic function."

**Proposition 2** (pp. 329–330, TeX 243–252). *Let `X` be a divisor in `Dⁿ`. If there exists a divisor `Y`
associated to a function `h ∈ H^∞(Dⁿ)` and a neighbourhood of `Tⁿ`, `ϑ(Tⁿ)`, such that
`X ∩ ϑ(Tⁿ) = Y ∩ ϑ(Tⁿ)`, then `X` is the divisor associated to some bounded holomorphic function in `Dⁿ`.*

**Theorem 3** (p. 330, TeX 254–264). *Let `X` be a divisor in `D²`. Suppose that there exists a function
`h ∈ H^∞(D²)` and an `r < 1` such that, if `Y` is the divisor associated to `h` then `X|_{Δ_r} = Y|_{Δ_r}`, where
`Δ_r = {(z₁, z₂) ∈ D² / r < |z₁| = |z₂| < 1}`. Then `X` is contained in a divisor associated to a bounded holomorphic
function.*

**Remarks** (pp. 330–331, TeX 265–300). 1. "The same result remains true if we substitute
`Δ = {|z₁| = |z₂|}` by `{|z₁| + (α − 1)|z₂| = α}`, `α ∈ [0, 1)`." 2. Amar's example (module M12): one cannot get
"equal" instead of "contained".

**Proof of Proposition 2** (p. 345, TeX 1138–1161), summarized faithfully. Write `X = (m_k, X_k)` (irreducible
components = connected components of the regular points, with multiplicities). `X′ = (m_k, A_k)`: the components
that cut `ϑ(Tⁿ)`; `X″ = (m_k, B_k)`: the others. "By Rudin's theorem, there is a function `f₂` such that
`Z(f₂) = X″` and `f₂ ∈ H^∞(Dⁿ)`." Similarly `Y = Z(h) = (n_k, Y_k)`, `Y′ = (n_k, C_k)` (components cutting
`ϑ(Tⁿ)`), `Y″ = (n_k, D_k)`. "Take one component `A_k` of `X′`, there is one component `C_k` of `Y′`, such that
they coincide on `ϑ(Tⁿ)`. As this is an open set, they coincide along the whole `Dⁿ`. So `X′ = Y′`, but Rudin's
theorem states that there is an holomorphic bounded function `h₂ ∈ H^∞(Dⁿ)` such that `Z(h₂) = Y″` and moreover
`1/h₂` is bounded in a neighbourhood of `Tⁿ`, so finally `f = f₂h/h₂` is a bounded holomorphic function such that
`Z(f) = X`."

**Proof of Theorem 3** (pp. 345–346, TeX 1163–1181). `X′ = (m_k, A_k)`: components "that do intersect
`Δ ∩ ϑ(T²)`", `X″ = (m_k, C_k)` the others. "By theorem 1, there is a function `f₂ ∈ H^∞(D²)` such that
`Z(f₂) = X″`. Now for any irreducible component `A_k ∈ X′` the intersection with `Δ` must be a curve `γ_k`. It
can not be a point because `{1 > |z₁| > |z₂|}` and `{1 > |z₂| > |z₁|}` are pseudoconvex domains. There is an
irreducible component `Y_k` of `Y = Z(h)` … such that the intersection of `Y_k` with `Δ` is `γ_k` by the
hypothesis of the theorem. But `γ_k` is a determinant set in `Y_k`, so `A_k = Y_k`. Thus if we consider `f = f₂h`
then `X ⊂ Z(f)`."

### What is formalized, and what is not

The project works at the divisor level (README §1): a divisor is given by a holomorphic defining function, and
"`X` is the divisor of a bounded function" is `∃ f, IsBoundedHolomorphicOn f D² ∧ SameDivisorOn f F D²`.
Mathlib has no analytic sets in several variables, hence no irreducible components, no identity theorem for
components, no determinant sets, no regular/singular points. Therefore:

* **Formalized.** `rudin` (Rudin's theorem in `D²`, *with* the lower bound near `T²` that the proof of Proposition 2
  needs), and the **analytic cores** `prop2_core` (`n = 2`) and `theorem3_core`: everything in the two proofs that
  happens *after* the decomposition `X = X′ + X″`, `Y = Y′ + Y″` and the identification `X′ = Y′` (resp. `X′ ≤ Y`).
  The decomposition is replaced by explicit factorizations `F = F′F″`, `h = h′h″` of the defining functions;
  `X′ = Y′` becomes the hypothesis `SameDivisorOn F′ h′ D²` (on the whole bidisc); "`X″` does not cut `ϑ(T²)`"
  becomes "`F″` has no zeros on `corner r`"; "`X″` does not meet `Δ_r`" becomes "`F″` has no zeros on `Δ_r`".
* **Not formalized** (recorded in `NOTEBOOK.md`): the existence of the decomposition into irreducible components
  and of defining functions for `X′, X″, Y′, Y″` (second Cousin problem on `D²`); the identity theorem for
  irreducible components ("they coincide on `ϑ(Tⁿ)`. As this is an open set, they coincide along the whole `Dⁿ`");
  the determinant-set argument and the claim "`A_k ∩ Δ` is a curve" (pseudoconvexity of `{|z₁| > |z₂|}`); the
  matching of multiplicities; Proposition 2 for `n ≥ 3` (needs Rudin's theorem in `Dⁿ`, cited); Remark 1 after
  Theorem 3. `prop2_core` and `theorem3_core` are **not** listed as "Proposition 2"/"Theorem 3" among the main
  results.

---

## 2. Formal statements (verbatim from `SectionIII.lean`)

### 2.1 Main statement (frozen; coordinator's draft, meaning unchanged)

```lean
theorem rudin {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hne : ∀ z ∈ corner r, h z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f h (ball 0 1) ∧
      ∃ r' < 1, ∃ c > 0, ∀ z ∈ corner r', c ≤ ‖f z‖
```
Rudin's theorem in `D²` ("the zero set of `h` avoids a neighbourhood `corner r` of `T²`") with the lower bound
`|f| ≥ c` on a smaller corner (G1 = H4 below). **`rudin` is true as drafted** (proof in §3.6); no change proposed.
(If `r < 0`, `corner r = D²`; the proof works with `r₀ = max r 0`, `corner r₀ ⊆ corner r`.)

### 2.2 Analytic cores

```lean
theorem prop2_core {F F' F'' h h' h'' : ℂ × ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z = F' z * F'' z)
    (hh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = h' z * h'' z)
    (hhb : IsBoundedHolomorphicOn h (ball 0 1)) (hh' : DifferentiableOn ℂ h' (ball 0 1))
    (hF'' : DifferentiableOn ℂ F'' (ball 0 1)) (hh'' : DifferentiableOn ℂ h'' (ball 0 1))
    (hX' : SameDivisorOn F' h' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF''r : ∀ z ∈ corner r, F'' z ≠ 0) (hh''r : ∀ z ∈ corner r, h'' z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧ SameDivisorOn f F (ball 0 1)
```
`X = div F`, `X′ = div F′`, `X″ = div F″`, `Y = div h`, `Y′ = div h′`, `Y″ = div h″`; `X′ = Y′` is `hX'`;
"`X″`, `Y″` do not cut `ϑ(T²) ⊇ corner r`" is `hF''r`, `hh''r`. Hypotheses are minimal: holomorphy of `F`, `F′`
is not assumed (not used: `F′ = g′h′` is holomorphic anyway); `h′` must be holomorphic (it enters `f`), `F″`, `h″`
must be holomorphic (Rudin's theorem is applied to them); only the bound of `h` is used, but `h ∈ H^∞` is stated
with the project predicate.

```lean
theorem theorem3_core {F F' F'' h h' h'' : ℂ × ℂ → ℂ}
    (hF : ∀ z ∈ ball (0 : ℂ × ℂ) 1, F z = F' z * F'' z)
    (hh : ∀ z ∈ ball (0 : ℂ × ℂ) 1, h z = h' z * h'' z)
    (hhb : IsBoundedHolomorphicOn h (ball 0 1))
    (hF'' : DifferentiableOn ℂ F'' (ball 0 1))
    (hX' : SameDivisorOn F' h' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF''Δ : ∀ z ∈ ball (0 : ℂ × ℂ) 1, r < ‖z.1‖ → ‖z.1‖ = ‖z.2‖ → F'' z ≠ 0) :
    ∃ f : ℂ × ℂ → ℂ, IsBoundedHolomorphicOn f (ball 0 1) ∧
      SameDivisorOn f (fun z ↦ F z * h'' z) (ball 0 1)
```
`X′` (components meeting `Δ_r`) `= Y′ = div h′` is `hX'`, `Y = Y′ + Y″` is `hh`; "`X″` does not meet
`Δ_r = {z ∈ D² : r < |z₁| = |z₂|}`" is `hF''Δ`. Conclusion: `f` is bounded and has the divisor `F h″` (`SameDivisorOn f (F h″)`), so `X ≤ div f` with
multiplicities (the paper's claim); the formal statement is the stronger equality with `div (F h″)`.
Here `h′` need not be holomorphic (`f = f₂h` and `f = (g₁h″/g′)·F` use only `h″`). A more general form
("`DivisorLEOn F′ h`" instead of `hh`, `hh''`, `hX'`) would also hold with the same proof; we keep the paper's
shape `X′ = Y′ ≤ Y`.

### 2.3 Helper statements

```lean
theorem isPreconnected_annulus (r₁ r₂ : ℝ) : IsPreconnected (annulus r₁ r₂)

theorem pow_sub_le_norm_eval {P : Polynomial ℂ} (hP : P.Monic) {s : ℝ}
    (hroots : ∀ α ∈ P.roots, ‖α‖ ≤ s) {w : ℂ} (hw : s ≤ ‖w‖) :
    (‖w‖ - s) ^ P.natDegree ≤ ‖P.eval w‖

theorem le_norm_mul_of_sphere {g φ : ℂ → ℂ} {R R' s : ℝ} (hR : 1 < R) (hR' : 1 < R')
    (hs : 0 ≤ s) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hne : ∀ w : ℂ, s < ‖w‖ → ‖w‖ < R → g w ≠ 0) {d : ℕ} (hd : zeroCount g 1 ≤ d)
    (hφ : DifferentiableOn ℂ φ (ball 0 R')) (hφ0 : ∀ w ∈ ball (0 : ℂ) R', φ w ≠ 0) {c : ℝ}
    (hc : ∀ w : ℂ, ‖w‖ = 1 → c ≤ ‖g w * φ w‖) {a : ℝ} (ha : s < a) {w : ℂ} (hw : a ≤ ‖w‖)
    (hw1 : ‖w‖ ≤ 1) :
    c * ((a - s) / 2) ^ d ≤ ‖g w * φ w‖

theorem zeroCount_snd_eq_of_annulus {H : ℂ × ℂ → ℂ} {R s : ℝ} (hR : 1 < R)
    (hs : s < 1) (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {c c' : ℂ}
    (hc : s < ‖c‖) (hcR : ‖c‖ < R) (hc' : s < ‖c'‖) (hc'R : ‖c'‖ < R) :
    zeroCount (fun w ↦ H (c, w)) 1 = zeroCount (fun w ↦ H (c', w)) 1

theorem lemma4_corner {H E : ℂ × ℂ → ℂ} {R R' s : ℝ} (hR : 1 < R) (hR' : 1 < R') (hs0 : 0 ≤ s)
    (hH : DifferentiableOn ℂ H (ball 0 R))
    (hne : ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M)
    (hE : DifferentiableOn ℂ E (ball 0 R')) (hE0 : ∀ z ∈ ball (0 : ℂ × ℂ) R', E z ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ torus 1 1, c ≤ ‖H z * E z‖) {a : ℝ} (ha : s < a) {z : ℂ × ℂ}
    (hz₁ : a ≤ ‖z.1‖) (hz₁' : ‖z.1‖ ≤ 1) (hz₂ : a ≤ ‖z.2‖) (hz₂' : ‖z.2‖ ≤ 1) :
    c * ((a - s) / 2) ^ (2 * M) ≤ ‖H z * E z‖

theorem le_norm_mul_of_corner {h e : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {s ρ ρ' : ℝ} (hs : 0 ≤ s) (hsρ : s < ρ) (hρ : ρ < 1) (hρρ' : ρ < ρ')
    (hne : ∀ z ∈ corner s, h z ≠ 0) {K : ℕ}
    (hK : ∀ z ∈ torus ρ ρ,
      zeroCount (fun w ↦ h (w, z.2)) ρ + zeroCount (fun w ↦ h (z.1, w)) ρ ≤ K)
    (he : DifferentiableOn ℂ e (ball 0 ρ')) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) ρ', e z ≠ 0) {c : ℝ}
    (hc : ∀ z ∈ torus ρ ρ, c ≤ ‖h z * e z‖) {a : ℝ} (ha : s < a) {z : ℂ × ℂ}
    (hz₁ : a ≤ ‖z.1‖) (hz₁' : ‖z.1‖ ≤ ρ) (hz₂ : a ≤ ‖z.2‖) (hz₂' : ‖z.2‖ ≤ ρ) :
    c * ((a - s) / 2) ^ (2 * K) ≤ ‖h z * e z‖
```

* `le_norm_mul_of_sphere`: the one-variable heart of the lower bound. A lower bound on the unit circle for `g φ`
  (`φ` a unit) propagates to the closed annulus `a ≤ |w| ≤ 1`, losing a factor `((a − s)/2)^d`.
* `zeroCount_snd_eq_of_annulus`: the slice count of `H(c, ·)` is constant for `c` in the annulus where `H` is
  zero-free on the product of annuli.
* `lemma4_corner`: extends `lemma4_strong`'s lower bound from `T²` to the closed corner `{a ≤ |z_i| ≤ 1}`.
  **This replaces README §3.7's "maximum principle for `1/(h e_n)` on the product of annuli (four boundary tori)"**
  (see S1).
* `le_norm_mul_of_corner`: `lemma4_corner` transported to radius `ρ` for `h` zero-free on `corner s`. The constant
  `c ((a − s)/2)^{2K}` does not depend on `ρ`, which is what the limit needs.

**Removed after reconciliation with M09/M10.** A first version of this scaffold contained `exists_unit_limit`,
`zeroCount_comp_ofReal_mul`, `torusAverage_comp_ofReal_mul`, `lemma4_dilate` and `isRadiusCurve_affine`. They are now
`Theorem1Prime.exists_limit_unit`, `Theorem1Prime.zeroCount_comp_mul`, `Theorem1Prime.torusAverage_comp_dilate`,
`Theorem1Prime.exists_unit_polydisc` combined with `le_norm_mul_of_corner`, and `Theorem1.isRadiusCurve_rudinRadius`.

---

## 3. Detailed proofs

Notation: `‖z‖ = max ‖z.1‖ ‖z.2‖` on `ℂ × ℂ` (`Prod.norm_def`), so `z ∈ ball 0 R ↔ ‖z.1‖ < R ∧ ‖z.2‖ < R`
(`mem_ball_zero_iff`, `Prod.norm_def`, `max_lt_iff`) and similarly for `closedBall` with `≤`.

### 3.1 `isPreconnected_annulus`

1. If `R ≤ s` the set is empty (`isPreconnected_empty` after `Set.eq_empty_of_forall_notMem`). Otherwise:
2. The set equals the image of `Ioo s R ×ˢ sphere (0 : ℂ) 1` under `p ↦ (p.1 : ℂ) * p.2` (as a map
   `ℝ × ℂ → ℂ`). `⊆` of the image: `‖t * u‖ = |t| * 1 = t` for `t > s ≥ 0`. `⊇`: for `w` in the annulus,
   `‖w‖ > 0`, take `p = (‖w‖, w / ‖w‖)`; `‖w‖ * (w / ‖w‖) = w` (`mul_div_cancel₀`, `Complex.ofReal_ne_zero`).
3. `isPreconnected_Ioo.prod (isPreconnected_sphere (by simp [Complex.rank_real…]) 0 1)` — the rank hypothesis is
   `1 < Module.rank ℝ ℂ`; use `Complex.finrank_real_complex` (`= 2`) and `Module.finrank_eq_rank`; then
   `IsPreconnected.image` with `ContinuousOn` of `fun p ↦ (p.1 : ℂ) * p.2` (`by fun_prop`).

### 3.2 `pow_sub_le_norm_eval`

1. `hsplit : P.Splits := IsAlgClosed.splits P` (in this Mathlib `Polynomial.Splits` is a one-argument predicate,
   `Algebra/Polynomial/Splits.lean`).
2. `P.eval w = (P.roots.map (w - ·)).prod` (`Polynomial.Splits.eval_eq_prod_roots_of_monic hsplit hP w`).
3. `‖·‖` of the product `= (P.roots.map (fun α ↦ ‖w - α‖)).prod` (`Multiset.norm_prod`, `Multiset.map_map`).
4. Each factor `‖w - α‖ ≥ ‖w‖ - ‖α‖ ≥ ‖w‖ - s ≥ 0` (`norm_sub_norm_le`, `hroots`).
5. `(‖w‖ - s) ^ card ≤ prod` for a multiset of reals all `≥ ‖w‖ - s ≥ 0`: induction on `P.roots`
   (`Multiset.induction_on`; step `mul_le_mul` with nonnegativity, `pow_succ`). (`Multiset.pow_card_le_prod` does
   not apply: `ℝ` is not an ordered monoid under multiplication.) Finally
   `card (P.roots.map _) = card P.roots = P.natDegree` (`Multiset.card_map`, `hsplit.natDegree_eq_card_roots`).

### 3.3 `le_norm_mul_of_sphere` (one-variable lower bound)

Set `ε := (a - s)/2`. Note `s < a ≤ ‖w‖ ≤ 1`, hence `s < 1`, `0 < ε`, `ε ≤ 1/2 < 1`.
1. If `c ≤ 0`: the left side is `≤ 0 ≤ ‖·‖` (`mul_nonpos_of_nonpos_of_nonneg`, `pow_nonneg`). Assume `0 < c`.
2. `exists_eq_polynomial_mul (by linarith : s < R) hg hne` gives `P` monic, roots in
   `‖α‖ ≤ s`, `zeroCount g ρ = P.natDegree` for `ρ ∈ (s, R)`, and `e` holomorphic, zero-free on `ball 0 R` with
   `g = P.eval · e` there. With `ρ = 1`: `P.natDegree = zeroCount g 1 ≤ d`. Put `m := P.natDegree`.
3. `ψ := fun w ↦ e w * φ w`, holomorphic and zero-free on `ball 0 (min R R')` (`DifferentiableOn.mul`, `.mono`),
   and `g w * φ w = P.eval w * ψ w` on `ball 0 (min R R')` (`mul_assoc`).
4. On `‖w‖ = 1`: `‖P.eval w‖ ≤ 2 ^ m` (`norm_eval_le_two_pow hP (fun α hα ↦ (hroots α hα).trans hs1.le) hw`) and
   `‖P.eval w‖ > 0` (`pow_sub_le_norm_eval` gives `≥ (1 - s)^m > 0`). Hence
   `c ≤ ‖P.eval w‖ * ‖ψ w‖ ≤ 2^m ‖ψ w‖`, i.e. `‖(ψ w)⁻¹‖ ≤ 2^m / c`.
5. **Minimum principle.** `ψ⁻¹` is holomorphic on `ball 0 (min R R')` (`DifferentiableOn.inv`, zero-free), hence
   `DiffContOnCl ℂ ψ⁻¹ (ball 0 1)` (`DifferentiableOn.diffContOnCl_ball` with `closedBall 0 1 ⊆ ball 0 (min R R')`).
   `Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball … (frontier_ball 0 one_ne_zero ▸ step 4)`
   gives `‖(ψ w)⁻¹‖ ≤ 2^m / c` on `closure (ball 0 1) = closedBall 0 1` (`closure_ball _ one_ne_zero`). So
   `c / 2^m ≤ ‖ψ w‖` for `‖w‖ ≤ 1`.
6. For our `w` (`a ≤ ‖w‖ ≤ 1`): `‖P.eval w‖ ≥ (‖w‖ - s)^m ≥ (a - s)^m` (`pow_sub_le_norm_eval`,
   `pow_le_pow_left₀`). So `‖g w * φ w‖ = ‖P.eval w‖ ‖ψ w‖ ≥ (a - s)^m · c / 2^m = c ε^m`.
7. `ε^m ≥ ε^d` since `0 < ε ≤ 1`, `m ≤ d` (`pow_le_pow_of_le_one`); multiply by `c > 0`.

### 3.4 `zeroCount_snd_eq_of_annulus` and `lemma4_corner`

**`zeroCount_snd_eq_of_annulus`.**
1. Let `A := {c : ℂ | s < ‖c‖ ∧ ‖c‖ < R}` and `N c := zeroCount (fun w ↦ H (c, w)) 1`.
2. *Local constancy.* Fix `c₀ ∈ A`. Apply `eventually_zeroCount_eq` to `H' := fun p ↦ H (p.2, p.1)` on
   `U := ball 0 R`, with `c₀` and `ρ₀ = 1`. `U` is open (`isOpen_ball`). `H'` is holomorphic: compose `hH` with
   `fun p ↦ (p.2, p.1)` (`differentiable_snd.prodMk differentiable_fst`); for `MapsTo` use `‖swap p‖ = ‖p‖`
   (`Prod.norm_def`, `max_comm`). The remaining hypotheses: `hsub : ‖w‖ ≤ 1 → (w, c₀) ∈ ball 0 R` (since `1 < R`,
   `‖c₀‖ < R`); `hne : ‖w‖ = 1 → H (c₀, w) ≠ 0` (from `hne` with `s < ‖c₀‖ < R`, `s < 1 < R`). Result:
   `∀ᶠ p in 𝓝 (c₀, 1), zeroCount (fun w ↦ H (p.1, w)) p.2 = N c₀`. Compose with the continuous map
   `c ↦ (c, (1 : ℝ))` (`Filter.Tendsto.eventually`, `Continuous.tendsto`, `continuous_id.prodMk continuous_const`)
   to get
   `∀ᶠ c in 𝓝 c₀, N c = N c₀`.
3. *Constancy.* Apply `IsPreconnected.constant_of_mapsTo (isPreconnected_annulus hs0)` with `T = univ ⊆ ℕ`
   (discrete). `ContinuousOn N A` comes from `ContinuousAt N c₀` for each `c₀ ∈ A`: use
   `continuousAt_const.congr` with the `EventuallyEq` of step 2 (`Filter.EventuallyEq.symm`), then
   `ContinuousAt.continuousWithinAt`.
   (Shortcut: `eventually_zeroCount_eq_snd` (`OneVar/LocalConstancy.lean`, available) does the swap of step 2.)

**`lemma4_corner`.** Put `ε := (a - s)/2`; from `s < a ≤ ‖z.1‖ ≤ 1`: `s < 1`.
1. *Step 1 (`|z₂| = 1`).* Claim: for every `w₂` with `‖w₂‖ = 1` and every `w₁` with `a ≤ ‖w₁‖ ≤ 1`,
   `c * ε^M ≤ ‖H (w₁, w₂) * E (w₁, w₂)‖`. Apply `le_norm_mul_of_sphere` with `g := fun w ↦ H (w, w₂)`,
   `φ := fun w ↦ E (w, w₂)`, `d := M`:
   - `g` holomorphic on `ball 0 R`: `hH.comp` with `w ↦ (w, w₂)` (`DifferentiableOn.comp`,
     `(differentiable_id.prodMk (differentiable_const _))`, `MapsTo`: `‖(w, w₂)‖ < R` as `‖w₂‖ = 1 < R`);
   - zero-free on `s < ‖w‖ < R`: `hne` with `s < 1 = ‖w₂‖ < R`;
   - `zeroCount g 1 ≤ M`: `hM (1, w₂)` (in `torus 1 1`: `‖(1:ℂ)‖ = 1`), `Nat.le_of_add_right_le`;
   - `φ` holomorphic, zero-free on `ball 0 R'` (`‖w₂‖ = 1 < R'`);
   - `hc`: for `‖w‖ = 1`, `(w, w₂) ∈ torus 1 1`.
2. *Step 2.* Fix `z` as in the statement; `g := fun w ↦ H (z.1, w)`, `φ := fun w ↦ E (z.1, w)`, `d := M`,
   constant `c₁ := c * ε^M`:
   - holomorphy and zero-freeness as in step 1 (now `s < a ≤ ‖z.1‖ ≤ 1 < R`);
   - `zeroCount g 1 ≤ M`: `zeroCount_snd_eq_of_annulus` with `c = z.1`, `c' = z.1 / ‖z.1‖` (norm `1`;
     `‖z.1‖ ≥ a > s ≥ 0` so `≠ 0`; `norm_div`, `norm_norm`… use `Complex.norm_div`, `Complex.norm_real`),
     then `hM (z.1 / ‖z.1‖, 1)` and `Nat.le_of_add_left_le`;
   - `hc`: for `‖w‖ = 1`, step 1 with `w₂ = w`, `w₁ = z.1`.
   Result: `c₁ * ε^M = c * ε^(2M) ≤ ‖H z * E z‖` (`pow_add`, `two_mul`, `mul_assoc`; rewrite `z = (z.1, z.2)`).

### 3.5 `le_norm_mul_of_corner` (transport to radius `ρ`)

Notation: `D := Theorem1Prime.dilate ρ ρ` (`D w = (ρ w.1, ρ w.2)`, `Theorem1Prime.dilate_apply`), `ρ > 0`
(from `hs`, `hsρ`).
1. If `c ≤ 0` the claim is trivial (`mul_nonpos_of_nonpos_of_nonneg`, `pow_nonneg`, `norm_nonneg`). Assume `0 < c`.
2. `H := h ∘ D`, `E := e ∘ D`, `R := ρ⁻¹` (`1 < R`: `one_lt_inv₀`), `R'_E := ρ' / ρ` (`1 < R'_E`: `one_lt_div`),
   `s_H := s / ρ` (`0 ≤ s_H`).
3. Hypotheses of `lemma4_corner`:
   - `hH`: `Theorem1Prime.differentiableOn_comp_dilate hh hρ hρ (R * ρ ≤ 1)` (here `R ρ = 1`).
   - `hne`: for `s_H < ‖w_i‖ < R`, `s < ρ ‖w_i‖ = ‖(D w)_i‖ < 1`, so `D w ∈ corner s`. Use `norm_mul`,
     `Complex.norm_real`, `Real.norm_of_nonneg`, `div_lt_iff₀`, `lt_inv_mul_iff₀`.
   - `hM`: for `z ∈ torus 1 1`, `zeroCount (fun w ↦ H (w, z.2)) 1 = zeroCount (fun w ↦ h (w, ρ z.2)) ρ` by
     `Theorem1Prime.zeroCount_comp_mul (g := fun w ↦ h (w, ρ * z.2)) hρ 1` and `mul_one`; similarly for the second
     slice. `D z ∈ torus ρ ρ`; apply `hK (D z)`.
   - `hE`: `he.comp` with `D` (differentiable: `Theorem1Prime.differentiable_dilate`), `MapsTo`: `‖w_i‖ < ρ'/ρ ⇒
     ‖ρ w_i‖ < ρ'`. Zero-free likewise.
   - `hc`: for `w ∈ torus 1 1`, `D w ∈ torus ρ ρ` and `H w * E w = h (D w) * e (D w)`.
4. `w := Theorem1Prime.dilate ρ⁻¹ ρ⁻¹ z`. Then `a/ρ ≤ ‖w_i‖ ≤ 1` and `D w = z` (`Theorem1Prime.dilate_dilate_inv`), so
   `H w * E w = h z * e z`. `lemma4_corner … (a := a/ρ) (div_lt_div_of_pos_right ha hρ)` gives
   `c ((a/ρ − s/ρ)/2)^{2K} ≤ ‖h z * e z‖`.
5. `(a − s)/2 ≤ (a/ρ − s/ρ)/2 = (a − s)/(2ρ)`, because `0 < a − s` and `ρ ≤ 1` (`le_div_self`, `sub_div`). Then
   `pow_le_pow_left₀` and `mul_le_mul_of_nonneg_left` (`0 < c`) finish.

### 3.6 `rudin`

1. `r₀ := max r 0` (`0 ≤ r₀ < 1`; `corner r₀ ⊆ corner r`, so `h ≠ 0` on `corner r₀`), `b := (1 + r₀)/2`
   (`r₀ < b < 1`), `η := Theorem1.rudinRadius r` (`η t = b + (1 − r₀) t / 2`).
   `hη := Theorem1.isRadiusCurve_rudinRadius hr`, `hE := Theorem1.avoidsTori_rudinRadius hr hne`.
2. `lemma1 hh hη hE` gives `M N`. For every `t ∈ Ico 0 1` and `z ∈ torus (η t) (η t)` (contained in the
   neighbourhood `U`) the two slice counts at radius `η t` are `M` and `N`. `lemma2 hh hη hE` gives `A` with
   `torusAverage (log ‖h ·‖) (η t) (η t) ≤ A` for all `t ∈ Ico 0 1`. Use the **first** conjunct at `t = t n`, since
   `ρ n = η (t n)`. It is also the half M10 uses, so it is less likely to change in review. Put `K := M + N`.
3. `t n := 1 − 1/(n+2) ∈ Ico 0 1`, `ρ n := η (t n)`. Then `b ≤ ρ n < 1` (unfold `rudinRadius`, `nlinarith`) and
   `ρ n → 1`: `t n → 1` (`tendsto_one_div_add_atTop_nhds_zero_nat` shifted, `Tendsto.const_sub`), then continuity of
   the affine `η` (`Continuous.tendsto`, `η 1 = 1` by `ring`).
4. **Units.** For each `n`, `Theorem1Prime.exists_unit_polydisc hh (ρ₁ = ρ₂ = ρ n) (s := r₀ / ρ n)
   (R := (ρ n)⁻¹)`. Side conditions: `0 < ρ n`; `0 ≤ r₀/ρ n < 1`; `1 < (ρ n)⁻¹`; `(ρ n)⁻¹ * ρ n ≤ 1` (equality);
   `hne`: `r₀/ρ n < ‖w_i‖ < (ρ n)⁻¹` gives `dilate (ρ n) (ρ n) w ∈ corner r₀`; `hM` from step 2 with `t = t n`.
   `choose R' hR' e he he0 hup hlow hlog using …` gives `R' n > 1` and `e n`, holomorphic and zero-free on
   `polydisc (R' n * ρ n) (R' n * ρ n)`, with `‖h z * e n z‖ ≤ 2^K` for `‖z_i‖ ≤ ρ n`,
   `(1 − r₀/ρ n)^K ≤ ‖h z * e n z‖` on `torus (ρ n) (ρ n)`, and `log ‖e n 0‖ = −torusAverage … (ρ n) (ρ n)`.
5. **Limit.** `𝒰 := Ultrafilter.of (atTop : Filter ℕ)`, `h𝒰 := Ultrafilter.of_le _`.
   `Theorem1Prime.exists_limit_unit 𝒰 h𝒰 hh (r₁ := ρ) (r₂ := ρ)` takes:
   - `ha` from `corner r₀` (`torus_subset_corner`, or directly);
   - `he n` by `.mono` (`polydisc (ρ n) (ρ n) ⊆ polydisc (R' n * ρ n) (R' n * ρ n)`, as `R' n > 1`);
   - `he0`;
   - `hbd` from `hup` (`<` implies `≤`);
   - `hA` from `hlog` and step 2 at `t = t n` (`neg_le_neg`).
   It returns `g`, holomorphic and zero-free on `D²`, with `‖h g‖ ≤ 2^K` and
   `hlim : ∀ z ∈ D², Tendsto (fun n ↦ e n z) 𝒰 (𝓝 (g z))`.
6. `f := fun z ↦ h z * g z`. `IsBoundedHolomorphicOn f D²`: `hh.mul hg`, bound `2^K`. `SameDivisorOn f h D²`:
   witness `g` (`mul_comm`).
7. **Lower bound.** `r' := b < 1` and `c := ((1 − r₀)/(1 + r₀))^K * ((1 − r₀)/4)^(2K) > 0`. Fix `z ∈ corner b`.
   - Eventually in `atTop`, `‖z.1‖ ≤ ρ n` and `‖z.2‖ ≤ ρ n` (`ρ n → 1 > ‖z_i‖`, `tendsto_order`).
   - For such `n`, `le_norm_mul_of_corner hh (s := r₀) (ρ := ρ n) (ρ' := R' n * ρ n) … (c := (1 − r₀/ρ n)^K)
     (a := b)` gives `(1 − r₀/ρ n)^K ((b − r₀)/2)^{2K} ≤ ‖h z * e n z‖`. Here `he`, `he0` hold on
     `ball 0 (R' n ρ n) = polydisc (R' n ρ n) (R' n ρ n)` (`ext`, `mem_polydisc`, `mem_ball_zero_iff`,
     `Prod.norm_def`, `max_lt_iff`), `(b − r₀)/2 = (1 − r₀)/4`, and
     `(1 − r₀)/(1 + r₀) = 1 − r₀/b ≤ 1 − r₀/ρ n` (`div_le_div_of_nonneg_left`, `b ≤ ρ n`).
   - So `c ≤ ‖h z * e n z‖` eventually in `atTop`, hence in `𝒰` (`Filter.Eventually.filter_mono h𝒰`).
   - `ge_of_tendsto ((tendsto_const_nhds.mul (hlim z _)).norm)` gives `c ≤ ‖f z‖`.

### 3.7 `prop2_core`

1. Unpack `hX' : F′ = g′ h′` (`g′` holomorphic, zero-free on `D²`) and `hhb : h` holomorphic, `‖h‖ ≤ C_h`.
2. `rudin hF'' hr hF''r` gives `f₂` with `‖f₂‖ ≤ C₂`, `f₂ = g₁ F″` (`g₁` unit) (ignore its lower bound).
   `rudin hh'' hr hh''r` gives `h₂` with `h₂ = g₃ h″` (`g₃` unit), `‖h₂‖ ≤ C₃`, and `r' < 1`, `c > 0`,
   `c ≤ ‖h₂ z‖` on `corner r'`.
3. `f := fun z ↦ f₂ z * h' z * (g₃ z)⁻¹` — **not** the literal quotient `f₂ h / h₂`, which is not defined (as a
   holomorphic function) where `h₂ = 0`; on `corner r'` both agree: `h₂ ≠ 0` there, so `h″ = h₂/g₃ ≠ 0` and
   `f₂ h / h₂ = f₂ h′ h″ / (g₃ h″) = f`. Holomorphic on `D²`: `DifferentiableOn.mul`, `.inv` (`g₃ ≠ 0`).
4. Bound on `corner r'` (`⊆ D²`): `‖f z‖ = ‖f₂ z‖ ‖h z‖ / ‖h₂ z‖ ≤ C₂ C_h / c` (rewrite `f z * h₂ z = f₂ z * h z`
   using `hh z`, then `le_div_iff₀`). Need `C₂, C_h ≥ 0` (from the bounds at any point, e.g. `0 ∈ D²`).
5. `norm_le_of_forall_mem_corner hf hr' …` (f holomorphic on `D²`, bounded on `corner r'`, `r' < 1`) gives `‖f‖ ≤ C₂ C_h / c` on
   `D²`.
6. `SameDivisorOn f F`: witness `u := fun z ↦ g₁ z * (g₃ z)⁻¹ * (g′ z)⁻¹` (holomorphic, zero-free), and
   `f = f₂ h′ g₃⁻¹ = g₁ F″ h′ g₃⁻¹`, `F = F′ F″ = g′ h′ F″`, so `f = u F` (`field_simp`/`ring` with `g′ ≠ 0`,
   `g₃ ≠ 0`).

### 3.8 `theorem3_core`

1. `η := Theorem1.rudinRadius r`, `hη := Theorem1.isRadiusCurve_rudinRadius hr`. For `t ∈ Ico 0 1`,
   `η t ∈ [(1 + max r 0)/2, 1)`; in particular `r < η t < 1` (unfold `rudinRadius`, `le_max_left`, `nlinarith`).
2. `AvoidsTori F″ η η`: for `z ∈ torus (η t) (η t)`, `‖z.1‖ = ‖z.2‖ = η t`, so `z ∈ ball 0 1`
   (`mem_ball_zero_iff`, `Prod.norm_def`), `r < ‖z.1‖` and `‖z.1‖ = ‖z.2‖`; apply `hF''Δ`.
3. `theorem1 hF'' hη hE` gives `f₂`, bounded holomorphic, with `f₂ = g₁ F″` (`g₁` a unit).
4. `f := fun z ↦ f₂ z * h z`. It is bounded (`‖f₂‖ ‖h‖ ≤ C₂ C_h`) and holomorphic (`.mul`).
5. `SameDivisorOn f (fun z ↦ F z * h'' z)`: witness `u := fun z ↦ g₁ z * (g′ z)⁻¹`, holomorphic and zero-free
   since `g′` is. Check that `f = f₂ h = g₁ F″ h′ h″` and `u · (F h″) = g₁ g′⁻¹ · g′ h′ F″ h″ = g₁ h′ F″ h″`
   (`field_simp`, `ring`). (The paper's `X ≤ div f`, i.e. `DivisorLEOn F f`, follows with the witness `u h″`.)

---

## 4. Lean proof plan

### 4.1 Order and sizes (estimates)

| Declaration | Lines | Risk |
|---|---|---|
| `isPreconnected_annulus` | 20 | low (needs the rank of `ℂ` over `ℝ` for `isPreconnected_sphere`) |
| `pow_sub_le_norm_eval` | 25 | low (find the current `Splits` API names) |
| `le_norm_mul_of_sphere` | 70 | medium (minimum principle via `norm_le_of_forall_mem_frontier_norm_le`) |
| `zeroCount_snd_eq_of_annulus` | 45 | medium (swap; local constancy gives continuity into `ℕ`) |
| `lemma4_corner` | 60 | low once the two above exist |
| `le_norm_mul_of_corner` | 70 | medium (dilation bookkeeping, many small norm facts) |
| `rudin` | 120 | medium (`choose` over `n`, filters, the uniform constant) |
| `prop2_core` | 60 | low |
| `theorem3_core` | 45 | low |
| **Total** | **≈ 515** | |

### 4.2 Small helpers the implementer will want

Check `Basic.lean` (M00) first; most of these are there, once it can be imported:
- `mem_ball_zero_iff_prod` (`Basic`): `z ∈ ball (0 : ℂ × ℂ) R ↔ ‖z.1‖ < R ∧ ‖z.2‖ < R`, plus the `closedBall` version.
- `differentiableOn_slice_fst/snd`, `differentiableOn_comp_swap`, `preimage_swap_ball` (`Basic`).
- `corner_anti`, `torus_subset_corner` (`Basic`).
- (Planned helpers `polydisc_self` and `norm_ofReal_mul` were not needed: `norm_dilate` and `mem_polydisc`
  cover them, see Implementation notes.)

### 4.3 Risky steps

1. The **minimum principle** (step 5 of §3.3). `Complex.norm_le_of_forall_mem_frontier_norm_le` needs
   `DiffContOnCl ℂ ψ⁻¹ (ball 0 1)`; get it from `DifferentiableOn.diffContOnCl_ball` with
   `closedBall 0 1 ⊆ ball 0 (min R R')`.
2. **`choose` in `rudin`** produces dependent functions `R' n`, `e n`. `le_norm_mul_of_corner` takes its point `z`
   and its constants as arguments, so it can be applied after `choose`.
3. **Dependence on M09/M10 helper statements.** `rudin` uses `Theorem1Prime.exists_unit_polydisc` and
   `Theorem1Prime.exists_limit_unit` (M09) and the `Theorem1.rudinRadius` lemmas (M10), which are now frozen.
   If their shape changes in review, only steps 4–5 of §3.6 change. What `rudin` needs from the limit lemma is: a
   holomorphic unit `g` on `D²` with `‖h g‖ ≤ B`, and *pointwise convergence along a filter finer than `atTop`*, so
   that the corner lower bound transfers.

---

## 5. Notebook items

* **G1 (H4). p. 345, TeX 1154–1157. "moreover `1/h₂` is bounded in a neighbourhood of `Tⁿ`".** The lower bound
  is not part of Rudin's theorem as quoted on p. 327 (TeX 109–118). It is true (it holds for Rudin's construction,
  and here it is proved for `n = 2` as part of `rudin`: the dilated solutions satisfy
  `|h e_n| ≥ (1 − r₀/ρ_n)^K ((b − r₀)/2)^{2K}` on `{b ≤ |z_i| ≤ ρ_n}`, uniformly in `n`). For `n ≥ 3` it is cited.
  It is needed for `f = f₂h/h₂ ∈ H^∞`.
* **G2. p. 345, TeX 1158–1161.** `f = f₂h/h₂` is holomorphic on `Dⁿ` only because `h/h₂ = h′·(h″/h₂)` and
  `h″/h₂` is a unit (`Z(h₂) = Y″ = Z(h″)` with multiplicities); "bounded" uses `|f| ≤ ‖f₂‖‖h‖/c` near `Tⁿ`
  *and* the maximum principle "bounded near `Tⁿ` ⇒ bounded on `Dⁿ`" (here `norm_le_of_forall_mem_corner`), which
  the paper does not mention. In Lean `f := f₂·h′·g₃⁻¹`.
* **G3 (H2). p. 345, TeX 1165–1168.** The proof of Theorem 3 splits `X` according to components meeting
  "`Δ ∩ ϑ(T²)`", but no `ϑ(T²)` appears in Theorem 3; `Δ_r` is meant. `X″ = (m_k, C_k)` reuses `C_k` (components of
  `Y′` in the proof of Proposition 2). Applying Theorem 1 to `X″` requires choosing `η₁ = η₂ = η : [0,1) → (r, 1)`
  (implicit; here `η t = r₁ + (1 − r₁)t`, `r₁ = (max r 0 + 1)/2`).
* **G4. p. 329, TeX 248–250, "`X ∩ ϑ(Tⁿ) = Y ∩ ϑ(Tⁿ)`".** For divisors this must mean equality of the
  divisors restricted to the open set `ϑ(Tⁿ)` (supports *and* multiplicities). Set equality of supports is not
  enough for the proof (`X′ = Y′` with multiplicities is used in `Z(f) = X″ + Y′ = X`), and with only set
  equality the statement is unclear (`X′` would have multiplicities `m_k ≠ n_k`; possibly infinitely many
  components). Our encoding: `SameDivisorOn F′ h′`.
* **G5. p. 330, TeX 257–259, "`X|_{Δ_r} = Y|_{Δ_r}`".** `Δ_r` is a real hypersurface, not an open set, so the
  restriction of a divisor to it is not standard. Possible readings: (i) `Supp X ∩ Δ_r = Supp Y ∩ Δ_r`;
  (ii) (i) plus equality of multiplicities at the points of `Δ_r`; (iii) equality on a neighbourhood of `Δ_r`
  (too strong: then it is a Proposition 2-type hypothesis). The proof needs (ii): "`X ⊂ Z(f)`" with multiplicities
  requires `m_k ≤` the multiplicity of `A_k = Y_k` in `Y`, and since `Δ_r` is not compact there may be infinitely
  many components meeting it, so a power `h^p` cannot repair multiplicities. Amar's example (M12) satisfies (iii).
* **G6. p. 346, TeX 1172–1176, "the intersection with `Δ` must be a curve `γ_k`. It can not be a point because
  `{1 > |z₁| > |z₂|}` and `{1 > |z₂| > |z₁|}` are pseudoconvex domains."** The correct argument: `log|z₁| − log|z₂|`
  is pluriharmonic off the axes; restricted to (the normalization of) an irreducible curve `A_k` it is harmonic;
  if `A_k ∩ Δ` contained an isolated point `p` (with `A_k` locally on one side) this harmonic function would have
  a local extremum at `p` without being constant. Hence `A_k ∩ Δ` is either `A_k` (if `A_k ⊂ Δ`, e.g.
  `{z₁ = z₂}`) or a real-analytic set without isolated points near regular points. Points of `A_k` on the axes
  (`z₁ = 0` or `z₂ = 0`) are outside `Δ_r` for `r ≥ 0`. "Pseudoconvex" is a loose name for this (Levi-flatness of
  `Δ`). Not formalized.
* **G7. p. 346, TeX 1176–1178, "`γ_k` is a determinant set in `Y_k`, so `A_k = Y_k`".** Uses: (a) `γ_k ⊂ Y` gives a
  component `Y_k` containing infinitely many points of `γ_k` accumulating at a regular point of `A_k`
  (a component-by-component matching does not follow from set equality alone); (b) the identity theorem for
  irreducible analytic curves. Not formalized; replaced by the hypothesis `SameDivisorOn F′ h′`.
* **G8. p. 345, TeX 1150–1152, "they coincide on `ϑ(Tⁿ)`. As this is an open set, they coincide along the whole
  `Dⁿ`".** Identity theorem for irreducible components (an irreducible analytic set is determined by any non-empty
  relatively open subset). Not formalized (hypothesis `SameDivisorOn F′ h′` on `D²`).
* **G9. Proposition 2 for `n ≥ 3`** needs Rudin's theorem in `Dⁿ` with the lower bound (G1); Rudin's theorem in
  `Dⁿ` is only cited ([Ru1]); the paper's own method gives only `n = 2` (Remark 2 after Theorem 1). Not formalized.
* **G10. Remark 1 after Theorem 3, p. 330, TeX 267–269.** No proof is given. The proof of Theorem 3 adapts to
  `S_α = {|z₁| + (α − 1)|z₂| = α}` as far as Theorem 1 is concerned (`η₁ = α + (1 − α)η₂`), but **the "curve, not a
  point" step (G6) fails as printed for `α ∈ (0, 1)`**: with `ρ = |z₁| − (1 − α)|z₂| − α`, on the complex tangent
  space (`|v₁| = (1 − α)|v₂|`) the Levi form is `(1 − α)|v₂|²/4 · ((1 − α)/|z₁| − 1/|z₂|) < 0` on `S_α` (since
  `|z₁| = α + (1 − α)|z₂| > (1 − α)|z₂|`), so `{ρ > 0}` is strictly pseudoconvex along `S_α` and a complex curve
  can lie in `{ρ ≤ 0}` touching `S_α` at a single point (e.g. a suitably bent complex tangent line). The
  pseudoconvexity of `{ρ > 0}` (its logarithmic image `{x > log(α + (1 − α)e^y)}` is convex) does not prevent
  this; the other side `{ρ < 0}` is not pseudoconvex. So the printed argument does not cover Remark 1 for
  `α > 0`. This is a gap in the argument, not a counterexample to the Remark. Not formalized. (α = 0 is `Δ`:
  Levi-flat, both sides pseudoconvex.)
* **G11. p. 346, Theorem 3, components meeting `Δ_r`.** The proof should also note that the components of `X″`
  avoid `Δ_r` *as a set*, so `Supp X″` avoids the tori `|z₁| = |z₂| = η(t)`, which is the hypothesis of Theorem 1.
  Immediate; recorded for completeness.
* **S1 (divergence from README §3.7).** The README proposed the maximum principle for `1/(h e_n)` on the product
  of annuli `{r' ≤ |z_i| ≤ r_n}` with its four boundary tori. `lemma4_strong` bounds `|H E|` from below only on
  `T²`; nothing controls the mixed tori `T_a × T_1`, `T_1 × T_a` or the inner torus `T_a × T_a` (Harnack reaches
  only polydiscs of radius `< ρ_n` in *both* variables). We replace it by `lemma4_corner`: factor each slice
  `H(·, z₂) = P e` (`exists_eq_polynomial_mul`), apply the *minimum principle* to the unit `e·E(·, z₂)` on the
  closed disc and the lower bound `|P(w)| ≥ (|w| − s)^{deg P}`, once in each variable; the second step uses the
  constancy of the slice count over an annulus (`zeroCount_snd_eq_of_annulus`).
* **S2.** The counts `M, N` and the torus-mean bound needed for the dilations in `rudin` are not re-proved. They
  come from `lemma1` and `lemma2` applied to the curve `Theorem1.rudinRadius r` (README §3.6). The dilated
  `lemma4_strong` and the limit come from M09 (`exists_unit_polydisc`, `exists_limit_unit`).
* **D1.** `prop2_core`/`theorem3_core` take the decomposition into components as hypotheses (explicit
  factorizations); `prop2_core` is for `n = 2` only.

## Implementation notes

All declarations of `SectionIII.lean` are proved, following §3 closely. Deviations:

* `theorem3_core` concludes `SameDivisorOn f (fun z ↦ F z * h'' z)` (fix (B) of rv5); the witness is
  `g₁ / g′` and `f = f₂ h`. A variant `theorem3_core'` (the paper's wording) and
  `exists_mul_ne_zero_of_ne_zero` existed in the review stage and were removed in the quality pass.
* `zeroCount_snd_eq_of_annulus` uses `eventually_zeroCount_eq_snd` directly (no swap) and
  `IsPreconnected.constant_of_mapsTo` with `T = univ`; `hs0` is only used formally.
* New helpers: `diffOn_fst_ball`/`diffOn_snd_ball` (slices on `D_R`), `norm_dilate`,
  `zeroCount_slices_dilate`, `ne_zero_dilate` (shared by `le_norm_mul_of_corner` and `rudin`), and
  `exists_unit_corner_bound` (the per-radius unit with the corner lower bound,
  `exists_unit_polydisc` + `le_norm_mul_of_corner`, restricted to `polydisc ρ ρ`).
* `rudin` takes the radii `η (t n)` from `Theorem1.exists_seq_radii` (not `1 - 1/(n+2)`) and the
  ultrafilter `Ultrafilter.of atTop`; the lower-bound constant is
  `((1-r₀)/(1+r₀))^K ((1-r₀)/4)^{2K}` with `K = M + N`, `r' = (1+r₀)/2`.
* `prop2_core`: `f = f₂ h′ g₃⁻¹` as in §3.7 (the bound on `corner r'` is propagated by
  `norm_le_of_forall_mem_corner`); the lower bound of `rudin hF''` is not used.
