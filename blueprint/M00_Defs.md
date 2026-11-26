# M00 — Definitions, conventions, divisor encoding

Paper: pp. 327–328 (TeX 74–193), with the uses of the notions in Lemmas 1–2 (p. 331–333, TeX
310–479) and Theorem 1′ (p. 334, TeX 486–508). Lean files: `CharpentierOrtegaCerda/Defs.lean`
(coordinator-owned, not edited), `CharpentierOrtegaCerda/Basic.lean` (new, API of §4),
`CharpentierOrtegaCerda/OneVar/TorusMean.lean` (new, §4.7). Depends on: Mathlib only (`TorusMean`
also on M03 helpers). Used by: every module.

## 1. The paper's notions

Quotations from pp. 328, 331, 332 checked against the renders of PDF pages 2, 5, 6; the TeX and
the print agree (`fixed/SOURCE_DIFFERENCES.md`, "no mathematical difference"); Theorem 1′ (p. 334)
is quoted from the TeX.

1. **Divisors and `θ_E`** (p. 328, TeX 144–156): "P. Lelong proved that to each analytic set with
   multiplicities, i.e. to each divisor, `E` there is an associated `(1,1)` current
   `θ_E = i Σ θ_ij dξ_i ∧ dξ̄_j` which is positive and closed (i.e. `dθ_E = 0`), and showed that any
   solution `u` of (1) [`i∂∂̄u = θ`], with `θ = θ_E`, can be written as `u = log|f|`, where `f`
   vanishes exactly in `E` with the given multiplicities. Thus if we can find a solution `u` of (1)
   which is bounded from above, we have a bounded homomorphic [sic, holomorphic] function which
   defines the divisor `E`."
2. **`Supp E`** (TeX 155–156): "We will denote by `Supp E` the support of the associated `(1,1)`
   current `θ_E`." For `θ_E = [E]` this is the underlying analytic set `|E|`, i.e. the zero set of a
   defining function.
3. **Theorem 1** (p. 328, TeX 161–173): "Let `E` be an analytic subset of `D²` with multiplicities,
   i.e. a divisor in `D²`. Suppose that there exist two continuous functions `η₁, η₂ : [0,1) → [0,1)`,
   `lim_{t→1} η_i(t) = 1` such that `Supp E ∩ {(z₁,z₂) ∈ D² / |z₁| = η₁(t), |z₂| = η₂(t),
   t ∈ [0,1)} = ∅` then `E` is the divisor associated to a bounded holomorphic function in `D²`."
4. **Defining function** (proof of Lemma 1, p. 331, TeX 323–325): "As `E` is a divisor in `D²`,
   there is an holomorphic function `h`, such that defines `E`, i.e. `i∂∂̄ log|h| = θ`."
5. **Slice masses as zero counts** (TeX 325–338): "Let `n₁(z₁,t)` be the number of zeros of `h` in
   the disc `{ξ₁ = z₁, |ξ₂| < η₂(t)}`. By the argument principle
   `n₁(z₁,t) = (2πi)⁻¹ ∫_{|ξ₂|=η₂(t)} h_{z₂}/h dξ₂ = ∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂)`", and similarly
   `n₂(z₂,t) = ∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂)`.
6. **Torus means** (proof of Lemma 2, p. 332, TeX 378–383): "Let `f` be an holomorphic function
   such that it defines the divisor `E`, i.e. `θ = i∂∂̄ log|f|`, by [Ch1], it suffices to prove that
   `sup_{r<1} ∫_{T_r × T_r} log|f| dσ < +∞`", `dσ` the normalized Haar measure of the torus;
   Jensen's formula (2) (TeX 386–388) for circle means.
7. **Theorem 1′** (p. 334, TeX 486–508): conditions on the tori `T_{r_n^1} × T_{r_n^2}` and on the
   slice masses `∫_{|ξ₁|<r_n^1} θ₁₁(ξ₁, z₂) + ∫_{|ξ₂|<r_n^2} θ₂₂(z₁, ξ₂) ≤ M`.

## 2. Formal definitions (verbatim from `Defs.lean`) and why they are faithful

```lean
def torus (r₁ r₂ : ℝ) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ = r₁ ∧ ‖z.2‖ = r₂}
```
`T_{r₁} × T_{r₂}`; `torus 1 1 = T²`. Empty if a radius is negative; `{0} × T_{r₂}` if `r₁ = 0`.

```lean
def corner (r : ℝ) : Set (ℂ × ℂ) :=
  {z | r < ‖z.1‖ ∧ ‖z.1‖ < 1 ∧ r < ‖z.2‖ ∧ ‖z.2‖ < 1}
```
The neighbourhood `{r < |z₁| < 1, r < |z₂| < 1}` of `T²` in `D²` (Rudin varieties: zero-free corner).
Every neighbourhood of `T²` in `D²` contains a corner (compactness of `T²`); conversely a corner is
a relative neighbourhood of `T²` in `D̄²`. So "`E` does not meet a neighbourhood of `T²`" is
"`h ≠ 0` on some `corner r`".

```lean
def IsBoundedHolomorphicOn (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  DifferentiableOn ℂ f U ∧ ∃ C : ℝ, ∀ z ∈ U, ‖f z‖ ≤ C
```
`f ∈ H^∞(U)`. On open `U ⊆ ℂ²`, complex Fréchet differentiability = holomorphy (Osgood/Hartogs; M01).

```lean
def SameDivisorOn (f h : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ≠ 0) ∧ ∀ z ∈ U, f z = g z * h z
def DivisorLEOn (h f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, f z = g z * h z
```
*Faithfulness.* (a) **Every divisor of `D²` is principal**: `D²` is Stein and `H²(D², ℤ) = 0`, so the
second Cousin problem is solvable; a divisor `E = Σ m_j V_j` is `div(h)` for some `h ∈ O(D²)`, `h ≢ 0`
(used, not formalized — the paper uses it in Lemmas 1, 2, item 4 above). Conversely every `h ≢ 0`
defines a divisor. So quantifying over holomorphic `h` (with `h ≢ 0`, automatic under the
hypotheses of Theorem 1, which force `h ≠ 0` on the tori) is quantifying over divisors.
(b) **Same divisor ⇔ unit quotient**: the local rings `O_{ℂ²,z}` are UFDs; `div f = div h` near `z`
iff the germs differ by a unit; the local quotients `f/h` agree on the dense set `{h ≠ 0}` and glue
to a zero-free `g ∈ O(U)`. Conversely `f = g h`, `g` a unit, gives `div f = div h`. This is
`SameDivisorOn f h U`. With `θ_E = (i/π)∂∂̄ log|h|`: `u = log|f| = log|g| + log|h|` solves
`(i/π)∂∂̄u = θ_E` since `log|g|` is pluriharmonic; "`u` bounded above" is "`f` bounded". Hence the
conclusion of Theorem 1 is `∃ f, IsBoundedHolomorphicOn f D² ∧ SameDivisorOn f h D²`, and "a negative
solution `u` of `i∂∂̄u = θ_E`" (Theorem 1′) is `|f| ≤ 1 ∧ SameDivisorOn f h D²`.
(c) `DivisorLEOn h f U`: `div h ≤ div f` (with multiplicities) iff `h | f` in `O(U)` (same UFD
argument). Argument order: the *smaller* divisor comes first.
(d) `Supp E = {h = 0}` (Lelong–Poincaré: the support of `(i/π)∂∂̄ log|h|` is the zero set of `h`).

```lean
def zeroCount (g : ℂ → ℂ) (ρ : ℝ) : ℕ :=
  ∑ᶠ a ∈ ball (0 : ℂ) ρ, analyticOrderNatAt g a
```
*Faithfulness (slice masses).* Fix `z₂` with `g := h(·, z₂) ≢ 0`. The one-variable Lelong–Poincaré
formula `(1/2π) Δ log|g| = Σ_a d(a) δ_a` (`d(a)` = order of the zero) says that the restriction of
`θ_E = (i/π)∂∂̄ log|h|` to the line `{ξ₂ = z₂}`, i.e. `i θ₁₁(ξ₁, z₂) dξ₁ ∧ dξ̄₁ =
(1/2π) Δ₁ log|h(·, z₂)| dλ`, is `Σ d(a) δ_a`. Hence `∫_{|ξ₁|<ρ} θ₁₁(ξ₁, z₂)` — read as
`∫_{|ξ₁|<ρ} iθ₁₁ dξ₁ ∧ dξ̄₁` with `θ_E` the current of integration — equals
`zeroCount (fun w ↦ h (w, z₂)) ρ`. The masses `∫_{|ξ₂|<ρ} θ₂₂(z₁, ξ₂)` are
`zeroCount (fun w ↦ h (z₁, w)) ρ`. This is exactly the paper's identity `n₂ = ∫ θ₁₁` (item 5), which
holds literally only with this normalization.

*Normalization constants (N4–N6 of `fixed/SOURCE_DIFFERENCES.md`).* The paper writes `θ = i∂∂̄log|h|`
(TeX 324, 379) without the factor `1/π`, and uses "`∫θ_jj`" sometimes for `∫ iθ_jj dξ_j ∧ dξ̄_j`
(`= 2∫θ_jj dλ`), sometimes for `∫ θ_jj dλ`: then `∫θ₂₂ = π n₁` (N4), the Jensen formula (2) lacks a
factor `1/2π` (N5), and Lemma 4's chain switches conventions (N6). The constants are immaterial for
the paper (only finiteness is used). **The formalization has no currents, so no constant can go
wrong**: every slice mass is a `zeroCount` (an integer), every Jensen formula is stated with zero
counts (`circleAverage_log_norm_sub`: mean difference `= zeroCount · log(ρ'/ρ)`), and Lemma 3's
`(1/π)∫ log|1 − ξ₁z̄₁| θ₁₁` is written as `Σ_a d(a) log|z₁ − a|`.

```lean
def torusAverage (u : ℂ × ℂ → ℝ) (r₁ r₂ : ℝ) : ℝ :=
  Real.circleAverage (fun w₁ ↦ Real.circleAverage (fun w₂ ↦ u (w₁, w₂)) 0 r₂) 0 r₁
```
`∫_{T_{r₁}×T_{r₂}} u dσ` (normalized Haar measure). Faithful by Fubini whenever `u` is integrable on
the torus: for continuous `u` (`torusAverage_swap` below), and for `u = log|h|`, `h ≢ 0` holomorphic
(integrable on every torus — the psh fact discussed in §4.7).

```lean
structure IsRadiusCurve (η₁ η₂ : ℝ → ℝ) : Prop where
  continuousOn_fst : ContinuousOn η₁ (Ico 0 1)
  continuousOn_snd : ContinuousOn η₂ (Ico 0 1)
  mapsTo_fst : MapsTo η₁ (Ico 0 1) (Ico 0 1)
  mapsTo_snd : MapsTo η₂ (Ico 0 1) (Ico 0 1)
  tendsto_fst : Tendsto η₁ (𝓝[<] 1) (𝓝 1)
  tendsto_snd : Tendsto η₂ (𝓝[<] 1) (𝓝 1)

def AvoidsTori (h : ℂ × ℂ → ℂ) (η₁ η₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ z ∈ torus (η₁ t) (η₂ t), h z ≠ 0
```
Literal transcriptions of the hypotheses of Theorem 1 (`η_i : [0,1) → [0,1)` continuous,
`η_i(t) → 1`; `Supp E ∩ ⋃_t T_{η₁(t)} × T_{η₂(t)} = ∅`). The tori lie in `D²` since `η_i(t) < 1`.
Values of `η_i` outside `[0,1)` are irrelevant.

## 3. Pitfalls (conventions of the encoding)

1. **`Real.log 0 = 0`.** `log‖h z‖ = 0` at zeros of `h`, not `−∞`. Consequences: (i) the sub-mean
   value inequality fails at radius `0`: for `g = id`, `circleAverage (log‖g ·‖) 0 0 = log 0 = 0` but
   `= log r < 0` for `0 < r < 1`; every monotonicity statement must assume radii `> 0`;
   (ii) `torusAverage (log‖h‖) 0 0 = log‖h 0‖` is `0` when `h 0 = 0`; (iii) `log‖f g‖ = log‖f‖ + log‖g‖`
   needs `f, g ≠ 0` (`Real.log_mul`); identities such as `log|P(w)| = Σ log|w − a|` fail *at* the
   roots and only hold off them (use `Real.circleAverage_congr_codiscreteWithin` when the roots may lie
   on the circle).
2. **`finsum` conventions.** `∑ᶠ` over an infinite support is `0`. `zeroCount g ρ` is therefore `0`
   if `g` has infinitely many zeros in `D_ρ` — possible when `g` is holomorphic only on the open disc
   and the zeros accumulate at `|w| = ρ`. All counting lemmas assume `g` holomorphic on a
   neighbourhood of the closed disc, or a zero-free annulus.
3. **`analyticOrderNatAt`** is `(analyticOrderAt g a).toNat`: it is `0` when `g` is locally zero at
   `a` (order `⊤`) and `0` when `g` is not analytic at `a`. So `zeroCount 0 ρ = 0`; for a slice
   `h(·, z₂) ≡ 0` (the line `{ξ₂ = z₂}` is a component of `E`) the "slice mass" is meaningless and
   `zeroCount` returns `0`. Slices are only used where `h ≠ 0` somewhere on them. On the other hand,
   `analyticOrderNatAt g a = 0` whenever `g a ≠ 0`, *without* analyticity
   (`analyticOrderAt_eq_zero`): changing the radius across a zero-free annulus is purely
   combinatorial (`zeroCount_eq_of_forall_ne_zero`).
4. **`zeroCount` outside the domain.** `g : ℂ → ℂ` is arbitrary outside its domain of holomorphy;
   statements quantifying over all `a : ℂ` (e.g. `∀ a, P.rootMultiplicity a = analyticOrderNatAt g a`)
   are false (see M03, the contract `exists_eq_polynomial_mul`). Quantify over `a ∈ ball 0 R`.
5. **Radii.** `Real.circleAverage f c R` only depends on `|R|`, so
   `torusAverage u r₁ r₂ = torusAverage u |r₁| |r₂|` (`Real.circleAverage_abs_radius`), whereas `torus r₁ r₂ = ∅` for `r₁ < 0`.
   Radius `0`: `circleAverage f c 0 = f c` (`Real.circleAverage_zero`), so
   `torusAverage u 0 r₂ = circleAverage (u (0, ·)) 0 r₂` and `torusAverage u 0 0 = u 0`.
   `zeroCount g ρ = 0` for `ρ ≤ 0`.
6. **Integrability.** `Real.circleAverage` is `0` for non-integrable integrands
   (`Real.circleAverage.integral_undef`). Upper bounds `torusAverage u … ≤ C` therefore hold trivially
   in the non-integrable case only when `C ≥ 0`; lower bounds and equalities need integrability.
   For `log|g|`, `g` meromorphic on the circle: `MeromorphicOn.circleIntegrable_log_norm`. For the
   outer mean of a torus mean, integrability of `w₁ ↦ circleAverage (log‖h (w₁, ·)‖) 0 r₂` is easy
   when `h ≠ 0` on the torus (continuity, `continuousOn_circleAverage_fst`) and hard otherwise (§4.7).
7. **Sup norm.** `‖(z₁, z₂)‖ = max ‖z₁‖ ‖z₂‖`: `ball (0 : ℂ × ℂ) R = D_R × D_R`
   (`mem_ball_zero_iff_prod`; Mathlib `ball_prod_same`), the closed ball is the closed polydisc,
   and `thickening δ (K₁ ×ˢ K₂)` is a product of thickenings.
8. **Divisor `h ≡ 0`.** `SameDivisorOn f 0 U ↔ EqOn f 0 U`; the hypotheses of the main theorems
   exclude `h ≡ 0` (`h ≠ 0` on tori / corners).

## 4. Basic API (`CharpentierOrtegaCerda/Basic.lean`, imports `Defs`)

All statements compile (`lake build CharpentierOrtegaCerda.Basic`); copied verbatim from the Lean
file, each preceded by `-- ✓ proved` or `-- sorry` (proof indicated below, each 1–30 lines).

### 4.1 Sup norm
```lean
-- ✓ proved
theorem mem_ball_zero_iff_prod {z : ℂ × ℂ} {R : ℝ} :
    z ∈ ball (0 : ℂ × ℂ) R ↔ ‖z.1‖ < R ∧ ‖z.2‖ < R
-- ✓ proved
theorem mem_closedBall_zero_iff_prod {z : ℂ × ℂ} {R : ℝ} :
    z ∈ closedBall (0 : ℂ × ℂ) R ↔ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R
-- ✓ proved
theorem ball_zero_eq_prod (R : ℝ) : ball (0 : ℂ × ℂ) R = ball (0 : ℂ) R ×ˢ ball (0 : ℂ) R
```

### 4.2 Tori and corners
```lean
-- ✓ proved
theorem mem_torus {z : ℂ × ℂ} {r₁ r₂ : ℝ} : z ∈ torus r₁ r₂ ↔ ‖z.1‖ = r₁ ∧ ‖z.2‖ = r₂
-- ✓ proved
theorem torus_eq_prod (r₁ r₂ : ℝ) : torus r₁ r₂ = sphere (0 : ℂ) r₁ ×ˢ sphere (0 : ℂ) r₂
-- ✓ proved
theorem isCompact_torus (r₁ r₂ : ℝ) : IsCompact (torus r₁ r₂)
-- ✓ proved
theorem isClosed_torus (r₁ r₂ : ℝ) : IsClosed (torus r₁ r₂)
-- ✓ proved
theorem torus_nonempty {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) : (torus r₁ r₂).Nonempty
-- ✓ proved
theorem torus_subset_ball {r₁ r₂ R : ℝ} (h₁ : r₁ < R) (h₂ : r₂ < R) :
    torus r₁ r₂ ⊆ ball (0 : ℂ × ℂ) R
-- ✓ proved
theorem torus_subset_closedBall {r₁ r₂ R : ℝ} (h₁ : r₁ ≤ R) (h₂ : r₂ ≤ R) :
    torus r₁ r₂ ⊆ closedBall (0 : ℂ × ℂ) R
-- ✓ proved
theorem preimage_swap_torus (r₁ r₂ : ℝ) : Prod.swap ⁻¹' torus r₁ r₂ = torus r₂ r₁
-- sorry
theorem isOpen_corner (r : ℝ) : IsOpen (corner r)
-- ✓ proved
theorem corner_subset_ball (r : ℝ) : corner r ⊆ ball (0 : ℂ × ℂ) 1
-- ✓ proved
theorem corner_anti {r r' : ℝ} (h : r ≤ r') : corner r' ⊆ corner r
-- ✓ proved
theorem torus_subset_corner {r r₁ r₂ : ℝ} (h₁ : r < r₁) (h₁' : r₁ < 1) (h₂ : r < r₂)
    (h₂' : r₂ < 1) : torus r₁ r₂ ⊆ corner r
```
`isOpen_corner`: `corner r` is a finite intersection of preimages of open intervals under the
continuous maps `z ↦ ‖z.1‖`, `z ↦ ‖z.2‖`: `isOpen_lt continuous_const (continuous_norm.comp
continuous_fst)` etc., combined with `IsOpen.inter` (after `show corner r = {…} ∩ … `, 6 lines).

### 4.3 Slices and the swap
```lean
-- ✓ proved
theorem isOpen_slice_fst {U : Set (ℂ × ℂ)} (hU : IsOpen U) (c : ℂ) :
    IsOpen {w : ℂ | (w, c) ∈ U}
-- ✓ proved
theorem isOpen_slice_snd {U : Set (ℂ × ℂ)} (hU : IsOpen U) (c : ℂ) :
    IsOpen {w : ℂ | (c, w) ∈ U}
-- ✓ proved
theorem differentiableOn_slice_fst {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hh : DifferentiableOn ℂ h U) (c : ℂ) :
    DifferentiableOn ℂ (fun w ↦ h (w, c)) {w : ℂ | (w, c) ∈ U}
-- ✓ proved
theorem differentiableOn_slice_snd {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hh : DifferentiableOn ℂ h U) (c : ℂ) :
    DifferentiableOn ℂ (fun w ↦ h (c, w)) {w : ℂ | (c, w) ∈ U}
-- ✓ proved
theorem differentiableOn_comp_swap {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hh : DifferentiableOn ℂ h U) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ h z.swap) (Prod.swap ⁻¹' U)
-- ✓ proved
theorem preimage_swap_ball (R : ℝ) : Prod.swap ⁻¹' ball (0 : ℂ × ℂ) R = ball 0 R
```
Statements about second-variable slices follow from first-variable ones applied to
`fun z ↦ h z.swap` on `Prod.swap ⁻¹' U` (definitional: `(fun z ↦ h z.swap) (w, c) = h (c, w)`;
see `eventually_zeroCount_eq_snd` in `OneVar/LocalConstancy.lean`, a one-line term).

### 4.4 Bounded holomorphic functions and divisors
```lean
-- ✓ proved
theorem IsBoundedHolomorphicOn.differentiableOn {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf : IsBoundedHolomorphicOn f U) : DifferentiableOn ℂ f U
-- ✓ proved
theorem IsBoundedHolomorphicOn.mono {f : ℂ × ℂ → ℂ} {U V : Set (ℂ × ℂ)}
    (hf : IsBoundedHolomorphicOn f U) (hVU : V ⊆ U) : IsBoundedHolomorphicOn f V
-- ✓ proved
theorem isBoundedHolomorphicOn_of_norm_le {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} {C : ℝ}
    (hf : DifferentiableOn ℂ f U) (hC : ∀ z ∈ U, ‖f z‖ ≤ C) : IsBoundedHolomorphicOn f U
-- sorry
theorem IsBoundedHolomorphicOn.mul {f g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf : IsBoundedHolomorphicOn f U) (hg : IsBoundedHolomorphicOn g U) :
    IsBoundedHolomorphicOn (fun z ↦ f z * g z) U
-- ✓ proved
theorem SameDivisorOn.refl (f : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : SameDivisorOn f f U
-- ✓ proved
theorem SameDivisorOn.of_eqOn {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hfh : EqOn f h U) :
    SameDivisorOn f h U
-- sorry
theorem SameDivisorOn.symm {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hfh : SameDivisorOn f h U) :
    SameDivisorOn h f U
-- sorry
theorem SameDivisorOn.trans {f h k : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hfh : SameDivisorOn f h U)
    (hhk : SameDivisorOn h k U) : SameDivisorOn f k U
-- ✓ proved
theorem SameDivisorOn.mono {f h : ℂ × ℂ → ℂ} {U V : Set (ℂ × ℂ)} (hfh : SameDivisorOn f h U)
    (hVU : V ⊆ U) : SameDivisorOn f h V
-- sorry
theorem SameDivisorOn.mul {f₁ f₂ h₁ h₂ : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (h₁₁ : SameDivisorOn f₁ h₁ U) (h₂₂ : SameDivisorOn f₂ h₂ U) :
    SameDivisorOn (fun z ↦ f₁ z * f₂ z) (fun z ↦ h₁ z * h₂ z) U
-- sorry
theorem SameDivisorOn.unit_mul {f h g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, g z ≠ 0) (hfh : SameDivisorOn f h U) :
    SameDivisorOn (fun z ↦ g z * f z) h U
-- sorry
theorem SameDivisorOn.differentiableOn {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hfh : SameDivisorOn f h U) (hh : DifferentiableOn ℂ h U) : DifferentiableOn ℂ f U
-- ✓ proved
theorem SameDivisorOn.eq_zero_iff {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hfh : SameDivisorOn f h U) {z : ℂ × ℂ} (hz : z ∈ U) : f z = 0 ↔ h z = 0
-- ✓ proved
theorem SameDivisorOn.divisorLEOn {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hfh : SameDivisorOn f h U) : DivisorLEOn h f U
-- ✓ proved
theorem DivisorLEOn.refl (h : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : DivisorLEOn h h U
-- sorry
theorem DivisorLEOn.trans {h f k : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hhf : DivisorLEOn h f U)
    (hfk : DivisorLEOn f k U) : DivisorLEOn h k U
-- ✓ proved
theorem DivisorLEOn.mono {h f : ℂ × ℂ → ℂ} {U V : Set (ℂ × ℂ)} (hhf : DivisorLEOn h f U)
    (hVU : V ⊆ U) : DivisorLEOn h f V
```
Proofs: `symm`: take `g⁻¹` (`DifferentiableOn.inv hg hg0`), `h z = (g z)⁻¹ * f z` by `field_simp`.
`trans`: `g₁ * g₂` (`DifferentiableOn.mul`, `mul_ne_zero`, `mul_assoc`). `mul`: `g₁ * g₂`, `ring`.
`unit_mul`: `g * g₀`. `differentiableOn`: `(hg.mul hh).congr hfg`. `IsBoundedHolomorphicOn.mul`:
bound `max C₁ 0 * max C₂ 0` via `norm_mul`, `mul_le_mul`.

### 4.5 Zero counts
```lean
-- ✓ proved
theorem zeroCount_of_nonpos (g : ℂ → ℂ) {ρ : ℝ} (hρ : ρ ≤ 0) : zeroCount g ρ = 0
-- ✓ proved
theorem analyticOrderNatAt_eq_zero_of_ne_zero {g : ℂ → ℂ} {a : ℂ} (ha : g a ≠ 0) :
    analyticOrderNatAt g a = 0
-- ✓ proved
theorem zeroCount_eq_of_forall_ne_zero {g : ℂ → ℂ} {ρ ρ' : ℝ} (hρρ' : ρ ≤ ρ')
    (hne : ∀ w : ℂ, ρ ≤ ‖w‖ → ‖w‖ < ρ' → g w ≠ 0) : zeroCount g ρ' = zeroCount g ρ
-- ✓ proved
theorem zeroCount_eq_zero_of_forall_ne_zero {g : ℂ → ℂ} {ρ : ℝ}
    (hne : ∀ w : ℂ, ‖w‖ < ρ → g w ≠ 0) : zeroCount g ρ = 0
-- sorry
theorem zeroCount_congr {g g' : ℂ → ℂ} {ρ : ℝ} (hgg' : ∀ w : ℂ, ‖w‖ < ρ → g w = g' w) :
    zeroCount g ρ = zeroCount g' ρ
-- sorry
theorem zeroCount_mul_unit {g e : ℂ → ℂ} {ρ : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (he : DifferentiableOn ℂ e (ball 0 ρ)) (he0 : ∀ w ∈ ball (0 : ℂ) ρ, e w ≠ 0) :
    zeroCount (fun w ↦ e w * g w) ρ = zeroCount g ρ
-- sorry
theorem SameDivisorOn.zeroCount_slice_fst {f h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hh : DifferentiableOn ℂ h U) (hfh : SameDivisorOn f h U) {c : ℂ} {ρ : ℝ}
    (hsub : ∀ w : ℂ, ‖w‖ < ρ → (w, c) ∈ U) :
    zeroCount (fun w ↦ f (w, c)) ρ = zeroCount (fun w ↦ h (w, c)) ρ
```
`zeroCount_eq_of_forall_ne_zero` (proved) is `finsum_mem_inter_support_eq'`: a point of the support
(order `≠ 0`) is a zero, hence not in the annulus. `zeroCount_congr`: `finsum_mem_congr rfl`; for
`a ∈ ball 0 ρ` the two functions agree on the neighbourhood `ball 0 ρ` of `a`, so
`analyticOrderAt_congr` (`Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ha)`).
`zeroCount_mul_unit`: same, with `analyticOrderAt_mul` (ℕ∞-valued, no finiteness needed) and
`(he.analyticOnNhd isOpen_ball a ha).analyticOrderAt_eq_zero.2 (he0 a ha)`, `zero_add`.
`zeroCount_slice_fst`: `zeroCount_congr` to `fun w ↦ g (w, c) * h (w, c)` (from `hfg`), then
`zeroCount_mul_unit` on the slices (`differentiableOn_slice_fst`, `.mono` to `ball 0 ρ`).

### 4.6 Torus means
```lean
-- ✓ proved
theorem torusAverage_const (a r₁ r₂ : ℝ) : torusAverage (fun _ ↦ a) r₁ r₂ = a
-- ✓ proved
theorem torusAverage_zero_left (u : ℂ × ℂ → ℝ) (r₂ : ℝ) :
    torusAverage u 0 r₂ = Real.circleAverage (fun w ↦ u (0, w)) 0 r₂
-- ✓ proved
theorem torusAverage_zero_right (u : ℂ × ℂ → ℝ) (r₁ : ℝ) :
    torusAverage u r₁ 0 = Real.circleAverage (fun w ↦ u (w, 0)) 0 r₁
-- ✓ proved
theorem torusAverage_abs_radius (u : ℂ × ℂ → ℝ) (r₁ r₂ : ℝ) :
    torusAverage u |r₁| |r₂| = torusAverage u r₁ r₂
-- sorry
theorem torusAverage_congr {u v : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (huv : EqOn u v (torus |r₁| |r₂|)) :
    torusAverage u r₁ r₂ = torusAverage v r₁ r₂
-- ✓ proved
theorem continuousOn_circleAverage_fst {u : ℂ × ℂ → ℝ} {K : Set ℂ} {r : ℝ}
    (hu : ContinuousOn u (sphere (0 : ℂ) |r| ×ˢ K)) :
    ContinuousOn (fun c ↦ Real.circleAverage (fun w ↦ u (w, c)) 0 r) K
-- ✓ proved
theorem continuousOn_circleAverage_snd {u : ℂ × ℂ → ℝ} {K : Set ℂ} {r : ℝ}
    (hu : ContinuousOn u (K ×ˢ sphere (0 : ℂ) |r|)) :
    ContinuousOn (fun c ↦ Real.circleAverage (fun w ↦ u (c, w)) 0 r) K
-- sorry
theorem torusAverage_mono {u v : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hu : ContinuousOn u (torus r₁ r₂)) (hv : ContinuousOn v (torus r₁ r₂))
    (huv : ∀ z ∈ torus r₁ r₂, u z ≤ v z) : torusAverage u r₁ r₂ ≤ torusAverage v r₁ r₂
-- ✓ proved
theorem torusAverage_le_of_forall_le {u : ℂ × ℂ → ℝ} {r₁ r₂ C : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hu : ContinuousOn u (torus r₁ r₂)) (huC : ∀ z ∈ torus r₁ r₂, u z ≤ C) :
    torusAverage u r₁ r₂ ≤ C
-- sorry
theorem torusAverage_add {u v : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hu : ContinuousOn u (torus r₁ r₂)) (hv : ContinuousOn v (torus r₁ r₂)) :
    torusAverage (fun z ↦ u z + v z) r₁ r₂ = torusAverage u r₁ r₂ + torusAverage v r₁ r₂
-- sorry
theorem torusAverage_sub {u v : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hu : ContinuousOn u (torus r₁ r₂)) (hv : ContinuousOn v (torus r₁ r₂)) :
    torusAverage (fun z ↦ u z - v z) r₁ r₂ = torusAverage u r₁ r₂ - torusAverage v r₁ r₂
-- sorry
theorem torusAverage_swap {u : ℂ × ℂ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hu : ContinuousOn u (torus r₁ r₂)) :
    torusAverage u r₁ r₂ = torusAverage (fun z ↦ u z.swap) r₂ r₁
-- sorry
theorem torusAverage_log_norm_of_ne_zero {g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ → ‖z.2‖ ≤ r₂ → z ∈ U)
    (hne : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ → ‖z.2‖ ≤ r₂ → g z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖g z‖) r₁ r₂ = Real.log ‖g 0‖
```
Proofs.
* `continuousOn_circleAverage_fst/snd` (proved): `continuousOn_iff_continuous_domRestrict`, then
  `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` on `K × ℝ` (pass
  `(μ := MeasureTheory.volume)` explicitly) and `Continuous.const_smul`.
* `torusAverage_congr`: `Real.circleAverage_congr_sphere` for the outer mean; for `w₁` on the
  outer circle, `Real.circleAverage_congr_sphere` for the inner one.
* `torusAverage_mono`, `_add`, `_sub`: the inner means are `ContinuousOn` the outer circle
  (`continuousOn_circleAverage_snd` with `K = sphere 0 r₁`, `hu.mono` via `torus_eq_prod`), hence
  `ContinuousOn.circleIntegrable`; inner integrands are continuous on the inner circle. Then
  `Real.circleAverage_mono` (inner, pointwise), `Real.circleAverage_mono` (outer); resp.
  `Real.circleAverage_add` twice (with `Real.circleAverage_congr_sphere` to rewrite the inner sum).
* `torusAverage_swap`: unfold `Real.circleAverage_def`; the integrand
  `(θ, φ) ↦ u (circleMap 0 r₁ θ, circleMap 0 r₂ φ)` is continuous on `[0, 2π]²`, hence integrable
  for `volume.restrict (Ioc 0 (2π))` squared (`ContinuousOn.integrableOn_compact` on
  `Icc ×ˢ Icc`, `MeasureTheory.Measure.prod_restrict`); `MeasureTheory.integral_integral_swap`;
  `intervalIntegral.integral_of_le` to pass between `∫ in 0..2π` and `∫ in Ioc 0 (2π)`. 30 lines.
  This is Fubini on `T²`; M06 needs it to move the *outer* radius in the staircase of Lemma 2.
* `torusAverage_log_norm_of_ne_zero` (pluriharmonic mean value, used by M07/M08 for `G(0)`): for
  `‖w₁‖ = r₁`, the slice `g(w₁, ·)` is analytic on a neighbourhood of `closedBall 0 r₂`
  (`differentiableOn_slice_snd`, `DifferentiableOn.analyticOnNhd`, open by `isOpen_slice_snd`) and
  zero-free there, so `AnalyticOnNhd.circleAverage_log_norm_of_ne_zero` gives inner mean
  `= log‖g (w₁, 0)‖`; rewrite with `Real.circleAverage_congr_sphere`; apply the same lemma to
  `w ↦ g (w, 0)` on `closedBall 0 r₁`. (`|r|` vs `r`: use `abs_of_nonneg`.) 20 lines. No Osgood.

### 4.7 Monotonicity of torus means of `log |h|` (`OneVar/TorusMean.lean`)

*Superseded:* M06's `torusAverage_log_norm_le` (`Lemma2/Torus.lean`, a Tonelli argument with
`max … 0`) replaces this section; no `TorusMean.lean` is built.

*What Mathlib offers.* No subharmonic functions. For circle means of `log|g|`:
`MeromorphicOn.circleAverage_log_norm` (Jensen, with the trailing coefficient, any `g` meromorphic
on the closed disc), `AnalyticOnNhd.circleAverage_log_norm` (`g c ≠ 0`),
`AnalyticOnNhd.circleAverage_log_norm_of_ne_zero` (mean value), and
`circleAverage_log_norm_sub_const_eq_log_radius_add_posLog` (`CA_r log|· − a| = log r + log⁺(|a|/r)`).
`ValueDistribution.logCounting_monotoneOn` needs `Meromorphic f` on all of `ℂ`: not usable for
slices defined on a disc. The one-variable monotonicity `circleAverage_log_norm_mono` is proved in
M03 (§3.9 of `M03_OneVar.md`) from Jensen.

Statements (all `sorry`; the first two are easy, the third is hard):
```lean
-- sorry
theorem torusAverage_log_norm_mono_snd {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {r₁ r₂ r₂' : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (h₂ : r₂ ≤ r₂')
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ = r₁ → ‖z.2‖ ≤ r₂' → z ∈ U)
    (hne : ∀ z ∈ torus r₁ r₂ ∪ torus r₁ r₂', h z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂'
-- sorry
theorem torusAverage_log_norm_mono_fst {h : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {r₁ r₁' r₂ : ℝ} (hr₁ : 0 < r₁) (h₁ : r₁ ≤ r₁') (hr₂ : 0 ≤ r₂)
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁' → ‖z.2‖ = r₂ → z ∈ U)
    (hne : ∀ z ∈ torus r₁ r₂ ∪ torus r₁' r₂, h z ≠ 0) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      torusAverage (fun z ↦ Real.log ‖h z‖) r₁' r₂
-- sorry
theorem torusAverage_log_norm_mono {h : ℂ × ℂ → ℂ} {R : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 R)) {r₁ r₂ r₁' r₂' : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') (hR₁ : r₁' < R) (hR₂ : r₂' < R) :
    torusAverage (fun z ↦ Real.log ‖h z‖) r₁ r₂ ≤
      torusAverage (fun z ↦ Real.log ‖h z‖) r₁' r₂'
```
*`_snd` (15 lines).* `F_ρ(w₁) := circleAverage (log‖h (w₁, ·)‖) 0 ρ`. For `ρ ∈ {r₂, r₂'}`, `F_ρ` is
continuous on `sphere 0 r₁` (`continuousOn_circleAverage_snd` with `u = log‖h‖`, continuous on the
torus where `h ≠ 0`: `ContinuousOn.log`, `norm_ne_zero_iff`), hence circle integrable. Pointwise
`F_{r₂} ≤ F_{r₂'}` on `sphere 0 r₁` by `circleAverage_log_norm_mono` on the slice
(`differentiableOn_slice_snd`, `isOpen_slice_snd`). Conclude by `Real.circleAverage_mono`.
*`_fst` (10 lines).* `torusAverage_swap` on both sides (continuous integrands, `h ≠ 0` on the two
tori), then `_snd` for `fun z ↦ h z.swap` (`differentiableOn_comp_swap`, `preimage_swap_torus`).
*General case — HARD, flagged.* When the tori meet `{h = 0}` the inner means `F_ρ` may be
unbounded below on the outer circle and are no longer continuous: one needs (i) measurability of
`F_ρ` (parametric integral of a jointly measurable function,
`MeasureTheory.StronglyMeasurable.integral_prod_right`), (ii) integrability of `F_ρ` on the outer
circle, i.e. integrability of `log|h|` on tori, and (iii) Fubini for the outer radius. (ii) is the
psh fact "`log|h| ∈ L¹(T_{r₁}×T_{r₂})` for `h ≢ 0`". A Lean route: near each `w₁⁰` of the outer circle
whose slice `h(w₁⁰, ·)` is `≢ 0`, pick `ρ' > r₂` with `h(w₁⁰, ·) ≠ 0` on `|w₂| = ρ'`; by
`eventually_zeroCount_eq` the count `N` in `D_{ρ'}` is locally constant, and by the factorization
formula `CA_r log|g| = Σ_a max(log r, log|a|) + log|e(0)|` one gets
`F_{r₂}(w₁) ≥ CA_{ρ'} log|h(w₁,·)| − N log(ρ'/r₂)`, locally bounded below; the finitely many `w₁⁰`
with `h(w₁⁰, ·) ≡ 0` need the division `h = (z₁ − w₁⁰)^m h̃` in two variables (Osgood). Estimated
400+ lines. **Recommendation** (for M06/M10): the only use is the second conjunct of `lemma2`
(`∀ r ∈ [0,1), torusAverage (log‖h‖) r r ≤ C`), which Theorem 1 does not need (Theorem 1′ uses only
the curve tori, where `h ≠ 0`). It can be proved *after* `theorem1` with upper bounds only: write
`f = g h` (`SameDivisorOn`), so for each `w₁` with `h(w₁, ·) ≢ 0` the slice means satisfy
`F_r(w₁) = CA_r log|f(w₁,·)| − log|g(w₁, 0)| ≤ log C − log|g(w₁,0)|` (`C ≥ 1`; a.e. on the circle; the
`w₁` with `h(w₁,·) ≡ 0` form a finite set and `F_r = 0` there); then either `F_r` is not integrable
(`torusAverage = 0`) or `Real.circleAverage_mono` + mean value of `log|g(·,0)|` gives
`torusAverage ≤ log C − log|g(0)|`. So `C' = max 0 (log C − log‖g 0‖)` works. This avoids the
integrability of `log|h|` altogether (≈ 120 lines), but moves the proof of that conjunct after
`theorem1` (coordinator decision).

## 5. Notebook items

* **D (divisor encoding)**, pp. 327–328, TeX 144–156, 323–325: divisors are encoded by defining
  functions (Cousin II on `D²`, used not formalized); "same divisor" by a holomorphic unit quotient;
  `Supp E` by the zero set; slice masses by zero counts.
* **S (normalization)**, N4–N6 (pp. 331, 332, 343): the formalization fixes
  `∫_{|ξ₁|<r} θ₁₁(ξ₁, z₂) := zeroCount (h(·, z₂)) r`, i.e. `θ_E = (i/π)∂∂̄ log|h|` and `∫θ_jj` read as
  `∫ iθ_jj dξ_j ∧ dξ̄_j`. With the paper's `θ = i∂∂̄ log|h|`, Lemma 1's identity `n₁ = ∫θ₂₂` is off by
  `π`, and Lemma 3's `(1/π)∫ log|1 − ξ₁z̄₁| θ₁₁` is consistent; the two lemmas use different
  normalizations. All statements are written with zero counts and sums over zeros, so the issue
  disappears.
* **T (Lemma 1)**, p. 331, TeX 310–311: "there exist two constants `M > 0, N > 0`": the counts can be
  `0` (e.g. `h ≡ 1`); the formal `lemma1` has `M N : ℕ`. Harmless.
* **G (subharmonicity)**, p. 333, TeX 472–473: "by the subharmonicity" — the monotonicity of torus
  means of `log|f|` in each radius needs the integrability of `log|f|` on tori meeting `Supp E`
  (psh functions are `L¹` on tori); not elementary in Lean (§4.7).
* **Pitfall** `Real.log 0 = 0`: monotonicity of means is false at radius `0` in Lean (§3.1).

## Implementation notes

All `sorry`s of `Basic.lean` are proved, following §4 (drafts of the rv1 referee). Deviations:
`isOpen_corner` uses nested `IsOpen.inter` of `isOpen_lt`; `torusAverage_mono/add/sub` go through
three helper lemmas (`continuousOn_inner_circleAverage`, `circleIntegrable_inner_circleAverage`,
`circleIntegrable_slice_snd`); `torusAverage_swap` is the rv1 `SwapTry` proof;
`SameDivisorOn.mul/unit_mul` need a `beta_reduce` before rewriting. `TorusMean.lean` was not
created (§4.7 is superseded).
