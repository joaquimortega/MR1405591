# M09 — Theorem 1′ (divisor form) and §2.3

**Paper.** Theorem 1′: p. 334, TeX 485–512. §2.3 "End of the proof of Theorem 1′": p. 345, TeX 1117–1134. For comparison, Lemma 4 (a′)–(c′), (i)–(ii): pp. 341–342, TeX 925–952, and
the end of its proof (the limiting argument §2.3 refers to): p. 344, TeX 1103–1115. All quotations below were checked
against the renders of PDF pages 8, 15–16, 18–19.

**Lean.** `CharpentierOrtegaCerda/Theorem1Prime.lean` (one file; ≈ 480 lines when proved, see the Appendix). Helpers
live in the namespace `COC.Theorem1Prime` (to avoid clashes with helpers of modules written in parallel; they can be
moved, e.g. to `Polydisc.lean`, later). The main theorem is `COC.theorem1'`.

**Depends on.**
- M08 (`Lemma4.lean`): `lemma4_strong` (only its conclusions `E` holomorphic/zero-free on `ball 0 R'`, `|H E| ≤ 2^M` on
  `closedBall 0 1`, `(1 - s)^M ≤ |H E|` on `T²`, `E 0 = exp(-∫_{T²} log|H|)`; for Theorem 1′ itself the plain `lemma4`
  would suffice, see §4.4).
- M02 (`Polydisc.lean`): `norm_le_of_forall_mem_torus`, `exists_tendstoLocallyUniformlyOn_of_ultrafilter`,
  `harnack_log_norm`.
- M00 (`Defs.lean`): `torus`, `zeroCount`, `torusAverage`, `SameDivisorOn`.
- Not needed: anything from M03 (`OneVar.lean`) or M01 beyond what M02/M08 use.

**Used by.** M10 (`theorem1'`). M11 can reuse `exists_unit_polydisc` (strong Lemma 4 on a polydisc with an explicit
product of annuli), `exists_limit_unit` / `exists_tendsto_of_eventually_bounded` (the limit, with pointwise convergence
along the ultrafilter so that further pointwise bounds, e.g. lower bounds on a corner, pass to the limit), and the
rescaling lemmas `zeroCount_comp_mul`, `torusAverage_comp_dilate`.

**Reconciliation with M11** (historical; M11's former declarations were replaced by M09's): M11's former
`exists_unit_limit` was `COC.Theorem1Prime.exists_limit_unit` (same hypotheses with the bound `B` general; the polydisc
`{z | ‖z.1‖ < r₁ n ∧ ‖z.2‖ < r₂ n}` is `polydisc (r₁ n) (r₂ n)` by `mem_polydisc`; the ultrafilter is an *input*
`(𝒰, h𝒰 : ↑𝒰 ≤ atTop)` — pass `Ultrafilter.of atTop`, `Ultrafilter.of_le _` — instead of an existential output). M11's
`zeroCount_comp_ofReal_mul` is `zeroCount_comp_mul`, and `torusAverage_comp_ofReal_mul` is
`torusAverage_comp_dilate` (`dilate_apply` is `rfl`). Since M11 imports M09, M11 should use these and not re-prove
them. M11's `lemma4_dilate` (with the corner lower bound of its `lemma4_corner`) is M11-specific; its first conclusions
are those of `exists_unit_polydisc` with `ρ₁ = ρ₂`. Verified bridge (compiles against the scaffold), M11's statement
from `exists_limit_unit`:

```lean
  have hP : ∀ n, Theorem1Prime.polydisc (r₁ n) (r₂ n) = {z | ‖z.1‖ < r₁ n ∧ ‖z.2‖ < r₂ n} :=
    fun n ↦ by ext z; simp
  exact ⟨Ultrafilter.of atTop, Ultrafilter.of_le _,
    Theorem1Prime.exists_limit_unit (Ultrafilter.of atTop) (Ultrafilter.of_le _) hh hr₁ hr₂ hr₁1
      hr₂1 ha (fun n ↦ hP n ▸ he n) (fun n z hz ↦ he0 n z (Theorem1Prime.mem_polydisc.1 hz).1
        (Theorem1Prime.mem_polydisc.1 hz).2)
      (fun n z hz ↦ hB n z (Theorem1Prime.mem_polydisc.1 hz).1
        (Theorem1Prime.mem_polydisc.1 hz).2) hA⟩
```

---

## 1. The paper's statement and proof

**Theorem 1′** (p. 334, TeX 487–510; render of PDF p. 8). *Let `θ = i Σ_{i,j=1}^2 θ_{ij} dξ_i ∧ dξ̄_j` be a closed
positive current in `D²`. Suppose that there are two sequences `(r¹_n)` and `(r²_n)`, `r^i_n ∈ [0,1)`,
`lim_{n→∞} r^i_n = 1`, `i = 1, 2` such that*
- *(a) For all `n`, `Supp θ₁₂ ∩ (T_{r¹_n} × T_{r²_n}) = ∅`.*
- *(b) There is an `M > 0` such that for all `n` there is a neighbourhood `ϑ_n` of `T_{r¹_n} × T_{r²_n}` such that*
  `sup_{(z₁,z₂)∈ϑ_n} { ∫_{|ξ₁|<r¹_n} θ₁₁(ξ₁, z₂) + ∫_{|ξ₂|<r²_n} θ₂₂(z₁, ξ₂) } ≤ M.`
- *(c) `A = ∫_{D²} δ_{∂D²} |θ| < ∞`.*

*Then there exists a negative solution `u` to the equation `i∂∂̄u = θ`.*

**Lemma 4** (pp. 341–342, TeX 925–952), for comparison: (a′) there is `r ∈ (0,1)` with
`Supp θ₁₂ ⊂ D × D_r ∪ D_r × D`; (b′) `sup_{|z₁|>r, |z₂|>r} {∫_{|ξ₁|<1} θ₁₁(ξ₁,z₂) + ∫_{|ξ₂|<1} θ₂₂(z₁,ξ₂)} ≤ M`;
(c′) `A = ∫ δ_{∂D²}|θ| < ∞`. Then there is a solution `u` of `i∂∂̄u = θ` with (i) `u ≤ 0`, (ii)
`‖u‖_{L¹(D²)} ≤ C(M + A)`.

**§2.3** (p. 345, TeX 1117–1134; render of PDF p. 19), verbatim: "If `θ` is a current wich [sic] satisfies the hypothesis
of Theorem 1′ then `θ^n = θ(r¹_n ξ₁, r²_n ξ₂)` is a dilated current such that `θ^n → θ` in the sense of currents when
`n → ∞`. Moreover hypothesis (a) (b) and (c) on `θ` imply that `θ^n` satisfies (a′) (b′) and (c′) of Lemma 4. So we
have a solution `u^n` of `∂∂̄u^n = θ^n` such that (i) `u^n ≤ 0`, (ii) `‖u^n‖_{L¹(D²)} ≤ C(M + A)`. `C` being a
universal constant. As a consequence, with the same argument as in the end of the proof of Lemma 4, choosing a
subsequence `n_k → ∞`, we get a solution `u = lim_{n_k→∞} u^{n_k}` of (1), such that `u` is negative."

The "same argument" (end of the proof of Lemma 4, p. 344): an `L¹` bound gives a subsequence converging in the sense of
measures to `v`, with `i∂∂̄v = θ`, `v` plurisubharmonic; `u ≤ 0` passes to the limit.

**Divisor form (what is formalized).** For `θ = θ_E`, `E` the divisor of a holomorphic `h` on `D²`: a negative solution
is `u = log|f|` with `|f| ≤ 1` and `f/h` a holomorphic unit (`SameDivisorOn f h`). Hypotheses, in the form in which the
divisor-level proof uses them (see §5, D-items): (a) `h ≠ 0` on the tori `T_{r¹_n} × T_{r²_n}`; (b) the slice counts
on these tori are at most `M`; (c) the means of `log|h|` over these tori are at most `A`. The proof below replaces the
dilated current `θ^n` by the dilated function `h_n = h(r¹_n ·, r²_n ·)`, Lemma 4 by `lemma4_strong` applied to `h_n`,
and the weak-limit argument by Montel's theorem plus Harnack's inequality.

---

## 2. Formal statements (verbatim from the scaffold)

```lean
namespace COC

namespace Theorem1Prime

/-! ### Polydiscs, tori, dilations -/

/-- The open polydisc `D_{ρ₁} × D_{ρ₂}`. -/
noncomputable def polydisc (ρ₁ ρ₂ : ℝ) : Set (ℂ × ℂ) :=
  ball (0 : ℂ) ρ₁ ×ˢ ball (0 : ℂ) ρ₂

@[simp]
theorem mem_polydisc {ρ₁ ρ₂ : ℝ} {z : ℂ × ℂ} :
    z ∈ polydisc ρ₁ ρ₂ ↔ ‖z.1‖ < ρ₁ ∧ ‖z.2‖ < ρ₂ := by
  sorry

theorem isOpen_polydisc (ρ₁ ρ₂ : ℝ) : IsOpen (polydisc ρ₁ ρ₂) := by
  sorry

/-- The dilation `(w₁, w₂) ↦ (ρ₁ w₁, ρ₂ w₂)`. -/
noncomputable def dilate (ρ₁ ρ₂ : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  ((ρ₁ : ℂ) * w.1, (ρ₂ : ℂ) * w.2)

@[simp]
theorem dilate_apply (ρ₁ ρ₂ : ℝ) (w : ℂ × ℂ) :
    dilate ρ₁ ρ₂ w = ((ρ₁ : ℂ) * w.1, (ρ₂ : ℂ) * w.2) := by
  sorry

theorem differentiable_dilate (ρ₁ ρ₂ : ℝ) : Differentiable ℂ (dilate ρ₁ ρ₂) := by
  sorry

theorem dilate_dilate_inv {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (z : ℂ × ℂ) :
    dilate ρ₁ ρ₂ (dilate ρ₁⁻¹ ρ₂⁻¹ z) = z := by
  sorry

theorem torus_eq_prod (ρ₁ ρ₂ : ℝ) : torus ρ₁ ρ₂ = sphere (0 : ℂ) ρ₁ ×ˢ sphere (0 : ℂ) ρ₂ := by
  sorry

theorem isCompact_torus (ρ₁ ρ₂ : ℝ) : IsCompact (torus ρ₁ ρ₂) := by
  sorry

theorem torus_subset_ball {ρ₁ ρ₂ R : ℝ} (h₁ : ρ₁ < R) (h₂ : ρ₂ < R) :
    torus ρ₁ ρ₂ ⊆ ball (0 : ℂ × ℂ) R := by
  sorry

/-- A continuous function without zeros on a compact set is bounded below there by a positive
constant. -/
theorem exists_pos_le_norm {h : ℂ × ℂ → ℂ} {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hc : ContinuousOn h K) (hne : ∀ z ∈ K, h z ≠ 0) : ∃ c > 0, ∀ z ∈ K, c ≤ ‖h z‖ := by
  sorry

/-! ### A zero-free product of annuli around `T²` -/

/-- A point whose coordinates have moduli `δ`-close to `1` is `δ`-close to `T²` (sup norm): the
nearest point is `(z₁/|z₁|, z₂/|z₂|)`. -/
theorem mem_thickening_torus_one {δ : ℝ} {z : ℂ × ℂ} (hz₁ : z.1 ≠ 0) (hz₂ : z.2 ≠ 0)
    (h₁ : |‖z.1‖ - 1| < δ) (h₂ : |‖z.2‖ - 1| < δ) : z ∈ thickening δ (torus 1 1) := by
  sorry

/-- If `H` is continuous on `D_{R₀} × D_{R₀}` (`R₀ > 1`) and has no zeros on `T²`, then it has no
zeros on a product of annuli `{s < |z_i| < R}` with `0 ≤ s < 1 < R ≤ R₀`.  (With `δ` from
`IsCompact.exists_thickening_subset_open`: `s = 1 - δ'`, `R = 1 + δ'`,
`δ' = min (min δ (R₀ - 1)) (1/2)`.) -/
theorem exists_annuli_ne_zero {H : ℂ × ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hH : ContinuousOn H (ball 0 R₀)) (hT : ∀ z ∈ torus 1 1, H z ≠ 0) :
    ∃ s R : ℝ, 0 ≤ s ∧ s < 1 ∧ 1 < R ∧ R ≤ R₀ ∧
      ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0 := by
  sorry

/-! ### Rescaling of zero counts and torus means -/

/-- The order of vanishing is invariant under the dilation `w ↦ c w`, `c ≠ 0`. -/
theorem analyticOrderNatAt_comp_mul {g : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    analyticOrderNatAt (fun w ↦ g (c * w)) a = analyticOrderNatAt g (c * a) := by
  sorry

/-- The zeros of `w ↦ g(c w)` in `D_ρ` are those of `g` in `D_{cρ}` (`c > 0`). -/
theorem zeroCount_comp_mul {g : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    zeroCount (fun w ↦ g ((c : ℂ) * w)) ρ = zeroCount g (c * ρ) := by
  sorry

/-- The mean of `u ∘ dilate ρ₁ ρ₂` over `T²` is the mean of `u` over `T_{ρ₁} × T_{ρ₂}`. -/
theorem torusAverage_comp_dilate (u : ℂ × ℂ → ℝ) (ρ₁ ρ₂ : ℝ) :
    torusAverage (fun z ↦ u (dilate ρ₁ ρ₂ z)) 1 1 = torusAverage u ρ₁ ρ₂ := by
  sorry

/-! ### Lemma 4 on a polydisc -/

/-- The dilation `h ∘ dilate ρ₁ ρ₂` of a holomorphic function on `D²` is holomorphic on
`D_R × D_R` when `R ρ_i ≤ 1`. -/
theorem differentiableOn_comp_dilate {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ R : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hRρ₁ : R * ρ₁ ≤ 1) (hRρ₂ : R * ρ₂ ≤ 1) :
    DifferentiableOn ℂ (fun w ↦ h (dilate ρ₁ ρ₂ w)) (ball 0 R) := by
  sorry

/-- **Lemma 4 on a polydisc** (strong form, by dilation).  Let `0 < ρ_i`, `0 ≤ s < 1 < R`,
`R ρ_i ≤ 1`, and suppose that the dilation `w ↦ h(ρ₁ w₁, ρ₂ w₂)` has no zeros on the product of
annuli `{s < |w_i| < R}` and that the slice counts of `h` on `T_{ρ₁} × T_{ρ₂}` are at most `M`.
Then there is a holomorphic unit `e` on a neighbourhood `D_{R' ρ₁} × D_{R' ρ₂}` of the closed
polydisc with `|h e| ≤ 2^M` on the closed polydisc, `|h e| ≥ (1 - s)^M` on `T_{ρ₁} × T_{ρ₂}` and
`log |e(0)| = -∫_{T_{ρ₁} × T_{ρ₂}} log |h| dσ`.  (`e = E ∘ dilate ρ₁⁻¹ ρ₂⁻¹`, `E` from
`lemma4_strong` applied to `h ∘ dilate ρ₁ ρ₂`.) -/
theorem exists_unit_polydisc {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ s R : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hs0 : 0 ≤ s) (hs : s < 1) (hR : 1 < R)
    (hRρ₁ : R * ρ₁ ≤ 1) (hRρ₂ : R * ρ₂ ≤ 1)
    (hne : ∀ w : ℂ × ℂ, s < ‖w.1‖ → ‖w.1‖ < R → s < ‖w.2‖ → ‖w.2‖ < R →
      h (dilate ρ₁ ρ₂ w) ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus ρ₁ ρ₂,
      zeroCount (fun w ↦ h (w, z.2)) ρ₁ + zeroCount (fun w ↦ h (z.1, w)) ρ₂ ≤ M) :
    ∃ R' > 1, ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (polydisc (R' * ρ₁) (R' * ρ₂)) ∧
      (∀ z ∈ polydisc (R' * ρ₁) (R' * ρ₂), e z ≠ 0) ∧
      (∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρ₁ → ‖z.2‖ ≤ ρ₂ → ‖h z * e z‖ ≤ 2 ^ M) ∧
      (∀ z ∈ torus ρ₁ ρ₂, (1 - s) ^ M ≤ ‖h z * e z‖) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ₁ ρ₂ := by
  sorry

/-- **One step of §2.3.**  If `h` has no zeros on the torus `T_{ρ₁} × T_{ρ₂}` (`0 < ρ_i < 1`) and
its slice counts there are at most `M`, there is a holomorphic unit `e` on `D_{ρ₁} × D_{ρ₂}` with
`|h e| ≤ 2^M` and `log |e(0)| = -∫_{T_{ρ₁} × T_{ρ₂}} log |h| dσ`. -/
theorem exists_unit_of_torus {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1) (hρ₂ : ρ₂ ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ z ∈ torus ρ₁ ρ₂, h z ≠ 0) {M : ℕ}
    (hb : ∀ z ∈ torus ρ₁ ρ₂,
      zeroCount (fun w ↦ h (w, z.2)) ρ₁ + zeroCount (fun w ↦ h (z.1, w)) ρ₂ ≤ M) :
    ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (polydisc ρ₁ ρ₂) ∧
      (∀ z ∈ polydisc ρ₁ ρ₂, e z ≠ 0) ∧ (∀ z ∈ polydisc ρ₁ ρ₂, ‖h z * e z‖ ≤ 2 ^ M) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ₁ ρ₂ := by
  sorry

/-! ### Two-sided local bounds -/

/-- **Upper bound** (maximum principle on a torus where `|h| ≥ c`): if `|h e| ≤ C` on `U` and
`|h| ≥ c > 0` on `T_{ρ₁} × T_{ρ₂}`, then `|e| ≤ C / c` on the closed polydisc. -/
theorem norm_le_div_of_forall_mem_torus {h e : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (he : DifferentiableOn ℂ e U) {ρ₁ ρ₂ c C : ℝ}
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρ₁ → ‖z.2‖ ≤ ρ₂ → z ∈ U) (hc : 0 < c)
    (hhc : ∀ z ∈ torus ρ₁ ρ₂, c ≤ ‖h z‖) (hC : ∀ z ∈ U, ‖h z * e z‖ ≤ C) {z : ℂ × ℂ}
    (hz₁ : ‖z.1‖ ≤ ρ₁) (hz₂ : ‖z.2‖ ≤ ρ₂) : ‖e z‖ ≤ C / c := by
  sorry

/-- **Lower bound** (Harnack): a holomorphic unit `e` on `D_R × D_R` with `|e| ≤ B` and
`log |e(0)| ≥ -A` satisfies `|e(z)| ≥ exp(log B - ((R + |z|)/(R - |z|))² (log B + A))`. -/
theorem exp_le_norm_of_harnack {e : ℂ × ℂ → ℂ} {R B A : ℝ}
    (he : DifferentiableOn ℂ e (ball 0 R)) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) R, e z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖e z‖ ≤ B) (hA : -A ≤ Real.log ‖e 0‖) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) R) :
    Real.exp (Real.log B - ((R + ‖z‖) / (R - ‖z‖)) ^ 2 * (Real.log B + A)) ≤ ‖e z‖ := by
  sorry

/-! ### The limit -/

/-- **Montel and gluing.**  Let `R_m → 1` and let `e_n` be holomorphic and bounded by `B_m` on
`ball 0 R_m` for `n ≥ N_m`.  Along an ultrafilter `𝒰 ≤ atTop`, `e_n` converges pointwise on `D²`
to a holomorphic function.  (Montel on each `ball 0 R_m` for the family `e_{max n N_m}`; the
limits agree with `z ↦ limUnder 𝒰 (e · z)`.) -/
theorem exists_tendsto_of_eventually_bounded (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {e : ℕ → ℂ × ℂ → ℂ} {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 1)) {N : ℕ → ℕ} {B : ℕ → ℝ}
    (he : ∀ m n, N m ≤ n → DifferentiableOn ℂ (e n) (ball 0 (R m)))
    (hB : ∀ m n, N m ≤ n → ∀ z ∈ ball (0 : ℂ × ℂ) (R m), ‖e n z‖ ≤ B m) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (g z)) := by
  sorry

/-- **The limit unit of §2.3.**  Under (a) and the conclusions of `exists_unit_of_torus` for every
`n` (`|h e_n| ≤ B`, with `B = 2^M`, and `log |e_n(0)| ≥ -A`, from (c)), the units `e_n` converge
pointwise along any ultrafilter `𝒰 ≤ atTop` to a holomorphic unit `g` on `D²` with `|h g| ≤ B`.
(Also the interface for §3, module M11: pointwise convergence lets further bounds pass to `g`.) -/
theorem exists_limit_unit (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ n, r₁ n ∈ Ioo (0 : ℝ) 1)
    (hr₂ : ∀ n, r₂ n ∈ Ioo (0 : ℝ) 1) (hr₁1 : Tendsto r₁ atTop (𝓝 1))
    (hr₂1 : Tendsto r₂ atTop (𝓝 1)) (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0) {B A : ℝ}
    {e : ℕ → ℂ × ℂ → ℂ} (he : ∀ n, DifferentiableOn ℂ (e n) (polydisc (r₁ n) (r₂ n)))
    (he0 : ∀ n, ∀ z ∈ polydisc (r₁ n) (r₂ n), e n z ≠ 0)
    (hbd : ∀ n, ∀ z ∈ polydisc (r₁ n) (r₂ n), ‖h z * e n z‖ ≤ B)
    (hA : ∀ n, -A ≤ Real.log ‖e n 0‖) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, g z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖h z * g z‖ ≤ B) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (g z)) := by
  sorry

end Theorem1Prime

/-- **Theorem 1′** (p. 334, divisor form).  (a) `h` has no zeros on the tori `T_{r₁ n} × T_{r₂ n}`;
(b) the slice counts on these tori are bounded by `M`; (c) the means of `log |h|` over these tori
are bounded above.  Then there is a negative solution `u = log |f|` of `i∂∂̄u = θ_h`: `|f| ≤ 1` and
`f` defines the divisor of `h`. -/
theorem theorem1' {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ}
    (hr₁ : ∀ n, r₁ n ∈ Ioo (0 : ℝ) 1) (hr₂ : ∀ n, r₂ n ∈ Ioo (0 : ℝ) 1)
    (hr₁1 : Tendsto r₁ atTop (𝓝 1)) (hr₂1 : Tendsto r₂ atTop (𝓝 1))
    (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0)
    (hb : ∃ M : ℕ, ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n),
      zeroCount (fun w ↦ h (w, z.2)) (r₁ n) + zeroCount (fun w ↦ h (z.1, w)) (r₂ n) ≤ M)
    (hc : ∃ A : ℝ, ∀ n, torusAverage (fun z ↦ Real.log ‖h z‖) (r₁ n) (r₂ n) ≤ A) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f z‖ ≤ 1) ∧
      SameDivisorOn f h (ball 0 1) := by
  sorry

end COC
```

One sentence each:
- `polydisc ρ₁ ρ₂ = D_{ρ₁} × D_{ρ₂}`, with `mem_polydisc` (simp) and `isOpen_polydisc`.
- `dilate ρ₁ ρ₂ (w₁, w₂) = (ρ₁ w₁, ρ₂ w₂)`; `dilate_apply` (simp, `rfl`), `differentiable_dilate`,
  `dilate_dilate_inv` (`dilate ρ₁ ρ₂ ∘ dilate ρ₁⁻¹ ρ₂⁻¹ = id` for `ρ_i ≠ 0`).
- `torus_eq_prod`, `isCompact_torus`, `torus_subset_ball`: the torus is a product of two circles, compact, and inside
  `ball 0 R` when both radii are `< R` (sup norm).
- `exists_pos_le_norm`: a continuous function without zeros on a compact set is `≥ c > 0` there (used on the tori
  `T_{r¹_m} × T_{r²_m}`).
- `mem_thickening_torus_one`, `exists_annuli_ne_zero`: the zero-free product of annuli around `T²` for the dilated
  function (compactness of `T²` + openness of `{H ≠ 0}`); `s = 1 - δ'`, `R = 1 + δ'`, `δ' = min(δ, R₀ - 1, 1/2)`.
- `analyticOrderNatAt_comp_mul`, `zeroCount_comp_mul`: slice counts under the dilation `w ↦ c w`
  (`zeroCount (g(c·)) ρ = zeroCount g (cρ)`).
- `torusAverage_comp_dilate`: `∫_{T²} u ∘ dilate ρ₁ ρ₂ dσ = ∫_{T_{ρ₁} × T_{ρ₂}} u dσ`.
- `differentiableOn_comp_dilate`: `h ∘ dilate ρ₁ ρ₂` is holomorphic on `D_R × D_R` if `R ρ_i ≤ 1`.
- `exists_unit_polydisc`: **Lemma 4 (strong form) on the polydisc `D_{ρ₁} × D_{ρ₂}`**, by dilation; the hypothesis on
  zeros is stated for the dilated function on an explicit product of annuli `{s < |w_i| < R}`.
- `exists_unit_of_torus`: **one step of §2.3**: (a), (b) on one torus ⟹ a unit `e` on `D_{ρ₁} × D_{ρ₂}` with
  `|h e| ≤ 2^M` and `log|e(0)| = -∫_{T_{ρ₁}×T_{ρ₂}} log|h|`.
- `norm_le_div_of_forall_mem_torus`: the upper local bound (maximum principle on a torus where `|h| ≥ c`). (No sign
  conditions on the radii: the M02 contract dropped them from `norm_le_of_forall_mem_torus` on 2026-11-25.)
- `exp_le_norm_of_harnack`: the lower local bound (Harnack with `log|e(0)| ≥ -A`).
- `exists_tendsto_of_eventually_bounded`: Montel on each `ball 0 R_m` + gluing by pointwise limits along `𝒰`.
- `exists_limit_unit`: **the limit unit** `g` on `D²` with `|h g| ≤ B` (`B = 2^M` in Theorem 1′), and `e_n → g`
  pointwise along `𝒰`. The bound `B` is general and needs no positivity hypothesis (`B > 0` follows from
  `0 < ‖e_n(0)‖ ≤ B / c_m` inside the proof of `exp_le_norm_of_harnack`).
- `theorem1'`: Theorem 1′, divisor form (frozen main statement).

---

## 3. Detailed proof

Notation: `‖·‖` on `ℂ × ℂ` is the sup norm, `ball (0 : ℂ × ℂ) R = D_R × D_R`. `P_n := polydisc (r₁ n) (r₂ n)`.
"Closed polydisc" `Q(ρ₁, ρ₂) := {z | ‖z.1‖ ≤ ρ₁ ∧ ‖z.2‖ ≤ ρ₂}` (not a `def`; written out as in
`norm_le_of_forall_mem_torus`).

### Step A — one torus (`exists_unit_of_torus`), fix `ρ_i = r_i n ∈ (0,1)`

**A1 (dilation, `differentiableOn_comp_dilate`).** Put `H := fun w ↦ h (dilate ρ₁ ρ₂ w)` and
`R₀ := min ρ₁⁻¹ ρ₂⁻¹`. Then `1 < R₀` (`one_lt_inv₀`), `R₀ ρ_i ≤ 1` (`min_le_left/right`, `inv_mul_cancel₀`).
`H` is holomorphic on `ball 0 R₀`: `hh.comp (differentiable_dilate ρ₁ ρ₂).differentiableOn` with the `MapsTo`
`‖ρ_i w_i‖ = ρ_i ‖w_i‖ < ρ_i R₀ ≤ 1` (`norm_mul`, `Complex.norm_real`, `abs_of_pos`, `nlinarith`).

**A2.** `H ≠ 0` on `T²`: for `w ∈ torus 1 1`, `dilate ρ₁ ρ₂ w ∈ torus ρ₁ ρ₂` (norms `ρ_i · 1`), so (a) applies.

**A3 (zero-free annuli, `exists_annuli_ne_zero`, applied to `H`, `R₀`).**
1. `U := ball 0 R₀ ∩ H ⁻¹' {0}ᶜ` is open: `hH.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton`
   (`hH := H.continuousOn` from A1).
2. `torus 1 1 ⊆ U` (`torus_subset_ball hR₀ hR₀`, A2).
3. `(isCompact_torus 1 1).exists_thickening_subset_open` gives `δ > 0` with `thickening δ (torus 1 1) ⊆ U`.
4. `δ' := min (min δ (R₀ - 1)) (1/2) > 0`; `s := 1 - δ'`, `R := 1 + δ'`. Then `0 ≤ s < 1 < R ≤ R₀`.
5. If `s < ‖z_i‖ < R` then `z_i ≠ 0` (as `s ≥ 1/2`) and `|‖z_i‖ - 1| < δ' ≤ δ`; by `mem_thickening_torus_one` (witness
   `(z₁/‖z₁‖, z₂/‖z₂‖) ∈ T²` at sup-distance `max |‖z_i‖ - 1|`, via `mem_thickening_iff`, `Prod.dist_eq`, and
   `‖w - w/‖w‖‖ = |‖w‖ - 1|`) `z ∈ U`, so `H z ≠ 0`.
Then `R ρ_i ≤ R₀ ρ_i ≤ 1`.

**A4 (slice counts, `zeroCount_comp_mul`).** For `c > 0` real:
1. `analyticOrderNatAt (g(c·)) a = analyticOrderNatAt g (c a)`: `analyticOrderAt_comp_of_deriv_ne_zero` with the
   analytic map `w ↦ c w` (`fun_prop`) whose derivative `c ≠ 0` (`simp`), then `congrArg ENat.toNat`
   (`analyticOrderNatAt` is `(analyticOrderAt ·).toNat` by definition). No analyticity of `g` is needed.
2. `finsum_mem_eq_of_bijOn (fun w ↦ c * w)`: the map is a bijection `ball 0 ρ → ball 0 (cρ)` (maps-to:
   `mul_lt_mul_of_pos_left`; injective: `mul_left_cancel₀`; onto: preimage `w / c`, `div_lt_iff₀`, `field_simp`).
For `z ∈ torus 1 1`: `zeroCount (fun w ↦ H (w, z.2)) 1 = zeroCount (fun v ↦ h (v, ρ₂ z₂)) ρ₁` and
`zeroCount (fun w ↦ H (z.1, w)) 1 = zeroCount (fun v ↦ h (ρ₁ z₁, v)) ρ₂` (by `simpa` from `zeroCount_comp_mul`), and
`ζ := (ρ₁ z₁, ρ₂ z₂) ∈ torus ρ₁ ρ₂`, so (b) at `ζ` gives the hypothesis `hM` of `lemma4_strong` for `H`. (Pass `ζ`
explicitly: `exact hM ((ρ₁ : ℂ) * z.1, (ρ₂ : ℂ) * z.2) hmem`; with `_` the unifier times out.)

**A5 (torus means, `torusAverage_comp_dilate`).** Unfold `torusAverage`, rewrite twice with
`Real.circleAverage_eq_circleAverage_zero_one` (`circleAverage f 0 R = circleAverage (fun z ↦ f (R z + 0)) 0 1`),
`simp [dilate]`. Unconditional (any real radii).

**A6 (`lemma4_strong` for `H`, in `exists_unit_polydisc`).** With `R`, `s` from A3 (`0 ≤ s`), `hH` (A1 on `ball 0 R`)
and `hM` (A4): `R' > 1` and `E` holomorphic, zero-free on `ball 0 R'`, `|H E| ≤ 2^M` on `closedBall 0 1`,
`(1-s)^M ≤ |H E|` on `T²`, `E 0 = exp(-∫_{T²} log|H|)`.

**A7 (rescaling back).** `e := fun z ↦ E (dilate ρ₁⁻¹ ρ₂⁻¹ z)`. Since `dilate ρ₁ ρ₂ (dilate ρ₁⁻¹ ρ₂⁻¹ z) = z`
(`dilate_dilate_inv`), `H (dilate ρ₁⁻¹ ρ₂⁻¹ z) = h z`, hence `h z * e z = (H E)(dilate ρ₁⁻¹ ρ₂⁻¹ z)`.
- `dilate ρ₁⁻¹ ρ₂⁻¹` maps `polydisc (R' ρ₁) (R' ρ₂)` into `ball 0 R'` (`inv_mul_lt_iff₀`): `e` holomorphic
  (`DifferentiableOn.comp`) and zero-free there.
- it maps `Q(ρ₁, ρ₂)` into `closedBall 0 1` (`inv_mul_le_iff₀`): `|h e| ≤ 2^M` on `Q(ρ₁, ρ₂)`.
- it maps `torus ρ₁ ρ₂` onto `T²`: `(1-s)^M ≤ |h e|` on `torus ρ₁ ρ₂`.
- `dilate ρ₁⁻¹ ρ₂⁻¹ 0 = 0`, so `e 0 = E 0 = exp(-I)` with `I = ∫_{T²} log|H| = ∫_{T_{ρ₁}×T_{ρ₂}} log|h|` (A5 with
  `u = fun z ↦ log ‖h z‖`), and `log ‖e 0‖ = log (exp (-I)) = -I` (`Complex.norm_real`, `abs_of_pos (Real.exp_pos _)`,
  `Real.log_exp`).
`exists_unit_of_torus` restricts to `polydisc ρ₁ ρ₂ ⊆ polydisc (R'ρ₁) (R'ρ₂)` (`lt_mul_left`) and
`polydisc ρ₁ ρ₂ ⊆ Q(ρ₁, ρ₂)`.

In `theorem1'`: `choose e he he0 hbd hlog using fun n ↦ exists_unit_of_torus hh (hr₁ n) (hr₂ n) (ha n) (hM n)`; by (c),
`-A ≤ log ‖e n 0‖` for all `n`.

### Step B — two-sided local bounds (inside `exists_limit_unit`)

**B1.** For each `m`: `c m > 0` with `c m ≤ ‖h z‖` on `torus (r₁ m) (r₂ m)`
(`exists_pos_le_norm (isCompact_torus _ _) (hh.continuousOn.mono (torus_subset_ball ..)) (ha m)`); `choose`.

**B2.** For each `m`: `N m` with `r₁ m < r₁ n ∧ r₂ m < r₂ n` for `n ≥ N m`
(`eventually_atTop.1 ((hr₁1.eventually_const_lt (hr₁ m).2).and (hr₂1.eventually_const_lt (hr₂ m).2))`); `choose`.

**B3 (upper bound).** For `n ≥ N m`, `Q(r₁ m, r₂ m) ⊆ P_n`, and `norm_le_div_of_forall_mem_torus` (U := `P_n`, open)
gives `‖e n z‖ ≤ B / c m` on `Q(r₁ m, r₂ m)` (`B = 2^M`). Its proof: `norm_le_of_forall_mem_torus` with constant `C / c`; on the
torus `‖e w‖ c ≤ ‖e w‖ ‖h w‖ = ‖h w e w‖ ≤ C` (`le_div_iff₀`).

**B4.** `R m := min (r₁ m) (r₂ m)`; `ball 0 (R m) ⊆ Q(r₁ m, r₂ m) ⊆ P_n` for `n ≥ N m`
(`mem_ball_zero_iff`, `Prod.norm_def`, `max_lt_iff`, `lt_min_iff`). `R m → 1` (`(hr₁1.min hr₂1)`, `min_self`).
This is where the equal radii of `harnack_log_norm` are accommodated: we use the round polydisc
`ball 0 (min r¹_m r²_m)` inside the closed polydisc `Q(r¹_m, r²_m)` on whose distinguished boundary `|h| ≥ c_m`.

**B5 (lower bound, `exp_le_norm_of_harnack`).** For `n ≥ N m` and `z ∈ ball 0 (R m)`, with `B' := B / c m` (written
`B` below),
`K := ((R m + ‖z‖)/(R m - ‖z‖))²`:
`exp (log B - K (log B + A)) ≤ ‖e n z‖`. Proof: `log ‖e n w‖ ≤ log B` on the ball
(`Real.log_le_log`); `harnack_log_norm (norm_nonneg z) hzR he he0 hlog (mem_closedBall_zero_iff.2 le_rfl)` gives
`log B - log ‖e n z‖ ≤ K (log B - log ‖e n 0‖) ≤ K (log B + A)` (`sq_nonneg`, `mul_le_mul_of_nonneg_left`, `-A ≤ log ‖e n 0‖`);
conclude with `Real.le_log_iff_exp_le`.

### Step C — the limit

**C1.** `𝒰 := Ultrafilter.of atTop`, `(𝒰 : Filter ℕ) ≤ atTop` (`Ultrafilter.of_le`). (In the filter order the
ultrafilter is *finer* than `atTop`: every `∀ᶠ n in atTop` statement transfers to `𝒰` by `h𝒰`.)

**C2 (Montel on each ball, in `exists_tendsto_of_eventually_bounded`).** Fix `m`. The family
`F n := e (max n (N m))` is holomorphic on `ball 0 (R m)` *for every* `n` (index `≥ N m`) and bounded there by the
constant `B / c m` (B3). `exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰 isOpen_ball` gives `g m` holomorphic on
`ball 0 (R m)` with `F → g m` locally uniformly along `𝒰`; pointwise (`TendstoLocallyUniformlyOn.tendsto_at`), and since
`F n z = e n z` for `n ≥ N m` (an `atTop`-eventual equality, transferred by `h𝒰`; `Tendsto.congr'`):
`Tendsto (fun n ↦ e n z) 𝒰 (𝓝 (g m z))` for `z ∈ ball 0 (R m)`.

**C3 (gluing).** `g z := limUnder (𝒰 : Filter ℕ) (fun n ↦ e n z)`. For `z ∈ ball 0 (R m)`, `g z = g m z`
(`Tendsto.limUnder_eq`). Every `z ∈ D²` lies in some `ball 0 (R m)` (`(hR.eventually_const_lt hz).exists`).

**C4 (holomorphy).** For `z ∈ D²` in `ball 0 (R m)`: `DifferentiableOn ℂ g (ball 0 (R m))` by
`(hgm m).congr (hg m)`, hence `DifferentiableAt` at `z` (`isOpen_ball.mem_nhds`), hence `DifferentiableWithinAt` on `D²`.

**C5 (no zeros).** For `z ∈ ball 0 (R m)`: `exp (β) ≤ ‖e n z‖` for `n ≥ N m` (B5), an eventual statement along `𝒰`;
`ge_of_tendsto (hgl z hz).norm` gives `exp β ≤ ‖g z‖`, so `g z ≠ 0`. (**No `1/e_n`, no `e · e' = 1`, no Hurwitz:**
the lower bound passes to the pointwise limit.)

**C6 (bound).** `le_of_tendsto ((hgl z hz).const_mul (h z)).norm` with `‖h z * e n z‖ ≤ B` for `n ≥ N m`
(`z ∈ ball 0 (R m) ⊆ P_n`).

### Step D — conclusion (`theorem1'`)

`f := fun z ↦ (2^M)⁻¹ * g z * h z`. Holomorphic (`(differentiableOn_const _).mul hg |>.mul hh`);
`SameDivisorOn f h D²` with the unit `(2^M)⁻¹ g` (`mul_ne_zero`, `rfl`); `‖f z‖ = 2^{-M} ‖h z g z‖ ≤ 1`
(`norm_mul`, `norm_inv`, `norm_pow`, `Complex.norm_two`, `inv_mul_le_iff₀`).

### Design choices (answers to the questions of the brief)

1. **Fixed open set for Montel.** "Extend `e_n` by `1` off its polydisc and apply Montel on `D²`" is **wrong** with the
   contract: `exists_tendstoLocallyUniformlyOn_of_ultrafilter` needs `DifferentiableOn ℂ (F i) U` for *every* index,
   and the extension is not holomorphic on `D²`. Correct and simple: Montel on each fixed ball `ball 0 (R m)` for the
   truncated family `e_{max n N_m}` (holomorphic there for all `n`), and gluing through the pointwise limit along the
   *same* ultrafilter (`limUnder`). No diagonal argument is needed.
2. **Zero-freeness of the limit.** Not via `1/e_n` and `e e' = 1` (README §3.5) but directly: Harnack's lower bound is
   pointwise and uniform in `n ≥ N_m`, and `ge_of_tendsto` passes it to the limit.
3. **Equal radii in `harnack_log_norm`.** Use the round ball `ball 0 (min r¹_m r²_m)` inside the closed polydisc
   `Q(r¹_m, r²_m)`; the radii `min r¹_m r²_m → 1` still exhaust `D²`.
4. **Hypothesis (b) on the torus only** suffices (`lemma4_strong` needs slice counts on `T²` only, and the dilation
   maps `T²` onto `T_{r¹_n} × T_{r²_n}`); no neighbourhood `ϑ_n`.
5. **Hypothesis (c)** is exactly the normalization needed: `log|e_n(0)| = -∫_{T_{r_n}} log|h| ≥ -A`.

---

## 4. Lean proof plan

### 4.1 File and size

One file, `Theorem1Prime.lean`: ≈ 230 lines of statements/docstrings (scaffold) + ≈ 250 lines of proofs. **All proofs
were written and compile** against the current contract (Lean v4.36.0, with `-Dweak.linter.mathlibStandardSet=true`,
no warnings; statements identical to the scaffold): see the Appendix. The implementer can paste the Appendix as
`Theorem1Prime.lean` once the contract's dependencies are in place, re-run `lake build CharpentierOrtegaCerda.Theorem1Prime`
and fix whatever upstream renaming happened.

### 4.2 Helpers (in dependency order; lines ≈ proof length)

| Helper | Uses | ≈ lines |
|---|---|---|
| `mem_polydisc`, `isOpen_polydisc`, `dilate_apply`, `differentiable_dilate`, `dilate_dilate_inv` | `simp`, `IsOpen.prod`, `fun_prop` | 10 |
| `torus_eq_prod`, `isCompact_torus`, `torus_subset_ball` | `isCompact_sphere`, `IsCompact.prod`, `Prod.norm_def` | 8 |
| `exists_pos_le_norm` | `IsCompact.exists_isMinOn`, `ContinuousOn.norm` | 5 |
| `mem_thickening_torus_one` | `mem_thickening_iff`, `Prod.dist_eq`, `Complex.norm_real`, `abs_div`, `field_simp` | 15 |
| `exists_annuli_ne_zero` | `ContinuousOn.isOpen_inter_preimage`, `IsCompact.exists_thickening_subset_open` | 22 |
| `analyticOrderNatAt_comp_mul` | `analyticOrderAt_comp_of_deriv_ne_zero` | 5 |
| `zeroCount_comp_mul` | `finsum_mem_eq_of_bijOn` | 20 |
| `torusAverage_comp_dilate` | `Real.circleAverage_eq_circleAverage_zero_one` | 6 |
| `differentiableOn_comp_dilate` | `DifferentiableOn.comp` | 6 |
| `exists_unit_polydisc` | `lemma4_strong`, A4, A5, A7 | 60 |
| `exists_unit_of_torus` | A1–A3, `exists_unit_polydisc` | 35 |
| `norm_le_div_of_forall_mem_torus` | `norm_le_of_forall_mem_torus` | 6 |
| `exp_le_norm_of_harnack` | `harnack_log_norm`, `Real.le_log_iff_exp_le` | 15 |
| `exists_tendsto_of_eventually_bounded` | `exists_tendstoLocallyUniformlyOn_of_ultrafilter`, `Tendsto.limUnder_eq` | 35 |
| `exists_limit_unit` | B1–B5, C1–C6 | 60 |
| `theorem1'` | `exists_unit_of_torus`, `exists_limit_unit` | 20 |

### 4.3 Mathlib names (each checked with `#check` in v4.36.0)

`IsCompact.exists_thickening_subset_open`, `mem_thickening_iff`, `isCompact_sphere`, `IsCompact.prod`,
`IsCompact.exists_isMinOn`, `ContinuousOn.isOpen_inter_preimage`, `isOpen_compl_singleton`, `Prod.dist_eq`,
`Prod.norm_def`, `Complex.norm_real`, `analyticOrderAt_comp_of_deriv_ne_zero`, `finsum_mem_eq_of_bijOn`, `smul_ball`
(alternative), `Real.circleAverage_eq_circleAverage_zero_one`, `DifferentiableOn.comp`, `DifferentiableOn.congr`,
`DifferentiableOn.differentiableAt`, `DifferentiableAt.differentiableWithinAt`, `TendstoLocallyUniformlyOn.tendsto_at`,
`Filter.Tendsto.limUnder_eq`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually_const_lt`, `Filter.Tendsto.min`,
`Filter.Tendsto.norm`, `Filter.Tendsto.const_mul`, `le_of_tendsto`, `ge_of_tendsto`, `Ultrafilter.of`,
`Ultrafilter.of_le`, `eventually_atTop`, `Real.le_log_iff_exp_le`, `Real.log_le_log`, `Real.exp_log`, `le_div_iff₀`,
`inv_mul_le_iff₀`, `inv_mul_lt_iff₀`, `one_lt_inv₀`, `Complex.norm_two`. (`ball_prod_same` is in the root namespace,
not `Metric`.)

### 4.4 Risky steps / dependencies

- **No risky step inside M09** (all proofs compile with `lake build`, project linter options, no warnings, after the
  M02 contract change of 2026-11-25 to `norm_le_of_forall_mem_torus`). The risk is in the contract: `lemma4_strong` (M08) and the three
  M02 lemmas. If M08 changes the *form* of `lemma4_strong`'s conclusion, only `exists_unit_polydisc` must be adapted.
  If `lemma4_strong` were dropped, Theorem 1′ still follows from plain `lemma4`: weaken `exists_unit_polydisc` to the
  conclusions of `exists_unit_of_torus` (holomorphy on the open polydisc, bound on the open polydisc, normalization);
  but M11 needs the strong form (neighbourhood of the closed polydisc and the lower bound on the torus).
- Implementation traps met while writing the Appendix: (i) `exact hM _ hmem` in `exists_unit_polydisc` times out
  (unifier on `?z.2`); pass the point explicitly; (ii) the `show` linter: use `change` to unfold the `fun` in the goal
  of `theorem1'`; (iii) `Set.mem_setOf_eq` is deprecated in this Mathlib (`Set.mem_ofPred_eq`);
  (iv) `defs` on `ℂ` must be `noncomputable` (`polydisc`, `dilate`).

---

## 5. Notebook items

- **T (= SD E7), p. 345, TeX 1126.** "a solution `u^n` of `∂∂̄u^n = θ^n`" — the `i` is missing: `i∂∂̄u^n = θ^n`.
  *TeX:* `$\partial\ov\partial u^n=\theta^n$` → `$i\partial\ov\partial u^n=\theta^n$`.
- **G, p. 345, TeX 1121–1123 ("`θ^n = θ(r¹_nξ₁, r²_nξ₂)` is a dilated current such that `θ^n → θ`").** The notation
  must mean the pull-back `θ^n = δ_n^*θ` by `δ_n(ξ) = (r¹_nξ₁, r²_nξ₂)`, whose coefficients are
  `θ^n_{ij}(ξ) = r^i_n r^j_n θ_{ij}(δ_nξ)`; with this convention the slice masses are invariant,
  `∫_{|ξ₁|<1} θ^n_{11}(ξ₁, z₂) = ∫_{|η₁|<r¹_n} θ₁₁(η₁, r²_n z₂)` (the divisor form is `zeroCount_comp_mul`), and
  `θ^n → θ` weakly on `D²`. The convergence `θ^n → θ` is not used in the formalization: the units `e_n` are rescaled
  back to `D_{r¹_n} × D_{r²_n}` and the limit is taken in the original coordinates.
- **G (= SD H5), p. 345, TeX 1123–1124 ("(a) (b) and (c) on `θ` imply that `θ^n` satisfies (a′) (b′) and (c′)").**
  Asserted without proof. (a′): `Supp θ₁₂` is closed and misses the compact torus `T_{r¹_n} × T_{r²_n}`, so it misses
  a product of annuli around it; after dilation `θ^n_{12} = 0` on `{1 - δ_n < |ξ_i| < 1 + δ_n}`, which is (a′) with
  `r = r(n) = 1 - δ_n` depending on `n` (harmless: Lemma 4's constant does not depend on `r`). (b′): needs the corner
  `{r(n) < |z_i| < 1}` to be inside `δ_n^{-1}(ϑ_n)`, again by compactness with `r(n)` close to `1`. (c′):
  uniformly bounded in `n`: `δ_{∂D²}(δ_n^{-1}η) = min_i(1 - |η_i|/r^i_n) ≤ δ_{∂D²}(η)`, the coefficients of
  `δ_n^*θ` carry the factors `r^i_n r^j_n` and the change of variables `η = δ_nξ` in `ℂ²` costs `(r¹_n r²_n)^{-2}`,
  so `∫ δ_{∂D²}|θ^n| ≤ (min_i r^i_n)^{-2} ∫ δ_{∂D²}|θ|` (a factor `≥ 1` tending to `1`; e.g. for `θ₁₁` the net
  factor is `(r²_n)^{-2}`). In the formalization: the zero-free annuli come from
  `exists_annuli_ne_zero` (compactness, `s = s(n)`), (b′) is needed on `T²` only (exact rescaling `zeroCount_comp_mul`)
  and (c′) is replaced by the exact identity `torusAverage_comp_dilate`.
- **G, p. 345, TeX 1132–1134 ("with the same argument as in the end of the proof of Lemma 4 … we get a solution
  `u = lim u^{n_k}` … negative").** The end of Lemma 4's proof (p. 344) takes a weak limit "in the sense of measures"
  of an `L¹`-bounded sequence; to get a *plurisubharmonic* solution one needs the compactness of psh functions locally
  bounded above and not tending to `-∞` in `L¹_loc` (e.g. Hörmander, *Notions of convexity*, Thm 3.2.12) and the
  identification of the weak limit with its usc regularization; `u ≤ 0` holds a.e. and then everywhere by the
  sub-mean value property. Also, each `u^n` solves `i∂∂̄u^n = θ^n` on `D²`, and `i∂∂̄u = θ` needs `θ^n → θ`. *Divisor
  level (formalized):* Montel's theorem along an ultrafilter (no subsequence extraction) on each ball
  `ball 0 (min r¹_m r²_m)` and Harnack's inequality; the role of the `L¹` bound (ii) (preventing `u^n → -∞`) is played
  by the normalization `log|e_n(0)| ≥ -A`, i.e. by (c). **S/D.**
- **S.** The limit unit is zero-free because Harnack's lower bound passes to the pointwise limit; no Hurwitz theorem
  and no limit of `1/e_n` are needed (this simplifies README §3.5).
- **D (cross-reference NOTEBOOK D-05, D-06).** Formal (a) is "`h ≠ 0` on the tori" (stronger than "`Supp θ₁₂` misses
  the tori": e.g. `h = z₁ - a` with `|a| = r¹_n` satisfies the paper's (a) but not the formal one); formal (b) is on
  the tori only (weaker than on `ϑ_n`), and the neighbourhood `ϑ_n` becomes redundant because the slice counts on the
  torus are well defined when `h ≠ 0` there; formal (c) bounds the torus means of `log|h|` instead of the Blaschke mass.
  Theorem 1 provides exactly these hypotheses.
- **D.** Formal `r^i_n ∈ (0, 1)` (paper `[0, 1)`): the dilation by `0` is not invertible. Harmless (Theorem 1 chooses
  `η_i(t_n) > 0`).
- **N (= SD N2) inherited in (ii) of §2.3**: `‖u^n‖_{L¹} ≤ C(M + A)` relies on Lemma 4's `v ≤ CM` (not `v ≤ M`);
  immaterial here (not used at the divisor level).

---

## Appendix — verified proofs (`Theorem1Prime.lean` with all proofs; compiles against the contract, 2026-11-25)

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import CharpentierOrtegaCerda.Lemma4

/-!
# M09 — Theorem 1′ (divisor form)

Dilation and limit (§2.3, p. 345; blueprint `M09_Theorem1Prime.md`).

For every `n` the dilated function `h_n(w) = h(r¹_n w₁, r²_n w₂)` is holomorphic on a polydisc
`D_R × D_R`, `R > 1`, and has no zeros on a product of annuli around `T²` (compactness of the torus
`T_{r¹_n} × T_{r²_n}`); its slice counts on `T²` are those of `h` on `T_{r¹_n} × T_{r²_n}` and its
torus mean over `T²` is the mean of `log |h|` over `T_{r¹_n} × T_{r²_n}`.  `lemma4_strong` gives a
unit `E_n`; rescaled back, `e_n(z) = E_n(z₁/r¹_n, z₂/r²_n)` is a unit on `D_{r¹_n} × D_{r²_n}` with
`|h e_n| ≤ 2^M` and `log |e_n(0)| ≥ -A`.  The maximum principle on the tori `T_{r¹_m} × T_{r²_m}`
(where `|h| ≥ c_m > 0`) and Harnack's inequality give two-sided bounds for `e_n` on every ball
`ball 0 (min r¹_m r²_m)`, `n` large; Montel's theorem along an ultrafilter finer than `atTop`
gives a holomorphic limit `g`, zero-free by the lower bound, with `|h g| ≤ 2^M`.  Then
`f = 2^{-M} g h`.

## Main statements

* `COC.theorem1'`: Theorem 1′, divisor form (statement frozen; see `blueprint/README.md` §4).
* `COC.Theorem1Prime.exists_unit_polydisc`: Lemma 4 (strong form) on a polydisc
  `D_{ρ₁} × D_{ρ₂}`, by dilation (reusable in §3, module M11).
* `COC.Theorem1Prime.exists_tendsto_of_eventually_bounded`: Montel + gluing on `D²`.
* `COC.Theorem1Prime.exists_limit_unit`: the limit unit of §2.3.

The helpers live in the namespace `COC.Theorem1Prime` to avoid name clashes with helpers of
other modules written in parallel; they can be moved (e.g. to `Polydisc.lean`) later.
-/

open Metric Set Filter Topology

namespace COC

namespace Theorem1Prime

/-! ### Polydiscs, tori, dilations -/

/-- The open polydisc `D_{ρ₁} × D_{ρ₂}`. -/
noncomputable def polydisc (ρ₁ ρ₂ : ℝ) : Set (ℂ × ℂ) :=
  ball (0 : ℂ) ρ₁ ×ˢ ball (0 : ℂ) ρ₂

@[simp]
theorem mem_polydisc {ρ₁ ρ₂ : ℝ} {z : ℂ × ℂ} :
    z ∈ polydisc ρ₁ ρ₂ ↔ ‖z.1‖ < ρ₁ ∧ ‖z.2‖ < ρ₂ := by
  simp [polydisc]

theorem isOpen_polydisc (ρ₁ ρ₂ : ℝ) : IsOpen (polydisc ρ₁ ρ₂) := by
  exact isOpen_ball.prod isOpen_ball

/-- The dilation `(w₁, w₂) ↦ (ρ₁ w₁, ρ₂ w₂)`. -/
noncomputable def dilate (ρ₁ ρ₂ : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  ((ρ₁ : ℂ) * w.1, (ρ₂ : ℂ) * w.2)

@[simp]
theorem dilate_apply (ρ₁ ρ₂ : ℝ) (w : ℂ × ℂ) :
    dilate ρ₁ ρ₂ w = ((ρ₁ : ℂ) * w.1, (ρ₂ : ℂ) * w.2) := by
  rfl

theorem differentiable_dilate (ρ₁ ρ₂ : ℝ) : Differentiable ℂ (dilate ρ₁ ρ₂) := by
  unfold dilate; fun_prop

theorem dilate_dilate_inv {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (z : ℂ × ℂ) :
    dilate ρ₁ ρ₂ (dilate ρ₁⁻¹ ρ₂⁻¹ z) = z := by
  have h₁ : (ρ₁ : ℂ) ≠ 0 := by exact_mod_cast hρ₁
  have h₂ : (ρ₂ : ℂ) ≠ 0 := by exact_mod_cast hρ₂
  ext <;> simp [dilate, h₁, h₂]

theorem torus_eq_prod (ρ₁ ρ₂ : ℝ) : torus ρ₁ ρ₂ = sphere (0 : ℂ) ρ₁ ×ˢ sphere (0 : ℂ) ρ₂ := by
  ext z; simp [torus]

theorem isCompact_torus (ρ₁ ρ₂ : ℝ) : IsCompact (torus ρ₁ ρ₂) := by
  rw [torus_eq_prod]; exact (isCompact_sphere _ _).prod (isCompact_sphere _ _)

theorem torus_subset_ball {ρ₁ ρ₂ R : ℝ} (h₁ : ρ₁ < R) (h₂ : ρ₂ < R) :
    torus ρ₁ ρ₂ ⊆ ball (0 : ℂ × ℂ) R := by
  intro z hz
  rw [mem_ball_zero_iff, Prod.norm_def, hz.1, hz.2]
  exact max_lt h₁ h₂

/-- A continuous function without zeros on a compact set is bounded below there by a positive
constant. -/
theorem exists_pos_le_norm {h : ℂ × ℂ → ℂ} {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hc : ContinuousOn h K) (hne : ∀ z ∈ K, h z ≠ 0) : ∃ c > 0, ∀ z ∈ K, c ≤ ‖h z‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hKne hc.norm
  exact ⟨‖h x‖, norm_pos_iff.2 (hne x hx), fun z hz ↦ hmin hz⟩

/-! ### A zero-free product of annuli around `T²` -/

/-- A point whose coordinates have moduli `δ`-close to `1` is `δ`-close to `T²` (sup norm): the
nearest point is `(z₁/|z₁|, z₂/|z₂|)`. -/
theorem mem_thickening_torus_one {δ : ℝ} {z : ℂ × ℂ} (hz₁ : z.1 ≠ 0) (hz₂ : z.2 ≠ 0)
    (h₁ : |‖z.1‖ - 1| < δ) (h₂ : |‖z.2‖ - 1| < δ) : z ∈ thickening δ (torus 1 1) := by
  have key : ∀ w : ℂ, w ≠ 0 → ‖w - w / (‖w‖ : ℂ)‖ = |‖w‖ - 1| := by
    intro w hw
    have hn : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hw
    have hn' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    have : w - w / (‖w‖ : ℂ) = w * (((‖w‖ - 1) / ‖w‖ : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
    field_simp
  rw [mem_thickening_iff]
  refine ⟨(z.1 / (‖z.1‖ : ℂ), z.2 / (‖z.2‖ : ℂ)), ?_, ?_⟩
  · simp [torus, hz₁, hz₂]
  · rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, key _ hz₁, key _ hz₂]
    exact max_lt h₁ h₂

/-- If `H` is continuous on `D_{R₀} × D_{R₀}` (`R₀ > 1`) and has no zeros on `T²`, then it has no
zeros on a product of annuli `{s < |z_i| < R}` with `0 ≤ s < 1 < R ≤ R₀`.  (With `δ` from
`IsCompact.exists_thickening_subset_open`: `s = 1 - δ'`, `R = 1 + δ'`,
`δ' = min (min δ (R₀ - 1)) (1/2)`.) -/
theorem exists_annuli_ne_zero {H : ℂ × ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hH : ContinuousOn H (ball 0 R₀)) (hT : ∀ z ∈ torus 1 1, H z ≠ 0) :
    ∃ s R : ℝ, 0 ≤ s ∧ s < 1 ∧ 1 < R ∧ R ≤ R₀ ∧
      ∀ z : ℂ × ℂ, s < ‖z.1‖ → ‖z.1‖ < R → s < ‖z.2‖ → ‖z.2‖ < R → H z ≠ 0 := by
  have hopen : IsOpen (ball (0 : ℂ × ℂ) R₀ ∩ H ⁻¹' {0}ᶜ) :=
    hH.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hsub : torus 1 1 ⊆ ball (0 : ℂ × ℂ) R₀ ∩ H ⁻¹' {0}ᶜ := fun z hz ↦
    ⟨torus_subset_ball hR₀ hR₀ hz, hT z hz⟩
  obtain ⟨δ, hδ, hth⟩ := (isCompact_torus 1 1).exists_thickening_subset_open hopen hsub
  set δ' := min (min δ (R₀ - 1)) (1 / 2)
  have hδ'0 : 0 < δ' := lt_min (lt_min hδ (by linarith)) (by norm_num)
  have hδ'1 : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'2 : δ' ≤ R₀ - 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'3 : δ' ≤ 1 / 2 := min_le_right _ _
  refine ⟨1 - δ', 1 + δ', by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro z h1 h1' h2 h2'
  have hz1 : z.1 ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hz2 : z.2 ≠ 0 := by
    intro h; rw [h, norm_zero] at h2; linarith
  exact (hth (mem_thickening_torus_one (δ := δ) hz1 hz2
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith))).2

/-! ### Rescaling of zero counts and torus means -/

/-- The order of vanishing is invariant under the dilation `w ↦ c w`, `c ≠ 0`. -/
theorem analyticOrderNatAt_comp_mul {g : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    analyticOrderNatAt (fun w ↦ g (c * w)) a = analyticOrderNatAt g (c * a) := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ c * w) a := by fun_prop
  have h2 : deriv (fun w : ℂ ↦ c * w) a ≠ 0 := by simpa using hc
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := g) h1 h2
  simp only [analyticOrderNatAt]
  exact congrArg ENat.toNat this

/-- The zeros of `w ↦ g(c w)` in `D_ρ` are those of `g` in `D_{cρ}` (`c > 0`). -/
theorem zeroCount_comp_mul {g : ℂ → ℂ} {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    zeroCount (fun w ↦ g ((c : ℂ) * w)) ρ = zeroCount g (c * ρ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold zeroCount
  refine finsum_mem_eq_of_bijOn (fun w ↦ (c : ℂ) * w) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩
    · intro w hw
      simp only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hc] at hw ⊢
      exact mul_lt_mul_of_pos_left hw hc
    · intro x _ y _ hxy
      exact mul_left_cancel₀ hc' hxy
    · intro w hw
      refine ⟨w / c, ?_, ?_⟩
      · simp only [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hc] at hw ⊢
        rwa [div_lt_iff₀ hc, mul_comm]
      · simp only; field_simp
  · intro x _
    exact analyticOrderNatAt_comp_mul hc' x

/-- The mean of `u ∘ dilate ρ₁ ρ₂` over `T²` is the mean of `u` over `T_{ρ₁} × T_{ρ₂}`. -/
theorem torusAverage_comp_dilate (u : ℂ × ℂ → ℝ) (ρ₁ ρ₂ : ℝ) :
    torusAverage (fun z ↦ u (dilate ρ₁ ρ₂ z)) 1 1 = torusAverage u ρ₁ ρ₂ := by
  unfold torusAverage
  rw [Real.circleAverage_eq_circleAverage_zero_one (R := ρ₁)]
  congr 1
  ext w₁
  rw [Real.circleAverage_eq_circleAverage_zero_one (R := ρ₂)]
  simp [dilate]

/-! ### Lemma 4 on a polydisc -/

/-- The dilation `h ∘ dilate ρ₁ ρ₂` of a holomorphic function on `D²` is holomorphic on
`D_R × D_R` when `R ρ_i ≤ 1`. -/
theorem differentiableOn_comp_dilate {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ R : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hRρ₁ : R * ρ₁ ≤ 1) (hRρ₂ : R * ρ₂ ≤ 1) :
    DifferentiableOn ℂ (fun w ↦ h (dilate ρ₁ ρ₂ w)) (ball 0 R) := by
  refine hh.comp (differentiable_dilate ρ₁ ρ₂).differentiableOn ?_
  intro w hw
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
  rw [mem_ball_zero_iff, Prod.norm_def, dilate_apply, max_lt_iff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁, abs_of_pos hρ₂]
  constructor <;> nlinarith [norm_nonneg w.1, norm_nonneg w.2]

/-- **Lemma 4 on a polydisc** (strong form, by dilation).  Let `0 < ρ_i`, `0 ≤ s < 1 < R`,
`R ρ_i ≤ 1`, and suppose that the dilation `w ↦ h(ρ₁ w₁, ρ₂ w₂)` has no zeros on the product of
annuli `{s < |w_i| < R}` and that the slice counts of `h` on `T_{ρ₁} × T_{ρ₂}` are at most `M`.
Then there is a holomorphic unit `e` on a neighbourhood `D_{R' ρ₁} × D_{R' ρ₂}` of the closed
polydisc with `|h e| ≤ 2^M` on the closed polydisc, `|h e| ≥ (1 - s)^M` on `T_{ρ₁} × T_{ρ₂}` and
`log |e(0)| = -∫_{T_{ρ₁} × T_{ρ₂}} log |h| dσ`.  (`e = E ∘ dilate ρ₁⁻¹ ρ₂⁻¹`, `E` from
`lemma4_strong` applied to `h ∘ dilate ρ₁ ρ₂`.) -/
theorem exists_unit_polydisc {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ s R : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hs0 : 0 ≤ s) (hs : s < 1) (hR : 1 < R)
    (hRρ₁ : R * ρ₁ ≤ 1) (hRρ₂ : R * ρ₂ ≤ 1)
    (hne : ∀ w : ℂ × ℂ, s < ‖w.1‖ → ‖w.1‖ < R → s < ‖w.2‖ → ‖w.2‖ < R →
      h (dilate ρ₁ ρ₂ w) ≠ 0) {M : ℕ}
    (hM : ∀ z ∈ torus ρ₁ ρ₂,
      zeroCount (fun w ↦ h (w, z.2)) ρ₁ + zeroCount (fun w ↦ h (z.1, w)) ρ₂ ≤ M) :
    ∃ R' > 1, ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (polydisc (R' * ρ₁) (R' * ρ₂)) ∧
      (∀ z ∈ polydisc (R' * ρ₁) (R' * ρ₂), e z ≠ 0) ∧
      (∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρ₁ → ‖z.2‖ ≤ ρ₂ → ‖h z * e z‖ ≤ 2 ^ M) ∧
      (∀ z ∈ torus ρ₁ ρ₂, (1 - s) ^ M ≤ ‖h z * e z‖) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ₁ ρ₂ := by
  set H : ℂ × ℂ → ℂ := fun w ↦ h (dilate ρ₁ ρ₂ w) with hHdef
  have hH : DifferentiableOn ℂ H (ball 0 R) := differentiableOn_comp_dilate hh hρ₁ hρ₂ hRρ₁ hRρ₂
  have hnorm1 : ∀ w : ℂ, ‖(ρ₁ : ℂ) * w‖ = ρ₁ * ‖w‖ := fun w ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁]
  have hnorm2 : ∀ w : ℂ, ‖(ρ₂ : ℂ) * w‖ = ρ₂ * ‖w‖ := fun w ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₂]
  have hHM : ∀ z ∈ torus 1 1,
      zeroCount (fun w ↦ H (w, z.2)) 1 + zeroCount (fun w ↦ H (z.1, w)) 1 ≤ M := by
    intro z hz
    have h1 : zeroCount (fun w ↦ H (w, z.2)) 1 =
        zeroCount (fun v ↦ h (v, (ρ₂ : ℂ) * z.2)) ρ₁ := by
      simpa [hHdef] using zeroCount_comp_mul (g := fun v ↦ h (v, (ρ₂ : ℂ) * z.2)) hρ₁ 1
    have h2 : zeroCount (fun w ↦ H (z.1, w)) 1 =
        zeroCount (fun v ↦ h ((ρ₁ : ℂ) * z.1, v)) ρ₂ := by
      simpa [hHdef] using zeroCount_comp_mul (g := fun v ↦ h ((ρ₁ : ℂ) * z.1, v)) hρ₂ 1
    rw [h1, h2]
    have hmem : ((ρ₁ : ℂ) * z.1, (ρ₂ : ℂ) * z.2) ∈ torus ρ₁ ρ₂ := by
      simp only [torus, mem_ofPred_eq, hnorm1, hnorm2, hz.1, hz.2, mul_one]
      exact ⟨trivial, trivial⟩
    exact hM ((ρ₁ : ℂ) * z.1, (ρ₂ : ℂ) * z.2) hmem
  obtain ⟨R', hR', E, hE, hE0, hEb, hEl, hE0v⟩ := lemma4_strong hR hs0 hs hH hne hHM
  have hinv : ∀ z : ℂ × ℂ, H (dilate ρ₁⁻¹ ρ₂⁻¹ z) = h z := fun z ↦ by
    simp only [hHdef, dilate_dilate_inv hρ₁.ne' hρ₂.ne']
  set e : ℂ × ℂ → ℂ := fun z ↦ E (dilate ρ₁⁻¹ ρ₂⁻¹ z) with hedef
  have hmaps : ∀ z ∈ polydisc (R' * ρ₁) (R' * ρ₂), dilate ρ₁⁻¹ ρ₂⁻¹ z ∈ ball (0 : ℂ × ℂ) R' := by
    intro z hz
    rw [mem_polydisc] at hz
    rw [mem_ball_zero_iff, Prod.norm_def, dilate_apply, max_lt_iff]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₁,
      abs_of_pos hρ₂]
    constructor
    · rw [inv_mul_lt_iff₀ hρ₁]; linarith
    · rw [inv_mul_lt_iff₀ hρ₂]; linarith
  refine ⟨R', hR', e, ?_, fun z hz ↦ hE0 _ (hmaps z hz), ?_, ?_, ?_⟩
  · exact hE.comp (differentiable_dilate _ _).differentiableOn hmaps
  · intro z hz₁ hz₂
    rw [← hinv z]
    apply hEb
    rw [mem_closedBall_zero_iff, Prod.norm_def, dilate_apply, max_le_iff]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₁,
      abs_of_pos hρ₂]
    exact ⟨by rw [inv_mul_le_iff₀ hρ₁]; linarith, by rw [inv_mul_le_iff₀ hρ₂]; linarith⟩
  · intro z hz
    rw [← hinv z]
    apply hEl
    simp only [torus, mem_ofPred_eq, dilate_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos hρ₁, abs_of_pos hρ₂, hz.1, hz.2]
    exact ⟨inv_mul_cancel₀ hρ₁.ne', inv_mul_cancel₀ hρ₂.ne'⟩
  · have : dilate ρ₁⁻¹ ρ₂⁻¹ 0 = 0 := by simp [dilate]
    simp only [hedef, this, hE0v, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_exp, hHdef]
    rw [torusAverage_comp_dilate (fun z ↦ Real.log ‖h z‖)]

/-- **One step of §2.3.**  If `h` has no zeros on the torus `T_{ρ₁} × T_{ρ₂}` (`0 < ρ_i < 1`) and
its slice counts there are at most `M`, there is a holomorphic unit `e` on `D_{ρ₁} × D_{ρ₂}` with
`|h e| ≤ 2^M` and `log |e(0)| = -∫_{T_{ρ₁} × T_{ρ₂}} log |h| dσ`. -/
theorem exists_unit_of_torus {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1) (hρ₂ : ρ₂ ∈ Ioo (0 : ℝ) 1)
    (ha : ∀ z ∈ torus ρ₁ ρ₂, h z ≠ 0) {M : ℕ}
    (hb : ∀ z ∈ torus ρ₁ ρ₂,
      zeroCount (fun w ↦ h (w, z.2)) ρ₁ + zeroCount (fun w ↦ h (z.1, w)) ρ₂ ≤ M) :
    ∃ e : ℂ × ℂ → ℂ, DifferentiableOn ℂ e (polydisc ρ₁ ρ₂) ∧
      (∀ z ∈ polydisc ρ₁ ρ₂, e z ≠ 0) ∧ (∀ z ∈ polydisc ρ₁ ρ₂, ‖h z * e z‖ ≤ 2 ^ M) ∧
      Real.log ‖e 0‖ = -torusAverage (fun z ↦ Real.log ‖h z‖) ρ₁ ρ₂ := by
  obtain ⟨h₁0, h₁1⟩ := hρ₁
  obtain ⟨h₂0, h₂1⟩ := hρ₂
  set R₀ := min ρ₁⁻¹ ρ₂⁻¹
  have hR₀1 : 1 < R₀ := lt_min (one_lt_inv₀ h₁0 |>.2 h₁1) (one_lt_inv₀ h₂0 |>.2 h₂1)
  have hR₀ρ₁ : R₀ * ρ₁ ≤ 1 := by
    calc R₀ * ρ₁ ≤ ρ₁⁻¹ * ρ₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) h₁0.le
      _ = 1 := inv_mul_cancel₀ h₁0.ne'
  have hR₀ρ₂ : R₀ * ρ₂ ≤ 1 := by
    calc R₀ * ρ₂ ≤ ρ₂⁻¹ * ρ₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) h₂0.le
      _ = 1 := inv_mul_cancel₀ h₂0.ne'
  have hT : ∀ w ∈ torus 1 1, h (dilate ρ₁ ρ₂ w) ≠ 0 := by
    intro w hw
    apply ha
    simp only [torus, mem_ofPred_eq] at hw ⊢
    simp [hw.1, hw.2, abs_of_pos h₁0, abs_of_pos h₂0]
  obtain ⟨s, R, hs0, hs1, hR1, hRR₀, hne⟩ := exists_annuli_ne_zero hR₀1
    (differentiableOn_comp_dilate hh h₁0 h₂0 hR₀ρ₁ hR₀ρ₂).continuousOn hT
  have hRρ₁ : R * ρ₁ ≤ 1 := (mul_le_mul_of_nonneg_right hRR₀ h₁0.le).trans hR₀ρ₁
  have hRρ₂ : R * ρ₂ ≤ 1 := (mul_le_mul_of_nonneg_right hRR₀ h₂0.le).trans hR₀ρ₂
  obtain ⟨R', hR', e, he, he0, hbd, -, hlog⟩ :=
    exists_unit_polydisc hh h₁0 h₂0 hs0 hs1 hR1 hRρ₁ hRρ₂ hne hb
  have hsub : polydisc ρ₁ ρ₂ ⊆ polydisc (R' * ρ₁) (R' * ρ₂) := by
    intro z hz
    rw [mem_polydisc] at hz ⊢
    exact ⟨hz.1.trans (lt_mul_left h₁0 hR'), hz.2.trans (lt_mul_left h₂0 hR')⟩
  exact ⟨e, he.mono hsub, fun z hz ↦ he0 z (hsub hz),
    fun z hz ↦ hbd z (mem_polydisc.1 hz).1.le (mem_polydisc.1 hz).2.le, hlog⟩

/-! ### Two-sided local bounds -/

/-- **Upper bound** (maximum principle on a torus where `|h| ≥ c`): if `|h e| ≤ C` on `U` and
`|h| ≥ c > 0` on `T_{ρ₁} × T_{ρ₂}`, then `|e| ≤ C / c` on the closed polydisc. -/
theorem norm_le_div_of_forall_mem_torus {h e : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (he : DifferentiableOn ℂ e U) {ρ₁ ρ₂ c C : ℝ}
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ ρ₁ → ‖z.2‖ ≤ ρ₂ → z ∈ U) (hc : 0 < c)
    (hhc : ∀ z ∈ torus ρ₁ ρ₂, c ≤ ‖h z‖) (hC : ∀ z ∈ U, ‖h z * e z‖ ≤ C) {z : ℂ × ℂ}
    (hz₁ : ‖z.1‖ ≤ ρ₁) (hz₂ : ‖z.2‖ ≤ ρ₂) : ‖e z‖ ≤ C / c := by
  refine norm_le_of_forall_mem_torus hU he hsub (fun w hw ↦ ?_) hz₁ hz₂
  rw [le_div_iff₀ hc]
  calc ‖e w‖ * c ≤ ‖e w‖ * ‖h w‖ := mul_le_mul_of_nonneg_left (hhc w hw) (norm_nonneg _)
    _ = ‖h w * e w‖ := by rw [norm_mul, mul_comm]
    _ ≤ C := hC w (hsub w hw.1.le hw.2.le)

/-- **Lower bound** (Harnack): a holomorphic unit `e` on `D_R × D_R` with `|e| ≤ B` and
`log |e(0)| ≥ -A` satisfies `|e(z)| ≥ exp(log B - ((R + |z|)/(R - |z|))² (log B + A))`. -/
theorem exp_le_norm_of_harnack {e : ℂ × ℂ → ℂ} {R B A : ℝ}
    (he : DifferentiableOn ℂ e (ball 0 R)) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) R, e z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ × ℂ) R, ‖e z‖ ≤ B) (hA : -A ≤ Real.log ‖e 0‖) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ × ℂ) R) :
    Real.exp (Real.log B - ((R + ‖z‖) / (R - ‖z‖)) ^ 2 * (Real.log B + A)) ≤ ‖e z‖ := by
  have hzR : ‖z‖ < R := mem_ball_zero_iff.1 hz
  have hlog : ∀ w ∈ ball (0 : ℂ × ℂ) R, Real.log ‖e w‖ ≤ Real.log B := fun w hw ↦
    Real.log_le_log (norm_pos_iff.2 (he0 w hw)) (hB w hw)
  have H := harnack_log_norm (norm_nonneg z) hzR he he0 hlog (mem_closedBall_zero_iff.2 le_rfl)
  have hK : 0 ≤ ((R + ‖z‖) / (R - ‖z‖)) ^ 2 := sq_nonneg _
  have H2 : ((R + ‖z‖) / (R - ‖z‖)) ^ 2 * (Real.log B - Real.log ‖e 0‖) ≤
      ((R + ‖z‖) / (R - ‖z‖)) ^ 2 * (Real.log B + A) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  rw [← Real.le_log_iff_exp_le (norm_pos_iff.2 (he0 z hz))]
  linarith

/-! ### The limit -/

/-- **Montel and gluing.**  Let `R_m → 1` and let `e_n` be holomorphic and bounded by `B_m` on
`ball 0 R_m` for `n ≥ N_m`.  Along an ultrafilter `𝒰 ≤ atTop`, `e_n` converges pointwise on `D²`
to a holomorphic function.  (Montel on each `ball 0 R_m` for the family `e_{max n N_m}`; the
limits agree with `z ↦ limUnder 𝒰 (e · z)`.) -/
theorem exists_tendsto_of_eventually_bounded (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {e : ℕ → ℂ × ℂ → ℂ} {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 1)) {N : ℕ → ℕ} {B : ℕ → ℝ}
    (he : ∀ m n, N m ≤ n → DifferentiableOn ℂ (e n) (ball 0 (R m)))
    (hB : ∀ m n, N m ≤ n → ∀ z ∈ ball (0 : ℂ × ℂ) (R m), ‖e n z‖ ≤ B m) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (g z)) := by
  -- Montel on each ball
  have hM : ∀ m, ∃ gm : ℂ × ℂ → ℂ, DifferentiableOn ℂ gm (ball 0 (R m)) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) (R m), Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (gm z)) := by
    intro m
    obtain ⟨gm, hgm, -, hlim⟩ := exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰 isOpen_ball
      (F := fun n ↦ e (max n (N m))) (fun n ↦ he m _ (le_max_right _ _))
      (M := fun _ ↦ B m) continuousOn_const (fun n z hz ↦ hB m _ (le_max_right _ _) z hz)
    refine ⟨gm, hgm, fun z hz ↦ ?_⟩
    refine (hlim.tendsto_at hz).congr' ?_
    have : ∀ᶠ n in (atTop : Filter ℕ), e (max n (N m)) z = e n z := by
      filter_upwards [eventually_ge_atTop (N m)] with n hn
      rw [max_eq_left hn]
    exact h𝒰 this
  choose gm hgm hgml using hM
  have hex : ∀ z ∈ ball (0 : ℂ × ℂ) 1, ∃ m, z ∈ ball (0 : ℂ × ℂ) (R m) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨m, hm⟩ := (hR.eventually_const_lt hz).exists
    exact ⟨m, mem_ball_zero_iff.2 hm⟩
  let g : ℂ × ℂ → ℂ := fun z ↦ limUnder (𝒰 : Filter ℕ) (fun n ↦ e n z)
  have hg : ∀ m, ∀ z ∈ ball (0 : ℂ × ℂ) (R m), g z = gm m z :=
    fun m z hz ↦ (hgml m z hz).limUnder_eq
  refine ⟨g, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hex z hz
    have : DifferentiableOn ℂ g (ball 0 (R m)) := (hgm m).congr (hg m)
    exact (this.differentiableAt (isOpen_ball.mem_nhds hm)).differentiableWithinAt
  · obtain ⟨m, hm⟩ := hex z hz
    rw [hg m z hm]
    exact hgml m z hm

/-- **The limit unit of §2.3.**  Under (a) and the conclusions of `exists_unit_of_torus` for every
`n` (`|h e_n| ≤ B`, with `B = 2^M`, and `log |e_n(0)| ≥ -A`, from (c)), the units `e_n` converge
pointwise along any ultrafilter `𝒰 ≤ atTop` to a holomorphic unit `g` on `D²` with `|h g| ≤ B`.
(Also the interface for §3, module M11: pointwise convergence lets further bounds pass to `g`.) -/
theorem exists_limit_unit (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ n, r₁ n ∈ Ioo (0 : ℝ) 1)
    (hr₂ : ∀ n, r₂ n ∈ Ioo (0 : ℝ) 1) (hr₁1 : Tendsto r₁ atTop (𝓝 1))
    (hr₂1 : Tendsto r₂ atTop (𝓝 1)) (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0) {B A : ℝ}
    {e : ℕ → ℂ × ℂ → ℂ} (he : ∀ n, DifferentiableOn ℂ (e n) (polydisc (r₁ n) (r₂ n)))
    (he0 : ∀ n, ∀ z ∈ polydisc (r₁ n) (r₂ n), e n z ≠ 0)
    (hbd : ∀ n, ∀ z ∈ polydisc (r₁ n) (r₂ n), ‖h z * e n z‖ ≤ B)
    (hA : ∀ n, -A ≤ Real.log ‖e n 0‖) :
    ∃ g : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, g z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖h z * g z‖ ≤ B) ∧
      ∀ z ∈ ball (0 : ℂ × ℂ) 1, Tendsto (fun n ↦ e n z) (𝒰 : Filter ℕ) (𝓝 (g z)) := by
  -- B1: lower bounds of |h| on the tori
  have hc : ∀ m, ∃ c > 0, ∀ z ∈ torus (r₁ m) (r₂ m), c ≤ ‖h z‖ := fun m ↦
    exists_pos_le_norm (isCompact_torus _ _)
      (hh.continuousOn.mono (torus_subset_ball (hr₁ m).2 (hr₂ m).2)) (ha m)
  choose c hc0 hc using hc
  -- B2: indices
  have hN : ∀ m, ∃ N, ∀ n, N ≤ n → r₁ m < r₁ n ∧ r₂ m < r₂ n := fun m ↦
    eventually_atTop.1 ((hr₁1.eventually_const_lt (hr₁ m).2).and
      (hr₂1.eventually_const_lt (hr₂ m).2))
  choose N hN using hN
  set R : ℕ → ℝ := fun m ↦ min (r₁ m) (r₂ m)
  have hsubR : ∀ m n, N m ≤ n → ball (0 : ℂ × ℂ) (R m) ⊆ polydisc (r₁ n) (r₂ n) := by
    intro m n hn z hz
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, lt_min_iff, lt_min_iff] at hz
    exact mem_polydisc.2 ⟨hz.1.1.trans (hN m n hn).1, hz.2.2.trans (hN m n hn).2⟩
  -- B3: upper bound
  have hup : ∀ m n, N m ≤ n → ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ m → ‖z.2‖ ≤ r₂ m →
      ‖e n z‖ ≤ B / c m := by
    intro m n hn z hz₁ hz₂
    exact norm_le_div_of_forall_mem_torus (isOpen_polydisc _ _) (he n)
      (fun w hw₁ hw₂ ↦ mem_polydisc.2 ⟨hw₁.trans_lt (hN m n hn).1,
        hw₂.trans_lt (hN m n hn).2⟩) (hc0 m) (hc m) (hbd n) hz₁ hz₂
  have hupR : ∀ m n, N m ≤ n → ∀ z ∈ ball (0 : ℂ × ℂ) (R m), ‖e n z‖ ≤ B / c m := by
    intro m n hn z hz
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, lt_min_iff, lt_min_iff] at hz
    exact hup m n hn z hz.1.1.le hz.2.2.le
  have hR1 : Tendsto R atTop (𝓝 1) := by simpa using hr₁1.min hr₂1
  obtain ⟨g, hg, hgl⟩ := exists_tendsto_of_eventually_bounded 𝒰 h𝒰 hR1 (N := N)
    (fun m n hn ↦ (he n).mono (hsubR m n hn)) hupR
  have hex : ∀ z ∈ ball (0 : ℂ × ℂ) 1, ∃ m, z ∈ ball (0 : ℂ × ℂ) (R m) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨m, hm⟩ := (hR1.eventually_const_lt hz).exists
    exact ⟨m, mem_ball_zero_iff.2 hm⟩
  refine ⟨g, hg, fun z hz ↦ ?_, fun z hz ↦ ?_, hgl⟩
  · obtain ⟨m, hm⟩ := hex z hz
    have hlow : ∀ᶠ n in (𝒰 : Filter ℕ), Real.exp (Real.log (B / c m) -
        ((R m + ‖z‖) / (R m - ‖z‖)) ^ 2 * (Real.log (B / c m) + A)) ≤ ‖e n z‖ := by
      refine h𝒰 ?_
      filter_upwards [eventually_ge_atTop (N m)] with n hn
      exact exp_le_norm_of_harnack ((he n).mono (hsubR m n hn))
        (fun w hw ↦ he0 n w (hsubR m n hn hw)) (hupR m n hn) (hA n) hm
    have := ge_of_tendsto (hgl z hz).norm hlow
    exact norm_pos_iff.1 ((Real.exp_pos _).trans_le this)
  · obtain ⟨m, hm⟩ := hex z hz
    refine le_of_tendsto ((hgl z hz).const_mul (h z)).norm (h𝒰 ?_)
    filter_upwards [eventually_ge_atTop (N m)] with n hn
    exact hbd n z (hsubR m n hn hm)

end Theorem1Prime

/-- **Theorem 1′** (p. 334, divisor form).  (a) `h` has no zeros on the tori `T_{r₁ n} × T_{r₂ n}`;
(b) the slice counts on these tori are bounded by `M`; (c) the means of `log |h|` over these tori
are bounded above.  Then there is a negative solution `u = log |f|` of `i∂∂̄u = θ_h`: `|f| ≤ 1` and
`f` defines the divisor of `h`. -/
theorem theorem1' {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {r₁ r₂ : ℕ → ℝ}
    (hr₁ : ∀ n, r₁ n ∈ Ioo (0 : ℝ) 1) (hr₂ : ∀ n, r₂ n ∈ Ioo (0 : ℝ) 1)
    (hr₁1 : Tendsto r₁ atTop (𝓝 1)) (hr₂1 : Tendsto r₂ atTop (𝓝 1))
    (ha : ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n), h z ≠ 0)
    (hb : ∃ M : ℕ, ∀ n, ∀ z ∈ torus (r₁ n) (r₂ n),
      zeroCount (fun w ↦ h (w, z.2)) (r₁ n) + zeroCount (fun w ↦ h (z.1, w)) (r₂ n) ≤ M)
    (hc : ∃ A : ℝ, ∀ n, torusAverage (fun z ↦ Real.log ‖h z‖) (r₁ n) (r₂ n) ≤ A) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ × ℂ) 1, ‖f z‖ ≤ 1) ∧
      SameDivisorOn f h (ball 0 1) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨A, hA⟩ := hc
  choose e he he0 hbd hlog using fun n ↦
    Theorem1Prime.exists_unit_of_torus hh (hr₁ n) (hr₂ n) (ha n) (hM n)
  obtain ⟨g, hg, hg0, hgb, -⟩ :=
    Theorem1Prime.exists_limit_unit (Ultrafilter.of atTop) (Ultrafilter.of_le _) hh hr₁ hr₂ hr₁1
      hr₂1 ha he he0 hbd (A := A) (fun n ↦ by rw [hlog n]; linarith [hA n])
  refine ⟨fun z ↦ ((2 : ℂ) ^ M)⁻¹ * g z * h z, (differentiableOn_const _).mul hg |>.mul hh,
    fun z hz ↦ ?_, ⟨fun z ↦ ((2 : ℂ) ^ M)⁻¹ * g z, (differentiableOn_const _).mul hg,
      fun z hz ↦ mul_ne_zero (by simp) (hg0 z hz), fun z _ ↦ rfl⟩⟩
  have := hgb z hz
  change ‖((2 : ℂ) ^ M)⁻¹ * g z * h z‖ ≤ 1
  rw [mul_assoc, norm_mul, norm_inv, norm_pow, Complex.norm_two, mul_comm (g z)]
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact this

end COC
```

## Implementation notes

- Proved as in the Appendix, with the review fixes (rv4 m1, m2, m4, m5, m6): `theorem1'` (radii in
  `Ico 0 1`) is proved from `theorem1'_of_pos`; `mem_thickening_torus_one` has a `z_i = 0` case (nearest
  unit-circle point `1`), so `exists_annuli_ne_zero` no longer needs nonvanishing of coordinates.
- The three torus duplicates were deleted (Basic's `isCompact_torus`, `torus_subset_ball` are used).
- Imports: only `Lemma4` (Lemma2 is not needed). Builds without warnings.
