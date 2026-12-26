# Blueprint: Charpentier – Ortega-Cerdà, *On the zero sets of bounded holomorphic functions in the bidisc* (Pacific J. Math. 1996)

**Source.** P. Charpentier and J. Ortega-Cerdà, Pacific J. Math. **174** (1996), no. 2, 327–346, MR1405591.
- **Main source** (gitignored): the printed version `literature/charpentier.pdf`, 20 pages = journal pp. 327–346
  (PDF page `N` = journal page `326 + N`). It is an OCR'd scan: **never trust `pdftotext` for formulas**; render the
  page with the `Read` tool (`pages: "N"`) and read the formula from the image.
- The authors' TeX preprint `literature/charpen.tex` (LaTeX 2.09; compiles with `pdflatex` in compatibility mode). It is
  the base of the corrected version in `fixed/` (not committed). Page-by-page comparison: `fixed/SOURCE_DIFFERENCES.md`.
- Page references `[p. 334]` are to the **journal pagination**. Numbering (from `fixed/SOURCE_DIFFERENCES.md`): print =
  compiled TeX. TeX labels → printed numbers: `BIG` = Theorem 1, `Alex1` = Proposition 2, `Alex2` = Theorem 3,
  `RuZa`, `Blas`, `Szego`, `Rudin` = Lemmas 1–4; equations: `1` → (1), `Je`, `monstre`, `B`, `A`, `C` → (2)–(6),
  label `k` (k = 2…18) → (k+5), `Lvora` → (24), `green` → (25). Sections I/II/III → 1/2/3. Cite printed numbers.
  The typos found in both versions are listed in `fixed/SOURCE_DIFFERENCES.md` §3 (E1–E7, N1–N6, S1, H2–H7).

Where the statements are: Theorem 1 p. 328; Remarks p. 328; finite-area example pp. 328–329; infinite-area example
p. 329; Proposition 2 p. 329; Theorem 3 and its Remarks (Amar's example) pp. 330–331; §2 "Proof of Theorem 1" p. 331;
Lemma 1 pp. 331–332; Lemma 2 pp. 332–333; Theorem 1′ p. 334; §2.1 and Lemma 3 pp. 334–340; §2.2 and Lemma 4
pp. 341–344; §2.3 "End of the proof of Theorem 1′" p. 345; §3 Proposition 2 and Theorem 3 pp. 345–346.

**Lean project.** Library `CharpentierOrtegaCerda`, namespace `COC`, Lean **v4.37.0-rc2** with AnalysisToolkit v0.4.0, Tau Ceti
and Mathlib (the first version: Lean/Mathlib v4.36.0).
- `CharpentierOrtegaCerda/Defs.lean`: statement-level definitions (imports only Mathlib; copied into the comparator
  challenge). **Coordinator-owned; do not change** without asking.
- `CharpentierOrtegaCerda/{Osgood,Polydisc,OneVar}.lean`: the infrastructure contract (now proved; `OneVar.lean`
  re-exports the three files of `OneVar/`).

**Companion projects** (same author, same toolchain, all at `../`): `../MR1340337`, `../MR1682065`, `../MR1923965`,
`../MR1949832`, `../MR2006561`. They are one-variable (entire functions, Fock spaces), but contain reusable material:
ultrafilter Montel (`../MR1682065/OrtegaCerdaSeip/Bernstein/NormalFamily.lean`,
`OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`), Jensen-formula lemmas, Blaschke-type counting. Before writing a
proof from scratch, `grep -rn` them (and Mathlib, at `.lake/packages/mathlib/Mathlib`). Reuse by copying with a
provenance line ("copied from `../MR1682065/...`, namespace `OCS` → `COC`").

## 0. Workflow and status

1. Blueprint: one Markdown file per module (`Mxx_*.md`): (i) the paper's statement quoted (TeX + journal page),
   (ii) the formal statements, copied verbatim from the scaffold file(s), (iii) a **detailed proof**, more detailed than
   the paper, written so that a cheaper model can formalize it step by step, with the Mathlib lemmas to use,
   (iv) explicit dependencies (Lean names from other modules and Mathlib), (v) notebook items (errors, gaps,
   simplifications, divergences found in the source).
2. Scaffold: every statement compiles, proofs `sorry` (`CharpentierOrtegaCerda/**`).
3. Independent agent review of the blueprint and of every statement (`reviews/`).
4. Freeze the statements (git tag `scaffold-reviewed`, `scripts/check_statements.py`).
5. Implementation by cheaper agents in git worktrees.
6. `comparator` check of the main results against the self-contained `COCChallenge.lean`.
7. `formalization.yaml`, `NOTEBOOK.md`, corrected TeX in `fixed/` (only the clean PDF is committed).

**Update (2026-12-25).** Three modules were added: M13 (Proposition 2 and Rudin's theorem in `Dⁿ`), M14 (Cousin problems, every
divisor of `D²` is principal) and M15 (Theorem 3), and an addition to M12 (Amar's function, infinite area). They replace the
conditional results of M11. The project uses Lean v4.37.0-rc2 and AnalysisToolkit v0.4.0. §§2–4 below describe the first version.

**Update (2026-12-26).** M16 was added (Theorem 1′ and Lemmas 3, 4 for general currents).

**Status (2026-11-26):** the formalization is **complete**: no `sorry`, no `axiom`, the library builds warning-free,
`comparator` accepts the 9 main results against `COCChallenge.lean`, the quality pass (removal of duplicates and
unused hypotheses, renames) is done, and every file is a Lean `module`. The module docs M00–M12 quote the current
Lean statements verbatim in their statement sections (`python3 scripts/sync_blueprint_statements.py` rewrites them,
`--check` verifies them). Where a formal proof deviates from the doc (different route, renamed or removed helper),
the doc's "Implementation notes" section records it; proof appendices and "Lean proof plan" sections are a
historical record of the drafting stage. Where the docs differ from §3 below, the module docs are authoritative; the
differences are listed in §3.9.

## 1. Scope (decided with the author, 2026-11-25)

The paper works with closed positive (1,1)-currents θ. Mathlib has no currents, no Stokes theorem on hypersurfaces, no
several-variable Cauchy theory and no analytic sets. The first version is at the **divisor level**:

- A divisor `E` of `D²` is given by a holomorphic defining function `h` (the paper does the same in Lemmas 1, 2:
  "As E is a divisor in D², there is an holomorphic function h such that defines E"); `θ = θ_E`.
- `Supp E` = zero set of `h`; slice masses `∫_{|ξ₁|<r} θ₁₁(ξ₁, z₂)` = `zeroCount (fun w ↦ h (w, z₂)) r`.
- "E is the divisor of a bounded holomorphic function" = `∃ f, IsBoundedHolomorphicOn f D² ∧ SameDivisorOn f h D²`.
- "a negative solution `u` of `i∂∂̄u = θ_E`" = `f` with `|f| ≤ 1`, `SameDivisorOn f h` (`u = log |f|`).

Formalized (divisor level): Theorem 1, Lemma 1, Lemma 2 (in the "torus means of `log |h|`" form that its proof
establishes, and also the Blaschke condition `∫ δ|θ| < ∞`, which the paper obtains through [Ch1] and the formalization by
Jensen's formula on the slices, M06 §6), Lemma 3
(explicit boundary values of a solution, divisor form, *proved by a different argument*, §3 below), Lemma 4 (divisor
form, regularized situation), Theorem 1′ (divisor form), the end of the proof of Theorem 1′ (§2.3), the Remarks after
Theorem 1 (Rudin's theorem and Chee's theorem for `n = 2` follow from Theorem 1), Rudin's theorem with the lower bound
near `T²` that §3 uses, and the examples whose claims are elementary (finite-area example, Amar's example). Since December 2026
also Proposition 2 for every `n`, Theorem 3, the infinite-area example and "every divisor of `D²` is principal".

Since 26 December 2026 also Theorem 1′, Lemma 3 and Lemma 4 for general currents and forms (M16); the plan below is the one of the
first version, for divisors.

Not formalized (recorded in `NOTEBOOK.md`): Remark 1 after Theorem 3 (N-08); for `n ≥ 3`, that every divisor of `Dⁿ` is principal. The first
version took the decomposition into irreducible components as a hypothesis (`prop2_core`, `theorem3_core`, M11 §3); M13 and M15 do
not need it.

## 2. Global design decisions (binding for every module)

1. **Bidisc and polydiscs.** `ℂ × ℂ` carries the sup norm: `ball (0 : ℂ × ℂ) R = D_R × D_R`. The bidisc is
   `ball (0 : ℂ × ℂ) 1`. Use `torus r₁ r₂` and `corner r` from `Defs.lean`.
2. **Holomorphic** = `DifferentiableOn ℂ f U` on an open `U ⊆ ℂ × ℂ` (equivalently `AnalyticOnNhd`, by
   `COC.analyticOnNhd_of_differentiableOn`). Two-variable holomorphy of a function built by a one-variable operation
   (a circle integral, a limit, a series) is obtained from `COC.differentiableOn_of_separately` (Osgood).
3. **Divisors** as in §1: `SameDivisorOn f h U` (`f = g h`, `g` holomorphic zero-free), `DivisorLEOn h f U`.
4. **Zero counts** `zeroCount g ρ = ∑ᶠ a ∈ ball 0 ρ, analyticOrderNatAt g a`. The one-variable API is in
   `OneVar.lean` (`exists_eq_polynomial_mul`, `zeroCount_eq_circleIntegral`, `eventually_zeroCount_eq`,
   `circleAverage_log_norm_sub`, `norm_eval_le_two_pow`).
5. **Torus means** `torusAverage u r₁ r₂` (iterated `Real.circleAverage`). On `T²` this is `∫_{T²} u dσ`.
6. **Statement style.** Minimal hypotheses (the linter flags unused ones and they cannot be removed after the freeze
   without approval). No `axiom`, no `native_decide`, no `set_option ... in` to silence linters. External results that
   are not in Mathlib must be proved; they never enter as axioms. Main statements are frozen as in §4.
7. **Files** are all Lean `module`s (`public import`, `@[expose] public section`), with a Mathlib-style copyright header
   (`Copyright (c) 2026 Joaquim Ortega-Cerdà`, Apache 2.0) and a module docstring; lines ≤ 100 characters; files
   ≤ 1500 lines (split into a subdirectory if needed).

## 3. The mathematical route

The paper proves Theorem 1 as a special case of Theorem 1′ (for currents), via Lemmas 1 and 2; Theorem 1′ is proved by
dilation and a limit from Lemma 4 ("Rudin's theorem with bounds"), itself proved from the explicit boundary values of
Lemma 3 by regularization and a limit. We keep this architecture at the divisor level.

**3.1 Lemma 1 (M06).** For `t ∈ [0,1)` and `z` near the torus `T_t := T_{η₁(t)} × T_{η₂(t)}`, the slice `h(·, z₂)` has no
zeros on `|ξ₁| = η₁(t)`, so `zeroCount (h(·, z₂)) (η₁ t)` is defined and, by `eventually_zeroCount_eq` (argument
principle), locally constant in `(z₂, η₁(t))`, hence in `(t, z)`. The parameter set `{(t, z) : t ∈ [0,1), z ∈ T_t}` is
connected (continuous image-like family of tori over an interval), so the count is constant: `M` (and `N` for the other
variable). (The proof pairs `n₁(z₁, t)` with `θ₂₂` and `N`, `n₂(z₂, t)` with `θ₁₁` and `M`, consistently.)

**3.2 Lemma 2 (M07).** Jensen on annuli (`circleAverage_log_norm_sub`) along a "staircase" between consecutive tori of a
fine partition `t₀ < t₁ < … < t_n = t` (uniform continuity of `η` on `[t₀, t]`, compactness of the curve of tori and
openness of `{h ≠ 0}`): moving the first radius from `η₁(t_i)` to `η₁(t_{i+1})` at fixed second radius changes the torus
mean by `M log(η₁(t_{i+1})/η₁(t_i))` (the count is `M` at the *corner* radii too, by Lemma 1's neighbourhood version —
the paper's "just like before"; notebook), and similarly for the second radius. Summing gives the identity (C):
`I(t) − I(t₀) = M log(η₁(t)/η₁(t₀)) + N log(η₂(t)/η₂(t₀)) ≤ M log(1/η₁(t₀)) + N log(1/η₂(t₀))`, where `I(t)` is the mean
of `log |h|` over `T_t`. Monotonicity of torus means in each radius (subharmonicity of `log |h(·, z₂)|`) gives the bound
for `T_r × T_r`. The paper then invokes [Ch1] to get `∫ δ|θ| < ∞`. The limit argument of §2.3 needs only the torus-mean
bound (§3.5 below); the Blaschke condition is proved separately, on the slices (`lemma2_blaschke`, M06 §6).

**3.3 Lemma 3, divisor form (M08) — the key new argument.** Setting: `H` holomorphic on `D_R × D_R` (`R > 1`), without
zeros on the product of annuli `A = A₁ × A₂`, `A_i = {s < |z| < R}` (`s < 1`). (This is the paper's regularized
situation: `θ^ε` smooth up to `∂D²`, `θ^ε₁₂ = 0` near `T²`.) Let `M` (resp. `N`) be the number of zeros of `H(·, z₂)`
(resp. `H(z₁, ·)`) in `D`, for `z₂` (resp. `z₁`) on `T`. Claim: there is `G` holomorphic on a neighbourhood of `D̄²`
with `G(0) = −∫_{T²} log|H| dσ` and, on `T²`,

  `log |H(z)| + Re G(z) = Σ_{H(a, z₂) = 0, |a|<1} log |z₁ − a| + Σ_{H(z₁, b) = 0, |b|<1} log |z₂ − b|`   (★)

(zeros with multiplicity). For divisors, the right side is exactly the paper's boundary value
`(1/π)∫ log|1 − ξ₁ z̄₁| θ₁₁ + (1/π)∫ log|1 − ξ̄₂ z₂| θ₂₂` of `M̃(θ)` (for `|z₁| = 1`, `|1 − ā z₁| = |z₁ − a|`), and the
`Δ`-term of Lemma 3 vanishes. **Proof (replaces Andersson's kernel and Stokes on `Δ`):**
1. *Logarithm.* `H = z₁^m z₂^n e^Φ` on `A` with `Φ` holomorphic on `A`, `m, n ∈ ℤ`. (Pull back by `exp × exp` to the
   convex product of strips `S`, where Mathlib gives a continuous log, `Complex.exists_continuousOn_eqOn_exp_comp` +
   `Convex.contractibleSpace` + `SimplyConnectedSpace.ofContractible`; it is holomorphic since locally it is
   `log ∘ K + const`; its periods in `2πi e₁`, `2πi e₂` are constant integers `2πi m`, `2πi n`; subtract `m w₁ + n w₂`
   and descend to `A`.)
2. *Laurent projections.* For `F` holomorphic on an annulus `{s < |w| < R}` and `s < ρ < 1 < ρ' < R`:
   `P⁺F(w) = (2πi)⁻¹∮_{|ξ|=ρ'} F(ξ)/(ξ − w) dξ` (holomorphic on `|w| < ρ'`) and
   `P⁻F(w) = −(2πi)⁻¹∮_{|ξ|=ρ} F(ξ)/(ξ − w) dξ` (holomorphic on `|w| > ρ`, `→ 0` at `∞`), independent of the radii, and
   `F = P⁺F + P⁻F` on `ρ < |w| < ρ'` (Cauchy's formula on an annulus, from Mathlib's
   `circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable` applied to `dslope`). Facts:
   `P⁻F = 0` if `F` extends holomorphically to `D_R`; `P⁻F = F` if `F` is holomorphic on `|w| > s` and `F → 0` at `∞`.
   Apply them in each variable (`P₁^±`, `P₂^±`; they commute by Fubini; two-variable holomorphy by Osgood).
3. *Slices.* Fix `z₂` with `|z₂| = 1`. `g = H(·, z₂) = P · e` on `D_R` (`exists_eq_polynomial_mul`: `P` monic, roots =
   zeros of `g`, all in `|a| ≤ s`; `e` zero-free on the disc, so `e = exp ℓ`). On `A₁`, `Φ(·, z₂) = L + (ℓ + c)` with
   `L(w) = Σ_a log(1 − a/w)` (principal branch, `|a/w| < 1`), holomorphic on `|w| > s`, `L(∞) = 0`, and `deg P = m`
   (a power `w^k` has a holomorphic logarithm on an annulus only if `k = 0`). Hence `P₁⁻Φ(·, z₂) = L`, so
   `Re P₁⁻Φ(z₁, z₂) = log |P(z₁)| − m log |z₁| = Σ_a log |z₁ − a|` for `|z₁| = 1`; also `m = M`. Same in `z₂`.
4. *The solution.* `G(z) = −P₁⁺P₂⁺Φ(z) + conj (P₁⁻P₂⁻Φ(1/z̄₁, 1/z̄₂))`; the second term is holomorphic on
   `|z_i| < 1/ρ` (write it as a torus integral of `conj Φ` against `z₁ξ̄₁/(1 − z₁ξ̄₁) · z₂ξ̄₂/(1 − z₂ξ̄₂)`) and vanishes
   at `0`. On `T²`, `1/z̄ = z`, and the operator identity `I − P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻` (expand
   `I = (P₁⁺ + P₁⁻)(P₂⁺ + P₂⁻)`) gives `Re Φ + Re G = Re P₁⁻Φ + Re P₂⁻Φ`; with `log|H| = Re Φ` on `T²` this is (★).
   `G(0) = −P₁⁺P₂⁺Φ(0) = −∫_{T²} Φ dσ`; adjust `G` by the constant `i Im ∫_{T²} Φ dσ` so that `G(0)` is real; then
   `G(0) = −∫_{T²} log|H| dσ`.
   Sanity checks: `H = z₁ − a` (`Φ = log(1 − a/z₁)` is purely `P₁⁻`, `G = 0`); `H = z₁z₂ − 1/2`
   (`G = log(1 − z₁z₂/2)`, both sides of (★) equal `2 log |z₁z₂ − 1/2|`... check in the module doc).

**3.4 Lemma 4, divisor form (M09).** Same setting, `M + N ≤ K` on `T²`. With `E = e^G`: on `T²`, (★) and
`|z₁ − a| ≤ 2` give `|H E| ≤ 2^{M+N}`; the maximum principle on the closed bidisc (`norm_le_of_forall_mem_torus`)
extends it to `D²`; `E(0) = exp(−∫_{T²} log|H| dσ)`. This is the paper's bound `u^ε ≤ CM` (with the sharp constant
`log 2`); the paper's `L¹` bound (ii) is replaced by the normalization at the origin, which is what the limit needs.

**3.5 Theorem 1′, divisor form (M10).** `h_n(z) = h(r¹_n z₁, r²_n z₂)` is holomorphic on `D_{R_n}²`,
`R_n = 1/max(r¹_n, r²_n) > 1`, and zero-free on a product of annuli around `T²` (the zero set is closed and the torus
`T_{r_n}` compact). Lemma 4 gives `E_n`; put `e_n(z) = E_n(z₁/r¹_n, z₂/r²_n)` on `D_{r¹_n} × D_{r²_n}`:
`|h e_n| ≤ 2^M` there and `log |e_n(0)| = −(mean of log|h| over T_{r_n}) ≥ −A` (hypothesis (c)).
*Two-sided local bounds:* for a compact `K ⊂ D²` pick `m` with `K ⊂ D_{r_m}` (polydisc of radii `r¹_m, r²_m`); `h ≠ 0`
on the torus `T_{r_m}`, so `|e_n| ≤ 2^M / min_{T_{r_m}} |h|` there, hence on the closed polydisc (maximum principle) for
all large `n`; `harnack_log_norm` with `log|e_n(0)| ≥ −A` gives a lower bound on a slightly smaller polydisc. *Limit:*
Montel (`exists_tendstoLocallyUniformlyOn_of_ultrafilter`) along an ultrafilter finer than `atTop`, applied to `e_n` and
to `1/e_n`, gives limits `e`, `e'` with `e e' = 1`; `f = 2^{−M} h e` has `|f| ≤ 1`, `SameDivisorOn f h`.
(For the family to be defined on a fixed open set, extend `e_n` by, e.g., `1` outside its polydisc, or apply Montel on
each `D_{r_m}` — the module doc decides.)

**3.6 Theorem 1 (M11).** Choose `t_n ↑ 1` with `η_i(t_n) > 0`, `r^i_n = η_i(t_n)`; (a) is the hypothesis, (b) is Lemma 1,
(c) is Lemma 2. Corollaries (Remark 1 after Theorem 1): Rudin varieties (`h ≠ 0` on `corner r`; take
`η_i(t) = (1 + r)/2 + (1 − r)t/2`, after replacing `r` by `max r 0`) and Zarantonello–Chee varieties for `n = 2`
(`|z₂| ≤ η(|z₁|)` on the zero set in `{|z_i| ≥ r}`; take `η₁(t) = r' + (1 − r')t`, `η₂(t) = max(t, (1 + η(η₁ t))/2)`).

**3.7 §3 (M11).** `rudin`: Rudin's theorem with `|f| ≥ c > 0` on a smaller corner, the fact the paper uses without proof
in Proposition 2 ("moreover `1/h₂` is bounded in a neighbourhood of `Tⁿ`"). Lower bound: on `T²`, (★) gives
`|h_n E_n| ≥ ((r_n − r)/r_n)^{M+N}`-type bounds; the maximum principle for `1/(h e_n)` on the product of annuli
`{r' ≤ |z_i| ≤ r_n}` (four boundary tori) and the limit give the bound on `corner r'`. `prop2_core` (`n = 2`): given
`F = F′F″`, `h = h′h″` with `F′ ∼ h′` and `F″, h″` zero-free on a corner, `f = f₂ h / h₂` is bounded near `T²`
(`norm_le_of_forall_mem_corner`). `theorem3_core`: given `F = F′F″`, `h = h′h″`, `F′ ∼ h′`, `F″` zero-free on the tori
`|z₁| = |z₂| = t ∈ (r, 1)`: `f = f₂ h` with `f₂` from Theorem 1.

**3.8 Examples (M12).** (a) Finite-area example (p. 328): if `Σ(1 − |a_i|) = ∞`, no bounded holomorphic `f` on `D²` has
zero set exactly `⋃_i {z₁ + z₂ = 2a_i}` (restrict to the diagonal; Blaschke condition for bounded functions in `D`,
from Mathlib's Jensen formula). Optionally the area estimate `|D ∩ D(2a, 1)| ≍ (1 − |a|)^{3/2}`. (b) Amar's example
(pp. 330–331): the Bergman estimate `|f(z)| ≤ 4‖f‖_{L²(D)}(1 − |z|²)⁻¹`, `|k| ≤ 16‖f‖_{L²(D)}`, and the non-existence of
a bounded `h` with zero set `Z(g)` when the zeros of `f` are not Blaschke; the existence of such an `f` is a
hypothesis (removed in December 2026: `amar_example`).


**3.9 Corrections made during the blueprint phase** (the module docs give the details).
- *Contract changes.* `Polydisc.lean`: `norm_le_of_forall_mem_torus` has no hypotheses `0 ≤ r_i`;
  `norm_le_of_forall_mem_corner` needs `r < 1` (for `r ≥ 1` the corner is empty and the statement is false); the
  limit lemma is `differentiableOn_of_tendstoLocallyUniformlyOn`. `OneVar.lean`: `exists_eq_polynomial_mul` as first
  drafted was **false** (multiplicity clause for zeros outside `D_R`, e.g. `g w = w − 5`, `R = 1`); it is now stated
  for `a ∈ ball 0 R` and without `0 ≤ s`; `log_norm_eval_eq_finsum` likewise; `eventually_zeroCount_eq` lost an
  unused hypothesis; `zeroCount_eq_circleIntegral` allows `ρ = 0`; `norm_eval_le_two_pow` allows roots on the circle.
  `lemma2_jensen` lost its four positivity hypotheses (a radius `0` on the curve forces the corresponding count to
  be `0`).
- *M03.* `eventually_zeroCount_eq` is proved through Jensen's formula and the continuity of circle means of `log |h|`,
  not the argument principle (no Osgood needed in M03).
- *M05/M06 (§3.1–3.2).* Lemma 1: local constancy plus preconnectedness of the image of `[0,1) × ℝ`; no compactness.
  Lemma 2: the "Jensen defect" `I(t) − M log η₁(t) − N log η₂(t)` is locally constant (one staircase step across a
  zero-free rectangle around a single torus), hence constant; no global partition. The count at the corner radii
  comes from the hypothesis at `t_{i+1}` and the zero-free rectangle (no neighbourhood version of Lemma 1 needed).
  The `T_r × T_r` bound of `lemma2` is proved directly (Tonelli integrability of `log |h|` on tori).
- *M04/M07 (§3.3).* Verified on five examples (`z₁ − a`, `z₁z₂ − 1/2`, the irreducible `z₁z₂ − (z₁+z₂)/4` with
  `M = N = 1`, `z₁e^{z₂}`, `(z₁ − z₂/2)(z₂ − z₁/3)`). Replace `s` by `max s (1/2)`; iterate the projections with
  variable 1 outside, variable 2 inside (the order of `torusAverage`): the operator identity then needs only three
  one-variable Cauchy splittings (**no Fubini**); the reflected term is defined directly as a torus integral
  (`reflectMinus`); `Re G(0)` is forced (the `T²`-mean of the right side of (★) is `0`), only `Im G(0)` is chosen.
- *M09 (§3.5).* Extending `e_n` by `1` is wrong (Montel needs holomorphy on `U`); Montel is applied on fixed balls and
  the limits glued along one ultrafilter. The limit of `1/e_n` is not needed: the Harnack lower bound passes to the
  pointwise limit.
- *M11 (§3.7).* The "four boundary tori" step fails (`lemma4_strong` bounds `|HE|` below only on `T²`). The lower bound
  near `T²` (`lemma4_corner`) factors each slice `H(·, z₂) = P · e`, applies the minimum principle to the unit and
  `|P(w)| ≥ (|w| − s)^{deg P}`, once per variable.
- *M12.* The finite-area example's claim taken literally ("no bounded `f` vanishes on `E`") is false
  (`f((z₁+z₂)/2)(z₁ − z₂)²` with `f` a Bergman function with non-Blaschke zeros); formalized: `E` is not the zero set
  of a bounded function (with the `a_i` distinct).

## 4. Main statements (binding; verbatim in the scaffold; the present list is `comparator/challenge.json`)

The coordinator wrote stub files with the main statements (all compile, proofs `sorry`): `lemma1` (`Lemma1.lean`),
`lemma2_jensen`, `lemma2` (`Lemma2.lean`), `lemma3` (`Lemma3.lean`), `lemma4` and the internal `lemma4_strong`
(`Lemma4.lean`), `theorem1'` (`Theorem1Prime.lean`), `theorem1`, `chee` (`Theorem1.lean`), `rudin` (`SectionIII.lean`).
Module authors add helper statements and may reflow whitespace (100-character lines), but must not change a main
statement's meaning. A module author who finds a statement false or unprovable as drafted must say so in the report
with a proposed fix — do not silently change it.

## 5. Modules

| # | Doc | Lean files (under `CharpentierOrtegaCerda/`) | Content | Paper |
|---|---|---|---|---|
| M00 | `M00_Defs.md` | `Defs.lean`, `Basic.lean` | definitions, conventions, divisor encoding, basic API | pp. 327–328 |
| M01 | `M01_Osgood.md` | `Osgood.lean`, `Osgood/Multilinear.lean`, `Osgood/Cauchy2.lean` (vendored from `ray`) | Osgood's lemma in `ℂ × ℂ` | — |
| M02 | `M02_Polydisc.md` | `Polydisc.lean`, `Polydisc/Slices.lean`, `Polydisc/Harnack.lean` | max principle on polydiscs, bounded near `T²` ⇒ bounded, limits, Montel, Harnack | — |
| M03 | `M03_OneVar.md` | `OneVar.lean`, `OneVar/Factorization.lean`, `OneVar/Jensen.lean`, `OneVar/LocalConstancy.lean` | factorization, argument principle, local constancy of zero counts, Jensen on annuli | — |
| M04 | `M04_Laurent.md` | `Laurent.lean`, `Laurent/Parametric.lean`, `Laurent/Projection.lean`, `Laurent/TwoVar.lean`, `Laurent/Log.lean` | Laurent projections `P^±` (one variable, parameters), two-variable versions, log on a product of annuli | (replaces pp. 334–340) |
| M05 | `M05_Lemma1.md` | `Lemma1.lean` | Lemma 1 | pp. 331–332 |
| M06 | `M06_Lemma2.md` | `Lemma2.lean`, `Lemma2/Jensen.lean`, `Lemma2/Torus.lean`, `Blaschke/` | Lemma 2: identity (C), torus-mean bounds, Blaschke condition | pp. 332–333 |
| M07 | `M07_Lemma3.md` | `Lemma3.lean`, `Lemma3/Slice.lean` | Lemma 3 (divisor form, (★)) | pp. 334–340 |
| M08 | `M08_Lemma4.md` | `Lemma4.lean` | Lemma 4 (divisor form) | pp. 341–344 |
| M09 | `M09_Theorem1Prime.md` | `Theorem1Prime.lean` | Theorem 1′ (divisor form), §2.3 | p. 334, p. 345 |
| M10 | `M10_Theorem1.md` | `Theorem1.lean` | Theorem 1, Remarks (Rudin, Chee for `n = 2`) | pp. 328, 334 |
| M11 | `M11_SectionIII.md` | `SectionIII.lean` | `rudin` (lower bound), `prop2_core`, `theorem3_core` | pp. 329–330, 345–346 |
| M12 | `M12_Examples.md` | `Examples.lean`, `Examples/` | finite-area example, Amar's example, infinite-area example | pp. 328–331 |
| M13 | `M13_Proposition2.md` | `Rudin/`, `Proposition2.lean` | Proposition 2 and Rudin's theorem in `Dⁿ` | pp. 327, 329, 345 |
| M14 | `M14_Cousin.md` | `Cousin/` | Cousin problems in the bidisc, `divisor_principal` | (used on p. 331) |
| M15 | `M15_Theorem3.md` | `Factorization/`, `VanishingOrder.lean`, `Theorem3.lean` | Theorem 3 | pp. 330, 345–346 |
| M16 | `M16_Currents.md` | `Currents.lean`, `Currents/`, `ZeroSetsBidisk/` | Theorem 1′, Lemmas 3, 4 for currents and forms | pp. 334–345 |

(The numbering of §3 above follows an earlier draft: §3.1 = M05, §3.2 = M06, §3.3 = M07 with the tools of M04,
§3.4 = M08, §3.5 = M09, §3.6 = M10, §3.7 = M11, §3.8 = M12.)

### Dependency graph (module level, derived from the `import` lines)

```
M00 ◄─ Mathlib
M01 ◄─ M00
M02 ◄─ M00 M01
M03 ◄─ M00
M04 ◄─ M00 M01
M05 ◄─ M00 M03
M06 ◄─ M00 M03 M05
M07 ◄─ M00 M02 M03 M04
M08 ◄─ M07
M09 ◄─ M08
M10 ◄─ M06 M09
M11 ◄─ M10
M12 ◄─ M00 M03 M15 (+ Mathlib Jensen; M15 only for `vanishingOrder` in Amar's example)
M13 ◄─ M00 M03 M04
M14 ◄─ M00 M04
M15 ◄─ M00 M01 M03 M10 M11 M14
M16 ◄─ M00 M01 (+ `ZeroSetsBidisk`)
```

(Only direct imports between modules are listed; M09 reaches M02, M03, M04 through M08, M11 reaches everything through M10.)

## 6. Format of a module doc

```
# Mxx — Title
Paper: pages, TeX lines. Lean files. Depends on: (names per provider module). Used by: (modules).
## 1. The paper's statement and proof (quoted / summarized, with TeX line numbers; checked against the PDF render)
## 2. Formal statements (verbatim copy of the scaffold, with a sentence each on how it formalizes the paper)
## 3. Detailed proof (numbered steps; every step small enough for a cheap model; Mathlib lemma names)
## 4. Lean proof plan (helper lemmas with signatures, file split, expected size, risky steps)
## 5. Notebook items (E erratum / G gap / T typo / S simplification / D divergence; with TeX lines and journal page)
```
