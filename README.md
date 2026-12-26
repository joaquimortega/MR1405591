# On the zero sets of bounded holomorphic functions in the bidisc — Lean 4 formalization

A Lean 4 / Mathlib formalization of

> P. Charpentier and J. Ortega-Cerdà, *On the zero sets of bounded holomorphic functions in the bidisc*,
> Pacific J. Math. **174** (1996), no. 2, 327–346, MR1405591.

Theorem 1 of the paper: if a divisor `E` of the bidisc `D²` does not meet the tori
`T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`, where `η₁, η₂ : [0,1) → [0,1)` are continuous with `η_i(t) → 1`, then `E` is
the divisor of a bounded holomorphic function. It contains Rudin's theorem (divisors avoiding a neighbourhood of the
distinguished boundary `T²`) and Chee's answer to Zarantonello's question.

## Status

- **Complete** (see *Scope*): the results on divisors, and since 26 December 2026 also Theorem 1′ and Lemmas 3, 4 for general
  closed positive currents and closed real forms, as in the paper. Lemma 2 is complete, with the Blaschke condition
  `∫ δ |θ| < ∞`, in the form `∫ δ (θ₁₁ + θ₂₂) < ∞`; the two are comparable, since `2 |θ₁₂| ≤ θ₁₁ + θ₂₂` by positivity (this comparison is not in Lean). Formalized and proved: Theorem 1, Theorem 1′, Lemmas 1–4, the Remark
  after Theorem 1 (Rudin's and Chee's theorems for `n = 2`), Proposition 2 for every `n`, with Rudin's theorem in `Dⁿ` and the
  lower bound near `Tⁿ` that its proof uses, Theorem 3, and the examples: the finite-area example in corrected form, the
  infinite-area example, the lens-area estimate and Amar's example. Every divisor of `D²` is principal: this is proved too.
  No `sorry`, no `axiom`, no `native_decide`; the build has no warnings.
- **Main results** (`comparator/challenge.json`): `theorem1`, `theorem1'`, `lemma1`, `lemma2_jensen`, `lemma2`, `lemma2_blaschke`, `lemma3`,
  `lemma4`, `theorem1'_current`, `lemma3_current`, `lemma4_current`, `chee`, `rudin`, `proposition2`, `proposition2_bidisc`, `rudin_polydisc`, `theorem3`, `amar_example`,
  `Cousin.divisor_principal`, `Examples.infiniteArea_example`, `Examples.exists_innerFunction_not_finiteBlaschke`. They depend
  only on `propext`, `Classical.choice`, `Quot.sound`. `lake comparator` accepts
  all of them against the self-contained `COCChallenge.lean` (26 December 2026, `comparator/README.md`).
- **Errata**: `NOTEBOOK.md` records 50 mistakes, gaps, clarifications and simplifications found in the source and 10
  formalization divergences. Among them: the finite-area example is false as worded (N-03); Remark 1 after Theorem 3
  is unproved for `α > 0` (N-08); the "curve, not a point" step of Theorem 3 needs a different argument and `r ≥ 0`
  (N-47, N-48); the reduction of Theorem 1′ to Lemma 4 is unproved as stated (N-42, N-43); the vanishing of the
  `Δ`-term in Lemma 4 needs Stokes' formula (N-34); Proposition 2 uses a lower bound that Rudin's theorem does not
  state (N-46); the sign of the `Δ`-term of Lemma 3 is wrong for the orientation used in its
  proof (N-30). A corrected version of the paper is in [`fixed/charpentier_ortega_fixed.pdf`](fixed/charpentier_ortega_fixed.pdf).

## Scope

The paper works with closed positive (1,1)-currents. Theorem 1 and the results on zeros are formalized at the level of **divisors**
(as agreed with the author): a divisor of `D²` is given by a holomorphic defining function `h` (every divisor of `D²` given by local
equations has one: `Cousin.divisor_principal`; for `Dⁿ`, `n ≥ 3`, this is not formalized); `Supp E` is the zero set of `h`; the slice masses `∫θ₁₁(·, z₂)` are the numbers of
zeros of the slices (`zeroCount`); "the divisor of a bounded holomorphic function" is `∃ f ∈ H^∞(D²)` with `f = g h`,
`g` a holomorphic unit (`SameDivisorOn`).

Theorem 1′ and Lemmas 3, 4 have two forms: for divisors (`theorem1'`, `lemma3`, `lemma4`) and in the **generality of the paper**
(`theorem1'_current`, `lemma3_current`, `lemma4_current`). There a current is given by its coefficients, its slices are measures
that exist for almost every point, hence (b) and (b′) are for almost every `z`, and (c) is stated with `θ₁₁ + θ₂₂`, comparable to `|θ|`;
a negative solution is a locally integrable `u ≤ 0` (almost everywhere) that solves the equation in the sense of distributions; in
Lemma 3 the term over `Δ` is written as an integral over `T² = ∂Δ`. The divisor forms are not deduced from the general ones
(NOTEBOOK D-02, `blueprint/M16`).

**The Blaschke condition of Lemma 2** (`lemma2_blaschke`). With `δ` the distance to the boundary of `D²` and `θ = i∂∂̄ log |h|`,
`∫ δ |θ| < ∞`, stated with the slices of the current: `∫ δ (θ₁₁ + θ₂₂) < ∞`. The result is stronger than the paper's:
`∫ (1 - |ζ_j|) θ_jj < ∞` for `j = 1, 2`. The paper quotes [Ch1]; the proof here uses only Jensen's formula in one variable on
the slices. A current `θ` and its slices exist (`ZB.isSolution_logCurrent`, `ZB.exists_isSlicing`).

Not formalized: Remark 1 after
Theorem 3 (unproved in the paper for `α > 0`, N-08). In Theorem 3, "`X = Y` on `Δ_r`" means equal multiplicities at the points
of `Δ_r` (N-07). Details: `NOTEBOOK.md` D-01–D-10.

**Two proofs of Lemma 3, both different from the one of the paper.** For general forms: a potential smooth up to the boundary and
Fourier series on `T²`; the sign of the term over `Δ` is corrected (N-30). At the divisor level, the boundary values of Lemma 3 come from the Laurent
decomposition of a logarithm of `H` on a product of annuli around `T²`: with `H = z₁^M z₂^N e^Φ` there and
`G = −P₁⁺P₂⁺Φ + conj(P₁⁻P₂⁻Φ(1/z̄))`, the identity `I − P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻` on `T²` gives
`log |H| + Re G = Σ log |z₁ − a| + Σ log |z₂ − b|` (sums over the zeros of the slices), hence `|H e^G| ≤ 2^{M+N}`. This
replaces Andersson's minimal-`L²` solution operator and Stokes' formula on `Δ = {|ξ₁| = |ξ₂|}` (`blueprint/M04`,
`M07`, `M08`).

**Section 3 without irreducible components.** The paper splits the divisors into irreducible components. For Proposition 2 the
quotient `q = F/h` near `Tⁿ` is written as `z^m e^g`, and `g` is a holomorphic function of `Dⁿ` plus a bounded one, because the
number of zeros and poles of the slices of `q` is bounded; `h = 1` is Rudin's theorem (`blueprint/M13`). For Theorem 3 there is a
global factorization `F B = h A` without common factors, by the second Cousin problem; `A` has no zeros on `Δ_r` away from the origin, and Theorem 1
applies to it (`blueprint/M14`, `M15`).

## Layout

| Path | Content |
|---|---|
| `CharpentierOrtegaCerda/Defs.lean` | statement-level definitions for divisors (imports only Mathlib); those for currents are in `ZeroSetsBidisk/Defs.lean`, `Currents/Defs.lean`, `Currents/FormDefs.lean` |
| `ZeroSetsBidisk/` | closed positive currents of the bidisc, slices, solutions in `L¹`; copied from the formalization of MR1611181 (`VENDORED.md`) |
| `CharpentierOrtegaCerda/**` | the formalization (namespace `COC`), one or more files per blueprint module |
| `CharpentierOrtegaCerda/Osgood/` | Osgood's lemma in two variables, vendored from Geoffrey Irving's [`ray`](https://github.com/girving/ray) (Apache-2.0, commit 53f1708), pruned and ported |
| `VENDORED.md` | the files adapted from other projects, with their sources |
| `blueprint/` | the blueprint: `README.md` (scope, design, mathematical route, module table, dependency graph) and one detailed doc per module (M00–M16) |
| `reviews/` | independent referee reports on the blueprint and the statements (rv1–rv10) |
| `comparator/` | main statements, comparator configuration and log |
| `NOTEBOOK.md` | errata, gaps and simplifications found in the paper; formalization divergences |
| `fixed/charpentier_ortega_fixed.pdf` | the corrected paper (its TeX source, the version with the changes marked in red and the audit are kept locally) |
| `formalization.yaml` | metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4) |
| `scripts/` | blueprint statement sync, and the scripts of AnalysisToolkit (builds under a memory cap, challenge generator, statement checks, comparator) |

| Module | Lean | Content |
|---|---|---|
| M00 | `Defs.lean`, `Basic.lean` | definitions and basic API (tori, corners, divisors, zero counts, torus means) |
| M01 | `Osgood.lean`, `Osgood/` | Osgood's lemma (continuous and separately holomorphic ⇒ holomorphic) |
| M02 | `Polydisc.lean`, `Polydisc/` | maximum principle on polydiscs, Montel and Harnack in two variables |
| M03 | `OneVar.lean`, `OneVar/` | factorization on a disc, argument principle, Jensen on annuli, local constancy of zero counts |
| M04 | `Laurent.lean`, `Laurent/` | Laurent projections on annuli (one and two variables), logarithm on a product of annuli |
| M05 | `Lemma1.lean` | Lemma 1 |
| M06 | `Lemma2.lean`, `Lemma2/`, `Blaschke/` | Lemma 2 (identity (6), torus-mean bounds, Blaschke condition) |
| M07 | `Lemma3.lean`, `Lemma3/` | Lemma 3 (divisor form) |
| M08 | `Lemma4.lean` | Lemma 4 (divisor form) |
| M09 | `Theorem1Prime.lean` | Theorem 1′ (divisor form), §2.3 |
| M10 | `Theorem1.lean` | Theorem 1; Rudin's and Chee's theorems |
| M11 | `SectionIII.lean` | Rudin's theorem in `D²` with lower bound; first, conditional forms of Proposition 2 and Theorem 3 |
| M12 | `Examples.lean`, `Examples/` | Blaschke condition, finite-area example, lens area, Amar's example, infinite-area example |
| M13 | `Rudin/`, `Proposition2.lean` | Proposition 2 and Rudin's theorem in `Dⁿ` |
| M14 | `Cousin/` | Cousin problems in the bidisc; every divisor is principal |
| M15 | `Factorization/`, `VanishingOrder.lean`, `Theorem3.lean` | factorization without common factors, multiplicities, Theorem 3 |
| M16 | `Currents.lean`, `Currents/`; library `ZeroSetsBidisk/` | Theorem 1′ and Lemmas 3, 4 for general currents and forms |

## Building

Lean `v4.37.0-rc2`, with [AnalysisToolkit](https://github.com/joaquimortega/AnalysisToolkit) `v0.4.0`, which brings Tau Ceti and
Mathlib:

```sh
lake exe cache get
lake build
scripts/run_comparator.sh   # see comparator/README.md
```

## Quality pass (Tau Ceti filters)

**The Blaschke condition** (26 December 2026): the four files of `Blaschke/` and three more files of `ZeroSetsBidisk` were added;
with them the library has 86 files, 23,502 lines, and `ZeroSetsBidisk` 37 files, 10,110 lines. The build has no warnings,
`#lint` finds no error in both libraries, and no declaration is longer than 100 lines.

**December 2026** (82 files, 22,610 lines, and the library `ZeroSetsBidisk` with 34 files, 9,423 lines). The mechanical filters
below pass again on the final tree: no warning in the build, no error in `#lint` (both libraries), standard axioms only, no declaration over 100
lines. Duplicates: Montel's theorem now comes from AnalysisToolkit, and the two copies of the logarithm of `∏ (1 - a/ζ)` were joined
in `OneVar/RootLog.lean`. The statements of the nine first main theorems did not change. The files of `Currents/` passed the same
filters in the formalization of the thesis.

**November 2026**, on the first version of the library `CharpentierOrtegaCerda/` (7,864 lines in 33 files, 405
declarations; the vendored Osgood files included). Mechanical filters, all passing on the final tree:

- no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `have _ := h` workarounds (`grep`);
  axioms of the nine main results (and of `prop2_core`, `theorem3_core`, `theorem3_core'`): `propext`,
  `Classical.choice`, `Quot.sound`;
- `lake build` with the Mathlib standard linter set (`weak.linter.mathlibStandardSet`,
  `unusedVariables.analyzeTactics`, `longFile = 1500`): 0 errors, 0 warnings (only the `sorry` warnings of
  `COCChallenge.lean`, by design);
- Mathlib environment linters (`#lint in CharpentierOrtegaCerda`, 15 linters incl. `docBlame`, `unusedArguments`):
  0 errors;
- **every file is a Lean `module`** (`module`, `public import`, `@[expose] public section`), including the umbrella
  file and `COCSolution.lean`;
- every file has a Mathlib-style copyright header and a module docstring; longest file 585 lines; no declaration
  longer than 100 lines (longest 92);
- `scripts/check_statements.py scaffold-reviewed`: no statement changed since the review freeze except the five
  approved helper changes listed in the script; `scripts/sync_blueprint_statements.py --check`: the blueprint quotes
  the current statements.

```
Quality pass:
- Q1 Mathlib duplicates: checked (grep and exact? on about 20 short general lemmas of Basic, OneVar, Polydisc,
  Laurent, Examples) — one restatement of Mathlib removed (`mem_sphere_closed` → `Metric.sphere_subset_closedBall`);
  not an exhaustive statement-by-statement audit.
- Q2 project duplicates: changed — unused `torusAverage_swap`, `divisor_eq_orderNat_aux` (absorbed by
  `divisor_apply_eq_analyticOrderNatAt`, which lost an unneeded hypothesis) and `one_sub_pow_le_norm_eval` removed;
  earlier, during the review, the six primed OneVar twins, three torus lemmas of M09, `torusAverage_log_norm_mono`
  and `torusAverage_swap_of_continuous` were removed. Kept on purpose: genuine generalizations
  (`circleAverage_log_norm_sub_of_nonneg`, the radial-neighbourhood lemmas, slice lemmas of different shapes).
- Q3 hypotheses: changed — `zeroCount_snd_eq_of_annulus` lost an unneeded hypothesis (it removed the only
  `have _ := h` workaround); main statements untouched.
- Q4 section variables: checked — `variable` only in the vendored Osgood files; no unused binder (`#lint`).
- Q5 proofs: changed — the two declarations over 100 lines (`exists_eq_polynomial_mul`, `torusAverage_log_norm_le`)
  split into named helpers.
```

## Credits

Formalized with Claude (Anthropic) in Claude Code, directed by J. Ortega-Cerdà: a coordinating session, blueprint and
referee agents, and implementation by cheaper models in parallel git worktrees (`formalization.yaml`). Osgood's lemma
is adapted from Geoffrey Irving's `ray` library (Apache-2.0). The proofs of Section 3 and of the new examples are adapted from
the formalization of J. Ortega-Cerdà's thesis (`VENDORED.md`). Theorem 1′ and Lemmas 3, 4 for currents and the
Blaschke condition of Lemma 2 also come from the formalization of the thesis; the library `ZeroSetsBidisk` is a copy from the formalization of MR1611181. License: Apache-2.0.
