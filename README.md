# On the zero sets of bounded holomorphic functions in the bidisc — Lean 4 formalization

A Lean 4 / Mathlib formalization of

> P. Charpentier and J. Ortega-Cerdà, *On the zero sets of bounded holomorphic functions in the bidisc*,
> Pacific J. Math. **174** (1996), no. 2, 327–346, MR1405591.

Theorem 1 of the paper: if a divisor `E` of the bidisc `D²` does not meet the tori
`T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`, where `η₁, η₂ : [0,1) → [0,1)` are continuous with `η_i(t) → 1`, then `E` is
the divisor of a bounded holomorphic function. It contains Rudin's theorem (divisors avoiding a neighbourhood of the
distinguished boundary `T²`) and Chee's answer to Zarantonello's question.

## Status

- **Complete at the divisor level** (see *Scope*). Formalized and proved: Theorem 1, Theorem 1′, Lemmas 1–4, the
  Remark after Theorem 1 (Rudin's and Chee's theorems for `n = 2`), Rudin's theorem with the lower bound near `T²`
  that the proof of Proposition 2 uses, the analytic cores of Proposition 2 (`n = 2`) and Theorem 3, and the
  elementary claims of the examples (the finite-area example in corrected form, the lens-area estimate, Amar's
  example). No `sorry`, no `axiom`, no `native_decide`; the build has no warnings.
- **Main results** (`comparator/statements.lean`): `theorem1`, `theorem1'`, `lemma1`, `lemma2_jensen`, `lemma2`,
  `lemma3`, `lemma4`, `chee`, `rudin`. They depend only on `propext`, `Classical.choice`, `Quot.sound` and are accepted
  by `lake comparator` against the self-contained `COCChallenge.lean` (`comparator/README.md`).
- **Errata**: `NOTEBOOK.md` records 50 mistakes, gaps, clarifications and simplifications found in the source and 10
  formalization divergences. Among them: the finite-area example is false as worded (N-03); Remark 1 after Theorem 3
  is unproved for `α > 0` (N-08); the "curve, not a point" step of Theorem 3 needs a different argument and `r ≥ 0`
  (N-47, N-48); the reduction of Theorem 1′ to Lemma 4 is unproved as stated (N-42, N-43); the vanishing of the
  `Δ`-term in Lemma 4 needs Stokes' formula (N-34); Proposition 2 uses a lower bound that Rudin's theorem does not
  state (N-46). A corrected version of the paper is in [`fixed/charpentier_ortega_fixed.pdf`](fixed/charpentier_ortega_fixed.pdf).

## Scope

The paper works with closed positive (1,1)-currents. Mathlib has no currents, no Stokes theorem on hypersurfaces, no
several-variable Cauchy theory and no analytic sets, so (as agreed with the author) the formalization is at the level
of **divisors**: a divisor of `D²` is given by a holomorphic defining function `h` (every divisor of `D²` is principal;
this is used, not formalized); `Supp E` is the zero set of `h`; the slice masses `∫θ₁₁(·, z₂)` are the numbers of
zeros of the slices (`zeroCount`); "the divisor of a bounded holomorphic function" is `∃ f ∈ H^∞(D²)` with `f = g h`,
`g` a holomorphic unit (`SameDivisorOn`). Not formalized: Theorem 1′ and Lemmas 3–4 for general currents (Andersson's
kernel, Stokes on `Δ`, regularization by convolution), the Blaschke integral of Lemma 2 (via [Ch1]), Proposition 2 for
`n ≥ 3` (it cites Rudin's theorem in `Dⁿ`), the theory of irreducible components used in §3, and the infinite-area
example. Details: `NOTEBOOK.md` D-01–D-10.

**A different proof of Lemma 3.** At the divisor level, the boundary values of Lemma 3 come from the Laurent
decomposition of a logarithm of `H` on a product of annuli around `T²`: with `H = z₁^M z₂^N e^Φ` there and
`G = −P₁⁺P₂⁺Φ + conj(P₁⁻P₂⁻Φ(1/z̄))`, the identity `I − P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻` on `T²` gives
`log |H| + Re G = Σ log |z₁ − a| + Σ log |z₂ − b|` (sums over the zeros of the slices), hence `|H e^G| ≤ 2^{M+N}`. This
replaces Andersson's minimal-`L²` solution operator and Stokes' formula on `Δ = {|ξ₁| = |ξ₂|}` (`blueprint/M04`,
`M07`, `M08`).

## Layout

| Path | Content |
|---|---|
| `CharpentierOrtegaCerda/Defs.lean` | statement-level definitions (imports only Mathlib) |
| `CharpentierOrtegaCerda/**` | the formalization (namespace `COC`), one or more files per blueprint module |
| `CharpentierOrtegaCerda/Osgood/` | Osgood's lemma in two variables, vendored from Geoffrey Irving's [`ray`](https://github.com/girving/ray) (Apache-2.0, commit 53f1708), pruned and ported to v4.36.0 |
| `blueprint/` | the blueprint: `README.md` (scope, design, mathematical route, module table, dependency graph) and one detailed doc per module (M00–M12) |
| `reviews/` | independent referee reports on the blueprint and scaffold (rv1–rv6) |
| `comparator/` | main statements, comparator configuration and log |
| `NOTEBOOK.md` | errata, gaps and simplifications found in the paper; formalization divergences |
| `fixed/charpentier_ortega_fixed.pdf` | the corrected paper (its TeX source, the version with the changes marked in red and the audit are kept locally) |
| `formalization.yaml` | metadata ([formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4) |
| `scripts/` | statement-freeze check, challenge generator, blueprint statement sync, worktree helper, comparator sandbox wrapper |

| Module | Lean | Content |
|---|---|---|
| M00 | `Defs.lean`, `Basic.lean` | definitions and basic API (tori, corners, divisors, zero counts, torus means) |
| M01 | `Osgood.lean`, `Osgood/` | Osgood's lemma (continuous and separately holomorphic ⇒ holomorphic) |
| M02 | `Polydisc.lean`, `Polydisc/` | maximum principle on polydiscs, Montel and Harnack in two variables |
| M03 | `OneVar.lean`, `OneVar/` | factorization on a disc, argument principle, Jensen on annuli, local constancy of zero counts |
| M04 | `Laurent.lean`, `Laurent/` | Laurent projections on annuli (one and two variables), logarithm on a product of annuli |
| M05 | `Lemma1.lean` | Lemma 1 |
| M06 | `Lemma2.lean`, `Lemma2/` | Lemma 2 (identity (6), torus-mean bounds) |
| M07 | `Lemma3.lean`, `Lemma3/` | Lemma 3 (divisor form) |
| M08 | `Lemma4.lean` | Lemma 4 (divisor form) |
| M09 | `Theorem1Prime.lean` | Theorem 1′ (divisor form), §2.3 |
| M10 | `Theorem1.lean` | Theorem 1; Rudin's and Chee's theorems |
| M11 | `SectionIII.lean` | Rudin's theorem with lower bound; cores of Proposition 2 and Theorem 3 |
| M12 | `Examples.lean`, `Examples/` | Blaschke condition, finite-area example, lens area, Amar's example |

## Building

Lean `v4.36.0`, Mathlib `v4.36.0`:

```sh
lake exe cache get
lake build
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json   # see comparator/README.md
```

## Quality pass (Tau Ceti filters)

Final pass (November 2026) on the whole library `CharpentierOrtegaCerda/` (7,864 lines in 33 files, 405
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
is adapted from Geoffrey Irving's `ray` library (Apache-2.0). License: Apache-2.0.
