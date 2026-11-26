# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs, shipped with Lean as
`lake comparator`. For every theorem listed in `config.json` it checks that:
1. it is stated in `COCSolution` exactly as in `COCChallenge` (all declarations used in the statements must coincide);
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../COCChallenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `CharpentierOrtegaCerda/Defs.lean`), and states the nine main theorems with `sorry`. |
| `statements.lean` | The main-theorem statements, verbatim copies of those in the project. |
| `../scripts/make_challenge.py` | Regenerates `COCChallenge.lean` and `config.json` from `Defs.lean` and `statements.lean`. |
| `../COCSolution.lean` | `import CharpentierOrtegaCerda`: the project proves the theorems with the same names (namespace `COC`). |
| `config.json` | The comparator configuration (9 theorems). |
| `last_run.log` | The log of the last run. |

## The nine theorems

All are stated at the divisor level (see `../README.md`, *Scope*): a divisor of `D²` is given by a holomorphic
defining function `h`, and "the divisor of a bounded holomorphic function" means `∃ f ∈ H^∞(D²)` with `f = g·h`, `g` a
holomorphic unit.

| Name | Paper |
|---|---|
| `COC.theorem1` | Theorem 1 (p. 328): a divisor of `D²` avoiding the tori `T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0,1)`, `η_i` continuous with `η_i(t) → 1`, is the divisor of a bounded holomorphic function |
| `COC.theorem1'` | Theorem 1′ (p. 334), divisor form; hypothesis (c) in the torus-mean form (NOTEBOOK D-05, D-06); conclusion `|f| ≤ 1` (a negative solution `u = log |f|` of `i∂∂̄u = θ`) |
| `COC.lemma1` | Lemma 1 (p. 331): the slice zero counts `M`, `N` are constant near the tori of the curve |
| `COC.lemma2_jensen` | Lemma 2, identity (6) (p. 333): `I(t) − I(t₀) = M log(η₁(t)/η₁(t₀)) + N log(η₂(t)/η₂(t₀))` |
| `COC.lemma2` | Lemma 2 (p. 332), torus-mean form: the means of `log |h|` over the tori of the curve and over `T_r × T_r` are bounded (the Blaschke integral via [Ch1] is not formalized) |
| `COC.lemma3` | Lemma 3 (p. 334), divisor form: explicit boundary values on `T²` of a solution `log |H| + Re G` of `i∂∂̄u = θ_H` |
| `COC.lemma4` | Lemma 4 (p. 341), divisor form (regularized situation): `|H E| ≤ 2^M` with `E(0) = exp(−∫_{T²} log |H|)` |
| `COC.chee` | Remark 1 after Theorem 1 (p. 328): Chee's theorem (Zarantonello's question) for `n = 2` |
| `COC.rudin` | Rudin's theorem in `D²` with the lower bound near `T²` used in the proof of Proposition 2 (p. 345) |

`prop2_core`, `theorem3_core` and `theorem3_core'` (the analytic cores of Proposition 2 and Theorem 3, with the
decomposition into irreducible components as hypotheses) are proved in the project but deliberately not listed here
(NOTEBOOK D-07).

## How to run

From the repository root:

```sh
lake exe cache get                     # prebuilt Mathlib
python3 scripts/make_challenge.py      # (re)generate COCChallenge.lean and comparator/config.json
lake build COCChallenge COCSolution    # optional: warms the cache
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` builds and exports `COCChallenge` and `COCSolution` inside a `bwrap` sandbox (bubblewrap must be
installed) and runs the Lean kernel on the export. If `.lake/packages` is a symlink to a directory outside the project
(as here, where it points to a shared prebuilt Mathlib), the symlink dangles inside the sandbox; `scripts/bwrap-pkgs`
is a wrapper for `bwrap` that adds a read-only bind of the symlink target. Without such a symlink, plain
`lake comparator --config comparator/config.json` suffices.

Expected final output (obtained on 2026-11-26 with Lean v4.36.0 and Mathlib v4.36.0, after the quality pass; log in
`last_run.log`):

```
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```
