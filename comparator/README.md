# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs, shipped with Lean as
`lake comparator`. For every theorem listed in `config.json` it checks that:
1. it is stated in `COCSolution` exactly as in `COCChallenge` (all declarations used in the statements must coincide);
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../COCChallenge.lean` | The definitions used in the main statements, copied from the project, and the main statements with `sorry`. Generated. |
| `../COCSolution.lean` | Imports the project, which proves the theorems with the same names. |
| `challenge.json` | The list of the main theorems. |
| `config.json` | Configuration of comparator. Generated. |
| `last_run.log` | The log of the last run. |

## The 21 theorems

The three with `_current` in their name are for general currents and forms, the others for divisors (see `../README.md`, *Scope*); `COC.lemma2_blaschke` is for a divisor, in terms of the slices of its current.

| Name | Paper |
|---|---|
| `COC.theorem1` | Theorem 1 (p. 328): a divisor of `D²` avoiding the tori `T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0,1)`, `η_i` continuous with `η_i(t) → 1`, is the divisor of a bounded holomorphic function |
| `COC.theorem1'` | Theorem 1′ (p. 334), divisor form; hypothesis (c) in the torus-mean form (NOTEBOOK D-05, D-06); conclusion `|f| ≤ 1` (a negative solution `u = log |f|` of `i∂∂̄u = θ`) |
| `COC.lemma1` | Lemma 1 (p. 331): the slice zero counts `M`, `N` are constant near the tori of the curve |
| `COC.lemma2_jensen` | Lemma 2, identity (6) (p. 333): `I(t) − I(t₀) = M log(η₁(t)/η₁(t₀)) + N log(η₂(t)/η₂(t₀))` |
| `COC.lemma2` | Lemma 2 (p. 332), torus-mean form: the means of `log |h|` over the tori of the curve and over `T_r × T_r` are bounded |
| `COC.lemma2_blaschke` | Lemma 2 (p. 332), the Blaschke condition `∫ δ \|θ\| < ∞`, in the comparable form `∫ δ (θ₁₁ + θ₂₂) < ∞` (`2 \|θ₁₂\| ≤ θ₁₁ + θ₂₂`), in terms of the slices of the current; also `∫ (1 − \|ζ_j\|) θ_jj < ∞` |
| `COC.lemma3` | Lemma 3 (p. 334), divisor form: explicit boundary values on `T²` of a solution `log |H| + Re G` of `i∂∂̄u = θ_H` |
| `COC.lemma4` | Lemma 4 (p. 341), divisor form (regularized situation): `|H E| ≤ 2^M` with `E(0) = exp(−∫_{T²} log |H|)` |
| `COC.theorem1'_current` | Theorem 1′ (p. 334) for closed positive currents, with the bound in `L¹(D²)` |
| `COC.lemma3_current` | Lemma 3 (p. 334) for closed real forms with coefficients in `C^∞(D̄²)`, with the sign of the `Δ`-term corrected (NOTEBOOK N-30); this term is written over `T² = ∂Δ` |
| `COC.lemma4_current` | Lemma 4 (p. 341) for closed positive currents |
| `COC.chee` | Remark 1 after Theorem 1 (p. 328): Chee's theorem (Zarantonello's question) for `n = 2` |
| `COC.rudin` | Rudin's theorem in `D²` with the lower bound near `T²` used in the proof of Proposition 2 (p. 345) |
| `COC.proposition2` | Proposition 2 (p. 329), every `n`: if `div F` agrees near `Tⁿ` with the divisor of a bounded function, it is the divisor of a bounded function |
| `COC.proposition2_bidisc` | the same for `n = 2`, in `ℂ × ℂ` |
| `COC.rudin_polydisc` | Rudin's theorem in `Dⁿ` ([Ru1], p. 327), with the lower bound near `Tⁿ` |
| `COC.theorem3` | Theorem 3 (p. 330): if `X` has on `Δ_r` the same multiplicities as the divisor of a bounded function, `X` is contained in the divisor of a bounded function |
| `COC.amar_example` | Amar's example (p. 330), with the function `f` constructed |
| `COC.Cousin.divisor_principal` | every divisor of `D²` given by local equations has a global one |
| `COC.Examples.infiniteArea_example` | the infinite-area example (§1) |
| `COC.Examples.exists_innerFunction_not_finiteBlaschke` | there are functions `g` as in that example |

`prop2_core`, `theorem3_core` and `theorem3_core'`, the first forms of Proposition 2 and Theorem 3, with the decomposition into
irreducible components as hypotheses, remain in the project and are not listed (NOTEBOOK D-07).

## How to run

```sh
python3 scripts/make_challenge.py    # writes the challenge file and config.json
scripts/check_constants.sh           # quick check: same definitions and statements (not the proofs)
scripts/run_comparator.sh            # the full check
```

`lake comparator` needs `bubblewrap`. The wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` is a symlink to a
directory outside the project.
