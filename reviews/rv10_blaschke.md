# rv10: review of the Blaschke condition of Lemma 2 (`COC.lemma2_blaschke`)

Reviewed: `git diff e165044..8b1d9f5`. Paper: p. 332, TeX l. 357–383. By reading and with text scripts only: no Lean was run and no build. The committed comparator log accepts the 21 theorems.

**Verdict: accept.** The statement is true, not vacuous, and gives the conclusion of Lemma 2. No fatal or major finding. F1 and F2 are sentences that are now false; the rest is wording.

## Findings

**F1 (low). `NOTEBOOK.md` D-02, l. 150–151, is false now.** It says: "that they are special cases of the general forms (the slices of `i∂∂̄ log|h|` are given by the zeros) is not formalized here". The fact in the parenthesis is now in the project: `ZB.ae_slice_eq` in `ZeroSetsBidisk/LogModulus.lean`. The deduction of the divisor forms from the general ones is still not done.
*Repair:* "that they are special cases of the general forms is not formalized here (that the slices of `i∂∂̄ log|h|` are given by the zeros is now proved: `ZB.ae_slice_eq`)".

**F2 (low). `blueprint/README.md`, l. 128, is stale.** "The paper then invokes [Ch1] to get `∫ δ|θ| < ∞`; we stop at the torus-mean bound" contradicts l. 74–76 of the same file.
*Repair:* "…; `lemma2` stops at the torus-mean bound, which is what the limit argument of §2.3 needs (§3.5 below), and `lemma2_blaschke` proves the Blaschke condition by another route (M06 §6)".

**F3 (low). The last step to `∫ δ|θ|` is by hand; only the NOTEBOOK says it.** Lean proves `∫ δ (θ₁₁ + θ₂₂) < ∞`. `README.md` (Scope, l. 50–51), the docstring of `lemma2_blaschke` and `comparator/README.md` write `∫ δ|θ| < ∞` without the reason. The status item of the README says "Lemma 2 is complete".
*Repair:* add to the README and the docstring: "comparable to `∫ δ|θ|`, since `2|θ₁₂| ≤ θ₁₁ + θ₂₂` by positivity (this comparison is not in Lean)".

**F4 (low). The docstring of the theorem does not say what `κ₁`, `κ₂` are, nor that they exist.** The module docstring does, but the reader of `COCChallenge.lean` sees only the first one.
*Repair:* add "`κ₁ z₂` and `κ₂ z₁` are the slices `θ₁₁(·, z₂)` and `θ₂₂(z₁, ·)`; `θ` and its slices exist for every such `h` (`ZB.isSolution_logCurrent`, `ZB.exists_isSlicing`)". Generate the challenge file again (together with F3).

**F5 (low). Two docstrings in `Blaschke/Main.lean`.**
- `lintegral_slices_lt_top`: "The Blaschke condition in the first variable of the slices `θ(w, ·)`". The weight is `1 - |ζ|` in the second variable, and `w` is the parameter. *Repair:* "The condition `∫ (1 - |ζ|) θ₂₂(w, ζ) < ∞`, for a kernel whose measures are those of the zeros of the slices `h(w, ·)`."
- Module docstring: "The current `θ` is a solution of `i∂∂̄ log |h| = θ`". It is `log |h|` that is the solution (`ZB.IsSolution Θ u`). *Repair:* "The current is `θ = i∂∂̄ log |h|` (`ZB.IsSolution`)."

**F6 (low). Lists.**
- `comparator/README.md`: "The three with `_current` in their name are for general currents and forms, the others for divisors": `lemma2_blaschke` is for a divisor but uses its current and slices. Add this.
- `README.md` l. 83: "(rv1–rv9)" should be rv1–rv10. `formalization.yaml`: the list of reviewers, and the note "Third version … reviewed in rv9", do not mention `lemma2_blaschke` nor rv10.
- `VENDORED.md`, row `Blaschke/*.lean`: add that `Lemma24.lean` is split here in `Deficit.lean`, `Slices.lean` and `Main.lean`.

## What was checked

**The mass.** `blaschkeMass κ₁ κ₂ = ∫_D ∫ δ(ζ, w) κ₁ w(dζ) dm(w) + ∫_D ∫ δ(w, ζ) κ₂ w(dζ) dm(w)`.
- `κ₁ w = θ₁₁(·, w)`: a measure in the first variable, `z₂ = w` fixed. `κ₂ w = θ₂₂(w, ·)`: a measure in the second variable, `z₁ = w` fixed. This is `IsSlicing.coeff_left` and `coeff_right`, and the arguments of `δ` in the two terms agree with it.
- `δ = min(1 - |z₁|, 1 - |z₂|)` is the distance to `∂D²`.
- The slices disintegrate the coefficients `θ_jj = ∂_j∂̄_j log|h|` with respect to Lebesgue measure, without a constant. In the form `i dz_j ∧ dz̄_j = 2 dm` there is a factor 2, and the measure of a zero is `(π/2) δ_a`, while the paper counts it as 1 (N-14). These constants do not change the finiteness.
- The kernels are locally finite on `D`, so the functions of `w` are measurable and the lower integrals are not junk.
- `δ|θ|`: positivity gives `|θ₁₂|² ≤ θ₁₁θ₂₂`, so `2|θ₁₂| ≤ θ₁₁ + θ₂₂`, and the sum of all `|θ_jk|` is at most `2(θ₁₁ + θ₂₂)`. A test function determines a locally finite measure on `D²`, and `δ ≥ 0` is a limit of an increasing sequence, so `blaschkeMass < ⊤` gives `∫ δ|θ| < ∞`. Conversely `θ₁₁ + θ₂₂ ≤ 2|θ|`.

**The first two conclusions** are `∫ (1 - |z_j|) θ_jj < ∞`. As `δ ≤ 1 - |z_j|`, they imply the third one and are stronger than the paper. Examples: for `h = z₁`, `κ₁ w = (π/2) δ₀` and `κ₂ w = 0` for almost every `w`, and all is finite.

**Hypotheses.** `IsRadiusCurve` and `AvoidsTori` are those of Theorem 1. Lemma 2 assumes the conclusion of Lemma 1 and that the support of `θ` does not meet the neighbourhoods of the tori. The second part gives `AvoidsTori`, and then the first follows from Lemma 1. So the hypotheses are equivalent (D-05, L2-D2 say it). A divisor of `D²` has a global `h` (`Cousin.divisor_principal`).

**Not vacuous.** `AvoidsTori` at `t = 0` gives a point with `h ≠ 0`. Then `ZB.isSolution_logCurrent` gives `Θ` for every `h` holomorphic in `D²` and not identically `0`, and `ZB.exists_isSlicing` gives `κ₁, κ₂` for every `Θ`. Both are in the project. The theorem holds for every choice of the slices, which are unique almost everywhere.

**Agreement with the thesis** (`Tesi.Bounded.lemma2_4_blaschke`): the same statement up to the namespaces. The definitions `IsRadiusCurve`, `AvoidsTori`, `IsSolution`, `IsSlicing` and `blaschkeMass` are the same. All the auxiliary statements are the same; two proofs differ (polar coordinates from AnalysisToolkit, `ball_eq_bidisc`). `f5d8414` is the last commit there that changes the source files. The 37 files of `ZeroSetsBidisk/` are identical to commit `cb24cf6` of MR1611181.

**Challenge file.** The 20 old statements are the same as at `e165044`; one docstring changed (`lemma2`, right). The new one is the statement of `Main.lean`. `challenge.json`, `config.json` and `last_run.log` have the 21 names; the log ends with "Your solution is okay!".

**Documents.** 86 files with 23,502 lines and 37 files with 10,110 lines: right in `README.md` and `formalization.yaml`. `M06` §6 and D-05 describe the proof in the code; the formulas of the four steps agree with `Jensen.lean`, `Deficit.lean`, `Slices.lean` and `Main.lean`, with the constants.
