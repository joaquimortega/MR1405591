# Formalization notebook

**Source:** P. Charpentier and J. Ortega-Cerdà, *On the zero sets of bounded holomorphic functions in the bidisc*,
Pacific J. Math. **174** (1996), no. 2, 327–346 (MR1405591). Page numbers are the journal's (PDF page N of
`literature/charpentier.pdf` = journal page 326 + N). Equation numbers are the printed ones, (1)–(25). The TeX labels
are names, not numbers: `1` = (1), `Je`, `monstre`, `B`, `A`, `C` = (2)–(6), label `k` = (k+5) for k = 2…18, `Lvora`,
`green` = (24), (25) (`fixed/SOURCE_DIFFERENCES.md` §1). Statements: Theorem 1 (`BIG`), Proposition 2 (`Alex1`),
Theorem 3 (`Alex2`), Lemmas 1–4 (`RuZa`, `Blas`, `Szego`, `Rudin`); Theorem 1′ is typeset by hand (TeX l. 487). The
sections I–III of the TeX are printed 1–3, its subsections 2.1–2.3 and 3.1–3.2. TeX line numbers refer to the authors'
preprint `literature/charpen.tex` (= `fixed/original_charpen.tex`).

This notebook records what we noticed in the source while formalizing it: mistakes, gaps, clarifications,
simplifications and deliberate divergences. The corrected TeX version (`fixed/`) is produced from it with minimal
changes.

**Conventions.** `D` is the unit disc, `D_r` the disc of radius `r`, `T_r` the circle of radius `r`, `T = T_1`;
`D² = D × D`, `T²` its distinguished boundary, "the tori" are the sets `T_{r₁} × T_{r₂}`. `θ = i Σ θ_ij dξ_i ∧ dξ̄_j`
is the current of a divisor `E` with defining function `h`, `θ = i∂∂̄ log|h|` (TeX l. 324). `Δ = {|ξ₁| = |ξ₂|}`,
`Δ_r = {r < |z₁| = |z₂| < 1}`. In the formalization (D-01; for general currents see D-02) the slice mass `∫_{|ξ₁|<r} θ₁₁(ξ₁, z₂)` is the zero count
`zeroCount (fun w ↦ h (w, z₂)) r`, and torus means are `torusAverage`. "Formalizes" means that the Lean declaration
states the corrected form; it does not mean that its proof is complete (see the status line).

**Update (2026-12-25).** Proposition 2 for every `n`, Theorem 3 and Amar's example are now proved without the hypotheses of
the first version (D-07, D-09): `proposition2`, `rudin_polydisc`, `theorem3`, `amar_example`. Also new: every divisor of
`D²` is principal (`divisor_principal`) and the infinite-area example (`infiniteArea_example`). The main list has 17
theorems. The project moved to Lean v4.37.0-rc2, Tau Ceti and AnalysisToolkit.

**Update (2026-12-26).** Theorem 1′ and Lemmas 3 and 4 are now proved also in the generality of the paper, for closed
positive currents and closed real forms: `theorem1'_current`, `lemma3_current`, `lemma4_current` (M16, D-02). The sign of the
`Δ`-term is settled (N-30). The main list had 20 theorems.

**Update (2026-12-26).** Lemma 2 is now complete: the Blaschke condition `∫ δ|θ| < ∞` is proved, in terms of the slices of the
current (`lemma2_blaschke`, D-05). The main list has 21 theorems.

**Status (2026-11-26): the formalization is complete** at the divisor level (D-01). The library
`CharpentierOrtegaCerda` has no `sorry`, and every statement named in a *Lean* field below is proved. The nine main
results (`theorem1`, `theorem1'`, `lemma1`, `lemma2_jensen`, `lemma2`, `lemma3`, `lemma4`, `chee`, `rudin`) depend only
on `propext`, `Classical.choice`, `Quot.sound` and are accepted by `lake comparator` against the self-contained
`COCChallenge.lean`; so are `prop2_core`, `theorem3_core`, `theorem3_core'`. The formal proofs therefore confirm the
corrected forms of the entries that have a Lean counterpart; the suggested *TeX* changes were checked by hand and by an
independent audit of the corrected version (`fixed/`, local).

**Verification.** Every claim about what the paper prints was checked against renders of the printed PDF. All 20
pages were rendered with the Read tool, and the glyph-level items N-27, N-35 and N-37 were re-rendered at 400 dpi.
The OCR text layer was not used for formulas. Quotations are taken from the TeX, with line numbers checked against
`cat -n`. The page-by-page comparison `fixed/SOURCE_DIFFERENCES.md` found that the print is this TeX after light
copy-editing: no formula, hypothesis or argument differs, and every formula typo of the TeX is also in print. The only
copy-editing change that touches an entry is "(1-1) current" (TeX l. 927), printed "(1,1)" in the statement of
Lemma 4 but left as "(1−1) form" in its proof (l. 970; N-50). So every entry below is present in both versions. The
identity of N-39 was recomputed with sympy while compiling.

**Entry types:**
- **E**: erratum (false as printed);
- **G**: gap, implicit step or clarification;
- **T**: typo;
- **S**: simplification (found through the formalization), or a remark that simplifies the paper's argument;
- **D**: formalization divergence.

**How to read an entry.**
- *Printed*: what the paper says, quoted from the TeX (= print), with the TeX lines and the journal page; in the
  quotations `\ref{…}` is replaced by the printed number.
- *Correct*: the correction or the missing argument. *Why*: the justification (a counterexample for E).
- *Status*: who checked it.
  - `SD-xx`: item `xx` of `fixed/SOURCE_DIFFERENCES.md` (§3: E1–E13, N1–N7, S1, H1–H7; §2(b): B1–B12), the
    comparison of the TeX with renders of every printed page.
  - `Mxx`: the notebook items (§5) of the blueprint module `blueprint/Mxx_*.md`, with the label used there (e.g.
    `M06 L2-G3`, `M11 G6`; unlabelled items by their type).
  - `rvN`: the referee report `reviews/rvN_*.md` (rv1: M00–M03; rv2: M04, M07, M08; rv3: M05–M06; rv4: M09–M10;
    rv5: M11–M12; rv6: reconciliation), with the item label. rv2 has no notebook section; it is cited only for its
    §1.8 (normalization, the `Δ`-term at the divisor level), §1.9 (Lemma 4 bounds), §2 (numerical test), M07-4 and
    M08-1.
  - "Added while compiling": found or completed while compiling this notebook, checked against the TeX and the
    render, not by a referee.
  - "Disagreement": the sources differ; the entry says which one is right and why.
- *Lean*: the declaration(s) under `CharpentierOrtegaCerda/` that formalize the corrected form, or "none".
- *TeX*: the minimal change to `literature/charpen.tex` for the corrected version, as `l. N: old → new`, where `old`
  is an exact substring of line N (`l. N: old → (deleted)` removes `old`). Repeated binary operators at line breaks
  (SD-B7) are not double signs and are left alone. "none (formalization-only)" when the entry concerns only the
  formalization; "none" when no textual change is appropriate.

**Numbering.** D-01–D-07 keep the numbers of the first version of this notebook (2026-11-25), which the blueprint
cites; D-08–D-10 were added while compiling. The entries N-01–N-50 are numbered in the order of the paper. Issues
found during the implementation will be logged as I-01, I-02, … in the last section.

---

## Main findings at a glance

- **N-03 (E), the finite-area example, pp. 328–329.** The argument restricts `f` to the diagonal, which needs
  `f(z, z) ≢ 0`. With "vanishes on `E`" read literally, the claim is false for some admissible sequences (Bergman zero
  sets: `f((z₁+z₂)/2)(z₁−z₂)²` is bounded and vanishes on `E`) and true for others; the introductory sentence is
  true. Minimal fix: "whose zero set is `E`", with distinct `a_i`.
- **N-08 (G), Remark 1 after Theorem 3, p. 330.** For `α ∈ (0,1)` one side of `{|z₁| + (α−1)|z₂| = α}` is not
  pseudoconvex, so the "curve, not a point" step of the proof of Theorem 3 does not apply. The Remark is not proved
  for `α > 0`.
- **N-48 (G), proof of Theorem 3, p. 345.** "It can not be a point because … are pseudoconvex domains" is not the
  argument: `log|z₁/z₂|` is harmonic on the curve. The step also needs `r ≥ 0` (the component `{z₂ = 0}` meets `Δ`
  only at the origin, N-47) and must allow components contained in `Δ`.
- **N-42, N-43 (G), §2.3, p. 345.** "(a) (b) and (c) on `θ` imply that `θⁿ` satisfies (a′) (b′) and (c′)" is
  asserted without proof; `θⁿ` must be the pull-back by the dilation (composing the coefficients gives a current that
  is not closed if `r¹_n ≠ r²_n`), and the radius of (a′) depends on `n`.
- **N-34 (G), Lemma 4, p. 343.** The vanishing of the `Δ`-term is justified only by "the support of `θ^ε₁₂`", which
  does not make the integrand vanish; Stokes' formula on `Δ ∩ {|ξ₁| = |ξ₂| > r₁}` repairs it.
- **N-46 (G), Proposition 2, p. 345.** The proof uses Rudin's theorem with "`1/h₂` bounded in a neighbourhood of
  `Tⁿ`", which is not part of Rudin's theorem as quoted on p. 327 (proved with the lower
  bound for every `n`: `rudin_polydisc`; for `n = 2` also `rudin`).
- **N-06, N-07 (G), statements of Proposition 2 and Theorem 3.** `X ∩ ϑ(Tⁿ) = Y ∩ ϑ(Tⁿ)` and `X|Δ_r = Y|Δ_r` must
  include multiplicities for the proofs to give the stated conclusions.
- **N-14, N-17, N-37 (E/T, constants).** The bare slice masses `∫θ_jj` are the zero counts of Lemma 1 only up to a
  factor `π`, and Jensen's formula (2) lacks `1/2π`. One footnote fixing the convention and two formula changes make
  all the constants consistent.
- **N-23, N-39 (E).** The last display of Lemma 2 (a multiplicative bound with a constant depending only on `η(t₀)`)
  is false, and the formula for `Δf` on p. 344 is an inequality, not an equality. Both are harmless.
- **N-13, N-12 (E).** Lemma 1's "`M > 0, N > 0`" (the counts can be `0`). In Amar's example "it intersects `Δ` in
  the same set as `Z(k)`" fails unless `f(0) = 0`; it holds for `Δ_r`, `r ≥ 0`.
- **N-31, N-19, N-40 (S).** At the divisor level Lemmas 3 and 4 reduce to a Laurent-series argument on a product of
  annuli, with the sharp constant `log 2`; Lemma 2 needs no global partition; the limit of §2.3 is Montel plus
  Harnack, normalized at the origin by hypothesis (c).

---

## Formalization divergences

**D-01 (divisor level).** The paper works with closed positive (1,1)-currents `θ`. Mathlib has no currents, no Stokes
theorem on hypersurfaces, no several-variable Cauchy theory and no analytic sets. With the author's agreement
(2026-11-25) the formalization is at the level of divisors (for Theorem 1′ and Lemmas 3, 4 there are also the general forms, D-02):
- a divisor `E` of `D²` is given by a holomorphic defining function `h` (as in the proofs of Lemmas 1 and 2,
  pp. 331–332), and `Supp E` is the zero set of `h`;
- the slice masses `∫_{|ξ₁|<r} θ₁₁(ξ₁, z₂)` are the numbers of zeros of `h(·, z₂)` in `D_r` (`zeroCount`), so no
  normalizing constant enters (cf. N-14);
- "`E` is the divisor of a bounded holomorphic function" is `∃ f ∈ H^∞(D²)`, `f = g h` with `g` a holomorphic unit
  (`SameDivisorOn`).

Every divisor of `D²` is principal (second Cousin problem). Since 2026-12-25 this is proved: `divisor_principal`, for
divisors given by local equations (Cousin data). For `Dⁿ`, `n ≥ 3`, it is part of the encoding. *Lean:* `Defs.lean`
(`zeroCount`, `torusAverage`, `SameDivisorOn`, `DivisorLEOn`, `IsBoundedHolomorphicOn`, `IsRadiusCurve`,
`AvoidsTori`, `torus`, `corner`). *Status:* M00 §5 (D); M05 L1-D1; rv1 (faithfulness of the definitions); rv4 §1.4.

**D-02 (Theorem 1′, Lemmas 3 and 4 for general currents).** *First version (November 2026):* only their specialisations to
currents of divisors (`theorem1'`, `lemma3`, `lemma4`). *Since 2026-12-26* also the general statements: `theorem1'_current`,
`lemma3_current`, `lemma4_current` (M16), copied from the formalization of the thesis, where they are Theorem 2.1′ and Lemmas
2.5, 2.6. The proof of Lemma 3 is another one: Fourier series on `T²` in place of Andersson's kernel and Stokes' formula. The
proof of Lemma 4 follows the paper (regularization, Lemma 3, a formula of Jensen type, limit), with (25) replaced by that
formula. Readings: a current is given by its coefficients; the slices exist for almost every `z`, so (b) and (b′) are for almost
every `z`; (c) is stated with `θ₁₁ + θ₂₂`, comparable to `|θ|`; `C^∞(D̄²)` means restrictions of functions of `C^∞(ℂ²)`; the
`Δ`-term is written as an integral over `T² = ∂Δ` (N-30). The masses in (b), (b′), (c), (c′) are taken with Lebesgue
measure: with the reading of N-14 (zero counts for a divisor) `M` is multiplied by `π/2`, which changes only the constant `C`. "Negative
solution" means a locally integrable function `u` with `u ≤ 0` almost everywhere and `i∂∂̄u = θ` in the sense of distributions; that `u` is
almost everywhere equal to a plurisubharmonic function is not stated. The equality of the integral over `T²` with the integral over `Δ`
(Stokes' formula) is by hand, not in Lean. The divisor forms are proved independently. The slices of
`i∂∂̄ log|h|` are given by the zeros (`ZB.ae_slice_eq`); the deduction of the divisor forms from the general ones is not formalized here.
*Status:* M07 §5 (D); M08 §5 (D); rv6 §4.

**D-03 (Lemma 3 by a Laurent-series argument).** At the divisor level the boundary values of Lemma 3 are obtained
from the Laurent decomposition of a logarithm of `H` on a product of annuli around `T²` (README §3.3, M04, M07; N-31),
instead of Andersson's minimal-`L²` solution and Stokes' formula on `Δ`. `lemma3` assumes `H` holomorphic on `D_R²`,
`R > 1`, and zero-free on a product of annuli `{s < |z_i| < R}`; by compactness of `T²` this is equivalent to
"`H ≠ 0` on `T²`", the weakest hypothesis under which the boundary formula makes sense. Its conclusion (★) is the
paper's `M̃(θ_H)` on `T²` because the `Δ`-term vanishes for `θ_H` (`θ_H = 0` near `T²`); this identification is an
interpretation, not a step of the formal proof. *Status:* M04 §5 (D); M07 §5 (D); rv2 §1.8, M07-4.

**D-04 (Lemma 4).** `lemma4` formalizes the regularized situation of the proof of Lemma 4, not the hypotheses
(a′)–(c′): `H` is holomorphic on `D_R²` (`R > 1`) and zero-free near `T²` (`θ = 0` near `T²`, instead of (a′)
`θ₁₂ = 0` near `T²`); the slice counts are bounded on `T²` (instead of the corner supremum (b′)); (c′) is dropped. The
`L¹` bound (ii) is replaced by the normalization of the unit at the origin, `E(0) = exp(−∫_{T²} log|H| dσ)`; this is
what the limiting argument of §2.3 needs, with hypothesis (c) of Theorem 1′ in the form of D-05. Since
`u(0) = log|H(0)| − ∫_{T²} log|H| dσ − M log 2` can be `−∞`, this normalizes the unit, it does not bound `u` below.
The general statement, with the hypotheses of the paper, is `lemma4_current`.
*Status:* M08 §5 (D); rv2 M08-1; rv4 §1.4.

**D-05 (Lemma 2 and hypothesis (c) of Theorem 1′).** Lemma 2 is formalized in the form its proof establishes: the
means of `log|h|` over the tori `T_{η₁(t)} × T_{η₂(t)}` and `T_r × T_r` are bounded above (`lemma2`, with identity (6)
as `lemma2_jensen`). The paper's conclusion, the Blaschke condition `∫ δ_{∂D²}|θ| < ∞`, follows from this by [Ch1]
(TeX l. 379–382). The formalization does not use [Ch1]: `lemma2_blaschke` proves the condition with Jensen's formula in one
variable on the slices (code of the formalization of the thesis, `Blaschke/`). For `θ = i∂∂̄ log|h|` and its slices it gives
`∫ (1 - |ζ_j|) θ_jj < ∞`, `j = 1, 2`, which is stronger than the paper's condition, and hence
`∫ δ (θ₁₁ + θ₂₂) < ∞`; this is comparable to `∫ δ|θ|`, since `2|θ₁₂| ≤ θ₁₁ + θ₂₂` (this comparison is by hand, not
in Lean). The proof compares, on almost every slice `h(w, ·)`, the zeros counted with `log(r/max(|ζ|, b))` with the
circle means of radii `b` and `r`, integrates in `w` over a disc of radius `R`, bounds the two integrals of the means by
the torus `T_{η₁} × T_{η₂}` near `T²` (`≤ C`, by `lemma2`) and by a fixed torus of the curve, and lets `R, r → 1`. `lemma2` assumes the hypotheses of Theorem 1 (`IsRadiusCurve`,
`AvoidsTori`), not the conclusion of Lemma 1; the paper's proof uses them anyway, to build the sets `S_i` (N-19);
`lemma2_jensen` assumes the counts on the tori only.

Accordingly hypothesis (c) of Theorem 1′ is formalized as "the means of `log|h|` over the tori `T_{r¹_n} × T_{r²_n}`
are bounded above". Formal (c) implies the paper's (c). Torus means of `log|h|` are nondecreasing in each radius, so
they bound `sup_r ∫_{T_r×T_r} log|h|`, and that implies the Blaschke condition by [Ch1], as used in the proof of
Lemma 2 (TeX l. 379–382). Hence `theorem1'` is a special case of Theorem 1′ for divisors, with D-06. Conversely, the
conclusion of Theorem 1′ implies formal (c): if `f = g h` with `|f| ≤ 1`, the means of `log|h|` are at most
`−log|g(0)|`. So formal (c) is necessary. It is a property of the divisor: changing the defining function by a unit
`g` shifts every mean by the constant `log|g(0)|`, so no "suitable" choice of `h` is needed.
The general statement, with the hypotheses of the paper, is `theorem1'_current`.
*Status:* M06 L2-D1, L2-D2; M09 §5 (D); M10 §5 (G); rv3 (faithfulness of `lemma2`); rv4 m3 (this justification
replaces an appeal to [Ch1] in the direction the paper does not cite); rv6 §4.

**D-06 (hypotheses (a), (b) and the radii of Theorem 1′).** Formal (a) is "`h` has no zeros on the tori
`T_{r¹_n} × T_{r²_n}`". The paper's (a), "`Supp θ₁₂` does not meet the tori", is weaker for divisors: `Supp θ₁₂` is the
union of the components that are not lines `{z₁ = c}`, `{z₂ = c}`, so it allows such lines through the tori (e.g.
`h = z₁ − a` with `|a| = r¹_n`). Formal (b) is required on the tori only (the paper: on neighbourhoods `ϑ_n`, needed
for its regularization); under formal (a) the two are equivalent, by the local constancy of the counts
(`eventually_zeroCount_eq`). The radii `r^i_n` range over `[0,1)`, as printed: `theorem1'` takes `r_i n ∈ Ico 0 1`,
and its proof applies `theorem1'_of_pos` (radii in `(0,1)`, needed for the dilation) to a tail of the sequences, which
exists because `r^i_n → 1` (cf. N-42). With these hypotheses and D-05, `theorem1'` is a special case of the paper's
Theorem 1′ for divisors. The general statement, with the hypotheses of the paper, is `theorem1'_current`.
*Status:* M09 §5 (D, D); rv4 §1.1, §1.4, m1 (adopted); rv6 §4.

**D-07 (Section 3).** *First version (November 2026):* Proposition 2 only for `n = 2`, and the decomposition into
irreducible components a hypothesis (`F = F′F″`, `h = h′h″`, `F′ ∼ h′`): `prop2_core`, `theorem3_core`, `theorem3_core'`. These
remain in the library, but nothing depends on them.

*Now* both statements of the paper are proved without these hypotheses, by arguments without irreducible components:
- `proposition2` (every `n`, any neighbourhood of `Tⁿ`; `proposition2_bidisc` in `ℂ × ℂ`). The quotient `q = F/h` near `Tⁿ`
  is `z^m e^g`; the number of zeros and poles of its slices is bounded (Hankel determinants and Baire's theorem), so the negative
  Laurent parts of `g` are bounded, and `g` is a holomorphic function of `Dⁿ` plus a bounded one. For `h = 1` this is Rudin's
  theorem in `Dⁿ` with the lower bound of N-46 (`rudin_polydisc`). So nothing is quoted from [Ru1]. *Reason for the change:*
  Mathlib has no irreducible components of analytic sets, and Rudin's theorem had to be proved anyway.
- `theorem3`: hypothesis "`X` and `Y` have the same multiplicity at each point of `Δ_r`", reading (ii) of N-07, with
  `vanishingOrder`; `theorem3_of_le` needs only `≤`. The splitting `X = X′ + X″` is replaced by a global factorization
  `F B = h A` without common factors; `div A` is what `X` has in excess over `Y`. `A` has no zeros on `Δ_r` away from the origin (N-48), so
  Theorem 1 applies to `A` as the paper applies it to `X″`, and `f = ah`.

A divisor of `Dⁿ` is given by a global function `F`; this is proved for `n = 2` (D-01) and part of the encoding for `n ≥ 3`. The
conclusion of Theorem 3 presupposes `f ≢ 0` (`0` has no divisor) and "`Y` the divisor associated to `h`" presupposes `h ≢ 0`;
both are explicit in `theorem3`. *Status:* M11 §5 (D1, G9); M13, M15; rv5 B1, N-rv5-1; rv7.

**D-08 (Remark 1 after Theorem 1 and Rudin's theorem).** `theorem1_of_corner` is Rudin's theorem in `D²` in corner
form ("`h ≠ 0` on `{r < |z₁|, |z₂| < 1}`", `r < 1`), equivalent to "`E` does not meet a neighbourhood of `T²`" by
compactness of `T²`. `rudin` adds the lower bound `c ≤ |f|` on a smaller corner, used on p. 345 (N-46); so it is
stronger than Rudin's theorem as quoted on p. 327. `chee` is the Zarantonello–Chee theorem for `n = 2` with `0 ≤ r`
(Zarantonello: `r ∈ (0,1)`), a generalization; otherwise its hypothesis is Zarantonello's condition for `n = 2`.
Theorem 1 is obtained with the explicit bound `|f| ≤ 1`. *Lean:* `theorem1_of_corner`, `rudin`, `chee`, `theorem1`.
*Status:* M10 §5 (D, D, S); rv4 §1.3, m7; rv6 §4.

**D-09 (examples of the introduction).** The finite-area example is formalized in its corrected form (N-03):
`finiteArea_example` (`E` is not the zero set of a bounded holomorphic function; `a_i` distinct), with
`finiteArea_core` and `finiteArea_vanishing`. Of "the area of `E` is comparable to `Σ(1−|a_i|)^{3/2}`" only the planar
lens estimate is formalized (Mathlib's `ℂ × ℂ` carries the sup metric, so Hausdorff area in `ℂ²` is not available;
N-04). The results quoted from [Ch1], [Ch2], [Ch3] are not formalized. Since 2026-12-25:
- Amar's example has no hypothesis: `f(z) = ∏_{k≥0}(1 + (3/2)z^{4^k})` is in `L²(D) ∩ H(D)` and its zeros do not satisfy the
  Blaschke condition (`exists_amar_function`, `amar_example`). The paper quotes the existence of `f` (Horowitz).
  `amar_not_zeroSet` and `amar_not_divisor` are the statements for an arbitrary such `f`.
- The infinite-area example is proved (`infiniteArea_example`), with the area written as `∫_D (1 + |g′|²/4)` (Wirtinger's
  formula; the identification with a Hausdorff measure is not formalized). `exists_innerFunction_not_finiteBlaschke` gives a `g`.

*Lean:* `finiteArea_example`,
`finiteArea_core`, `finiteArea_vanishing`, `volume_ball_inter_ball_le`, `le_volume_ball_inter_ball`,
`amar_not_zeroSet`, `amar_not_divisor`, `amar_example`, `infiniteArea_example`. *Status:* M12 §5 (G3, G4, G6, D1); rv5; rv7.

**D-10 (infrastructure that the paper uses without comment).** The paper uses several-variable holomorphy of
parametric integrals and of locally uniform limits without comment; the formalization supplies Osgood's lemma once
(vendored from `ray`, Apache-2.0; only its two-variable Cauchy-series part, since every function it is applied to is
continuous). The maximum principle is used in its distinguished-boundary form (on tori); Montel's theorem is taken
from AnalysisToolkit (in the first version: equicontinuity on polydiscs and finite nets); the local constancy of zero counts (Lemma 1) is obtained through Jensen's
formula and the continuity of circle means; the argument principle of Lemma 1 (TeX l. 326–338) is formalized but not
used by the route. The contract corrections of the blueprint phase (M02 P1–P5, M03 E and S items) concern formal
statements, not the paper (README §3.9). *Lean:* `osgood`, `differentiableOn_of_separately`,
`norm_le_of_forall_mem_torus`, `exists_tendstoLocallyUniformlyOn_of_ultrafilter`, `harnack_log_norm`,
`eventually_zeroCount_eq`, `zeroCount_eq_circleIntegral`. *Status:* M01 §5 (D1, S1); M02 §5 (D1, S1); M03 §5 (D);
rv1.

---

## Errata, gaps, typos and simplifications, in the order of the paper

## 1. Introduction and examples (pp. 327–330)

### N-01 (T) — p. 328: "homomorphic"
- **Printed** (l. 153–155, p. 328): "Thus if we can find a solution `$u$` of (1) which is bounded from above, we have a
  bounded homomorphic function which defines the divisor `$E$`."
- **Correct:** "holomorphic". Read literally, "homomorphic" changes the meaning.
- **Status:** SD §3.5, SD-B12.
- **Lean:** none.
- **TeX:** l. 154: `homomorphic` → `holomorphic`

### N-02 (G) — p. 328: Remark 1 after Theorem 1 gives no curves
- **Printed** (l. 178–180, p. 328): "Observe that any Rudin variety satisfies the hypothesis of theorem 1 and also the
  varieties considered by Zarantonello and Chee."
- **Correct:**
  - Rudin: by compactness of `T²`, `E` misses a corner `{r < |z₁|, |z₂| < 1}`, `r ∈ [0,1)`; take
    `η₁ = η₂ = (1+r)/2 + (1−r)t/2`.
  - Zarantonello–Chee: Theorem 1 is for `D²`, so only `n = 2` is covered (for `n ≥ 3` see Remark 2). Take
    `η₁(t) = r + (1−r)t` and `η₂(t) = max(t, (1 + η(η₁(t)))/2)`. Then `η₂ ∈ [(1+r)/2, 1)`, `η₂ → 1`, and a zero on a
    torus would satisfy `|z₂| ≤ η(η₁(t)) < η₂(t) = |z₂|`.
  - The tempting `η₂ = η ∘ η₁` fails twice: Zarantonello's inequality is not strict, so zeros with `|z₂| = η(|z₁|)`
    may lie on the tori; and `η ∘ η₁` need not tend to `1` (e.g. `η ≡ r`).
- **Status:** M10 §5 (G); rv4 §1.3 (curves and edge cases confirmed), §5.
- **Lean:** `rudinRadius`, `isRadiusCurve_rudinRadius`, `avoidsTori_rudinRadius`, `theorem1_of_corner`;
  `cheeRadius₁`, `cheeRadius₂`, `isRadiusCurve_cheeRadius`, `avoidsTori_cheeRadius`, `chee` (D-08).
- **TeX:** l. 180: `Chee.` → `Chee.\footnote{For a Rudin variety, $E$ does not meet $\{r<|z_1|<1,\ r<|z_2|<1\}$ for
  some $r\in[0,1)$, and one can take $\eta_1(t)=\eta_2(t)=\frac{1+r}2+\frac{1-r}2t$. For the varieties of Zarantonello
  and Chee with $n=2$ one can take $\eta_1(t)=r+(1-r)t$ and $\eta_2(t)=\max\big(t,\frac{1+\eta(\eta_1(t))}2\big)$; the
  choice $\eta_2=\eta\circ\eta_1$ does not work in general.}`

### N-03 (E) — pp. 328–329: the finite-area example
- **Printed** (l. 185–187, p. 328): "As the following example shows, the condition of finite area of `$E$` is not
  sufficient for the existence of a bounded holomorphic function which vanishes on `$E$`." (l. 189–192) "Let `$a_i$`
  be a sequence in `$D$` such that `$\sum_{i=1}^\infty (1-|a_i|)^{3/2}< +\infty$` but
  `$\sum_{i=1}^{\infty}(1-|a_i|) = +\infty$`." (l. 201–203, p. 329) "If there were a function `$f\in H^\infty(D^2)$`
  such that `$f$` vanished on `$E$`, then `$g:D\to D$`, `$g(z) = f(z,z)$` is bounded and its zeros are `$\{a_i\}$`
  which do not satisfy the Blaschke condition."
- **Correct:** three statements must be separated (`E = ⋃ E_i`, `E_i = {z₁ + z₂ = 2a_i} ∩ D²`).
  1. *The printed argument* needs `g ≢ 0`. If `f` only vanishes on `E`, the zeros of `g` contain `{a_i}` but `g` may
     vanish identically. If `E` is the zero set of `f`, the zeros of `g` are exactly the `a_i` (the diagonal meets `E`
     only at the points `(a_i, a_i)`), so `g ≢ 0` and the argument is correct. It also needs the `a_i` distinct (or
     `E` counted with multiplicities): with `a_i ≡ 0`, `E = Z(z₁ + z₂)`. (`g` maps `D` into the disc of radius
     `‖f‖_∞`; harmless.)
  2. *The claim for an arbitrary admissible sequence* ("no `f ∈ H^∞(D²)`, `f ≢ 0`, vanishes on `E`") is false for
     some sequences and true for others. Precisely (rv5): a bounded `F ≢ 0` vanishing on `E` exists iff `{a_i}` lies
     in the zero set of some `φ ≢ 0` holomorphic on `D` with `|φ(w)| ≤ C(1−|w|)^{−m}` for some `m`.
     - (⇐) `F(z) = φ(w) t^{2m}`, `w = (z₁+z₂)/2`, `t = (z₁−z₂)/2`, is bounded, since `|t|² < 1 − |w|² ≤ 2(1−|w|)`.
     - (⇒) The Taylor coefficients `f_m(w)` of `t ↦ F(w+t, w−t)` on `|t| < 1−|w|` are holomorphic, satisfy
       `|f_m(w)| ≤ ‖F‖_∞(1−|w|)^{−m}` (Cauchy), vanish at every `a_i`, and are not all `≡ 0`.
     - Jensen's formula gives `n(r) = O((1−r)^{−1} log(1/(1−r)))` for the zeros of such a `φ`. So the claim fails for
       the non-Blaschke zero sets of Bergman functions (Horowitz), which automatically satisfy
       `Σ(1−|a_i|)^{3/2} < ∞`. It holds for `⌈2^{4k/3}⌉` equally spaced points on each circle `|z| = 1 − 2^{−k}`:
       there `Σ(1−|a_i|)^{3/2} ≍ Σ 2^{−k/6} < ∞`, `Σ(1−|a_i|) = ∞` and `n(r) ≍ (1−r)^{−4/3}`.
  3. *The introductory sentence* (l. 185–187), an existence statement, is therefore true even with "vanishes on `E`"
     read literally; but its proof needs a sequence as in 2 and the Taylor-coefficient argument, not the restriction
     to the diagonal.

  The intended meaning is that of Berndtsson's theorem quoted just before ("it can be defined by a bounded
  holomorphic function", l. 136–137). With "whose zero set is `E`" and distinct `a_i`, the claim and the argument are
  correct for every admissible sequence.
- **Why** (counterexample to the literal claim of l. 201–203): let `f ∈ L²(D) ∩ H(D)` have distinct zeros `a_i` with
  `Σ(1−|a_i|) = ∞` (Horowitz; this is the hypothesis of Amar's example, p. 330). By the Bergman estimate (N-11) and
  Jensen, `Σ(1−|a_i|)^{3/2} < ∞`. Then `F(z) = f((z₁+z₂)/2)(z₁−z₂)²` satisfies `|F| ≤ 16‖f‖_{L²(D)}` on `D²` (because
  `|z₁−z₂|² < 4(1 − |(z₁+z₂)/2|²)`), `F ≢ 0`, `F` vanishes on `E`, and `F(z, z) ≡ 0`.
- **Status:** M12 G1, G2; rv5 m1, N-rv5-2; README §3.9. **Disagreement:** M12 G1 and README §3.9 call the claim
  "false taken literally"; rv5 m1 calls this overstated. Both are right about different statements: the universal
  claim of l. 189–203 is false for some sequences (M12's counterexample), the existence claim of l. 185–187 is true
  (rv5's sequence), and the printed argument is correct only with "zero set" (both). The criterion (both directions),
  the Jensen bound and the `2^{4k/3}` example were re-checked while compiling. rv5 types the item G; it is typed E
  here because the universal claim of l. 189–203 is false as printed for some sequences.
- **Lean:** `finiteArea_example` (`E` is not the zero set of a bounded holomorphic function; `a_i` distinct; the
  hypothesis `Σ(1−|a_i|)^{3/2} < ∞` is not needed), `finiteArea_core` (a bounded `f` vanishing at the points
  `(a_i, a_i)` vanishes on the diagonal), `finiteArea_vanishing` (the counterexample `F`), `summable_blaschke`,
  `summable_one_sub_norm_of_injective`. The criterion of rv5 is not formalized.
- **TeX:**
  - l. 187: `which vanishes on $E$.` → `whose zero set is $E$.`
  - l. 189: `Let $a_i$ be a sequence in $D$ such that` → `Let $a_i$ be a sequence of distinct points in $D$ such that`
  - l. 201: `such that $f$ vanished` → `whose zero set is`
  - l. 202: `on $E$, then` → `$E$, then`

### N-04 (G) — p. 329: the area of `E`
- **Printed** (l. 195–200, p. 329): "Consider `$E= {\dcup_{i=1}^\infty} E_i$` with
  `$E_i=\{(z_1,z_2)\in D^2\; \mbox{s.t.}\quad z_1+z_2=2a_i\}$`. Then the area of `$E$` is comparable to
  `$\sum_{i=1}^\infty (1-|a_i|)^{3/2}\,.$`"
- **Correct:** no proof is given. The lines `E_i` are parallel, so `area(E) = Σ area(E_i)`, and `z ↦ (z, 2a_i − z)`
  maps the lens `D ∩ D(2a_i, 1)` onto `E_i` with area factor 2, so `area(E_i) = 2|D ∩ D(2a_i, 1)|`. With
  `ε = 1 − |a_i| ≤ 1` the lens contains a rectangle of area `√3 ε^{3/2}` and lies in one of area `8ε^{3/2}`, so
  `2√3 ≤ area(E_i)/(1−|a_i|)^{3/2} ≤ 16`; asymptotically `area(E_i) ≈ (16√2/3)(1−|a_i|)^{3/2}`.
- **Status:** M12 G3; rv5 (lens bounds checked).
- **Lean:** `volume_ball_inter_ball_le`, `le_volume_ball_inter_ball`, `summable_volume_ball_inter_ball` (planar lens;
  D-09).
- **TeX:** none.

### N-05 (S) — p. 329: the infinite-area example
- **Printed** (l. 212–231, p. 329): "Nevertheless there are zero sets `$E$` of infinite area which satisfy the
  hypothesis of theorem 1, they are even Rudin varieties … `$f(z) = (z, \frac12 g(z))$` where `$g$` is any inner
  function of the disc different from a finite Blaschke product. As `$\|f_2(z)\|\leq \dfrac 12$` the analytic disc is
  far from the distinguished boundary. … see for instance theorem 6.6 of [Ga] … Therefore it has infinite area."
- **Remark:** the variety is the zero set, with multiplicity 1, of the bounded function `h(z) = z₂ − g(z₁)/2`
  (`∂h/∂z₂ = 1`), so it is the divisor of a bounded holomorphic function without Theorem 1; the example only shows
  that the hypothesis of Theorem 1 does not imply finite area. "`‖f₂(z)‖ ≤ ½`" means `|f₂(z)| ≤ ½`. The area statement
  is Wirtinger's formula (the area of a complex curve is the sum of the areas of its projections, with
  multiplicity). The theorem number in [Ga] was not checked.
- **Simplification (S):** Frostman's theorem is not needed for the infinite area. If `∫_D|g′|² < ∞`, Parseval's identity for
  `g ∘ φ_z` gives `|g| → 1` uniformly at the circle, so `g` is a finite Blaschke product (M12, addition B).
- **Status:** M12 G6; SD §4.
- **Lean:** `infiniteArea_example`, `exists_innerFunction_not_finiteBlaschke` (D-09).
- **TeX:** none.

### N-06 (G) — p. 329: Proposition 2, "`X ∩ ϑ(Tⁿ) = Y ∩ ϑ(Tⁿ)`"
- **Printed** (l. 244–251, pp. 329–330): "Let `$X$` be a divisor in `$D^{n}$`. If there exists a divisor `$Y$`
  associated to a function `$h\in H^{\infty}(D^{n})$` and a neighbourhood of `$\Bbb{T}^{n}$`,
  `$\vartheta(\Bbb{T}^{n})$` such that `$X\cap \vartheta(\Bbb{T}^{n})=Y\cap \vartheta(\Bbb{T}^{n})$` then `$X$` is
  the divisor associated to some bounded holomorphic function in `$D^{n}$`."
- **Correct:** the equality must be one of divisors on the open set `ϑ(Tⁿ)` (supports and multiplicities). The proof
  uses `X′ = Y′` with multiplicities (`Z(f) = X″ + Y′ = X`, l. 1154–1161). With equal supports only, the components of
  `X′` and `Y′` match with possibly different multiplicities, and `Z(f₂h/h₂) = X` fails.
- **Status:** M11 G4; rv5 (confirmed).
- **Lean:** `proposition2` (hypothesis `SameDivisorOn F h` on `U ∩ Dⁿ`: equality of divisors, with multiplicities; D-07).
- **TeX:** l. 250: `then $X$ is the divisor associated to some bounded holomorphic function` → `(as divisors on
  $\vartheta(\Bbb{T}^{n})$, i.e. with multiplicities) then $X$ is the divisor associated to some bounded holomorphic
  function`

### N-07 (G) — p. 330: Theorem 3, "`X|Δ_r = Y|Δ_r`"
- **Printed** (l. 255–263, p. 330): "Suppose that there exists a function `$h\in H^{\infty}(D^{2})$` and an `$r<1$`
  such that, if `$Y$` is the divisor associated to `$h$` then `$X_{|\Delta_{r}}=Y_{|\Delta_{r}}$`, where
  `$\Delta_r=\{(z_{1},z_{2})\in D^{2}/\ r<|z_{1}|=|z_{2}|<1\}$`. Then `$X$` is contained in a divisor associated to a
  bounded holomorphic function."
- **Correct:** `Δ_r` is a real hypersurface, so the restriction of a divisor to it is not standard. Possible readings:
  (i) `Supp X ∩ Δ_r = Supp Y ∩ Δ_r`; (ii) (i) and equal multiplicities at the points of `Δ_r`; (iii) equality on a
  neighbourhood of `Δ_r`. With (i) the proof gives `Supp X ⊂ Z(f)` only. "`X ⊂ Z(f)`" with multiplicities needs (ii):
  `m_k` must not exceed the multiplicity of `A_k = Y_k` in `Y`, and since `Δ_r` is not compact, infinitely many
  components may meet it, so a power `h^p` cannot repair the multiplicities. (iii) is more than needed; Amar's example
  satisfies it (N-12).
- **Status:** M11 G5; rv5 (confirmed). That reading (i) still gives the set-level conclusion was added while
  compiling.
- **Lean:** `theorem3` (hypothesis (ii): `vanishingOrder F z = vanishingOrder h z` at the points `z` of `Δ_r`), `theorem3_of_le`.
  The formal proof confirms that (ii) is enough (D-07).
- **TeX:** l. 261: `=|z_{2}|<1\}$. Then` → `=|z_{2}|<1\}$ (i.e. $\Supp X\cap\Delta_r=\Supp Y\cap\Delta_r$, with the same
  multiplicities at the points of $\Delta_r$). Then`

### N-08 (G) — p. 330: Remark 1 after Theorem 3 is not covered by the proof for `α > 0`
- **Printed** (l. 267–269, p. 330): "The same result remains true if we substitue
  `$\Delta=\{(z_1,z_2)\in D^2/|z_1|=|z_2|\}$` by `$\{(z_{1},z_{2})\in D^{2}/|z_{1}|+(\alpha-1)|z_{2}|=\alpha\}$`,
  `$\alpha\in [0,1)$`."
- **Correct:** no proof is given. Write `S_α = {|z₁| = α + (1−α)|z₂|}` (it passes through `(1,1)`; `S₀ = Δ`). The use
  of Theorem 1 adapts (`η₁ = α + (1−α)η₂`), but the "curve, not a point" step (l. 1170–1172; N-48) fails for
  `α ∈ (0,1)`:
  - With `ρ = |z₁| − (1−α)|z₂| − α`, on the complex tangent space (`|v₁| = (1−α)|v₂|`) the Levi form of `ρ` is
    `(1−α)|v₂|²/4 · ((1−α)/|z₁| − 1/|z₂|) < 0` on `S_α`, because `|z₁| = α + (1−α)|z₂| > (1−α)|z₂|`. So `{ρ > 0}` is
    strictly pseudoconvex along `S_α`, while `{ρ < 0}` is not pseudoconvex (its logarithmic image
    `{x < log(α + (1−α)e^y)}` is not convex).
  - A complex curve can lie in `{ρ ≤ 0}` and touch `S_α` at a single point (a suitably bent complex tangent line).
    The harmonic function of N-48 has no analogue: on a curve, `log|z₁| − log(α + (1−α)|z₂|)` is only
    superharmonic, which forbids a touching point from the side `{ρ ≥ 0}` but not from `{ρ ≤ 0}`.

  This is a gap in the argument, not a counterexample to the Remark. For `α = 0` (`Δ`, Levi-flat) the argument of
  N-48 applies.
- **Status:** M11 G10; rv5 (confirmed: `y ↦ log(α + (1−α)e^y)` is strictly convex for `α ∈ (0,1)`). The Levi-form
  computation was re-checked while compiling.
- **Lean:** none (not formalized).
- **TeX:** l. 269: `$\alpha\in [0,1)$.` → `$\alpha\in [0,1)$.\footnote{For $\alpha>0$ the side
  $\{|z_1|+(\alpha-1)|z_2|<\alpha\}$ of this hypersurface is not pseudoconvex, and the argument in the proof of
  theorem \ref{Alex2} showing that a component of $X'$ meets $\Delta$ along a curve does not apply; this case needs
  another argument.}`

### N-09 (T) — p. 330: "zeros `a_n`"
- **Printed** (l. 273–276, p. 330): "Let `$f\in L^2(D)\cap H(D)$`, with zeros `$a_n$` that do not satisfy the Blaschke
  condition, i.e. `$\sum_{i=1}^\infty (1-|a_i|)=\infty.$`" Later "`$\xi^2=a_i$`" (l. 284).
- **Correct:** `a_i` throughout.
- **Status:** SD-H3; M12 T1; rv5 (confirmed).
- **Lean:** none.
- **TeX:** l. 273: `with zeros $a_n$ that` → `with zeros $a_i$ that`

### N-10 (G) — p. 330: Amar's example, "`V = Z(h)`" and multiplicities
- **Printed** (l. 278–284, p. 330): "Consider `$V=Z(g)$`, where `$Z(g)$` denotes the zero set of `$g$`. Suppose that
  there is a bounded holomorphic function `$h$` such that `$V=Z(h)$`. Then `$H(\xi)=h(\xi^2,\xi)$` is an holomorphic
  bounded function in the disc, but its zeros do not satisfy the Blaschke condition
  (`$H(\xi)=0\Longleftrightarrow \xi^2=a_i$`)". Later (l. 295) "`$Z(k)=V\cup 2\{z_2^2=z_1\}$`".
- **Correct:** two readings make the argument work.
  - Divisors: the `a_i` are the zeros of `f` counted with multiplicity and `Z` denotes the divisor, as in
    `Z(k) = V ∪ 2{z₂² = z₁}` (l. 295) and in §3. Then `div h = div g` gives `ord_{±√a} H ≥ ord_a f`, and `H` violates
    the Blaschke condition.
  - Sets: if `Z` is the zero set, the `a_i` must be the distinct zeros of `f` (otherwise `Σ(1−|a_i|) = ∞` may hold
    only because of repetitions).

  In both cases both square roots `±√a_i` are zeros of `H`; one of them suffices, since `1 − |√a| ≥ (1 − |a|)/2`.
  `f ≢ 0` is implicit.
- **Status:** M12 G8, D1; rv5 (confirmed). The divisor reading of `Z` (consistent with l. 295 and §3) was added
  while compiling.
- **Lean:** `amar_not_divisor` (divisor level), `amar_not_zeroSet` (set level: distinct zeros, `f ≢ 0`),
  `amar_zeroSet`, `amar_divisorLE`; `amar_example` (without hypotheses).
- **TeX:** l. 279: `where $Z(g)$ denotes the zero set of $g$.` → `where $Z(g)$ denotes the zero set of $g$, with
  multiplicities.`

### N-11 (G, clarification) — p. 330: the Bergman estimate
- **Printed** (l. 288–291, p. 330): "As `$|f(z)|\leq 4\|f\|_{L^2(D)}(1-|z|^2)^{-1}$`, see for instance theorem 7.2.5
  of [Ru2]. Then `$|k(z_1,z_2)|\leq 4\|f\|_{L^2(D)}|z_2^2-z_1|^2 \left(1-\left |\frac{z_1+z_2^2}{2}\right|^2\right)^{-1}\leq 16\|f\|_{L^2(D)}$`."
- **Correct:** both inequalities are right. The first follows from the area sub-mean-value property:
  `|f(z)| ≤ ‖f‖_{L²}/(√π (1−|z|)) ≤ (2/√π)‖f‖_{L²}(1−|z|²)^{−1}`, so the constant `4` is valid (not sharp), for
  Lebesgue measure and for normalized area measure. The second uses `|z₂² − z₁|² ≤ 4(1 − |(z₁+z₂²)/2|²)` (parallelogram
  law). The theorem number in [Ru2] was not checked.
- **Status:** M12 G5; SD §3.6, §4; rv5 (`bergman_estimate`, `amar_norm_le` checked).
- **Lean:** `bergman_estimate`, `amar_norm_le`, `amar_isBoundedHolomorphicOn`.
- **TeX:** none.

### N-12 (E) — p. 330: "it intersects `Δ` in the same set as `Z(k)`"
- **Printed** (l. 295–297, p. 330): "So `$V$` is contained in the zero set of `$k$`. Note that it intersects `$\Delta$`
  in the same set as `$Z(k)$`. In fact it coincides with `$Z(k)$` outside `$\{z_2^2=z_1\}$`."
- **Correct:** `{z₂² = z₁} ∩ Δ ∩ D² = {(0,0)}` (`|z₂|² = |z₂| < 1` forces `z₂ = 0`), so `V ∩ Δ = Z(k) ∩ Δ` iff
  `f(0) = 0`. For `Δ_r` with `0 ≤ r < 1`, which is what Theorem 3 needs, the origin is excluded, and `V` and `Z(k)`
  coincide as divisors on a neighbourhood of `Δ_r`; so the example satisfies the hypothesis of Theorem 3 in every
  reading of N-07.
- **Why:** if `f(0) ≠ 0`, then `(0,0) ∈ Z(k) ∩ Δ` (`k(0,0) = f(0)·0²`) but `(0,0) ∉ V`.
- **Status:** M12 G7; rv5 (confirmed).
- **Lean:** `amar_Delta_subset`, `amar_sameDivisorOn`.
- **TeX:** l. 296: `it intersects $\Delta$ in the same set` → `it intersects $\Delta_r$, $0\leq r<1$, in the same set`

## 2. Proof of Theorem 1: Lemmas 1 and 2, Theorem 1′ (pp. 331–334)

### N-13 (E) — Lemma 1, p. 331: "`M > 0, N > 0`"
- **Printed** (l. 310–312, p. 331): "Under the hypothesis of theorem 1, there exist two constants `$M> 0, N>0$` such
  that for all `$t\in [0,1)$`, there is a neighbourhood …"
- **Correct:** `M ≥ 0, N ≥ 0` (they are numbers of zeros).
- **Why:** `h ≡ 1` gives `M = N = 0`. For `h = z₁ − ½` the tori avoid `Z(h)` only if `η₁ > ½` on `[0,1)`, and then
  `M = 1`, `N = 0`. If `η₁(t) = 0` for some `t`, then `M = 0`. Harmless: Theorem 1′ only needs an upper bound.
- **Status:** M05 L1-E1; M10 §5 (E); rv3 (confirmed); rv4 §5 (confirmed); rv6 §4. **Disagreement:** M00 §5 lists it
  as a typo (T); the counterexamples show that the statement is false as printed, hence E.
- **Lean:** `lemma1` (`M N : ℕ`).
- **TeX:** l. 312: `$M> 0, N>0$` → `$M\geq 0, N\geq 0$`

### N-14 (E, constants) — Lemma 1, p. 331: the normalization of the slice masses
- **Printed** (l. 323–330, p. 331): "there is an holomorphic function `$h$`, such that defines `$E$`, i.e.
  `$i\partial\ov\partial\log |h| =\theta$`. Let `$n_1(z_1,t)$` be the number of zeros of `$h$` in the disc
  `$\{\xi_1=z_1,\; |\xi_2|<\eta_2(t)\}$`. By the argument principle
  `$n_1(z_1,t) = \frac 1{2\pi i}\int_{|\xi_2|=\eta_2(t)} \frac{h_{z_2}(z_1,\xi_2)}{h(z_1,\xi_2)}\,d\xi_2 = \int_{|\xi_2|<\eta_2(t)} \theta_{22}(z_1,\xi_2)$`",
  and likewise for `n₂` (l. 336–338).
- **Correct:** with `θ = i∂∂̄ log|h|`, `θ₂₂ = ∂₂∂̄₂ log|h| = ¼Δ₂ log|h| = (π/2) Σ_b ord_b δ_b` (with respect to Lebesgue
  measure `dλ`), and `i dξ₂ ∧ dξ̄₂ = 2dλ`. So `n₁ = (1/π)∫ iθ₂₂ dξ₂ ∧ dξ̄₂ = (2/π)∫ θ₂₂ dλ`: the bare "`∫θ₂₂`" equals
  `n₁` only if it is read as `(1/π)∫ iθ₂₂ dξ₂ ∧ dξ̄₂`. The paper never says how the bare `∫θ_jj` of Lemmas 1, 2,
  Theorem 1′ (b) and Lemma 4 (b′) is normalized. Lemma 3 writes `(1/π)∫ … iθ₁₁ dξ₁ ∧ dξ̄₁` explicitly, consistent with
  that reading. Fixing the reading once makes Lemma 1 correct; with it, (2) needs `1/2π` (N-17), and the constant on
  p. 343 becomes `log 2` (N-37). Immaterial for the results, which use only finiteness and upper bounds.
- **Status:** SD-N4; M05 L1-E2; M00 §5 (S, normalization); M07 §5 (N4); rv1 (`(i/π)∂∂̄u = (1/2π)Δu dλ`, so the zero
  counts are the masses of `(i/π)∂∂̄ log|h|`); rv2 §1.8; rv3 (confirmed).
- **Lean:** `zeroCount` (D-01: the slice masses are zero counts, so no constant enters); the argument principle is
  `zeroCount_eq_circleIntegral` (formalized, not used by the route; D-10).
- **TeX:** l. 314: `|z_2|=\eta_2(t)\}$ with` → `|z_2|=\eta_2(t)\}$ with\footnote{Here and below,
  $\int_{|\xi_1|<\rho}\theta_{11}(\xi_1,z_2)$ stands for
  $\frac1\pi\int_{|\xi_1|<\rho}i\theta_{11}(\xi_1,z_2)\,d\xi_1\wedge d\ov{\xi_1}$, and similarly for $\theta_{22}$;
  if $\theta=i\partial\ov\partial\log|h|$, it is the number of zeros of $h(\cdot,z_2)$ in $\{|\xi_1|<\rho\}$, counted
  with multiplicity.}`

### N-15 (T) — Lemma 1, p. 331: `n₂(x₂, t)`
- **Printed** (l. 333, p. 331): "Similarly if `$n_2(x_2,t)$`, `$z_2\in D$`, is the number of zeros of `$h$` in the disc
  …"
- **Correct:** `n₂(z₂, t)`, as in the next display (l. 336).
- **Status:** SD-E1; M05 L1-T1; rv3 (confirmed).
- **Lean:** none.
- **TeX:** l. 333: `$n_2(x_2,t)$` → `$n_2(z_2,t)$`

### N-16 (G) — Lemma 1, p. 331: the constancy of the counts
- **Printed** (l. 340–346, p. 331): "We choose `$\vartheta_t$` such that the support of `$\theta$` does not intersect
  it. As long as `$(z_1,z_2)\in \vartheta_t$`, both functions `$n_1(z_1,t)$` and `$n_2(z_2,t)$` are continuous in
  `$z_i$` and in `$t$` because `$h(\xi_1,\xi_2)\neq 0$` when `$(\xi_1,\xi_2)\in\vartheta_t$` for any `$t\in [0,1)$`.
  As they are integer valued functions, `$n_1(z_1,t)$` and `$n_2(z_2,t)$` are constant for
  `$(z_1,z_2)\in \tts$`, `$t\in [0,1)$`."
- **Correct:** three implicit steps.
  1. Continuity in `t`: `n₂(z₂, t)` is the zero count of `h(·, z₂)` in a disc of moving radius `η₁(t)`. It is
     locally constant in `(z₂, t)` because `h ≠ 0` near the circle `{|ξ₁| = η₁(t)} × {z₂}` (argument principle on a
     moving circle, composed with the continuous `η₁`).
  2. Constancy needs the connectedness of the parameter set `{(z, t) : z ∈ T_{η₁(t)} × T_{η₂(t)}, t ∈ [0,1)}`, the
     image of `[0,1) × ℝ²` under `(t, θ₁, θ₂) ↦ (η₁(t)e^{iθ₁}, η₂(t)e^{iθ₂}, t)`. This is not mentioned.
  3. The value on all of `ϑ_t` (the statement) needs `ϑ_t` small, and containing, with each point `z`, the circles
     through `z` that define `n₁`, `n₂`: an arbitrary neighbourhood disjoint from `Supp θ` may contain points where
     the counts are undefined or different (e.g. a tube around the torus plus a far-away ball). A "radial"
     neighbourhood `{||z_j| − η_j(t)| < δ_t}` works.

  (S) The formal proof needs no compactness: the neighbourhood is the product of the interiors of the level sets of
  the two counts. It covers the degenerate radii `η_i(t) = 0` (local constancy at radius `0`).
- **Status:** SD-H6; M05 L1-G1, L1-S1, L1-D1, L1-D2; M03 §5 (G (H6)); rv3 (all three parts confirmed).
- **Lean:** `eventually_zeroCount_eq` (local constancy, through Jensen's formula), `eventually_zeroCount_fst_eq`,
  `zeroCount_fst_eq_of_mem_torus`, `lemma1`. The formal neighbourhood need not avoid `Z(h)`: the paper uses this only
  in Lemma 2, and the formal `lemma2` assumes the hypotheses of Theorem 1 (D-05).
- **TeX:**
  - l. 340: `We choose $\vartheta_t$ such that the support of $\theta$ does not` → `We choose
    $\vartheta_t=\{(z_1,z_2)\,/\;||z_j|-\eta_j(t)|<\delta_t,\ j=1,2\}$, with $\delta_t>0$ so small that the support of
    $\theta$ does not`
  - l. 345: `As they are integer valued functions,` → `As they are integer valued functions and the set
    $\{(z,t)\,/\;z\in\tts,\ t\in[0,1)\}$ is connected,`

### N-17 (E, constants) — Lemma 2, p. 332: Jensen's formula (2)
- **Printed** (l. 384–389, p. 332): "if `$u$` is an holomorphic function in `$D$`, for any `$0<r_0<r<1$`,
  `$\int_{\bbb{T}_r}\log|u|\, d\sigma-\int_{\bbb{T}_{r_0}}\log|u|\, d\sigma= \int_{r_0}^{r}\frac{dt}{t}\left(\int_{D_t}\Delta(\log|u|)\right)$`."
- **Correct:** with `dσ` the normalized Haar measure (as on p. 343) and `Δ` the usual Laplacian (`Δ log|z| = 2πδ₀`),
  the right side needs the factor `1/2π`: Jensen's formula is `∫_{T_r} − ∫_{T_{r₀}} = ∫_{r₀}^r n(t) dt/t` with
  `n(t) = (1/2π)∫_{D_t} Δ log|u|`. With this factor and the convention of N-14,
  `(1/2π)∫_{D_s} Δ₂ log|f| = ∫_{D_s} θ₂₂`, so the formulas for `B` and `A` (l. 423–425, 441–443) and (4)–(6) are right
  as printed. Immaterial.
- **Status:** SD-N5; M06 L2-E2; M03 §5 (N5); rv3 (confirmed).
- **Lean:** `circleAverage_log_norm_sub`, `circleAverage_log_norm_sub_of_nonneg` (Jensen on annuli with zero counts:
  no constant).
- **TeX:** l. 388: `\int_{r_0}^{r}\frac{dt}{t}` → `\frac1{2\pi}\int_{r_0}^{r}\frac{dt}{t}`

### N-18 (G) — Lemma 2, p. 332: the choice of `t₀` and `t`
- **Printed** (l. 390–391, p. 332): "Now, we fix `$t_0$`, and take `$t$` big enough, such that `$0<t_0<t<1$` and
  `$\eta_j(t)>\eta_j(t_0)$`, `$j=1,2$`." (6) ends with "`$\leq M\log\frac 1{\eta_1(t_0)}+N\log\frac 1{\eta_2(t_0)}$`"
  (l. 468, p. 333).
- **Correct:**
  - (G) `t₀` must be chosen with `η_j > 0` on `[t₀, 1)`: Theorem 1 allows `η_j(t) = 0`, and then `log(1/η_j(t₀))` or
    some `∫ ds/s` in (4)–(6) is infinite. Such a `t₀` exists since `η_j → 1`. (Where `η_j(t) = 0`, the corresponding
    count is `0`, the disc being empty, and the terms are `0·∞`.)
  - (S) "`t` big enough" and "`η_j(t) > η_j(t₀)`" are not needed: (6) holds for every `t ∈ (t₀, 1)`, indeed for all
    `t, t₀ ∈ [0,1)` in either order (the `min`/`max` in `S_i` handle non-monotone `η`), and the inequality in (6)
    only uses `η_j(t) < 1`.
- **Status:** M06 L2-G2, L2-S1; rv3 (confirmed; L2-D3: the formal identity reads the degenerate case through Lean's
  `0 · log 0 = 0`).
- **Lean:** `lemma2_jensen` ((6) for all `t, t₀ ∈ [0,1)`, without positivity hypotheses), `jensenDefect_eq`,
  `count_eq_zero_of_eta_fst_eq_zero`, `count_eq_zero_of_eta_snd_eq_zero`, `natCast_mul_log_div`.
- **TeX:**
  - l. 390: `Now, we fix $t_0$, and take $t$ big enough, such that $0<t_0<t<1$ and` → `Now, we fix $t_0\in(0,1)$ such
    that $\eta_j>0$ on $[t_0,1)$, $j=1,2$, and we take $t\in(t_0,1)$.`
  - l. 391: `$\eta_j(t)>\eta_j(t_0)$, $j=1,2$.` → (deleted)

### N-19 (G) — Lemma 2, p. 332: the partition
- **Printed** (l. 393–399, p. 332): "We make a partition of the parameter interval `$t_0<\cdots<t_n=t$` such that for
  any `$0\le i<n$` the set
  `$S_i=\{(z_1,z_2);\ \min(\eta_j(t_i),\eta_j(t_{i+1}))\le|z_j|\le\max(\eta_j(t_i),\eta_j(t_{i+1})),\ j=1,2\}$` does
  not intersect the suport of `$\theta$`."
- **Correct:** the existence of such a partition is asserted without proof. It holds because
  `K = ⋃_{s∈[t₀,t]} T_{η₁(s)} × T_{η₂(s)}` is compact and disjoint from `Supp θ`: for some `δ > 0`, no point `z` with
  `(|z₁|, |z₂|)` within `δ` of the curve `(η₁(s), η₂(s))`, `s ∈ [t₀, t]`, lies in `Supp θ`; and the `η_j` are
  uniformly continuous on `[t₀, t]`, so for a fine partition every `S_i` lies in that set.
- **Simplification (S):** no partition is needed. The "Jensen defect"
  `F(t) = ∫_{T_{η₁(t)}×T_{η₂(t)}} log|f| dσ − M log η₁(t) − N log η₂(t)` is locally constant on `[0,1)` (one staircase
  step across a zero-free rectangle around a single torus, and the continuity of `η` at one point), hence constant,
  since `[0,1)` is connected. This is (6).
- **Status:** M06 L2-G1; README §3.9 (no global partition); rv3 (confirmed).
- **Lean:** `eventually_jensenDefect_eq`, `jensenDefect_eq`, `exists_radial_nhds`, `torusAverage_log_norm_step`.
- **TeX:** l. 399: `$\theta$. We fix $0\le i< n$` → `$\theta$ (this is possible because
  $\bigcup_{s\in[t_0,t]}\Bbb{T}_{\eta_1(s)}\times\Bbb{T}_{\eta_2(s)}$ is a compact set disjoint from $\Supp\theta$ and
  the $\eta_j$ are uniformly continuous on $[t_0,t]$). We fix $0\le i< n$`

### N-20 (T) — Lemma 2, p. 333: `|ξ₁| = |η₁(t_i)|`
- **Printed** (l. 427–428, p. 333): "As the support of `$\theta$` does not intersect `$S_i$` then for any
  `$|\xi_1|=|\eta_1(t_i)|$` and any …"
- **Correct:** `|ξ₁| = η₁(t_i)` (`η₁ ≥ 0`; harmless).
- **Status:** SD-E9; M06 L2-T1; rv3 (confirmed).
- **Lean:** none.
- **TeX:** l. 428: `$|\xi_1|=|\eta_1(t_i)|$` → `$|\xi_1|=\eta_1(t_i)$`

### N-21 (G) — Lemma 2, p. 333: the computation of `A`
- **Printed** (l. 439–448, p. 333): "Now we estimate `$A$` applying again Jensen's formula
  `$A=\int_{\xi_2\in\bbb{T}_{\eta_2(t_{i+1})}}\left\{\int_{\eta_1(t_i)}^{\eta_1(t_{i+1})}\frac{ds}{s}\left(\int_{\xi_1\in D_s}\theta_{11}(\xi_1,\xi_2)\right)\right\}$`.
  Just like before we get `$A=M\int_{\eta_1(t_i)}^{\eta_1(t_{i+1})}\frac{ds}s$`." (5)
- **Correct:**
  - The value `M` must be taken from the hypothesis at `t_{i+1}`. For `|ξ₂| = η₂(t_{i+1})` the count
    `∫_{D_s} θ₁₁(·, ξ₂)` is constant for `s` between `η₁(t_i)` and `η₁(t_{i+1})` (`S_i` is zero-free), and equals `M`
    at `s = η₁(t_{i+1})`, because `(ξ₁, ξ₂)` with `|ξ₁| = η₁(t_{i+1})` lies on `T_{η₁(t_{i+1})} × T_{η₂(t_{i+1})}`.
    Copying the computation of `B` literally (hypothesis at `t_i`) would need the corner torus
    `T_{η₁(t_i)} × T_{η₂(t_{i+1})}` inside `ϑ_{t_i}`, which is not given. No neighbourhood version of Lemma 1 is
    needed (contrary to README §3.2).
  - `A` integrates first in `ξ₁` at fixed `ξ₂`, the reverse of the order used for `B`. This is Fubini's theorem on
    the tori `T_{η₁(t_{i+1})} × T_{η₂(t_{i+1})}` and `T_{η₁(t_i)} × T_{η₂(t_{i+1})}`, legitimate because both lie in
    the zero-free `S_i`, where `log|f|` is continuous.
- **Status:** M06 L2-G3; rv3 (confirmed; L2-G5 added the Fubini step; MINOR-2 on README §3.2).
- **Lean:** `torusAverage_log_norm_sub_fst` (takes the count at the target radius),
  `torusAverage_swap_of_continuous_param`.
- **TeX:** l. 445: `Just like before we get` → `Just like before, using now the hypothesis of the lemma on
  $\Bbb{T}_{\eta_1(t_{i+1})}\times\Bbb{T}_{\eta_2(t_{i+1})}$ (and Fubini's theorem on the tori contained in $S_i$,
  where $\log|f|$ is continuous), we get`

### N-22 (G) — Lemma 2, p. 333: "by the subharmonicity"
- **Printed** (l. 471–475, p. 333): "Define `$\eta(t)$` to be `$\eta(t)=\min\big(\eta_1(t),\eta_2(t)\big)$`. Then, by
  the subharmonicity and using (6) we obtain
  `$\int_{\bbb{T}_{\eta(t)}\times \bbb{T}_{\eta(t)}}\log |f|\leq \int_{\bbb{T}_{\eta_1(t)}\times \bbb{T}_{\eta_2(t)}}\log |f|\leq\cdots$`"
- **Correct:** the first inequality is the monotonicity of torus means of `log|f|` in each radius: Fubini (`log|f|` is
  integrable on every torus, also on tori meeting `Supp θ`, being plurisubharmonic and `≢ −∞`) and the sub-mean-value
  property in one variable. The claim to be proved is a bound for `sup_{r<1} ∫_{T_r×T_r} log|f| dσ` (l. 382), while
  the display bounds only `r = η(t)`; since `η(t) → 1` and the means are nondecreasing in `r`, every `r < 1` is covered.
- **Status:** M06 L2-G4; M00 §5 (G, subharmonicity; pitfall `log 0 = 0`); rv3 (confirmed; MINOR-3: where Lean's
  inner mean is not integrable the formal bound is vacuous but harmless).
- **Lean:** `torusAverage_log_norm_le` (monotonicity; `integrableOn_log_norm_torusParam` handles tori through zeros
  of `h`), `exists_le_eta`, `lemma2` (second conclusion; with Lean's conventions its constant is also `≥ 0` and
  `≥ log|h(0)|`).
- **TeX:** l. 472: `Then, by the subharmonicity and using (\ref{C}) we obtain` → `As $\eta(t)\to 1$ and, by the
  subharmonicity, the means of $\log|f|$ over $\bbb{T}_{r_1}\times\bbb{T}_{r_2}$ are nondecreasing in $r_1$ and in
  $r_2$, it suffices to bound them for $r_1=r_2=\eta(t)$. Using (\ref{C}) we obtain`

### N-23 (E) — Lemma 2, p. 333: the last display
- **Printed** (l. 474–478, p. 333):
  "`$\int_{\bbb{T}_{\eta(t)}\times \bbb{T}_{\eta(t)}}\log |f|\leq \int_{\bbb{T}_{\eta_1(t)}\times \bbb{T}_{\eta_2(t)}}\log |f|\leq C(\eta_1(t_0),\eta_2(t_0))\left(M+N+ \int_{\bbb{T}_{\eta_1(t_0)}\times\bbb{T}_{\eta_2(t_0)}}\log|f|\right) \leq C<+\infty.$`"
- **Correct:** (6) gives the additive bound
  `∫_{T_{η₁(t)}×T_{η₂(t)}} log|f| ≤ M log(1/η₁(t₀)) + N log(1/η₂(t₀)) + ∫_{T_{η₁(t₀)}×T_{η₂(t₀)}} log|f|`.
- **Why:** the multiplicative form, with a constant depending only on `η(t₀)`, is false. Take `f = c z₁` with
  `η₁ > 0` and `η₁(t₀) = 1/10` (so `M = 1`, `N = 0`). Letting `c → 0` and `c → ∞` forces `C = 1`, and then the
  inequality reads `log η₁(t) ≤ 1 + log(1/10)`, false as soon as `η₁(t) > e/10`. Harmless: only finiteness is used.
- **Also (S):** with the defect `F` of N-19 the bound needs no `t₀` with positive radii:
  `∫_{T_{η₁(t)}×T_{η₂(t)}} log|f| = F(0) + M log η₁(t) + N log η₂(t) ≤ F(0)`.
- **Status:** SD-N7; M06 L2-E1, L2-S2; rv3 (confirmed). The counterexample was added while compiling.
- **Lean:** `lemma2` (constant `F(0)`), `jensenDefect_eq`.
- **TeX:**
  - l. 476: `C(\eta_1(t_0),\eta_2(t_0))\left(M+N+` → `M\log\frac 1{\eta_1(t_0)}+N\log\frac 1{\eta_2(t_0)}+`
  - l. 477: `\log|f|\right)` → `\log|f|`

### N-24 (G) — p. 334: Theorem 1 as a special case of Theorem 1′
- **Printed** (l. 482–483, p. 334): "Using lemma 1 and 2, theorem 1 is a special case of the following theorem."
- **Correct:** choose `t_n → 1` and `r^i_n = η_i(t_n)`, so that `r^i_n → 1`. (a) holds because `Supp E`, hence
  `Supp θ₁₂`, misses the tori; (b) holds with the constant `M + N` of Lemma 1, on `ϑ_n = ϑ_{t_n}`; (c) is Lemma 2. The
  negative solution `u` of Theorem 1′ gives `f` with `|f| ≤ 1`.
- **Status:** M10 §5 (G); rv4 §3, §5 (confirmed).
- **Lean:** `theorem1` (from `lemma1`, the first conclusion of `lemma2` and `theorem1'`; D-05), `exists_seq_radii`
  (it picks `η_i(t_n) > 0`, which `theorem1'` no longer requires, D-06).
- **TeX:** l. 483: `case of the following theorem.` → `case of the following theorem (take $r_n^i=\eta_i(t_n)$, with
  $t_n\to 1$).`

## 2.1. Lemma 3: explicit boundary values (pp. 334–341)

### N-25 (T) — Lemma 3, p. 334: the statement
- **Printed** (l. 532–539, p. 334):
  "`$\widetilde M(\theta)(z_1,z_2) = -\frac 1{2\pi^2}\,\mbox{\rm Re}\;\left\{i\int_{\xi\in\Delta} d(\log(1-\xi_1\ov{z_1}) \log(1-\ov{\xi_2}z_2)\theta(\xi_1,\xi_2))\right\} + \frac 1\pi\left\{\int_{|\xi_1|\leq 1}\log |1-\xi_1\ov{z_1}|i \theta_{11}(\xi_1,z_2)\,d\xi_1\wedge d\ov{\xi_1}+ \int_{|\xi_2|\leq 1}\log |1-\ov{\xi_2}z_2| i\theta_{22}(z_1,\xi_2)\,d\xi_2\wedge d\ov{\xi_2}\right\}$`"
- **Correct:** "`∧ θ(ξ₁, ξ₂)`", as in (22) and (23) (l. 888, 911, 997), and `|ξ_j| < 1`, as in (22) and (23) (l. 890, 894,
  912, 915, 992, 994). The domains are immaterial for coefficients in `C^∞(D̄²)` (circles have measure 0).
- **Status:** SD-E13, SD-H1; M07 §5 (E13, H1; confirmed on the render).
- **Lean:** `lemma3` (divisor form; the zeros of the slices lie in `|a| ≤ s < 1`, D-03). `lemma3_current` (over `|ζ| < 1`).
- **TeX:**
  - l. 535: `\log(1-\ov{\xi_2}z_2)\theta(\xi_1,\xi_2))` → `\log(1-\ov{\xi_2}z_2)\wedge\theta(\xi_1,\xi_2))`
  - l. 536: `\int_{|\xi_1|\leq 1}` → `\int_{|\xi_1|< 1}`
  - l. 538: `\int_{|\xi_2|\leq 1}` → `\int_{|\xi_2|< 1}`

### N-26 (G) — Lemma 3, pp. 335–341: steps of the printed proof asserted without proof
- **Printed:** (l. 551–553, p. 335) "the integral kernel which solves (1) with minimal `$L^2(\Bbb{T}^2)$` norm can be
  obtained formally from the Andersson kernel letting `$\alpha_1\to -1$` and `$\alpha_2\to -1$`"; (l. 693, p. 337)
  "Then `$M(\theta)\in C^\infty(\ov{D^2})$`"; Stokes' formula on `{|ξ₂| < |ξ₁|}` (l. 770–791, p. 339); (l. 746–749,
  p. 338) "as `$\theta$` is `$C^\infty (\ov{D^2})$`, then the integral as a function of `$z_1, z_2$` is `$C^\infty$` up
  to the boundary".
- **Correct:** four steps are asserted without proof; none affects the results or the divisor form.
  1. The limit `α_j → −1` of Andersson's kernels is formal (the paper says so). The decomposition (10)–(11) itself
     is checked directly from (7)–(9) (l. 616–621; SD §3.6).
  2. `M(θ) ∈ C^∞(D̄²)` is true (`Π` preserves `C^∞(T²)`, and the pluriharmonic extension is smooth up to the
     boundary), but it does not follow from the kernels `m₀`, `m₁`, `m₂`, which are singular.
  3. Stokes' formula is applied on `{|ξ₂| < |ξ₁|}`, whose boundary part `Δ` is a cone, singular at `0`, with a kernel
     singular at `ξ₁ = z₁`; only the latter singularity is excised, and the passage to `T²` is by "`C^∞` up to the
     boundary".
  4. The existence of a solution `u ∈ C^∞(D̄²)` of (1), needed to define `M(θ)` by (7), is used tacitly.
  5. (Found by the audit of the corrected version, numerically; not referee-checked.) With the orientation
     conventions of the paper, the Cauchy–Green formula (14) (l. 653–655) gives the opposite sign. No stated result is
     affected: the boundary formula on `T²` was checked independently (and its divisor form is proved in Lean). Not
     changed in the corrected version, since the kernel `m₀` would have to be re-derived.
- **Status:** M07 §5 (G 1, 2, 3, 5); rv2 §1.8 (the divisor form re-derived independently).
- **Lean:** `lemma3_current`, by a proof in which these steps do not occur (M16 §2: a potential smooth up to the boundary is
  constructed, which repairs step 4); the divisor form `lemma3` by a third route (D-03, N-31).
- **TeX:** none (the paper itself says "formally"; a repair would be a rewrite).

### N-27 (T) — p. 336: `I₁K₁(∂̄₂u)`
- **Printed** (l. 604–606, p. 336):
  "`$K(\ov\partial u) = u-Su = (I_1I_2-S_1S_2)u = I_1(I_2-S_2) u + (I_1-S_1) S_2 u= I_1K_1(\ov{\partial_2}u) + K_1S_2(\ov{\partial_1} u)$`"
- **Correct:** `I₁K₂(∂̄₂u)`: the term comes from `I₁(I₂ − S₂)u`, and `K₂∂̄₂u = u − S₂u` in the second variable.
- **Status:** SD-E2; M07 §5 (E2); re-rendered at 400 dpi while compiling.
- **Lean:** none.
- **TeX:** l. 605: `I_1K_1(\ov{\partial_2}u)` → `I_1K_2(\ov{\partial_2}u)`

### N-28 (T) — p. 339, (18): `dξ₂ dξ̄₂`
- **Printed** (l. 814–816, p. 339): "`$+ 2\pi i\int_{\axd< |z_1|} \log(1-\ov{\xi_2}z_2) i\theta_{22}(z_1,\xi_2) d\xi_2 d\ov{\xi_2}$`"
- **Correct:** `dξ₂ ∧ dξ̄₂`, as in the line before (l. 800–801) and in (20).
- **Status:** SD-E8; M07 §5 (E8).
- **Lean:** none.
- **TeX:** l. 816: `d\ov{\xi_2} - \nonumber` → `\wedge d\ov{\xi_2} - \nonumber`

### N-29 (T) — p. 340, (21): `dξ₁ ∧ dξ₁`
- **Printed** (l. 876–877, p. 340):
  "`$+2\pi i\int_{\axu< 1}\log(1-\xi_1\ov{z_1}) i \theta_{11}(\xi_1,z_2) d\xi_1\wedge d\xi_1$`"
- **Correct:** `dξ₁ ∧ dξ̄₁`; as written the form is `0`. Compare (20) and (22).
- **Status:** SD-E3; M07 §5 (E3, confirmed on the render).
- **Lean:** none.
- **TeX:** l. 877: `d\xi_1\wedge d\xi_1-` → `d\xi_1\wedge d\ov{\xi_1}-`

### N-30 (E) — pp. 339–342: the orientation of `Δ`
- **Printed:** the `Δ`-terms of (20) and (21) come from Stokes' formula on `{|ξ₂| < |ξ₁|}` (l. 770–791) and on
  `{|ξ₁| < |ξ₂|}` (l. 867–879), which induce opposite orientations on `Δ`. (22), Lemma 3 and (23) carry
  "`$-\frac 1{2\pi^2}\;\mbox{Re}\;\left\{ i \int_{\xi\in\Delta} d(\log(1-\xi_1\ov{z_1}) \log(1-\ov{\xi_2}z_2) \wedge \theta)\right\}$`"
  (l. 886–888, 533–535, 996–998). The orientation of `Δ` is never specified.
- **Correct:** the sign depends on that orientation. As printed, (18)–(21) hold with `Δ` oriented as the boundary of `{|ξ₂| < |ξ₁|}`
  (in (21) too: the two changes of sign cancel). On `T²`, `dξ₁/(z₁−ξ₁) = −d log(1−ξ₁z̄₁)` and `dξ̄₂/(z̄₂−ξ̄₂) = −d log(1−ξ̄₂z₂)`, so
  the sum of the `Δ`-terms of (20) and (21) is `−∫_Δ d(log·log∧θ)`. This minus sign is lost in (22): with the orientation of (18)–(21) the
  coefficient in (22), Lemma 3 and (23) is `+1/2π²`. The printed `−1/2π²` is right for the opposite orientation. Checked by hand and
  numerically (rv9). Immaterial: the paper only uses that the `Δ`-term is `∫_Δ d(·)` of a form, and shows that it vanishes (N-34); at the
  divisor level it vanishes because `θ_H = 0` near `T²` (D-03).
- **Status:** SD-S1 (flagged, low–medium confidence); M07 §5 (G4, S1); M08 §5 (S1); rv9 (confirmed).
- **Lean:** `lemma3_current` (2026-12-26) settles the sign: the boundary values are those with
  `+(1/2π²) Re ∫_{T²} log(1−ξ̄₁z₁) log(1−ξ₂z̄₂) (a − ā) dφ₁dφ₂`, `a = ξ₁ξ̄₂θ₁₂`. By Stokes' formula (by hand, M16 §2.4) this is
  `+(1/2π²) Re{i∫_Δ d(…)}` for `Δ` oriented as the boundary of `{|ξ₂| < |ξ₁|}`, the orientation of Stokes' formula in (18)–(21): for it the
  printed sign is wrong; it is right for the opposite orientation. It confirms the computation in SD.
- **TeX:** l. 767: `|\xi_1|=|\xi_2|\}$. Also, we will` → `|\xi_1|=|\xi_2|\}$.\footnote{The sign of the integrals
  over $\Delta$ depends on the orientation of $\Delta$. In lemma~\ref{Szego}, (\ref{17}) and (\ref{18}), $\Delta$ is
  oriented as the boundary of $\{|\xi_1|<|\xi_2|\}$; for the orientation as the boundary of $\{|\xi_2|<|\xi_1|\}$,
  which is the one in Stokes' formula below and in (\ref{13})--(\ref{16}), the sign of the $\Delta$-term has to be $+$. It plays no role in the
  sequel, since this term vanishes in the proof of lemma~\ref{Rudin}.} Also, we will`

### N-31 (S) — Lemmas 3 and 4 at the divisor level: a Laurent-series argument
- **Remark:** for `θ = θ_H`, `H` holomorphic on `D_R²` (`R > 1`) and zero-free on a product of annuli
  `{s < |z_i| < R}`, the whole of §2.1 and the bound `u^ε ≤ CM` of §2.2 reduce to a Laurent-series argument.
  - On the annuli `H = z₁^m z₂^n e^Φ`. With the Laurent projections `P^±_j` (Cauchy integrals over circles inside
    the annuli), `G = −P₁⁺P₂⁺Φ + conj(P₁⁻P₂⁻Φ(1/z̄₁, 1/z̄₂))` is holomorphic near `D̄²`, and on `T²` the identity
    `I − P₁⁺P₂⁺ + P₁⁻P₂⁻ = P₁⁻ + P₂⁻` gives
    `log|H| + Re G = Σ_{H(a,z₂)=0, |a|<1} log|z₁ − a| + Σ_{H(z₁,b)=0, |b|<1} log|z₂ − b|` (★),
    which is `M̃(θ_H)` on `T²` (for `|z₁| = 1`, `|1 − āz₁| = |z₁ − a|`); `Re G(0) = −∫_{T²} log|H| dσ` is forced.
  - With the nesting "variable 1 outside, variable 2 inside", the operator identity needs three one-variable Cauchy
    splittings and no Fubini; all integrals are over circles strictly inside the annuli (no `H²(T²)` theory, no
    boundary regularity).
  - Lemma 4 then follows from `|z − a| ≤ 2` and the maximum principle on the closed bidisc: `|H e^G| ≤ 2^M` on `D²`,
    i.e. `u ≤ (log 2) M`. This is the paper's bound `u^ε ≤ (log 2/π){∫ iθ₁₁ dξ₁∧dξ̄₁ + ∫ iθ₂₂ dξ₂∧dξ̄₂}`
    (l. 1018–1021) with the sharp constant `C = log 2` (normalization of N-14). The lower bound
    `|H e^G| ≥ (1 − s)^M` on `T²` also follows.

  This replaces Andersson's kernel, Stokes' formula on `Δ` and the regularization. It was checked on worked examples
  (M07 §3.2) and numerically with the Lean definitions (rv2 §2).
- **Status:** README §3.3, §3.9; M04 §5 (D, S, S); M07 §5 (D, S); M08 §5 (S); rv2 §1, §1.9, §2.
- **Lean:** `lemma3`, `lemma3Correction`, `sub_lminus₁_sub_lminus₂`, `re_lminus₁_eq_finsum`, `re_lminus₂_eq_finsum`,
  `norm_mul_exp_bounds`, `lemma4_strong`, `lemma4`.
- **TeX:** none (formalization-only; the paper treats general currents).

## 2.2. Lemma 4: a Rudin theorem with bounds (pp. 341–344)

### N-32 (T) — Lemma 4, p. 342: the mollifier
- **Printed** (l. 962–967, p. 342): "`$\chi_\varepsilon(z) = \frac 1\varepsilon\chi\left(\frac z\varepsilon\right)$`,
  `$\chi$` being a positive radial function `$C^\infty$` with integral 1 and support contained in the ball
  `$\{|z|<\frac 12\}$`."
- **Correct:** in `ℂ² = ℝ⁴`, `χ_ε(z) = ε^{−4} χ(z/ε)`, so that `∫χ_ε = 1` (as printed `∫χ_ε = ε³`, and `θ^ε → 0`).
- **Status:** SD-N3; M08 §5 (N3, confirmed).
- **Lean:** the regularization in `Currents/Lemma26Smooth.lean` (D-02).
- **TeX:** l. 963: `\frac 1\varepsilon\chi\left(\frac` → `\frac 1{\varepsilon^4}\chi\left(\frac`

### N-33 (T) — Lemma 4, pp. 342–343: cosmetic slips
- **Printed:** (l. 987–988, p. 342) "we have to worry only of the values of `$u$` at `$\Bbb{T}^2$`"; (l. 1051–1054,
  p. 343) "`$u^{\varepsilon}(z_1,z_2)=\int_{\xi\in D} G(\xi_1,z_1)\Delta_1 u^{\varepsilon}(\xi_1,z_2)+ \int_{\xi\in\bbb{T}} P(\xi_1,z_1) u^{\varepsilon}(\xi_1,z_2)$`";
  (l. 1060, p. 343) "`$\|u^{\varepsilon}\|_{L^1_{\bbb{T}^2}}$`".
- **Correct:** `u^ε`; `ξ₁ ∈ D`, `ξ₁ ∈ T`; `L¹(T²)`.
- **Status:** SD-E12, SD-E10, SD-E11; M08 §5 (E10–E12).
- **Lean:** none.
- **TeX:**
  - l. 988: `the values of $u$ at` → `the values of $u^\varepsilon$ at`
  - l. 1051: `\int_{\xi\in D} G(\xi_1,z_1)` → `\int_{\xi_1\in D} G(\xi_1,z_1)`
  - l. 1054: `\int_{\xi\in\bbb{T}} P(\xi_1,z_1)` → `\int_{\xi_1\in\bbb{T}} P(\xi_1,z_1)`
  - l. 1060: `L^1_{\bbb{T}^2}` → `L^1(\bbb{T}^2)`

### N-34 (G) — Lemma 4, pp. 342–343: the vanishing of the `Δ`-term
- **Printed** (l. 1001–1013, pp. 342–343): "Because of the support of `$\theta_{12}^\varepsilon$` the third integral in
  (23) is `$\int_{\xi\in\Delta} d(\log(1-\xi_1\ov{z_1})\log(1-\ov{\xi_2}z_2)\wedge \theta^\varepsilon) = \int_{\xi\in\Delta\setminus\{(\xi_1,\xi_2)/ |\xi_1|=|\xi_2|> r_1\}} d(\log(1-\xi_1\ov{z_1})\log(1-\ov{\xi_2}z_2) \wedge \theta^\varepsilon) = \int_{|\xi_1|=r_1,\,|\xi_2|=r_1} \log (1-\xi_1\ov{z_1})\log(1-\xi_2z_2) \wedge\theta^\varepsilon = 0$`."
- **Correct:** the second and third equalities are right. Stokes on `Δ ∩ {|ξ₁| = |ξ₂| ≤ r₁}` leaves the torus
  `|ξ₁| = |ξ₂| = r₁`; on a torus `|ξ₁| = |ξ₂| = ρ`, `dξ_j ∧ dξ̄_j` restricts to `0` (with `ξ_j = ρe^{iφ_j}`,
  `dξ_j ∧ dξ̄_j = (iξ_j dφ_j) ∧ (−iξ̄_j dφ_j) = 0`), so only `θ^ε₁₂`, `θ^ε₂₁` contribute, and they vanish where
  `|ξ₁|, |ξ₂| ≥ r₁`. The first equality is not justified by the support of `θ^ε₁₂` alone: on `Δ ∩ {ρ > r₁}` the
  3-form `dL ∧ θ^ε`, `L = log(1−ξ₁z̄₁) log(1−ξ̄₂z₂)`, involves `θ^ε₁₁` and `θ^ε₂₂` and need not vanish pointwise. It
  follows from the same Stokes argument on `Δ ∩ {r₁ < |ξ₁| = |ξ₂| < ρ′}`: both boundary tori contribute `0`, and
  `ρ′ → 1` (`L` is smooth for `ξ ∈ D²`, `z ∈ T²`, and the integrand is integrable up to `T²`) gives
  `∫_{Δ∩{ρ>r₁}} d(L ∧ θ^ε) = 0`.
- **Status:** SD-H7; M08 §5 (H7; its fix was marked as an unverified sketch). The restriction to tori and the limit
  `ρ′ → 1` were checked while compiling. Moot at the divisor level (`θ_H = 0` near `T²`, D-03).
- **Lean:** in `lemma4_current` the term is an integral over `T²`, where `θ^ε₁₂ = 0`: it vanishes at once (D-02).
- **TeX:** l. 1001: `Because of the support of $\theta_{12}^\varepsilon$ the third integral` → `By Stokes' formula on
  $\Delta\cap\{r_1<|\xi_1|=|\xi_2|<\rho\}$, $\rho\to1$, whose boundary tori contribute nothing (on a torus
  $|\xi_1|=|\xi_2|=$const only $\theta_{12}^\varepsilon$ and $\theta_{21}^\varepsilon$ contribute, and they vanish
  there because of the support of $\theta_{12}^\varepsilon$), the third integral`

### N-35 (T) — Lemma 4, p. 343: `log(1 − ξ₂z₂)`
- **Printed** (l. 1011–1013, p. 343):
  "`$=\int_{|\xi_1|=r_1,\,|\xi_2|=r_1} \log (1-\xi_1\ov{z_1})\log(1-\xi_2z_2) \wedge\theta^\varepsilon = 0$`"
- **Correct:** `log(1 − ξ̄₂z₂)`: it is the boundary term of `d(log(1−ξ₁z̄₁) log(1−ξ̄₂z₂) ∧ θ^ε)` two lines above.
- **Status:** SD-E4; M08 §5 (E4, confirmed on the render); re-rendered at 400 dpi while compiling.
- **Lean:** none.
- **TeX:** l. 1012: `\log(1-\xi_2z_2)` → `\log(1-\ov{\xi_2}z_2)`

### N-36 (T) — Lemma 4, p. 343: a missing `dξ₂`
- **Printed** (l. 1018–1021, p. 343): "`$u^\varepsilon(z_1,z_2) \leq \frac{\log 2}{\pi} \left\{ \int_{\axu< 1} i\theta_{11}^\varepsilon(\xi_1,z_2) d\xi_1\wedge d\ov{\xi_1} + \int_{\axd< 1}i\theta_{22}^\varepsilon (z_1,\xi_2) \wedge d\ov{\xi_2}\right\}$`"
- **Correct:** `iθ^ε₂₂(z₁, ξ₂) dξ₂ ∧ dξ̄₂`.
- **Status:** SD-E5; M08 §5 (E5, confirmed).
- **Lean:** none.
- **TeX:** l. 1021: `(z_1,\xi_2) \wedge d\ov{\xi_2}` → `(z_1,\xi_2) d\xi_2\wedge d\ov{\xi_2}`

### N-37 (T) — Lemma 4, p. 343: the bound `u^ε ≤ CM`
- **Printed** (l. 1023–1032, p. 343): "Thus, `$u^\varepsilon(z_1,z_2) \leq \frac{\log 2}{\pi} \left\{ \sup_{|z_2|> r_1}\int_{\axu\leq 1}\theta_{11}(\xi_1,z_2) + \sup_{|z_1|> r_1}\int_{\axd\leq 1}\theta_{11}(z_1,\xi_2)\right\}$`.
  Then for `$\varepsilon$` small enough and because of (b') `$u^\varepsilon(z_1,z_2) \leq C M$`."
- **Correct:** `θ^ε₂₂(z₁, ξ₂)` in the second term (index typo); `θ^ε` for `θ` in both terms (the passage to `θ` is the
  next sentence, "for `ε` small enough"); `|ξ_j| < 1`. The constant: the previous line has
  `(log 2/π) ∫ iθ^ε_jj dξ_j ∧ dξ̄_j`, which is `(log 2) ∫ θ^ε_jj` with the normalization of N-14, so `log 2/π` must
  become `log 2`. All of this is absorbed in "`≤ CM`".
- **Status:** SD-E6, SD-N6; M08 §5 (E6, confirmed; N6); re-rendered at 400 dpi while compiling. **Disagreement:** SD-N6
  says the change of normalization costs "a factor 2 at most"; that holds if `∫θ_jj` means `∫θ_jj dλ`
  (`i dξ ∧ dξ̄ = 2dλ`). With the reading that makes Lemma 1 correct (N-14) the factor is `π`. Either way it is
  absorbed in `C`.
- **Lean:** `lemma4_strong` (`|HE| ≤ 2^M` on `D²`; N-31). `lemma4_current` (`u ≤ C₀M`, `C₀ = 2 log 2/π`, for masses
  with Lebesgue measure: the same constant `log 2`).
- **TeX:**
  - l. 1025: `\frac{\log 2}{\pi}` → `\log 2`
  - l. 1026: `\int_{\axu\leq 1}\theta_{11}(\xi_1,z_2)` → `\int_{\axu< 1}\theta^\varepsilon_{11}(\xi_1,z_2)`
  - l. 1027: `\int_{\axd\leq 1}\theta_{11}(z_1,\xi_2)` → `\int_{\axd< 1}\theta^\varepsilon_{22}(z_1,\xi_2)`

### N-38 (G) — Lemma 4, pp. 343–344: two bounds for the regularized currents
- **Printed:** (l. 1059–1064, p. 343) "`$\int_{D\times \bbb{T}}|u^\varepsilon|\leq C_2\int_{D\times \bbb{T}} \theta_{11}^\varepsilon+C_2\|u^{\varepsilon}\|_{L^1_{\bbb{T}^2}}$` So finally, `$\|u^\varepsilon\|_{L^1(\partial D^2)}\le C_3 M$`" (24);
  (l. 1103–1105, p. 344) "Now, because of hypothesis (c') and (24) we get `$\|u^\varepsilon\|_{L^1(D^2)}\leq C(M+A)$`".
- **Correct:** two bounds for `θ^ε` are used without comment: `∫_D θ^ε₁₁(ξ₁, z₂) ≤ M` for `z₂ ∈ T` and `ε` small (from
  (b′)), and `∫_{D²} δ_{∂D²}|θ^ε| ≤ C₄A` with `C₄` universal (from (c′): `δ_{∂D²}` changes by a bounded factor on the
  support of the mollifier and under the dilation by `1 − ε`). Both are routine.
- **Status:** SD-H5 (its first and third points); M08 §5 (H5).
- **Lean:** `lemma4_current` (D-02).
- **TeX:**
  - l. 1062: `So finally,` → `So finally, since $\int_D\theta^\varepsilon_{11}(\xi_1,z_2)\le M$ for $z_2\in\Bbb{T}$
    and $\varepsilon$ small, by (b'),`
  - l. 1103: `Now, because of hypothesis (c') and (\ref{Lvora}) we get` → `Now, because of hypothesis (c') (which gives
    $\int_{D^2}\delta_{\partial D^2}|\theta^\varepsilon|\le C_4A$, $C_4$ universal) and (\ref{Lvora}) we get`

### N-39 (E) — Lemma 4, p. 344: the Laplacian of `f`
- **Printed** (l. 1081–1089, p. 344): "Consider the function
  `$f(z)=-\frac{(1-|z_1|^2)(1-|z_2|^2)}{(1-|z_2|^2)+(1-|z_1|^2)}.$` … `$\Delta f=4\frac{(1-|z_1|^2)^2+(1-|z_2|^2)^2}{((1-|z_2|^2)+(1-|z_1|^2))^2} \ge 1.$`"
- **Correct:** with `a = 1 − |z₁|²`, `b = 1 − |z₂|²`,
  `Δf = 4(a² + b²)/(a+b)² + 8(b²|z₁|² + a²|z₂|²)/(a+b)³`. So "`=`" must be "`≥`"; the conclusion `Δf ≥ 1` (indeed
  `≥ 2`) holds.
- **Why:** at `z = (½, 0)`, `a = ¾`, `b = 1`: the printed expression is `100/49`, the true value is
  `100/49 + 128/343`.
- **Status:** SD-N1 (sympy); M08 §5 (N1); recomputed with sympy while compiling (rv2 does not discuss it).
- **Lean:** none (`lemma4_current` does not use this function, D-02).
- **TeX:** l. 1088: `\Delta f=4\frac{` → `\Delta f\geq 4\frac{`

### N-40 (G) — pp. 344–345: the weak limits (end of Lemma 4 and of §2.3)
- **Printed:** (l. 1108–1113, p. 344) "So there is a sequence `$\varepsilon_n\to 0$`, such that
  `$u^{\varepsilon_n}\to v$` in the sense of measures, `$v$` being a bounded measure. Thus it converges also in the
  sense of currents and `$i\partial\ov\partial u^{\varepsilon_n}\to i\partial\ov\partial v$`. So
  `$i\partial\ov\partial v=\theta$` and `$v$` is a plurisubharmonic function such that …"; (l. 1132–1134, p. 345)
  "As a consequence, with the same argument as in the end of the proof of lemma 4, choosing a subsequence
  `$n_k\to \infty$`, we get a solution `$u=\dlim_{n_k\to\infty}u^{n_k}$` of (1), such that `$u$` is negative."
- **Correct:** that the weak limit `v` is (a.e. equal to) a plurisubharmonic function needs the compactness of
  plurisubharmonic functions: a sequence of psh functions bounded in `L¹` and uniformly bounded above has a
  subsequence converging in `L¹_loc` to a psh function (e.g. Hörmander, *Notions of convexity*, Thm 3.2.12); the `L¹`
  bound (ii) excludes the alternative `u_n → −∞`. In §2.3, moreover, each `uⁿ` solves `i∂∂̄uⁿ = θⁿ`, so `i∂∂̄u = θ`
  uses `θⁿ → θ` (N-42); `u ≤ 0` holds a.e., then everywhere by the sub-mean-value property.
- **Simplification (S), divisor level:** Montel's theorem along an ultrafilter (no diagonal subsequence) on fixed
  balls, and Harnack's inequality. The role of (ii), preventing `uⁿ → −∞`, is played by the normalization
  `log|e_n(0)| ≥ −A`, i.e. by (c) (D-04, D-05). The limit unit is zero-free because the Harnack lower bound passes to
  the pointwise limit: no Hurwitz theorem and no limit of `1/e_n` are needed.
- **Status:** M09 §5 (G, S); rv4 §3 (Step C), §5 (confirmed); README §3.9.
- **Lean:** `exists_limit_unit`, `exists_tendsto_of_eventually_bounded`, `exp_le_norm_of_harnack`,
  `exists_tendstoLocallyUniformlyOn_of_ultrafilter`, `harnack_log_norm`, `theorem1'_of_pos`. For currents: `lemma4_current`, `theorem1'_current`. The differences of the
  solutions and a fixed potential are pluriharmonic and bounded in `L¹`, so a subsequence (an ultrafilter in §2.3) converges locally
  uniformly; no compactness of plurisubharmonic functions is used (`Currents/LemmaK.lean`).
- **TeX:** l. 1112: `$v$ is a plurisubharmonic function` → `$v$ is a plurisubharmonic function\footnote{More
  precisely, $v$ is a.e. equal to a plurisubharmonic function: a sequence of plurisubharmonic functions which is
  bounded in $L^1(D^2)$ and uniformly bounded from above has a subsequence converging in $L^1_{\rm loc}(D^2)$ to a
  plurisubharmonic function.}`

### N-41 (G) — Lemma 4, p. 344: "`v ≤ M`"
- **Printed** (l. 1113–1115, p. 344): "The inequality `$v\leq M$` follows from the submean-value property of `$v$`.
  Taking `$u=v-M$` we obtain the desired plurisubharmonic function."
- **Correct:** what precedes is `u^ε ≤ CM` (l. 1031), which gives `v ≤ CM` and `u = v − CM`; (ii) then holds with
  another universal constant. The printed `v ≤ M` is in fact true, since with the normalization of N-14 the bound of
  l. 1018–1021 is `u^ε ≤ (log 2)(M + o(1))` (N-31, N-37) and `log 2 < 1`; but this is not what the text proves.
- **Status:** SD-N2; M08 §5 (N2); M09 §5 (N, inherited in (ii) of §2.3); rv4 §5
  (confirmed). Reclassified while compiling (not referee-checked): SD, M08 and M09 call "`v ≤ M`" an error; it is
  true (`C = log 2 < 1`, under the normalization of N-14) but unproved as written, hence G. The TeX change they
  propose is kept, as the minimal one consistent with the text.
- **Lean:** `lemma4_current` (`u = v − C₀M`); at the divisor level `lemma4_strong` gives `|HE| ≤ 2^M` directly (D-04).
- **TeX:**
  - l. 1114: `M$ follows` → `CM$ follows`
  - l. 1114: `$u=v-M$` → `$u=v-CM$`

## 2.3. End of the proof of Theorem 1′ (p. 345)

### N-42 (G) — p. 345: the dilated currents
- **Printed** (l. 1119–1123, p. 345): "If `$\theta$` is a current wich satisfies the hypothesis of theorem 1' then
  `$\theta^n=\theta(r_n^1\xi_1,r_n^2\xi_2)$` is a dilated current such that `$\theta^n\to \theta$` in the sense of
  currents when `$n\to \infty$`."
- **Correct:** `θⁿ` must be the pull-back `δ_n^*θ` by `δ_n(ξ) = (r¹_nξ₁, r²_nξ₂)`, with coefficients
  `θⁿ_ij(ξ) = r^i_n r^j_n θ_ij(δ_nξ)`. Composing the coefficients alone does not give a closed current when
  `r¹_n ≠ r²_n` (`∂_k(θ_ij ∘ δ_n) = r^k_n (∂_kθ_ij) ∘ δ_n`, while closedness needs `∂_kθ_ij = ∂_iθ_kj` with equal
  factors). With the pull-back the slice masses are invariant,
  `∫_{|ξ₁|<1} θⁿ₁₁(ξ₁, z₂) = ∫_{|η₁|<r¹_n} θ₁₁(η₁, r²_n z₂)`, and `θⁿ → θ`. The pull-back is defined only for
  `r^i_n > 0`; since `r^i_n → 1` (radii in `[0,1)` as printed), finitely many `n` are discarded.
- **Status:** M09 §5 (G); rv4 §3 (the closedness remark), §5 (confirmed).
- **Lean:** `dilate`, `zeroCount_comp_mul` (exact rescaling of the counts), `torusAverage_comp_dilate`,
  `theorem1'_of_pos`, `theorem1'` (tail of the sequences; D-06). The convergence `θⁿ → θ` is not used: the units are
  rescaled back and the limit is taken in the original coordinates. For currents: the pull-back with the factors `r^i_n r^j_n` is `Currents/PullBack.lean`.
- **TeX:** l. 1121: `then $\theta^n=\theta(r_n^1\xi_1,r_n^2\xi_2)$ is a dilated current` → `then
  $\theta^n=\delta_n^*\theta$, the pull-back of $\theta$ by $\delta_n(\xi)=(r_n^1\xi_1,r_n^2\xi_2)$ (we may assume
  $r_n^i>0$), is a dilated current`

### N-43 (G) — p. 345: (a), (b), (c) ⇒ (a′), (b′), (c′)
- **Printed** (l. 1123–1124, p. 345): "Moreover hypothesis (a) (b) and (c) on `$\theta$` imply that `$\theta^n$`
  satisfies (a') (b') and (c') of lemma 4."
- **Correct:** asserted without proof.
  - (a′): `Supp θ₁₂` is closed and misses the compact torus `T_{r¹_n} × T_{r²_n}`, hence a product of annuli around
    it; after dilation `θⁿ₁₂ = 0` on `{r(n) < |ξ_i| < 1}`. This is (a′) with `r = r(n)` depending on `n`, which is
    harmless, since the constant `C` of Lemma 4 does not depend on `r`.
  - (b′): needs the corner `{r(n) < |z_i| < 1}` to be mapped by `δ_n` into `ϑ_n`, again by compactness.
  - (c′): `δ_{∂D²}(δ_n^{−1}η) = min_i(1 − |η_i|/r^i_n) ≤ δ_{∂D²}(η)`, and the factors `r^i_n r^j_n` of the
    coefficients together with the Jacobian `(r¹_n r²_n)^{−2}` give `∫ δ_{∂D²}|θⁿ| ≤ (min_i r^i_n)^{−2} A ≤ 2A` for
    `n` large; so (ii) holds with a universal constant.
- **Status:** SD-H5 (its second point); M09 §5 (G); M08 §5 (H5); rv4 §3 (scaling computation confirmed), §5.
- **Lean:** `exists_annuli_ne_zero` (zero-free annuli by compactness, `s = s(n)`), `zeroCount_comp_mul` ((b′) needed
  on `T²` only, exact), `torusAverage_comp_dilate` ((c′) replaced by an exact identity for the torus means, D-05),
  `exists_unit_polydisc`, `exists_unit_of_torus`. For currents: `theorem1'_current` proves (a′), (b′), (c′) for the pull-backs, with
  `4A` for radii `≥ ½`.
- **TeX:** l. 1124: `of lemma~\ref{Rudin}. So we have` → `of lemma~\ref{Rudin}, with $r=r(n)$ close to $1$ in (a')
  and (b') (by the compactness of $\Bbb{T}_{r_n^1}\times\Bbb{T}_{r_n^2}$; the constant $C$ of lemma~\ref{Rudin} does
  not depend on $r$) and with $A$ replaced by $(\min_i r_n^i)^{-2}A\le 2A$ in (c') for $n$ large. So we have`

### N-44 (T) — p. 345: `∂∂̄uⁿ = θⁿ`
- **Printed** (l. 1125–1126, p. 345): "So we have a solution `$u^n$` of `$\partial\ov\partial u^n =\theta^n$` such that"
- **Correct:** `i∂∂̄uⁿ = θⁿ`.
- **Status:** SD-E7; M08 §5 (E7); M09 §5 (T); rv4 §5 (confirmed on the render).
- **Lean:** none.
- **TeX:** l. 1126: `$\partial\ov\partial u^n =\theta^n$` → `$i\partial\ov\partial u^n =\theta^n$`

## 3. Proof of Proposition 2 and Theorem 3 (pp. 345–346)

### N-45 (G) — Proposition 2, p. 345: two implicit steps
- **Printed:** (l. 1151–1154, p. 345) "Take one component `$A_k$` of `$X'$`, there is one component `$C_k$` of `$Y'$`,
  such that they coincide on `$\vartheta(\Bbb{T}^n)$`. As this is an open set, they coincide along the whole `$D^n$`.
  So `$X'=Y'$`"; (l. 1158–1161) "`$f=f_2 h/h_2$` is a bounded holomorphic function such that `$Z(f)=X$`."
- **Correct:**
  - "They coincide along the whole `Dⁿ`" is the identity theorem for irreducible analytic sets: `A_k ∩ ϑ(Tⁿ)` is a
    non-empty relatively open subset of the irreducible `A_k` contained in `C_k`, so `A_k ⊂ C_k`, and `A_k = C_k` by
    symmetry. `X′ = Y′` with multiplicities uses N-06.
  - `f` is holomorphic because `h/h₂ = h′·(h″/h₂)` and `h″/h₂` is a holomorphic unit (`Z(h₂) = Y″ = Z(h″)`, with
    multiplicities). "Bounded" uses `|f| ≤ ‖f₂‖ ‖h‖/c` near `Tⁿ` (N-46) and the maximum principle "bounded near `Tⁿ`
    ⇒ bounded on `Dⁿ`", which is not mentioned.
- **Status:** M11 G2, G8; rv5 (confirmed).
- **Lean:** `proposition2`, by an argument without components (D-07); its last step is the maximum principle on `Dⁿ`
  (`Rudin.norm_le_of_le_on_corner`).
- **TeX:**
  - l. 1153: `As this is an open set, they coincide along the` → `As $A_k\cap\vartheta(\Bbb{T}^n)$ is a non-empty open
    subset of the irreducible set $A_k$, they coincide along the`
  - l. 1161: `is a bounded holomorphic function such that $Z(f)=X$.` → `is a holomorphic function (since $Z(h_2)=Y''$)
    such that $Z(f)=X$; it is bounded near $\Bbb{T}^n$, hence on $D^n$ by the maximum principle.`

### N-46 (G) — Proposition 2, p. 345: Rudin's theorem with a lower bound
- **Printed** (l. 1154–1157, p. 345): "but Rudin's theorem states that there is an holomorphic bounded function
  `$h_2\in H^{\infty}(D^n)$` such that `$Z(h_2)=Y''$` and moreover `$1/h_2$` is bounded in a neighbourhood of
  `$\Bbb{T}^n$`"
- **Correct:** the lower bound is not part of Rudin's theorem as quoted on p. 327 (l. 109–118), and it is needed for
  `f = f₂h/h₂ ∈ H^∞`. It is not automatic: a zero-free bounded function can tend to `0` at `T²` (a singular inner
  factor). For `n = 2` the formalization obtains it (`rudin`) from the divisor form of Lemmas 3 and 4: on a corner the
  dilated solutions satisfy `|h e_n| ≥ c > 0` uniformly in `n`, by factoring each slice `H(·, z₂) = P·e`, the minimum
  principle for the unit and `|P(w)| ≥ (|w| − s)^{deg P}`, once in each variable. For `n ≥ 3` it must come from
  Rudin's construction [Ru1] (not checked here). For every `n` it is now proved by another argument (D-07, M13);
  the footnote below, which is the one of the corrected PDF, is from before that.
- **Status:** SD-H4; M11 G1, G9, S1, S2; M10 §5 (D, `theorem1_of_corner` has no lower bound); rv5 (confirmed; the
  constant of `rudin` checked).
- **Lean:** `rudin_polydisc` (every `n`), `rudin` (Rudin's theorem in `D²`, corner form, with `c ≤ |f|` on a smaller corner), `lemma4_corner`,
  `le_norm_mul_of_corner`, `le_norm_mul_of_sphere`.
- **TeX:** l. 1157: `$\Bbb{T}^n$, so finally` → `$\Bbb{T}^n$,\footnote{This lower bound is not part of Rudin's
  theorem as recalled in the introduction. For $n=2$ it can be deduced from the explicit boundary values of
  lemma~\ref{Szego} for divisors and the minimum principle on the slices; for $n\geq 3$ it has to be checked on
  Rudin's construction.} so finally`

### N-47 (G) — Theorem 3, p. 345: the setting of the proof
- **Printed** (l. 1165–1169, p. 345): "Let `$X$` be a divisor in `$D^2$`, as in the proof of proposition 2, we
  consider `$X'=(m_k,A_k)$` the irreducible components that do intersect `$\Delta\cap\vartheta(\Bbb{T}^2)$` and
  `$X''=(m_k,C_k)$` the components that do not intersect. By theorem 1, there is a function
  `$f_2\in H^{\infty}(D^2)$` such that `$Z(f_2)=X''$`."
- **Correct:**
  - No `ϑ(T²)` appears in Theorem 3: `Δ_r` is meant.
  - `X″ = (m_k, C_k)` reuses `C_k`, which in the proof of Proposition 2 denotes the components of `Y′`; there the
    components of `X″` were `B_k`.
  - Theorem 1 is applied with `η₁ = η₂ = η : [0,1) → (r, 1)` continuous, `η(t) → 1` (e.g. `η(t) = r₁ + (1−r₁)t`,
    `r₁ = (max(r,0)+1)/2`). The tori `|z₁| = |z₂| = η(t)` lie in `Δ_r`, and the components of `X″` do not meet `Δ_r`,
    so `Supp X″` misses them.
  - One may assume `r ≥ 0` (replacing `r` by `max(r, 0)` weakens the hypothesis). Then `Δ_r` does not meet the axes
    `{z₁z₂ = 0}`, which N-48 needs: for `r < 0` the component `{z₂ = 0}` meets `Δ` only at the origin.
- **Status:** SD-H2; M11 G3, G11, G6 (the axes); rv5 (confirmed on the render: "`Δ ∩ ϑ(T²)`" and "`C_k`", l. 1167).
  The reduction to `r ≥ 0` was added while compiling.
- **Lean:** `theorem3` (any `r < 1`; the proof uses only the points of `Δ_r` other than the origin), `theorem1`.
- **TeX:**
  - l. 1165: `Let $X$ be a divisor in $D^2$, as in the proof of proposition` → `Let $X$ be a divisor in $D^2$; we may
    assume $r\geq 0$. As in the proof of proposition`
  - l. 1167: `do intersect $\Delta\cap\vartheta(\Bbb{T}^2)$ and $X''=(m_k,C_k)$ the` → `do intersect $\Delta_r$ and
    $X''=(m_k,B_k)$ the`
  - l. 1168: `By theorem \ref{BIG}, there is a` → `By theorem \ref{BIG} (with $\eta_1=\eta_2=\eta$, $\eta:[0,1)\to(r,1)$
    continuous, $\eta(t)\to 1$: the tori $|z_1|=|z_2|=\eta(t)$ lie in $\Delta_r$, which $X''$ does not meet), there
    is a`

### N-48 (G) — Theorem 3, p. 345: "a curve, not a point"
- **Printed** (l. 1169–1172, p. 345): "Now for any irreducible component `$A_k\in X'$` the intersection with `$\Delta$`
  must be a curve `$\gamma_k$`. It can not be a point because `$\{1>|z_1|>|z_2|\}$` and `$\{1>|z_2|>|z_1|\}$` are
  pseudoconvex domains."
- **Correct:** the pseudoconvexity of the two sides is not the argument. `φ = log|z₁| − log|z₂|` is pluriharmonic off
  the axes, so its restriction to (the normalization of) `A_k` is harmonic, and a non-constant harmonic function has no
  isolated zeros; so `A_k ∩ Δ_r` has no isolated points. If `φ ≡ 0` on `A_k`, then `A_k ⊂ Δ` (e.g.
  `A_k = {z₁ = z₂}`) and the intersection is `A_k` itself. This needs `Δ_r` to avoid the axes, i.e. `r ≥ 0` (N-47).
  "Pseudoconvex" is a loose name for the Levi-flatness of `Δ` that makes this work (cf. N-08). The statement must
  be about `Δ_r`, not `Δ`: `{z₁ = 2z₂²}` meets `Δ` in a curve and the isolated point `0`.
- **Status:** M11 G6; rv5 (confirmed: the correct argument is the minimum principle for the harmonic function
  `log|z₁/z₂|` on `A_k`); `Δ` → `Δ_r` added after the audit of the corrected version (`fixed/AUDIT.md`, P2).
- **Simplification (S):** no component and no harmonic function are needed. `Δ` is the union of the complex discs
  `{z₁ = e^{iτ}c z₂}`, `|c| = 1`. If `A(p) = 0`, `p ∈ Δ`, `p ≠ 0`, the number of zeros of `A` near `p` in these discs does not
  change for small `τ` (Hurwitz), so `A` vanishes at points of `Δ` near `p`, different from `p`.
- **Lean:** `frequently_eq_zero_of_norm_eq`.
- **TeX:**
  - l. 1170: `the intersection with $\Delta$ must` → `the intersection with $\Delta_r$ must`
  - l. 1171: `be a curve $\gamma_k$. It can not be a point because $\{1>|z_1|>|z_2|\}$` → `be a curve $\gamma_k$ (or
    $A_k$ itself). It can not be a point because $\log|z_1/z_2|$ is pluriharmonic near $\Delta_r$, hence harmonic on
    (the normalization of) $A_k$,`
  - l. 1172: `and $\{1>|z_2|>|z_1|\}$ are pseudoconvex domains. There is an` → `and a non-constant harmonic function
    has no isolated zeros. There is an`

### N-49 (G) — Theorem 3, pp. 345–346: the determinant set
- **Printed** (l. 1172–1176, pp. 345–346): "There is an irreducible component `$Y_k$` of `$Y=Z(h)$`,
  `$h\in H^{\infty}(D^2)$`, such that the intersection of `$Y_k$` with `$\Delta$` is `$\gamma_k$` by the hypothesis of
  the theorem. But `$\gamma_k$` is a determinant set in `$Y_k$`, so `$A_k=Y_k$`."
- **Correct:** the hypothesis gives `γ_k ⊂ Supp Y`, not a component `Y_k` with `Y_k ∩ Δ = γ_k`. Since the components
  of `Y` are locally finite, some `Y_k` contains infinitely many points of `γ_k` accumulating at a regular point of
  `A_k`; then `Y_k ∩ A_k` is not discrete in `A_k`, and the identity theorem for irreducible curves gives
  `A_k = Y_k`. With multiplicities (N-07 (ii)), `m_k` is the multiplicity of `Y_k` in `Y`, so `X ⊂ Z(f₂h)` with
  multiplicities.
- **Status:** M11 G7; rv5 (confirmed); the last sentence ("determinant set in `A_k`") adjusted after the audit of
  the corrected version (`fixed/AUDIT.md`, P1).
- **Simplification (S):** with `F B = h A` without common factors, take `q ∈ Δ_r` with `A(q) = 0` and `B(q) ≠ 0` (N-48; the common
  zeros are isolated). Then the multiplicity of `X` at `q` is larger than the one of `Y`, against the hypothesis. The matching of
  components and the determinant set are not needed.
- **Lean:** `vanishingOrder_add_one_le`, `exists_coprime_factorization`, `theorem3`.
- **TeX:**
  - l. 1174: `that the intersection of $Y_k$ with $\Delta$ is $\gamma_k$ by the` → `that $Y_k$ contains
    infinitely many points of $\gamma_k$ accumulating at a regular point of $A_k$, by the`
  - l. 1175: `But $\gamma_k$ is a determinant set in` → `These points form a determinant set in`
  - l. 1176: `$Y_k$, so $A_k=Y_k$.` → `$A_k$, so $A_k=Y_k$.`

## Throughout

### N-50 (T) — spelling, grammar and bibliography
- **Printed and correct:** "wich" (which), "suficient", "substitue", "suport", "M. Anderson" (Andersson, spelled
  correctly at l. 547, 552, 600 and in the bibliography), "explicitely", "dissapears", "Lets" (Let us),
  "multipliciy", "an holomorphic" (a holomorphic; also "is an / holomorphic" at l. 384–385, and "there is an /
  holomorphic" at l. 1154–1155), "(1-1)" for "(1,1)" (the print corrects l. 927 but not l. 970), and in the
  bibliography "fucntions" ([Be]) and "Fonctionelles" ([Le]). All of them are in print (SD-B12).
- **Status:** SD §3.5, SD-B6, SD-B12, SD §4. "is an holomorphic" at l. 384–385 was added while compiling.
- **Lean:** none.
- **TeX:**
  - l. 106: `wich` → `which`
  - l. 1119: `wich` → `which`
  - l. 206: `suficient` → `sufficient`
  - l. 267: `substitue` → `substitute`
  - l. 399: `suport` → `support`
  - l. 523: `M.~Anderson` → `M.~Andersson`
  - l. 630: `explicitely` → `explicitly`
  - l. 793: `dissapears` → `disappears`
  - l. 956: `Lets start` → `Let us start`
  - l. 979: `Lets consider` → `Let us consider`
  - l. 1066: `Lets compute` → `Let us compute`
  - l. 1143: `multipliciy` → `multiplicity`
  - l. 282: `is an holomorphic` → `is a holomorphic`
  - l. 323: `there is an holomorphic` → `there is a holomorphic`
  - l. 378: `be an holomorphic` → `be a holomorphic`
  - l. 384: `$u$ is an` → `$u$ is a`
  - l. 1154: `there is an` → `there is a`
  - l. 927: `$(1-1)$` → `$(1,1)$`
  - l. 970: `$(1-1)$` → `$(1,1)$`
  - l. 1192: `fucntions` → `functions`
  - l. 1213: `Fonctionelles` → `Fonctionnelles`

---

## Log of issues found during the Lean implementation

None of the issues below affects an entry above: they concern the formal statements, not the paper.

**I-01 (blueprint phase, false contract statement).** The first draft of the one-variable factorization
`exists_eq_polynomial_mul` asserted that the polynomial factor has the multiplicity of `g` at every point of `ℂ`; it is
false for zeros outside the disc (`g w = w − 5`, `R = 1`). Corrected before the freeze (multiplicities on `D_R` only).

**I-02 (blueprint phase, false contract statement).** `norm_le_of_forall_mem_corner` (a holomorphic function on `D²`
bounded on a corner is bounded) was stated without `r < 1`; for `r ≥ 1` the corner is empty. Corrected before the freeze.

**I-03 (review, vacuous statement).** The first `theorem3_core` concluded `∃ f ∈ H^∞(D²), DivisorLEOn F f`, which
`f = 0` satisfies (rv5). It now states the exact divisor of `f` (`SameDivisorOn f (F · h″)`), and `theorem3_core'`
gives the paper's wording with `f ≢ 0` under `h ≢ 0`. The docstring of `DivisorLEOn` warns about this.

**I-04 (review, strengthening).** `lemma2_jensen` was first stated with `η_i(t), η_i(t₀) > 0`; these hypotheses were
dropped (a radius `0` on the curve forces the corresponding count to be `0`). `theorem1'` was first stated with radii in
`(0, 1)`; it now has the printed `[0, 1)`.

**I-05 (quality pass, approved helper changes).** `zeroCount_snd_eq_of_annulus` lost the unneeded hypothesis `0 ≤ s`
(it was kept alive by a `have _ := h` workaround, now removed); `divisor_apply_eq_analyticOrderNatAt` lost an unneeded
hypothesis; the unused `torusAverage_swap`, `one_sub_pow_le_norm_eval` and the Mathlib restatement `mem_sphere_closed`
were removed. Listed in `scripts/check_statements.py` (`APPROVED`). No main statement changed after the freeze.

**I-06 (December 2026, generalized definitions).** `IsBoundedHolomorphicOn`, `SameDivisorOn` and `DivisorLEOn` are now stated for
functions on a complex normed space, so that they also apply to `Dⁿ`; for `ℂ × ℂ` they are the old ones. The text of the
nine first main theorems did not change.

**I-07 (review rv7).** The first form of `amar_example` did not say that the zeros of `f` violate the Blaschke condition; added.
The docstrings of `proposition2` and `rudin_polydisc` now say that the divisor is given by a global function, which is proved only
for `n = 2`.
