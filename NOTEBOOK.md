# Formalization notebook

**Source:** P. Charpentier and J. Ortega-Cerdà, *On the zero sets of bounded holomorphic functions in the bidisc*,
Pacific J. Math. **174** (1996), no. 2, 327–346 (MR1405591). Page numbers are the journal's; equation numbers are the
printed ones ((1)–(25); the TeX labels are names, see `blueprint/README.md`). TeX line numbers refer to the authors'
preprint `literature/charpen.tex` (= `fixed/original_charpen.tex`).

This notebook records what we noticed in the source while formalizing it: mistakes, gaps, clarifications,
simplifications and deliberate divergences.

**Status (2026-11-25).** Blueprint phase.

**Verification.** Every claim about what the paper prints is checked against renders of the printed PDF
(`literature/charpentier.pdf`, PDF page N = journal page 326 + N); OCR text is not trusted for formulas. A page-by-page
comparison (`fixed/SOURCE_DIFFERENCES.md`) found that the print is the TeX preprint after light copy-editing: **no
formula, hypothesis or argument differs**; every formula typo of the TeX is also in print. So every entry below is
present in both versions.

**Entry types:** **E** erratum (false as printed); **G** gap or implicit step; **T** typo; **S** simplification;
**D** formalization divergence.

**How to read an entry.** *Printed* (quoted from the TeX, with line numbers); *Correct* / *Why*; *Status* (who checked
it: `SD-xx` = item of `fixed/SOURCE_DIFFERENCES.md` §3; `Mxx` = blueprint module; `rvN` = referee report); *Lean* (the
statement that formalizes the corrected form, when there is one); *TeX* (the minimal change for the corrected version
in `fixed/`).

---

## Formalization divergences (scope)

**D-01 (divisor level).** The paper works with closed positive (1,1)-currents θ. Mathlib has no currents, no Stokes
theorem on hypersurfaces, no several-variable Cauchy theory and no analytic sets. With the author's agreement
(2026-11-25) the formalization is at the level of divisors: a divisor `E` of `D²` is given by a holomorphic defining
function `h` (as in the proofs of Lemmas 1 and 2, p. 331–332), `Supp E` is the zero set of `h`, the slice masses
`∫_{|ξ₁|<r} θ₁₁(ξ₁, z₂)` are the numbers of zeros of `h(·, z₂)` in `D_r` (`zeroCount`), and "E is the divisor of a
bounded holomorphic function" is `∃ f ∈ H^∞(D²)`, `f = g h` with `g` a holomorphic unit (`SameDivisorOn`). Every
divisor of `D²` is principal (second Cousin problem); this is used, not formalized. *Lean:* `Defs.lean`.

**D-02 (Theorem 1′, Lemmas 3 and 4 for general currents are not formalized).** Only their specialisations to currents
of divisors are formalized (`theorem1'`, `lemma3`, `lemma4`): Andersson's kernel, Stokes on `Δ`, convolution
regularization, the Green function of the bidisc and weak limits of plurisubharmonic functions are not needed there.

**D-03 (Lemma 3 by a Laurent-series argument).** At the divisor level, the boundary values of Lemma 3 are obtained
from the Laurent decomposition of a logarithm of `H` on a product of annuli around `T²` (blueprint README §3.3, module
M07), instead of Andersson's minimal-`L²` solution and Stokes' formula on `Δ`.

**D-04 (Lemma 4 (ii)).** The `L¹` bound (ii) of Lemma 4 is replaced by the normalization of the unit at the origin,
`E(0) = exp(−∫_{T²} log|H| dσ)`; it is what the limiting argument of §2.3 needs (with hypothesis (c) of Theorem 1′ in the
form of D-05).

**D-05 (Lemma 2 and hypothesis (c) of Theorem 1′).** Lemma 2 is formalized in the form its proof establishes: the means
of `log |h|` over the tori `T_{η₁(t)} × T_{η₂(t)}` and `T_r × T_r` are bounded above (`lemma2`, with identity (6) as
`lemma2_jensen`). The paper's conclusion, the Blaschke condition `∫ δ_{∂D²}|θ| < ∞`, follows from this by [Ch1], which
is not formalized. Accordingly hypothesis (c) of Theorem 1′ is formalized as "the means of `log |h|` over the tori
`T_{r¹_n} × T_{r²_n}` are bounded above", which [Ch1] and the monotonicity of torus means show to follow from (c) for a
suitable defining function.

**D-06 (hypotheses (a), (b) of Theorem 1′).** (a) is formalized as "`h` has no zeros on the tori" (the paper: "`Supp θ₁₂`
does not meet the tori", which for divisors also allows lines `{z₁ = c}`, `{z₂ = c}` through the tori); (b) is required
on the tori only (the paper: on neighbourhoods `ϑ_n`, needed for its regularization).

**D-07 (Section 3).** Proposition 2 is formalized for `n = 2` only (for `n ≥ 3` the proof uses Rudin's theorem in `Dⁿ`,
[Ru1], which is cited and not proved in the paper). The decomposition of a divisor into irreducible components, the
identity theorem for components and the determinant-set argument of Theorem 3 are not formalized: `prop2_core` and
`theorem3_core` take the resulting factorizations of the defining functions as hypotheses and prove the analytic part.

---

## Errata, gaps, typos and simplifications, in the order of the paper

*(To be compiled from the module docs `blueprint/M05`–`M12` and from `fixed/SOURCE_DIFFERENCES.md` §3: E1–E13, N1–N7,
S1, H1–H7.)*
