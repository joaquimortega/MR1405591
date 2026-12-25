# rv8: final referee report on the second version (2026-12-25)

## Verdict
No major finding. The 17 statements are faithful to the paper at the divisor level, not vacuous, and without hidden
hypotheses. The mathematics of M13, M14, M15 and of the M12 addition is correct. The findings are documentation:
three of medium severity, the rest minor. Release should wait for the comparator verdict (F1).

## 1. Statements (COCChallenge.lean, read in full; my own view, formed before reading rv7)
- `proposition2`, `proposition2_bidisc`, `rudin_polydisc`: `U` open containing the torus, equality of divisors on
  `U ∩ Dⁿ`, conclusion on all of `Dⁿ`; lower bound on a corner. The global defining function is stated in the
  docstrings. Degenerate `F = 0` is harmless (`f = 0`).
- `theorem3`: equal multiplicities on `Δ_r`, `h ≢ 0`, conclusion with `f ≢ 0`, so `DivisorLEOn` is not trivial.
- `amar_example`: contains the non-Blaschke zeros, non-existence at set and divisor level, `k ≢ 0`, equal multiplicities on `Δ₀`.
- `Cousin.divisor_principal`, `IsCousinDatum`, `IsPrincipal`: faithful.
- `infiniteArea_example`, `exists_innerFunction_not_finiteBlaschke`, `IsInnerFunction`, `IsFiniteBlaschke`: faithful;
  the area is encoded as `∫ (1 + |g′|²/4)`, as the docstring says.
- `vanishingOrder`: the multiplicity for holomorphic `f`.
- The other statements have no visible defect (their fidelity to pp. 331–344 was reviewed earlier and not repeated here).
No correction proposed.

## 2. Findings

**F1 (medium). README.md "Status", formalization.yaml, comparator/README.md: comparator acceptance not yet shown.**
`comparator/last_run.log` ended at "Running Lean default kernel on solution" at 13:58:55, with no verdict. Also, many
`.lean` files have mtime 13:55:23–34, later than the log as first seen (13:54:59), so the run may have started before the
last change. Action: keep "accepted by `lake comparator`" only after a complete run on the final sources ends in
acceptance; otherwise rerun.

**F2 (medium). blueprint/M12_Examples.md l. 21–22, 404–417, 418–419: stale "not formalized".**
They say that the existence of Amar's `f` is a hypothesis and that the infinite-area example is not formalized. Both
are proved (addition A, B of the same file; `amar_example`, `infiniteArea_example`). Proposed text:
- l. 21–22: "In the statements of `Examples.lean` the function `f` of Amar's example is a hypothesis; it is
  constructed, and the hypothesis removed, in addition A (`amar_example`). The infinite-area example is formalized in
  addition B."
- G6: "**G6 (infinite-area example).** Formalized without Frostman's theorem: addition B (`infiniteArea_example`)."
- D1: "**D1.** In `amar_not_zeroSet` and `amar_not_divisor` the function `f` is a hypothesis; `amar_example`
  (addition A) has none."

**F3 (medium). NOTEBOOK.md l. 97–98 ("Main findings at a glance", N-46): stale.**
"(formalized for `n = 2`: `rudin`)" → "(formalized with the lower bound for every `n`: `rudin_polydisc`; for `n = 2`
also `rudin`)".

**F4 (minor). NOTEBOOK.md l. 123–124 (D-01): the sentence is cut off.**
"with `g` a holomorphic unit" then "Every divisor ..." → "with `g` a holomorphic unit (`SameDivisorOn`).
Every divisor of `D²` is principal ...", as a separate paragraph.

**F5 (minor). NOTEBOOK.md, N-46, *TeX* footnote.** "for n≥3 it has to be checked on Rudin's construction" is now
superseded: the formalization proves it for every `n` (M13). Proposed: "... for every $n$ it can be proved by
writing $F=z^m e^g$ near $\mathbb T^n$ and bounding the negative parts of $g$." (Check `fixed/` accordingly.)

**F6 (minor). README.md l. 54, NOTEBOOK.md l. 190, formalization.yaml l. 46, Theorem3.lean l. 24 and l. 67:
"`A` has no zeros on `Δ_r`".** The lemma excludes the origin (`hp0 : p.2 ≠ 0`), which lies in `Δ_r` if `r < 0`; there
the claim can fail. Add "(away from the origin)", or "one may take `r ≥ 0`". M15 §5 step 2 is already correct.

**F7 (minor). formalization.yaml l. 84.** "for n = 2 also as a corollary of Theorem 1 (`rudin`)": `rudin` is not a
corollary of Theorem 1; it uses `lemma4_corner` and the units of Theorem 1′ (SectionIII.lean docstring).
`theorem1_of_corner` is the corollary (without the lower bound). Proposed: "for n = 2 also from the machinery of
Lemma 4 and Theorem 1′ (`rudin`)".

**F8 (minor). formalization.yaml l. 259, 320, 325: first version only.** `models` omits `claude-opus-5-6`, which
`authors` and `notes` name; l. 320 and 325 say "rv1–rv6" while another entry names rv7, rv8. Add the model; write
"rv1–rv8 (rv7, rv8: second version)". `tool_setup` and `cost` should say "First version:".

**F9 (minor). blueprint/README.md.** l. 232: `comparator/statements.lean` does not exist → "`COCChallenge.lean`
(generated); list in `comparator/challenge.json`". l. 186, 194: the headings "3.7 §3 (M12)", "3.8 Examples (M13)" use
the old numbering, and M13 is now another module → "(M11)", "(M12)". l. 198: add "(removed in December 2026,
`amar_example`)".

**F10 (minor). blueprint/M00_Defs.md l. 368.** "(Cousin II on `D²`, used not formalized)" → "(Cousin II on `D²`;
formalized since December 2026, M14)".

**F11 (minor). NOTEBOOK.md l. 426 (N-10, *Lean*).** Add `amar_example`.

**F12 (minor). blueprint/M13_Proposition2.md §1.** The `rudin_polydisc` quoted (l. 19) is the internal
`COC.Rudin.rudin_polydisc` (corner hypothesis); the main result `COC.rudin_polydisc` has a neighbourhood `U` and
`SameDivisorOn`. Quote the public statement, or label this one `Rudin.rudin_polydisc`.

**F13 (minor). blueprint/M14_Cousin.md §4.5.** "up to the sign convention" is not needed: with
`S_m - S_n = k_m - k_n`, `G_i = gⁿ_i e^{-k_n}` is exactly independent of `n` (as in `glue_exhaustion`). Also say that
`S_m - S_n = ∑_{n≤j<m} h_j` is what is defined on `P_n` (`S_m` alone is defined only on `P_0`).

## 3. Blueprint proofs
M13 (all five steps and Lemmas A, B), M14, M15 and M12 A, B: checked by hand, no error found. M15 §3–5 and M13 §1
agree with `VanishingOrder.lean`, `Theorem3.lean`, `Proposition2.lean`; M14 §4.5 agrees with `glue_exhaustion`.
Backticked names containing `_` in the documents were searched for in the sources: those missing are Mathlib names,
mathematical symbols, or names the text says were removed.

## 4. Lean sources
`grep` over the library, `COCSolution.lean`, the umbrella file and the lakefile: no `sorry`, `admit`, `axiom`,
`native_decide`, `set_option`, `nolint`, `implemented_by`, `opaque` or added instance in the library (one
`attribute [bound_forward]` in vendored `Osgood/`; `partial`/`unsafe` only in scripts). No misleading docstring beyond F6.

## Not checked
- No Lean was run: build, warnings, linters and axioms were not verified by me.
- The proofs in `Rudin/`, `Cousin/` (except `glue_exhaustion`), `Factorization/`, `Examples/` were not compared line by
  line with M13, M14, M15 §2 and M12; only names, docstrings and imports.
- pp. 331–344 of the paper and the lemmas' statements against them; `fixed/`; blueprint M00–M11 except by `grep`;
  the thesis commits in VENDORED.md; NOTEBOOK entries other than those requested and those found by `grep`.
- Placeholders `@@NAME@@` (known).
