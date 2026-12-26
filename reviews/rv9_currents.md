# rv9: Theorem 1′ and Lemmas 3, 4 for general currents (2026-12-26)

Independent review of the three commits `63e0648`, `2f5367f`, `e1e4b4d` (change against `622ae7e`). I wrote none of it.
Read against the TeX preprint and the corrected paper. Lean and lake were not run. Equation numbers are the printed ones.

## Verdict

No blocker. The three new theorems are faithful to Theorem 1′ and Lemmas 3, 4, not vacuous, and their hypotheses are
not stronger than those of the paper. The claim about the sign of the `Δ`-term is right (section 2). The old statements
did not change. Eleven findings must be fixed: they are in the documents, the docstrings and the lakefile, none in a
statement or a proof. The rest are minor.

## 1. Findings

### Must fix

**F1. `blueprint/M16_Currents.md` §2.3: the formula is wrong by a factor 2 as it reads.** "`W₁, W₂` the two slice
potentials … `u - ½(W₁+W₂) - V`". The two slice potentials of Lemma 3 enter with the constant `1/π` (`2/π` for Lebesgue
measure), and for them the right function is `u - (W₁+W₂) - V`. The `½` belongs to the functions `w₁, w₂` of
`Lemma25Main.lean`, which are twice as large. Corrected text:
> let `a = ξ₁ξ̄₂θ₁₂`, `W₁(z) = (4/π)∫_D log|1-ζ̄z₁| θ₁₁(ζ,z₂)dm(ζ)`, `W₂(z) = (4/π)∫_D log|1-ζ̄z₂| θ₂₂(z₁,ζ)dm(ζ)`
> (so `½(W₁+W₂)` is the second term of Lemma 3) and `V(z) = …`

**F2. `blueprint/M16_Currents.md` §3.3: an unfinished formula**, "`∫_{X_1}U = 2∫_t^1 …`", and `X_1` has no measure.
Corrected text:
> 3. Lemma 2.7. Let `X_t = (D_t×T_t) ∪ (T_t×D_t)` with the measure `dm×dφ`, and `m(s) = ∫_{D_s×D_s}(θ^ε₁₁+θ^ε₂₂)`. As
>    `i∂∂̄U = -θ^ε`, `∫_{X_1}U = 2∫_t^1 s(∫∫U(se^{iα},se^{iβ})dαdβ)ds + ∫_{X_t}U - 4∫_t^1 m(s)ds/s`. As `U ≥ 0`,
>    `t∫_{X_t}U ≤ t∫_{X_1}U + 4∫_0^1 m(s)ds = t∫_{X_1}U + 4∫(1-‖z‖)(θ^ε₁₁+θ^ε₂₂)`, and
>    `∫_{D²}U = ∫_0^1 t(∫_{X_t}U)dt ≤ ½∫_{X_1}U + 4∫(1-‖z‖)(θ^ε₁₁+θ^ε₂₂)`. Finally
>    `∫_{X_1}U ≤ ∫_{T²}U + 2πM = 4π²C₀M + 2πM`, `C₀ = 2 log 2/π`. No reduction to `θ = 0` near `0` is needed.

**F3. `NOTEBOOK.md` N-30: the entry contradicts itself.** *Correct* still says "this was not checked independently, and
no sign is changed here"; *Lean* says that the sign is settled. The place of the mistake can now be given. The ranges
also differ: "(17)–(20)" here, "(17)–(21)" in M16 §2.4; the equations with an integral over `Δ` are (18)–(21).
Corrected text of *Correct*:
> - **Correct:** the sign depends on that orientation. As printed, (18)–(21) hold with `Δ` oriented as the boundary of
>   `{|ξ₂| < |ξ₁|}` (in (21) too: the two changes of sign cancel). On `T²`, `dξ₁/(z₁−ξ₁) = −d log(1−ξ₁z̄₁)` and
>   `dξ̄₂/(z̄₂−ξ̄₂) = −d log(1−ξ̄₂z₂)`, so the sum of the `Δ`-terms of (20) and (21) is `−∫_Δ d(log·log∧θ)`. This minus
>   sign is lost in (22): with the orientation of (18)–(21) the coefficient in (22), Lemma 3 and (23) is `+1/2π²`. The
>   printed `−1/2π²` is right for the opposite orientation. Checked by hand and numerically (rv9). Immaterial: the paper
>   only uses that the `Δ`-term is `∫_Δ d(·)` of a form, and shows that it vanishes (N-34); at the divisor level it
>   vanishes because `θ_H = 0` near `T²` (D-03).

In *Lean*, "(17)–(20)" → "(18)–(21)"; in M16 §2.4, "(17)–(21)" → "(18)–(21)". In *Status* add "rv9 (confirmed)". The type
(G) can become (E): the printed derivation gives the wrong sign with its own orientation.

**F4. Docstrings refer to files that are not in this repository.**
- `Currents/FormDefs.lean:13`: "(blueprint `M50_GeneralData.md`, part B)" → "(`blueprint/M16_Currents.md` §2)".
- `Currents/Form/Homotopy.lean:15`: "Step B1 of the blueprint `M50_GeneralData.md`:" → "Step 1 of
  `blueprint/M16_Currents.md` §2:".
- `Currents/Form/Extension.lean:16`: "Step B3 of the blueprint `M50_GeneralData.md`:" → "Step 2 of
  `blueprint/M16_Currents.md` §2:".
- `ZeroSetsBidisk/TestOperators.lean:13` ("The module M05 of the blueprint"; here M05 is Lemma 1), `Kernels.lean:13`
  ("(K1)-(K3) of the blueprint"), `Defs.lean:17` ("copied verbatim into `ZBChallenge.lean`"). These files are verbatim
  copies; to keep them so, add to `VENDORED.md`:
  > The docstrings of `ZeroSetsBidisk/` that mention a blueprint, `ZBChallenge.lean`, "the paper" or its pages refer to
  > the repository and the paper of MR1611181; those of `Currents/` with numbers (71)–(78) or 2.x refer to the thesis.

**F5. `lakefile.toml`: the library `ZeroSetsBidisk` has no linter options and no root module.** `formalization.yaml`
(status) and README claim a warning-free build "with the Mathlib standard linter set" for both libraries. The options
are set for `CharpentierOrtegaCerda` only, so the 34 files of `ZeroSetsBidisk` were built without these linters. There is
also no `ZeroSetsBidisk.lean`, so the target `lake build ZeroSetsBidisk` should fail (not run). Corrected text, followed
by a new build:
```toml
[[lean_lib]]
name = "ZeroSetsBidisk"
globs = ["ZeroSetsBidisk.+"]
[lean_lib.leanOptions]
weak.linter.mathlibStandardSet = true
weak.linter.unusedVariables.analyzeTactics = true
weak.linter.style.longFile = 1500
```
The README also says "no error in `#lint`" on the final tree. The command quoted there covers `CharpentierOrtegaCerda`
only. Run it for both libraries, or write "(`#lint` for `CharpentierOrtegaCerda` only)".

**F6. The source of `ZeroSetsBidisk/` is not complete.** `VENDORED.md` gives neither the address nor the original commit;
README does not mention MR1611181 at all; `formalization.yaml` (`related_formalizations`) does not list it and gives only
the commit `0aead2f` of the thesis. Corrected text:
- `VENDORED.md`, row `ZeroSetsBidisk/`: "… (MR1611181), <https://github.com/joaquimortega/MR1611181>, Apache 2.0, commit
  `cb24cf6`, in the copy of the thesis". Row `Currents/*.lean`: "`FormDefs.lean` and `Form/` later" → "`FormDefs.lean`
  and `Form/`: `a8dae74`" (I compared the files with that commit: only the namespace and the imports differ).
- `formalization.yaml`: in the entry of the thesis "commit 0aead2f" → "commits 0aead2f, d3f1e19 and a8dae74", and add to
  its note "Theorem 1′ and Lemmas 3, 4 for general currents (`Currents/`)". New entry:
  ```yaml
  - id: "https://github.com/joaquimortega/MR1611181"
    relationship: "builds-on"
    note: >-
      Ortega-Cerdà (1998), Lean formalization, commit cb24cf6: 34 files of its library ZeroSetsBidisk (currents,
      slices, Charpentier's theorem on solutions in L¹) are copied without changes (VENDORED.md).
  ```
- README, *Credits*, add: "Theorem 1′ and Lemmas 3, 4 for currents also come from the formalization of the thesis; the
  library `ZeroSetsBidisk` is a copy from the formalization of MR1611181."

**F7. Three sentences are false since this change.**
- `blueprint/M00_Defs.md:104`: "**The formalization has no currents, so no constant can go wrong**" → "**The divisor
  forms have no currents, so no constant can go wrong there** (for `theorem1'_current` and `lemma4_current` the masses
  are taken with Lebesgue measure, NOTEBOOK D-02)".
- `CharpentierOrtegaCerda/Defs.lean`, module docstring: "contains every definition that appears in the statements of the
  main theorems, except those on Cousin data (`Cousin/Defs.lean`) and on inner functions (`Examples/InfiniteArea.lean`)"
  → "…, except those on Cousin data (`Cousin/Defs.lean`), on inner functions (`Examples/InfiniteArea.lean`) and on
  currents and forms (`ZeroSetsBidisk/Defs.lean`, `Currents/Defs.lean`, `Currents/FormDefs.lean`)".
- README, *Layout*: the row of `Defs.lean` → "statement-level definitions for divisors (imports only Mathlib); those for
  currents are in `ZeroSetsBidisk/Defs.lean`, `Currents/Defs.lean`, `Currents/FormDefs.lean`", and a new row
  "`ZeroSetsBidisk/` | closed positive currents of the bidisc, slices, solutions in `L¹`; copied from the formalization of
  MR1611181 (`VENDORED.md`)".

**F8. `NOTEBOOK.md` D-02 and README *Scope*: four readings are not said.** Add to D-02 after "(N-30)":
> The masses in (b), (b′), (c), (c′) are taken with Lebesgue measure: with the reading of N-14 (zero counts for a divisor)
> `M` is multiplied by `π/2`, which changes only the constant `C`. "Negative solution" means a locally integrable function
> `u` with `u ≤ 0` almost everywhere and `i∂∂̄u = θ` in the sense of distributions; that `u` is almost everywhere equal to
> a plurisubharmonic function is not stated. The equality of the integral over `T²` with the integral over `Δ` (Stokes'
> formula) is by hand, not in Lean. The divisor forms are proved independently; that they are special cases of the general
> forms (the slices of `i∂∂̄ log|h|` are given by the zeros) is not formalized here.

Add to README *Scope*, after "comparable to `|θ|`": "; a negative solution is a locally integrable `u ≤ 0` (almost
everywhere) that solves the equation in the sense of distributions; in Lemma 3 the term over `Δ` is written as an integral
over `T² = ∂Δ`. The divisor forms are not deduced from the general ones".

**F9. `Currents/Theorem21Prime.lean`, module docstring: not the hypotheses of the theorem.** "which is pluriharmonic near
the tori … and satisfies the Blaschke condition" is stronger than (a), and (b) is missing. Corrected text:
> A closed positive current of the bidisc whose coefficient `θ₁₂` vanishes near the tori `|z₁| = r₁ n`, `|z₂| = r₂ n`,
> whose slices have bounded mass there, and which satisfies the Blaschke condition has a potential which is negative and
> integrable.

**F10. `NOTEBOOK.md`: *Lean* fields that were not updated.**
- N-25: "`lemma3` (divisor form; …)" → add "; `lemma3_current` (over `|ζ| < 1`)".
- N-37: add "`lemma4_current` (`u ≤ C₀M`, `C₀ = 2 log 2/π`, for masses with Lebesgue measure: the same constant `log 2`)".
- N-40: add "For currents: `lemma4_current`, `theorem1'_current`. The differences of the solutions and a fixed potential
  are pluriharmonic and bounded in `L¹`, so a subsequence (an ultrafilter in §2.3) converges locally uniformly; no
  compactness of plurisubharmonic functions is used (`Currents/LemmaK.lean`)".
- N-41: "none (D-04: …)" → "`lemma4_current` (`u = v − C₀M`); at the divisor level `lemma4_strong` gives `|HE| ≤ 2^M`
  directly (D-04)".
- N-42: add "For currents: the pull-back with the factors `r^i_n r^j_n` is `Currents/PullBack.lean`".
- N-43: add "For currents: `theorem1'_current` proves (a′), (b′), (c′) for the pull-backs, with `4A` for radii `≥ ½`".
- D-01: after "at the level of divisors" add "(for Theorem 1′ and Lemmas 3, 4 there are also the general forms, D-02)".
  D-04, D-05, D-06: add at the end "The general statement, with the hypotheses of the paper, is `lemma4_current`"
  (D-04), "… is `theorem1'_current`" (D-05, D-06).

**F11. `formalization.yaml`: old description of the project.**
- Line 17: "Formalized at the divisor level: a divisor …" → "Theorem 1 and the results on zeros are formalized for
  divisors: a divisor …".
- *Techniques* says nothing on the new part. Add: "For general forms, Lemma 3: a potential smooth up to the boundary
  (homotopy formula and two Cauchy transforms) and Fourier series on T². For currents, Lemma 4 and Theorem 1′:
  regularization, a formula of Jensen type in the bidisc, compactness of pluriharmonic functions bounded in L¹."
- `prompting_notes`: "The scope (divisor level, no currents) was decided with the author at the start." → add "The general
  statements of §2 were added on 26 December 2026."
- `automation.notes`: add "Third version (26 December 2026, Claude Opus 5.6): Theorem 1′ and Lemmas 3, 4 for currents and
  forms, copied from the formalization of the thesis; reviewed in rv9."
- `review` (both lists) and README *Layout* ("rv1–rv8"): add rv9.

### Minor

**m1. M16 §4**: "converge locally uniformly up to `w` along an ultrafilter". There is no `w` in this proof. → "their
differences `v_n - v_N` are pluriharmonic on the smaller bidiscs and converge locally uniformly along an ultrafilter".

**m2. M16 §5**: "N-26 (the gaps 2–4 do not occur in this proof)" → "N-26 (none of the five steps occurs in this proof;
the potential of step 4 is constructed)", as in the notebook.

**m3. `Currents/Lemma25.lean:18`**: "The sign of the term over `Δ` in (71), (72) is wrong" → "In (71), (72) of the thesis
((22) and Lemma 3 of the paper) the sign of the term over `Δ` is wrong for the orientation used in the proof, the boundary
of `{|ξ₂| < |ξ₁|}`". The same addition is possible in the docstring of `lemma3_current` (then regenerate the challenge
file): "The sign of the term over `Δ` is corrected (for `Δ` oriented as the boundary of `{|ξ₂| < |ξ₁|}`)".

**m4. Footnote of the corrected paper.** Right as it is. More exact: "which is the one in Stokes' formula below and in
(\ref{13})--(\ref{16})" (printed (18)–(21)).

**m5. `blueprint/README.md` §1**: "Mathlib has no currents … The formalization is at the **divisor level**" → "The first
version is at the **divisor level**". In §0 there is no update line: add "**Update (2026-12-26).** M16 was added (Theorem
1′ and Lemmas 3, 4 for general currents)."

**m6. `blueprint/M08_Lemma4.md` §5**: "the regularization and the weak limit are not formalized" → add "here (for currents
see M16)". In H7, "(unverified sketch, not formalized)" → "(N-34; in `lemma4_current` the term is over `T²` and vanishes
at once)".

**m7. `comparator/README.md`, row `lemma3_current`**: add "the `Δ`-term is written over `T² = ∂Δ`".

**m8. README, *Status* and *Scope***: some new lines have more than 200 characters, and there is a space at the end of the
line "`g` a holomorphic unit (`SameDivisorOn`). ".

## 2. The sign of the `Δ`-term (computed again, by hand and numerically)

**By hand.** Let `L = log(1−ξ₁z̄₁) log(1−ξ̄₂z₂)`, `a = ξ₁ξ̄₂θ₁₂`.
1. *Coefficients.* On `T²` the frequency `(m,−k)`, `m,k ≥ 1`, of the slice potentials of Lemma 3 is
   `û − (∂_{r₁}u)^/2m − (∂_{r₂}u)^/2k` (Green in each variable). With `a − ā = (i/2)(∂_{r₁}∂_{φ₂} − ∂_{r₂}∂_{φ₁})u`, the one of
   `V = (1/2π²)Re∫ L̄ (a−ā)dφ₁dφ₂` is `(a−ā)^/mk = (∂_{r₁}u)^/2m + (∂_{r₂}u)^/2k`. The sum is `û`: the Lean formula is right.
2. *From `T²` to `Δ`.* `θ|_{T²} = i(a−ā)dφ₁∧dφ₂`. If `∂Δ = εT²` (`T²` oriented by `dφ₁∧dφ₂`), then
   `Re{i∫_Δ d(L∧θ)} = −ε Re∫L(a−ā) = ε Re∫L̄(a−ā) = 2π²εV`, since `a−ā` is imaginary. So `V = (ε/2π²)Re{i∫_Δ d(L∧θ)}`.
3. *Orientation.* `dx₁dy₁dx₂dy₂` is `dr₁∧dφ₁∧dr₂∧dφ₂` up to a positive factor. With `s = r₂−r₁`, `ρ = r₁`, this is
   `ds∧dρ∧dφ₁∧dφ₂`. For `{|ξ₂|<|ξ₁|}` the outward direction is `ds`, so `Δ` is oriented by `dρ∧dφ₁∧dφ₂`, and `ε = +1`. For
   `{|ξ₁|<|ξ₂|}`, `ε = −1`.
4. *The derivation of the paper.* Stokes' formula and (18)–(21), as printed, hold for `Δ = ∂{|ξ₂|<|ξ₁|}`. The sum of the
   `Δ`-terms of (20) and (21) is `−∫_Δ d(L∧θ)`; multiplied by `−1/2π²` it gives `+`. The sign is lost in (22).

**Numerically** (`rv9_sign_delta.py`: explicit parametrization of `Δ`, orientation from a determinant in `ℝ⁴`,
Fourier coefficients of frequency `(−m,k)`, `m,k ≤ 4`, of the difference of both sides). Largest residual:

| `u` | `Δ = ∂{|ξ₂|<|ξ₁|}`, sign `+` | same, sign `−` | `Δ = ∂{|ξ₁|<|ξ₂|}`, sign `+` | same, sign `−` | Lean formula |
|---|---|---|---|---|---|
| `Re(z₁z̄₂)` | 2e-14 | 1.0 | 1.0 | 2e-14 | 6e-17 |
| `Re(z₁²z̄₁z₂z̄₂² + (1+2i)z₁²z̄₂)` | 8e-15 | 3.0 | 3.0 | 8e-15 | 4e-15 |
| random real polynomial, 14 terms | 3e-15 | 2.8 | 2.8 | 3e-15 | 2e-15 |

A direct quadrature at three points of `T²` (`rv9_pointwise.py`) gives the same signs, within the error of the
quadrature (1 %), and shows that the volume formula before (16) is right for `u = Re(z₁z̄₂)`.

**Result:** the claim of N-30, of M16 §2.4 and of the footnote is right. The printed sign is right for `Δ` oriented as the
boundary of `{|ξ₁|<|ξ₂|}`; for the orientation of Stokes' formula in the proof it must be `+`. The numbers (22) and (23) in
the footnote of the PDF are right.

## 3. Checked and right

- **Statements.** (a): `θ₁₂` vanishes on an open set that contains the torus; this is `Supp θ₁₂ ∩ T = ∅`. (b): an open set
  for each `n`, one `M`, open discs, almost every `z`: implied by the paper's (b) for any choice of the slices. (a′), (b′)
  on `{r<|z₁|<1, r<|z₂|<1}`, `r < 1`. (c): `min(1−|z₁|,1−|z₂|)` is the distance to `∂D²`; `θ₁₁+θ₂₂` is comparable to `|θ|` for
  a positive current. `C` is chosen before the current. Radii: only `r^i_n < 1` and `r^i_n → 1`; `0` is allowed, and the
  finitely many bad radii do not matter. The bound in `L¹` in Theorem 1′ is an addition to the paper.
- **Slices.** `IsSlicing` is a disintegration with respect to Lebesgue measure; existence and uniqueness almost everywhere
  are proved (`ZB.exists_isSlicing`, `ZB.IsSlicing.ae_eq`), so the theorems hold for every current and are not vacuous.
- **Lemma 3.** Constant `2/π`, kernels, conjugations and the torus term: checked by the computation of section 2. The
  conditions on `θ` are on the closed bidisc only. `ContDiffOn ℝ ∞` on the closed bidisc is `C^∞(D̄²)`.
- **M16**, apart from F1–F3, m1, m2: homotopy formula (by hand and with sympy), the extension `β`, the use of (b′) and (c′) for
  the potential in `L¹`, the constants `C₀`, `½`, `4` and `A_n ≤ 4A`, the pull-back.
- **Old statements.** `COCChallenge.lean` has only additions; the 17 old theorems and their definitions are the same text.
  In the library only the root file changed (one import). README, yaml, `challenge.json`, `config.json` and
  `comparator/README.md` have the same 20 theorems; the three new statements are the same in the project and in the
  challenge file. The log of comparator is for 20 theorems and accepts; no Lean source is newer than it.
- **Counts.** 82 files and 22,607 lines; 34 files and 9,423 lines; 831 lines from `ray`; 20 theorems; no declaration over 100
  lines in both libraries.
- **Copies.** `ZeroSetsBidisk/` is identical, byte by byte, to the copy of the thesis at `d3f1e19` and to the original at
  `cb24cf6`. `Currents/` differs from
  the thesis only in namespace and imports. Exactly the 34 files are needed.
- **Lean.** No `sorry`, `axiom`, `native_decide`, `set_option`, `nolint`; every file is a `module`. All the Lean names in M16
  and in the new text of README and NOTEBOOK exist.
- **Public repository.** In the three commits: no local path, no session link, no e-mail address except the no-reply addresses of
  the commits, no file that must stay local. The new PDF differs from the old one in the footnote only.

## 4. Not checked

The Lean proofs beyond the reading of the main steps; a new run of Lean, `#lint` or comparator; the page images of the printed
paper; the version of the corrected paper with the changes in red (local); the equation numbers of the thesis.
