# RV6: reconciliation audit (interfaces, duplicates, imports, main statements, build)

Auditor: reconciliation pass before the statement freeze (2026-11-26). Scope: `CharpentierOrtegaCerda/**` (28 files,
282 declarations) against `blueprint/M00–M12` and `blueprint/README.md`. No project file or doc was edited. Test files
are in `scratch/rv6/`.

**Method.**
- Declaration index: `scratch/rv6/decls.py` → `decls.tsv`.
- Every identifier in every doc was matched against the index: `docids.py`, `cross.py` → `cross.txt` (cross-module
  uses). Snake-case names not in the scaffold were resolved through Lean (`CN*.lean`) → `unresolved.txt`.
- Every `lean` code block in the docs was diffed against the scaffold statements (`docstmts.py` → `docstmts.txt`).
- Exact (alpha-equivalent) duplicate theorem types were found with a Lean meta script (`Dups.lean`).
- Name resolution of duplicated short names was tested (`Ambig.lean`). Imports were checked by `#check` probes
  (`ImportCheck*.lean`).
- The full-proof appendices of M09 and M10 were compiled against the scaffold (`M09App.lean`, `M10App.lean`), and so
  were the corrected M02 proofs (`M02Fix.lean`).
- The main statements were compiled in a Defs-only challenge (`COCChallengeTest.lean`).
- `lake build` was run (`build.log`).

**Summary.**

| Group | Blocking before freeze | Other |
|---|---|---|
| Stale references in docs | 9 docs affected, ≈ 40 line-level fixes (M02, M03, M06, M11 are the important ones) | stale docstrings in 4 Lean files |
| Duplicates | 9 exact duplicate theorems (6 OneVar contract/helper pairs, 3 `Theorem1Prime` torus lemmas); 1 ambiguous-name group | 7 near-duplicates |
| Imports | 2 missing imports (one makes the M07/M08 proofs impossible as files stand) | 2 orphan files; README graph out of date |
| Main statements | `comparator/statements.lean` does not exist | all 10 statements present and as in README §4; no undocumented unfaithfulness |
| Build | none | 1 unused-variable warning; 2 files never built |

---

## 1. Stale references (doc → exact fix)

Current contract signatures, for reference (from the scaffold):
- `norm_le_of_forall_mem_torus (hU) (hf) {r₁ r₂} (hsub) {C} (hC) {z} (hz₁) (hz₂)`: no `hr₁ hr₂`.
- `norm_le_of_forall_mem_corner (hf) {r C} (hr : r < 1) (hC) {z} (hz)`.
- `differentiableOn_of_tendstoLocallyUniformlyOn {ι l} [l.NeBot] {F f U} (hU) (hF) (hlim)`.
- `exists_eq_polynomial_mul {g s R} (hsR : s < R) (hg) (hne)`: no `hs`. The multiplicity clause is
  `∀ a ∈ ball (0 : ℂ) R, …`.
- `log_norm_eval_eq_finsum`: `hPg : ∀ a ∈ ball (0 : ℂ) R, …`.
- `zeroCount_eq_circleIntegral (hρ : 0 ≤ ρ)`.
- `eventually_zeroCount_eq (hU) (hh) {c₀ ρ₀} (hsub) (hne) : ∀ᶠ p in 𝓝 (c₀, ρ₀), zeroCount … p.2 = …`: no `hρ₀`, no
  `0 ≤ p.2 →`.
- `norm_eval_le_two_pow (hroots : ∀ a ∈ P.roots, ‖a‖ ≤ 1)`.
- `lemma2_jensen … (ht₀) (ht)`: no `h₁ h₂ h₁' h₂'`.

### 1.1 `M01_Osgood.md`
- **L8** ("Used by: M02 (`TendstoLocallyUniformlyOn.differentiableOn_prod` uses …"): replace the name with
  `differentiableOn_of_tendstoLocallyUniformlyOn`.

### 1.2 `M02_Polydisc.md` (written before the contract change; the whole doc uses the old interface)
- **L15–19**: "They are **not** in the root import file. The implementer adds `import …Polydisc.Slices` and
  `import …Polydisc.Harnack` to `Polydisc.lean`." Do the import now (§3, I1). Then reword to "imported by
  `Polydisc.lean`".
- **L34**: `TendstoLocallyUniformlyOn.differentiableOn_prod` → `differentiableOn_of_tendstoLocallyUniformlyOn`.
- **L42–43**: delete "the only warnings are the unused `hr₁ hr₂` of the contract (§5, P2)".
- **§2.1, L62–87** (says "verbatim from `Polydisc.lean`"; it is not):
  - delete `(hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)` from `norm_le_of_forall_mem_torus`;
  - insert `(hr : r < 1)` after `{r C : ℝ}` in `norm_le_of_forall_mem_corner`;
  - rename `theorem TendstoLocallyUniformlyOn.differentiableOn_prod` to
    `theorem differentiableOn_of_tendstoLocallyUniformlyOn`.

  Easiest: paste the five statements from `CharpentierOrtegaCerda/Polydisc.lean`.
- **L91–92**: replace the bold "is false as stated … It needs `(hr : r < 1)`" with "`hr : r < 1` was added to the
  contract (README §3.9; §5 P1)".
- **L98**: bullet name → `differentiableOn_of_tendstoLocallyUniformlyOn`.
- **L201**: delete "`hr₁`, `hr₂` are not used (see §5 P2)." Keep the sentence about `r_i = 0`.
- **L218** (heading §3.5): → `differentiableOn_of_tendstoLocallyUniformlyOn`.
- **L295**: `Apply TendstoLocallyUniformlyOn.differentiableOn_prod hU (Eventually.of_forall hF) hTLU` →
  `Apply differentiableOn_of_tendstoLocallyUniformlyOn hU (Eventually.of_forall hF) hTLU`. The argument order is
  unchanged.
- **§4.2, L515**: "(`corner` shown with the proposed `hr`)" → "(current contract)".
- **§4.2, L538–539**:
  - delete the line `have ht0 : 0 ≤ t := (norm_nonneg _).trans h1t.le`. It is unused after the fix, and the
    `unusedVariables` linter would flag it.
  - replace `refine norm_le_of_forall_mem_torus isOpen_ball hf ht0 ht0 (fun w hw1 hw2 ↦ ?_)` with
    `refine norm_le_of_forall_mem_torus isOpen_ball hf (fun w hw1 hw2 ↦ ?_)`.

  **Verified:** the corrected corner proof and the torus proof compile against the scaffold
  (`scratch/rv6/M02Fix.lean`).
- **§4.2, L546**: `theorem TendstoLocallyUniformlyOn.differentiableOn_prod ... := by` →
  `theorem differentiableOn_of_tendstoLocallyUniformlyOn ... := by`.
- **§4.2, L683**: `exact ⟨H, TendstoLocallyUniformlyOn.differentiableOn_prod hU` →
  `exact ⟨H, differentiableOn_of_tendstoLocallyUniformlyOn hU`.
- **§4.3, L696**: delete the bullet "Dot notation for `COC`-namespaced lemmas does not resolve" (it is moot after the
  rename).
- **§5, P1/P2/P3 (L706–722)**: prefix each with "**Applied** (README §3.9)". In P2, delete L715–717 ("If they are
  deleted … must drop them as well").
- **L733–734**: delete "README … puts §2.3 on p. 344, which is off by one". README L18 now says p. 345.

### 1.3 `M03_OneVar.md`
- **§2.1, L31–92** ("Contract (`OneVar.lean`, verbatim) and its problems"): all five displayed statements are the
  pre-fix versions.
  - `exists_eq_polynomial_mul`: has `(hs : 0 ≤ s)` and `∀ a : ℂ`.
  - `log_norm_eval_eq_finsum`: has `hPg : ∀ a : ℂ`.
  - `zeroCount_eq_circleIntegral`: has `(hρ : 0 < ρ)`.
  - `eventually_zeroCount_eq`: has `(hρ₀ : 0 ≤ ρ₀)` and `0 ≤ p.2 →`.
  - `norm_eval_le_two_pow`: has `‖a‖ < 1`.

  Fix: retitle "§2.1 Contract (current, after README §3.9)". Paste the statements from
  `CharpentierOrtegaCerda/OneVar.lean`. Turn each "FALSE as drafted / True; … could be" paragraph into a one-line
  history note ("fixed: …").
- **§3.12, L382–396** ("Contract theorems from the helpers … after fixing the statements"): stale.
  - `zeroCount_eq_circleIntegral' hρ.le …` → `zeroCount_eq_circleIntegral' hρ …`.
  - `(eventually_zeroCount_eq' hU hh hsub hne).mono fun _ hp _ ↦ hp -- leaves hρ₀ unused` →
    `eventually_zeroCount_eq' hU hh hsub hne`.
  - `norm_eval_le_two_pow' hP (fun a ha ↦ (hroots a ha).le) hw` → `norm_eval_le_two_pow' hP hroots hw`.
  - Delete the "(as drafted, also true:)" line.

  Better: replace the block with "Done in `OneVar.lean`." Under D1 (§2) the block disappears altogether.
- **§5, L421–425**: mark the E/S items about the contract "applied (README §3.9)".
- **L9, L398, L408** (TorusMean): update if D7 (§2) is adopted.

### 1.4 `M05_Lemma1.md`
- **L6–7**: "(… or the helper `eventually_zeroCount_eq'` of `OneVar/LocalConstancy.lean`, which has no side condition
  `0 ≤ p.2`)". Replace with "(`COC.eventually_zeroCount_eq`)". The contract has no side condition now, and the helper
  is a duplicate (D1).
- Steps 3–6 and the Appendix already use the current signature (checked: `eventually_zeroCount_eq isOpen_ball hh hsub
  hne`).

### 1.5 `M06_Lemma2.md`
- **§2, L62–73** (says "Main statements (frozen; verbatim from `Lemma2.lean`)"): `lemma2_jensen` still has
  `(h₁ : 0 < η₁ t₀) (h₂ : 0 < η₂ t₀) (h₁' : 0 < η₁ t) (h₂' : 0 < η₂ t)`. Delete them. The line becomes
  `{t₀ t : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :`.
- **L81–83**: replace "The positivity hypotheses `h₁ h₂ h₁' h₂'` are **not needed** … the planned proof uses them only
  for the final `Real.log_div`, so they are not flagged by the linter" with "No positivity hypotheses (removed, README
  §3.9; see C6 and L2-G2)".
- **C6, L515–517**: replace "rewrite with C3 using `Or.inl ⟨h₁'.ne', h₁.ne'⟩` and `Or.inl ⟨h₂'.ne', h₂.ne'⟩. (Without
  the positivity hypotheses one would use C1/C2 instead …)" with "rewrite with C3. As in C4 step 6, the disjunction
  is `η₁ t ≠ 0 ∧ η₁ t₀ ≠ 0` or else `M = 0` by C1 (applied at `t` if `η₁ t = 0`, at `t₀` if `η₁ t₀ = 0`). Same for
  `N` with C2."
- **L92** (refers to TorusMean's `torusAverage_log_norm_mono`): update if D7 is adopted.
- **B6, L366**: fine. If D3 is adopted, B7/B12 use `torusAverage_swap` (see §2).

### 1.6 `M09_Theorem1Prime.md`
- **L24–31** ("Reconciliation with M11 … M11's `exists_unit_limit` is …", `zeroCount_comp_ofReal_mul`,
  `torusAverage_comp_ofReal_mul`, `lemma4_dilate`): those M11 declarations no longer exist (M11 L201–204 says they
  were removed). Rewrite in the past tense ("M11's former … were replaced by …"), or delete the paragraph and keep
  only the verified bridge.
- If D2 (§2) is adopted, delete:
  - the three blocks `theorem torus_eq_prod / isCompact_torus / torus_subset_ball` at **L121–130** (§2);
  - the same three blocks at **L627–637** (Appendix);
  - the bullet at **L290–291**;
  - the table row at **L463**.

  The Appendix still compiles with the three blocks removed: every use resolves to the `COC.*` lemma of `Basic.lean`,
  which has the same signature (`scratch/rv6/M09AppDedup.lean`).
- The rest is consistent. The full Appendix compiles against the scaffold, and its statements are identical to
  `Theorem1Prime.lean`.

### 1.7 `M11_SectionIII.md`
- **L239** (§3.3 step 2): `exists_eq_polynomial_mul hs (hs.trans_lt (by linarith : s < R)) hg hne` uses the old
  signature with `hs` (and `hs.trans_lt _` has type `0 < R`, not `s < R`). Replace with
  `exists_eq_polynomial_mul (by linarith : s < R) hg hne`. Here `s < a ≤ ‖w‖ ≤ 1 < R`. The multiplicity clause is
  not used.
- **L244** (step 4): `norm_eval_le_two_pow hP (roots < 1 since ≤ s < 1) hw` → `norm_eval_le_two_pow hP (fun α hα ↦
  (hroots α hα).trans hs1.le) hw`, with `hs1 : s < 1`. The contract takes `‖α‖ ≤ 1`.
- **L260–265** (§3.4 step 2): the result is quoted with the guard `∀ᶠ p in 𝓝 (c₀, 1), 0 ≤ p.2 → …`. Delete `0 ≤ p.2 →`
  (current contract). Better: replace the whole step with `eventually_zeroCount_eq_snd isOpen_ball hH hsub hne`
  (`OneVar/LocalConstancy.lean`). It already gives `∀ᶠ p in 𝓝 (c₀, 1), zeroCount (fun w ↦ H (p.1, w)) p.2 = N c₀`
  without the swap.
- **L302** (§3.5 step 3): `Theorem1Prime.differentiableOn_comp_dilate hh hρ hρ (R * ρ ≤ 1)`. The lemma takes the bound
  twice (`hRρ₁ hRρ₂`): write `… hh hρ hρ hRρ hRρ`.
- **L337** (§3.6 step 5): `Basic.torus_subset_corner` → `torus_subset_corner`. There is no namespace `Basic`; the
  lemma is `COC.torus_subset_corner (h₁ : r < r₁) (h₁' : r₁ < 1) (h₂ : r < r₂) (h₂' : r₂ < 1)`.
- **L24–26** (header, "Build status … upstream files clashed on `COC.torusAverage_congr` … `SectionIII` cannot be
  rebuilt") and **§4.3 item 4, L423–426**: obsolete. `Lemma3.lean` no longer defines `torusAverage_congr`, and
  `lake build` builds `SectionIII`. Delete both.
- **§4.3 item 3, L418–422** ("… M10 helper statements … which are not frozen yet"): after the freeze, say "frozen".

### 1.8 `M12_Examples.md`
- **L12, L214, L217**: `AnalyticOnNhd.divisor_apply`, `AnalyticOnNhd.divisor_nonneg` do not exist. Use
  `MeromorphicOn.AnalyticOnNhd.divisor_apply` and `MeromorphicOn.AnalyticOnNhd.divisor_nonneg` (checked; used in
  `OneVar/Factorization.lean`).
- Incidental (Mathlib names that do not resolve in v4.36):
  - L220: `finsum_mem_le_finsum` (use `finsum_le_finsum` / `finsum_mem_le_finsum_mem`-style lemmas; check);
  - L262: `pow_le_pow_left` → `pow_le_pow_left₀`, and `div_le_div` → `div_le_div₀`.

### 1.9 `M00_Defs.md`
- **L469**: `eventually_zeroCount_eq'` → `eventually_zeroCount_eq` (D1).
- **§4.7, L421–480**: documents `OneVar/TorusMean.lean` and recommends (L470–480) moving the second conjunct of
  `lemma2` after `theorem1`. Both are superseded by M06's `torusAverage_log_norm_le` (`Lemma2/Torus.lean`, a Tonelli
  argument with `max … 0`). Add a line saying so; delete or shorten §4.7 if D7 is adopted.

### 1.10 `README.md`
- **§4, L225**: "verbatim in the scaffold and in `comparator/statements.lean`". The `comparator/` directory is empty,
  and `scripts/make_challenge.py` reads that file. Create it (§4, M2).
- **§5 dependency graph, L257–271**: it does not match the files or the module docs.
  - `M04 ◄─ M01 M03`: the Laurent files import only `Osgood` and `Defs`, and M04 uses no M03 name. Should be
    `M04 ◄─ M00 M01`.
  - `M07 ◄─ M02 M03 M04`: M07 uses M00, M03, M04. `Lemma3.lean` imports `Polydisc` only to pass it on to M08.
  - `M09 ◄─ M02 M03 M08`: M09 states that no M03 name is used. Should be `M09 ◄─ M00 M02 M08`.
  - `M11 ◄─ M02 M07 M08 M09 M10`: M11 uses M03 (`exists_eq_polynomial_mul`, `norm_eval_le_two_pow`,
    `eventually_zeroCount_eq_snd`), M05, M06 and M00, not M07 directly. Should be
    `M11 ◄─ M00 M02 M03 M05 M06 M08 M09 M10`.
  - `M12 ◄─ M03`: M12 says `OneVar.lean` is imported but not needed. It only needs M00 and `Examples/LocalL2`.
- **§3.9**: add the two import fixes I1, I2 (§3) and the duplicate removals of §2 once decided.
- **§3 numbering note, L252–253**: fine, but the top of §3.1–3.8 still say "(M06)", "(M07)", … for Lemma 1, Lemma 2,
  …; consider just correcting them.

### 1.11 Stale docstrings in Lean files

These do not affect the frozen statements: `check_statements.py` strips comments. They do mislead implementers.
- `OneVar/Factorization.lean`:
  - module doc L16–19: "The corrected versions `exists_eq_polynomial_mul'`, `log_norm_eval_eq_finsum'` of the
    contract statements … restrict the multiplicity clause". The contract is now identical.
  - docstrings of `exists_eq_polynomial_mul'` (L97–98), `log_norm_eval_eq_finsum'` (L208–209) and
    `norm_eval_le_two_pow'` (L237–238: "the contract … assumes `‖a‖ < 1`"): same problem.
- `OneVar/Jensen.lean`, `zeroCount_eq_circleIntegral'` docstring (L57–58): "the contract …, which assumes `0 < ρ`".
  It now assumes `0 ≤ ρ`.
- `OneVar/LocalConstancy.lean`, `eventually_zeroCount_eq'` docstring (L33–34): "without the unneeded hypothesis
  `0 ≤ ρ₀`". The contract has dropped it too.
- `Lemma1.lean`, module doc L15–16: "(argument principle, `COC.eventually_zeroCount_eq`)". M03 proves it through
  Jensen. Write "(local constancy, `COC.eventually_zeroCount_eq`)".

All of these disappear or become moot with D1.

---

## 2. Duplicates and ambiguous names

### 2.1 Exact duplicates

Found by `scratch/rv6/Dups.lean`: alpha-equivalent theorem types in `COC`.

| # | Declarations | Owner | Fix |
|---|---|---|---|
| D1 | `exists_eq_polynomial_mul` = `exists_eq_polynomial_mul'`; `log_norm_eval_eq_finsum` = `…'`; `zeroCount_eq_circleIntegral` = `…'`; `eventually_zeroCount_eq` = `…'`; `circleAverage_log_norm_sub` = `…'`; `norm_eval_le_two_pow` = `…'` | the **unprimed** names, kept in the helper files `OneVar/{Factorization,Jensen,LocalConstancy}.lean` | Rename each `foo'` to `foo` in its helper file and delete the six restatements from `OneVar.lean`. It becomes an umbrella file (imports + module doc), like `Laurent.lean`. This is needed because `OneVar/LocalConstancy.lean` uses Jensen on annuli before `OneVar.lean` exists in the import order. Update the references: M03 §2.2/§3/§3.12, M00 L469, M05 L7, the module doc of `OneVar/Jensen.lean`. (If the coordinator prefers not to touch `OneVar.lean`, keep it as is but stop citing the primed names in docs; the primed copies are then dead API that must still be "proved".) |
| D2 | `COC.Theorem1Prime.torus_eq_prod` = `COC.torus_eq_prod`; `COC.Theorem1Prime.isCompact_torus` = `COC.isCompact_torus`; `COC.Theorem1Prime.torus_subset_ball` = `COC.torus_subset_ball` | `Basic.lean` (M00) | Delete the three from `Theorem1Prime.lean` (L72–80) and from the M09 doc (§1.6). Inside `namespace COC.Theorem1Prime`, the unqualified uses resolve to the `COC` lemmas with identical argument structure (verified: `M09AppDedup.lean` compiles). |

### 2.2 Ambiguous names

Short name in `COC` and in a sub-namespace (test: `scratch/rv6/Ambig.lean`).
- `isCompact_torus`, `torus_eq_prod`, `torus_subset_ball` exist in both `COC` and `COC.Theorem1Prime`. Inside
  `namespace COC.Theorem1Prime` the inner one silently wins. Inside `namespace COC` with `open Theorem1Prime` the `COC`
  one wins. At top level with `open COC COC.Theorem1Prime`, Lean reports **"Ambiguous term"** (observed). Removed by
  D2.
- No other clashes:
  - `COC.Theorem1.*` vs `COC.theorem1` differ in case;
  - `COC.LocalL2.*` names are unique;
  - no public `COC` short name coincides with a Mathlib declaration in the root namespace or in `Complex`, `Real`,
    `Metric`, `Set`, `Filter`, `MeasureTheory`, `Polynomial`, `Topology`, `InnerProductSpace` (checked by
    `Clash.lean`).
- `scripts/check_statements.py` keys statements by the short name (`m.group(2)`) and ignores namespaces. Two
  same-named declarations in one file would overwrite each other, and a declaration "moved" to a file with a
  same-named duplicate is matched by text only. Removing D2 before the freeze avoids false "REMOVED" reports later:
  the `ρ₁ ρ₂` vs `r₁ r₂` binder names make the texts differ.

### 2.3 Near-duplicates

Same fact under different hypotheses, or one generalizes the other. None blocks the freeze, but each forces two
proofs of one fact. Decide before the freeze.

| # | Declarations | Proposed owner | Replacement |
|---|---|---|---|
| D3 | `torusAverage_swap` (`Basic.lean`: `0 ≤ r₁`, `0 ≤ r₂`, `ContinuousOn u (torus r₁ r₂)`) vs `torusAverage_swap_of_continuous` (`Lemma2/Torus.lean`: `Continuous (u ∘ torusParam r₁ r₂)`) | `Basic.lean` | Delete `torusAverage_swap_of_continuous`. In M06 B7/B12, use `torusAverage_swap ha hb ((hh.continuousOn.mono (torus_subset_ball ha1 hb1)).norm.log fun z hz ↦ norm_ne_zero_iff.2 (hne z hz))` (verified in `D3.lean`). Keep `torusAverage_swap_of_integrableOn` (the genuine generalization, Lemma2-specific). |
| D4 | `one_sub_pow_le_norm_eval` (`Lemma4.lean`: `(1 − s)^{deg P} ≤ ‖P w‖` on `‖w‖ = 1`) vs `private pow_sub_le_norm_eval` (`SectionIII.lean`: `(‖w‖ − s)^{deg P} ≤ ‖P w‖` for `s ≤ ‖w‖`) | `OneVar/Factorization.lean` (one-variable polynomial facts live there) | Move `pow_sub_le_norm_eval` there, public. Either delete `one_sub_pow_le_norm_eval` (M08 3.2 step 6: `by simpa [hw] using pow_sub_le_norm_eval hP hroots (hw ▸ hs)`) or keep it as a 2-line corollary. The `Lemma4.lean` docstring already says "it could move to `OneVar.lean`". |
| D5 | `private isPreconnected_annulus` (`SectionIII.lean`, on `{w | s < ‖w‖ ∧ ‖w‖ < R}`) vs the definition `COC.annulus` (`Laurent/Projection.lean`) | `Laurent/Projection.lean` | State it as `isPreconnected_annulus (hs : 0 ≤ s) : IsPreconnected (annulus s R)` next to `isOpen_annulus`. `SectionIII` already imports it (through `Theorem1 → … → Lemma3 → Laurent`). |
| D6 | Zero-free radial neighbourhoods by compactness: `exists_annulus_ne_zero` (`OneVar/Factorization.lean`, one variable), `exists_radial_nhds` (`Lemma2/Torus.lean`, torus `T_a × T_b` in `D²`), `Theorem1Prime.exists_annuli_ne_zero` + `Theorem1Prime.mem_thickening_torus_one` (torus `T²` in `D_{R₀}²`) | `Basic.lean` (optional) | A single `exists_radial_nhds_torus` for `H` continuous on an open `U ⊇ torus a b` would serve M06 and M09. Low priority: the statements differ enough that keeping them is acceptable. |
| D7 | Monotonicity of torus means of `log |h|`: `OneVar/TorusMean.lean` (`torusAverage_log_norm_mono_snd`, `_fst`, and the **HARD** general `torusAverage_log_norm_mono`) vs `torusAverage_log_norm_le` (`Lemma2/Torus.lean`). **No module uses any TorusMean declaration** (M06 L92 explicitly avoids it; M00 §4.7 only documents it). | `Lemma2/Torus.lean` (`torusAverage_log_norm_le`, the one actually used, with a Tonelli proof plan) | Delete `OneVar/TorusMean.lean` (and its import in `OneVar.lean`), or at least delete `torusAverage_log_norm_mono`. Freezing it obliges an implementer to prove a hard (≈ 400 lines), unused lemma. Update M00 §4.7, M03 L9/L398/L408, M06 L92. For *circle* means, the single owner of `circleAverage_log_norm_mono` is `OneVar/Jensen.lean`. M03 §3.9 and M06 Appendix A5 contain two proof plans for it; make M03 §3.9 point to the compiled M06 Appendix proof. |
| D8 | Slices: `differentiableOn_slice_fst/snd` (`Basic.lean`, `ℂ`-valued, `DifferentiableOn`) vs `differentiableAt_slice_fst/snd` (`Polydisc/Slices.lean`, `E`-valued, pointwise) | `Basic.lean` | Complementary, not equal. Move the two `At` lemmas to `Basic.lean` (both files import only `Defs`), so all slice lemmas live in one place, and let `Polydisc.lean` import `Basic` (no cycle). Optional. |
| D9 | Rescaling (M09 vs M11): `Theorem1Prime.dilate`, `analyticOrderNatAt_comp_mul`, `zeroCount_comp_mul`, `torusAverage_comp_dilate`, `polydisc` | `Theorem1Prime.lean` (as now) | Already reconciled: M11 uses the M09 names, and its own copies were removed. Optionally move these general facts out of the `Theorem1Prime` namespace into `Basic.lean`. Only M09 L24–31 is stale (§1.6). |

Not duplicates (generalizations kept on purpose; fine):
- `circleAverage_log_norm_sub_of_nonneg` and `zeroCount_eq_of_forall_ne_zero_min_max` (`Lemma2/Jensen.lean`)
  generalize `circleAverage_log_norm_sub` (M03) and `zeroCount_eq_of_forall_ne_zero` (M00). The `Lemma2/Jensen.lean`
  docstring says they can move to M03.
- `continuousOn_circleAverage_fst/snd` (`Basic.lean`, real-valued, `u` on `ℂ × ℂ`) vs `continuousOn_circleAverage`
  (`Laurent/Parametric.lean`, complex-valued, any parameter space).
- `differentiableOn_comp_swap_ball` (`Lemma1.lean`) is a corollary of `Basic`'s `differentiableOn_comp_swap` +
  `preimage_swap_ball`. It could live in `Basic.lean`.

---

## 3. Imports

Actual graph (module level; every file is listed with its direct imports):

```
Defs ← Mathlib
Basic ← Defs                    Osgood ← Defs
Polydisc ← Osgood               Polydisc/Harnack ← Defs     Polydisc/Slices ← Defs   (ORPHANS)
OneVar/Factorization ← Basic    OneVar/Jensen ← Factorization
OneVar/LocalConstancy ← Jensen  OneVar/TorusMean ← Jensen   OneVar ← LocalConstancy, TorusMean
Laurent/Parametric ← Osgood     Laurent/Projection ← Parametric
Laurent/TwoVar ← Projection, Defs   Laurent/Log ← Projection   Laurent ← the four
Lemma1 ← Basic, OneVar
Lemma2/Jensen ← Basic, OneVar, OneVar/Jensen   Lemma2/Torus ← Lemma1, Lemma2/Jensen   Lemma2 ← Lemma1, Lemma2/Torus
Lemma3/Slice ← Laurent          Lemma3 ← Basic, Laurent, Lemma3/Slice, Polydisc
Lemma4 ← Lemma3                 Theorem1Prime ← Lemma4      Theorem1 ← Lemma2, Theorem1Prime
SectionIII ← Theorem1           Examples/LocalL2 ← Defs     Examples ← OneVar, Examples/LocalL2
CharpentierOrtegaCerda ← Defs Basic Osgood OneVar Polydisc Laurent Lemma1 Lemma2 Lemma3 Lemma4 Theorem1Prime
                          Theorem1 SectionIII Examples
```

- **Acyclic:** yes.
- **Reachable from the root:** every file except the two orphans (I1).

| # | Problem | Evidence | Fix |
|---|---|---|---|
| **I1** (blocking) | `Polydisc/Harnack.lean` and `Polydisc/Slices.lean` are imported by nothing: not by `Polydisc.lean`, not by the root. `lake build` never builds them, so their statements are not checked, and the M02 proofs of the contract (`norm_le_of_forall_mem_torus` uses `norm_le_of_forall_mem_sphere_of_differentiableAt`, `differentiableAt_slice_fst/snd`; Montel uses `norm_sub_le_of_polydisc`; Harnack uses `harnack_disc_of_norm_le`) cannot be written in `Polydisc.lean`. | `ImportCheck3.lean`: `COC.differentiableAt_slice_fst` and `COC.harnack_disc` are unknown after `import CharpentierOrtegaCerda.Polydisc`. Both files compile standalone (`lake env lean`, only `sorry` warnings). | Add `import CharpentierOrtegaCerda.Polydisc.Slices` and `import CharpentierOrtegaCerda.Polydisc.Harnack` to `Polydisc.lean`. Optionally also `import CharpentierOrtegaCerda.Basic` (D8; M02 doc L21–28 suggests using `Basic`'s `mem_ball_zero_iff_prod`, `torus_subset_corner`). |
| **I2** (blocking) | `Lemma3/Slice.lean`, `Lemma3.lean` and `Lemma4.lean` do not see M03. `Lemma3/Slice` imports only `Laurent`, and nothing on the `Lemma3`/`Lemma4` chain imports `OneVar`. The planned proofs need `exists_eq_polynomial_mul` and `log_norm_eval_eq_finsum` (M07 step S, items 1 and 8) and `exists_eq_polynomial_mul`, `log_norm_eval_eq_finsum`, `norm_eval_le_two_pow` (M08 §3.2). Both docs list M03 under "Depends on". | `ImportCheck.lean` (`import …Lemma4`) and `ImportCheck2.lean` (`import …Lemma3.Slice`): `COC.exists_eq_polynomial_mul`, `COC.log_norm_eval_eq_finsum`, `COC.norm_eval_le_two_pow` are unknown. | Add `import CharpentierOrtegaCerda.OneVar` to `Lemma3/Slice.lean`. That gives it to `Lemma3`, `Lemma4`, `Theorem1Prime`, `Theorem1`, `SectionIII`. No cycle: `OneVar` depends only on `Basic`/`Defs`. |
| I3 | Planned files `Osgood/Multilinear.lean`, `Osgood/Series.lean` (M01 §4.3, README §5) do not exist yet. | — | When created, `Osgood.lean` must import them. Note it in M01 §4. |
| I4 | Redundant imports (harmless): `Lemma2/Jensen.lean` imports `OneVar.Jensen` (already through `OneVar`); `Laurent/TwoVar.lean` imports `Defs` (already through `Osgood`); `Examples.lean` imports `OneVar`, which M12 says it does not need. | — | Optional cleanup. |
| I5 | Doc dependencies vs actual imports. With I1 and I2, every module imports (transitively) every module whose names its doc uses: M05 → M00, M03; M06 → M00, M03, M05; M07 → M00, M03 (after I2), M04; M08 → M02, M03 (after I2), M07; M09 → M00, M02, M08; M10 → M05, M06, M09; M11 → M00, M02, M03, M05, M06, M09, M10; M12 → M00, LocalL2. | — | README §5 graph: §1.10. |

---

## 4. Main statements

| Name | File | As in README §4 / coordinator stub (`scratch/MainStatements.lean`) | Uses only `Defs` names |
|---|---|---|---|
| `lemma1` | `Lemma1.lean` | identical | yes |
| `lemma2_jensen` | `Lemma2.lean` | identical except the four positivity hypotheses, removed as README §3.9 states ✓ | yes |
| `lemma2` | `Lemma2.lean` | identical | yes |
| `lemma3` | `Lemma3.lean` | identical | yes |
| `lemma4_strong` (internal) | `Lemma4.lean` | not in the stub; listed in README §4 as internal | yes |
| `lemma4` | `Lemma4.lean` | identical (already proved from `lemma4_strong`) | yes |
| `theorem1'` | `Theorem1Prime.lean` | identical | yes |
| `theorem1` | `Theorem1.lean` | identical | yes |
| `chee` | `Theorem1.lean` | identical | yes |
| `rudin` | `SectionIII.lean` | identical | yes |

All ten compile in a self-contained file made of `Defs.lean` plus the statements, mimicking
`scripts/make_challenge.py` (`scratch/rv6/COCChallengeTest.lean`).

- **M2 (blocking for step 6 of the workflow).** `comparator/statements.lean` does not exist (the directory is
  empty), although README §4 says the statements are "verbatim … in `comparator/statements.lean`" and
  `make_challenge.py` reads it. Create it from the scaffold before tagging `scaffold-reviewed`. Decide whether
  `lemma4_strong` goes in.

**Faithfulness to the paper** (rendered PDF pages 1–2, 5–8, 15).

I found no undocumented unfaithfulness. A referee would ask for the following points to be stated explicitly where
the main results are listed. All of them are recorded in README §1/§3 or NOTEBOOK (D-05, D-06):
1. `theorem1'` is not the paper's Theorem 1′ (p. 334, PDF p. 8) at the divisor level.
   - (a) "`h ≠ 0` on `T_{r¹_n} × T_{r²_n}`" is **stronger** than "`Supp θ₁₂ ∩ T = ∅`". `h = z₁ − a` with
     `|a| = r¹_n` satisfies the paper's (a) but not the formal one (NOTEBOOK D-06, M09 L539).
   - (b) is required on the torus only, a weaker hypothesis.
   - (c) is the torus-mean bound `sup_n ∫_{T_{r_n}} log|h| ≤ A`, not `∫ δ|θ| < ∞`.
   - `r_n^i ∈ (0, 1)` instead of `[0, 1)`.

   The docstring states (a) and (c) correctly. The comparator/README list of main results should call it "Theorem 1′,
   divisor form, (c) replaced by the torus-mean bound".
2. `lemma2` concludes the torus-mean bounds, not the Blaschke condition (the [Ch1] step is not formalized). It assumes
   the hypotheses of Theorem 1, not the conclusion of Lemma 1 (M06 L2-D1, L2-D2). The docstring says so.
3. `lemma3` and `lemma4` are divisor forms in the regularized situation (`H` holomorphic on `D_R²`, `R > 1`, zero-free
   on a product of annuli). (★) replaces the paper's formula: its `Δ`-term vanishes. `lemma4` has the normalization
   `E(0)` instead of the `L¹` bound (ii). The docstrings say so; `lemma3` is proved by a different argument.
4. `rudin` uses the corner form of the hypothesis (equivalent by compactness, M10 §3.6) and adds the lower bound
   `c ≤ |f|` near `T²` used on p. 345. That makes it stronger than Rudin's theorem as quoted on p. 327: fine.
5. `chee` allows `0 ≤ r` (Zarantonello: `0 < r`), a generalization. `lemma1` has `M N : ℕ` (paper: `M, N > 0`, which
   is wrong; noted). `lemma2_jensen` holds for all `t, t₀ ∈ [0, 1)` without positivity (the paper takes
   `0 < t₀ < t`), a generalization.
6. `theorem1`: faithful (divisor encoding by a global defining function `h`, README §1).

---

## 5. Build

`lake build` (project root, Lean/Mathlib v4.36.0): **success**, exit code 0 (`scratch/rv6/build.log`).
- 170 `declaration uses 'sorry'` warnings.
- **One other warning:** `CharpentierOrtegaCerda/OneVar/Factorization.lean:102:31: unused variable hUdef`. It is in
  the proved `exists_eq_polynomial_mul'`: `set U := ball (0 : ℂ) R with hUdef`. Fix: drop `with hUdef`.
- No errors.
- **Not built:** `Polydisc/Harnack.lean` and `Polydisc/Slices.lean` (I1). Compiled separately with `lake env lean`:
  only `sorry` warnings.
- The full-proof appendices of `M09_Theorem1Prime.md` and `M10_Theorem1.md` compile against the current scaffold,
  with no warnings, and their statements are textually identical to the scaffold files.

---

## 6. Suggested order before the freeze

1. I1, I2 (imports). Then rebuild.
2. D2 (delete the `Theorem1Prime` torus duplicates); D1 (OneVar primed helpers); D7 (TorusMean). Optionally D3, D4,
   D5.
3. Create `comparator/statements.lean`.
4. Doc fixes of §1: M02, M03, M06 and M11 first, since a cheap model would follow their stale calls literally. Then
   M01, M05, M09, M12, M00, README.
5. Fix the unused-variable warning.
6. Rerun `lake build`, then `scripts/check_statements.py` after tagging.
