# M01 — Osgood's lemma in `ℂ × ℂ` (vendored from `ray`)

Paper: none (infrastructure; the paper uses several-variable Cauchy theory freely).
Lean files: `CharpentierOrtegaCerda/Osgood.lean` (contract) and the vendored, ported
`CharpentierOrtegaCerda/Osgood/Multilinear.lean`, `CharpentierOrtegaCerda/Osgood/Cauchy2.lean`
(planned in this doc as `Osgood/Series.lean`; the file was named `Cauchy2.lean`).
Depends on: Mathlib only.
Used by: M02 (`differentiableOn_of_tendstoLocallyUniformlyOn` uses
`differentiableOn_of_separately`), M04 (two-variable holomorphy of Laurent projections, circle
integrals with a parameter), and every module that writes "holomorphic in two variables because
holomorphic in each variable and continuous" or "holomorphic ⇒ analytic" (README §2.2).

Status of the checks reported here (all done with Lean/Mathlib v4.36.0 from the project root):

* the pruned, ported `ray` code compiles: `scratch/osgood_try/Test2.lean` (gitignored, kept as
  a starting point), about 10 s, axioms `[propext, Classical.choice, Quot.sound]`;
* the three contract statements, proved from it as in §3.2–3.3, compile:
  `scratch/osgood_try/Test4.lean`. `scratch/osgood_try/Test5.lean` repeats this with the layout
  prescribed in §4.3: the vendored code in `namespace COC.Osgood`, and the contract `COC.osgood`
  proved as `Osgood.osgood_ray o fc fa0 fa1`;
* with the project's options (`-DautoImplicit=false -DrelaxedAutoImplicit=false
  -Dweak.linter.mathlibStandardSet=true -Dweak.linter.unusedVariables.analyzeTactics=true`) the
  vendored code gives **0 errors and about 130 linter warnings at about 76 distinct source
  positions** (§4.5). They are the real porting cost.

## 1. The paper

Not in the paper. Osgood's lemma (a continuous function of two complex variables that is
holomorphic in each variable separately is holomorphic) is what turns the one-variable results
(Cauchy integrals in one variable with the other as a parameter, locally uniform limits,
logarithms on slices) into two-variable holomorphy. The paper uses this implicitly throughout
§2.1 (pp. 334–340) and in the limit arguments of pp. 344–345.

## 2. Formal statements (verbatim from `CharpentierOrtegaCerda/Osgood.lean`)

```lean
/-- **Osgood's lemma**: a continuous function on an open subset of `ℂ × ℂ` that is analytic in
each variable separately is jointly analytic. -/
theorem osgood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ × ℂ → E} {s : Set (ℂ × ℂ)} (o : IsOpen s) (fc : ContinuousOn f s)
    (fa0 : ∀ z0 z1 : ℂ, (z0, z1) ∈ s → AnalyticAt ℂ (fun z0 ↦ f (z0, z1)) z0)
    (fa1 : ∀ z0 z1 : ℂ, (z0, z1) ∈ s → AnalyticAt ℂ (fun z1 ↦ f (z0, z1)) z1) :
    AnalyticOnNhd ℂ f s

/-- Osgood's lemma, `DifferentiableOn` form: continuous and separately complex differentiable
on an open set implies jointly complex differentiable. -/
theorem differentiableOn_of_separately {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ × ℂ → E} {s : Set (ℂ × ℂ)} (o : IsOpen s) (fc : ContinuousOn f s)
    (h1 : ∀ z ∈ s, DifferentiableAt ℂ (fun w ↦ f (w, z.2)) z.1)
    (h2 : ∀ z ∈ s, DifferentiableAt ℂ (fun w ↦ f (z.1, w)) z.2) :
    DifferentiableOn ℂ f s

/-- On open subsets of `ℂ × ℂ`, complex differentiability implies analyticity. -/
theorem analyticOnNhd_of_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ × ℂ → E} {s : Set (ℂ × ℂ)} (o : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : AnalyticOnNhd ℂ f s
```

* `osgood` is `ray`'s `osgood` verbatim except `{E : Type}` → `{E : Type*}` (and the binder
  order). The port must generalize the universe (§4.4, item 3). This was tested and works.
* `differentiableOn_of_separately` is the form used in the project. Separate *complex
  differentiability* at every point of the open slice is the same as separate analyticity
  (one-variable Cauchy theory, `DifferentiableOn.analyticAt`).
* `analyticOnNhd_of_differentiableOn`: Mathlib has `DifferentiableOn.analyticOnNhd` only for
  functions of **one** complex variable. For `ℂ × ℂ` we go through Osgood.

## 3. Detailed proof

### 3.1 `osgood` (ray's proof; vendored, not reproved)

This is a summary for the reader. The code is ported, not rewritten.

1. Fix `c ∈ s`. Choose `r > 0` with `ball c r ⊆ s` (sup norm, so it is a polydisc). Put
   `ρ = r/2`, so the closed polydisc `closedBall c ρ` lies in `s`. Let `b ≥ 0` bound `‖f‖` on it
   (compactness and `fc`). Package the data in the structure `Separate f c.1 c.2 ρ b s`.
2. *Two-dimensional Cauchy formula* (`cauchy2`). For `w` in the open polydisc,
   `f w = (2πi)⁻¹ ∮_{|z₀ - c₀| = ρ} (z₀ - w₀)⁻¹ (2πi)⁻¹ ∮_{|z₁ - c₁| = ρ} (z₁ - w₁)⁻¹ f(z₀, z₁)`.
   Apply the one-variable Cauchy formula twice (`cauchy1`, i.e. Mathlib's
   `Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`).
   The inner integral is continuous and holomorphic in `z₀`, because it equals `f(z₀, w₁)`.
3. *Coefficients* `series2Coeff n₀ n₁`: the iterated circle integrals of
   `(z₀ - c₀)^{-1-n₀}(z₁ - c₁)^{-1-n₁} f`. Bound: `‖series2Coeff n₀ n₁‖ ≤ b ρ^{-(n₀+n₁)}`
   (`series2Coeff_bound`, from the trivial bound on circle integrals).
4. *Double series.* Expand both Cauchy kernels in geometric series and exchange each sum with the
   circle integral (`sum_integral_commute`, dominated convergence). This gives
   `f(c + w) = Σ_{n₀,n₁} w₀^{n₀} w₁^{n₁} series2Coeff n₀ n₁` (`cauchy2_hasSum_2d`), summable
   because of the geometric bounds.
5. *Formal multilinear series.* `series2 n = Σ_{n₀ ≤ n} termCmmap ℂ n n₀ (series2Coeff n₀ (n-n₀))`,
   where `termCmmap ℂ n k x` is the continuous `n`-linear map with
   `termCmmap ℂ n k x (fun _ ↦ (a, b)) = a^{min k n} • b^{n-k} • x` (`Multilinear.lean`). Regroup
   the double sum along antidiagonals (`HasSum.antidiagonal_of_2d`). Then
   `HasFPowerSeriesOnBall f (series2 h) c ρ` (`osgood_h`, radius bound `cauchy2_radius`), hence
   `AnalyticAt ℂ f c`.

### 3.2 `differentiableOn_of_separately` from `osgood`

Statement as in §2. Hypotheses `o`, `fc`, `h1`, `h2`.

1. It suffices to prove `AnalyticOnNhd ℂ f s`, by `AnalyticOnNhd.differentiableOn`. Apply
   `osgood o fc` and prove the two separate-analyticity hypotheses.
2. *First variable.* Let `z0 z1` with `hz : (z0, z1) ∈ s`. Put `V := {w : ℂ | (w, z1) ∈ s}`.
   1. `V` is open: `o.preimage (by fun_prop)` (the map `w ↦ (w, z1)` is continuous).
   2. `DifferentiableOn ℂ (fun w ↦ f (w, z1)) V`: for `w ∈ V`, `h1 (w, z1) hw` is
      `DifferentiableAt ℂ (fun w' ↦ f (w', z1)) w` up to `(w, z1).1 = w`, `(w, z1).2 = z1` (both
      definitional). Take `.differentiableWithinAt`.
   3. `z0 ∈ V` and `V` is open, so `V ∈ 𝓝 z0`. Conclude with `DifferentiableOn.analyticAt`
      (Mathlib, `Analysis/Complex/CauchyIntegral.lean`; it needs `[CompleteSpace E]`).
3. *Second variable.* The same with `V := {w | (z0, w) ∈ s}` and `h2 (z0, w)`.

### 3.3 `analyticOnNhd_of_differentiableOn` from `osgood`

1. `hd : ∀ z ∈ s, DifferentiableAt ℂ f z := fun z hz ↦ hf.differentiableAt (o.mem_nhds hz)`.
2. Apply `osgood o hf.continuousOn` and prove the slices are analytic.
3. *First variable.* For `(z0, z1) ∈ s`, let `V := {w | (w, z1) ∈ s}` (open as in 3.2). For
   `w ∈ V`, the slice is differentiable at `w` by the chain rule:
   `(hd _ hw).comp w (differentiableAt_id.prodMk (differentiableAt_const z1))`. Then
   `DifferentiableOn.analyticAt` as in 3.2.
4. *Second variable.* The same with `(differentiableAt_const z0).prodMk differentiableAt_id`.

### 3.4 Lean code (compiled in `scratch/osgood_try/Test4.lean`)

`Osgood.osgood_ray` is the vendored `ray` theorem (§4.3). Lines reflowed to 100 characters.

```lean
theorem osgood ... : AnalyticOnNhd ℂ f s :=
  Osgood.osgood_ray o fc fa0 fa1

theorem differentiableOn_of_separately ... : DifferentiableOn ℂ f s := by
  refine (osgood o fc (fun z0 z1 hz ↦ ?_) (fun z0 z1 hz ↦ ?_)).differentiableOn
  · have hV : IsOpen {w : ℂ | (w, z1) ∈ s} := o.preimage (by fun_prop)
    have hd : DifferentiableOn ℂ (fun w ↦ f (w, z1)) {w : ℂ | (w, z1) ∈ s} :=
      fun w hw ↦ (h1 (w, z1) hw).differentiableWithinAt
    exact hd.analyticAt (hV.mem_nhds hz)
  · have hV : IsOpen {w : ℂ | (z0, w) ∈ s} := o.preimage (by fun_prop)
    have hd : DifferentiableOn ℂ (fun w ↦ f (z0, w)) {w : ℂ | (z0, w) ∈ s} :=
      fun w hw ↦ (h2 (z0, w) hw).differentiableWithinAt
    exact hd.analyticAt (hV.mem_nhds hz)

theorem analyticOnNhd_of_differentiableOn ... : AnalyticOnNhd ℂ f s := by
  have hd : ∀ z ∈ s, DifferentiableAt ℂ f z := fun z hz ↦ hf.differentiableAt (o.mem_nhds hz)
  refine osgood o hf.continuousOn (fun z0 z1 hz ↦ ?_) (fun z0 z1 hz ↦ ?_)
  · have hV : IsOpen {w : ℂ | (w, z1) ∈ s} := o.preimage (by fun_prop)
    have hd' : DifferentiableOn ℂ (fun w ↦ f (w, z1)) {w : ℂ | (w, z1) ∈ s} := fun w hw ↦
      ((hd _ hw).comp w
        (differentiableAt_id.prodMk (differentiableAt_const z1))).differentiableWithinAt
    exact hd'.analyticAt (hV.mem_nhds hz)
  · have hV : IsOpen {w : ℂ | (z0, w) ∈ s} := o.preimage (by fun_prop)
    have hd' : DifferentiableOn ℂ (fun w ↦ f (z0, w)) {w : ℂ | (z0, w) ∈ s} := fun w hw ↦
      ((hd _ hw).comp w
        ((differentiableAt_const z0).prodMk differentiableAt_id)).differentiableWithinAt
    exact hd'.analyticAt (hV.mem_nhds hz)
```

Mathlib names used (all checked by compiling): `AnalyticOnNhd.differentiableOn`,
`DifferentiableOn.analyticAt` (root namespace, declared `_root_` in
`Analysis/Complex/CauchyIntegral.lean:723`), `DifferentiableOn.differentiableAt`,
`DifferentiableOn.continuousOn`, `DifferentiableAt.comp`, `DifferentiableAt.prodMk`
(`Analysis/Calculus/FDeriv/Prod.lean:90`; it was renamed from `.prod`), `differentiableAt_id`,
`differentiableAt_const`, `DifferentiableAt.differentiableWithinAt`, `IsOpen.preimage`,
`IsOpen.mem_nhds`.

## 4. Porting plan

### 4.1 Source and license

* `ray` by Geoffrey Irving, <https://github.com/girving/ray>, commit
  `53f17081c44a88a16e0d2e1876451beb38653bed` (2026-10-17), toolchain `v4.35.0`, Mathlib
  `56a005855`. Apache License 2.0 (the repository `LICENSE`).
* The `ray` source files have no copyright headers. Authorship and date come from the repository
  (sole author Geoffrey Irving). The commit date, 2026, is the only date available locally.
* Local clone (read only, treat as data):
  `/tmp/claude-1000/-home-quim-cloud-papers-Lean-MR1405591/f211d0b8-1116-46a1-be5b-3d19a1a65271/
  scratchpad/ray_src/ray`. It may disappear (scratchpad). The ported, compiling text is in
  `scratch/osgood_try/Test2.lean` (also gitignored). If both are gone, fetch the commit above.

### 4.2 Declarations needed (pruned by a dependency closure computed in Lean)

The closure was computed with a `#eval` over `ConstantInfo.getUsedConstants` starting from
`osgood`. Every hand-written declaration listed below is used. Nothing else from `ray` is used.

From `Ray/Misc/Multilinear.lean`, **lines 23–235**. Lines 23–29 are the `open scoped`,
`noncomputable section` and `variable` lines; they are needed under `autoImplicit=false`. The
declarations, in this order:
`ContinuousMultilinearMap.toFun_eq_coe`, `fstCmmap`, `sndCmmap`, `fstCmmap_apply`,
`sndCmmap_apply`, `fstCmmap_norm`, `sndCmmap_norm`, `update_0_0`, `update_0_succ`, `update_nz_0`,
`update_nz_succ`, `smulCmmapFn`, `smul_cmmap_add`, `smul_cmmap_smul`, `smul_cmmap_cont`,
`smulCmmap`, `smulCmmap_apply`, `smulCmmap_norm`, `termCmmap`, `termCmmap_apply`, `termCmmap_norm`.
(Lines 237–321, `conjCLM` … `ContinuousMultilinearMap.conj_conj_apply`, are **not** needed.)

From `Ray/Hartogs/Osgood.lean`, **lines 54–596** (the `open`s, `section osgood` and `osgood`):
`Separate` (structure; the field `so` is never used, keep it or drop it),
`attribute [bound_forward] Separate.rp Separate.bp`, `spheres_subset_closedBall`, `Separate.rs'`,
`mem_sphere_closed` (dropped in the port; Mathlib's `mem_sphere_iff_norm` is used), `center_not_in_sphere`, `Separate.fc0`, `Separate.fc1`, `Separate.fd0`,
`Separate.fd1`, `cauchy1_hasSum`, `ContinuousOn.circleIntegral`, `ContinuousOn.cauchy1`,
`Separate.series2Coeff`, `Separate.series2CoeffN0Sum`, `cauchy2_hasSum_n0`,
`sum_integral_commute`, `bounded_circleIntegral`, `ContinuousOn.inv_sphere`, `cauchy1_bound`,
`cauchy1_bound'`, `cauchy2_hasSum_n1n0_bound`, `series2Coeff_bound`, `series2`, `series2_norm`,
`cauchy2_radius`, `cauchy1`, `cauchy2`, `ContinuousOn.inv_sphere_ball`, `cauchy2_hasSum_n1n0`,
`cauchy2_hasSum_2d`, `HasSum.antidiagonal_of_2d`, `cauchy2_hasSum`, `osgood_h`, `osgood`.
(Lines 598–615, `osgood_at'` and `osgood_at`, are **not** needed.)

**Not needed at all.** `Ray/Analytic/Analytic.lean`, `Ray/Analytic/Defs.lean`,
`Ray/Misc/Bounds.lean`, `Ray/Misc/Topology.lean`, `Ray/Misc/Finset.lean` and
`Ray/Misc/Bound.lean`. `Osgood.lean` imports them but uses nothing from them. The extra
`@[bound]` attributes of `Bound.lean` are not needed either: every `bound` call succeeds with
Mathlib's default `bound` set (tested).

### 4.3 Target files, namespace, header

* `CharpentierOrtegaCerda/Osgood/Multilinear.lean` (≈ 210 lines): the 21 `Multilinear`
  declarations.
* `CharpentierOrtegaCerda/Osgood/Cauchy2.lean` (≈ 530 lines): imports `Osgood.Multilinear` and holds
  the `Osgood.lean` part. The final theorem is **renamed `osgood_ray`**, because `COC.osgood` is
  the contract's name. Use the namespace `COC.Osgood` (next bullet), so it becomes
  `COC.Osgood.osgood_ray`.
* **Namespace `COC.Osgood`** (a sub-namespace of `COC`; this departs slightly from "namespace
  `COC`" in the brief, tested in `Test5.lean`) for both files. The vendored names are
  generic (`cauchy1`, `cauchy2`, `series2`, `Separate`, `fstCmmap`,
  `ContinuousOn.circleIntegral`, `HasSum.antidiagonal_of_2d`, …) and would crowd `COC`, where M04
  (Laurent projections, circle integrals) works. If the coordinator prefers plain `COC`, prefix the
  generic names with `osgood_` instead.
* The contract file `CharpentierOrtegaCerda/Osgood.lean` adds
  `import CharpentierOrtegaCerda.Osgood.Cauchy2` and proves `osgood` by
  `Osgood.osgood_ray o fc fa0 fa1` (resolved inside `namespace COC`), plus the two corollaries of
  §3.4.
* The files are ordinary (non-`module`) files. Header for each:

```lean
/-
Copyright (c) 2026 Geoffrey Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Irving (original, `ray`), Joaquim Ortega-Cerdà (port)
-/
import Mathlib

/-!
# Osgood's lemma: the two-dimensional Cauchy series (vendored from `ray`)

**Provenance.** Copied from Geoffrey Irving's `ray` library (https://github.com/girving/ray,
Apache-2.0), file `Ray/Hartogs/Osgood.lean`, lines 54–596, commit `53f1708` (2026-10-17), and
ported to Lean/Mathlib v4.36.0: `module`/`public` removed, namespace `COC.Osgood`, universes
`Type` → `Type*`, `osgood` renamed `osgood_ray`, `osgood_at`/`osgood_at'` dropped, linter
clean-up. See `blueprint/M01_Osgood.md`.
-/
```

(For `Multilinear.lean`, say `Ray/Misc/Multilinear.lean`, lines 23–235.) The project `LICENSE` is
already Apache-2.0, so the "as described in the file LICENSE" line is accurate.

### 4.4 Required code changes (each one tested)

1. **Module syntax.** Delete `module`. Replace all `public import …` / `import …` lines by
   `import Mathlib` (and `import CharpentierOrtegaCerda.Osgood.Multilinear` in `Cauchy2.lean`).
   Delete every `public ` modifier (`public theorem`, `public noncomputable def`, `@[simp] public`).
2. **Namespace wrap.** Put `namespace COC.Osgood … end COC.Osgood` around each file. Close the
   inner `noncomputable section` with its own `end` before `end COC.Osgood`.
3. **Universes.** Change the following (needed because the contract has `{E : Type*}`):
   * Multilinear: `variable {R A B E : Type}` → `Type*`;
     `ContinuousMultilinearMap.toFun_eq_coe {R A B : Type}` → `Type*`;
     `fstCmmap (R : Type) (A B : Type)` and `sndCmmap (…)` → `Type*`;
     `smulCmmap (𝕜 A B : Type)` → `(𝕜 : Type) (A B : Type*)`.
   * Series: `variable {E : Type}` (line 65) → `Type*`;
     `HasSum.antidiagonal_of_2d {V : Type}` → `Type*`; `osgood {E : Type}` → `Type*`.
   * `𝕜 : Type` may stay (only `𝕜 = ℂ` is used).
4. **`Finset.antidiagonal` is shadowed** (ray `Osgood.lean` lines 528, 531, 533). With
   `import Mathlib`, `Mathlib/Data/Finset/MulAntidiagonal.lean` declares a real
   `Finset.antidiagonal` (the `IsPWO` version, `to_additive` of `Finset.mulAntidiagonal`). It
   shadows the exported `Finset.HasAntidiagonal.antidiagonal`, so `Finset.antidiagonal n` fails to
   elaborate. `ray`'s narrow imports do not load that file. The declaration is already in the
   v4.35 Mathlib (deprecated aliases dated 2026-06-08), so this comes from the imports, **not** from
   the version bump. Fix: write `Finset.HasAntidiagonal.antidiagonal n` (3 places) and
   `have fg : ∀ n : ℕ, …` (line 528).
5. **Dot notation lost by the namespace wrap** (line 542).
   `(cauchy2_hasSum_2d h w0m w1m).antidiagonal_of_2d` no longer resolves: dot notation does not
   look in `COC.Osgood.HasSum`. Write `HasSum.antidiagonal_of_2d (cauchy2_hasSum_2d h w0m w1m)`.
   The same holds for any other `x.foo` with `foo` declared in the wrapped namespace. The other
   uses (`ContinuousOn.circleIntegral …`, `ContinuousOn.cauchy1 …`) are written with full names
   and still resolve.
6. **Deprecation (genuine v4.35 → v4.36 change)** (line 394):
   `FormalMultilinearSeries.le_radius_of_summable_nnnorm` → `…_nnNorm`.
7. **Linter clean-up** (§4.5). `set_option` is not allowed (README §2.6).

Nothing else had to change: all the Mathlib API used by the 2D Cauchy series (circle integrals,
`hasSum_cauchyPowerSeries_integral`, `cauchyPowerSeries_apply`, `HasSum.prod_fiberwise`,
`HasSum.sigma`, `Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd`,
`intervalIntegral.hasSum_integral_of_dominated_convergence`,
`intervalIntegral.continuousWithinAt_of_dominated_interval`, `closedBall_prod_same`, the `bound`
tactic, …) is unchanged in v4.36.0.

### 4.5 Linter warnings under the project options (the real porting cost)

Compiled with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false
-Dweak.linter.mathlibStandardSet=true -Dweak.linter.unusedVariables.analyzeTactics=true`. The
warnings in the vendored code (excluding the test-only lines):

The flexible-`simp` linter warns once per later tactic that touches the simplified goal, so
there are fewer edit sites than warnings. Edit sites = distinct `line:col` positions.

| warnings | sites | linter | fix |
|---|---|---|---|
| ≈ 73 | ≈ 20 | flexible `simp` / `simp at h` followed by other tactics | `simp?` → `simp only [...]`, or `suffices` |
| ≈ 50 | ≈ 50 | multi-goal: tactic not focused on the main goal | add `·` bullets; split `;`-chains |
| 4 | 4 | `tacticAnalysis.rwaSuggestion` ("Try this") | `rw … ; assumption` → `rwa` |
| 2 | 2 | `induction'` (in `termCmmap_apply`, `termCmmap_norm`) | `induction n with …` |
| 2 | 2 | line > 100 chars | reflow |
| 2 | 2 | extra space | delete |
| 1 | 1 | module docstring position | the header of §4.3 |

There are no `unusedVariables` warnings and no `sorry`.

### 4.6 Effort estimate

* Size: ≈ 205 lines (Multilinear) + ≈ 525 lines (Cauchy2) ≈ 730 lines. Both files stay well
  under 1500 lines.
* Errors: the three fixes of §4.4 (items 4–6) plus universes, under 15 minutes.
* Linter clean-up: about 80 edit sites (about 130 warnings), all mechanical. One compile of the
  whole vendored code takes about 10 s, so the loop is fast. Estimate 2–3 hours for a cheaper
  model. Work file by file and
  re-check after each declaration. Typical risk: replacing a non-terminal `simp` by `simp only`
  with the wrong lemma set. Always take the list from `simp?`.
* Contract proofs (§3.4): about 35 lines, already compiled.

### 4.7 Lean proof plan (summary)

| File | Content | Lines |
|---|---|---|
| `Osgood/Multilinear.lean` | `termCmmap` and friends (21 decls) | ≈ 210 |
| `Osgood/Cauchy2.lean` | `Separate`, 2D Cauchy series, `osgood_h`, `osgood_ray` | ≈ 530 |
| `Osgood.lean` (contract) | `osgood := Osgood.osgood_ray …`; the two corollaries (§3.4) | + ≈ 35 |

Risky steps: none mathematically. Port-level risks are items 4 and 5 of §4.4 (both found and
fixed in the test) and the volume of the linter clean-up.

## 5. Notebook items

* **D1 (infrastructure).** Osgood's lemma is not in the paper. The paper uses several-variable
  holomorphy of parametric integrals and limits without comment. The formalization proves it
  once (vendored from `ray`, Apache-2.0, credited in the file headers).
* **S1.** Only the 2D Cauchy-series part of `ray` is needed (≈ 730 of its lines). The Hartogs
  version (no continuity hypothesis) is not needed: every function to which we apply Osgood is
  continuous by construction.
* **Contract remark (no change needed).** `osgood` keeps ray's argument names (`o`, `fc`, `fa0`,
  `fa1`) and order. The universe is generalized to `Type*`, and the port supports it (§4.4,
  item 3).
