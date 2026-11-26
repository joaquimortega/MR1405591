# M02 — Holomorphic functions on polydiscs

Paper: none as such (infrastructure). The facts are used without proof on p. 344 (TeX 1108–1116,
end of the proof of Lemma 4: limits of solutions), p. 345 (TeX 1133–1135, §2.3: "choosing a
subsequence … we get a solution") and p. 345 (TeX 1155–1157, Proposition 2: "`1/h₂` is bounded in
a neighbourhood of `Tⁿ`, so finally `f = f₂ h/h₂` is a bounded holomorphic function").

Lean files:
* `CharpentierOrtegaCerda/Polydisc.lean`: the contract (coordinator-owned).
* `CharpentierOrtegaCerda/Polydisc/Slices.lean`: helpers, **created** (statements with `sorry`).
* `CharpentierOrtegaCerda/Polydisc/Harnack.lean`: helpers, **created** (statements with `sorry`).

Both helper files import only `CharpentierOrtegaCerda.Defs`. They build with
`lake build CharpentierOrtegaCerda.Polydisc.Slices CharpentierOrtegaCerda.Polydisc.Harnack`. They
are **not** in the root import file. The implementer adds
`import CharpentierOrtegaCerda.Polydisc.Slices` and `import CharpentierOrtegaCerda.Polydisc.Harnack`
to `Polydisc.lean`.

Depends on: M01 `COC.differentiableOn_of_separately`, and Mathlib (names in §3, all checked by
compiling).

**Overlap with M00 (`CharpentierOrtegaCerda/Basic.lean`, coordinator, written in parallel).**
It already has `isOpen_slice_fst/snd`, `differentiableOn_slice_fst/snd` (`DifferentiableOn`
versions for `ℂ`-valued `h`), `torus_subset_corner` and `mem_ball_zero_iff_prod`. They can shorten
the proofs below: `differentiableOn_slice_fst hi z.2` in 3.5, and `torus_subset_corner` in 3.4.
The helpers here do not clash with them. `differentiableAt_slice_fst/snd` are pointwise and
`E`-valued, so they are complementary. If `Polydisc.lean` imports `Basic.lean`, prefer the M00
names where they apply.

Used by:
* M08 (Lemma 4): `norm_le_of_forall_mem_torus`;
* M09 (Theorem 1′): `norm_le_of_forall_mem_torus`, `harnack_log_norm`,
  `exists_tendstoLocallyUniformlyOn_of_ultrafilter`,
  `differentiableOn_of_tendstoLocallyUniformlyOn`;
* M11 (§3): `norm_le_of_forall_mem_corner`, `norm_le_of_forall_mem_torus`.

**Verification status.** Every proof in §4 was compiled against Lean/Mathlib v4.36.0, both against
the contract statements and against the helper statements as they stand in the two new files. The
only `sorry` used was the contract's `differentiableOn_of_separately`, which M01 provides. Files:
`scratch/polydisc_try/T1.lean`, `T2.lean`, `T3.lean`, and the consolidated
`scratch/polydisc_try/Verify.lean`, which imports the new helper files. These are gitignored but
kept. With the project options (`weak.linter.mathlibStandardSet`, `unusedVariables`) the only
warnings are the unused `hr₁ hr₂` of the contract (§5, P2).

## 1. The paper

Not in the paper. In the paper:
* the maximum principle is used for psh functions on the closed bidisc (Lemma 4, `u^ε ≤ CM`,
  p. 343);
* weak limits of psh functions are used on pp. 344–345.

At the divisor level, these become, respectively:
* the maximum principle for holomorphic functions on a closed polydisc, with the torus as the
  distinguished boundary;
* Montel's theorem plus Harnack's inequality for `log |e_n|` (two-sided local bounds, so that
  the limit of `e_n` is zero-free; README §3.5).

## 2. Formal statements

### 2.1 Contract (verbatim from `CharpentierOrtegaCerda/Polydisc.lean`)

```lean
theorem norm_le_of_forall_mem_torus {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {r₁ r₂ : ℝ}
    (hsub : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ r₁ → ‖z.2‖ ≤ r₂ → z ∈ U) {C : ℝ}
    (hC : ∀ z ∈ torus r₁ r₂, ‖f z‖ ≤ C) {z : ℂ × ℂ} (hz₁ : ‖z.1‖ ≤ r₁) (hz₂ : ‖z.2‖ ≤ r₂) :
    ‖f z‖ ≤ C

theorem norm_le_of_forall_mem_corner {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r C : ℝ} (hC : ∀ z ∈ corner r, ‖f z‖ ≤ C) {z : ℂ × ℂ} (hz : z ∈ ball (0 : ℂ × ℂ) 1) :
    ‖f z‖ ≤ C

theorem differentiableOn_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hlim : TendstoLocallyUniformlyOn F f l U) :
    DifferentiableOn ℂ f U

theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter {ι : Type*} (𝒰 : Ultrafilter ι)
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {F : ι → ℂ × ℂ → ℂ} (hF : ∀ i, DifferentiableOn ℂ (F i) U)
    {M : ℂ × ℂ → ℝ} (hM : ContinuousOn M U) (hFM : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ M z) :
    ∃ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ M z) ∧
      TendstoLocallyUniformlyOn F f (𝒰 : Filter ι) U

theorem harnack_log_norm {e : ℂ × ℂ → ℂ} {R ρ B : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (he : DifferentiableOn ℂ e (ball 0 R)) (he0 : ∀ z ∈ ball (0 : ℂ × ℂ) R, e z ≠ 0)
    (hB : ∀ z ∈ ball (0 : ℂ × ℂ) R, Real.log ‖e z‖ ≤ B) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ × ℂ) ρ) :
    B - Real.log ‖e z‖ ≤ ((R + ρ) / (R - ρ)) ^ 2 * (B - Real.log ‖e 0‖)
```

**`norm_le_of_forall_mem_corner` is false as stated for `r ≥ 1`. It needs `(hr : r < 1)`; see
§5 P1.**

How each one formalizes what is used:
* `norm_le_of_forall_mem_torus`: maximum principle on a closed polydisc `D̄_{r₁} × D̄_{r₂}` with
  the torus `T_{r₁} × T_{r₂}`, the distinguished boundary.
* `norm_le_of_forall_mem_corner`: "bounded near `T²` ⇒ bounded on `D²`".
* `differentiableOn_of_tendstoLocallyUniformlyOn`: Weierstrass' theorem in two variables.
* `exists_tendstoLocallyUniformlyOn_of_ultrafilter`: Montel's theorem, in the ultrafilter form
  of `OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`.
* `harnack_log_norm`: Harnack's inequality for the nonnegative pluriharmonic function
  `B - log |e|`.

### 2.2 Helper statements (verbatim from the new files)

`CharpentierOrtegaCerda/Polydisc/Slices.lean`:

```lean
theorem differentiableAt_slice_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} {a b : ℂ} (hf : DifferentiableAt ℂ f (a, b)) :
    DifferentiableAt ℂ (fun w ↦ f (w, b)) a

theorem differentiableAt_slice_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → E} {a b : ℂ} (hf : DifferentiableAt ℂ f (a, b)) :
    DifferentiableAt ℂ (fun w ↦ f (a, w)) b

theorem norm_le_of_forall_mem_sphere_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {r C : ℝ}
    (hg : ∀ w : ℂ, ‖w‖ ≤ r → DifferentiableAt ℂ g w) (hC : ∀ w : ℂ, ‖w‖ = r → ‖g w‖ ≤ C)
    {w : ℂ} (hw : ‖w‖ ≤ r) : ‖g w‖ ≤ C

theorem norm_sub_le_of_ball {g : ℂ → ℂ} {c : ℂ} {r C : ℝ} (hr : 0 < r)
    (hg : ∀ w ∈ closedBall c (2 * r), DifferentiableAt ℂ g w)
    (hC : ∀ w ∈ closedBall c (2 * r), ‖g w‖ ≤ C) {a a' : ℂ} (ha : a ∈ ball c r)
    (ha' : a' ∈ ball c r) : ‖g a - g a'‖ ≤ C / r * ‖a - a'‖

theorem norm_sub_le_of_polydisc {g : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {x : ℂ × ℂ} {r C : ℝ} (hr : 0 < r)
    (hsub : closedBall x (2 * r) ⊆ U) (hC : ∀ y ∈ closedBall x (2 * r), ‖g y‖ ≤ C)
    {y y' : ℂ × ℂ} (hy : y ∈ ball x r) (hy' : y' ∈ ball x r) :
    ‖g y - g y'‖ ≤ 2 * (C / r) * ‖y - y'‖
```

`CharpentierOrtegaCerda/Polydisc/Harnack.lean`:

```lean
theorem harmonicOnNhd_const_sub_log_norm {g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) (hg0 : ∀ w ∈ V, g w ≠ 0) (B : ℝ) :
    InnerProductSpace.HarmonicOnNhd (fun w ↦ B - Real.log ‖g w‖) V

theorem harnack_disc {u : ℂ → ℝ} {R : ℝ} (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 R))
    (hu0 : ∀ w ∈ ball (0 : ℂ) R, 0 ≤ u w) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    u w ≤ (R + ‖w‖) / (R - ‖w‖) * u 0

theorem harnack_disc_of_norm_le {u : ℂ → ℝ} {R ρ : ℝ} (hρR : ρ < R)
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 R))
    (hu0 : ∀ w ∈ ball (0 : ℂ) R, 0 ≤ u w) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    u w ≤ (R + ρ) / (R - ρ) * u 0
```

## 3. Detailed proofs

Conventions. `ℂ × ℂ` has the sup norm, so:
* `Prod.norm_def : ‖x‖ = max ‖x.1‖ ‖x.2‖`;
* `norm_prod_le_iff : ‖x‖ ≤ r ↔ ‖x.1‖ ≤ r ∧ ‖x.2‖ ≤ r`;
* `ball_prod_same`, `closedBall_prod_same : closedBall x r ×ˢ closedBall y r = closedBall (x, y) r`.

A *slice* is `w ↦ f (w, b)` or `w ↦ f (a, w)`.

### 3.1 Helper: slices are differentiable (`differentiableAt_slice_fst/snd`)

1. `w ↦ (w, b)` is differentiable: `differentiableAt_id.prodMk (differentiableAt_const b)`
   (`DifferentiableAt.prodMk`, renamed from `.prod`).
2. Chain rule: `hf.comp a (that)`. The point `(id a, b)` is definitionally `(a, b)`.
   One line each.

### 3.2 Helper: maximum principle on a closed disc

(`norm_le_of_forall_mem_sphere_of_differentiableAt`)

1. Case `r = 0`. Then `‖w‖ ≤ 0`, so `‖w‖ = 0 = r` (`le_antisymm hw (norm_nonneg w)`). Apply `hC`.
2. Case `r ≠ 0`. Put `U = ball 0 r`. Mathlib (`Analysis/Normed/Module/RCLike/Real.lean`) gives
   `closure_ball 0 hr : closure (ball 0 r) = closedBall 0 r` and
   `frontier_ball 0 hr : frontier (ball 0 r) = sphere 0 r`.
3. `DiffContOnCl ℂ g (ball 0 r)`. By `DifferentiableOn.diffContOnCl`, it suffices to have `g`
   differentiable within the closure at each point. That point satisfies `‖z‖ ≤ r`
   (`mem_closedBall_zero_iff`), so use `(hg z _).differentiableWithinAt`.
4. Apply `Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd`
   (`Analysis/Complex/AbsMax.lean:404`; signature
   `(hU : IsBounded U) (hd : DiffContOnCl ℂ f U) (hC : ∀ z ∈ frontier U, ‖f z‖ ≤ C)
   (hz : z ∈ closure U) : ‖f z‖ ≤ C`). The frontier hypothesis is `hC` after
   `mem_sphere_zero_iff_norm`. The membership is `hw` after `mem_closedBall_zero_iff`.

### 3.3 `norm_le_of_forall_mem_torus`

Hypotheses as in §2.1. Fix `z` with `‖z.1‖ ≤ r₁`, `‖z.2‖ ≤ r₂`.

1. `hd`: for `‖a‖ ≤ r₁` and `‖b‖ ≤ r₂`, `f` is differentiable at `(a, b)`:
   `hf.differentiableAt (hU.mem_nhds (hsub (a, b) ha hb))`.
2. *First variable, on the boundary circle of the second.* For every `b` with `‖b‖ = r₂`, prove
   `‖f (z.1, b)‖ ≤ C`. Apply 3.2 to `g = fun w ↦ f (w, b)` with radius `r₁`:
   * differentiability: 3.1 (`differentiableAt_slice_fst (hd w b hw hb.le)`);
   * boundary bound: for `‖w‖ = r₁`, `(w, b) ∈ torus r₁ r₂` by definition (`⟨hw, hb⟩`), so `hC`;
   * point: `hz₁`.
3. *Second variable.* Apply 3.2 to `g = fun w ↦ f (z.1, w)` with radius `r₂`:
   * differentiability: `differentiableAt_slice_snd (hd z.1 w hz₁ hw)`;
   * boundary bound: step 2;
   * point: `hz₂`.
4. `f (z.1, z.2)` is `f z` definitionally.

`hr₁`, `hr₂` are not used (see §5 P2). `r_i = 0` is covered by the case split in 3.2.

### 3.4 `norm_le_of_forall_mem_corner` (with the added hypothesis `hr : r < 1`)

1. `hz` gives `‖z.1‖ < 1` and `‖z.2‖ < 1` (`mem_ball_zero_iff`, `Prod.norm_def`, `max_lt_iff`).
2. Let `m = max r (max ‖z.1‖ ‖z.2‖) < 1` and `t = (m + 1)/2`. Then:
   * `r < t`, `‖z.1‖ < t`, `‖z.2‖ < t`, `t < 1` (`linarith` with `le_max_left/right`);
   * `0 ≤ t`, from `‖z.1‖ < t`.
3. `torus t t ⊆ corner r`: if `‖w.1‖ = t` and `‖w.2‖ = t`, then `r < ‖w_i‖ < 1`.
4. Apply 3.3 with:
   * `U = ball 0 1` (`isOpen_ball`) and `r₁ = r₂ = t`;
   * `hsub`: if `‖w.i‖ ≤ t < 1` then `w ∈ ball 0 1`;
   * `hC`: step 3 and the hypothesis;
   * points: `h1t.le`, `h2t.le`.

Without `hr` the statement is false (§5 P1).

### 3.5 `differentiableOn_of_tendstoLocallyUniformlyOn`

1. *Continuity.* `TendstoLocallyUniformlyOn.continuousOn`
   (`Topology/UniformSpace/UniformApproximation.lean:105`). It wants
   `∃ᶠ i in l, ContinuousOn (F i) U` (**frequently**, not eventually). Use
   `(hF.mono fun i hi ↦ hi.continuousOn).frequently` (`[l.NeBot]`).
2. Apply `differentiableOn_of_separately hU hc` (M01). Two slice goals remain.
3. *First slice at `z ∈ U`.*
   1. Let `V = {w : ℂ | (w, z.2) ∈ U}`. It is open: `hU.preimage (by fun_prop)`.
   2. `TendstoLocallyUniformlyOn (fun i w ↦ F i (w, z.2)) (fun w ↦ f (w, z.2)) l V`:
      `hlim.comp (fun w ↦ (w, z.2)) (fun w hw ↦ hw) (by fun_prop)`
      (`TendstoLocallyUniformlyOn.comp`, `Topology/UniformSpace/LocallyUniformConvergence.lean:158`;
      the arguments are the map, `MapsTo` and `ContinuousOn`).
   3. Eventually the slices are differentiable on `V`:
      `hF.mono fun i hi ↦ hi.comp (by fun_prop) (fun w hw ↦ hw)` (`DifferentiableOn.comp`).
   4. One-variable Weierstrass, `TendstoLocallyUniformlyOn.differentiableOn`
      (`Analysis/Complex/LocallyUniformLimit.lean:136`, argument order
      `(hf : TendstoLocallyUniformlyOn …) (hF : ∀ᶠ …) (hU : IsOpen U)`), gives
      `DifferentiableOn ℂ (fun w ↦ f (w, z.2)) V`.
   5. `z.1 ∈ V` and `V` is open, so `.differentiableAt (hV.mem_nhds hz)`.
4. *Second slice.* The same with `V = {w | (z.1, w) ∈ U}`.

### 3.6 Helpers: Lipschitz bounds (`norm_sub_le_of_ball`, `norm_sub_le_of_polydisc`)

`norm_sub_le_of_ball` (one variable):
1. For `y ∈ ball c r`, `closedBall y r ⊆ closedBall c (2r)` (`dist_triangle`, `linarith`).
2. Cauchy estimate. For `y ∈ ball c r`, `‖deriv g y‖ ≤ C / r`, by
   `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd hbound`
   (`Analysis/Complex/Liouville.lean:79`), where:
   * `hd = DifferentiableOn.diffContOnCl_ball (U := closedBall c (2r)) (…) (step 1)`
     (`Analysis/Calculus/DiffContOnCl.lean:125`);
   * the sphere bound comes from `hC` and step 1.
3. Mean value inequality on the convex disc:
   `(convex_ball c r).norm_image_sub_le_of_norm_deriv_le hdiff hderiv ha' ha`
   (`Convex.norm_image_sub_le_of_norm_deriv_le`, `Analysis/Calculus/MeanValue.lean:750`). It
   gives `‖g a - g a'‖ ≤ C / r * ‖a - a'‖`.

`norm_sub_le_of_polydisc` (two variables). Write `y = (a, b)` and `y' = (a', b')`.
1. Memberships, via `ball_prod_same` and `closedBall_prod_same`:
   * `a, a' ∈ ball x.1 r` and `b, b' ∈ ball x.2 r`;
   * `(u, v) ∈ closedBall x (2r)` iff `u ∈ closedBall x.1 (2r)` and `v ∈ closedBall x.2 (2r)`.
2. The intermediate point `(a', b)` is in the polydisc **because it is a product**. This is why
   the sup norm is convenient.
3. `‖g (a, b) - g (a', b)‖ ≤ C/r ‖a - a'‖`: apply `norm_sub_le_of_ball` to `w ↦ g (w, b)`
   (differentiable by the chain rule, bounded by `hC`).
4. `‖g (a', b) - g (a', b')‖ ≤ C/r ‖b - b'‖`: likewise with `w ↦ g (a', w)`.
5. `‖a - a'‖ ≤ ‖y - y'‖` and `‖b - b'‖ ≤ ‖y - y'‖` (`norm_fst_le`, `norm_snd_le` applied to
   `y - y'`).
6. Triangle inequality (`norm_add_le`), then `gcongr` (it needs `0 ≤ C / r`, from
   `0 ≤ ‖g x‖ ≤ C`), then `ring`: `≤ 2 (C/r) ‖y - y'‖`.

### 3.7 `exists_tendstoLocallyUniformlyOn_of_ultrafilter` (Montel, two variables)

Adapted from `../MR1682065/OrtegaCerdaSeip/Bernstein/NormalFamily.lean`,
`OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`, lines 38–129 (same author, Apache-2.0;
itself a copy of `BOC.exists_holomorphic_clusterPt` of `../MR1340337`). Changes: the domain is
`ℂ × ℂ`, and the one-variable Cauchy estimate plus mean value step is replaced by
`norm_sub_le_of_polydisc` (Lipschitz constant `L = 2 (C/r)` instead of `C/r`). The rest is
identical.

1. *Pointwise limits.* For `z ∈ U`, the ultrafilter `map (F · z) 𝒰` lives on the compact
   `closedBall (0 : ℂ) (M z)`. `IsCompact.ultrafilter_le_nhds'` gives a limit `x` with
   `‖x‖ ≤ M z`. Use `choose!` to get `H`, `hHM`, `hHt`.
2. *Local uniformity.* Use `Metric.tendstoLocallyUniformlyOn_iff`. Fix `ε > 0` and `x ∈ U`.
   1. Pick `R` with `ball x R ⊆ U` and put `r = R/3`. Then `closedBall x (2r) ⊆ U` and
      `ball x r ⊆ U`.
   2. Let `C` bound `|M|` on `closedBall x (2r)` (`IsCompact.exists_bound_of_continuousOn`;
      `ℂ × ℂ` is proper). Then `C ≥ 0`, and `‖F i y‖ ≤ C` there for all `i`.
   3. `hlipF`: each `F i` is `L`-Lipschitz on `ball x r`, by `norm_sub_le_of_polydisc`.
      `hlipH`: so is `H`, as a pointwise limit (`le_of_tendsto` applied to
      `((hHt y).sub (hHt y')).norm`).
   4. Let `δ = ε / (3 (L + 1))`. Then `L δ ≤ ε/3` (`field_simp`, then `mul_le_of_le_one_right`).
   5. Take a finite `δ`-net `T` of `closedBall x (r/2)` (`finite_cover_balls_of_compact`). It lies
      in `ball x r`. Eventually along `𝒰`, `dist (H y) (F i y) < ε/3` for all `y ∈ T`
      (`Set.Finite.eventually_all`).
   6. For `y ∈ ball x (r/2)`, pick `y₀ ∈ T` with `‖y - y₀‖ < δ`. Then
      `dist (H y) (F i y) ≤ ε/3 + ε/3 + ε/3`, using `dist_triangle4` and `linarith`.
3. *Holomorphy of the limit.* Apply `differentiableOn_of_tendstoLocallyUniformlyOn hU
   (Eventually.of_forall hF) hTLU` (3.5). The ultrafilter is `NeBot` by instance.

### 3.8 Helpers for Harnack

`harmonicOnNhd_const_sub_log_norm`. For `w ∈ V`:
* `hg.analyticAt (hV.mem_nhds hw)` (one-variable `DifferentiableOn.analyticAt`);
* `AnalyticAt.harmonicAt_log_norm` (root namespace, `Analysis/InnerProductSpace/Harmonic/
  Constructions.lean:110`; conclusion `InnerProductSpace.HarmonicAt (Real.log ‖f ·‖) z`; needs
  `f z ≠ 0`);
* subtract from the constant: `(InnerProductSpace.harmonicAt_const B).sub …`
  (`Harmonic/Basic.lean:80`, `:119`). One term.

`harnack_disc`. Here `0 ≤ u` is harmonic on `D_R` and `|w| < R`.
1. *Fixed radius.* For `s ∈ (|w|, R)`:
   1. `HarmonicOnNhd u (closedBall 0 s)`, by `.mono (closedBall_subset_ball hs.2)`.
   2. Poisson: `Real.circleAverage (poissonKernel 0 w • u) 0 s = u w`, by
      `InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hus hwb`
      (`Analysis/Complex/Harmonic/Poisson.lean:92`; hypotheses: harmonic on the **closed** disc,
      `w ∈ ball 0 s`).
   3. Mean value: `Real.circleAverage u 0 s = u 0`, by
      `InnerProductSpace.HarmonicOnNhd.circleAverage_eq`
      (`Analysis/Complex/Harmonic/MeanValue.lean:67`). Its hypothesis is on
      `closedBall c |R|`, so rewrite `abs_of_pos hs0`.
   4. Kernel bound on `|z| = s`: `poissonKernel 0 w z ≤ (s + |w|)/(s - |w|)`. Rewrite with
      `poissonKernel_eq_re_herglotzRieszKernel`, `Function.comp_apply` and
      `herglotzRieszKernel_def`, then `simpa using re_herglotzRieszKernel_le hz hwb`
      (`Analysis/Complex/Poisson.lean:73, 39, 101`).
   5. `CircleIntegrable` side goals, via `ContinuousOn.circleIntegrable'` on `sphere 0 |s|`:
      * `u` is continuous there (`HarmonicOnNhd.continuousOn`);
      * `poissonKernel 0 w` is continuous there: rewrite it as `re ∘ herglotzRieszKernel 0 w`
        and use `Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere
        h)` (`Poisson.lean:147`; `h : w ∉ sphere 0 |s|`). **Do not** `unfold poissonKernel` and
        call `fun_prop`: it unfolds `‖·‖` down to Cauchy sequences and fails (tested).
   6. Monotonicity, `Real.circleAverage_mono` (`MeasureTheory/Integral/CircleAverage.lean:272`):
      pointwise `K z · u z ≤ c · u z`, because `u z ≥ 0`. Then pull the constant out with
      `Real.circleAverage_smul` and use step 3. Result:
      `u w ≤ (s + |w|)/(s - |w|) · u 0`.
2. *Limit `s → R⁻`.* `s ↦ (s + |w|)/(s - |w|) · u 0` is continuous at `R`, since `R - |w| ≠ 0`:
   `ContinuousAt.div` and `.mul`. Restrict to `𝓝[<] R` (`nhdsWithin_le_nhds`). Conclude with
   `ge_of_tendsto` (the `to_dual` of `le_of_tendsto`), with the eventual bound from step 1 via
   `Ioo_mem_nhdsLT hw`.

`harnack_disc_of_norm_le`. For `|w| ≤ ρ < R`:
1. Apply `harnack_disc` at `w`.
2. `(R + |w|)/(R - |w|) ≤ (R + ρ)/(R - ρ)`: `div_le_div_iff₀`, then
   `nlinarith [norm_nonneg w]`.
3. Multiply by `u 0 ≥ 0`.

### 3.9 `harnack_log_norm`

Let `u(a, b) = B - log ‖e (a, b)‖`. It is `≥ 0` on the polydisc by `hB`. Let `K = (R+ρ)/(R-ρ)`.
1. `hz` gives `‖z.1‖ ≤ ρ` and `‖z.2‖ ≤ ρ` (`mem_closedBall_zero_iff`, `norm_prod_le_iff`).
   `R > 0` (from `hρ`, `hρR`). `(a, b) ∈ ball 0 R` iff `a, b ∈ ball (0 : ℂ) R`.
2. *Harmonic slices.*
   * `w ↦ u (w, b)` is harmonic on `ball (0 : ℂ) R` for every `b ∈ ball 0 R`;
   * `w ↦ u (0, w)` is harmonic on `ball (0 : ℂ) R`.

   Use `harmonicOnNhd_const_sub_log_norm`, with slice differentiability from 3.1 and
   `he.differentiableAt (isOpen_ball.mem_nhds …)`, and zero-freeness from `he0`.
3. Harnack in `z₁` at fixed `z₂`: `u (z.1, z.2) ≤ K · u (0, z.2)` (`harnack_disc_of_norm_le`).
4. Harnack in `z₂` at `z₁ = 0`: `u (0, z.2) ≤ K · u (0, 0)`.
5. `K ≥ 0`, so `u z ≤ K (K u 0) = K² u 0` (`mul_le_mul_of_nonneg_left`, `Prod.zero_eq_mk`,
   `ring`).

The constant `((R+ρ)/(R-ρ))²` is exactly what the iteration gives. It is correct, though not
sharp.

## 4. Lean proof plan

### 4.1 Files and sizes

| File | Content | Lines |
|---|---|---|
| `Polydisc/Slices.lean` (created) | 3.1, 3.2, 3.6 | ≈ 110 with proofs |
| `Polydisc/Harnack.lean` (created) | 3.8 | ≈ 110 with proofs |
| `Polydisc.lean` (contract) | 3.3, 3.4, 3.5, 3.7, 3.9 + 2 imports | ≈ 300 with proofs |

Implementation order:
1. `Slices.lean`.
2. `Harnack.lean`.
3. In `Polydisc.lean`: torus, corner, limits, Harnack, then Montel.

Each step compiles in a few seconds.

### 4.2 Verified code (compiled; copy it, then reflow if needed)

`Polydisc/Slices.lean`:

```lean
theorem differentiableAt_slice_fst ... := by
  exact hf.comp a (differentiableAt_id.prodMk (differentiableAt_const b))

theorem differentiableAt_slice_snd ... := by
  exact hf.comp b ((differentiableAt_const a).prodMk differentiableAt_id)

theorem norm_le_of_forall_mem_sphere_of_differentiableAt ... := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hC w (le_antisymm hw (norm_nonneg w))
  have hd : DiffContOnCl ℂ g (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ (hg z ?_).differentiableWithinAt
    rw [closure_ball 0 hr, mem_closedBall_zero_iff] at hz
    exact hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun z hz ↦ ?_) ?_
  · rw [frontier_ball 0 hr, mem_sphere_zero_iff_norm] at hz
    exact hC z hz
  · rw [closure_ball 0 hr, mem_closedBall_zero_iff]
    exact hw

theorem norm_sub_le_of_ball ... := by
  have hsub : ∀ y ∈ ball c r, closedBall y r ⊆ closedBall c (2 * r) := by
    intro y hy w hw
    rw [mem_closedBall] at hw ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle w y c]
  have hderiv : ∀ y ∈ ball c r, ‖deriv g y‖ ≤ C / r := by
    intro y hy
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ (fun w hw ↦
      hC w (hsub y hy (sphere_subset_closedBall hw)))
    exact DifferentiableOn.diffContOnCl_ball (U := closedBall c (2 * r))
      (fun w hw ↦ (hg w hw).differentiableWithinAt) (hsub y hy)
  exact (convex_ball c r).norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ hg y (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy))
    hderiv ha' ha

theorem norm_sub_le_of_polydisc ... := by
  have hmem : ∀ a b : ℂ, a ∈ closedBall x.1 (2 * r) → b ∈ closedBall x.2 (2 * r) →
      (a, b) ∈ closedBall x (2 * r) := fun a b ha hb ↦ by
    rw [← closedBall_prod_same]; exact ⟨ha, hb⟩
  have hball : ∀ p : ℂ × ℂ, p ∈ ball x r → p.1 ∈ ball x.1 r ∧ p.2 ∈ ball x.2 r := fun p hp ↦ by
    rw [← ball_prod_same] at hp; exact hp
  have hcl : ∀ {c : ℂ} {w : ℂ}, w ∈ ball c r → w ∈ closedBall c (2 * r) := fun hw ↦
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw
  have hdiff : ∀ p ∈ closedBall x (2 * r), DifferentiableAt ℂ g p := fun p hp ↦
    hg.differentiableAt (hU.mem_nhds (hsub hp))
  obtain ⟨hy1, hy2⟩ := hball y hy
  obtain ⟨hy1', hy2'⟩ := hball y' hy'
  have e1 : ‖g (y.1, y.2) - g (y'.1, y.2)‖ ≤ C / r * ‖y.1 - y'.1‖ :=
    norm_sub_le_of_ball (g := fun w ↦ g (w, y.2)) hr
      (fun w hw ↦ (hdiff _ (hmem w y.2 hw (hcl hy2))).comp w
        (differentiableAt_id.prodMk (differentiableAt_const _)))
      (fun w hw ↦ hC _ (hmem w y.2 hw (hcl hy2))) hy1 hy1'
  have e2 : ‖g (y'.1, y.2) - g (y'.1, y'.2)‖ ≤ C / r * ‖y.2 - y'.2‖ :=
    norm_sub_le_of_ball (g := fun w ↦ g (y'.1, w)) hr
      (fun w hw ↦ (hdiff _ (hmem y'.1 w (hcl hy1') hw)).comp w
        ((differentiableAt_const _).prodMk differentiableAt_id))
      (fun w hw ↦ hC _ (hmem y'.1 w (hcl hy1') hw)) hy2 hy2'
  have hC0 : 0 ≤ C / r := by
    have := hC x (mem_closedBall_self (by linarith))
    exact div_nonneg ((norm_nonneg _).trans this) hr.le
  have n1 : ‖y.1 - y'.1‖ ≤ ‖y - y'‖ := norm_fst_le (y - y')
  have n2 : ‖y.2 - y'.2‖ ≤ ‖y - y'‖ := norm_snd_le (y - y')
  calc ‖g y - g y'‖ = ‖(g (y.1, y.2) - g (y'.1, y.2)) + (g (y'.1, y.2) - g (y'.1, y'.2))‖ := by
        congr 1; abel
    _ ≤ C / r * ‖y.1 - y'.1‖ + C / r * ‖y.2 - y'.2‖ := (norm_add_le _ _).trans (add_le_add e1 e2)
    _ ≤ C / r * ‖y - y'‖ + C / r * ‖y - y'‖ := by gcongr
    _ = 2 * (C / r) * ‖y - y'‖ := by ring
```

`Polydisc/Harnack.lean`:

```lean
theorem harmonicOnNhd_const_sub_log_norm ... := fun w hw ↦
  (InnerProductSpace.harmonicAt_const B).sub
    ((hg.analyticAt (hV.mem_nhds hw)).harmonicAt_log_norm (hg0 w hw))

theorem harnack_disc ... := by
  rw [mem_ball_zero_iff] at hw
  have key : ∀ s ∈ Ioo ‖w‖ R, u w ≤ (s + ‖w‖) / (s - ‖w‖) * u 0 := by
    intro s hs
    have hs0 : 0 < s := (norm_nonneg w).trans_lt hs.1
    have hcl : closedBall (0 : ℂ) s ⊆ ball 0 R := closedBall_subset_ball hs.2
    have hus : InnerProductSpace.HarmonicOnNhd u (closedBall 0 s) := hu.mono hcl
    have hwb : w ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 hs.1
    have hP := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hus hwb
    have hM : Real.circleAverage u 0 s = u 0 :=
      InnerProductSpace.HarmonicOnNhd.circleAverage_eq (R := s) (c := 0)
        (by rwa [abs_of_pos hs0])
    have hcont : ContinuousOn u (sphere 0 |s|) :=
      hus.continuousOn.mono (by rw [abs_of_pos hs0]; exact sphere_subset_closedBall)
    have hKcont : ContinuousOn (poissonKernel 0 w) (sphere 0 |s|) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      refine Complex.continuous_re.comp_continuousOn
        (continuousOn_herglotzRieszKernel_sphere fun h ↦ ?_)
      rw [abs_of_pos hs0, mem_sphere_zero_iff_norm] at h
      exact absurd h (ne_of_lt hs.1)
    calc u w = Real.circleAverage (poissonKernel 0 w • u) 0 s := hP.symm
      _ ≤ Real.circleAverage (((s + ‖w‖) / (s - ‖w‖)) • u) 0 s := by
        apply Real.circleAverage_mono
        · exact (hKcont.smul hcont).circleIntegrable'
        · exact (continuousOn_const.smul hcont).circleIntegrable'
        intro z hz
        rw [abs_of_pos hs0] at hz
        have hzR : z ∈ ball (0 : ℂ) R := hcl (sphere_subset_closedBall hz)
        have hK : poissonKernel 0 w z ≤ (s + ‖w‖) / (s - ‖w‖) := by
          rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
            herglotzRieszKernel_def]
          simpa using re_herglotzRieszKernel_le hz hwb
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hK (hu0 z hzR)
      _ = (s + ‖w‖) / (s - ‖w‖) * u 0 := by
        rw [Real.circleAverage_smul, hM, smul_eq_mul]
  have hcont : ContinuousAt (fun s ↦ (s + ‖w‖) / (s - ‖w‖) * u 0) R :=
    ((continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.2 (ne_of_gt hw))).mul continuousAt_const
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio R))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hw] with s hs
  exact key s hs

theorem harnack_disc_of_norm_le ... := by
  have hwR : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hw.trans_lt hρR)
  refine (harnack_disc hu hu0 hwR).trans (mul_le_mul_of_nonneg_right ?_ (hu0 0 (mem_ball_self
    ((norm_nonneg w).trans_lt (mem_ball_zero_iff.1 hwR)))))
  have h1 : 0 < R - ρ := by linarith
  have h2 : 0 < R - ‖w‖ := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [norm_nonneg w]
```

`Polydisc.lean` (contract proofs; `corner` shown with the proposed `hr`):

```lean
theorem norm_le_of_forall_mem_torus ... := by
  have hd : ∀ a b : ℂ, ‖a‖ ≤ r₁ → ‖b‖ ≤ r₂ → DifferentiableAt ℂ f (a, b) := fun a b ha hb ↦
    hf.differentiableAt (hU.mem_nhds (hsub (a, b) ha hb))
  have h1 : ∀ b : ℂ, ‖b‖ = r₂ → ‖f (z.1, b)‖ ≤ C := fun b hb ↦
    norm_le_of_forall_mem_sphere_of_differentiableAt (g := fun w ↦ f (w, b))
      (fun w hw ↦ differentiableAt_slice_fst (hd w b hw hb.le))
      (fun w hw ↦ hC (w, b) ⟨hw, hb⟩) hz₁
  exact norm_le_of_forall_mem_sphere_of_differentiableAt (g := fun w ↦ f (z.1, w))
    (fun w hw ↦ differentiableAt_slice_snd (hd z.1 w hz₁ hw)) h1 hz₂

theorem norm_le_of_forall_mem_corner ... (hr : r < 1) ... := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz
  set t := (max r (max ‖z.1‖ ‖z.2‖) + 1) / 2 with ht
  have hm : max r (max ‖z.1‖ ‖z.2‖) < 1 := max_lt hr (max_lt hz.1 hz.2)
  have hrt : r < t := by have := le_max_left r (max ‖z.1‖ ‖z.2‖); linarith
  have h1t : ‖z.1‖ < t := by
    have := (le_max_left ‖z.1‖ ‖z.2‖).trans (le_max_right r _); linarith
  have h2t : ‖z.2‖ < t := by
    have := (le_max_right ‖z.1‖ ‖z.2‖).trans (le_max_right r _); linarith
  have ht1 : t < 1 := by linarith
  refine norm_le_of_forall_mem_torus isOpen_ball hf (fun w hw1 hw2 ↦ ?_)
    (fun w hw ↦ hC w ?_) h1t.le h2t.le
  · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨hw1.trans_lt ht1, hw2.trans_lt ht1⟩
  · obtain ⟨hw1, hw2⟩ := hw
    exact ⟨hw1 ▸ hrt, hw1 ▸ ht1, hw2 ▸ hrt, hw2 ▸ ht1⟩

theorem differentiableOn_of_tendstoLocallyUniformlyOn ... := by
  have hc : ContinuousOn f U :=
    hlim.continuousOn (hF.mono fun i hi ↦ hi.continuousOn).frequently
  refine differentiableOn_of_separately hU hc (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · set V : Set ℂ := {w | (w, z.2) ∈ U}
    have hV : IsOpen V := hU.preimage (by fun_prop)
    have hlimV : TendstoLocallyUniformlyOn (fun i w ↦ F i (w, z.2)) (fun w ↦ f (w, z.2)) l V :=
      hlim.comp (fun w ↦ (w, z.2)) (fun w hw ↦ hw) (by fun_prop)
    have hFV : ∀ᶠ i in l, DifferentiableOn ℂ (fun w ↦ F i (w, z.2)) V := hF.mono fun i hi ↦
      hi.comp (by fun_prop) (fun w hw ↦ hw)
    exact (hlimV.differentiableOn hFV hV).differentiableAt (hV.mem_nhds hz)
  · set V : Set ℂ := {w | (z.1, w) ∈ U}
    have hV : IsOpen V := hU.preimage (by fun_prop)
    have hlimV : TendstoLocallyUniformlyOn (fun i w ↦ F i (z.1, w)) (fun w ↦ f (z.1, w)) l V :=
      hlim.comp (fun w ↦ (z.1, w)) (fun w hw ↦ hw) (by fun_prop)
    have hFV : ∀ᶠ i in l, DifferentiableOn ℂ (fun w ↦ F i (z.1, w)) V := hF.mono fun i hi ↦
      hi.comp (by fun_prop) (fun w hw ↦ hw)
    exact (hlimV.differentiableOn hFV hV).differentiableAt (hV.mem_nhds hz)

theorem harnack_log_norm ... := by
  rw [mem_closedBall_zero_iff, norm_prod_le_iff] at hz
  have hmem : ∀ a b : ℂ, a ∈ ball (0 : ℂ) R → b ∈ ball (0 : ℂ) R → (a, b) ∈ ball (0 : ℂ × ℂ) R :=
    fun a b ha hb ↦ by
      rw [mem_ball_zero_iff] at ha hb ⊢
      rw [Prod.norm_def, max_lt_iff]; exact ⟨ha, hb⟩
  have hball : IsOpen (ball (0 : ℂ) R) := isOpen_ball
  have hR : 0 < R := hρ.trans_lt hρR
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hz2 : z.2 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hz.2.trans_lt hρR)
  have hsl1 : ∀ b ∈ ball (0 : ℂ) R, InnerProductSpace.HarmonicOnNhd
      (fun w ↦ B - Real.log ‖e (w, b)‖) (ball 0 R) := fun b hb ↦
    harmonicOnNhd_const_sub_log_norm hball
      (fun w hw ↦ (differentiableAt_slice_fst ((he _ (hmem w b hw hb)).differentiableAt
        (isOpen_ball.mem_nhds (hmem w b hw hb)))).differentiableWithinAt)
      (fun w hw ↦ he0 _ (hmem w b hw hb)) B
  have hsl2 : InnerProductSpace.HarmonicOnNhd (fun w ↦ B - Real.log ‖e (0, w)‖) (ball 0 R) :=
    harmonicOnNhd_const_sub_log_norm hball
      (fun w hw ↦ (differentiableAt_slice_snd ((he _ (hmem 0 w h0 hw)).differentiableAt
        (isOpen_ball.mem_nhds (hmem 0 w h0 hw)))).differentiableWithinAt)
      (fun w hw ↦ he0 _ (hmem 0 w h0 hw)) B
  have hpos : ∀ a b : ℂ, a ∈ ball (0 : ℂ) R → b ∈ ball (0 : ℂ) R → 0 ≤ B - Real.log ‖e (a, b)‖ :=
    fun a b ha hb ↦ sub_nonneg.2 (hB _ (hmem a b ha hb))
  set K := (R + ρ) / (R - ρ)
  have hK : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  have s1 : B - Real.log ‖e (z.1, z.2)‖ ≤ K * (B - Real.log ‖e (0, z.2)‖) :=
    harnack_disc_of_norm_le hρR (hsl1 z.2 hz2) (fun w hw ↦ hpos w z.2 hw hz2) hz.1
  have s2 : B - Real.log ‖e (0, z.2)‖ ≤ K * (B - Real.log ‖e (0, 0)‖) :=
    harnack_disc_of_norm_le hρR hsl2 (fun w hw ↦ hpos 0 w h0 hw) hz.2
  calc B - Real.log ‖e z‖ = B - Real.log ‖e (z.1, z.2)‖ := rfl
    _ ≤ K * (B - Real.log ‖e (0, z.2)‖) := s1
    _ ≤ K * (K * (B - Real.log ‖e (0, 0)‖)) := mul_le_mul_of_nonneg_left s2 hK
    _ = K ^ 2 * (B - Real.log ‖e 0‖) := by rw [Prod.zero_eq_mk]; ring
```

Montel (`exists_tendstoLocallyUniformlyOn_of_ultrafilter`). This is lines 43–129 of
`../MR1682065/OrtegaCerdaSeip/Bernstein/NormalFamily.lean` with these changes:
* the block `hderiv` / `hlipF` (lines 66–83 there) is replaced by `hFC` and `hlipF`, which use
  `norm_sub_le_of_polydisc` with constant `L = 2 (C/r)`;
* `C / r` becomes `L` in `hlipH`, `e1`, `e3`, `δ` and `hLδ`;
* the last line uses the two-variable limit theorem, called by its full name (§5 P3).

Add a provenance line to the docstring: "adapted from
`OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter` (`../MR1682065/OrtegaCerdaSeip/Bernstein/
NormalFamily.lean`), namespace `OCS` → `COC`, `ℂ` → `ℂ × ℂ`". The code below compiled with the
project options and no warnings.

```lean
theorem exists_tendstoLocallyUniformlyOn_of_ultrafilter ... := by
  classical
  have hlim : ∀ z ∈ U, ∃ x : ℂ, ‖x‖ ≤ M z ∧ Tendsto (fun i ↦ F i z) (𝒰 : Filter ι) (𝓝 x) := by
    intro z hz
    obtain ⟨x, hx, hle⟩ := (isCompact_closedBall (0 : ℂ) (M z)).ultrafilter_le_nhds'
      (Ultrafilter.map (fun i ↦ F i z) 𝒰)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i ↦ by
        simpa [mem_closedBall_zero_iff] using hFM i z hz))
    exact ⟨x, by simpa [mem_closedBall_zero_iff] using hx, hle⟩
  choose! H hHM hHt using hlim
  have hTLU : TendstoLocallyUniformlyOn F H (𝒰 : Filter ι) U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
    set r := R / 3 with hrdef
    have hr : 0 < r := by positivity
    have hcl : closedBall x (2 * r) ⊆ U :=
      (closedBall_subset_ball (by rw [hrdef]; linarith)).trans hRU
    have hbr : ball x r ⊆ U := (ball_subset_ball (by rw [hrdef]; linarith)).trans hRU
    obtain ⟨C, hC⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn (hM.mono hcl)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (mem_closedBall_self (by positivity)))
    set L := 2 * (C / r)
    have hL : 0 ≤ L := by positivity
    have hFC : ∀ i, ∀ y ∈ closedBall x (2 * r), ‖F i y‖ ≤ C := fun i y hy ↦
      (hFM i y (hcl hy)).trans ((le_abs_self _).trans (by simpa using hC y hy))
    have hlipF : ∀ i, ∀ y ∈ ball x r, ∀ y' ∈ ball x r, ‖F i y - F i y'‖ ≤ L * ‖y - y'‖ :=
      fun i y hy y' hy' ↦ norm_sub_le_of_polydisc hU (hF i) hr hcl (hFC i) hy hy'
    have hlipH : ∀ y ∈ ball x r, ∀ y' ∈ ball x r, ‖H y - H y'‖ ≤ L * ‖y - y'‖ := by
      intro y hy y' hy'
      have ht := ((hHt y (hbr hy)).sub (hHt y' (hbr hy'))).norm
      exact le_of_tendsto ht (Filter.Eventually.of_forall fun i ↦ hlipF i y hy y' hy')
    set δ := ε / (3 * (L + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hLδ : L * δ ≤ ε / 3 := by
      have e : L * δ = ε / 3 * (L / (L + 1)) := by
        rw [hδdef]; field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    obtain ⟨T, hTs, hTf, hcover⟩ :=
      finite_cover_balls_of_compact (isCompact_closedBall x (r / 2)) hδ
    have hTr : ∀ y ∈ T, y ∈ ball x r := fun y hy ↦
      closedBall_subset_ball (by linarith) (hTs hy)
    have hev : ∀ᶠ i in (𝒰 : Filter ι), ∀ y ∈ T, dist (H y) (F i y) < ε / 3 := by
      rw [hTf.eventually_all]
      intro y hy
      filter_upwards [Metric.tendsto_nhds.1 (hHt y (hbr (hTr y hy))) (ε / 3) (by positivity)]
        with i hi
      rwa [dist_comm]
    refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), ?_⟩
    filter_upwards [hev] with i hi y hy
    obtain ⟨y₀, hy₀T, hyy₀⟩ : ∃ y₀ ∈ T, y ∈ ball y₀ δ := by
      simpa using hcover (ball_subset_closedBall hy)
    have hyr : y ∈ ball x r := ball_subset_ball (by linarith) hy
    have hy₀r := hTr y₀ hy₀T
    have hd : ‖y - y₀‖ < δ := by rw [← dist_eq_norm]; exact hyy₀
    have hd' : ‖y₀ - y‖ < δ := by rw [norm_sub_rev]; exact hd
    have e1 : dist (H y) (H y₀) ≤ ε / 3 := by
      rw [dist_eq_norm]
      calc ‖H y - H y₀‖ ≤ L * ‖y - y₀‖ := hlipH y hyr y₀ hy₀r
        _ ≤ L * δ := by gcongr
        _ ≤ ε / 3 := hLδ
    have e3 : dist (F i y₀) (F i y) ≤ ε / 3 := by
      rw [dist_eq_norm]
      calc ‖F i y₀ - F i y‖ ≤ L * ‖y₀ - y‖ := hlipF i y₀ hy₀r y hyr
        _ ≤ L * δ := by gcongr
        _ ≤ ε / 3 := hLδ
    have e2 := hi y₀ hy₀T
    calc dist (H y) (F i y) ≤ dist (H y) (H y₀) + dist (H y₀) (F i y₀) + dist (F i y₀) (F i y) :=
          dist_triangle4 _ _ _ _
      _ < ε := by linarith
  exact ⟨H, differentiableOn_of_tendstoLocallyUniformlyOn hU
    (Filter.Eventually.of_forall hF) hTLU, hHM, hTLU⟩
```

### 4.3 Risky steps (all resolved in the compiled drafts)

* **Harnack (`harnack_disc`).** Three traps:
  * the Poisson formula needs the **closed** disc, hence the radius `s < R` and the limit
    `s → R⁻` (3.8, step 2);
  * the mean value theorem is stated on `closedBall c |R|`, hence `abs_of_pos`;
  * continuity of `poissonKernel` must go through `re ∘ herglotzRieszKernel`, because
    `unfold poissonKernel; fun_prop` fails.
* **`TendstoLocallyUniformlyOn.continuousOn`** takes `∃ᶠ`, not `∀ᶠ` (`.frequently`).
* **Dot notation for `COC`-namespaced lemmas** does not resolve: use full names (§5 P3).
* **Names**:
  * `DifferentiableAt.prodMk` (not `.prod`);
  * `InnerProductSpace.HarmonicOnNhd.…` and `InnerProductSpace.harmonicAt_const` are
    namespaced, but `AnalyticAt.harmonicAt_log_norm` and `DifferentiableOn.analyticAt` are in the
    root namespace;
  * `closure_ball` and `frontier_ball` need `r ≠ 0`.

## 5. Notebook items and contract problems

* **P1 (contract statement false).** `norm_le_of_forall_mem_corner` is **false for `r ≥ 1`**.
  Then `corner r = ∅`, so `hC` is vacuous. Counterexample: `f = 1`, `r = 1`, `C = 0`,
  `z = 0`. **Proposed fix:** add `(hr : r < 1)` after `{r C : ℝ}`. This is what the proof in 3.4
  uses (compiled). Downstream uses (M11: `rudin` has `hr : r < 1`; `prop2_core`) have it.
* **P2 (unused hypotheses ⇒ linter warning).** In `norm_le_of_forall_mem_torus`, `hr₁ : 0 ≤ r₁`
  and `hr₂ : 0 ≤ r₂` are not used by the proof. They follow from `hz₁`, `hz₂`, and `r_i = 0` is
  handled inside 3.2. The project's `unusedVariables` linter flags them ("Variable name `hr₁` is
  not explicitly referenced", observed). **Proposed fix:** delete them. Alternatively keep them
  and accept the warning; using them artificially is not acceptable style.
  If they are deleted, the corner proof (3.4, §4.2) loses its arguments `ht0 ht0` in the call
  `norm_le_of_forall_mem_torus isOpen_ball hf ht0 ht0 …`. Any caller written in parallel (M08,
  M09, M11) must drop them as well.
* **P3 (awkward name).** `COC.differentiableOn_of_tendstoLocallyUniformlyOn` cannot be used
  with dot notation (`hlim.differentiableOn_prod hU hF` fails with "Invalid field", observed).
  Lean looks up `differentiableOn_of_tendstoLocallyUniformlyOn` only in the root namespace. It
  works when called by its full name inside `namespace COC`. **Proposed fix (optional):** rename it
  to `COC.differentiableOn_of_tendstoLocallyUniformlyOn` (a plain name, no false promise of dot
  notation). Avoid `_root_`, which could clash with future Mathlib.
* **P4 (redundant hypothesis, harmless).** In `harnack_log_norm`, `hρ : 0 ≤ ρ` follows from `hz`
  (`0 ≤ ‖z‖ ≤ ρ`). The proof in 3.9 uses it (to get `R > 0`), so it does not trigger the linter.
  Keep it.
* **P5 (optional generalization, not needed).** `norm_le_of_forall_mem_torus` holds without
  `hU : IsOpen U`: `DiffContOnCl` only needs differentiability within the closed polydisc. All
  callers have open `U`, so keep it.
* **Page check (PDF render, pages 18–19).** The end of the proof of Lemma 4 (weak limit, "`v ≤ M`
  follows from the submean-value property") is on **p. 344**. §2.3 "End of the proof of
  Theorem 1′" and the proof of Proposition 2 ("`1/h₂` is bounded in a neighbourhood of `Tⁿ`")
  are on **p. 345**. README "Where the statements are" puts §2.3 on p. 344, which is off by one
  (`fixed/SOURCE_DIFFERENCES.md` has it right).
* **Harnack constant.** `((R + ρ)/(R - ρ))²` is correct. It is the one-variable constant
  iterated, once in `z₁` at fixed `z₂` and once in `z₂` at `z₁ = 0`. The statement is for equal
  radii centred at `0`. M09 needs it on `D_{r_m} × D_{r_m}` with `r_m = min(r¹_m, r²_m) → 1`.
  That suffices, since every compact subset of `D²` lies in some `closedBall 0 ρ`, `ρ < 1`.
* **S1.** Montel is proved by direct equicontinuity (Cauchy estimates one variable at a time on
  polydiscs) and finite nets, not via Arzelà–Ascoli. This is the same argument as the
  one-variable companion lemma.
* **D1.** The maximum principle is used in its distinguished-boundary form (torus), not on the
  topological boundary. Mathlib's `Complex.norm_le_of_forall_mem_frontier_norm_le` would work on
  `ℂ × ℂ` directly but only gives the topological boundary.

## Implementation notes

All `sorry`s of `Polydisc.lean`, `Polydisc/Slices.lean` and `Polydisc/Harnack.lean` are proved from the
compiled drafts, adapted to the frozen contract: `norm_le_of_forall_mem_torus` has no `hr₁ hr₂`
(the corner proof no longer passes `ht0`), `norm_le_of_forall_mem_corner` has `hr : r < 1`, and the
limit lemma is `COC.differentiableOn_of_tendstoLocallyUniformlyOn` (the proof is inlined, using
`differentiableOn_of_separately`; Montel calls it). No helper declarations were added beyond the
scaffold's; no other deviation from the doc.
