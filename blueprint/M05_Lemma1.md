# M05 — Lemma 1

Paper: Lemma 1 and its proof, p. 331 (PDF page 5), TeX `literature/charpen.tex` lines 310–352 (label `RuZa`).
Lean file: `CharpentierOrtegaCerda/Lemma1.lean`.
Depends on: M00 (`Defs.lean`: `torus`, `zeroCount`, `IsRadiusCurve`, `AvoidsTori`; `Basic.lean`: `mem_torus`,
`torus_subset_ball`, `differentiableOn_comp_swap`, `preimage_swap_ball`), M03 (`COC.eventually_zeroCount_eq`).
Used by: M06 (`COC.exists_counts_on_tori`, `COC.differentiableOn_comp_swap_ball`, hence `COC.lemma2`), M10
(`COC.theorem1`, hypothesis (b) of Theorem 1′).

## 1. The paper's statement and proof

Quoted from the TeX (lines 310–352) and checked against the PDF render of p. 331. The printed text agrees with the
TeX except that the printed version capitalises "Theorem 1" (`fixed/SOURCE_DIFFERENCES.md`, §2).

> **Lemma 1.** *Under the hypothesis of Theorem 1, there exist two constants `M > 0, N > 0` such that for all
> `t ∈ [0,1)`, there is a neighbourhood `ϑ_t` of `T_{η₁(t)} × T_{η₂(t)} = {(z₁,z₂) ∈ D² / |z₁| = η₁(t), |z₂| = η₂(t)}`
> with*
> `∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂) = M,   ∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂) = N,   ∀ (z₁, z₂) ∈ ϑ_t.`   (TeX 310–321)

> *Proof.* As `E` is a divisor in `D²`, there is an holomorphic function `h`, such that defines `E`, i.e.
> `i∂∂̄ log |h| = θ`. Let `n₁(z₁, t)` be the number of zeros of `h` in the disc `{ξ₁ = z₁, |ξ₂| < η₂(t)}`. By the
> argument principle
> `n₁(z₁, t) = (1/2πi) ∫_{|ξ₂|=η₂(t)} h_{z₂}(z₁, ξ₂)/h(z₁, ξ₂) dξ₂ = ∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂).`   (TeX 325–331)
> Similarly if `n₂(x₂, t)` [sic], `z₂ ∈ D`, is the number of zeros of `h` in the disc `{|ξ₁| < η₁(t), ξ₂ = z₂}` then
> `n₂(z₂, t) = (1/2πi) ∫_{|ξ₁|=η₁(t)} h_{z₁}(ξ₁, z₂)/h(ξ₁, z₂) dξ₁ = ∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂).`   (TeX 333–339)
> We choose `ϑ_t` such that the support of `θ` does not intersect it. As long as `(z₁, z₂) ∈ ϑ_t`, both functions
> `n₁(z₁, t)` and `n₂(z₂, t)` are continuous in `z_i` and in `t` because `h(ξ₁, ξ₂) ≠ 0` when `(ξ₁, ξ₂) ∈ ϑ_t` for any
> `t ∈ [0, 1)`. As they are integer valued functions, `n₁(z₁, t)` and `n₂(z₂, t)` are constant for
> `(z₁, z₂) ∈ T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0, 1)`. That means that `n₁(z₁, t) = N`, `n₂(z₂, t) = M`, which was the
> desired result. ∎   (TeX 340–352)

The cross-indexing is consistent (no `M ↔ N` swap): `n₂ ↔ θ₁₁ ↔ M` (zeros of the slice `h(·, z₂)` in the
`ξ₁`-disc), `n₁ ↔ θ₂₂ ↔ N` (`fixed/SOURCE_DIFFERENCES.md` §3.6).

## 2. Formal statements

Divisor level (README §1): the divisor `E` is given by its defining function `h`, holomorphic on the bidisc; the slice
masses `∫_{|ξ₁|<η₁(t)} θ₁₁(ξ₁, z₂)` are the zero counts `zeroCount (fun w ↦ h (w, z₂)) (η₁ t)` (zeros of the slice in
the open disc `D_{η₁(t)}`, with multiplicity). The hypothesis of Theorem 1 is `IsRadiusCurve η₁ η₂` and
`AvoidsTori h η₁ η₂`.

Main statement (frozen; verbatim from `Lemma1.lean`):

```lean
theorem lemma1 {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ}
    (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) :
    ∃ M N : ℕ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ U : Set (ℂ × ℂ), IsOpen U ∧ torus (η₁ t) (η₂ t) ⊆ U ∧
      U ⊆ ball 0 1 ∧ ∀ z ∈ U, zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M ∧
        zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N
```

`U` is the paper's `ϑ_t`. Differences with the paper: `M, N ∈ ℕ` (the paper's `M > 0, N > 0` is false in general,
notebook L1-E1); `U` is not required to avoid the zeros of `h` (the paper chooses `ϑ_t` disjoint from `Supp θ`; the
formal Lemma 2 does not need it, notebook L1-D2). The degenerate radii `η_i(t) = 0` are allowed (then the torus is a
circle or a point, and the corresponding count is `0`, a zero count in an empty disc).

Helper statements (all in `Lemma1.lean`, proofs `sorry`; `Lemma1.lean` imports `Basic.lean`, whose
`torus_subset_ball {r₁ r₂ R : ℝ} (h₁ : r₁ < R) (h₂ : r₂ < R) : torus r₁ r₂ ⊆ ball 0 R` and
`differentiableOn_comp_swap (hh : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (fun z ↦ h z.swap) (Prod.swap ⁻¹' U)`
are used):

```lean
theorem IsRadiusCurve.swap {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) : IsRadiusCurve η₂ η₁

theorem AvoidsTori.swap {h : ℂ × ℂ → ℂ} {η₁ η₂ : ℝ → ℝ} (hE : AvoidsTori h η₁ η₂) :
    AvoidsTori (fun z : ℂ × ℂ ↦ h z.swap) η₂ η₁

theorem differentiableOn_comp_swap_ball {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ h z.swap) (ball 0 1)

theorem eventually_zeroCount_fst_eq {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) {c₀ : ℂ} (hc₀ : ‖c₀‖ = η₂ t₀) :
    ∀ᶠ p in 𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t₀, c₀),
      zeroCount (fun w ↦ h (w, p.2)) (η₁ p.1) = zeroCount (fun w ↦ h (w, c₀)) (η₁ t₀)

theorem zeroCount_fst_eq_of_mem_torus {h : ℂ × ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂) (hE : AvoidsTori h η₁ η₂) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) {c : ℂ} (hc : ‖c‖ = η₂ t) :
    zeroCount (fun w ↦ h (w, c)) (η₁ t) = zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0)

theorem eventually_zeroCount_fst_eq_of_mem_torus {h : ℂ × ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {η₁ η₂ : ℝ → ℝ} (hη : IsRadiusCurve η₁ η₂)
    (hE : AvoidsTori h η₁ η₂) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {c : ℂ} (hc : ‖c‖ = η₂ t) :
    ∀ᶠ c' in 𝓝 c,
      zeroCount (fun w ↦ h (w, c')) (η₁ t) = zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0)
```

* `eventually_zeroCount_fst_eq` is the paper's "`n₂(z₂, t)` is continuous in `z₂` and in `t`" (integer valued, so
  locally constant), on the parameter set `{(t, c) : t ∈ [0,1)}` near a point with `|c| = η₂(t)`.
* `zeroCount_fst_eq_of_mem_torus` is "`n₂(z₂, t)` is constant for `z ∈ T_{η₁(t)} × T_{η₂(t)}`, `t ∈ [0,1)`", with the
  constant `M` named as the value at `t = 0`, `c = η₂(0)` (a real point of the circle `|c| = η₂(0)`).
* `eventually_zeroCount_fst_eq_of_mem_torus` gives the neighbourhood: the count is `M` for `c'` near the circle.
* The second count `N` is obtained by applying the first-count results to `h ∘ Prod.swap` and `(η₂, η₁)` (the `swap`
  helpers); `(fun w ↦ (fun z ↦ h z.swap) (w, c))` is definitionally `(fun w ↦ h (c, w))`.

## 3. Detailed proof

Throughout, `t ∈ Ico 0 1` gives `η₁ t ∈ Ico 0 1` and `η₂ t ∈ Ico 0 1` (`hη.mapsTo_fst ht`, `hη.mapsTo_snd ht`), i.e.
`0 ≤ η_i t` and `η_i t < 1`. Membership `z ∈ torus a b` unfolds (by `Iff.rfl` / `Set.mem_setOf_eq`) to
`‖z.1‖ = a ∧ ‖z.2‖ = b`. The norm of `ℂ × ℂ` is the sup norm: `Prod.norm_def : ‖x‖ = max ‖x.1‖ ‖x.2‖`,
`Prod.norm_mk`, `mem_ball_zero_iff`.

**Step 1 (tori in the bidisc).** `torus_subset_ball (Basic.lean)`: for `t ∈ Ico 0 1`,
`torus_subset_ball (hη.mapsTo_fst ht).2 (hη.mapsTo_snd ht).2 : torus (η₁ t) (η₂ t) ⊆ ball 0 1`.

**Step 2 (symmetry).**
* `IsRadiusCurve.swap`: `⟨hη.continuousOn_snd, hη.continuousOn_fst, hη.mapsTo_snd, hη.mapsTo_fst, hη.tendsto_snd,
  hη.tendsto_fst⟩`.
* `AvoidsTori.swap`: `fun t ht z hz ↦ hE t ht z.swap ⟨hz.2, hz.1⟩` (`z.swap.1 = z.2`, `z.swap.2 = z.1`, `rfl`).
* `differentiableOn_comp_swap_ball`: `by simpa only [preimage_swap_ball] using differentiableOn_comp_swap hh`
  (both from `Basic.lean`; directly: `hh.comp (differentiable_snd.prodMk differentiable_fst).differentiableOn hmaps`
  with `‖(z.2, z.1)‖ = max ‖z.2‖ ‖z.1‖ = ‖z‖`, `Prod.norm_mk`, `max_comm`).

**Step 3 (`eventually_zeroCount_fst_eq`, local constancy).** Fix `t₀ ∈ Ico 0 1`, `‖c₀‖ = η₂ t₀`; put
`ρ₀ := η₁ t₀ ∈ [0, 1)`.
1. Apply the contract lemma `COC.eventually_zeroCount_eq` (current form: no hypothesis `0 ≤ ρ₀`, no side condition
   `0 ≤ p.2`) with `U := ball (0 : ℂ × ℂ) 1` (`isOpen_ball`), `hh`, and
   * `hsub : ∀ w, ‖w‖ ≤ ρ₀ → (w, c₀) ∈ ball 0 1`: `mem_ball_zero_iff.2 (max_lt (hw.trans_lt hρ.2) hc1)` where
     `hρ := hη.mapsTo_fst ht₀` and `hc1 : ‖c₀‖ < 1 := hc₀ ▸ (hη.mapsTo_snd ht₀).2` (the norm of a pair is
     definitionally the `max`);
   * `hne : ∀ w, ‖w‖ = ρ₀ → h (w, c₀) ≠ 0`: `hE t₀ ht₀ (w, c₀) ⟨hw, hc₀⟩`.
   It gives `H : ∀ᶠ q in 𝓝 (c₀, ρ₀), zeroCount (fun w ↦ h (w, q.1)) q.2 = zeroCount (fun w ↦ h (w, c₀)) ρ₀`.
2. Let `l := 𝓝[Ico 0 1 ×ˢ univ] (t₀, c₀)`. Then `Tendsto (fun p ↦ (p.2, η₁ p.1)) l (𝓝 (c₀, ρ₀))` by
   `Filter.Tendsto.prodMk_nhds`:
   * second coordinate: `tendsto_nhdsWithin_of_tendsto_nhds continuous_snd.continuousAt`;
   * first coordinate: `(hη.continuousOn_fst t₀ ht₀).tendsto.comp hfst`, where
     `hfst : Tendsto Prod.fst l (𝓝[Ico 0 1] t₀)` by `tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
     continuous_fst.continuousAt, eventually_mem_nhdsWithin.mono fun p hp ↦ hp.1⟩`.
3. Conclude with `hφ.eventually H`. (Compiled proof in the Appendix.)

**Step 4 (`zeroCount_fst_eq_of_mem_torus`, constancy on the curve).**
1. Let `S : Set (ℝ × ℝ) := Ico 0 1 ×ˢ univ`, preconnected: `isPreconnected_Ico.prod isPreconnected_univ`
   (`IsPreconnected.prod`).
2. Let `ψ : ℝ × ℝ → ℝ × ℂ := fun q ↦ (q.1, (η₂ q.1 : ℂ) * Complex.exp (q.2 * Complex.I))` and
   `F : ℝ × ℝ → ℕ := fun q ↦ zeroCount (fun w ↦ h (w, (ψ q).2)) (η₁ (ψ q).1)`.
   For `q ∈ S`: `‖(ψ q).2‖ = η₂ q.1` (`norm_mul`, `Complex.norm_real`/`Complex.norm_of_nonneg`,
   `Complex.norm_exp_ofReal_mul_I`, `0 ≤ η₂ q.1`), and `ψ q ∈ Ico 0 1 ×ˢ univ`.
3. `ContinuousOn F S` (`ℕ` has the discrete topology). For `q ∈ S`, `ContinuousWithinAt F S q` follows from
   `∀ᶠ q' in 𝓝[S] q, F q' = F q` (`tendsto_const_nhds.congr'` with the reversed eventual equality). To get it, apply
   Step 3 at `t₀ := q.1`, `c₀ := (ψ q).2` and compose with
   `Tendsto ψ (𝓝[S] q) (𝓝[Ico 0 1 ×ˢ univ] (ψ q))`: by `tendsto_nhdsWithin_iff`, continuity of `ψ` within `S` at `q`
   (first coordinate `continuous_fst`; second coordinate: `Complex.ofReal ∘ η₂` continuous within `Ico 0 1`
   at `q.1` by `hη.continuousOn_snd`, composed with `Prod.fst`, times the continuous `q ↦ exp (q.2 * I)`), and `ψ`
   maps `S` into `Ico 0 1 ×ˢ univ`.
4. `IsPreconnected.constant hS hcont (x := (t, Complex.arg c)) (y := (0, 0))` (membership: `ht`, and
   `0 ∈ Ico 0 1`). Rewrite both sides:
   * `(η₂ t : ℂ) * exp (arg c * I) = c`: by `hc`, `(η₂ t : ℂ) = (‖c‖ : ℂ)` and `Complex.norm_mul_exp_arg_mul_I c`;
   * `(η₂ 0 : ℂ) * exp (0 * I) = η₂ 0`: `zero_mul`, `Complex.exp_zero`, `mul_one` (with `Complex.ofReal_zero` for the
     cast of `(0 : ℝ)`). In practice `simpa [F, ψ, e1] using key` does both. (Compiled proof in the Appendix.)

*Alternative for Step 4* (if the parametrization is awkward): for fixed `t`, the circle `sphere 0 (η₂ t)` is
connected (`isConnected_sphere`, needs `1 < Module.rank ℝ ℂ`, from `Complex.finrank_real_complex`), so the count is
constant on it; then `t ↦ zeroCount (fun w ↦ h (w, (η₂ t : ℂ))) (η₁ t)` is locally constant on `Ico 0 1` (Step 3 composed
with `t ↦ (t, (η₂ t : ℂ))`), hence constant (`IsPreconnected.constant` on `isPreconnected_Ico`).

**Step 5 (`eventually_zeroCount_fst_eq_of_mem_torus`).** Compose Step 3 at `(t, c)` with
`Tendsto (fun c' ↦ (t, c')) (𝓝 c) (𝓝[Ico 0 1 ×ˢ univ] (t, c))` (`tendsto_nhdsWithin_iff`: continuity of
`Prod.mk t`, and `(t, c') ∈ Ico 0 1 ×ˢ univ` for all `c'` since `ht`), obtaining
`∀ᶠ c' in 𝓝 c, zeroCount (h(·, c')) (η₁ t) = zeroCount (h(·, c)) (η₁ t)`; rewrite the right side with Step 4.

**Step 6 (`lemma1`).**
1. Put `h' := fun z : ℂ × ℂ ↦ h z.swap`, `hh' := differentiableOn_comp_swap_ball hh`, `hη' := hη.swap`,
   `hE' := hE.swap`. (Alternative for the second count: `eventually_zeroCount_eq_snd` of
   `OneVar/LocalConstancy.lean` directly; the swap route reuses Steps 3–5 verbatim.)
2. `M := zeroCount (fun w ↦ h (w, (η₂ 0 : ℂ))) (η₁ 0)`, `N := zeroCount (fun w ↦ h ((η₁ 0 : ℂ), w)) (η₂ 0)`.
3. Fix `t ∈ Ico 0 1`. Let
   `V₂ := interior {c : ℂ | zeroCount (fun w ↦ h (w, c)) (η₁ t) = M}`,
   `V₁ := interior {c : ℂ | zeroCount (fun w ↦ h (c, w)) (η₂ t) = N}`, and `U := (V₁ ×ˢ V₂) ∩ ball 0 1`.
4. `IsOpen U`: `(isOpen_interior.prod isOpen_interior).inter isOpen_ball`.
5. `torus (η₁ t) (η₂ t) ⊆ U`: for `z` in the torus,
   * `z.2 ∈ V₂`: `mem_interior_iff_mem_nhds.mpr` applied to Step 5 for `(h, η₁, η₂)` at `c := z.2`
     (`hc := hz.2`); the `Filter.Eventually` is a membership in `𝓝 z.2`;
   * `z.1 ∈ V₁`: the same with Step 5 for `(h', η₂, η₁)` at `c := z.1` (`hc := hz.1`); the statement it produces
     is about `fun w ↦ h' (w, c')`, definitionally `fun w ↦ h (c', w)`, and its constant is
     `zeroCount (fun w ↦ h' (w, (η₁ 0 : ℂ))) (η₂ 0)`, definitionally `N` (use `show`/`exact`, or
     `simp only [Prod.swap_prod_mk]`);
   * `z ∈ ball 0 1`: Step 1.
6. `U ⊆ ball 0 1`: `inter_subset_right`.
7. For `z ∈ U`: `interior_subset hz.1.2 : zeroCount (fun w ↦ h (w, z.2)) (η₁ t) = M` and
   `interior_subset hz.1.1 : zeroCount (fun w ↦ h (z.1, w)) (η₂ t) = N` (`mem_prod`).

(Remark: `U` can also be taken disjoint from the zeros of `h`, as in the paper: intersect with the open set
`ball 0 1 ∩ h ⁻¹' {0}ᶜ` (`hh.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton`), which contains
the torus by `hE`. This is not required by the statement.)

## 4. Lean proof plan

All in `CharpentierOrtegaCerda/Lemma1.lean` (no new file needed).

| Helper | Lines (est.) | Notes |
|---|---|---|
| `IsRadiusCurve.swap`, `AvoidsTori.swap`, `differentiableOn_comp_swap_ball` | 12 | |
| `eventually_zeroCount_fst_eq` | 15 | compiled (Appendix); the only use of the contract |
| `zeroCount_fst_eq_of_mem_torus` | 35 | compiled (Appendix) |
| `eventually_zeroCount_fst_eq_of_mem_torus` | 15 | |
| `lemma1` | 35 | definitional unfolding of `h ∘ swap` slices |

Total ≈ 115 lines. Steps 2–4 have been compiled against the scaffold (Appendix). Remaining risk: Step 6.5 (the swapped slice must be
recognised definitionally — if `exact` fails, state the swapped corollaries as separate lemmas with `h (c, w)`
written out, proved by `simpa using` the first-count lemmas).

Contract dependency: only `COC.eventually_zeroCount_eq` (M03, in its current form without `hρ₀` and without the side
condition `0 ≤ p.2`). Also `Basic.lean` (M00) for `torus_subset_ball`, `differentiableOn_comp_swap`,
`preimage_swap_ball` (`OneVar.lean` imports `Basic.lean` through `OneVar/LocalConstancy.lean`).

## 5. Notebook items

* **L1-E1 (E, p. 331, TeX 311–312).** "there exist two constants `M > 0, N > 0`": the counts can be `0` (e.g. `h ≡ 1`,
  or `h = z₁ − 1/2` with `η₁ > 1/2`, which gives `N = 0`; if `η₁(t) = 0` for some `t`, then necessarily `M = 0`).
  Should read `M ≥ 0, N ≥ 0`. Harmless (Theorem 1′ only needs an upper bound). Formalized with `M N : ℕ`.
* **L1-T1 (T, p. 331, TeX 333)** = `SOURCE_DIFFERENCES` E1: "`n₂(x₂, t)`, `z₂ ∈ D`" should be `n₂(z₂, t)`.
* **L1-E2 (E, normalisation; p. 331, TeX 328–330, 336–338)** = `SOURCE_DIFFERENCES` N4: `n₁(z₁, t) = ∫_{|ξ₂|<η₂(t)} θ₂₂(z₁, ξ₂)` holds
  only with a normalisation (`(1/π) ∫ iθ₂₂ dξ₂ ∧ dξ̄₂` for `θ = i∂∂̄ log|h|`). The formalization uses the zero
  counts themselves (`zeroCount`), so no normalisation enters (D).
* **L1-G1 (G, p. 331, TeX 340–346)** = `SOURCE_DIFFERENCES` H6. "`n₁`, `n₂` are continuous in `z_i` and in `t` … As
  they are integer valued functions, [they] are constant": (i) continuity in `t` is the continuity of
  `(z₂, ρ) ↦ (2πi)⁻¹ ∮_{|ξ₁|=ρ} h_{z₁}/h dξ₁` at `(z₂, η₁(t))` (moving circle; fine since `h ≠ 0` near
  `{|ξ₁| = η₁(t)} × {z₂}`), composed with the continuous `η₁`; (ii) "constant" needs the connectedness of the
  parameter set `{(t, z₂) : t ∈ [0,1), |z₂| = η₂(t)}` (image of `[0,1) × ℝ` under `(t, θ) ↦ (t, η₂(t) e^{iθ})`), which
  is not mentioned; (iii) the claimed value on all of `ϑ_t` requires `ϑ_t` small enough (constancy holds near the
  torus, not on an arbitrary neighbourhood disjoint from `Supp θ`). The formal proof does (i)–(iii) explicitly
  (`eventually_zeroCount_fst_eq`, `zeroCount_fst_eq_of_mem_torus`, and `U :=` the interior of the set where the
  counts take the values `M`, `N`).
* **L1-D1 (D).** Divisor level: `θ` is replaced by the defining function `h`, the slice masses by `zeroCount`
  (README §1). The degenerate radii `η_i(t) = 0` (allowed by the hypotheses `η_i : [0,1) → [0,1)`) are covered: the
  argument principle at radius `0` is replaced by `eventually_zeroCount_eq` with `ρ₀ = 0`.
* **L1-D2 (D/S).** The formal `U` is not required to be disjoint from the zero set of `h` (the paper's `ϑ_t` is). The
  paper uses this property only in Lemma 2, through the sets `S_i`, whose zero-freeness actually comes from the
  hypothesis of Theorem 1 and compactness (M06, notebook L2-G1); the formal `lemma2` takes the hypothesis of Theorem 1
  directly. If needed, `U ∩ {h ≠ 0}` works (§3, remark after Step 6).
* **L1-S1 (S).** The proof needs no compactness: the neighbourhood `U` is the product of the interiors of the level
  sets of the two counts (each contains its circle by local constancy), intersected with the bidisc.

## Appendix: proof snippets compiled against the scaffold (2026-11-25)

Checked with `lake env lean` against the current scaffold and contract (other helpers `sorry`).

```lean
-- IsRadiusCurve.swap
  ⟨hη.continuousOn_snd, hη.continuousOn_fst, hη.mapsTo_snd, hη.mapsTo_fst, hη.tendsto_snd,
    hη.tendsto_fst⟩
-- AvoidsTori.swap
  fun t ht z hz ↦ hE t ht z.swap ⟨hz.2, hz.1⟩
-- differentiableOn_comp_swap_ball
  simpa only [preimage_swap_ball] using differentiableOn_comp_swap hh
```

`eventually_zeroCount_fst_eq` (Step 3):

```lean
  have hρ := hη.mapsTo_fst ht₀
  have hc1 : ‖c₀‖ < 1 := hc₀ ▸ (hη.mapsTo_snd ht₀).2
  have H := eventually_zeroCount_eq isOpen_ball hh
    (fun w hw ↦ mem_ball_zero_iff.2 (max_lt (hw.trans_lt hρ.2) hc1))
    (fun w hw ↦ hE t₀ ht₀ (w, c₀) ⟨hw, hc₀⟩)
  have hfst : Tendsto Prod.fst (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t₀, c₀)) (𝓝[Ico 0 1] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt,
      eventually_mem_nhdsWithin.mono fun p hp ↦ hp.1⟩
  have hφ : Tendsto (fun p : ℝ × ℂ ↦ (p.2, η₁ p.1)) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (t₀, c₀))
      (𝓝 (c₀, η₁ t₀)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_snd.continuousAt).prodMk_nhds
      ((hη.continuousOn_fst t₀ ht₀).tendsto.comp hfst)
  exact hφ.eventually H
```

`zeroCount_fst_eq_of_mem_torus` (Step 4):

```lean
  set S : Set (ℝ × ℝ) := Ico 0 1 ×ˢ univ
  let ψ : ℝ × ℝ → ℝ × ℂ := fun q ↦ (q.1, (η₂ q.1 : ℂ) * Complex.exp (q.2 * Complex.I))
  let F : ℝ × ℝ → ℕ := fun q ↦ zeroCount (fun w ↦ h (w, (ψ q).2)) (η₁ (ψ q).1)
  have hS : IsPreconnected S := isPreconnected_Ico.prod isPreconnected_univ
  have hnorm : ∀ q ∈ S, ‖(ψ q).2‖ = η₂ (ψ q).1 := fun q hq ↦ by
    simp only [ψ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Complex.norm_of_nonneg (hη.mapsTo_snd hq.1).1
  have hcont : ContinuousOn F S := by
    intro q hq
    have hloc := eventually_zeroCount_fst_eq hh hη hE hq.1 (hnorm q hq)
    have hψ : Tendsto ψ (𝓝[S] q) (𝓝[Ico (0 : ℝ) 1 ×ˢ univ] (ψ q)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun q' hq' ↦
        ⟨hq'.1, mem_univ _⟩⟩
      have h1 : Tendsto (fun q' : ℝ × ℝ ↦ q'.1) (𝓝[S] q) (𝓝[Ico 0 1] q.1) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt,
          eventually_mem_nhdsWithin.mono fun p hp ↦ hp.1⟩
      have h2 : Tendsto (fun q' : ℝ × ℝ ↦ (η₂ q'.1 : ℂ)) (𝓝[S] q) (𝓝 (η₂ q.1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ((hη.continuousOn_snd q.1 hq.1).tendsto.comp h1)
      have h3 : Tendsto (fun q' : ℝ × ℝ ↦ Complex.exp (q'.2 * Complex.I)) (𝓝[S] q)
          (𝓝 (Complex.exp (q.2 * Complex.I))) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous fun q' : ℝ × ℝ ↦
          Complex.exp (q'.2 * Complex.I)).continuousAt
      exact (tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt).prodMk_nhds
        (h2.mul h3)
    exact tendsto_const_nhds.congr' ((hψ.eventually hloc).mono fun q' hq' ↦ hq'.symm)
  have key := hS.constant hcont (x := (t, Complex.arg c)) (y := (0, 0)) ⟨ht, mem_univ _⟩
    ⟨left_mem_Ico.2 zero_lt_one, mem_univ _⟩
  have e1 : (η₂ t : ℂ) * Complex.exp (Complex.arg c * Complex.I) = c := by
    rw [← hc]; exact Complex.norm_mul_exp_arg_mul_I c
  simpa [F, ψ, e1] using key
```

## Implementation notes

All proofs follow the doc and the referee's compiled glue (`scratch/rv3/L1glue.lean`, `Small.lean`) with no
deviation. The local-constancy step uses `eventually_zeroCount_eq` composed with `(t, c) ↦ (c, η₁ t)`; the
constancy step uses `IsPreconnected.constant` on `[0,1) × ℝ` mapped by `(t, θ) ↦ (t, η₂(t) e^{iθ})`.
