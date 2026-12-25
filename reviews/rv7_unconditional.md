# rv7: independent review of the new statements (MR1405591)

Statements only, read against charpentier.pdf pp. 327-330 and 345-346. Lean not run; proofs not reviewed.
No statement found false, vacuous or weaker than the paper in its mathematics. Changes are listed below.

## 1. `COC.proposition2`, `COC.rudin_polydisc`: FAITHFUL; docstring CHANGE NEEDED (medium)
- `SameDivisorOn F h (U ∩ ball 0 1)` is equality of divisors on ϑ(Tⁿ), with multiplicities (the reading N-06).
  A global unit is no extra assumption: local quotients are unique, so they glue.
- `IsBoundedHolomorphicOn h` and the conclusion `SameDivisorOn f F` on all of Dⁿ are as printed. The lower bound in
  `rudin_polydisc` is N-46. `U` open containing Tⁿ is the neighbourhood.
- Degenerate cases are harmless: n = 0, 1; r' < 0; h = 0 (then F = 0 near Tⁿ, hence F = 0, and f = 0 works).
- Gap: X is taken as div F with a global F. `divisor_principal` gives this for D² only (ℂ × ℂ, not `Fin 2 → ℂ`).
  For n ≥ 3 the paper's "divisor in Dⁿ" needs the second Cousin problem in Dⁿ, which is not formalized. The module
  docstring says so in part; the theorem docstrings should too. Append to both:
  "The divisor is given by a global holomorphic defining function `F`. That every divisor of `Dⁿ` has one is the
  second Cousin problem in `Dⁿ`; it is formalized here only for `n = 2` (`COC.Cousin.divisor_principal`, in `ℂ × ℂ`)."
- Optional: a corollary `proposition2_bidisc` in ℂ × ℂ (the type of all other results), possibly for Cousin data.

## 2. `COC.theorem3`, `COC.theorem3_of_le`: FAITHFUL
- Δ_r is exactly `z ∈ ball 0 1, r < ‖z.1‖, ‖z.1‖ = ‖z.2‖`. Equal multiplicities is reading (ii) of N-07. It is implied
  by equality of germs near Δ_r (`SameDivisorOn.vanishingOrder_eq`), so it is not a stronger hypothesis than that.
- `h ≢ 0` is necessary (Y must be a divisor; with h = 0 the `_of_le` inequality is empty). `F ≢ 0` follows.
- `∃ z, f z ≠ 0` together with `DivisorLEOn F f` excludes the trivial witness. So "X is contained in a divisor of a
  bounded function" is stated in full.
- r < 0 is allowed (Δ_r then contains the origin); the hypothesis is only stronger, so nothing is wrong.
- F, h are holomorphic on the ball, so `vanishingOrder` takes no junk values. `_of_le` is stronger than the paper.
- X as div F is justified in D² by `divisor_principal`. Remark 1 (the α-version) is not covered (N-08), as expected.

## 3. `COC.amar_example`: CHANGE NEEDED (minor); `COC.Amar.exists_amar_function`: FAITHFUL
- `exists_amar_function`: f ∈ L² ∩ H(D), f ≢ 0, distinct zeros with non-summable 1 - |a_i| (terms are positive, so
  the sum is ∞). This is the paper's datum. `0 ≤ L` is redundant but harmless.
- `amar_example`: the docstring says "whose zeros do not satisfy the Blaschke condition", but the statement does not
  contain this (it follows mathematically from the non-existence of h, but is not stated). After the `∫⁻ … < ∞ ∧`
  line, add:
  `(∃ a : ℕ → ℂ, Function.Injective a ∧ (∀ i, a i ∈ ball (0 : ℂ) 1) ∧ (∀ i, f (a i) = 0) ∧`
  `  ¬ Summable fun i ↦ 1 - ‖a i‖) ∧`
  and in the proof supply `⟨a, hinj, haD, ha0, hdiv⟩`.
- The rest matches p. 330: g, k as printed; V not a zero set (N-10, sets) and not a divisor; k bounded, k ≢ 0,
  div g ≤ div k. Equal multiplicities on Δ₀ is the correct repair of the printed "same set in Δ" (N-12): the origin
  is excluded, rightly. So the hypothesis of `theorem3` holds with h := k, r := 0.

## 4. `COC.Cousin.divisor_principal`: FAITHFUL
- `IsCousinDatum` is an effective divisor: open cover of D², holomorphic f_i, not zero on any open set, unit
  quotients. `IsPrincipal` is a global F with the same divisor on each U_i. No hidden hypothesis, not vacuous
  (empty U_i are allowed and harmless). F ≢ 0 follows from the conclusion.
- The docstring is true. Identifying analytic sets with multiplicities with Cousin data is not formalized (stated).

## 5. `vanishingOrder` and the generalized definitions: FAITHFUL; module docstring CHANGE NEEDED (medium)
- `vanishingOrder` is the multiplicity. If f(p+w) = Σ P_k(w), the order along v is the least k with P_k(v) ≠ 0; the
  infimum over v is the least k with P_k ≢ 0. v = 0 does no harm. It is 0 if f p ≠ 0, and ⊤ iff f = 0 near p.
  For non-holomorphic f it takes junk values; the docstring restricts to holomorphic f. (This equivalence with
  Taylor terms is asserted in the docstring, not proved in Lean.)
- The generalization to a normed space E is literal; for E = ℂ × ℂ the meaning is unchanged. All docstrings of the
  three predicates and of `vanishingOrder` are true.
- Defs.lean says every definition there "is copied verbatim into `COCChallenge.lean`". This is now false:
  COCChallenge.lean (lines 55-70) still has the ℂ × ℂ versions and has no `vanishingOrder`. The comparator compares
  declarations, so it is likely to reject any result using these definitions (not run). Fix: copy the generalized
  definitions and `vanishingOrder` into COCChallenge.lean (and comparator/statements.lean if it repeats them), and
  rerun the comparator. The new theorems are not yet listed there either.

## Old results in SectionIII.lean
- `prop2_core`: superseded in content. Its hypotheses give `SameDivisorOn F h` on a corner, so `proposition2`
  (n = 2) applies, after transport between `ℂ × ℂ` and `Fin 2 → ℂ` (no such corollary is stated yet).
- `theorem3_core'`: superseded by `theorem3_of_le`: ord F = ord F' = ord h' ≤ ord h on Δ_r. Formally it does not
  assume h' holomorphic, so it admits pathological F; this has no mathematical content.
- `theorem3_core`: only partly superseded. The containment is, but its exact identity `div f = X + Y''`
  (`f ∼ F h''`) is not given by `theorem3`. Nothing in the paper asks for it.

## Outside the statements
- README.md, formalization.yaml (line 76: "the case n ≥ 3 is not formalized") and NOTEBOOK D-07 are stale once these
  results are adopted. Any new text should keep the Cousin caveat of section 1 for n ≥ 3.
