/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
Definitions of module M13 (Proposition 2, in the polydisc of `ℂⁿ`).
-/

@[expose] public section

namespace COC.Rudin

/-- The set `{z ∈ Dⁿ : r < |z_j| for all j}`, a neighbourhood of the torus `Tⁿ` in the polydisc. -/
def corner (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) := {z | ∀ j, r < ‖z j‖ ∧ ‖z j‖ < 1}

end COC.Rudin
