import MathPaper.UniformTuran.Basic
import MathPaper.UniformTuran.Polynomials
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Shared definitions for the main theorem statements

Extracted from `Statements.lean` so that the proof modules (`EvenConstruction`,
`OddWeightOpt`, `TheoremGeneral`, `TheoremMain`) can use these definitions
without introducing a circular import with `Statements.lean`.
-/

namespace UniformTuran

open Finset

/-- `q = χ(F) - 1`, where `χ(F)` is the (finite) chromatic number of `F`. -/
noncomputable def qOf {β : Type*} (F : SimpleGraph β) : ℕ :=
  (F.chromaticNumber).toNat - 1

/-- The stationary equation for the optimal weight in the odd case:
`(q - 3 + 3x) W'(x) - 3k W(x) = 0`. -/
noncomputable def stationaryEquation (k q : ℕ) (x : ℝ) : Prop :=
  ((q : ℝ) - 3 + 3 * x) * deriv (Wk k q) x - 3 * (k : ℝ) * Wk k q x = 0

/-- `x` is a maximizer of `G` over the nonnegative reals. -/
noncomputable def IsOddMaximizer (k q : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ y : ℝ, 0 ≤ y → Gk k q y ≤ Gk k q x

/-- The explicit thresholds from the table in Theorem 1.3. -/
def explicitThreshold : ℕ → ℕ
  | 4 => 1300
  | 5 => 8400
  | 6 => 150000
  | _ => 0

end UniformTuran
