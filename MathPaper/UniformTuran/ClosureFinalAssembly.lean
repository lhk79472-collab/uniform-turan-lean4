import MathPaper.UniformTuran.FourCycleSum

/-!
# Closing the closure master estimate except for the odd bipartite sum

The four-cycle inequality is now proved, so `closure_master_of_bipDefect_bounds`
only needs the odd-edge bipartite defect sum estimate.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1000000 in
theorem closure_master_of_odd_bound [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hodd : bipDefectOddSum μ R ≤ 4 * (Nk k) * M * omega μ R) :
    eventProb μ (GoodWord R)
      ≤ forestFunctional μ R - (1 - (Nk k) * M) * tau μ R
          - (1 - 8 * (Nk k) * M) * omega μ R := by
  exact closure_master_of_bipDefect_bounds (R := R) (M := M) hμ hM0 hM1 hM
    (omega_le_bipDefectEvenSum hμ R) hodd

end UniformTuran
