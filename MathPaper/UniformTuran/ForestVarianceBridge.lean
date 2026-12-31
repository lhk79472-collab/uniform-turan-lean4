import MathPaper.UniformTuran.VarianceMain
import MathPaper.UniformTuran.ForestFunctionalExpansion

/-!
# Bridge from the layer variance estimate to `totalVe`

If the existing layer decomposition identities
`layerV = totalVe` and `layerT = totalDelta` are supplied, the variance
estimate of Section 3 gives `totalVe ≤ ck k * M * totalDelta`.
-/

namespace UniformTuran

open Finset

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma variance_bound_of_layer_identities {k : ℕ} (hk3 : 3 ≤ k) {q : ℕ} (hq : 0 < q)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1)) {M : ℝ} (hM0 : 0 ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hT : layerT (by omega : 0 < k) μ R ((q : ℝ)⁻¹)
      = totalDelta μ R ((q : ℝ)⁻¹))
    (hV : layerV (by omega : 0 < k) μ R ((q : ℝ)⁻¹)
      = totalVe μ R ((q : ℝ)⁻¹)) :
    totalVe μ R ((q : ℝ)⁻¹) ≤ ck k * M * totalDelta μ R ((q : ℝ)⁻¹) := by
  have hv := variance_bound (by omega : 0 < k) hk3 hq hμ R hloop hTfree
    (h := (q : ℝ)⁻¹) (hh := rfl) hM0 hMbound
  rw [hV, hT] at hv
  unfold ck
  exact hv

end UniformTuran
