import MathPaper.UniformTuran.StationaryMax
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Existence of a maximizing weight

The probability simplex is compact and the weighted density is continuous, so
a maximizing probability law exists.  Combining this with
`weights_bound_of_isMax` completes Lemma `lem:weights`.
-/

namespace UniformTuran

open Finset

section MaxExists

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The weighted density of a fixed palette is continuous as a function of the
weight vector. -/
lemma continuous_weightedDensity (P : Palette k γ) :
    Continuous (fun μ : γ → ℝ => weightedDensity μ P) := by
  classical
  unfold weightedDensity wordWeight
  fun_prop

/-- The probability simplex is nonempty when the colour type is nonempty. -/
lemma isProbability_nonempty [Nonempty γ] : ∃ μ : γ → ℝ, IsProbability μ := by
  classical
  obtain ⟨c⟩ := ‹Nonempty γ›
  refine ⟨fun x => if x = c then (1 : ℝ) else 0, ?_⟩
  constructor
  · intro x
    dsimp only
    split_ifs <;> norm_num
  · rw [Finset.sum_ite_eq']
    simp

/-- **Lemma `lem:weights`**, existence form: there is a probability law on the
colour set which maximises the pair-closure density, and for that law every
conditional bad probability on its support is at most `k(1-d)`. -/
theorem weights_bound_exists (hk : 0 < k) [Nonempty γ] (R : PairRelations k γ) :
    ∃ μ : γ → ℝ, IsProbability μ ∧
      (∀ ν : γ → ℝ, IsProbability ν →
        weightedDensity ν (closurePalette R)
          ≤ weightedDensity μ (closurePalette R)) ∧
      (∀ (i j : Fin k) (v : Fin k) (a : γ), i < j → (v = i ∨ v = j) →
        μ a ≠ 0 → fcond μ R i j v a
          ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R))) := by
  classical
  let s : Set (γ → ℝ) := stdSimplex ℝ γ
  have hs : IsCompact s := isCompact_stdSimplex ℝ γ
  have hmem_iff : ∀ μ : γ → ℝ, μ ∈ s ↔ IsProbability μ := by
    intro μ
    rfl
  obtain ⟨μ0, hμ0mem⟩ := isProbability_nonempty (γ := γ)
  have hne : s.Nonempty := ⟨μ0, (hmem_iff μ0).mpr hμ0mem⟩
  have hcont : ContinuousOn (fun μ : γ → ℝ => weightedDensity μ (closurePalette R)) s :=
    (continuous_weightedDensity (closurePalette R)).continuousOn
  obtain ⟨μ, hμs, hmax⟩ := hs.exists_isMaxOn hne hcont
  have hμ : IsProbability μ := (hmem_iff μ).mp hμs
  have hmax' : ∀ ν : γ → ℝ, IsProbability ν →
      weightedDensity ν (closurePalette R)
        ≤ weightedDensity μ (closurePalette R) := by
    intro ν hν
    exact hmax ((hmem_iff ν).mpr hν)
  refine ⟨μ, hμ, hmax', ?_⟩
  exact weights_bound_of_isMax hk hμ R hmax'

end MaxExists

end UniformTuran
