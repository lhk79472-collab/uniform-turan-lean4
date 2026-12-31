import MathPaper.UniformTuran.Section5Bracket
import MathPaper.UniformTuran.StationaryMax

/-!
# Weight-optimality at a maximum and the conditional bad-union identity

These are the first inputs for turning the bracket lower bound into a pointwise
upper bound in Section 5.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma partialD_eq_of_isMax {hk : 0 < k} {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ)
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      eventProb ν (GoodWord R) ≤ eventProb μ (GoodWord R))
    {a : γ} (ha : μ a ≠ 0) :
    partialD μ R a = (k : ℝ) * eventProb μ (GoodWord R) := by
  classical
  have hmaxW : ∀ ν : γ → ℝ, IsProbability ν →
      weightedDensity ν (closurePalette R) ≤ weightedDensity μ (closurePalette R) := by
    intro ν hν
    rw [weightedDensity_closurePalette_eq_eventProb, weightedDensity_closurePalette_eq_eventProb]
    exact hmax ν hν
  have hstat : ∀ a b : γ, μ a ≠ 0 → μ b ≠ 0 → partialD μ R a = partialD μ R b := by
    intro a b ha hb
    exact stationary_of_isMax hk hμ R hmaxW ha hb
  have hexists : ∃ b : γ, μ b ≠ 0 := by
    by_contra h
    push Not at h
    have hs := hμ.2
    simp [h] at hs
  obtain ⟨b0, hb0⟩ := hexists
  have hL : partialD μ R b0 = (k : ℝ) * eventProb μ (GoodWord R) := by
    have hsum := sum_mul_partialD hk R (μ := μ)
    have hconst : (∑ a : γ, μ a * partialD μ R a)
        = (∑ a : γ, μ a) * partialD μ R b0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : μ a = 0
      · simp [ha]
      · rw [hstat a b0 ha hb0]
    rw [hconst, hμ.2, one_mul] at hsum
    exact hsum
  rw [← hL]
  exact hstat a b0 ha hb0

lemma sum_condWeight_badUnion_eq_of_isMax {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      eventProb ν (GoodWord R) ≤ eventProb μ (GoodWord R))
    {c : γ} (hc : μ c ≠ 0) :
    (∑ i : Fin k, condWeight μ (BadUnion R) i c)
      = (k : ℝ) * (1 - eventProb μ (GoodWord R)) := by
  classical
  have hpd := partialD_eq_of_isMax (hk := hk) hμ R hmax hc
  have hcomp : ∀ i : Fin k, condWeight μ (BadUnion R) i c
      = 1 - condWeight μ (GoodWord R) i c := by
    intro i
    have h := condWeight_badUnion_add R hμ.2 i c
    linarith
  simp_rw [hcomp]
  rw [Finset.sum_sub_distrib]
  have hconst : (∑ i : Fin k, (1 : ℝ)) = (k : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  rw [hconst]
  unfold partialD at hpd
  rw [hpd]
  ring

end UniformTuran
