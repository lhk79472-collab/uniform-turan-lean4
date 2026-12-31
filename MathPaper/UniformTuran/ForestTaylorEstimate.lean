import MathPaper.UniformTuran.ForestTaylorCount
import MathPaper.UniformTuran.ForestConstants

/-!
# Taylor decomposition and error estimate

We split the centered-subset expansion by the cardinality of the chosen
subset and isolate the constant and linear terms.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The coefficient obtained from summing the centered forest error. -/
noncomputable def forestTaylorCoeff (r : ℕ) : ℝ :=
  (1 / 2) * ∑ s ∈ Finset.range (r + 1),
    if 2 ≤ s then (2 : ℝ) ^ (s - 2) * ((Nat.choose (r - 1) (s - 1)) : ℝ) else 0

lemma powerset_filter_card_lt_two (S : Finset (Sym2 (Fin k))) :
    S.powerset.filter (fun u => u.card < 2) =
      insert ∅ (S.powersetCard 1) := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨hsub, hcard⟩
    have hcases : u.card = 0 ∨ u.card = 1 := by omega
    rcases hcases with h0 | h1
    · left
      exact Finset.card_eq_zero.mp h0
    · right
      exact ⟨hsub, h1⟩
  · rintro (rfl | ⟨hsub, h1⟩)
    · simp
    · exact ⟨hsub, by omega⟩

lemma pGraph_taylor_decomposition {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) (H : SimpleGraph (Fin k)) :
    let S := graphEdgeFinset H
    let r := S.card
    pGraph μ R H
      = h ^ r + h ^ (r - 1) * (∑ e ∈ S, edgeDelta μ R h e)
        + ∑ u ∈ S.powerset,
            if 2 ≤ u.card then h ^ (r - u.card) *
              centeredForestMoment μ R h u else 0 := by
  classical
  let S := graphEdgeFinset H
  let r := S.card
  let f : Finset (Sym2 (Fin k)) → ℝ := fun u =>
    h ^ (r - u.card) * centeredForestMoment μ R h u
  have hsplit := Finset.sum_filter_add_sum_filter_not S.powerset
    (fun u => u.card < 2) f
  rw [pGraph_eq_sum_centeredForestMoment_compl]
  rw [← hsplit]
  have hpart := powerset_filter_card_lt_two S
  rw [hpart]
  have hnotempty : (∅ : Finset (Sym2 (Fin k))) ∉ S.powersetCard 1 := by
    simp [Finset.mem_powersetCard]
  rw [Finset.sum_insert hnotempty]
  have hzero : f ∅ = h ^ r := by
    dsimp [f, r]
    simp [centeredForestMoment_empty hμ]
  have hlin : (∑ u ∈ S.powersetCard 1, f u)
      = h ^ (r - 1) * (∑ e ∈ S, edgeDelta μ R h e) := by
    have hstep : (∑ u ∈ S.powersetCard 1, f u)
        = ∑ u ∈ S.powersetCard 1,
            h ^ (r - 1) * centeredForestMoment μ R h u := by
      apply Finset.sum_congr rfl
      intro u hu
      have hu1 : u.card = 1 := (Finset.mem_powersetCard.mp hu).2
      dsimp [f]
      rw [hu1]
    rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [sum_powersetCard_one]
    apply Finset.sum_congr rfl
    intro e _
    exact centeredForestMoment_singleton hμ R h e
  have hrest : (∑ u ∈ S.powerset with ¬u.card < 2, f u)
      = ∑ u ∈ S.powerset,
          if 2 ≤ u.card then h ^ (r - u.card) *
            centeredForestMoment μ R h u else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hlt : u.card < 2
    · have hnot : ¬ 2 ≤ u.card := by omega
      simp [hlt, hnot]
    · have hge : 2 ≤ u.card := by omega
      simp [hlt, hge, f]
  rw [hzero, hlin, hrest]

end UniformTuran
