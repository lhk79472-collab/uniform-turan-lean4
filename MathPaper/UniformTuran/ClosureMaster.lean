import MathPaper.UniformTuran.TriangleSum
import MathPaper.UniformTuran.OddReductionRank

/-!
# Assembling the closure master inequality

Combining the sign split of the non-bipartite sum with the even-sum bound
(from odd-reduction) and the bipartite defect lower bound gives the master
estimate of Proposition `prop:closure`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1000000 in
theorem closure_master_of_rank_and_bip_bounds [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hrank3 : ∀ T ∈ (allEdges k).powerset,
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite →
      Even T.card →
      3 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
    (hrank4 : ∀ T ∈ (allEdges k).powerset,
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite →
      ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) →
      Even T.card →
      4 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
    (hbip : omega μ R - 4 * (Nk k) * M * omega μ R ≤ bipDefectSum μ R) :
    eventProb μ (GoodWord R)
      ≤ forestFunctional μ R - (1 - (Nk k) * M) * tau μ R
          - (1 - 8 * (Nk k) * M) * omega μ R := by
  classical
  have heven := nonBipEvenSum_le_of_rank_bounds (k := k) (γ := γ)
    (μ := μ) hμ R hM0 hM1 hM hrank3 hrank4
  have hpos := nonBipSum_le_evenPart_sub_tau (k := k) (γ := γ) hμ R
  have hpos' : nonBipSum μ R ≤ - tau μ R
      + (Nk k) * M * tau μ R + 4 * (Nk k) * M * omega μ R := by
    linarith
  exact closure_master_of_bounds hμ R hpos' hbip

set_option maxHeartbeats 1000000 in
/-- The closure master inequality with only the bipartite-defect lower bound
left as a hypothesis.  The two at-most-tree rank assumptions are discharged by
`three_le_graphRank_of_containsTriangle_even_card` and
`four_le_graphRank_of_not_bipartite_not_containsTriangle`. -/
theorem closure_master_of_bip_bound [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hbip : omega μ R - 4 * (Nk k) * M * omega μ R ≤ bipDefectSum μ R) :
    eventProb μ (GoodWord R)
      ≤ forestFunctional μ R - (1 - (Nk k) * M) * tau μ R
          - (1 - 8 * (Nk k) * M) * omega μ R := by
  classical
  have hrank4 : ∀ T ∈ (allEdges k).powerset,
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite →
      ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) →
      Even T.card →
      4 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
    intro T _ hNB htri _
    exact four_le_graphRank_of_not_bipartite_not_containsTriangle hNB htri
  have hrank3 : ∀ T ∈ (allEdges k).powerset,
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite →
      Even T.card →
      3 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
    intro T hT hNB hEven
    by_cases htri : ContainsTriangle
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
    · have hev : Even (SimpleGraph.fromEdgeSet
          (T : Set (Sym2 (Fin k)))).edgeSet.ncard := by
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges (Finset.mem_powerset.mp hT)]
        exact hEven
      exact three_le_graphRank_of_containsTriangle_even_card htri hev
    · have h4 := four_le_graphRank_of_not_bipartite_not_containsTriangle hNB htri
      omega
  exact closure_master_of_rank_and_bip_bounds (R := R) (M := M) hμ hM0 hM1 hM hrank3 hrank4 hbip

end UniformTuran
