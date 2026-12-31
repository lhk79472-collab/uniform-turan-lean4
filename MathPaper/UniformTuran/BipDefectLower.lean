import MathPaper.UniformTuran.ClosureMaster

/-!
# Lower bound for the bipartite defect sum

The signed bipartite defect sum is split by the parity of the number of
edges.  Even-edge summands (in particular the four-cycles) contribute
positively; odd-edge summands are bounded above in absolute value.  This
reduces the last hypothesis of `closure_master_of_bip_bound` to two explicit
sum estimates.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def bipDefectEvenSum (μ : γ → ℝ) (R : PairRelations k γ) : ℝ := by
  classical
  exact ∑ T ∈ (allEdges k).powerset,
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧ Even T.card
      then pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0

noncomputable def bipDefectOddSum (μ : γ → ℝ) (R : PairRelations k γ) : ℝ := by
  classical
  exact ∑ T ∈ (allEdges k).powerset,
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧ Odd T.card
      then pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0

lemma bipDefectSum_eq_even_sub_odd (μ : γ → ℝ) (R : PairRelations k γ) :
    bipDefectSum μ R = bipDefectEvenSum μ R - bipDefectOddSum μ R := by
  classical
  unfold bipDefectSum bipDefectEvenSum bipDefectOddSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp hT
  have hpe := eventProb_BadAll_eq_pGraph (μ := μ) (R := R) hTsub
  by_cases hB : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
  · by_cases hE : Even T.card
    · have hnot : ¬ Odd T.card := Nat.not_odd_iff_even.mpr hE
      have hsign : (-1 : ℝ) ^ T.card = 1 := hE.neg_one_pow
      simp [hB, hE, hnot, hsign, hpe]
    · have hOdd : Odd T.card := Nat.not_even_iff_odd.mp hE
      have hsign : (-1 : ℝ) ^ T.card = -1 := hOdd.neg_one_pow
      simp [hB, hE, hOdd, hsign, hpe]
  · simp [hB]

lemma bipDefectSum_ge_of_parts (hμ : IsProbability μ) (R : PairRelations k γ)
    {M : ℝ}
    (hfour : omega μ R ≤ bipDefectEvenSum μ R)
    (hodd : bipDefectOddSum μ R ≤ 4 * (Nk k) * M * omega μ R) :
    omega μ R - 4 * (Nk k) * M * omega μ R ≤ bipDefectSum μ R := by
  have hsplit := bipDefectSum_eq_even_sub_odd (μ := μ) (R := R)
  linarith

set_option maxHeartbeats 1000000 in
theorem closure_master_of_bipDefect_bounds [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hfour : omega μ R ≤ bipDefectEvenSum μ R)
    (hodd : bipDefectOddSum μ R ≤ 4 * (Nk k) * M * omega μ R) :
    eventProb μ (GoodWord R)
      ≤ forestFunctional μ R - (1 - (Nk k) * M) * tau μ R
          - (1 - 8 * (Nk k) * M) * omega μ R := by
  apply closure_master_of_bip_bound (R := R) (M := M) hμ hM0 hM1 hM
  exact bipDefectSum_ge_of_parts hμ R hfour hodd

end UniformTuran
