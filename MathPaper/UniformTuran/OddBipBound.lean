import MathPaper.UniformTuran.ClosureFinalAssembly

/-!
# Upper bound for the odd-edge bipartite defect sum

If every odd-edge bipartite graph has rank at least four, then
`bipDefectOddSum ≤ 4 N_k M ω`.  The proof is the termwise application of
`bip_completion` followed by counting at most `N_k` summands.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1000000 in
lemma bipDefectOddSum_le_of_rank_bound [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hrank : ∀ T ∈ (allEdges k).powerset,
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite →
      Odd T.card →
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsAcyclic →
      4 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))) :
    bipDefectOddSum μ R ≤ 4 * (Nk k) * M * omega μ R := by
  classical
  have hMpos : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≥ 0 → fcond μ R i j v a ≤ M := by
    intro i j v hij hv a ha
    by_cases hzero : μ a = 0
    · simp [fcond, condProb, hzero]
      exact hM0
    · exact hM i j v hij hv a hzero
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have hB0 : 0 ≤ 4 * M * omega μ R := by positivity
  have hterm : ∀ T ∈ (allEdges k).powerset,
      (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
          Odd T.card
        then pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      ≤ 4 * M * omega μ R := by
    intro T hT
    by_cases hQ : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
        Odd T.card
    · rw [if_pos hQ]
      by_cases hA : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsAcyclic
      · have hz : pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
            - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = 0 := by
          have hp := pbar_of_acyclic (μ := μ) (R := R) (H := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) hA
          rw [hp]
          ring
        rw [hz]
        exact hB0
      · have hbc := bip_completion (k := k) (γ := γ) hμ hQ.1 hM0
          (fun i j v hij hv a ha => hMpos i j v hij hv a (hμ.1 a))
        have hr := hrank T hT hQ.1 hQ.2 hA
        have hpow : M ^ (graphRank (SimpleGraph.fromEdgeSet
            (T : Set (Sym2 (Fin k)))) + 1 - 4) ≤ M := by
          apply pow_le_of_le_one hM0 hM1
          omega
        have hω0 : 0 ≤ 4 * omega μ R := by positivity
        have hb := hbc.2
        calc
          pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
              - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
              ≤ M ^ (graphRank (SimpleGraph.fromEdgeSet
                  (T : Set (Sym2 (Fin k)))) + 1 - 4) * (4 * omega μ R) := hb
          _ ≤ M * (4 * omega μ R) := by
                exact mul_le_mul_of_nonneg_right hpow hω0
          _ = 4 * M * omega μ R := by ring
    · simp only [hQ, if_false]
      exact hB0
  have hcardNk : (((allEdges k).powerset.card : ℝ)) = Nk k := by
    rw [Finset.card_powerset, card_allEdges, Nat.choose_two_right]
    unfold Nk Acoef
    norm_num
  unfold bipDefectOddSum
  calc
    (∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
            Odd T.card
          then pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
            - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0)
        ≤ ∑ T ∈ (allEdges k).powerset, (4 * M * omega μ R) :=
          Finset.sum_le_sum hterm
    _ = ((allEdges k).powerset.card : ℝ) * (4 * M * omega μ R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nk k) * (4 * M * omega μ R) := by rw [hcardNk]
    _ = 4 * (Nk k) * M * omega μ R := by ring

set_option maxHeartbeats 1000000 in
theorem closure_master_of_odd_rank_bound [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hrank : ∀ T ∈ (allEdges k).powerset,
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite →
      Odd T.card →
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsAcyclic →
      4 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))) :
    eventProb μ (GoodWord R)
      ≤ forestFunctional μ R - (1 - (Nk k) * M) * tau μ R
          - (1 - 8 * (Nk k) * M) * omega μ R := by
  exact closure_master_of_odd_bound (R := R) (M := M) hμ hM0 hM1 hM
    (bipDefectOddSum_le_of_rank_bound hμ hM0 hM1 hM hrank)
end UniformTuran
