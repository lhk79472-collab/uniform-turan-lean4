import MathPaper.UniformTuran.ClosureFunctional
import MathPaper.UniformTuran.OddReduction

/-!
# Initial bounds toward the closure master inequality

We split the non-bipartite inclusion--exclusion sum by the sign of its
terms.  Terms with an odd number of edges are non-positive and may be
discarded from the upper bound; the even terms are the surviving positive
summands.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def nonBipEvenSum (μ : γ → ℝ) (R : PairRelations k γ) : ℝ := by
  classical
  exact ∑ T ∈ (allEdges k).powerset,
    if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
        Even T.card
      then pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0

lemma nonBipSum_le_evenPart (hμ : IsProbability μ) (R : PairRelations k γ) :
    nonBipSum μ R ≤ nonBipEvenSum μ R := by
  classical
  unfold nonBipSum nonBipEvenSum
  apply Finset.sum_le_sum
  intro T hT
  have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp hT
  have hpe := eventProb_BadAll_eq_pGraph (μ := μ) (R := R) hTsub
  by_cases hB : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
  · simp [hB]
  · by_cases hE : Even T.card
    · have hsign : (-1 : ℝ) ^ T.card = 1 := hE.neg_one_pow
      simp [hB, hE, hsign, hpe]
    · have hOdd : Odd T.card := Nat.not_even_iff_odd.mp hE
      have hsign : (-1 : ℝ) ^ T.card = -1 := hOdd.neg_one_pow
      have hnonneg : 0 ≤ eventProb μ (BadAll R T) := eventProb_nonneg hμ.1 _
      have hnotconj : ¬ (¬ (SimpleGraph.fromEdgeSet
          (T : Set (Sym2 (Fin k)))).IsBipartite ∧ Even T.card) := by
        rintro ⟨-, he⟩
        exact hE he
      rw [if_neg hnotconj, hsign]
      simp [hB]
      linarith
/-- The closure master inequality, reduced to the two sign bounds for the
non-bipartite and bipartite sums. -/
theorem closure_master_of_bounds {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M : ℝ}
    (hpos : nonBipSum μ R
      ≤ - tau μ R + (Nk k) * M * tau μ R + 4 * (Nk k) * M * omega μ R)
    (hbip : omega μ R - 4 * (Nk k) * M * omega μ R ≤ bipDefectSum μ R) :
    eventProb μ (GoodWord R)
      ≤ forestFunctional μ R - (1 - (Nk k) * M) * tau μ R
          - (1 - 8 * (Nk k) * M) * omega μ R := by
  have hdec := closure_decomposition μ R
  rw [hdec]
  calc
    forestFunctional μ R + nonBipSum μ R - bipDefectSum μ R
        ≤ forestFunctional μ R
            + (- tau μ R + (Nk k) * M * tau μ R
              + 4 * (Nk k) * M * omega μ R)
            - (omega μ R - 4 * (Nk k) * M * omega μ R) := by linarith
    _ = forestFunctional μ R - (1 - (Nk k) * M) * tau μ R
          - (1 - 8 * (Nk k) * M) * omega μ R := by ring

/-- The positive non-bipartite sum is bounded by `N_k(M τ + 4M ω)` once
the two rank-lower-bound hypotheses hold for its even-edge summands. -/
theorem nonBipEvenSum_le_of_rank_bounds [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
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
      4 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))) :
    nonBipEvenSum μ R
      ≤ (Nk k) * M * tau μ R + 4 * (Nk k) * M * omega μ R := by
  classical
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have homega4 : 0 ≤ 4 * M * omega μ R := by positivity
  have hpoint : ∀ T ∈ (allEdges k).powerset,
      (if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
          Even T.card
        then pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      ≤ M * tau μ R + 4 * M * omega μ R := by
    intro T hT
    by_cases hQ : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
        Even T.card
    · rw [if_pos hQ]
      let H : SimpleGraph (Fin k) := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
      change pGraph μ R H ≤ M * tau μ R + 4 * M * omega μ R
      by_cases htri : ContainsTriangle H
      · have hb := odd_reduction_of_containsTriangle (k := k) (γ := γ)
          hμ hM0 hM htri
        have hr := hrank3 T hT hQ.1 hQ.2
        have hpow : M ^ (graphRank H + 1 - 3) ≤ M := by
          apply pow_le_of_le_one hM0 hM1
          dsimp [H]
          omega
        have hb2 : pGraph μ R H ≤ M * tau μ R :=
          hb.trans (mul_le_mul_of_nonneg_right hpow htau0)
        exact hb2.trans (le_add_of_nonneg_right (by
          have : 0 ≤ 4 * M * omega μ R := by positivity
          exact this))
      · have hb := odd_reduction_triangleFree (k := k) (γ := γ)
          hμ hM0 hM hQ.1 htri
        have hr := hrank4 T hT hQ.1 htri hQ.2
        have hpow1 : M ^ (graphRank H + 1 - 3) ≤ M := by
          apply pow_le_of_le_one hM0 hM1
          dsimp [H]
          omega
        have hpow2 : M ^ (graphRank H + 1 - 4) ≤ M := by
          apply pow_le_of_le_one hM0 hM1
          dsimp [H]
          omega
        have hsum := add_le_add
          (mul_le_mul_of_nonneg_right hpow1 htau0)
          (mul_le_mul_of_nonneg_right hpow2 (by positivity : 0 ≤ 4 * omega μ R))
        have h4eq : M * (4 * omega μ R) = 4 * M * omega μ R := by ring
        rw [h4eq] at hsum
        exact hb.trans (by simpa [H] using hsum)
    · simp only [hQ, if_false]
      exact add_nonneg (mul_nonneg hM0 htau0) homega4
  have hcardNk : (((allEdges k).powerset.card : ℝ)) = Nk k := by
    rw [Finset.card_powerset, card_allEdges, Nat.choose_two_right]
    unfold Nk Acoef
    norm_num
  unfold nonBipEvenSum
  calc
    (∑ T ∈ (allEdges k).powerset,
        if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
            Even T.card
          then pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0)
        ≤ ∑ T ∈ (allEdges k).powerset, (M * tau μ R + 4 * M * omega μ R) :=
          Finset.sum_le_sum hpoint
    _ = ((allEdges k).powerset.card : ℝ) *
          (M * tau μ R + 4 * M * omega μ R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nk k) * (M * tau μ R + 4 * M * omega μ R) := by rw [hcardNk]
    _ = (Nk k) * M * tau μ R + 4 * (Nk k) * M * omega μ R := by ring

end UniformTuran
