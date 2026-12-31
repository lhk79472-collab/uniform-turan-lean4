import MathPaper.UniformTuran.InclusionExclusion
import MathPaper.UniformTuran.ForestRank
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# The signed forest functional and the inclusion--exclusion decomposition

This file defines the signed spanning-forest functional `L` of Section 4
and rewrites the full inclusion--exclusion sum into `L` plus the
non-bipartite terms and the bipartite closure defects.
-/

namespace UniformTuran

open Finset

section Basic

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma edgeSet_fromEdgeSet_of_subset_allEdges {T : Finset (Sym2 (Fin k))}
    (hT : T ⊆ allEdges k) :
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet = T := by
  classical
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · intro he
    exact he.1
  · intro he
    refine ⟨he, ?_⟩
    have := hT he
    rw [mem_allEdges] at this
    simpa [Sym2.mem_diagSet] using this

lemma eventProb_BadAll_eq_pGraph {μ : γ → ℝ} {R : PairRelations k γ}
    {T : Finset (Sym2 (Fin k))} (hT : T ⊆ allEdges k) :
    eventProb μ (BadAll R T)
      = pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
  classical
  unfold pGraph
  apply eventProb_congr
  intro c
  rw [graphEvent_iff_symBad]
  have hset := edgeSet_fromEdgeSet_of_subset_allEdges hT
  rw [hset]
  rfl

/-- The signed spanning-forest functional `L` of equation
`(eq:forest-functional)`. -/
noncomputable def forestFunctional (μ : γ → ℝ) (R : PairRelations k γ) : ℝ := by
  classical
  exact ∑ T ∈ (allEdges k).powerset,
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
      then (-1 : ℝ) ^ T.card *
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0

/-- The sum of the signed probabilities of the non-bipartite edge sets. -/
noncomputable def nonBipSum (μ : γ → ℝ) (R : PairRelations k γ) : ℝ := by
  classical
  exact ∑ T ∈ (allEdges k).powerset,
    if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
      then (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T)
      else 0

/-- The sum of the bipartite closure defects `pbar(H) - p(H)`. -/
noncomputable def bipDefectSum (μ : γ → ℝ) (R : PairRelations k γ) : ℝ := by
  classical
  exact ∑ T ∈ (allEdges k).powerset,
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
      then (-1 : ℝ) ^ T.card *
        (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          - eventProb μ (BadAll R T))
      else 0

/-- **Inclusion--exclusion decomposition with closure defects**:
`d = L + (non-bipartite terms) − (bipartite completion defects)`. -/
theorem closure_decomposition (μ : γ → ℝ) (R : PairRelations k γ) :
    eventProb μ (GoodWord R)
      = forestFunctional μ R + nonBipSum μ R - bipDefectSum μ R := by
  classical
  rw [inclusion_exclusion μ R]
  unfold forestFunctional nonBipSum bipDefectSum
  let P : Finset (Sym2 (Fin k)) → Prop := fun T =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
  have hpt : ∀ T ∈ (allEdges k).powerset,
      (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T)
        = (if P T then (-1 : ℝ) ^ T.card *
              pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) else 0)
          + (if ¬ P T then (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T) else 0)
          - (if P T then (-1 : ℝ) ^ T.card *
              (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
                - eventProb μ (BadAll R T)) else 0) := by
    intro T _
    by_cases hP : P T
    · simp [hP]
      ring
    · simp [hP]
  rw [Finset.sum_congr rfl hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma card_allEdges (k : ℕ) : (allEdges k).card = Nat.choose k 2 := by
  classical
  have hfilter : allEdges k = Finset.univ.filter
      (fun e : Sym2 (Fin k) => ¬ e.IsDiag) := by
    ext e
    simp [allEdges]
  rw [hfilter, ← Fintype.card_subtype (fun e : Sym2 (Fin k) => ¬ e.IsDiag)]
  rw [Sym2.card_subtype_not_diag]
  simp

lemma abs_pbar_le_one {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : |pbar μ R H| ≤ 1 := by
  rw [abs_le]
  constructor
  · linarith [pbar_nonneg hμ.1 R H]
  · exact pbar_le_one hμ R H

lemma abs_forestFunctional_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) : |forestFunctional μ R| ≤ Nk k := by
  classical
  unfold forestFunctional
  calc
    |∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
          then (-1 : ℝ) ^ T.card *
            pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0|
        ≤ ∑ T ∈ (allEdges k).powerset,
            |if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
              then (-1 : ℝ) ^ T.card *
                pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
              else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ (allEdges k).powerset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro T _
          by_cases hP : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
          · simp [hP]
            exact abs_pbar_le_one hμ R _
          · simp [hP]
    _ = ((allEdges k).powerset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (2 : ℝ) ^ (allEdges k).card := by
          rw [Finset.card_powerset]
          simp
    _ = Nk k := by
          rw [card_allEdges, Nat.choose_two_right]
          unfold Nk Acoef
          rfl



lemma abs_eventProb_le_one {μ : γ → ℝ} (hμ : IsProbability μ)
    {k : ℕ} (P : (Fin k → γ) → Prop) [DecidablePred P] :
    |eventProb μ P| ≤ 1 := by
  rw [abs_le]
  constructor
  · linarith [eventProb_nonneg hμ.1 P]
  · exact eventProb_le_one hμ P

lemma abs_bipDefect_term_le_one {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (T : Finset (Sym2 (Fin k))) :
    |pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        - eventProb μ (BadAll R T)| ≤ 1 := by
  have h1 : 0 ≤ pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) :=
    pbar_nonneg hμ.1 R _
  have h2 : pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) ≤ 1 :=
    pbar_le_one hμ R _
  have h3 : 0 ≤ eventProb μ (BadAll R T) := eventProb_nonneg hμ.1 _
  have h4 : eventProb μ (BadAll R T) ≤ 1 := eventProb_le_one hμ _
  rw [abs_le]
  constructor <;> linarith

lemma abs_nonBipSum_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) : |nonBipSum μ R| ≤ Nk k := by
  classical
  unfold nonBipSum
  calc
    |∑ T ∈ (allEdges k).powerset,
        if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
          then (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T) else 0|
        ≤ ∑ T ∈ (allEdges k).powerset,
            |if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
              then (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ (allEdges k).powerset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro T _
          by_cases hP : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
          · simp [hP]
            exact abs_eventProb_le_one hμ (BadAll R T)
          · simp [hP]
    _ = (2 : ℝ) ^ (allEdges k).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset]
          simp
    _ = Nk k := by
          rw [card_allEdges, Nat.choose_two_right]
          unfold Nk Acoef
          rfl

lemma abs_bipDefectSum_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) : |bipDefectSum μ R| ≤ Nk k := by
  classical
  unfold bipDefectSum
  calc
    |∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
          then (-1 : ℝ) ^ T.card *
            (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
              - eventProb μ (BadAll R T))
          else 0|
        ≤ ∑ T ∈ (allEdges k).powerset,
            |if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
              then (-1 : ℝ) ^ T.card *
                (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
                  - eventProb μ (BadAll R T))
              else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ (allEdges k).powerset, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro T _
          by_cases hP : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
          · simp [hP]
            exact abs_bipDefect_term_le_one hμ R T
          · simp [hP]
    _ = (2 : ℝ) ^ (allEdges k).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset]
          simp
    _ = Nk k := by
          rw [card_allEdges, Nat.choose_two_right]
          unfold Nk Acoef
          rfl

lemma closure_le_forestFunctional_add {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) :
    eventProb μ (GoodWord R) ≤ forestFunctional μ R + 2 * Nk k := by
  have hdec := closure_decomposition μ R
  have h1 := (abs_le.mp (abs_nonBipSum_le hμ R)).2
  have h2 := (abs_le.mp (abs_bipDefectSum_le hμ R)).1
  linarith

lemma forestFunctional_sub_le_closure {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) :
    forestFunctional μ R - 2 * Nk k ≤ eventProb μ (GoodWord R) := by
  have hdec := closure_decomposition μ R
  have h1 := (abs_le.mp (abs_nonBipSum_le hμ R)).1
  have h2 := (abs_le.mp (abs_bipDefectSum_le hμ R)).2
  linarith

end Basic

end UniformTuran
