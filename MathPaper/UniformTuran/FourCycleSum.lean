import MathPaper.UniformTuran.FourCycleMap
import MathPaper.UniformTuran.BipDefectLower

/-!
# The four-cycle contribution to the bipartite defect sum

The pointwise identity `pbar H − p H = ω_C` for labelled four-cycles is
summed over all four-cycles and compared with `bipDefectEvenSum`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def fourEdgeFinset (H : SimpleGraph (Fin k)) : Finset (Sym2 (Fin k)) :=
  Finset.univ.filter (fun e : Sym2 (Fin k) => e ∈ H.edgeSet)

lemma fourEdgeFinset_coe (H : SimpleGraph (Fin k)) :
    (fourEdgeFinset H : Set (Sym2 (Fin k))) = H.edgeSet := by
  ext e
  simp [fourEdgeFinset]

lemma fromEdgeSet_fourEdgeFinset (H : SimpleGraph (Fin k)) :
    SimpleGraph.fromEdgeSet (fourEdgeFinset H : Set (Sym2 (Fin k))) = H := by
  rw [fourEdgeFinset_coe]
  exact SimpleGraph.fromEdgeSet_edgeSet H

lemma fourEdgeFinset_subset_allEdges (H : SimpleGraph (Fin k)) :
    fourEdgeFinset H ⊆ allEdges k := by
  intro e he
  simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rw [mem_allEdges]
  exact SimpleGraph.not_isDiag_of_mem_edgeSet H he

lemma fourEdgeFinset_card_of_isFourCycleGraph {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) : (fourEdgeFinset H).card = 4 := by
  classical
  have hset : (fourEdgeFinset H : Set (Sym2 (Fin k))) = H.edgeSet := fourEdgeFinset_coe H
  have h := Set.ncard_coe_finset (fourEdgeFinset H)
  rw [← h, hset, hH.ncard_edgeSet_eq_four]

lemma fourEdgeFinset_injective_on_fourCycles :
    Set.InjOn fourEdgeFinset (fourCycles k : Set (SimpleGraph (Fin k))) := by
  intro H hH H' hH' hEq
  have hset : H.edgeSet = H'.edgeSet := by
    have := congrArg (fun s : Finset (Sym2 (Fin k)) => (s : Set (Sym2 (Fin k)))) hEq
    simpa [fourEdgeFinset_coe] using this
  rw [← SimpleGraph.fromEdgeSet_edgeSet H, ← SimpleGraph.fromEdgeSet_edgeSet H', hset]

set_option maxHeartbeats 1000000 in
lemma omega_le_bipDefectEvenSum (hμ : IsProbability μ) (R : PairRelations k γ) :
    omega μ R ≤ bipDefectEvenSum μ R := by
  classical
  let FS : Finset (Finset (Sym2 (Fin k))) :=
    (fourCycles k).image fourEdgeFinset
  have hinj : Set.InjOn fourEdgeFinset (fourCycles k : Set (SimpleGraph (Fin k))) :=
    fourEdgeFinset_injective_on_fourCycles
  have hsum : (∑ H ∈ fourCycles k, omegaComponent μ R H)
      = ∑ T ∈ FS,
          (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
            - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))) := by
    rw [Finset.sum_image (s := fourCycles k) (g := fourEdgeFinset) hinj]
    apply Finset.sum_congr rfl
    intro H hH
    rw [fromEdgeSet_fourEdgeFinset H]
    exact (pbar_sub_pGraph_of_isFourCycleGraph (mem_fourCycles.mp hH)).symm
  have hsubset : FS ⊆ (allEdges k).powerset.filter
      (fun T : Finset (Sym2 (Fin k)) =>
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧ Even T.card) := by
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨H, hHfour, rfl⟩ := hT
    have hH : IsFourCycleGraph H := mem_fourCycles.mp hHfour
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fourEdgeFinset_subset_allEdges H), ?_⟩
    constructor
    · rw [fromEdgeSet_fourEdgeFinset]
      exact isBipartite_of_isFourCycleGraph hH
    · rw [fourEdgeFinset_card_of_isFourCycleGraph hH]
      decide
  have hle : (∑ T ∈ FS,
          (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
            - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))))
      ≤ bipDefectEvenSum μ R := by
    unfold bipDefectEvenSum
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro T hT _
    exact pbar_sub_pGraph_nonneg hμ.1 R _
  unfold omega
  exact hsum.trans_le hle

end UniformTuran
