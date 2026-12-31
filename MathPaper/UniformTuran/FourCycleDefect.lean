import MathPaper.UniformTuran.GraphRankBounds
import MathPaper.UniformTuran.FourCycles

/-!
# The exact defect of a labelled four-cycle

A four-cycle is bipartite and its only spanning forests are obtained by
deleting one cycle edge.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma isBipartite_of_isFourCycleGraph {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) : H.IsBipartite := by
  classical
  obtain ⟨e, he, hiff, hsurj⟩ := hH
  let c : Fin 4 → Fin 2 := fun i => if i.val % 2 = 0 then 0 else 1
  have hc : ∀ i j, cycle4Adj i j → c i ≠ c j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c, cycle4Adj] at hij ⊢
  let col : Fin k → Fin 2 := fun v =>
    if h : ∃ i, e i = v then c (Classical.choose h) else 0
  refine ⟨⟨col, ?_⟩⟩
  intro a b hab
  obtain ⟨i, j, rfl, rfl⟩ := hsurj a b hab
  have hci : col (e i) = c i := by
    have hex : ∃ r, e r = e i := ⟨i, rfl⟩
    simp only [col, dif_pos hex]
    rw [he (Classical.choose_spec hex)]
  have hcj : col (e j) = c j := by
    have hex : ∃ r, e r = e j := ⟨j, rfl⟩
    simp only [col, dif_pos hex]
    rw [he (Classical.choose_spec hex)]
  rw [hci, hcj]
  exact hc i j ((hiff i j).mp hab)

lemma isAcyclic_of_ncard_edgeSet_eq_graphRank {G : SimpleGraph (Fin k)}
    (h : G.edgeSet.ncard = graphRank G) : G.IsAcyclic := by
  classical
  by_contra hna
  obtain ⟨F, hFG, hFacyc, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hFcard : graphRank F = graphRank G := graphRank_eq_of_reachable_eq hFreach
  have hFn : F.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← graphRank_eq_edgeSet_ncard_of_acyclic hFacyc, hFcard, ← h]
  have hsub : F.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hFG
  have heq : F.edgeSet = G.edgeSet := by
    by_contra hne
    have hstrict : F.edgeSet ⊂ G.edgeSet :=
      Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt := Set.ncard_lt_ncard hstrict
    omega
  have hFG_eq : F = G := by
    rw [← SimpleGraph.fromEdgeSet_edgeSet F, ← SimpleGraph.fromEdgeSet_edgeSet G, heq]
  apply hna
  rw [← hFG_eq]
  exact hFacyc
lemma cycle4Graph_eq_cycleGraph4 : cycle4Graph = SimpleGraph.cycleGraph 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycle4Graph, cycle4Adj, SimpleGraph.cycleGraph_adj] <;> decide

lemma cycle4Graph_connected : cycle4Graph.Connected := by
  rw [cycle4Graph_eq_cycleGraph4]
  simpa using (SimpleGraph.connected_cycleGraph_add_one (n := 3))
lemma graphRank_cycle4Graph : graphRank cycle4Graph = 3 := by
  have h := graphRank_eq_card_sub_one_of_connected (k := 4) cycle4Graph_connected
  simpa using h

lemma not_isAcyclic_cycle4Graph : ¬ cycle4Graph.IsAcyclic := by
  intro h
  have h1 := graphRank_eq_edgeSet_ncard_of_acyclic h
  have h2 : graphRank cycle4Graph = 3 := graphRank_cycle4Graph
  have h3 : cycle4Graph.edgeSet.ncard = 4 := cycle4Graph_edgeSet_ncard
  omega
end UniformTuran
