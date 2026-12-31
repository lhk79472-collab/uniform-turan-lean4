import MathPaper.UniformTuran.FourCycleDefect

/-!
# Spanning forests of the standard four-cycle

Deleting any edge of `cycle4Graph` leaves a path through all four vertices.
We use this to show that the four edge-deleted graphs are exactly the
spanning forests of `cycle4Graph`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

lemma cycle4Graph_edgeSet_eq :
    cycle4Graph.edgeSet =
      (↑({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) :
        Set (Sym2 (Fin 4))) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
      rw [SimpleGraph.mem_edgeSet]
      fin_cases a <;> fin_cases b <;>
        simp [cycle4Graph, cycle4Adj]

lemma preconnected_of_adj_chain {T : SimpleGraph (Fin 4)} {a b c d : Fin 4}
    (hcover : (Finset.univ : Finset (Fin 4)) = {a, b, c, d})
    (hab : T.Adj a b) (hbc : T.Adj b c) (hcd : T.Adj c d) : T.Preconnected := by
  have habr : T.Reachable a b := hab.reachable
  have hbcr : T.Reachable b c := hbc.reachable
  have hcdr : T.Reachable c d := hcd.reachable
  have hbar : T.Reachable b a := habr.symm
  have hcbr : T.Reachable c b := hbcr.symm
  have hdcr : T.Reachable d c := hcdr.symm
  have hacr : T.Reachable a c := habr.trans hbcr
  have hbd : T.Reachable b d := hbcr.trans hcdr
  have hcar : T.Reachable c a := hacr.symm
  have hdbr : T.Reachable d b := hbd.symm
  have had : T.Reachable a d := hacr.trans hcdr
  have hdar : T.Reachable d a := had.symm
  have hu : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    have hx : x ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ x
    rw [hcover] at hx
    simpa using hx
  intro u v
  rcases hu u with rfl | rfl | rfl | rfl <;> rcases hu v with rfl | rfl | rfl | rfl <;>
    first
    | exact SimpleGraph.Reachable.refl _
    | exact habr | exact hbar | exact hbcr | exact hcbr
    | exact hcdr | exact hdcr | exact hacr | exact hcar
    | exact hbd | exact hdbr | exact had | exact hdar

lemma cycle4Graph_delete_edge_preconnected (e : Sym2 (Fin 4))
    (he : e ∈ cycle4Graph.edgeSet) :
    (cycle4Graph.deleteEdges {e}).Preconnected := by
  rw [cycle4Graph_edgeSet_eq] at he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · apply preconnected_of_adj_chain (a := 0) (b := 3) (c := 2) (d := 1)
    · decide
    · simp [cycle4Graph, cycle4Adj]
    · simp [cycle4Graph, cycle4Adj]
    · simp [cycle4Graph, cycle4Adj]
  · apply preconnected_of_adj_chain (a := 1) (b := 0) (c := 3) (d := 2)
    · decide
    · simp [cycle4Graph, cycle4Adj]
    · simp [cycle4Graph, cycle4Adj]
    · simp [cycle4Graph, cycle4Adj]
  · apply preconnected_of_adj_chain (a := 2) (b := 1) (c := 0) (d := 3)
    · decide
    · simp [cycle4Graph, cycle4Adj]
    · simp [cycle4Graph, cycle4Adj]
    · simp [cycle4Graph, cycle4Adj]
  · apply preconnected_of_adj_chain (a := 3) (b := 2) (c := 1) (d := 0)
    · decide
    · simp [cycle4Graph, cycle4Adj]
    · simp [cycle4Graph, cycle4Adj]
    · simp [cycle4Graph, cycle4Adj]

lemma cycle4Graph_delete_edge_isAcyclic (e : Sym2 (Fin 4))
    (he : e ∈ cycle4Graph.edgeSet) :
    (cycle4Graph.deleteEdges {e}).IsAcyclic := by
  classical
  let T := cycle4Graph.deleteEdges {e}
  have hpre := cycle4Graph_delete_edge_preconnected e he
  have hconn : T.Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨hpre, inferInstance⟩
  have hrank : graphRank T = 3 := by
    have h := graphRank_eq_card_sub_one_of_connected (k := 4) hconn
    simpa using h
  have hcard : T.edgeSet.ncard = 3 := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    have hsd := Set.ncard_sdiff (s := ({e} : Set (Sym2 (Fin 4))))
      (t := cycle4Graph.edgeSet) (by simpa using he)
    have hsingle : ({e} : Set (Sym2 (Fin 4))).ncard = 1 := by simp
    rw [hsd, hsingle]
    have h4 : cycle4Graph.edgeSet.ncard = 4 := cycle4Graph_edgeSet_ncard
    omega
  apply isAcyclic_of_ncard_edgeSet_eq_graphRank
  rw [hcard, hrank]

lemma cycle4Graph_delete_edge_isSpanningForest (e : Sym2 (Fin 4))
    (he : e ∈ cycle4Graph.edgeSet) :
    IsSpanningForest (cycle4Graph.deleteEdges {e}) cycle4Graph := by
  classical
  refine ⟨SimpleGraph.deleteEdges_le {e}, cycle4Graph_delete_edge_isAcyclic e he, ?_⟩
  intro U hTU hUH hUacyc
  by_contra hnot
  have hex : ∃ a b, U.Adj a b ∧ ¬ (cycle4Graph.deleteEdges {e}).Adj a b := by
    by_contra hex
    apply hnot
    intro a b hUab
    by_contra hT
    exact hex ⟨a, b, hUab, hT⟩
  obtain ⟨a, b, hUab, hnotTab⟩ := hex
  have hHab : cycle4Graph.Adj a b := hUH hUab
  have hnotTab' : ¬ (cycle4Graph.Adj a b ∧ s(a, b) ∉ ({e} : Set (Sym2 (Fin 4)))) := by
    rwa [SimpleGraph.deleteEdges_adj] at hnotTab
  have heq : s(a, b) = e := by
    by_contra hne
    exact hnotTab' ⟨hHab, by simpa using hne⟩
  have hHU : cycle4Graph ≤ U := by
    intro x y hxy
    by_cases hTxy : (cycle4Graph.deleteEdges {e}).Adj x y
    · exact hTU hTxy
    · have hnot' : ¬ (cycle4Graph.Adj x y ∧ s(x, y) ∉ ({e} : Set (Sym2 (Fin 4)))) := by
        rwa [SimpleGraph.deleteEdges_adj] at hTxy
      have hxy_e : s(x, y) = e := by
        by_contra hne
        exact hnot' ⟨hxy, by simpa using hne⟩
      rw [← heq] at hxy_e
      rcases Sym2.eq_iff.mp hxy_e with h | h
      · rcases h with ⟨rfl, rfl⟩
        exact hUab
      · rcases h with ⟨rfl, rfl⟩
        exact hUab.symm
  have hUeqH : U = cycle4Graph := le_antisymm hUH hHU
  rw [hUeqH] at hUacyc
  exact not_isAcyclic_cycle4Graph hUacyc
set_option maxHeartbeats 1000000 in
lemma spanningForests_cycle4Graph_eq :
    spanningForests cycle4Graph =
      (Finset.univ.filter (fun e : Sym2 (Fin 4) => e ∈ cycle4Graph.edgeSet)).image
        (fun e => cycle4Graph.deleteEdges {e}) := by
  classical
  apply Finset.ext
  intro T
  constructor
  · intro hTmem
    obtain ⟨hTH, hTacyc, -⟩ := mem_spanningForests.mp hTmem
    have hTreach := IsSpanningForest.reachable_eq (mem_spanningForests.mp hTmem)
    have hrankT : graphRank T = 3 := by
      rw [graphRank_eq_of_reachable_eq hTreach, graphRank_cycle4Graph]
    have hcardT : T.edgeSet.ncard = 3 := by
      have h := graphRank_eq_edgeSet_ncard_of_acyclic hTacyc
      omega
    have hdiff : (cycle4Graph.edgeSet \ T.edgeSet).Nonempty := by
      by_contra hne
      have hsub : cycle4Graph.edgeSet ⊆ T.edgeSet := by
        intro x hx
        by_contra hxT
        exact hne ⟨x, hx, hxT⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h4 : cycle4Graph.edgeSet.ncard = 4 := cycle4Graph_edgeSet_ncard
      omega
    obtain ⟨e, heH, heT⟩ := hdiff
    let Tdel := cycle4Graph.deleteEdges {e}
    have hTsub : T ≤ Tdel := by
      intro x y hxy
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hTH hxy, ?_⟩
      intro hxe
      apply heT
      rw [← hxe]
      exact (SimpleGraph.mem_edgeSet T).mp hxy
    have hdelncard : Tdel.edgeSet.ncard = 3 := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      have hsd := Set.ncard_sdiff (s := ({e} : Set (Sym2 (Fin 4))))
        (t := cycle4Graph.edgeSet) (by simpa using heH)
      have hsingle : ({e} : Set (Sym2 (Fin 4))).ncard = 1 := by simp
      rw [hsd, hsingle]
      have h4 : cycle4Graph.edgeSet.ncard = 4 := cycle4Graph_edgeSet_ncard
      omega
    have hedgeEq : T.edgeSet = Tdel.edgeSet := by
      by_contra hne
      have hstrict : T.edgeSet ⊂ Tdel.edgeSet :=
        Set.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeSet_mono hTsub, hne⟩
      have hlt := Set.ncard_lt_ncard hstrict
      omega
    have hTeq : T = Tdel := by
      rw [← SimpleGraph.fromEdgeSet_edgeSet T, ← SimpleGraph.fromEdgeSet_edgeSet Tdel, hedgeEq]
    rw [Finset.mem_image]
    refine ⟨e, ?_, hTeq.symm⟩
    simp [heH]
  · intro hTim
    rw [Finset.mem_image] at hTim
    obtain ⟨e, he, rfl⟩ := hTim
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [mem_spanningForests]
    exact cycle4Graph_delete_edge_isSpanningForest e he
