import MathPaper.UniformTuran.CoreExtension

namespace UniformTuran

open Finset

variable {k : ℕ}

set_option maxHeartbeats 1000000 in
/-- A tree spanning a connected core on `U` has exactly `|U|-1` edges. -/
lemma ncard_edgeSet_of_tree_core {T J : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hTacyc : T.IsAcyclic) (hTJ : T ≤ J)
    (hJ : ∀ i j, J.Adj i j → i ∈ U ∧ j ∈ U)
    (hconn : ∀ i ∈ U, ∀ j ∈ U, T.Reachable i j) (hU : U.Nonempty) :
    T.edgeSet.ncard = U.card - 1 := by
  classical
  obtain ⟨x, hx⟩ := hU
  have hTU : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U :=
    fun i j h => hJ i j (hTJ h)
  let H : SimpleGraph {v : Fin k // v ∈ U} := T.induce (U : Set (Fin k))
  have hHconn : H.Connected := connected_induce_of_core hTU hconn hx
  have hHacyc : H.IsAcyclic := hTacyc.induce (U : Set (Fin k))
  have hHtree : H.IsTree := ⟨hHconn, hHacyc⟩
  have hHcard0 : H.edgeSet.ncard + 1 = Nat.card {v : Fin k // v ∈ U} :=
    (SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card).mp hHtree |>.2
  have hHcardU : Nat.card {v : Fin k // v ∈ U} = U.card := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [hHcardU] at hHcard0
  have hsupp : T.support ⊆ (U : Set (Fin k)) := by
    intro v hv
    rw [SimpleGraph.mem_support] at hv
    obtain ⟨w, hvw⟩ := hv
    exact (hTU v w hvw).1
  have hHncard : H.edgeSet.ncard = T.edgeSet.ncard :=
    ncard_edgeSet_induce_of_support_subset hsupp
  rw [hHncard] at hHcard0
  omega

end UniformTuran
