import MathPaper.UniformTuran.OddReduction

/-!
# Lower bounds for the graph rank from acyclic subgraphs

We record that an acyclic subgraph with `m` edges forces the graph rank to
be at least `m`.  This is the form in which the rank lower bounds needed for
the closure estimate will be applied.
-/

namespace UniformTuran

open Finset

variable {k : ℕ}

lemma ncard_le_graphRank_of_acyclic_subgraph {A H : SimpleGraph (Fin k)}
    (hA : A.IsAcyclic) (hAH : A ≤ H) :
    A.edgeSet.ncard ≤ graphRank H := by
  obtain ⟨F, hAF, hFH, hFacyc, hFreach⟩ :=
    H.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hAH hA
  have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hAF) (Set.toFinite _)
  have h1 : graphRank F = F.edgeSet.ncard :=
    graphRank_eq_edgeSet_ncard_of_acyclic hFacyc
  have h2 : graphRank F = graphRank H :=
    graphRank_eq_of_reachable_eq hFreach
  rw [← h2, h1]
  exact hle

lemma graphRank_eq_sum_component_sizes (H : SimpleGraph (Fin k)) [Fintype H.ConnectedComponent] :
    graphRank H = ∑ c : H.ConnectedComponent, (c.supp.ncard - 1) := by
  classical

  have hsum := H.sum_connectedComponent_ncard_supp
  have hcard : Fintype.card H.ConnectedComponent = ∑ _c : H.ConnectedComponent, (1 : ℕ) :=
    Fintype.card_eq_sum_ones
  calc
    graphRank H = Nat.card (Fin k) - Nat.card H.ConnectedComponent := rfl
    _ = Fintype.card (Fin k) - Fintype.card H.ConnectedComponent := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    _ = (∑ c : H.ConnectedComponent, c.supp.ncard) - ∑ _c : H.ConnectedComponent, 1 := by
        rw [hsum, hcard]
        simp [Nat.card_eq_fintype_card]
    _ = ∑ c : H.ConnectedComponent, (c.supp.ncard - 1) := by
        symm
        exact Finset.sum_tsub_distrib (s := Finset.univ)
          (f := fun c : H.ConnectedComponent => c.supp.ncard)
          (g := fun _ => (1 : ℕ))
          (fun c _ => by
            have hpos := c.nonempty_supp.ncard_pos
            omega)

lemma graphRank_eq_card_sub_one_of_connected {G : SimpleGraph (Fin k)}
    [Nonempty (Fin k)] (hG : G.Connected) : graphRank G = k - 1 := by
  classical
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsub : Subsingleton G.ConnectedComponent := by
    constructor
    intro c d
    obtain ⟨v, hv⟩ := c.nonempty_supp
    obtain ⟨w, hw⟩ := d.nonempty_supp
    have hc : c = G.connectedComponentMk v :=
      ((SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp hv).symm
    have hd : d = G.connectedComponentMk w :=
      ((SimpleGraph.ConnectedComponent.mem_supp_iff d w).mp hw).symm
    rw [hc, hd]
    exact SimpleGraph.ConnectedComponent.sound (hG.preconnected v w)
  have hcard : Nat.card G.ConnectedComponent = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨hsub, ⟨G.connectedComponentMk (Classical.arbitrary (Fin k))⟩⟩
  unfold graphRank
  rw [hcard]
  simp

lemma graphRank_le_edgeSet_ncard (G : SimpleGraph (Fin k)) :
    graphRank G ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨F, hFG, hFacyc, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hrank : graphRank G = graphRank F := (graphRank_eq_of_reachable_eq hFreach).symm
  have hFcard : graphRank F = F.edgeSet.ncard := graphRank_eq_edgeSet_ncard_of_acyclic hFacyc
  have hsub : F.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hFG
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega
end UniformTuran
