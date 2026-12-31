import MathPaper.UniformTuran.OddReductionGraph
import MathPaper.UniformTuran.GraphRankBounds
import MathPaper.UniformTuran.TriangleSum

/-!
# Rank lower bounds used in the closure master estimate

A triangle-free non-bipartite graph has an odd cycle of length at least five,
hence graph rank at least four.  The proof uses the component-size formula
for `graphRank` and the distinct vertices of a shortest odd closed walk.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

lemma four_le_graphRank_of_odd_closed_walk {G : SimpleGraph (Fin k)} {v : Fin k}
    {w : G.Walk v v} (hodd : Odd w.length)
    (hmin : ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length)
    (h4 : 4 ≤ w.length) : 4 ≤ graphRank G := by
  classical
  let f : Fin w.length → Fin k := fun i => w.getVert i.val
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hvalne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hvalne with hlt | hlt
    · exact shortest_odd_closed_walk_no_repeat hodd hmin hlt j.isLt hij
    · exact shortest_odd_closed_walk_no_repeat hodd hmin hlt i.isLt hij.symm
  let c0 : G.ConnectedComponent := G.connectedComponentMk v
  have hsub : (Finset.univ.image f : Set (Fin k)) ⊆ c0.supp := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    apply SimpleGraph.ConnectedComponent.sound
    have hreach : G.Reachable v (w.getVert i.val) :=
      w.reachable_of_mem_support w.start_mem_support (w.getVert_mem_support i.val)
    exact hreach.symm
  have hcardf : (Finset.univ.image f).card = w.length := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle_c0 : w.length ≤ c0.supp.ncard := by
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcard_range : (Finset.univ.image f : Set (Fin k)).ncard = w.length := by
      rw [Set.ncard_coe_finset, hcardf]
    rwa [hcard_range] at h
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [graphRank_eq_sum_component_sizes G]
  have hterm : c0.supp.ncard - 1 ≤ ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun c : G.ConnectedComponent => c.supp.ncard - 1)
      (by intro c _; exact Nat.zero_le _) (Finset.mem_univ c0)
    simpa using hs
  have h5 : 5 ≤ w.length := by
    rcases hodd with ⟨m, hm⟩
    omega
  omega

lemma four_le_graphRank_of_not_bipartite_not_containsTriangle
    {G : SimpleGraph (Fin k)} (hNB : ¬ G.IsBipartite) (htri : ¬ ContainsTriangle G) :
    4 ≤ graphRank G := by
  classical
  obtain ⟨v, w, hodd, hwlen⟩ := oddGirth_spec hNB
  have hmin : ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length := by
    intro u q hq
    rw [hwlen]
    exact oddGirth_le hNB hq
  have h4 : 4 ≤ w.length := four_le_length_of_shortest_odd_closed_walk hodd hmin htri
  have hranklower := four_le_graphRank_of_odd_closed_walk hodd hmin h4
  exact hranklower

lemma two_le_graphRank_of_containsTriangle {G : SimpleGraph (Fin k)}
    (htri : ContainsTriangle G) : 2 ≤ graphRank G := by
  classical
  obtain ⟨S, hS, hclique⟩ := htri
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hne
  let c0 : G.ConnectedComponent := G.connectedComponentMk v0
  have hsubS : (S : Set (Fin k)) ⊆ c0.supp := by
    intro x hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    apply SimpleGraph.ConnectedComponent.sound
    by_cases hxv : x = v0
    · subst hxv
      exact SimpleGraph.Reachable.refl _
    · have hadjS : (cliqueOn S).Adj v0 x := by
        rw [cliqueOn_adj]
        exact ⟨fun h => hxv h.symm, hv0, hx⟩
      exact (hclique hadjS).reachable.symm
  have hcard : 3 ≤ c0.supp.ncard := by
    have h := Set.ncard_le_ncard hsubS (Set.toFinite _)
    simpa [hS] using h
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [graphRank_eq_sum_component_sizes G]
  have hterm : c0.supp.ncard - 1 ≤ ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun c : G.ConnectedComponent => c.supp.ncard - 1)
      (by intro c _; exact Nat.zero_le _) (Finset.mem_univ c0)
    simpa using hs
  omega
set_option maxHeartbeats 1000000 in
lemma three_le_graphRank_of_containsTriangle_even_card {G : SimpleGraph (Fin k)}
    (htri : ContainsTriangle G) (hEven : Even G.edgeSet.ncard) :
    3 ≤ graphRank G := by
  classical
  by_contra hlt
  have hrankle : graphRank G ≤ 2 := by omega
  have hge := two_le_graphRank_of_containsTriangle htri
  have hrank2 : graphRank G = 2 := by omega
  obtain ⟨S, hS, hclique⟩ := htri
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hne
  let c0 : G.ConnectedComponent := G.connectedComponentMk v0
  have hsubS : (S : Set (Fin k)) ⊆ c0.supp := by
    intro x hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    apply SimpleGraph.ConnectedComponent.sound
    by_cases hxv : x = v0
    · subst hxv
      exact SimpleGraph.Reachable.refl _
    · have hadjS : (cliqueOn S).Adj v0 x := by
        rw [cliqueOn_adj]
        exact ⟨fun h => hxv h.symm, hv0, hx⟩
      exact (hclique hadjS).reachable.symm
  have hcard3 : 3 ≤ c0.supp.ncard := by
    have h := Set.ncard_le_ncard hsubS (Set.toFinite _)
    simpa [hS] using h
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hncard : ∀ c : G.ConnectedComponent, c.supp.ncard = Nat.card c := by
    intro c
    simp [Nat.card_eq_fintype_card]
  let f : G.ConnectedComponent → ℕ := fun c => c.supp.ncard - 1
  have hsum : ∑ c, f c = 2 := by
    rw [← hrank2, graphRank_eq_sum_component_sizes G]
  have hterm : f c0 ≤ ∑ c, f c := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := f) (by intro c _; exact Nat.zero_le _) (Finset.mem_univ c0)
    exact hs
  have hsumN : ∑ c : G.ConnectedComponent, (Nat.card c - 1) = 2 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro c _
    simp [f, hncard c]
  have htermN : Nat.card c0 - 1 ≤ ∑ c : G.ConnectedComponent, (Nat.card c - 1) := by
    simpa [f, hncard] using hterm
  have hc0Nat : Nat.card c0 - 1 = 2 := by
    have hcard3N : 3 ≤ Nat.card c0 := by
      have := hcard3
      rwa [hncard c0] at this
    omega
  have hc0 : f c0 = 2 := by
    simpa [f, hncard c0] using hc0Nat
  have hrest : ∑ c ∈ Finset.univ.erase c0, f c = 0 := by
    have hdec := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
      f (Finset.mem_univ c0)
    omega
  have hrestzero : ∀ c, c ≠ c0 → f c = 0 := by
    intro c hc
    have hmem : c ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0 := by
      simp [hc]
    have hnonneg : ∀ x ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
        0 ≤ f x := by
      intro x _; exact Nat.zero_le _
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest c hmem
  have hc0size : c0.supp.ncard = 3 := by
    rw [hncard c0]
    have hcard3N : 3 ≤ Nat.card c0 := by
      have := hcard3
      rwa [hncard c0] at this
    omega
  have hothersize : ∀ c, c ≠ c0 → c.supp.ncard = 1 := by
    intro c hc
    have hf := hrestzero c hc
    dsimp [f] at hf
    rw [hncard c]
    have hpos : 0 < Nat.card c := by
      have := c.nonempty_supp.ncard_pos
      simpa [hncard c] using this
    omega
  have hcomp_bound : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.edgeSet.ncard ≤ Nat.choose c.supp.ncard 2 := by
    intro c
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := c.toSimpleGraph)
    have hto : c.toSimpleGraph.edgeSet.ncard = c.toSimpleGraph.edgeFinset.card := by
      rw [← Set.ncard_coe_finset c.toSimpleGraph.edgeFinset]
      congr 1
      ext e
      simp [SimpleGraph.edgeFinset]
    have hcard : Fintype.card c = c.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, ← hncard c]
    rw [hcard] at h
    calc
      c.toSimpleGraph.edgeSet.ncard = c.toSimpleGraph.edgeFinset.card := hto
      _ ≤ Nat.choose c.supp.ncard 2 := h
  have hcompzero : ∀ c, c ≠ c0 → c.toSimpleGraph.edgeSet.ncard = 0 := by
    intro c hc
    have h := hcomp_bound c
    have hs := hothersize c hc
    rw [hs] at h
    have hchoose : Nat.choose 1 2 = 0 := by decide
    rw [hchoose] at h
    omega
  have htotal : G.edgeSet.ncard = c0.toSimpleGraph.edgeSet.ncard := by
    rw [← G.sum_connectedComponent_ncard_edgeSet]
    apply Finset.sum_eq_single c0
    · intro c _ hc
      exact hcompzero c hc
    · intro hnot
      exact (hnot (Finset.mem_univ c0)).elim
  have hle3 : G.edgeSet.ncard ≤ 3 := by
    rw [htotal]
    have h := hcomp_bound c0
    rw [hc0size] at h
    have hchoose3 : Nat.choose 3 2 = 3 := by decide
    rw [hchoose3] at h
    exact h
  have hge3 : 3 ≤ G.edgeSet.ncard := by
    have hsubedge : (triangleEdgeSet S : Set (Sym2 (Fin k))) ⊆ G.edgeSet := by
      intro e he
      have hmemclique : e ∈ (cliqueOn S).edgeSet := by
        rw [edgeSet_cliqueOn_eq_triangleEdgeSet]
        exact he
      exact SimpleGraph.edgeSet_mono hclique hmemclique
    have hcardtri : (triangleEdgeSet S : Set (Sym2 (Fin k))).ncard = 3 := by
      rw [Set.ncard_coe_finset, triangleEdgeSet_card hS]
    have h := Set.ncard_le_ncard hsubedge (Set.toFinite _)
    rwa [hcardtri] at h
  have heq3 : G.edgeSet.ncard = 3 := le_antisymm hle3 hge3
  rcases hEven with ⟨m, hm⟩
  omega
end UniformTuran
