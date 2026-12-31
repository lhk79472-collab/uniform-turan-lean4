import MathPaper.UniformTuran.Cycle4Forest

/-!
# Transferring the standard four-cycle to an arbitrary labelled four-cycle

A labelled four-cycle is obtained from `cycle4Graph` by an injective vertex
map; the remaining vertices are isolated.  We transfer the spanning-forest
description along this map.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ}
variable {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma mem_range_of_reachable_edges {G : SimpleGraph (Fin k)} {R : Set (Fin k)}
    {v x : Fin k} (hv : v ∈ R)
    (hedges : ∀ {a b : Fin k}, G.Adj a b → a ∈ R ∧ b ∈ R)
    (hr : G.Reachable v x) : x ∈ R := by
  classical
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hv
  | cons hadj rest ih => exact ih (hedges hadj).2

lemma eq_of_reachable_of_no_adj {G : SimpleGraph (Fin k)} {v x : Fin k}
    (hno : ∀ y, ¬ G.Adj v y) (hr : G.Reachable v x) : x = v := by
  classical
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj rest => exact (hno _ hadj).elim

lemma map_adj_of_injective {e : Fin 4 → Fin k} (he : Function.Injective e)
    (G : SimpleGraph (Fin 4)) (a b : Fin k) :
    (G.map e).Adj a b ↔ ∃ u v, G.Adj u v ∧ e u = a ∧ e v = b := by
  let emb : Fin 4 ↪ Fin k := ⟨e, he⟩
  change (G.map emb).Adj a b ↔ ∃ u v, G.Adj u v ∧ e u = a ∧ e v = b
  exact SimpleGraph.map_adj emb G a b

set_option maxHeartbeats 1000000 in
lemma graphRank_map_of_preconnected {G : SimpleGraph (Fin 4)} {e : Fin 4 → Fin k} (he : Function.Injective e) (hGpre : G.Preconnected) :
    graphRank (G.map e) = 3 := by
  classical
  let H := G.map e
  let R : Set (Fin k) := Set.range e
  have hRcard : R.ncard = 4 := by
    simpa [R] using Set.ncard_range_of_injective he
  have hedgesR : ∀ {a b : Fin k}, H.Adj a b → a ∈ R ∧ b ∈ R := by
    intro a b hab
    let emb : Fin 4 ↪ Fin k := ⟨e, he⟩
    have hab' : (G.map emb).Adj a b := hab
    rw [SimpleGraph.map_adj] at hab'
    obtain ⟨i, j, hij, hi, hj⟩ := hab'
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  let fhom : G →g H :=
    ⟨e, by
      intro a b hab
      change (G.map e).Adj (e a) (e b)
      let emb : Fin 4 ↪ Fin k := ⟨e, he⟩
      have : (G.map emb).Adj (e a) (e b) := by
        rw [SimpleGraph.map_adj]
        exact ⟨a, b, hab, rfl, rfl⟩
      simpa [emb] using this⟩
  let c0 : H.ConnectedComponent := H.connectedComponentMk (e 0)
  have hc0sub : c0.supp ⊆ R := by
    intro x hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx
    have hr : H.Reachable x (e 0) := SimpleGraph.ConnectedComponent.exact hx
    exact mem_range_of_reachable_edges (G := H) (R := R) ⟨0, rfl⟩ hedgesR hr.symm
  have hRsub : R ⊆ c0.supp := by
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Reachable.map fhom
        (hGpre 0 i))).symm
  have hc0supp : c0.supp = R := Set.Subset.antisymm hc0sub hRsub
  have hc0card : c0.supp.ncard = 4 := by
    rw [hc0supp]
    exact hRcard
  haveI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hother : ∀ c : H.ConnectedComponent, c ≠ c0 → c.supp.ncard - 1 = 0 := by
    intro c hc
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hmkc : H.connectedComponentMk v = c :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp hv
    have hvR : v ∉ R := by
      intro hvR
      have hmkc0 : H.connectedComponentMk v = c0 :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff c0 v).mp (by rwa [hc0supp])
      exact hc (hmkc.symm.trans hmkc0)
    have hno : ∀ y, ¬ H.Adj v y := fun y h => hvR (hedgesR h).1
    have hsubsing : c.supp ⊆ {v} := by
      intro x hx
      have hxmk : H.connectedComponentMk x = c :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
      have hvx : H.connectedComponentMk v = H.connectedComponentMk x := by
        rw [hmkc, hxmk]
      have hr : H.Reachable v x := SimpleGraph.ConnectedComponent.exact hvx
      have hxv : x = v := eq_of_reachable_of_no_adj hno hr
      simp [hxv]
    have hcardle : c.supp.ncard ≤ 1 := by
      have h := Set.ncard_le_ncard hsubsing (Set.toFinite _)
      simpa using h
    have hpos := c.nonempty_supp.ncard_pos
    omega
  rw [graphRank_eq_sum_component_sizes H]
  have hdecomp := Finset.add_sum_erase
    (Finset.univ : Finset H.ConnectedComponent)
    (fun c : H.ConnectedComponent => c.supp.ncard - 1) (Finset.mem_univ c0)
  rw [← hdecomp]
  have hrestzero : ∑ c ∈ (Finset.univ : Finset H.ConnectedComponent).erase c0,
      (c.supp.ncard - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    exact hother c (Finset.mem_erase.mp hc).1
  rw [hrestzero, add_zero, hc0card]

lemma graphRank_map_cycle4Graph {e : Fin 4 → Fin k} (he : Function.Injective e) :
    graphRank (cycle4Graph.map e) = 3 :=
  graphRank_map_of_preconnected he cycle4Graph_connected.preconnected

lemma IsFourCycleGraph.eq_map {H : SimpleGraph (Fin k)} (hH : IsFourCycleGraph H) :
    ∃ e : Fin 4 → Fin k, Function.Injective e ∧ H = cycle4Graph.map e := by
  classical
  obtain ⟨e, he, hiff, hsurj⟩ := hH
  refine ⟨e, he, ?_⟩
  apply SimpleGraph.ext
  funext a b
  apply propext
  constructor
  · intro hab
    obtain ⟨i, j, hi, hj⟩ := hsurj a b hab
    subst a
    subst b
    rw [map_adj_of_injective he]
    exact ⟨i, j, (hiff i j).mp hab, rfl, rfl⟩
  · intro hab
    rw [map_adj_of_injective he] at hab
    obtain ⟨i, j, hij, hi, hj⟩ := hab
    rw [← hi, ← hj]
    exact (hiff i j).mpr hij

lemma graphRank_of_isFourCycleGraph {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) : graphRank H = 3 := by
  obtain ⟨e, he, rfl⟩ := hH.eq_map
  exact graphRank_map_cycle4Graph he

lemma not_isAcyclic_of_isFourCycleGraph {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) : ¬ H.IsAcyclic := by
  intro ha
  have h1 := graphRank_eq_edgeSet_ncard_of_acyclic ha
  have h2 : graphRank H = 3 := graphRank_of_isFourCycleGraph hH
  have h3 : H.edgeSet.ncard = 4 := hH.ncard_edgeSet_eq_four
  omega

set_option maxHeartbeats 1000000 in
lemma map_delete_cycle_edge_eq {e : Fin 4 → Fin k} (he : Function.Injective e)
    {i j : Fin 4} (hij : cycle4Graph.Adj i j) :
    (cycle4Graph.map e).deleteEdges {s(e i, e j)}
      = (cycle4Graph.deleteEdges {s(i, j)}).map e := by
  classical
  ext a b
  rw [SimpleGraph.deleteEdges_adj, map_adj_of_injective he, map_adj_of_injective he]
  constructor
  · rintro ⟨hHab, hne⟩
    obtain ⟨u, v, huv, hu, hv⟩ := hHab
    refine ⟨u, v, ?_, hu, hv⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨huv, ?_⟩
    intro hEq
    apply hne
    have hEq' : s(e u, e v) = s(e i, e j) := by
      simpa using congrArg (Sym2.map e) hEq
    simpa [hu, hv] using hEq'
  · rintro ⟨u, v, huv, hu, hv⟩
    rw [SimpleGraph.deleteEdges_adj] at huv
    obtain ⟨huv, hne⟩ := huv
    refine ⟨?_, ?_⟩
    · exact ⟨u, v, huv, hu, hv⟩
    · simp only [Set.mem_singleton_iff]
      intro hEq
      have hEq' : s(e u, e v) = s(e i, e j) := by
        simpa [hu, hv] using hEq
      have hmap : Sym2.map e s(u, v) = Sym2.map e s(i, j) := by
        simpa using hEq'
      have := Sym2.map.injective he hmap
      have hne' : s(u, v) ≠ s(i, j) := by simpa using hne
      exact hne' this

set_option maxHeartbeats 1000000 in
lemma graphRank_delete_edge_of_isFourCycleGraph {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) {f : Sym2 (Fin k)} (hf : f ∈ H.edgeSet) :
    graphRank (H.deleteEdges {f}) = 3 := by
  classical
  obtain ⟨e, he, rfl⟩ := hH.eq_map
  induction f using Sym2.ind with
  | _ a b =>
    have hadj : (cycle4Graph.map e).Adj a b := by
      simpa [SimpleGraph.mem_edgeSet] using hf
    rw [map_adj_of_injective he] at hadj
    obtain ⟨i, j, hij, hi, hj⟩ := hadj
    rw [← hi, ← hj, map_delete_cycle_edge_eq he hij]
    have hmem : s(i, j) ∈ cycle4Graph.edgeSet := by
      simpa [SimpleGraph.mem_edgeSet] using hij
    exact graphRank_map_of_preconnected he
      (cycle4Graph_delete_edge_preconnected s(i, j) hmem)
set_option maxHeartbeats 1000000 in
lemma isAcyclic_delete_edge_of_isFourCycleGraph {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) {f : Sym2 (Fin k)} (hf : f ∈ H.edgeSet) :
    (H.deleteEdges {f}).IsAcyclic := by
  classical
  have hrank := graphRank_delete_edge_of_isFourCycleGraph hH hf
  have hcard : (H.deleteEdges {f}).edgeSet.ncard = 3 := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    have hsd := Set.ncard_sdiff (s := ({f} : Set (Sym2 (Fin k))))
      (t := H.edgeSet) (by simpa using hf)
    have hsingle : ({f} : Set (Sym2 (Fin k))).ncard = 1 := by simp
    rw [hsd, hsingle]
    have h4 : H.edgeSet.ncard = 4 := hH.ncard_edgeSet_eq_four
    omega
  apply isAcyclic_of_ncard_edgeSet_eq_graphRank
  rw [hcard, hrank]

set_option maxHeartbeats 1000000 in
lemma delete_edge_isSpanningForest_of_isFourCycleGraph {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) {f : Sym2 (Fin k)} (hf : f ∈ H.edgeSet) :
    IsSpanningForest (H.deleteEdges {f}) H := by
  classical
  refine ⟨SimpleGraph.deleteEdges_le {f},
    isAcyclic_delete_edge_of_isFourCycleGraph hH hf, ?_⟩
  intro U hTU hUH hUacyc
  by_contra hnot
  have hex : ∃ a b, U.Adj a b ∧ ¬ (H.deleteEdges {f}).Adj a b := by
    by_contra hex
    apply hnot
    intro a b hUab
    by_contra hT
    exact hex ⟨a, b, hUab, hT⟩
  obtain ⟨a, b, hUab, hnotTab⟩ := hex
  have hHab : H.Adj a b := hUH hUab
  have hnotTab' : ¬ (H.Adj a b ∧ s(a, b) ∉ ({f} : Set (Sym2 (Fin k)))) := by
    rwa [SimpleGraph.deleteEdges_adj] at hnotTab
  have heq : s(a, b) = f := by
    by_contra hne
    exact hnotTab' ⟨hHab, by simpa using hne⟩
  have hHU : H ≤ U := by
    intro x y hxy
    by_cases hTxy : (H.deleteEdges {f}).Adj x y
    · exact hTU hTxy
    · have hnot' : ¬ (H.Adj x y ∧ s(x, y) ∉ ({f} : Set (Sym2 (Fin k)))) := by
        rwa [SimpleGraph.deleteEdges_adj] at hTxy
      have hxy_f : s(x, y) = f := by
        by_contra hne
        exact hnot' ⟨hxy, by simpa using hne⟩
      rw [← heq] at hxy_f
      rcases Sym2.eq_iff.mp hxy_f with h | h
      · rcases h with ⟨rfl, rfl⟩
        exact hUab
      · rcases h with ⟨rfl, rfl⟩
        exact hUab.symm
  have hUeqH : U = H := le_antisymm hUH hHU
  rw [hUeqH] at hUacyc
  exact not_isAcyclic_of_isFourCycleGraph hH hUacyc

set_option maxHeartbeats 1000000 in
lemma spanningForests_of_isFourCycleGraph {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) :
    spanningForests H =
      (Finset.univ.filter (fun e : Sym2 (Fin k) => e ∈ H.edgeSet)).image
        (fun e => H.deleteEdges {e}) := by
  classical
  apply Finset.ext
  intro T
  constructor
  · intro hTmem
    obtain ⟨hTH, hTacyc, -⟩ := mem_spanningForests.mp hTmem
    have hTreach := IsSpanningForest.reachable_eq (mem_spanningForests.mp hTmem)
    have hrankT : graphRank T = 3 := by
      rw [graphRank_eq_of_reachable_eq hTreach, graphRank_of_isFourCycleGraph hH]
    have hcardT : T.edgeSet.ncard = 3 := by
      have h := graphRank_eq_edgeSet_ncard_of_acyclic hTacyc
      omega
    have hdiff : (H.edgeSet \ T.edgeSet).Nonempty := by
      by_contra hne
      have hsub : H.edgeSet ⊆ T.edgeSet := by
        intro x hx
        by_contra hxT
        exact hne ⟨x, hx, hxT⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h4 : H.edgeSet.ncard = 4 := hH.ncard_edgeSet_eq_four
      omega
    obtain ⟨e, heH, heT⟩ := hdiff
    let Tdel := H.deleteEdges {e}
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
      have hsd := Set.ncard_sdiff (s := ({e} : Set (Sym2 (Fin k))))
        (t := H.edgeSet) (by simpa using heH)
      have hsingle : ({e} : Set (Sym2 (Fin k))).ncard = 1 := by simp
      rw [hsd, hsingle]
      have h4 : H.edgeSet.ncard = 4 := hH.ncard_edgeSet_eq_four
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
    exact delete_edge_isSpanningForest_of_isFourCycleGraph hH he

set_option maxHeartbeats 1000000 in
lemma pbar_sub_pGraph_of_isFourCycleGraph {μ : γ → ℝ} {R : PairRelations k γ}
    {H : SimpleGraph (Fin k)} (hH : IsFourCycleGraph H) :
    pbar μ R H - pGraph μ R H = omegaComponent μ R H := by
  classical
  let ES : Finset (Sym2 (Fin k)) :=
    Finset.univ.filter (fun f : Sym2 (Fin k) => f ∈ H.edgeSet)
  have hEScard : ES.card = 4 := by
    have hset : (ES : Set (Sym2 (Fin k))) = H.edgeSet := by
      ext x
      simp [ES]
    have h := Set.ncard_coe_finset ES
    rw [← h, hset, hH.ncard_edgeSet_eq_four]
  have hinj : Set.InjOn (fun f : Sym2 (Fin k) => H.deleteEdges {f}) ES := by
    intro f hf g hg hEq
    have hfH : f ∈ H.edgeSet := (Finset.mem_filter.mp hf).2
    have hgH : g ∈ H.edgeSet := (Finset.mem_filter.mp hg).2
    by_contra hne
    have hgmem : g ∈ (H.deleteEdges {f}).edgeSet := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨hgH, by simpa using (fun hgf : g = f => hne hgf.symm)⟩
    have hEq' : H.deleteEdges {f} = H.deleteEdges {g} := hEq
    rw [hEq', SimpleGraph.edgeSet_deleteEdges] at hgmem
    exact hgmem.2 (by simp)
  have hpbar : pbar μ R H =
      (1 / 4 : ℝ) * ∑ f ∈ ES, pGraph μ R (H.deleteEdges {f}) := by
    unfold pbar
    rw [spanningForests_of_isFourCycleGraph hH]
    rw [Finset.sum_image (s := ES) (g := fun f => H.deleteEdges {f})
      (f := fun T => pGraph μ R T)
      (by intro f hf g hg h; exact hinj hf hg h)]
    rw [Finset.card_image_of_injOn hinj, hEScard]
    ring
  unfold omegaComponent
  rw [hpbar]

end UniformTuran
