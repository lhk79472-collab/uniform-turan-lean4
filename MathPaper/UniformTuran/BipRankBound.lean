import MathPaper.UniformTuran.OddBipBound

/-!
# Rank lower bounds for odd bipartite graphs

A non-acyclic bipartite graph contains a cycle of length at least four.
Using the component-size formula for `graphRank`, its rank is at least
`length - 1`.  This is the graph-theoretic input for the odd bipartite
defect estimate.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ}
variable {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma not_containsTriangle_of_isBipartite {G : SimpleGraph (Fin k)}
    (hB : G.IsBipartite) : ¬ ContainsTriangle G := by
  classical
  intro htri
  obtain ⟨S, hS, hclique⟩ := htri
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  obtain ⟨col⟩ := hB
  have h1 : col a ≠ col b := col.valid (hclique (by simp [cliqueOn_adj, hab]))
  have h2 : col a ≠ col c := col.valid (hclique (by simp [cliqueOn_adj, hac]))
  have h3 : col b ≠ col c := col.valid (hclique (by simp [cliqueOn_adj, hbc]))
  have key : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact key (col a) (col b) (col c) h1 h2 h3

set_option maxHeartbeats 1000000 in
lemma length_sub_one_le_graphRank_of_isCycle {G : SimpleGraph (Fin k)} {v : Fin k}
    {c : G.Walk v v} (hc : c.IsCycle) : c.length - 1 ≤ graphRank G := by
  classical
  let L := c.length
  let f : Fin L → Fin k := fun i => c.getVert (i.val + 1)
  have hinj : Function.Injective f := by
    intro i j hij
    have hi : i.val + 1 ∈ Set.Ioc 0 L := ⟨Nat.succ_pos _, by omega⟩
    have hj : j.val + 1 ∈ Set.Ioc 0 L := ⟨Nat.succ_pos _, by omega⟩
    have hget := hc.getVert_injOn hi hj hij
    apply Fin.ext
    omega
  let c0 : G.ConnectedComponent := G.connectedComponentMk v
  have hsub : (Finset.univ.image f : Set (Fin k)) ⊆ c0.supp := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    apply SimpleGraph.ConnectedComponent.sound
    have hreach : G.Reachable v (c.getVert (i.val + 1)) :=
      c.reachable_of_mem_support c.start_mem_support (c.getVert_mem_support (i.val + 1))
    exact hreach.symm
  have hcardf : (Finset.univ.image f).card = L := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle_c0 : L ≤ c0.supp.ncard := by
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcard_range : (Finset.univ.image f : Set (Fin k)).ncard = L := by
      rw [Set.ncard_coe_finset, hcardf]
    rwa [hcard_range] at h
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [graphRank_eq_sum_component_sizes G]
  have hterm : c0.supp.ncard - 1 ≤ ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun c : G.ConnectedComponent => c.supp.ncard - 1)
      (by intro c _; exact Nat.zero_le _) (Finset.mem_univ c0)
    simpa using hs
  omega

set_option maxHeartbeats 1000000 in
lemma component_supp_ncard_eq_four_of_isCycle_length_four {G : SimpleGraph (Fin k)}
    {v : Fin k} {c : G.Walk v v} (hc : c.IsCycle) (hlen : c.length = 4)
    (hrank : graphRank G = 3) :
    (G.connectedComponentMk v).supp.ncard = 4 := by
  classical
  let c0 : G.ConnectedComponent := G.connectedComponentMk v
  let f : Fin 4 → Fin k := fun i => c.getVert (i.val + 1)
  have hinj : Function.Injective f := by
    intro i j hij
    have hi : i.val + 1 ∈ Set.Ioc 0 c.length := by
      rw [hlen]
      exact ⟨Nat.succ_pos _, by have := i.isLt; omega⟩
    have hj : j.val + 1 ∈ Set.Ioc 0 c.length := by
      rw [hlen]
      exact ⟨Nat.succ_pos _, by have := j.isLt; omega⟩
    have hget := hc.getVert_injOn hi hj hij
    apply Fin.ext
    omega
  have hsub : (Finset.univ.image f : Set (Fin k)) ⊆ c0.supp := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    apply SimpleGraph.ConnectedComponent.sound
    have hreach : G.Reachable v (c.getVert (i.val + 1)) :=
      c.reachable_of_mem_support c.start_mem_support (c.getVert_mem_support (i.val + 1))
    exact hreach.symm
  have hcardf : (Finset.univ.image f).card = 4 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle : 4 ≤ c0.supp.ncard := by
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hrange : (Finset.univ.image f : Set (Fin k)).ncard = 4 := by
      rw [Set.ncard_coe_finset, hcardf]
    rwa [hrange] at h
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum := graphRank_eq_sum_component_sizes G
  have hterm : c0.supp.ncard - 1 ≤ ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun c : G.ConnectedComponent => c.supp.ncard - 1)
      (by intro c _; exact Nat.zero_le _) (Finset.mem_univ c0)
    simpa using hs
  rw [← hsum, hrank] at hterm
  dsimp [c0] at hle hterm ⊢
  omega

set_option maxHeartbeats 1000000 in
lemma all_adj_mem_cycle_component_of_graphRank_eq_three {G : SimpleGraph (Fin k)}
    {v : Fin k} {c : G.Walk v v} (hc : c.IsCycle) (hlen : c.length = 4)
    (hrank : graphRank G = 3) {a b : Fin k} (hab : G.Adj a b) :
    a ∈ (G.connectedComponentMk v).supp ∧ b ∈ (G.connectedComponentMk v).supp := by
  classical
  let c0 : G.ConnectedComponent := G.connectedComponentMk v
  have hc0card : c0.supp.ncard = 4 :=
    component_supp_ncard_eq_four_of_isCycle_length_four (G := G) hc hlen hrank
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let fcomp : G.ConnectedComponent → ℕ := fun c => c.supp.ncard - 1
  have hsum3 : ∑ c, fcomp c = 3 := by
    rw [← graphRank_eq_sum_component_sizes G]
    exact hrank
  have hc0cardN : Nat.card c0 = 4 := by
    have := hc0card
    rwa [SimpleGraph.ConnectedComponent.ncard_supp] at this
  have hc0term : fcomp c0 = 3 := by
    dsimp [fcomp]
    omega
  have hdecomp := Finset.add_sum_erase
    (Finset.univ : Finset G.ConnectedComponent) fcomp (Finset.mem_univ c0)
  have hrestsum : ∑ c ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
      fcomp c = 0 := by
    omega
  have hrestzero : ∀ c : G.ConnectedComponent, c ≠ c0 → c.supp.ncard = 1 := by
    intro c hcne
    rw [SimpleGraph.ConnectedComponent.ncard_supp]
    have hmem : c ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0 := by
      simp [hcne]
    have hnonneg : ∀ x ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
        0 ≤ fcomp x := by intro x _; exact Nat.zero_le _
    have hf0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrestsum c hmem
    have hpos := c.nonempty_supp.ncard_pos
    rw [SimpleGraph.ConnectedComponent.ncard_supp] at hpos
    dsimp [fcomp] at hf0
    omega
  let cc : G.ConnectedComponent := G.connectedComponentMk a
  have hha : a ∈ cc.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hhb : b ∈ cc.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.sound hab.reachable).symm
  by_cases hcc : cc = c0
  · rw [hcc] at hha hhb
    exact ⟨hha, hhb⟩
  · exfalso
    have hcard1 : cc.supp.ncard = 1 := hrestzero cc hcc
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard1
    have hax : a = x := by simpa [hx] using hha
    have hbx : b = x := by simpa [hx] using hhb
    exact G.ne_of_adj hab (hax.trans hbx.symm)
set_option maxHeartbeats 1000000 in
lemma edgeSet_ncard_eq_four_of_isBipartite_of_isCycle_length_four
    {G : SimpleGraph (Fin k)} {v : Fin k} {c : G.Walk v v}
    (hB : G.IsBipartite) (hc : c.IsCycle) (hlen : c.length = 4)
    (hrank : graphRank G = 3) : G.edgeSet.ncard = 4 := by
  classical
  let c0 : G.ConnectedComponent := G.connectedComponentMk v
  let C : Set (Fin k) := c0.supp
  have hc0card : C.ncard = 4 :=
    component_supp_ncard_eq_four_of_isCycle_length_four (G := G) hc hlen hrank
  have hall : ∀ {a b : Fin k}, G.Adj a b → a ∈ C ∧ b ∈ C := by
    intro a b hab
    exact all_adj_mem_cycle_component_of_graphRank_eq_three hc hlen hrank hab
  let H := G.induce C
  have hbipH : H.IsBipartite := by
    obtain ⟨col⟩ := hB
    refine ⟨⟨fun x : C => col x.val, ?_⟩⟩
    intro x y hxy
    exact col.valid ((SimpleGraph.induce_adj).mp hxy)
  have himage : Sym2.map (fun x : C => (x : Fin k)) '' H.edgeSet = G.edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ x y =>
        have hxy : H.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using he'
        have hxyG : G.Adj x.val y.val := (SimpleGraph.induce_adj).mp hxy
        simpa [SimpleGraph.mem_edgeSet] using hxyG
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
        obtain ⟨ha, hb⟩ := hall hab
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
        · have hxy : H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := (SimpleGraph.induce_adj).mpr hab
          simpa [SimpleGraph.mem_edgeSet] using hxy
        · simp
  have hcardEq : H.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← himage]
    exact (Set.ncard_image_of_injective H.edgeSet
      (Sym2.map.injective (fun x y h => Subtype.ext h))).symm
  have hcfc : Fintype.card C = 4 := by
    have hfin : C.encard ≠ ⊤ := by
      have h := (Set.toFinite C).encard_eq_coe_toFinset_card
      rw [h]
      exact ENat.coe_ne_top _
    have hencNat : C.encard.toNat = 4 := by
      change C.ncard = 4 at hc0card
      exact hc0card
    have henc : C.encard = (4 : ℕ∞) := by
      have h := ENat.coe_toNat hfin
      rw [hencNat] at h
      exact h.symm
    have hc := Set.coe_fintypeCard C
    rw [henc] at hc
    exact_mod_cast hc
  have hb := SimpleGraph.IsBipartite.four_mul_encard_edgeSet_le hbipH
  have henat : ENat.card C = (4 : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card, hcfc]
    norm_num
  rw [henat] at hb
  have hpow : ((4 : ℕ∞) ^ 2) = 16 := by norm_num
  have hb' : 4 * H.edgeSet.encard ≤ (16 : ℕ∞) := by
    simpa [hpow] using hb
  have htop : (16 : ℕ∞) ≠ ⊤ := by norm_num
  have hnat := ENat.toNat_le_toNat hb' htop
  rw [ENat.toNat_mul, ENat.toNat_ofNat, ENat.toNat_ofNat] at hnat
  norm_num at hnat
  have hleH : H.edgeSet.ncard ≤ 4 := by
    change H.edgeSet.encard.toNat ≤ 4
    nlinarith [hnat]
  have hle : G.edgeSet.ncard ≤ 4 := by
    rw [← hcardEq]
    exact hleH
  have hge : 4 ≤ G.edgeSet.ncard := by
    have hnod : c.edges.Nodup := hc.edges_nodup
    have hcardlist : c.edges.toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup hnod, SimpleGraph.Walk.length_edges, hlen]
    have hsubset : ((c.edges.toFinset : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k))) ⊆ G.edgeSet := by
      intro e he
      rw [Finset.mem_coe, List.mem_toFinset] at he
      exact c.edges_subset_edgeSet he
    have h := Set.ncard_le_ncard hsubset (Set.toFinite _)
    rw [Set.ncard_coe_finset, hcardlist] at h
    exact h
  omega
set_option maxHeartbeats 1000000 in
lemma four_le_graphRank_of_isBipartite_of_odd_card_of_not_isAcyclic
    {G : SimpleGraph (Fin k)} (hB : G.IsBipartite)
    (hOdd : Odd G.edgeSet.ncard) (hNA : ¬ G.IsAcyclic) :
    4 ≤ graphRank G := by
  classical
  by_contra hlt
  have hle3 : graphRank G ≤ 3 := by omega
  obtain ⟨v, c, hc⟩ := (SimpleGraph.not_isAcyclic_iff_exists_isCycle).mp hNA
  have hL3 : 3 ≤ c.length := hc.isCircuit.three_le_length
  have hLne3 : c.length ≠ 3 := by
    intro h3
    exact not_containsTriangle_of_isBipartite hB
      (containsTriangle_of_odd_closed_walk_length_three (G := G) (v := v) (w := c) h3)
  have hL4 : 4 ≤ c.length := by omega
  have hlower := length_sub_one_le_graphRank_of_isCycle hc
  have hLe4 : c.length ≤ 4 := by omega
  have hLen4 : c.length = 4 := by omega
  have hrank3 : graphRank G = 3 := by omega
  have hedge4 := edgeSet_ncard_eq_four_of_isBipartite_of_isCycle_length_four
    (G := G) (v := v) (c := c) hB hc hLen4 hrank3
  rcases hOdd with ⟨m, hm⟩
  omega
set_option maxHeartbeats 1000000 in
theorem closure_master [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    eventProb μ (GoodWord R)
      ≤ forestFunctional μ R - (1 - (Nk k) * M) * tau μ R
          - (1 - 8 * (Nk k) * M) * omega μ R := by
  exact closure_master_of_odd_rank_bound (R := R) (M := M) hμ hM0 hM1 hM
    (fun T hT hB hOdd hNA => by
      have hOddE : Odd (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet.ncard := by
        rwa [edgeSet_fromEdgeSet_ncard_of_subset_allEdges (Finset.mem_powerset.mp hT)]
      exact four_le_graphRank_of_isBipartite_of_odd_card_of_not_isAcyclic hB hOddE hNA)
end UniformTuran
