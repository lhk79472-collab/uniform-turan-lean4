import MathPaper.UniformTuran.ForestConstants
import MathPaper.UniformTuran.GraphCount
import MathPaper.UniformTuran.BipRankBound

/-!
# Basic bounds on the bipartite graph counts `n_{k,r}`
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

lemma nkr_le_Nk (k r : ℕ) : (nkr k r : ℝ) ≤ Nk k := by
  classical
  let P : SimpleGraph (Fin k) → Prop := fun H =>
    H.IsBipartite ∧ graphRank H = r
  have hcard : (bipartiteGraphs k r).card ≤
      Fintype.card (SimpleGraph (Fin k)) := by
    unfold bipartiteGraphs
    calc
      (Finset.univ.filter P).card ≤ (Finset.univ : Finset (SimpleGraph (Fin k))).card :=
        Finset.card_filter_le _ _
      _ = Fintype.card (SimpleGraph (Fin k)) := Finset.card_univ
  have hnat : nkr k r ≤ 2 ^ Acoef k := by
    unfold nkr
    calc
      (bipartiteGraphs k r).card ≤ Fintype.card (SimpleGraph (Fin k)) := hcard
      _ = 2 ^ Acoef k := card_simpleGraph k
  have hreal : (nkr k r : ℝ) ≤ (2 : ℝ) ^ Acoef k := by
    exact_mod_cast hnat
  simpa [Nk] using hreal

lemma nkr_nonneg (k r : ℕ) : (0 : ℝ) ≤ nkr k r := by positivity

lemma cr_le_Cstar {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k - 1) :
    cr r ≤ Cstar k := by
  unfold cr Cstar
  have hpow : (3 : ℝ) ^ (r - 1) ≤ (3 : ℝ) ^ (k - 2) := by
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    omega
  linarith
lemma graphRank_le_pred_card (hk : 0 < k) (H : SimpleGraph (Fin k)) :
    graphRank H ≤ k - 1 := by
  classical
  let v : Fin k := ⟨0, hk⟩
  have hne : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk v⟩
  haveI : Nonempty H.ConnectedComponent := hne
  have hcomp : 1 ≤ Nat.card H.ConnectedComponent :=
    Nat.succ_le_of_lt Nat.card_pos
  unfold graphRank
  have hcardk : Nat.card (Fin k) = k := by simp
  omega

lemma nkr_self_eq_zero (hk : 0 < k) : nkr k k = 0 := by
  classical
  unfold nkr bipartiteGraphs
  rw [Finset.card_eq_zero]
  apply Finset.filter_eq_empty_iff.mpr
  intro H _ hH
  have := graphRank_le_pred_card hk H
  omega

lemma sum_nkr_range_le_Nk (hk : 0 < k) :
    (∑ r ∈ Finset.range (k + 1), (nkr k r : ℝ)) ≤ Nk k := by
  classical
  let B : Finset (SimpleGraph (Fin k)) :=
    Finset.univ.filter (fun H => H.IsBipartite)
  have hmaps : Set.MapsTo graphRank (B : Set (SimpleGraph (Fin k)))
      (Finset.range (k + 1) : Finset ℕ) := by
    intro H hH
    simp at hH ⊢
    have hle : graphRank H ≤ k := by
      unfold graphRank
      have hcardk : Nat.card (Fin k) = k := by simp
      omega
    exact hle
  have hfiber := Finset.card_eq_sum_card_fiberwise (f := graphRank)
    (s := B) (t := Finset.range (k + 1)) hmaps
  have hsum : (∑ r ∈ Finset.range (k + 1),
      (nkr k r : ℕ)) = B.card := by
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro r hr
    unfold nkr
    congr 1
    ext H
    simp [B, bipartiteGraphs]
  have hBle : B.card ≤ Fintype.card (SimpleGraph (Fin k)) := by
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset (SimpleGraph (Fin k))))
      (fun H : SimpleGraph (Fin k) => H.IsBipartite)
  have hnat : (∑ r ∈ Finset.range (k + 1), nkr k r) ≤ 2 ^ Acoef k := by
    calc
      (∑ r ∈ Finset.range (k + 1), nkr k r) = B.card := hsum
      _ ≤ Fintype.card (SimpleGraph (Fin k)) := hBle
      _ = 2 ^ Acoef k := card_simpleGraph k
  have hreal : (∑ r ∈ Finset.range (k + 1), (nkr k r : ℝ)) ≤ (2 : ℝ) ^ Acoef k := by
    exact_mod_cast hnat
  simpa [Nk] using hreal

lemma sum_nkr_range_lt_le_Nk (hk : 0 < k) :
    (∑ r ∈ Finset.range k, (nkr k r : ℝ)) ≤ Nk k := by
  have h := sum_nkr_range_le_Nk (k := k) hk
  rw [Finset.sum_range_succ] at h
  have hzero : (nkr k k : ℝ) = 0 := by rw [nkr_self_eq_zero hk]; simp
  rw [hzero, add_zero] at h
  exact h
lemma isAcyclic_of_isBipartite_of_graphRank_eq_two {H : SimpleGraph (Fin k)}
    (hB : H.IsBipartite) (hr : graphRank H = 2) : H.IsAcyclic := by
  classical
  by_contra hNA
  obtain ⟨v, c, hc⟩ := (SimpleGraph.not_isAcyclic_iff_exists_isCycle).mp hNA
  have h3le : 3 ≤ c.length := hc.isCircuit.three_le_length
  have hle := length_sub_one_le_graphRank_of_isCycle hc
  have hcle : c.length ≤ 3 := by omega
  have hceq : c.length = 3 := by omega
  have htri : ContainsTriangle H :=
    containsTriangle_of_odd_closed_walk_length_three (G := H) (v := v) (w := c) hceq
  exact not_containsTriangle_of_isBipartite hB htri

lemma isAcyclic_of_edgeSet_ncard_le_two {H : SimpleGraph (Fin k)}
    (hcard : H.edgeSet.ncard ≤ 2) : H.IsAcyclic := by
  classical
  by_contra hNA
  obtain ⟨v, c, hc⟩ := (SimpleGraph.not_isAcyclic_iff_exists_isCycle).mp hNA
  have h3le : 3 ≤ c.length := hc.isCircuit.three_le_length
  have hle : c.length ≤ H.edgeSet.ncard :=
    hc.isCircuit.isTrail.length_le_ncard_edgeSet
  omega
lemma card_bipartiteGraphs_two (k : ℕ) : nkr k 2 = Nat.choose (Acoef k) 2 := by
  classical
  let s : Finset (Finset (Sym2 (Fin k))) := (allEdges k).powersetCard 2
  let t : Finset (SimpleGraph (Fin k)) := bipartiteGraphs k 2
  have hcard : s.card = t.card := by
    apply Finset.card_bij (s := s) (t := t)
      (fun T _ => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
    · intro T hT
      have hTpc := Finset.mem_powersetCard.mp hT
      have hsuball := hTpc.1
      have hTcard := hTpc.2
      have heq : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet = T :=
        edgeSet_fromEdgeSet_of_subset_allEdges hsuball
      have hcardE : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet.ncard = 2 := by
        rw [heq]
        rw [Set.ncard_coe_finset]
        simpa using hTcard
      have hacyc := isAcyclic_of_edgeSet_ncard_le_two
        (H := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) (by omega)
      have hbip := hacyc.isBipartite
      have hrank : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = 2 := by
        rw [graphRank_eq_ncard_edgeSet_of_acyclic hacyc]
        exact hcardE
      dsimp [t, bipartiteGraphs]
      simp [hbip, hrank]
    · intro T1 hT1 T2 hT2 h
      have h1 := (Finset.mem_powersetCard.mp hT1).1
      have h2 := (Finset.mem_powersetCard.mp hT2).1
      have e1 : (SimpleGraph.fromEdgeSet (T1 : Set (Sym2 (Fin k)))).edgeSet = T1 :=
        edgeSet_fromEdgeSet_of_subset_allEdges h1
      have e2 : (SimpleGraph.fromEdgeSet (T2 : Set (Sym2 (Fin k)))).edgeSet = T2 :=
        edgeSet_fromEdgeSet_of_subset_allEdges h2
      have h' := congrArg SimpleGraph.edgeSet h
      rw [e1, e2] at h'
      exact Finset.coe_injective h'
    · intro H hH
      have hHinfo : H.IsBipartite ∧ graphRank H = 2 := by
        simpa [t, bipartiteGraphs] using hH
      have hacyc := isAcyclic_of_isBipartite_of_graphRank_eq_two hHinfo.1 hHinfo.2
      have hcardE : H.edgeSet.ncard = 2 := by
        rw [← graphRank_eq_ncard_edgeSet_of_acyclic hacyc]
        exact hHinfo.2
      let T : Finset (Sym2 (Fin k)) :=
        Finset.univ.filter (fun e => e ∈ H.edgeSet)
      have hTset : (T : Set (Sym2 (Fin k))) = H.edgeSet := by
        ext e
        simp [T]
      have hTcard : T.card = 2 := by
        have hsetcard : (T : Set (Sym2 (Fin k))).ncard = 2 := by
          rw [hTset]
          exact hcardE
        simpa [Set.ncard_coe_finset] using hsetcard
      have hsuball : T ⊆ allEdges k := by
        intro e he
        change e ∈ allEdges k
        rw [mem_allEdges]
        have heS : e ∈ H.edgeSet := by
          have : e ∈ (T : Set (Sym2 (Fin k))) := by simpa [T] using he
          rwa [hTset] at this
        exact H.not_isDiag_of_mem_edgeSet heS
      refine ⟨T, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨hsuball, hTcard⟩
      · rw [hTset]
        exact SimpleGraph.fromEdgeSet_edgeSet H
  have hs : s.card = Nat.choose (Acoef k) 2 := by
    rw [Finset.card_powersetCard, card_allEdges]
    rw [show Acoef k = Nat.choose k 2 by
      unfold Acoef
      exact (Nat.choose_two_right k).symm]
  have ht : t.card = nkr k 2 := rfl
  rw [hs, ht] at hcard
  exact hcard.symm
lemma isAcyclic_of_isBipartite_of_graphRank_le_two {H : SimpleGraph (Fin k)}
    (hB : H.IsBipartite) (hr : graphRank H ≤ 2) : H.IsAcyclic := by
  classical
  by_contra hNA
  obtain ⟨v, c, hc⟩ := (SimpleGraph.not_isAcyclic_iff_exists_isCycle).mp hNA
  have h3le : 3 ≤ c.length := hc.isCircuit.three_le_length
  have hle := length_sub_one_le_graphRank_of_isCycle hc
  have hcle : c.length ≤ 3 := by omega
  have hceq : c.length = 3 := by omega
  have htri : ContainsTriangle H :=
    containsTriangle_of_odd_closed_walk_length_three (G := H) (v := v) (w := c) hceq
  exact not_containsTriangle_of_isBipartite hB htri
lemma card_bipartiteGraphs_one (k : ℕ) : nkr k 1 = Acoef k := by
  classical
  let s : Finset (Finset (Sym2 (Fin k))) := (allEdges k).powersetCard 1
  let t : Finset (SimpleGraph (Fin k)) := bipartiteGraphs k 1
  have hcard : s.card = t.card := by
    apply Finset.card_bij (s := s) (t := t)
      (fun T _ => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
    · intro T hT
      have hTpc := Finset.mem_powersetCard.mp hT
      have hsuball := hTpc.1
      have hTcard := hTpc.2
      have heq : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet = T :=
        edgeSet_fromEdgeSet_of_subset_allEdges hsuball
      have hcardE : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet.ncard = 1 := by
        rw [heq, Set.ncard_coe_finset]
        simpa using hTcard
      have hle2 : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet.ncard ≤ 2 := by omega
      have hacyc := isAcyclic_of_edgeSet_ncard_le_two hle2
      have hbip := hacyc.isBipartite
      have hrank : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = 1 := by
        rw [graphRank_eq_ncard_edgeSet_of_acyclic hacyc]
        exact hcardE
      dsimp [t, bipartiteGraphs]
      simp [hbip, hrank]
    · intro T1 hT1 T2 hT2 h
      have h1 := (Finset.mem_powersetCard.mp hT1).1
      have h2 := (Finset.mem_powersetCard.mp hT2).1
      have e1 : (SimpleGraph.fromEdgeSet (T1 : Set (Sym2 (Fin k)))).edgeSet = T1 :=
        edgeSet_fromEdgeSet_of_subset_allEdges h1
      have e2 : (SimpleGraph.fromEdgeSet (T2 : Set (Sym2 (Fin k)))).edgeSet = T2 :=
        edgeSet_fromEdgeSet_of_subset_allEdges h2
      have h' := congrArg SimpleGraph.edgeSet h
      rw [e1, e2] at h'
      exact Finset.coe_injective h'
    · intro H hH
      have hHinfo : H.IsBipartite ∧ graphRank H = 1 := by
        simpa [t, bipartiteGraphs] using hH
      have hacyc := isAcyclic_of_isBipartite_of_graphRank_le_two hHinfo.1 (by omega)
      have hcardE : H.edgeSet.ncard = 1 := by
        rw [← graphRank_eq_ncard_edgeSet_of_acyclic hacyc]
        exact hHinfo.2
      let T : Finset (Sym2 (Fin k)) :=
        Finset.univ.filter (fun e => e ∈ H.edgeSet)
      have hTset : (T : Set (Sym2 (Fin k))) = H.edgeSet := by
        ext e
        simp [T]
      have hTcard : T.card = 1 := by
        have hsetcard : (T : Set (Sym2 (Fin k))).ncard = 1 := by
          rw [hTset]
          exact hcardE
        simpa [Set.ncard_coe_finset] using hsetcard
      have hsuball : T ⊆ allEdges k := by
        intro e he
        change e ∈ allEdges k
        rw [mem_allEdges]
        have heS : e ∈ H.edgeSet := by
          have : e ∈ (T : Set (Sym2 (Fin k))) := by simpa [T] using he
          rwa [hTset] at this
        exact H.not_isDiag_of_mem_edgeSet heS
      refine ⟨T, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨hsuball, hTcard⟩
      · rw [hTset]
        exact SimpleGraph.fromEdgeSet_edgeSet H
  have hs : s.card = Acoef k := by
    rw [Finset.card_powersetCard, card_allEdges, Nat.choose_one_right]
    unfold Acoef
    exact Nat.choose_two_right k
  have ht : t.card = nkr k 1 := rfl
  rw [hs, ht] at hcard
  exact hcard.symm
lemma card_bip_rank_subsets (k r : ℕ) :
    ((allEdges k).powerset.filter (fun T : Finset (Sym2 (Fin k)) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = r)).card
      = nkr k r := by
  classical
  let s : Finset (Finset (Sym2 (Fin k))) :=
    (allEdges k).powerset.filter (fun T =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = r)
  let t : Finset (SimpleGraph (Fin k)) := bipartiteGraphs k r
  have hcard : s.card = t.card := by
    apply Finset.card_bij (s := s) (t := t)
      (fun T _ => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
    · intro T hT
      have hTinfo := Finset.mem_filter.mp hT
      have hT2 := hTinfo.2
      dsimp [t, bipartiteGraphs]
      simp [hT2.1, hT2.2]
    · intro T1 hT1 T2 hT2 h
      have h1 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1)
      have h2 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1)
      have e1 : (SimpleGraph.fromEdgeSet (T1 : Set (Sym2 (Fin k)))).edgeSet = T1 :=
        edgeSet_fromEdgeSet_of_subset_allEdges h1
      have e2 : (SimpleGraph.fromEdgeSet (T2 : Set (Sym2 (Fin k)))).edgeSet = T2 :=
        edgeSet_fromEdgeSet_of_subset_allEdges h2
      have h' := congrArg SimpleGraph.edgeSet h
      rw [e1, e2] at h'
      exact Finset.coe_injective h'
    · intro H hH
      have hHinfo : H.IsBipartite ∧ graphRank H = r := by
        simpa [t, bipartiteGraphs] using hH
      let T : Finset (Sym2 (Fin k)) :=
        Finset.univ.filter (fun e => e ∈ H.edgeSet)
      have hTset : (T : Set (Sym2 (Fin k))) = H.edgeSet := by
        ext e
        simp [T]
      have hsuball : T ⊆ allEdges k := by
        intro e he
        change e ∈ allEdges k
        rw [mem_allEdges]
        have heS : e ∈ H.edgeSet := by
          have : e ∈ (T : Set (Sym2 (Fin k))) := by simpa [T] using he
          rwa [hTset] at this
        exact H.not_isDiag_of_mem_edgeSet heS
      refine ⟨T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨hsuball, ?_⟩
        constructor
        · rw [hTset, SimpleGraph.fromEdgeSet_edgeSet]
          exact hHinfo.1
        · rw [hTset, SimpleGraph.fromEdgeSet_edgeSet]
          exact hHinfo.2
      · rw [hTset]
        exact SimpleGraph.fromEdgeSet_edgeSet H
  have ht : t.card = nkr k r := rfl
  have hds : s = (allEdges k).powerset.filter (fun T : Finset (Sym2 (Fin k)) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = r) := rfl
  change s.card = nkr k r
  rw [← ht]
  exact hcard
end UniformTuran
