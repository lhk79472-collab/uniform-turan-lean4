import MathPaper.UniformTuran.FinalPenalty
import MathPaper.UniformTuran.WeightsExists
import MathPaper.UniformTuran.EvenConstruction
import MathPaper.UniformTuran.PairClosure
import MathPaper.UniformTuran.StatementDefs

/-!
# Theorem 1.3 (`thm:general`)

Proves `thm_general_holds`, matching the statement of `thm_general` in
`Statements.lean`, unconditionally (modulo the pre-existing axioms
`thm_palette` and `directed_turan_weighted`).
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Elementary helpers -/

lemma Acoef_ge_one {k : ℕ} (hk : 2 ≤ k) : 1 ≤ Acoef k :=
  Acoef_pos hk

lemma two_le_Acoef {k : ℕ} (hk : 4 ≤ k) : 2 ≤ Acoef k := by
  have hcast := Acoef_cast (by omega : 1 ≤ k)
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hR : (2 : ℝ) ≤ (Acoef k : ℝ) := by
    rw [hcast]
    nlinarith
  exact_mod_cast hR

lemma two_mul_le_Qk {k : ℕ} (hk : 4 ≤ k) : 2 * k ≤ Qk k := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hA1 : (1 : ℝ) ≤ (Acoef k : ℝ) := by exact_mod_cast Acoef_ge_one (by omega : 2 ≤ k)
  have hL : (k : ℝ) ≤ Lk k := by
    unfold Lk
    nlinarith
  have hN : (1 : ℝ) ≤ Nk k := by
    unfold Nk
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h8 : 2 * (k : ℝ) ≤ 8 * Nk k * Lk k := by nlinarith
  have hmax : 8 * Nk k * Lk k ≤
      max (max (8 * Nk k * Lk k) (4 * Uk k)) (2 * Real.sqrt (Vstar k)) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hceil : max (max (8 * Nk k * Lk k) (4 * Uk k)) (2 * Real.sqrt (Vstar k))
      ≤ (Qk k : ℝ) := Nat.le_ceil _
  have hleR : ((2 * k : ℕ) : ℝ) ≤ (Qk k : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hleR

lemma eight_Nk_Lk_le_q {k q : ℕ} (hqQ : Qk k ≤ q) :
    8 * Nk k * Lk k ≤ (q : ℝ) := by
  have hmax : 8 * Nk k * Lk k ≤
      max (max (8 * Nk k * Lk k) (4 * Uk k)) (2 * Real.sqrt (Vstar k)) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hceil : max (max (8 * Nk k * Lk k) (4 * Uk k)) (2 * Real.sqrt (Vstar k))
      ≤ (Qk k : ℝ) := Nat.le_ceil _
  have hQq : (Qk k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqQ
  linarith

lemma colorable_qOf_succ {β : Type*} [Fintype β] [DecidableEq β]
    (F : SimpleGraph β) (hedge : ∃ u v : β, F.Adj u v) :
    F.Colorable (qOf F + 1) := by
  have hcol_card : F.Colorable (Fintype.card β) :=
    SimpleGraph.colorable_of_fintype F
  have hne_top : F.chromaticNumber ≠ ⊤ := by
    intro htop
    have hle : F.chromaticNumber ≤ (Fintype.card β : ℕ∞) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol_card
    rw [htop] at hle
    exact (ENat.coe_ne_top (Fintype.card β)) (top_unique hle)
  have hge2 : 2 ≤ F.chromaticNumber.toNat := by
    by_contra hlt
    have hle1 : F.chromaticNumber.toNat ≤ 1 := by omega
    have hle : F.chromaticNumber ≤ (1 : ℕ∞) := by
      have heq : F.chromaticNumber = (F.chromaticNumber.toNat : ℕ∞) :=
        (ENat.coe_toNat hne_top).symm
      rw [heq]
      exact_mod_cast hle1
    have hcol1 : F.Colorable 1 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
    obtain ⟨u, v, huv⟩ := hedge
    let c := Classical.choice hcol1
    exact c.valid huv (Subsingleton.elim _ _)
  have hqsucc : qOf F + 1 = F.chromaticNumber.toNat := by
    unfold qOf
    omega
  rw [hqsucc]
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  rw [ENat.coe_toNat hne_top]

lemma emptyPalette_admissible {k q : ℕ} (hk : 2 ≤ k)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hedge : ∃ u v : β, F.Adj u v) :
    Admissible (⟨∅⟩ : Palette k (Fin q)) (suspension F k) := by
  intro ⟨o, φ, hφ⟩
  letI : LinearOrder (β ⊕ Fin (k - 2)) := o
  obtain ⟨u, v, huv_adj⟩ := hedge
  have huv : u ≠ v := F.ne_of_adj huv_adj
  let e : Finset (β ⊕ Fin (k - 2)) := suspensionEdge k u v
  have he_mem : e ∈ suspension F k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, huv, huv_adj, rfl⟩
  have he_card : e.card = k := by
    dsimp [e, suspensionEdge]
    rw [Finset.card_union_of_disjoint]
    · have hc : (coreSet β k).card = k - 2 := by
        unfold coreSet
        rw [Finset.card_image_of_injective _ Sum.inr_injective]
        simp
      have hp : ({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2))).card = 2 := by
        rw [Finset.card_pair]
        intro h
        exact huv (Sum.inl.inj h)
      omega
    · apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      simp only [coreSet, Finset.mem_image, Finset.mem_univ, true_and] at hx1
      obtain ⟨r, rfl⟩ := hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with h | h <;> cases h
  have hmem := hφ e he_mem he_card
  exact Finset.notMem_empty _ hmem

lemma delta_le_one_sub_eventProb {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    {i j : Fin k} (hij : i < j) :
    delta μ R i j ≤ 1 - eventProb μ (GoodWord R) := by
  have hdisj : eventProb μ (GoodWord R) + eventProb μ (BadEdge R i j) ≤ 1 := by
    have hsum : eventProb μ (GoodWord R) + eventProb μ (BadEdge R i j)
        = ∑ c : Fin k → γ,
            ((if GoodWord R c then wordWeight μ c else 0)
              + (if BadEdge R i j c then wordWeight μ c else 0)) := by
      unfold eventProb
      rw [← Finset.sum_add_distrib]
    rw [hsum]
    calc (∑ c : Fin k → γ,
            ((if GoodWord R c then wordWeight μ c else 0)
              + (if BadEdge R i j c then wordWeight μ c else 0)))
        ≤ ∑ c : Fin k → γ, wordWeight μ c := by
          apply Finset.sum_le_sum
          intro c _
          by_cases hg : GoodWord R c
          · have hnb : ¬ BadEdge R i j c := by
              unfold BadEdge
              push_neg
              exact hg i j hij
            simp [hg, hnb]
          · rw [if_neg hg, zero_add]
            split_ifs
            · exact le_rfl
            · exact wordWeight_nonneg hμ.1 c
      _ = 1 := sum_wordWeight_eq_one hμ.2
  unfold delta
  linarith

lemma inv_q_le_one_sub_eventProb {k q : ℕ} (hk : 4 ≤ k) (hq : 0 < q)
    {γ : Type*} [Fintype γ] [DecidableEq γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    (q : ℝ)⁻¹ ≤ 1 - eventProb μ (GoodWord R) := by
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hd0 := layerD0_ge_of_bound (k := k) hk2 hq hμ R hloop hTfree hM0 hMbound
  have hterm : ∀ s : Fin (k - 1),
      delta μ R (layerPos hk0 s) (layerSuccPos hk0 s) ≤ 1 - eventProb μ (GoodWord R) := by
    intro s
    have hlt : layerPos hk0 s < layerSuccPos hk0 s := by
      change (s.val : ℕ) < s.val + 1
      omega
    exact delta_le_one_sub_eventProb hμ R hlt
  have hsum_le : layerD0 hk0 μ R ≤ ((k - 1 : ℕ) : ℝ) * (1 - eventProb μ (GoodWord R)) := by
    unfold layerD0
    calc (∑ s : Fin (k - 1), delta μ R (layerPos hk0 s) (layerSuccPos hk0 s))
        ≤ ∑ _s : Fin (k - 1), (1 - eventProb μ (GoodWord R)) :=
          Finset.sum_le_sum (fun s _ => hterm s)
      _ = ((k - 1 : ℕ) : ℝ) * (1 - eventProb μ (GoodWord R)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k - 1)
  have hle : ((k - 1 : ℕ) : ℝ) * (q : ℝ)⁻¹
      ≤ ((k - 1 : ℕ) : ℝ) * (1 - eventProb μ (GoodWord R)) := le_trans hd0 hsum_le
  exact le_of_mul_le_mul_left hle hpos

/-! ### Section 2: Elementary lower bound on `B_k(q)` -/

lemma three_le_graphRank_of_bipartite_card_ge_three {k : ℕ}
    {T : Finset (Sym2 (Fin k))} (hT : T ⊆ allEdges k)
    (hB : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite)
    (hcard : 3 ≤ T.card) :
    3 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
  let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  have hE : G.edgeSet = (T : Set (Sym2 (Fin k))) :=
    edgeSet_fromEdgeSet_of_subset_allEdges hT
  have hncard : G.edgeSet.ncard = T.card := by
    rw [hE, Set.ncard_coe_finset]
  change 3 ≤ graphRank G
  by_cases hA : G.IsAcyclic
  · have hr := graphRank_eq_ncard_edgeSet_of_acyclic hA
    omega
  · obtain ⟨v, c, hc⟩ := (SimpleGraph.not_isAcyclic_iff_exists_isCycle).mp hA
    have hL3 : 3 ≤ c.length := hc.isCircuit.three_le_length
    have hLne3 : c.length ≠ 3 := by
      intro h3
      exact not_containsTriangle_of_isBipartite hB
        (containsTriangle_of_odd_closed_walk_length_three (G := G) (v := v) (w := c) h3)
    have hL4 : 4 ≤ c.length := by omega
    have hlower := length_sub_one_le_graphRank_of_isCycle hc
    omega

lemma one_sub_Bk_le_Acoef_mul_inv {k q : ℕ} (hk : 4 ≤ k) (hqQ : Qk k ≤ q) :
    1 - Bk k q ≤ (Acoef k : ℝ) * (q : ℝ)⁻¹ := by
  have hqpos : 0 < q := lt_of_lt_of_le (by have := two_mul_le_Qk hk; omega) hqQ
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  set h : ℝ := (q : ℝ)⁻¹ with hh_def
  have hh0 : 0 < h := inv_pos.mpr hqR
  have h8 : 8 * Nk k * Lk k ≤ (q : ℝ) := eight_Nk_Lk_le_q hqQ
  have hA2 : (2 : ℝ) ≤ (Acoef k : ℝ) := by exact_mod_cast two_le_Acoef hk
  have hLk1 : (1 : ℝ) ≤ Lk k := by
    unfold Lk
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hNk_h : Nk k * h ≤ 1 := by
    rw [hh_def, mul_inv_le_iff₀ hqR]
    have hN0 : 0 ≤ Nk k := Nk_nonneg k
    nlinarith
  have hL_h : Lk k * h ≤ 1 := by
    rw [hh_def, mul_inv_le_iff₀ hqR]
    have hN1 : (1 : ℝ) ≤ Nk k := by
      unfold Nk
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hL0 : 0 ≤ Lk k := Lk_nonneg k
    nlinarith
  have hh1 : h ≤ 1 := by
    have hL0 : 0 ≤ Lk k := Lk_nonneg k
    nlinarith
  have hBk : Bk k q = bipPolynomial k h := by
    unfold Bk
    exact bk_eq_bipPolynomial_of_pos hh0
  let S := (allEdges k).powerset
  let G : Finset (Sym2 (Fin k)) → SimpleGraph (Fin k) := fun T =>
    SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  let F : Finset (Sym2 (Fin k)) → ℝ := fun T =>
    if (G T).IsBipartite then (-1 : ℝ) ^ T.card * h ^ graphRank (G T) else 0
  have hBkSum : Bk k q = ∑ T ∈ S, F T := by
    rw [hBk]
    rfl
  let S0 := S.filter (fun T => T.card = 0)
  let S1 := S.filter (fun T => T.card = 1)
  let S2 := S.filter (fun T => T.card = 2)
  let S3 := S.filter (fun T => 3 ≤ T.card)
  have hsplit : (∑ T ∈ S, F T) = (∑ T ∈ S0, F T) + (∑ T ∈ S1, F T)
      + (∑ T ∈ S2, F T) + (∑ T ∈ S3, F T) := by
    have hU : S = S0 ∪ S1 ∪ S2 ∪ S3 := by
      ext T
      simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hT
        by_cases h0 : T.card = 0
        · left; left; left; exact ⟨hT, h0⟩
        · by_cases h1 : T.card = 1
          · left; left; right; exact ⟨hT, h1⟩
          · by_cases h2 : T.card = 2
            · left; right; exact ⟨hT, h2⟩
            · right; exact ⟨hT, by omega⟩
      · rintro (((⟨hT, _⟩ | ⟨hT, _⟩) | ⟨hT, _⟩) | ⟨hT, _⟩) <;> exact hT
    have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr (by
      intro T h0 h1; have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega)
    have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr (by
      intro T h01 h2
      have e2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega)
    have hd0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 := Finset.disjoint_left.mpr (by
      intro T h012 h3
      have e3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h012 with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; omega
        · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega)
    conv_lhs => rw [hU]
    rw [Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
  have hS0 : ∑ T ∈ S0, F T = 1 := by
    have hEq : S0 = {∅} := by
      ext T
      simp only [S0, S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · intro ⟨_, h0⟩; exact Finset.card_eq_zero.mp h0
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    rw [hEq, Finset.sum_singleton]
    have hbip : (G ∅).IsBipartite := by
      refine ⟨⟨fun _ => 0, ?_⟩⟩
      intro u v huv
      simp [G] at huv
    have hr0 : graphRank (G ∅) = 0 := by
      have hacyc : (G ∅).IsAcyclic := by
        intro v c hc
        have hlen := hc.isCircuit.three_le_length
        cases c with
        | nil => simp at hlen
        | cons huv _ => simp [G] at huv
      rw [graphRank_eq_ncard_edgeSet_of_acyclic hacyc]
      simp [G]
    dsimp [F]
    rw [if_pos hbip, hr0]
    simp
  have hS1_eq : S1 = (allEdges k).powersetCard 1 := by
    ext T; simp [S1, S, Finset.mem_powersetCard]
  have hS1 : ∑ T ∈ S1, F T = -(Acoef k : ℝ) * h := by
    have hpt : ∀ T ∈ S1, F T = -h := by
      intro T hT
      have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hcard1 : T.card = 1 := (Finset.mem_filter.mp hT).2
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
      have he_mem : e ∈ allEdges k := hTsub (Finset.mem_singleton_self e)
      rw [mem_allEdges] at he_mem
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by
          intro hEq; subst hEq; exact he_mem (by simp [Sym2.IsDiag])
        have hbip : (G {s(u, v)}).IsBipartite := by
          refine ⟨⟨fun x => if x = u then 0 else 1, ?_⟩⟩
          intro x y hxy
          have hxy' : s(x, y) = s(u, v) := by
            simp only [G, SimpleGraph.fromEdgeSet_adj] at hxy
            simpa using hxy.1
          rw [Sym2.eq_iff] at hxy'
          rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [huv.symm]
          · simp [huv.symm]
        have hacyc : (G {s(u, v)}).IsAcyclic := by
          intro w c hc
          have hlen := hc.isCircuit.three_le_length
          have hnod : c.edges.Nodup := hc.edges_nodup
          have hsub : c.edges.toFinset ⊆ {s(u, v)} := by
            intro e' he'
            rw [List.mem_toFinset] at he'
            have he'' := c.edges_subset_edgeSet he'
            rw [edgeSet_fromEdgeSet_of_subset_allEdges hTsub] at he''
            simpa using he''
          have hle := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hnod, SimpleGraph.Walk.length_edges] at hle
          simp at hle
          omega
        have hr1 : graphRank (G {s(u, v)}) = 1 := by
          rw [graphRank_eq_ncard_edgeSet_of_acyclic hacyc,
            edgeSet_fromEdgeSet_of_subset_allEdges hTsub]
          simp
        dsimp [F]
        rw [if_pos hbip, hr1]
        norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hS1_eq,
      Finset.card_powersetCard, Nat.choose_one_right, card_allEdges]
    have hchoose : Nat.choose k 2 = Acoef k := by unfold Acoef; exact Nat.choose_two_right k
    rw [hchoose]
    ring
  have hS2_eq : S2 = (allEdges k).powersetCard 2 := by
    ext T; simp [S2, S, Finset.mem_powersetCard]
  have hS2 : ∑ T ∈ S2, F T = (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2 := by
    have hpt : ∀ T ∈ S2, F T = h ^ 2 := by
      intro T hT
      have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hcard2 : T.card = 2 := (Finset.mem_filter.mp hT).2
      have hacyc : (G T).IsAcyclic := by
        intro w c hc
        have hlen := hc.isCircuit.three_le_length
        have hnod : c.edges.Nodup := hc.edges_nodup
        have hsub : c.edges.toFinset ⊆ T := by
          intro e' he'
          rw [List.mem_toFinset] at he'
          have he'' := c.edges_subset_edgeSet he'
          rw [edgeSet_fromEdgeSet_of_subset_allEdges hTsub] at he''
          simpa using he''
        have hle := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnod, SimpleGraph.Walk.length_edges, hcard2] at hle
        omega
      have hbip : (G T).IsBipartite := hacyc.isBipartite
      have hr2 : graphRank (G T) = 2 := by
        rw [graphRank_eq_ncard_edgeSet_of_acyclic hacyc,
          edgeSet_fromEdgeSet_of_subset_allEdges hTsub, Set.ncard_coe_finset, hcard2]
      dsimp [F]
      rw [if_pos hbip, hcard2, hr2]
      norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hS2_eq,
      Finset.card_powersetCard, card_allEdges]
    have hchoose : Nat.choose k 2 = Acoef k := by unfold Acoef; exact Nat.choose_two_right k
    rw [hchoose]
  have hS3 : -(Nk k * h ^ 3) ≤ ∑ T ∈ S3, F T := by
    have hpt : ∀ T ∈ S3, -h ^ 3 ≤ F T := by
      intro T hT
      have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hcard3 : 3 ≤ T.card := (Finset.mem_filter.mp hT).2
      dsimp [F]
      by_cases hbip : (G T).IsBipartite
      · rw [if_pos hbip]
        have hr3 : 3 ≤ graphRank (G T) :=
          three_le_graphRank_of_bipartite_card_ge_three hTsub hbip hcard3
        have hpow : h ^ graphRank (G T) ≤ h ^ 3 :=
          pow_le_pow_of_le_one hh0.le hh1 hr3
        rcases Nat.even_or_odd T.card with hev | hodd
        · rw [hev.neg_one_pow, one_mul]
          have : 0 ≤ h ^ graphRank (G T) := pow_nonneg hh0.le _
          have : 0 ≤ h ^ 3 := pow_nonneg hh0.le _
          linarith
        · rw [hodd.neg_one_pow]
          linarith
      · rw [if_neg hbip]
        have : 0 ≤ h ^ 3 := pow_nonneg hh0.le _
        linarith
    have hcardS3 : (S3.card : ℝ) ≤ Nk k := by
      have hle : S3.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hSc : S.card = 2 ^ Acoef k := by
        dsimp [S]
        rw [Finset.card_powerset, card_allEdges]
        have hchoose : Nat.choose k 2 = Acoef k := by unfold Acoef; exact Nat.choose_two_right k
        rw [hchoose]
      have hScR : (S.card : ℝ) = Nk k := by
        rw [hSc]; unfold Nk; norm_cast
      have : (S3.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hle
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hmul : (S3.card : ℝ) * h ^ 3 ≤ Nk k * h ^ 3 :=
      mul_le_mul_of_nonneg_right hcardS3 (pow_nonneg hh0.le 3)
    linarith
  have hchoose2 : (1 : ℝ) ≤ (Nat.choose (Acoef k) 2 : ℝ) := by
    have : 1 ≤ Nat.choose (Acoef k) 2 := Nat.choose_pos (two_le_Acoef hk)
    exact_mod_cast this
  have hsq : Nk k * h ^ 3 ≤ (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2 := by
    have hpow2 : 0 ≤ h ^ 2 := sq_nonneg h
    calc Nk k * h ^ 3 = (Nk k * h) * h ^ 2 := by ring
      _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hNk_h hpow2
      _ ≤ (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2 := mul_le_mul_of_nonneg_right hchoose2 hpow2
  rw [hBkSum, hsplit, hS0, hS1, hS2]
  linarith

/-! ### Section 3: Palette upper bound `P.density ≤ B_k(q)` -/

lemma admissible_palette_density_le_Bk {k q : ℕ} (hk : 4 ≤ k) (hqQ : Qk k ≤ q)
    {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (F : SimpleGraph β) (hcol : F.Colorable (q + 1))
    {c : ℕ} (hc : 1 ≤ c) (P : Palette k (Fin c))
    (hP : Admissible P (suspension F k)) :
    P.density ≤ Bk k q := by
  by_cases hlt : P.density ≤ Bk k q
  · exact hlt
  push_neg at hlt
  have hqpos : 0 < q := lt_of_lt_of_le (by have := two_mul_le_Qk hk; omega) hqQ
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  haveI : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  let R : PairRelations k (Fin c) := projectionRelations P
  have hloop : AuxLoopless (by omega : 0 < k) R :=
    auxLoopless_of_admissible (by omega : 0 < k) P F hP
  have hTfree : AuxTFree (by omega : 0 < k) R (q + 1) :=
    auxTFree_of_admissible (by omega : 2 ≤ k) P F hP hcol
  obtain ⟨μ, hμ, hmax, hfcond⟩ := weights_bound_exists (by omega : 0 < k) R
  have hd_eq : weightedDensity μ (closurePalette R) = eventProb μ (GoodWord R) :=
    weightedDensity_closurePalette_eq_eventProb μ R
  let unif : Fin c → ℝ := fun _ => (c : ℝ)⁻¹
  have hunif : IsProbability unif := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg c), ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    exact mul_inv_cancel₀ hcR
  have hP_le_d : P.density ≤ eventProb μ (GoodWord R) := by
    calc P.density = weightedDensity unif P := (weightedDensity_uniform P).symm
      _ ≤ weightedDensity unif (closurePalette R) := by
          unfold weightedDensity
          apply Finset.sum_le_sum_of_subset_of_nonneg (allowed_subset_pairClosurePalette P)
          intro w _ _
          exact wordWeight_nonneg hunif.1 w
      _ ≤ weightedDensity μ (closurePalette R) := hmax unif hunif
      _ = eventProb μ (GoodWord R) := hd_eq
  have hBk_le_d : Bk k q ≤ eventProb μ (GoodWord R) := le_trans hlt.le hP_le_d
  set M : ℝ := (k : ℝ) * (1 - eventProb μ (GoodWord R)) with hM_def
  have hM0 : 0 ≤ M := by
    have hd1 : eventProb μ (GoodWord R) ≤ 1 := eventProb_le_one hμ (GoodWord R)
    exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hd1)
  have h1d_le : 1 - eventProb μ (GoodWord R) ≤ (Acoef k : ℝ) * (q : ℝ)⁻¹ :=
    le_trans (by linarith : 1 - eventProb μ (GoodWord R) ≤ 1 - Bk k q)
      (one_sub_Bk_le_Acoef_mul_inv hk hqQ)
  have hMle : M ≤ Lk k * (q : ℝ)⁻¹ := by
    rw [hM_def]
    unfold Lk
    calc (k : ℝ) * (1 - eventProb μ (GoodWord R))
        ≤ (k : ℝ) * ((Acoef k : ℝ) * (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left h1d_le (Nat.cast_nonneg k)
      _ = (k : ℝ) * (Acoef k : ℝ) * (q : ℝ)⁻¹ := by ring
  have hM1 : M ≤ 1 := by
    have h8 := eight_Nk_Lk_le_q hqQ
    have hN1 : (1 : ℝ) ≤ Nk k := by
      unfold Nk
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hL0 : 0 ≤ Lk k := Lk_nonneg k
    have hLq : Lk k * (q : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hqR]
      nlinarith
    exact le_trans hMle hLq
  have hfcond' : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : Fin c,
      μ a ≠ 0 → fcond μ R i j v a ≤ M :=
    fun i j v hij hv a ha => hfcond i j v a hij hv ha
  have hhM : (q : ℝ)⁻¹ ≤ M := by
    have hinv := inv_q_le_one_sub_eventProb hk hqpos hμ R hloop hTfree hM0 hfcond'
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h1d0 : 0 ≤ 1 - eventProb μ (GoodWord R) :=
      sub_nonneg.mpr (eventProb_le_one hμ (GoodWord R))
    calc (q : ℝ)⁻¹ ≤ 1 - eventProb μ (GoodWord R) := hinv
      _ = 1 * (1 - eventProb μ (GoodWord R)) := by ring
      _ ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R)) :=
        mul_le_mul_of_nonneg_right hk1 h1d0
  have hA0 : 0 ≤ layerA0 (by omega : 0 < k) μ R (q : ℝ)⁻¹ :=
    layerA0_nonneg (by omega : 0 < k) (by omega : 2 ≤ k) hqpos hμ R hloop hTfree
      hM0 hfcond' rfl
  have hA0_le : layerA0 (by omega : 0 < k) μ R (q : ℝ)⁻¹
      ≤ 2 * layerT (by omega : 0 < k) μ R (q : ℝ)⁻¹ :=
    layerA0_le_two_mul_layerT (by omega : 0 < k) (by omega : 2 ≤ k) hqpos hμ R hloop hTfree rfl
  have hlayerT : layerT (by omega : 0 < k) μ R (q : ℝ)⁻¹ = totalDelta μ R (q : ℝ)⁻¹ :=
    layerT_eq_totalDelta (by omega : 0 < k) μ R (q : ℝ)⁻¹
  have ht : 0 ≤ totalDelta μ R (q : ℝ)⁻¹ := by linarith
  have hpen := general_penalty_half_complete hμ hk hqpos hqQ hM0 hM1 hMle hhM
    hfcond' hloop hTfree ht
  linarith

/-! ### Section 4: Theorem 1.3 (`thm_general_holds`) -/

/-- **Theorem 1.3** (`thm:general` of the paper), the part with the explicit
threshold `Q_k` that works for every `k ≥ 4`. -/
theorem thm_general_holds (k : ℕ) (hk : 4 ≤ k) :
    ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → Qk k ≤ qOf F →
        uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) ∧
        (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F)) := by
  intro β _ _ F hedge hqQ
  have : Nonempty β := by
    rcases hedge with ⟨u0, _, _⟩
    exact ⟨u0⟩
  haveI : Nonempty β := this
  have hkq : 2 * k ≤ qOf F := le_trans (two_mul_le_Qk hk) hqQ
  have hqpos : 0 < qOf F := by omega
  have hcol : F.Colorable (qOf F + 1) := colorable_qOf_succ F hedge
  have hupper : uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) := by
    rw [thm_palette (by omega : 3 ≤ k) (suspension F k)
      (suspension_isKUniform F k (by omega : 2 ≤ k))]
    unfold paletteSup
    apply csSup_le
    · refine ⟨(⟨∅⟩ : Palette k (Fin 1)).density, 1, le_rfl, ⟨∅⟩,
        emptyPalette_admissible (by omega : 2 ≤ k) F hedge, rfl⟩
    · rintro r ⟨c, hc, P, hP, rfl⟩
      exact admissible_palette_density_le_Bk hk hqQ F hcol hc P hP
  refine ⟨hupper, ?_⟩
  intro hEven
  exact le_antisymm hupper (even_lower_bound_chromatic hk F hqpos hEven hkq)

end UniformTuran
