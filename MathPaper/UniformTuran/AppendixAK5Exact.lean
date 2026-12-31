import MathPaper.UniformTuran.SmallK5
import MathPaper.UniformTuran.DualDP

/-!
# Exact Appendix A.2 results: `lem:k5-forests` and `prop:k5-penalty`

Proves the exact positive forest representation in five coordinates
(`lem:k5-forests`, including the spanning-star weight `1` and non-star
spanning-tree weight `7/12` with total weight `75` and error `195 M^2 V`),
and combines it with `lem_k5_closure` and `variance_bound` to obtain
`prop:k5-penalty` with the exact rational polynomial `gamma5`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

namespace K5Exact

open K5Helpers

private lemma sym2_out_eq {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

/-- The spanning trees of `K_5` (acyclic 4-edge subsets of `allEdges 5`). -/
noncomputable def trees_5 : Finset (Finset (Sym2 (Fin 5))) :=
  (allEdges 5).powersetCard 4 |>.filter (fun T =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsAcyclic)

/-- Predicate for a spanning star on `Fin 5`. -/
def isStar_5 (T : Finset (Sym2 (Fin 5))) : Prop :=
  ∃ v : Fin 5, ∀ e ∈ T, v ∈ e

/-- The Appendix A.2 rank-4 positive tree weight: `1` on stars, `7/12` on other trees. -/
noncomputable def w4_5 (T : Finset (Sym2 (Fin 5))) : ℝ :=
  if isStar_5 T then 1 else 7 / 12

lemma w4_5_nonneg (T : Finset (Sym2 (Fin 5))) : 0 ≤ w4_5 T := by
  unfold w4_5; split_ifs <;> norm_num

private noncomputable def starEdges_5 (v : Fin 5) : Finset (Sym2 (Fin 5)) :=
  (allEdges 5).filter (fun e => v ∈ e)

private noncomputable def cross5 (S : Finset (Fin 5)) : Finset (Sym2 (Fin 5)) :=
  (allEdges 5).filter (fun e => (e.out.1 ∈ S ∧ e.out.2 ∉ S) ∨ (e.out.1 ∉ S ∧ e.out.2 ∈ S))

lemma card_starEdges_5 (v : Fin 5) : (starEdges_5 v).card = 4 := by
  have hEq : starEdges_5 v = ((Finset.univ.erase v).image (fun u => s(v, u))) := by
    ext e; simp only [starEdges_5, Finset.mem_filter, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨he, hv⟩
      have hne := edge_ne_of_mem_allEdges_5 he
      rw [← sym2_out_eq e, Sym2.mem_iff] at hv
      rcases hv with h1 | h2
      · exact ⟨e.out.2, fun h => hne (h1.symm.trans h.symm), by rw [h1]; exact sym2_out_eq e⟩
      · exact ⟨e.out.1, fun h => hne (h.trans h2), by rw [h2, Sym2.eq_swap]; exact sym2_out_eq e⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by rw [mem_allEdges]; simp [Sym2.mk_isDiag_iff, hu.symm], by simp⟩
  rw [hEq, Finset.card_image_of_injOn]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  · intro u1 _ u2 _ hEq'
    rw [Sym2.eq_iff] at hEq'
    rcases hEq' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

lemma card_cross5 (S : Finset (Fin 5)) : (cross5 S).card = S.card * (5 - S.card) := by
  have hEq : cross5 S = (S ×ˢ (Finset.univ \ S)).image Sym2.mk.uncurry := by
    ext e
    simp only [cross5, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Function.uncurry]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨(e.out.1, e.out.2), ⟨h1, h2⟩, sym2_out_eq e⟩
      · exact ⟨(e.out.2, e.out.1), ⟨h2, h1⟩, by rw [Sym2.eq_swap]; exact sym2_out_eq e⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      refine ⟨by rw [mem_allEdges]; simp [Sym2.mk_isDiag_iff, hab], ?_⟩
      have heq := sym2_out_eq s(a, b)
      have hma : a ∈ s(s(a, b).out.1, s(a, b).out.2) := by rw [heq]; simp
      have hmb : b ∈ s(s(a, b).out.1, s(a, b).out.2) := by rw [heq]; simp
      rw [Sym2.mem_iff] at hma hmb
      rcases hma with ha1 | ha2 <;> rcases hmb with hb1 | hb2
      · exact absurd (ha1.trans hb1.symm) hab
      · exact Or.inl ⟨ha1 ▸ ha, hb2 ▸ hb⟩
      · exact Or.inr ⟨hb1 ▸ hb, ha2 ▸ ha⟩
      · exact absurd (ha2.trans hb2.symm) hab
  rw [hEq, Finset.card_image_of_injOn]
  · rw [Finset.card_product]
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at hsd
    have hb : (Finset.univ \ S).card = 5 - S.card := by omega
    rw [hb]
  · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
    rw [Function.uncurry, Function.uncurry, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1.1 h2.2

lemma mem_cross5_iff {S : Finset (Fin 5)} {e : Sym2 (Fin 5)} :
    e ∈ cross5 S ↔ e ∈ allEdges 5 ∧
      ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, e = s(a, b) := by
  constructor
  · intro he
    have hf := Finset.mem_filter.mp he
    refine ⟨hf.1, ?_⟩
    rcases hf.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e.out.1, h1, e.out.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, (sym2_out_eq e).symm⟩
    · exact ⟨e.out.2, h2, e.out.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩,
        by rw [Sym2.eq_swap]; exact (sym2_out_eq e).symm⟩
  · rintro ⟨he, a, ha, b, hb, rfl⟩
    have hb' : b ∉ S := (Finset.mem_sdiff.mp hb).2
    have hab : a ≠ b := fun h => hb' (h ▸ ha)
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    have heq := sym2_out_eq s(a, b)
    have hma : a ∈ s(s(a, b).out.1, s(a, b).out.2) := by rw [heq]; simp
    have hmb : b ∈ s(s(a, b).out.1, s(a, b).out.2) := by rw [heq]; simp
    rw [Sym2.mem_iff] at hma hmb
    rcases hma with ha1 | ha2 <;> rcases hmb with hb1 | hb2
    · exact absurd (ha1.trans hb1.symm) hab
    · exact Or.inl ⟨ha1 ▸ ha, hb2 ▸ hb'⟩
    · exact Or.inr ⟨hb1 ▸ hb', ha2 ▸ ha⟩
    · exact absurd (ha2.trans hb2.symm) hab

private lemma mem_starEdges_iff_mem_trees_5 {T : Finset (Sym2 (Fin 5))}
    (hTsub : T ⊆ allEdges 5) (hT4 : T.card = 4) (hstar : isStar_5 T) :
    ∃ v : Fin 5, T = starEdges_5 v := by
  obtain ⟨v, hv⟩ := hstar
  have hsub : T ⊆ starEdges_5 v := fun e he => Finset.mem_filter.mpr ⟨hTsub he, hv e he⟩
  exact ⟨v, Finset.eq_of_subset_of_card_le hsub (by rw [card_starEdges_5, hT4])⟩

lemma starEdges_5_isAcyclic (v : Fin 5) :
    (SimpleGraph.fromEdgeSet (starEdges_5 v : Set (Sym2 (Fin 5)))).IsAcyclic := by
  intro u c hc
  have hL3 : 3 ≤ c.length := hc.three_le_length
  have hget : ∀ i < c.length,
      c.getVert i = v ∨ c.getVert (i + 1) = v := by
    intro i hi
    have hadj := c.adj_getVert_succ hi
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    have hmem := (Finset.mem_filter.mp hadj.1).2
    rw [Sym2.mem_iff] at hmem
    exact hmem.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  have hne : ∀ i j, i < c.length → j < c.length → i ≠ j → c.getVert i ≠ c.getVert j := by
    intro i j hi hj hij heq
    have hinj : c.support.tail.Nodup := hc.support_nodup
    have htail_len : c.support.tail.length = c.length := by simp
    have hget_t : ∀ k (hk : k < c.length),
        c.support.tail[k]'(by rw [htail_len]; exact hk) = c.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail]
      exact (c.getVert_eq_support_getElem (by omega)).symm
    have h1 : ∀ a b, 1 ≤ a → a ≤ c.length → 1 ≤ b → b ≤ c.length → a ≠ b →
        c.getVert a ≠ c.getVert b := by
      intro a b ha1 hal hb1 hbl hab hEq
      have ha' : a - 1 < c.length := by omega
      have hb' : b - 1 < c.length := by omega
      have hidx : (⟨a - 1, by rw [htail_len]; exact ha'⟩ : Fin c.support.tail.length) =
          ⟨b - 1, by rw [htail_len]; exact hb'⟩ := by
        apply (List.nodup_iff_injective_getElem.mp hinj)
        change c.support.tail[a - 1]'(by rw [htail_len]; exact ha') =
          c.support.tail[b - 1]'(by rw [htail_len]; exact hb')
        rw [hget_t (a - 1) ha', hget_t (b - 1) hb',
          show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
        exact hEq
      have hval := congrArg Fin.val hidx; dsimp at hval; omega
    by_cases hi0 : i = 0
    · subst hi0
      rw [show c.getVert 0 = c.getVert c.length by rw [c.getVert_zero, c.getVert_length]] at heq
      exact h1 c.length j (by omega) le_rfl (by omega) (by omega) (by omega) heq
    · by_cases hj0 : j = 0
      · subst hj0
        rw [show c.getVert 0 = c.getVert c.length by rw [c.getVert_zero, c.getVert_length]] at heq
        exact h1 i c.length (by omega) (by omega) (by omega) le_rfl (by omega) heq
      · exact h1 i j (by omega) (by omega) (by omega) (by omega) hij heq
  rcases hget 0 (by omega) with h0 | h1
  · rcases hget 1 (by omega) with h1' | h2
    · exact hne 0 1 (by omega) (by omega) (by omega) (h0.trans h1'.symm)
    · exact hne 0 2 (by omega) (by omega) (by omega) (h0.trans h2.symm)
  · rcases hget 2 (by omega) with h2 | h3
    · exact hne 1 2 (by omega) (by omega) (by omega) (h1.trans h2.symm)
    · by_cases hL3' : c.length = 3
      · rw [show (2 : ℕ) + 1 = c.length by omega, c.getVert_length, ← c.getVert_zero] at h3
        exact hne 1 0 (by omega) (by omega) (by omega) (h1.trans h3.symm)
      · exact hne 1 3 (by omega) (by omega) (by omega) (h1.trans h3.symm)

lemma starEdges_5_mem_trees_5 (v : Fin 5) : starEdges_5 v ∈ trees_5 :=
  Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.filter_subset _ _, card_starEdges_5 v⟩, starEdges_5_isAcyclic v⟩

lemma starEdges_5_rank (v : Fin 5) :
    graphRank (SimpleGraph.fromEdgeSet (starEdges_5 v : Set (Sym2 (Fin 5)))) = 4 := by
  have hsub : starEdges_5 v ⊆ allEdges 5 := Finset.filter_subset _ _
  rw [graphRank_eq_edgeSet_ncard_of_acyclic (starEdges_5_isAcyclic v),
    edgeSet_fromEdgeSet_ncard_of_subset_allEdges hsub,
    card_starEdges_5]

private lemma starEdges_5_injective : Function.Injective starEdges_5 := by
  intro u v hEq
  by_contra hne
  have hex : ∃ w : Fin 5, w ≠ u ∧ w ≠ v := by
    have hcard : (Finset.univ \ ({u, v} : Finset (Fin 5))).card = 3 := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, v} : Finset (Fin 5)))
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hne] at hsd; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({u, v} : Finset (Fin 5))).card)
    have hw' := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    exact ⟨w, hw'.1, hw'.2⟩
  obtain ⟨w, hwu, hwv⟩ := hex
  have hmem : s(u, w) ∈ starEdges_5 u :=
    Finset.mem_filter.mpr ⟨by rw [mem_allEdges]; simp [Sym2.mk_isDiag_iff, hwu.symm], by simp⟩
  rw [hEq] at hmem
  have hv := (Finset.mem_filter.mp hmem).2
  rw [Sym2.mem_iff] at hv
  exact hv.elim (fun h => hne h.symm) (fun h => hwv h.symm)

private lemma graphRank_eq_four_iff_connected {T : Finset (Sym2 (Fin 5))} :
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4 ↔
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).Connected := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum : ∑ c : G.ConnectedComponent, c.supp.ncard = 5 := by
    let f : Fin 5 → G.ConnectedComponent := G.connectedComponentMk
    have hcard : ∀ c : G.ConnectedComponent,
        c.supp.ncard = (Finset.univ.filter (fun v : Fin 5 => f v = c)).card := by
      intro c
      have hEq : c.supp = ((Finset.univ.filter (fun v : Fin 5 => f v = c)) : Set (Fin 5)) := by
        ext v; simp [f, SimpleGraph.ConnectedComponent.mem_supp_iff]
      rw [hEq, Set.ncard_coe_finset]
    simp_rw [hcard]
    rw [← Finset.card_biUnion (by
      intro c1 _ c2 _ hne
      exact Finset.disjoint_left.mpr fun v h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    have hu : (Finset.univ.biUnion fun c : G.ConnectedComponent =>
        Finset.univ.filter (fun v : Fin 5 => f v = c)) = Finset.univ := by
      ext v; simp
    rw [hu, Finset.card_univ, Fintype.card_fin]
  have hr : graphRank G + Fintype.card G.ConnectedComponent = 5 := by
    rw [graphRank_eq_sum_component_sizes G]
    have h1 : (∑ c : G.ConnectedComponent, (c.supp.ncard - 1)) + Fintype.card G.ConnectedComponent
        = ∑ c : G.ConnectedComponent, c.supp.ncard := by
      rw [show Fintype.card G.ConnectedComponent = ∑ _c : G.ConnectedComponent, 1 by simp,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _
      have := c.nonempty_supp.ncard_pos; omega
    omega
  constructor
  · intro h4
    refine ⟨fun u v => ?_⟩
    have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact SimpleGraph.ConnectedComponent.exact (hsub.elim _ _)
  · intro hconn
    have hcc1 : Fintype.card G.ConnectedComponent = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk 0, fun c => by
        obtain ⟨u, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.sound (hconn u 0)⟩
    omega

private lemma unique_small_side_of_rank4 {T : Finset (Sym2 (Fin 5))}
    (hr4 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
    {S1 S2 : Finset (Fin 5)}
    (h1 : S1.card ≤ 2) (h2 : S2.card ≤ 2)
    (hc1 : T ⊆ cross5 S1) (hc2 : T ⊆ cross5 S2) : S1 = S2 := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  have hconn := graphRank_eq_four_iff_connected.mp hr4
  let f1 : Fin 5 → Bool := fun v => decide (v ∈ S1)
  let f2 : Fin 5 → Bool := fun v => decide (v ∈ S2)
  have hstep1 : ∀ u v, G.Adj u v → f1 u ≠ f1 v := by
    intro u v huv
    have he : s(u, v) ∈ T := by rw [SimpleGraph.fromEdgeSet_adj] at huv; exact huv.1
    obtain ⟨_, a, ha, b, hb, hab⟩ := mem_cross5_iff.mp (hc1 he)
    have hb' : b ∉ S1 := (Finset.mem_sdiff.mp hb).2
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f1, ha, hb']
  have hstep2 : ∀ u v, G.Adj u v → f2 u ≠ f2 v := by
    intro u v huv
    have he : s(u, v) ∈ T := by rw [SimpleGraph.fromEdgeSet_adj] at huv; exact huv.1
    obtain ⟨_, a, ha, b, hb, hab⟩ := mem_cross5_iff.mp (hc2 he)
    have hb' : b ∉ S2 := (Finset.mem_sdiff.mp hb).2
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f2, ha, hb']
  have hxor : ∀ u v, G.Reachable u v → (f1 u == f2 u) = (f1 v == f2 v) := by
    intro u v ⟨w⟩
    induction w with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      have h1' := hstep1 x y hxy
      have h2' := hstep2 x y hxy
      have hloc : (f1 x == f2 x) = (f1 y == f2 y) := by
        cases hx1 : f1 x <;> cases hy1 : f1 y <;> cases hx2 : f2 x <;> cases hy2 : f2 y <;> simp_all
      exact hloc.trans ih
  by_cases hsame : f1 0 = f2 0
  · ext v
    have hv := hxor 0 v (hconn 0 v)
    simp only [hsame, beq_self_eq_true, eq_comm, beq_iff_eq] at hv
    simp [f1, f2] at hv ⊢
    tauto
  · have hcomp : S2 = Finset.univ \ S1 := by
      ext v
      have hv := hxor 0 v (hconn 0 v)
      have hb0 : (f1 0 == f2 0) = false := by cases h10 : f1 0 <;> cases h20 : f2 0 <;> simp_all
      rw [hb0] at hv
      have hne : f1 v ≠ f2 v := by cases h1v : f1 v <;> cases h2v : f2 v <;> simp_all
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hv1 : v ∈ S1 <;> simp [f1, f2, hv1] at hne ⊢ <;> exact hne
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S1)
    rw [Finset.card_univ, Fintype.card_fin, ← hcomp] at hsd
    omega

private lemma exists_unique_small_side_rank4 {T : Finset (Sym2 (Fin 5))}
    (hT : T ∈ rankSet5 4) :
    ∃! S : Finset (Fin 5), (S.card = 1 ∨ S.card = 2) ∧ T ⊆ cross5 S := by
  have hT' := Finset.mem_filter.mp hT
  have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp hT'.1
  obtain ⟨col⟩ := hT'.2.1
  let P0 := Finset.univ.filter (fun x : Fin 5 => col x = 0)
  let P1 := Finset.univ.filter (fun x : Fin 5 => col x = 1)
  have hdisj : Disjoint P0 P1 := Finset.disjoint_left.mpr fun x h0 h1 =>
    absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide)
  have hsum : P0.card + P1.card = 5 := by
    have hu : P0 ∪ P1 = Finset.univ := by
      ext x; simp only [Finset.mem_union, P0, P1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have : (col x).val = 0 ∨ (col x).val = 1 := by omega
      exact this.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
    rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
  let S := if P0.card ≤ P1.card then P0 else P1
  have hS_le2 : S.card ≤ 2 := by dsimp [S]; split_ifs <;> omega
  have hT_sub : T ⊆ cross5 S := by
    intro e he
    have hne := edge_ne_of_mem_allEdges_5 (hTsub he)
    have hadj : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).Adj e.out.1 e.out.2 := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rwa [sym2_out_eq e], hne⟩
    have hcol_ne := col.valid hadj
    refine Finset.mem_filter.mpr ⟨hTsub he, ?_⟩
    dsimp [S]
    split_ifs with hle
    · by_cases h1 : col e.out.1 = 0
      · left; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          fun hm => hcol_ne (h1.trans (Finset.mem_filter.mp hm).2.symm)⟩
      · right; refine ⟨fun hm => h1 (Finset.mem_filter.mp hm).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have : ∀ a b : Fin 2, a ≠ b → a ≠ 0 → b = 0 := by decide
            exact this _ _ hcol_ne h1⟩⟩
    · by_cases h1 : col e.out.1 = 1
      · left; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          fun hm => hcol_ne (h1.trans (Finset.mem_filter.mp hm).2.symm)⟩
      · right; refine ⟨fun hm => h1 (Finset.mem_filter.mp hm).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have : ∀ a b : Fin 2, a ≠ b → a ≠ 1 → b = 1 := by decide
            exact this _ _ hcol_ne h1⟩⟩
  have hS_pos : 1 ≤ S.card := by
    by_contra h0
    have hc : S.card = 0 := by omega
    have he0 : cross5 S = ∅ := Finset.card_eq_zero.mp (by rw [card_cross5, hc])
    rw [he0, Finset.subset_empty] at hT_sub
    have hconn := graphRank_eq_four_iff_connected.mp hT'.2.2
    obtain ⟨w⟩ := hconn 0 1
    cases w with
    | cons hadj _ => rw [hT_sub, SimpleGraph.fromEdgeSet_adj] at hadj; simp at hadj
  exact ⟨S, ⟨by omega, hT_sub⟩, fun S' ⟨hS'c, hS'sub⟩ =>
    unique_small_side_of_rank4 hT'.2.2 (by omega) hS_le2 hS'sub hT_sub⟩

private lemma rank4_of_subset_cross5 {S : Finset (Fin 5)} {T : Finset (Sym2 (Fin 5))} (hS : S.card = 2)
    (hTsub : T ⊆ cross5 S) :
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4 ↔
      4 ≤ T.card ∧ ∀ b ∈ Finset.univ \ S, ∃ a ∈ S, s(a, b) ∈ T := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  have hsub_all : T ⊆ allEdges 5 := hTsub.trans (Finset.filter_subset _ _)
  have hadj_iff : ∀ a b, G.Adj a b ↔ s(a, b) ∈ T := by
    intro a b; rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rintro rfl; have := mem_allEdges.mp (hsub_all h); simp at this
  obtain ⟨s0, s1, hsne, hSeq⟩ := Finset.card_eq_two.mp hS
  let B := Finset.univ \ S
  have hBcard : B.card = 3 := by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hu : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    dsimp [B]; omega
  have hmem_pair : ∀ e ∈ cross5 S, ∃! b, b ∈ B ∧ b ∈ e := by
    intro e he
    obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_cross5_iff.mp he
    refine ⟨b, ⟨hb, by simp⟩, fun b' ⟨hb', hb'e⟩ => ?_⟩
    rw [Sym2.mem_iff] at hb'e
    rcases hb'e with rfl | rfl
    · exact absurd ha (Finset.mem_sdiff.mp hb').2
    · rfl
  rw [graphRank_eq_four_iff_connected]
  constructor
  · intro hconn
    have h4 : 4 ≤ T.card := by
      obtain ⟨F, hF⟩ := spanningForests_nonempty G
      have hFG := (mem_spanningForests.mp hF).1
      have hFacyc := (mem_spanningForests.mp hF).2.1
      have hFr : F.edgeSet.ncard = 4 := by
        rw [← graphRank_eq_edgeSet_ncard_of_acyclic hFacyc,
          graphRank_eq_of_reachable_eq (IsSpanningForest.reachable_eq (mem_spanningForests.mp hF)),
          graphRank_eq_four_iff_connected.mpr hconn]
      have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite _)
      rwa [hFr, edgeSet_fromEdgeSet_ncard_of_subset_allEdges hsub_all] at hle
    refine ⟨h4, fun b hb => ?_⟩
    obtain ⟨w⟩ := hconn b s0
    cases w with
    | nil => exact absurd (hSeq.symm ▸ by simp : s0 ∈ S) (Finset.mem_sdiff.mp hb).2
    | @cons _ y _ hby _ =>
      have hmem := (hadj_iff b y).mp hby
      obtain ⟨_, a, ha, b', hb', hab⟩ := mem_cross5_iff.mp (hTsub hmem)
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨hb_eq, _⟩ | ⟨_, hy_eq⟩
      · exact absurd (hb_eq ▸ ha) (Finset.mem_sdiff.mp hb).2
      · refine ⟨y, hy_eq ▸ ha, ?_⟩; rwa [Sym2.eq_swap]
  · rintro ⟨h4, hall⟩
    have hsum : T.card = ∑ b ∈ B, (T.filter (fun e => b ∈ e)).card := by
      have hbi : T = B.biUnion (fun b => T.filter (fun e => b ∈ e)) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro he; obtain ⟨b, ⟨hb, hbe⟩, _⟩ := hmem_pair e (hTsub he)
          exact ⟨b, hb, he, hbe⟩
        · rintro ⟨_, _, he, _⟩; exact he
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro x hx y hy hxy
      refine Finset.disjoint_left.mpr fun e hex hey => hxy ?_
      obtain ⟨b, _, huniq⟩ := hmem_pair e (hTsub (Finset.mem_filter.mp hex).1)
      exact (huniq x ⟨hx, (Finset.mem_filter.mp hex).2⟩).trans
        (huniq y ⟨hy, (Finset.mem_filter.mp hey).2⟩).symm
    have hex2 : ∃ b0 ∈ B, 2 ≤ (T.filter (fun e => b0 ∈ e)).card := by
      by_contra hno; push Not at hno
      have hle : ∑ b ∈ B, (T.filter (fun e => b ∈ e)).card ≤ ∑ _b ∈ B, 1 :=
        Finset.sum_le_sum fun b hb => by have := hno b hb; omega
      rw [← hsum, Finset.sum_const, smul_eq_mul, mul_one, hBcard] at hle; omega
    obtain ⟨b0, hb0, hdeg2⟩ := hex2
    have hsub2 : T.filter (fun e => b0 ∈ e) ⊆ ({s(s0, b0), s(s1, b0)} : Finset (Sym2 (Fin 5))) := by
      intro e he
      have hf := Finset.mem_filter.mp he
      obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_cross5_iff.mp (hTsub hf.1)
      have hb_eq : b = b0 := by
        rw [Sym2.mem_iff] at hf
        rcases hf.2 with rfl | rfl
        · exact absurd ha (Finset.mem_sdiff.mp hb0).2
        · rfl
      subst hb_eq
      rw [hSeq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp
    have heq2 : T.filter (fun e => b0 ∈ e) = {s(s0, b0), s(s1, b0)} :=
      Finset.eq_of_subset_of_card_le hsub2 (le_trans Finset.card_le_two hdeg2)
    have h0b0 : s(s0, b0) ∈ T := by
      have hm : s(s0, b0) ∈ T.filter (fun e => b0 ∈ e) := by rw [heq2]; simp
      exact (Finset.mem_filter.mp hm).1
    have h1b0 : s(s1, b0) ∈ T := by
      have hm : s(s1, b0) ∈ T.filter (fun e => b0 ∈ e) := by rw [heq2]; simp
      exact (Finset.mem_filter.mp hm).1
    have hr_s : ∀ u ∈ S, G.Reachable u b0 := by
      intro u hu; rw [hSeq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact SimpleGraph.Adj.reachable ((hadj_iff _ b0).mpr h0b0)
      · exact SimpleGraph.Adj.reachable ((hadj_iff _ b0).mpr h1b0)
    have hr_all : ∀ x : Fin 5, G.Reachable x b0 := fun x => by
      by_cases hx : x ∈ S
      · exact hr_s x hx
      · obtain ⟨a, ha, hax⟩ := hall x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
        exact (SimpleGraph.Adj.reachable ((hadj_iff x a).mpr (by rw [Sym2.eq_swap]; exact hax))).trans (hr_s a ha)
    exact ⟨fun u v => (hr_all u).trans (hr_all v).symm⟩

private lemma tree_is_acyclic_of_rank4_card4 {T : Finset (Sym2 (Fin 5))}
    (hTsub : T ⊆ allEdges 5)
    (hr4 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
    (hcard4 : T.card = 4) :
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsAcyclic := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  obtain ⟨F, hF⟩ := spanningForests_nonempty G
  have hFG := (mem_spanningForests.mp hF).1
  have hFacyc := (mem_spanningForests.mp hF).2.1
  have hFr : F.edgeSet.ncard = 4 := by
    rw [← graphRank_eq_edgeSet_ncard_of_acyclic hFacyc,
      graphRank_eq_of_reachable_eq (IsSpanningForest.reachable_eq (mem_spanningForests.mp hF)), hr4]
  have hGcard : G.edgeSet.ncard = 4 := by
    rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard4]
  have hEq : F.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hFG) (by omega) (Set.toFinite _)
  have hFG_eq : F = G := by rw [← SimpleGraph.fromEdgeSet_edgeSet F, ← SimpleGraph.fromEdgeSet_edgeSet G, hEq]
  exact hFG_eq ▸ hFacyc

private lemma spanningForests_eq_image_trees_5 {T : Finset (Sym2 (Fin 5))}
    (hTsub : T ⊆ allEdges 5)
    (hr4 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4) :
    spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) =
      (trees_5.filter (fun U => U ⊆ T)).image
        (fun U : Finset (Sym2 (Fin 5)) => SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  ext F
  simp only [mem_spanningForests, Finset.mem_image, Finset.mem_filter]
  constructor
  · intro hF
    have hFG := hF.1
    have hFacyc := hF.2.1
    have hFr : F.edgeSet.ncard = 4 := by
      rw [← graphRank_eq_edgeSet_ncard_of_acyclic hFacyc,
        graphRank_eq_of_reachable_eq (IsSpanningForest.reachable_eq hF), hr4]
    let U : Finset (Sym2 (Fin 5)) := Finset.univ.filter (fun e => e ∈ F.edgeSet)
    have hUeq : SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5))) = F := by
      apply SimpleGraph.ext; funext a b; apply propext
      rw [SimpleGraph.fromEdgeSet_adj]
      simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeSet]
      exact ⟨And.left, fun h => ⟨h, F.ne_of_adj h⟩⟩
    have hUsub : U ⊆ T := fun e he => by
      have hm := SimpleGraph.edgeSet_mono hFG (Finset.mem_filter.mp he).2
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hm; exact hm.1
    have hUcard : U.card = 4 := by
      have h1 : (U : Set (Sym2 (Fin 5))) = F.edgeSet := by ext e; simp [U]
      rw [← Set.ncard_coe_finset, h1, hFr]
    refine ⟨U, ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hUsub.trans hTsub, hUcard⟩,
      by rwa [hUeq]⟩, hUsub⟩, hUeq⟩
  · rintro ⟨U, ⟨hUtree, hUsub⟩, rfl⟩
    have hUcard : U.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hUtree).1).2
    have hUacyc := (Finset.mem_filter.mp hUtree).2
    have hle : SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5))) ≤ G :=
      SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hUsub)
    have hUr : graphRank (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) = 4 := by
      rw [graphRank_eq_edgeSet_ncard_of_acyclic hUacyc,
        edgeSet_fromEdgeSet_ncard_of_subset_allEdges (hUsub.trans hTsub), hUcard]
    refine ⟨hle, hUacyc, fun F' hTF' _ hF'a => ?_⟩
    have hF'le : F'.edgeSet.ncard ≤ 4 := by
      rw [← graphRank_eq_edgeSet_ncard_of_acyclic hF'a]
      have := graphRank_le_pred_card (k := 5) (by omega) F'; omega
    have hTcard : (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))).edgeSet.ncard = 4 := by
      rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges (hUsub.trans hTsub), hUcard]
    have heq : (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))).edgeSet = F'.edgeSet :=
      Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hTF') (by omega) (Set.toFinite _)
    have : F' = SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5))) := by
      rw [← SimpleGraph.fromEdgeSet_edgeSet F',
        ← SimpleGraph.fromEdgeSet_edgeSet (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))), heq]
    exact this.le

private lemma fromEdgeSet_inj_on_allEdges_5 {U1 U2 : Finset (Sym2 (Fin 5))}
    (h1 : U1 ⊆ allEdges 5) (h2 : U2 ⊆ allEdges 5)
    (hEq : SimpleGraph.fromEdgeSet (U1 : Set (Sym2 (Fin 5))) =
      SimpleGraph.fromEdgeSet (U2 : Set (Sym2 (Fin 5)))) : U1 = U2 := by
  ext e
  have hS := congrArg SimpleGraph.edgeSet hEq
  rw [SimpleGraph.edgeSet_fromEdgeSet, SimpleGraph.edgeSet_fromEdgeSet] at hS
  have hd : ∀ x ∈ allEdges 5, x ∉ Sym2.diagSet := fun x hx => (mem_allEdges.mp hx)
  constructor
  · intro hm; have : e ∈ (U1 : Set (Sym2 (Fin 5))) \ Sym2.diagSet := ⟨hm, hd e (h1 hm)⟩
    rw [hS] at this; exact this.1
  · intro hm; have : e ∈ (U2 : Set (Sym2 (Fin 5))) \ Sym2.diagSet := ⟨hm, hd e (h2 hm)⟩
    rw [← hS] at this; exact this.1

/-- Complete combinatorial structure of the rank-4 bipartite subsets of `cross5 S` (`|S| = 2`). -/
private lemma rank4_cross5_structure {S : Finset (Fin 5)} (hS : S.card = 2) :
    let R4S : Finset (Finset (Sym2 (Fin 5))) := (cross5 S).powerset.filter (fun (T : Finset (Sym2 (Fin 5))) =>
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
    let T4S : Finset (Finset (Sym2 (Fin 5))) := R4S.filter (fun T => T.card = 4)
    let G5S : Finset (Finset (Sym2 (Fin 5))) := R4S.filter (fun T => T.card = 5)
    let G6S : Finset (Finset (Sym2 (Fin 5))) := R4S.filter (fun T => T.card = 6)
    T4S.card = 12 ∧
    (∀ T ∈ T4S, T ∈ trees_5 ∧ ¬ isStar_5 T) ∧
    (∀ T ∈ trees_5, T ⊆ cross5 S → T ∈ T4S) ∧
    (∀ T ∈ R4S, T.card = 4 ∨ T.card = 5 ∨ T.card = 6) ∧
    G5S = (cross5 S).image (fun e => (cross5 S).erase e) ∧
    G6S = {cross5 S} ∧
    (∀ T ∈ G5S, (T4S.filter (fun U => U ⊆ T)).card = 4) ∧
    (∀ T ∈ G6S, (T4S.filter (fun U => U ⊆ T)).card = 12) ∧
    (∀ U ∈ T4S, (G5S.filter (fun T => U ⊆ T)).card = 2) ∧
    (∀ U ∈ T4S, (G6S.filter (fun T => U ⊆ T)).card = 1) := by
  intro R4S T4S G5S G6S
  obtain ⟨s0, s1, hsne, hSeq⟩ := Finset.card_eq_two.mp hS
  let B := Finset.univ \ S
  have hBcard : B.card = 3 := by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hu : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    dsimp [B]; omega
  obtain ⟨b0, b1, b2, h01, h02, h12, hBeq⟩ := Finset.card_eq_three.mp hBcard
  have hcard_c : (cross5 S).card = 6 := by rw [card_cross5, hS]
  have hpair_mem : ∀ b ∈ B, s(s0, b) ∈ cross5 S ∧ s(s1, b) ∈ cross5 S ∧ s(s0, b) ≠ s(s1, b) := by
    intro b hb
    have h0b : s0 ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hSeq.symm ▸ by simp)
    have h1b : s1 ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hSeq.symm ▸ by simp)
    refine ⟨mem_cross5_iff.mpr ⟨by rw [mem_allEdges]; simp [h0b], s0, hSeq.symm ▸ by simp, b, hb, rfl⟩,
      mem_cross5_iff.mpr ⟨by rw [mem_allEdges]; simp [h1b], s1, hSeq.symm ▸ by simp, b, hb, rfl⟩,
      fun h => by rw [Sym2.eq_iff] at h; exact h.elim (fun p => hsne p.1) (fun p => h0b p.1)⟩
  let badPairs : Finset (Finset (Sym2 (Fin 5))) :=
    B.image (fun b => {s(s0, b), s(s1, b)})
  have hbad_card : badPairs.card = 3 := by
    rw [Finset.card_image_of_injOn, hBcard]
    intro x hx y hy hEq
    have hmem : s(s0, x) ∈ ({s(s0, y), s(s1, y)} : Finset (Sym2 (Fin 5))) := by
      dsimp only at hEq; rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with (⟨_, rfl⟩ | ⟨hs, _⟩) | (⟨h01', _⟩ | ⟨hs, _⟩)
    · rfl
    · exact absurd (hs ▸ hSeq.symm ▸ by simp : y ∈ S) (Finset.mem_sdiff.mp hy).2
    · exact absurd h01' hsne
    · exact absurd (hs ▸ hSeq.symm ▸ by simp : y ∈ S) (Finset.mem_sdiff.mp hy).2
  have hbad_sub : badPairs ⊆ (cross5 S).powersetCard 2 := by
    intro D hD; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hm0, hm1, hne⟩ := hpair_mem b hb
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hm0 (Finset.singleton_subset_iff.mpr hm1), Finset.card_pair hne⟩
  have hT4_iff : ∀ T, T ∈ T4S ↔ T ⊆ cross5 S ∧ T.card = 4 ∧ (cross5 S \ T) ∉ badPairs := by
    intro T; simp only [T4S, R4S, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hr4⟩, hc4⟩
      refine ⟨hsub, hc4, fun hbad => ?_⟩
      obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hbad
      obtain ⟨a, ha, hab⟩ := ((rank4_of_subset_cross5 hS hsub).mp hr4).2 b hb
      have hmem : s(a, b) ∈ cross5 S \ T := by
        rw [← hbeq]; rw [hSeq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp
      exact (Finset.mem_sdiff.mp hmem).2 hab
    · rintro ⟨hsub, hc4, hnbad⟩
      refine ⟨⟨hsub, (rank4_of_subset_cross5 hS hsub).mpr ⟨by omega, fun b hb => ?_⟩⟩, hc4⟩
      by_contra hnone; push Not at hnone
      obtain ⟨hm0, hm1, hne⟩ := hpair_mem b hb
      have hsub_d : ({s(s0, b), s(s1, b)} : Finset (Sym2 (Fin 5))) ⊆ cross5 S \ T := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hm0, hnone s0 (hSeq.symm ▸ by simp)⟩
        · exact Finset.mem_sdiff.mpr ⟨hm1, hnone s1 (hSeq.symm ▸ by simp)⟩
      have hd_c : (cross5 S \ T).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hsub; rw [hcard_c, hc4] at this; omega
      have hdeq : cross5 S \ T = {s(s0, b), s(s1, b)} :=
        (Finset.eq_of_subset_of_card_le hsub_d (by rw [Finset.card_pair hne, hd_c])).symm
      exact hnbad (Finset.mem_image.mpr ⟨b, hb, hdeq.symm⟩)
  have hT4_eq : T4S = (((cross5 S).powersetCard 2 \ badPairs).image (fun D => cross5 S \ D)) := by
    ext T; rw [hT4_iff]; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hc4, hnbad⟩
      have hd_c : (cross5 S \ T).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hsub; rw [hcard_c, hc4] at this; omega
      refine ⟨cross5 S \ T, ⟨⟨Finset.sdiff_subset, hd_c⟩, hnbad⟩, ?_⟩
      ext e; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => by_contra fun hn => h2 ⟨h1, hn⟩, fun h => ⟨hsub h, fun hn => hn.2 h⟩⟩
    · rintro ⟨D, ⟨⟨hDsub, hDc⟩, hDnbad⟩, rfl⟩
      have hsd : cross5 S \ (cross5 S \ D) = D := by
        ext e; simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2⟩ => by_contra fun hn => h2 ⟨h1, hn⟩, fun h => ⟨hDsub h, fun hn => hn.2 h⟩⟩
      refine ⟨Finset.sdiff_subset, ?_, by rwa [hsd]⟩
      have := Finset.card_sdiff_add_card_eq_card hDsub; rw [hcard_c, hDc] at this; omega
  have hT4_card : T4S.card = 12 := by
    rw [hT4_eq, Finset.card_image_of_injOn]
    · have := Finset.card_sdiff_add_card_eq_card hbad_sub
      rw [Finset.card_powersetCard, hcard_c, hbad_card] at this
      have hch : Nat.choose 6 2 = 15 := by decide
      omega
    · intro D1 h1 D2 h2 hEq
      have h1s := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h1).1).1
      have h2s := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h2).1).1
      have hsd : ∀ D ⊆ cross5 S, cross5 S \ (cross5 S \ D) = D := fun D hD => by
        ext e; simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨a, b⟩ => by_contra fun hn => b ⟨a, hn⟩, fun h => ⟨hD h, fun hn => hn.2 h⟩⟩
      have := congrArg (fun X => cross5 S \ X) hEq
      simpa only [hsd D1 h1s, hsd D2 h2s] using this
  have hT4_trees : ∀ T ∈ T4S, T ∈ trees_5 ∧ ¬ isStar_5 T := by
    intro T hT
    have hsub := (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1)
    have hr4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
    have hc4 := (Finset.mem_filter.mp hT).2
    have hsub_all : T ⊆ allEdges 5 := hsub.trans (Finset.filter_subset _ _)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub_all, hc4⟩,
      tree_is_acyclic_of_rank4_card4 hsub_all hr4 hc4⟩, ?_⟩
    intro hstar
    obtain ⟨v, hv⟩ := mem_starEdges_iff_mem_trees_5 hsub_all hc4 hstar
    have hSv : ({v} : Finset (Fin 5)).card = 1 := Finset.card_singleton v
    have hsub_v : T ⊆ cross5 {v} := by
      rw [hv]; intro e he; have hf := Finset.mem_filter.mp he
      have hne := edge_ne_of_mem_allEdges_5 hf.1
      rw [← sym2_out_eq e, Sym2.mem_iff] at hf
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, ?_⟩
      rcases hf.2 with h1 | h2
      · exact Or.inl ⟨by simp [h1.symm], fun hm => hne (h1.symm.trans (Finset.mem_singleton.mp hm).symm)⟩
      · exact Or.inr ⟨fun hm => hne ((Finset.mem_singleton.mp hm).trans h2), by simp [h2.symm]⟩
    have hEq := unique_small_side_of_rank4 hr4 (by rw [hSv]; omega) (by rw [hS]) hsub_v hsub
    rw [← hEq, hSv] at hS; omega
  have htrees_sub : ∀ T ∈ trees_5, T ⊆ cross5 S → T ∈ T4S := by
    intro T hT hsub
    have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
    have hA := (Finset.mem_filter.mp hT).2
    have hr4 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4 := by
      rw [graphRank_eq_edgeSet_ncard_of_acyclic hA,
        edgeSet_fromEdgeSet_ncard_of_subset_allEdges hP.1, hP.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hr4⟩, hP.2⟩
  have hR4_cards : ∀ T ∈ R4S, T.card = 4 ∨ T.card = 5 ∨ T.card = 6 := by
    intro T hT
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hr4 := (Finset.mem_filter.mp hT).2
    have hge4 := ((rank4_of_subset_cross5 hS hsub).mp hr4).1
    have hle6 : T.card ≤ 6 := (Finset.card_le_card hsub).trans_eq hcard_c
    omega
  have hG5_eq : G5S = (cross5 S).image (fun e => (cross5 S).erase e) := by
    ext T; simp only [G5S, R4S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, _⟩, hc5⟩
      have hd_c : (cross5 S \ T).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hsub; rw [hcard_c, hc5] at this; omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hd_c
      have he_in : e ∈ cross5 S := (Finset.mem_sdiff.mp (by rw [he]; simp)).1
      refine ⟨e, he_in, ?_⟩
      ext x; simp only [Finset.mem_erase]
      exact ⟨fun ⟨hx, hm⟩ => by_contra fun hn => hx (Finset.mem_singleton.mp (he ▸ Finset.mem_sdiff.mpr ⟨hm, hn⟩)),
        fun hx => ⟨fun hxe => (Finset.mem_sdiff.mp (by rw [he, hxe]; simp)).2 hx, hsub hx⟩⟩
    · rintro ⟨e, he, rfl⟩
      have hsub := Finset.erase_subset e (cross5 S)
      have hc5 : ((cross5 S).erase e).card = 5 := by rw [Finset.card_erase_of_mem he, hcard_c]
      refine ⟨⟨hsub, (rank4_of_subset_cross5 hS hsub).mpr ⟨by omega, fun b hb => ?_⟩⟩, hc5⟩
      obtain ⟨hm0, hm1, hne⟩ := hpair_mem b hb
      by_cases h0e : s(s0, b) = e
      · exact ⟨s1, hSeq.symm ▸ by simp, Finset.mem_erase.mpr ⟨h0e ▸ hne.symm, hm1⟩⟩
      · exact ⟨s0, hSeq.symm ▸ by simp, Finset.mem_erase.mpr ⟨h0e, hm0⟩⟩
  have hG6_eq : G6S = {cross5 S} := by
    ext T; simp only [G6S, R4S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hsub, _⟩, hc6⟩; exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_c, hc6])
    · rintro rfl
      refine ⟨⟨Finset.Subset.rfl, (rank4_of_subset_cross5 hS Finset.Subset.rfl).mpr
        ⟨by omega, fun b hb => ⟨s0, hSeq.symm ▸ by simp, (hpair_mem b hb).1⟩⟩⟩, hcard_c⟩
  have hG5_inc : ∀ T ∈ G5S, (T4S.filter (fun U => U ⊆ T)).card = 4 := by
    intro T hT
    rw [hG5_eq] at hT
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_cross5_iff.mp he
    obtain ⟨hm0, hm1, hne⟩ := hpair_mem b hb
    let partner : Sym2 (Fin 5) := if a = s0 then s(s1, b) else s(s0, b)
    have hpa_ne : partner ≠ s(a, b) := by
      rw [hSeq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      dsimp [partner]; rcases ha with rfl | rfl
      · simp only [↓reduceIte, ne_eq, Sym2.eq_iff, not_or]
        exact ⟨fun ⟨h1, _⟩ => hsne.symm h1,
          fun ⟨h1, _⟩ => (Finset.mem_sdiff.mp hb).2 (h1 ▸ hSeq.symm ▸ by simp)⟩
      · simp only [if_neg hsne.symm, ne_eq, Sym2.eq_iff, not_or]
        exact ⟨fun ⟨h1, _⟩ => hsne h1,
          fun ⟨h1, _⟩ => (Finset.mem_sdiff.mp hb).2 (h1 ▸ hSeq.symm ▸ by simp)⟩
    have hpa_in : partner ∈ cross5 S := by
      dsimp [partner]; split_ifs
      · exact hm1
      · exact hm0
    have hpair_eq : ({s(a, b), partner} : Finset (Sym2 (Fin 5))) = {s(s0, b), s(s1, b)} := by
      rw [hSeq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      dsimp [partner]; rcases ha with rfl | rfl
      · simp
      · simp [hsne.symm, Finset.pair_comm]
    let validF := ((cross5 S).erase s(a, b)).erase partner
    have hvf_card : validF.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpa_ne, hpa_in⟩),
        Finset.card_erase_of_mem he, hcard_c]
    have hEq_f : T4S.filter (fun U => U ⊆ (cross5 S).erase s(a, b))
        = validF.image (fun f => ((cross5 S).erase s(a, b)).erase f) := by
      ext U; simp only [Finset.mem_filter, Finset.mem_image, hT4_iff]
      constructor
      · rintro ⟨⟨hsub, hc4, hnbad⟩, hsub_e⟩
        have hd_c : (((cross5 S).erase s(a, b)) \ U).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hsub_e
          rw [Finset.card_erase_of_mem he, hcard_c, hc4] at this; omega
        obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hd_c
        have hf_in : f ∈ (cross5 S).erase s(a, b) := (Finset.mem_sdiff.mp (by rw [hf]; simp)).1
        have hf_ne_p : f ≠ partner := by
          rintro rfl
          have hbad_eq : cross5 S \ U = {s(s0, b), s(s1, b)} := by
            rw [← hpair_eq]; ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hxc, hxn⟩
              by_cases hxa : x = s(a, b)
              · exact Or.inl hxa
              · have : x ∈ ((cross5 S).erase s(a, b)) \ U :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxc⟩, hxn⟩
                rw [hf, Finset.mem_singleton] at this; exact Or.inr this
            · rintro (rfl | rfl)
              · exact ⟨he, fun h => (Finset.mem_erase.mp (hsub_e h)).1 rfl⟩
              · exact ⟨hpa_in, (Finset.mem_sdiff.mp (by rw [hf]; simp)).2⟩
          exact hnbad (Finset.mem_image.mpr ⟨b, hb, hbad_eq.symm⟩)
        refine ⟨f, Finset.mem_erase.mpr ⟨hf_ne_p, hf_in⟩, ?_⟩
        ext x; simp only [Finset.mem_erase]
        exact ⟨fun ⟨hxf, hxe, hxc⟩ => by_contra fun hn => hxf (Finset.mem_singleton.mp
          (hf ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxe, hxc⟩, hn⟩)),
          fun hx => ⟨fun hxf => (Finset.mem_sdiff.mp (by rw [hf, hxf]; simp)).2 hx,
            (Finset.mem_erase.mp (hsub_e hx)).1, (Finset.mem_erase.mp (hsub_e hx)).2⟩⟩
      · rintro ⟨f, hf, rfl⟩
        have hf_p := (Finset.mem_erase.mp hf).1
        have hf_e := (Finset.mem_erase.mp hf).2
        have hf_a := (Finset.mem_erase.mp hf_e).1
        have hf_c := (Finset.mem_erase.mp hf_e).2
        have hsub_e := Finset.erase_subset f ((cross5 S).erase s(a, b))
        have hc4 : (((cross5 S).erase s(a, b)).erase f).card = 4 := by
          rw [Finset.card_erase_of_mem hf_e, Finset.card_erase_of_mem he, hcard_c]
        have hnbad : cross5 S \ (((cross5 S).erase s(a, b)).erase f) ∉ badPairs := by
          intro hbad; obtain ⟨b', hb', hbeq⟩ := Finset.mem_image.mp hbad
          have ha_mem : s(a, b) ∈ ({s(s0, b'), s(s1, b')} : Finset (Sym2 (Fin 5))) := by
            rw [hbeq]; exact Finset.mem_sdiff.mpr ⟨he, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl⟩
          have hf_mem : f ∈ ({s(s0, b'), s(s1, b')} : Finset (Sym2 (Fin 5))) := by
            rw [hbeq]; exact Finset.mem_sdiff.mpr ⟨hf_c, fun h => (Finset.mem_erase.mp h).1 rfl⟩
          have hb_eq : b' = b := by
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at ha_mem
            rcases ha_mem with (⟨_, h⟩ | ⟨hs, _⟩) | (⟨_, h⟩ | ⟨hs, _⟩)
            · exact h.symm
            · exact absurd (hs ▸ ha) (Finset.mem_sdiff.mp hb').2
            · exact h.symm
            · exact absurd (hs ▸ ha) (Finset.mem_sdiff.mp hb').2
          subst hb_eq
          rw [← hpair_eq] at hf_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf_mem
          exact hf_mem.elim hf_a hf_p
        exact ⟨⟨hsub_e.trans (Finset.erase_subset _ _), hc4, hnbad⟩, hsub_e⟩
    rw [hEq_f, Finset.card_image_of_injOn, hvf_card]
    intro f1 h1 f2 h2 hEq
    have h1' := (Finset.mem_erase.mp h1).2
    have h2' := (Finset.mem_erase.mp h2).2
    by_contra hne'
    have hm : f1 ∈ ((cross5 S).erase s(a, b)).erase f2 := Finset.mem_erase.mpr ⟨hne', h1'⟩
    dsimp only at hEq; rw [← hEq] at hm; exact (Finset.mem_erase.mp hm).1 rfl
  have hG6_inc : ∀ T ∈ G6S, (T4S.filter (fun U => U ⊆ T)).card = 12 := by
    intro T hT; rw [hG6_eq, Finset.mem_singleton] at hT; subst hT
    have hEq : T4S.filter (fun U => U ⊆ cross5 S) = T4S :=
      Finset.filter_true_of_mem (fun U hU => (hT4_iff U).mp hU |>.1)
    rw [hEq, hT4_card]
  have hU_G5 : ∀ U ∈ T4S, (G5S.filter (fun T => U ⊆ T)).card = 2 := by
    intro U hU
    obtain ⟨hsub, hc4, _⟩ := (hT4_iff U).mp hU
    have hd_c : (cross5 S \ U).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hsub; rw [hcard_c, hc4] at this; omega
    have hEq : G5S.filter (fun T => U ⊆ T) = (cross5 S \ U).image (fun e => (cross5 S).erase e) := by
      ext T; rw [hG5_eq]; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hUsub⟩
        exact ⟨e, Finset.mem_sdiff.mpr ⟨he, fun h => (Finset.mem_erase.mp (hUsub h)).1 rfl⟩, rfl⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨⟨e, (Finset.mem_sdiff.mp he).1, rfl⟩,
          fun x hx => Finset.mem_erase.mpr ⟨fun hxe => (Finset.mem_sdiff.mp he).2 (hxe ▸ hx), hsub hx⟩⟩
    rw [hEq, Finset.card_image_of_injOn, hd_c]
    intro e1 h1 e2 h2 hEq'
    by_contra hne'
    have hm : e1 ∈ (cross5 S).erase e2 := Finset.mem_erase.mpr ⟨hne', (Finset.mem_sdiff.mp h1).1⟩
    dsimp only at hEq'; rw [← hEq'] at hm; exact (Finset.mem_erase.mp hm).1 rfl
  have hU_G6 : ∀ U ∈ T4S, (G6S.filter (fun T => U ⊆ T)).card = 1 := by
    intro U hU; rw [hG6_eq, Finset.filter_singleton, if_pos ((hT4_iff U).mp hU).1, Finset.card_singleton]
  exact ⟨hT4_card, hT4_trees, htrees_sub, hR4_cards, hG5_eq, hG6_eq, hG5_inc, hG6_inc, hU_G5, hU_G6⟩

private lemma rankSet5_4_disjoint_decomp :
    let stars := (Finset.univ : Finset (Fin 5)).image starEdges_5
    let R4 : Finset (Fin 5) → Finset (Finset (Sym2 (Fin 5))) :=
      fun S => (cross5 S).powerset.filter (fun (T : Finset (Sym2 (Fin 5))) =>
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
    let pairs := (Finset.univ : Finset (Fin 5)).powersetCard 2
    rankSet5 4 = stars ∪ pairs.biUnion R4 ∧
    Disjoint stars (pairs.biUnion R4) ∧
    (pairs : Set (Finset (Fin 5))).PairwiseDisjoint R4 := by
  intro stars R4 pairs
  have hstar_cross : ∀ v : Fin 5, starEdges_5 v = cross5 {v} := by
    intro v; ext e; simp only [starEdges_5, cross5, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hv⟩
      have hne := edge_ne_of_mem_allEdges_5 he
      rw [← sym2_out_eq e, Sym2.mem_iff] at hv
      exact ⟨he, hv.elim (fun h => Or.inl ⟨h.symm, fun h' => hne (h.symm.trans h'.symm)⟩)
        (fun h => Or.inr ⟨fun h' => hne (h'.trans h), h.symm⟩)⟩
    · rintro ⟨he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact ⟨he, by rw [← sym2_out_eq e, h1]; simp⟩
      · exact ⟨he, by rw [← sym2_out_eq e, h2]; simp⟩
  have hEq : rankSet5 4 = stars ∪ pairs.biUnion R4 := by
    ext T; constructor
    · intro hT
      obtain ⟨S, ⟨hSc, hTsub⟩, _⟩ := exists_unique_small_side_rank4 hT
      have hT' := Finset.mem_filter.mp hT
      rcases hSc with h1 | h2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
        rw [hstar_cross v] at *
        have h4 : 4 ≤ T.card := by
          obtain ⟨F, hF⟩ := spanningForests_nonempty (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
          have hFr : F.edgeSet.ncard = 4 := by
            rw [← graphRank_eq_edgeSet_ncard_of_acyclic (mem_spanningForests.mp hF).2.1,
              graphRank_eq_of_reachable_eq (IsSpanningForest.reachable_eq (mem_spanningForests.mp hF)), hT'.2.2]
          have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (mem_spanningForests.mp hF).1) (Set.toFinite _)
          rwa [hFr, edgeSet_fromEdgeSet_ncard_of_subset_allEdges (Finset.mem_powerset.mp hT'.1)] at hle
        exact (Finset.eq_of_subset_of_card_le hTsub (by rw [← hstar_cross v, card_starEdges_5]; omega)).symm
      · apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hT'.2.2⟩⟩
    · intro hU
      rcases Finset.mem_union.mp hU with hSt | hBi
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hSt
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          (starEdges_5_isAcyclic v).isBipartite, starEdges_5_rank v⟩
      · obtain ⟨S, hSp, hTR⟩ := Finset.mem_biUnion.mp hBi
        have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hTR).1
        have hr4 := (Finset.mem_filter.mp hTR).2
        have hB : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite := by
          refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ S then 0 else 1) ?_⟩
          intro a b hab
          have he : s(a, b) ∈ T := by rw [SimpleGraph.fromEdgeSet_adj] at hab; exact hab.1
          obtain ⟨_, x, hx, y, hy, hxy⟩ := mem_cross5_iff.mp (hTsub he)
          have hy' : y ∉ S := (Finset.mem_sdiff.mp hy).2
          rw [Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx, hy']
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hTsub.trans (Finset.filter_subset _ _)), hB, hr4⟩
  have hdisj : Disjoint stars (pairs.biUnion R4) := by
    refine Finset.disjoint_left.mpr fun T hSt hBi => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hSt
    obtain ⟨S, hSp, hTR⟩ := Finset.mem_biUnion.mp hBi
    have hS2 : S.card = 2 := (Finset.mem_powersetCard.mp hSp).2
    have hEq := unique_small_side_of_rank4 (starEdges_5_rank v) (S1 := {v}) (S2 := S)
      (by rw [Finset.card_singleton]; omega) (by omega)
      (by rw [← hstar_cross v]) (Finset.mem_powerset.mp (Finset.mem_filter.mp hTR).1)
    rw [← hEq, Finset.card_singleton] at hS2; omega
  have hpd : (pairs : Set (Finset (Fin 5))).PairwiseDisjoint R4 := by
    intro S1 h1 S2 h2 hne
    refine Finset.disjoint_left.mpr fun T hT1 hT2 => hne ?_
    exact unique_small_side_of_rank4 (Finset.mem_filter.mp hT1).2
      (by rw [(Finset.mem_powersetCard.mp h1).2]) (by rw [(Finset.mem_powersetCard.mp h2).2])
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1)
  exact ⟨hEq, hdisj, hpd⟩

/-- Regrouping identity at rank 4:
`∑ T ∈ rankSet5 4, (-1)^|T| * pbar μ R T = ∑ T ∈ trees_5, w4_5 T * pGraph μ R T`. -/
lemma rank4_pbar_eq_S4 {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (μ : γ → ℝ) (R : PairRelations 5 γ) :
    ∑ T ∈ rankSet5 4, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
    = ∑ T ∈ trees_5, w4_5 T *
      pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
  let stars := (Finset.univ : Finset (Fin 5)).image starEdges_5
  let R4 : Finset (Fin 5) → Finset (Finset (Sym2 (Fin 5))) :=
    fun S => (cross5 S).powerset.filter (fun (T : Finset (Sym2 (Fin 5))) =>
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
  let pairs := (Finset.univ : Finset (Fin 5)).powersetCard 2
  obtain ⟨hR4_eq, hdisj, hpd⟩ := rankSet5_4_disjoint_decomp
  have htree_decomp : trees_5 = stars ∪ pairs.biUnion (fun S => (R4 S).filter (fun T => T.card = 4)) := by
    ext T; constructor
    · intro hT
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      have hA := (Finset.mem_filter.mp hT).2
      have hmem4 : T ∈ rankSet5 4 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1,
        hA.isBipartite, by rw [graphRank_eq_edgeSet_ncard_of_acyclic hA,
          edgeSet_fromEdgeSet_ncard_of_subset_allEdges hP.1, hP.2]⟩
      rw [hR4_eq] at hmem4
      rcases Finset.mem_union.mp hmem4 with hSt | hBi
      · exact Finset.mem_union_left _ hSt
      · obtain ⟨S, hSp, hTR⟩ := Finset.mem_biUnion.mp hBi
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hSp,
          Finset.mem_filter.mpr ⟨hTR, hP.2⟩⟩)
    · intro hU
      rcases Finset.mem_union.mp hU with hSt | hBi
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hSt; exact starEdges_5_mem_trees_5 v
      · obtain ⟨S, hSp, hT4⟩ := Finset.mem_biUnion.mp hBi
        exact ((rank4_cross5_structure (Finset.mem_powersetCard.mp hSp).2).2.1 T hT4).1
  have htree_disj : Disjoint stars (pairs.biUnion (fun S => (R4 S).filter (fun T => T.card = 4))) :=
    hdisj.mono_right (Finset.biUnion_mono fun _ _ => Finset.filter_subset _ _)
  have htree_pd : (pairs : Set (Finset (Fin 5))).PairwiseDisjoint
      (fun S => (R4 S).filter (fun T => T.card = 4)) := fun S1 h1 S2 h2 hne =>
    (hpd h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  -- Rewrite LHS
  rw [hR4_eq, Finset.sum_union hdisj, Finset.sum_biUnion hpd]
  -- Rewrite RHS
  rw [htree_decomp, Finset.sum_union htree_disj, Finset.sum_biUnion htree_pd]
  have hstars_eq : ∑ T ∈ stars, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = ∑ T ∈ stars, w4_5 T * pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
    apply Finset.sum_congr rfl; intro T hT
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
    rw [pbar_of_acyclic R (starEdges_5_isAcyclic v), card_starEdges_5]
    have hst : isStar_5 (starEdges_5 v) := ⟨v, fun _ he => (Finset.mem_filter.mp he).2⟩
    simp [w4_5, hst]; norm_num
  have hpairs_eq : ∑ S ∈ pairs, ∑ T ∈ R4 S, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = ∑ S ∈ pairs, ∑ T ∈ (R4 S).filter (fun T => T.card = 4),
          w4_5 T * pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
    apply Finset.sum_congr rfl; intro S hSp
    have hS2 : S.card = 2 := (Finset.mem_powersetCard.mp hSp).2
    have hst := rank4_cross5_structure hS2
    set T4S := (R4 S).filter (fun T => T.card = 4)
    set G5S := (R4 S).filter (fun T => T.card = 5)
    set G6S := (R4 S).filter (fun T => T.card = 6)
    have hpart : R4 S = T4S ∪ G5S ∪ G6S := by
      ext T; simp only [T4S, G5S, G6S, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hT; rcases hst.2.2.2.1 T hT with h4 | h5 | h6
        · exact Or.inl (Or.inl ⟨hT, h4⟩)
        · exact Or.inl (Or.inr ⟨hT, h5⟩)
        · exact Or.inr ⟨hT, h6⟩
      · rintro ((⟨hT, _⟩ | ⟨hT, _⟩) | ⟨hT, _⟩) <;> exact hT
    have hd45 : Disjoint T4S G5S := Finset.disjoint_left.mpr fun _ h4 h5 => by
      have := (Finset.mem_filter.mp h4).2; have := (Finset.mem_filter.mp h5).2; omega
    have hd456 : Disjoint (T4S ∪ G5S) G6S := Finset.disjoint_left.mpr fun _ h45 h6 => by
      have h6' := (Finset.mem_filter.mp h6).2
      rcases Finset.mem_union.mp h45 with h4 | h5 <;>
        (have := (Finset.mem_filter.mp (by assumption)).2; omega)
    have hpbar_eq : ∀ T ∈ R4 S,
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = (1 / ((T4S.filter (fun U => U ⊆ T)).card : ℝ)) *
          ∑ U ∈ T4S.filter (fun U => U ⊆ T), pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) := by
      intro T hT
      have hTsub := (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1).trans (Finset.filter_subset _ _)
      have hr4 := (Finset.mem_filter.mp hT).2
      have hsf := spanningForests_eq_image_trees_5 hTsub hr4
      have hfilt : trees_5.filter (fun U => U ⊆ T) = T4S.filter (fun U => U ⊆ T) := by
        ext U; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hUt, hUs⟩ => ⟨hst.2.2.1 U hUt (hUs.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)), hUs⟩,
          fun ⟨hU4, hUs⟩ => ⟨(hst.2.1 U hU4).1, hUs⟩⟩
      have hinj : Set.InjOn (fun U : Finset (Sym2 (Fin 5)) => SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5))))
          (T4S.filter (fun U => U ⊆ T) : Set (Finset (Sym2 (Fin 5)))) :=
        fun U1 h1 U2 h2 hEq => fromEdgeSet_inj_on_allEdges_5
          ((Finset.mem_filter.mp h1).2.trans hTsub)
          ((Finset.mem_filter.mp h2).2.trans hTsub) hEq
      unfold pbar
      rw [hsf, hfilt, Finset.card_image_of_injOn hinj, Finset.sum_image hinj]
      ring
    change ∑ T ∈ R4 S, (-1 : ℝ) ^ T.card *
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = ∑ U ∈ T4S, w4_5 U * pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5))))
    rw [hpart, Finset.sum_union hd456, Finset.sum_union hd45]
    have hsum4 : ∑ T ∈ T4S, (-1 : ℝ) ^ T.card *
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = ∑ U ∈ T4S, pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) := by
      apply Finset.sum_congr rfl; intro T hT
      have hsub := (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).trans (Finset.filter_subset _ _)
      have hc4 := (Finset.mem_filter.mp hT).2
      rw [pbar_of_acyclic R (Finset.mem_filter.mp (hst.2.1 T hT).1).2, hc4]; norm_num
    have hsum5 : ∑ T ∈ G5S, (-1 : ℝ) ^ T.card *
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = -(1 / 2 : ℝ) * ∑ U ∈ T4S, pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) := by
      have hpt : ∀ T ∈ G5S, (-1 : ℝ) ^ T.card *
          pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
          = -(1 / 4 : ℝ) * ∑ U ∈ T4S, (if U ⊆ T then pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) else 0) := by
        intro T hT
        have hTR := (Finset.mem_filter.mp hT).1
        have hc5 := (Finset.mem_filter.mp hT).2
        rw [hpbar_eq T hTR, hst.2.2.2.2.2.2.1 T hT, hc5, ← Finset.sum_filter]; norm_num
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ U ∈ T4S,
          ∑ T ∈ G5S, (if U ⊆ T then pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) else 0)
          = 2 * pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) := by
        intro U hU
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hst.2.2.2.2.2.2.2.2.1 U hU]
        norm_num
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; ring
    have hsum6 : ∑ T ∈ G6S, (-1 : ℝ) ^ T.card *
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = (1 / 12 : ℝ) * ∑ U ∈ T4S, pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) := by
      have hpt : ∀ T ∈ G6S, (-1 : ℝ) ^ T.card *
          pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
          = (1 / 12 : ℝ) * ∑ U ∈ T4S, (if U ⊆ T then pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) else 0) := by
        intro T hT
        have hTR := (Finset.mem_filter.mp hT).1
        have hc6 := (Finset.mem_filter.mp hT).2
        rw [hpbar_eq T hTR, hst.2.2.2.2.2.2.2.1 T hT, hc6, ← Finset.sum_filter]; norm_num
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ U ∈ T4S,
          ∑ T ∈ G6S, (if U ⊆ T then pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) else 0)
          = pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) := by
        intro U hU
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hst.2.2.2.2.2.2.2.2.2 U hU]
        norm_num
      rw [Finset.sum_congr rfl hinner]
    rw [hsum4, hsum5, hsum6]
    have hrhs : ∑ U ∈ T4S, w4_5 U * pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5))))
        = (7 / 12 : ℝ) * ∑ U ∈ T4S, pGraph μ R (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro U hU
      have hns := (hst.2.1 U hU).2
      simp [w4_5, hns]
    rw [hrhs]; ring
  exact congrArg₂ (· + ·) hstars_eq hpairs_eq

/-- Total weight of `w4_5` on `trees_5`: `5 * 1 + 120 * (7/12) = 75`. -/
lemma sum_w4_5 : ∑ T ∈ trees_5, w4_5 T = 75 := by
  let stars := (Finset.univ : Finset (Fin 5)).image starEdges_5
  let R4 : Finset (Fin 5) → Finset (Finset (Sym2 (Fin 5))) :=
    fun S => (cross5 S).powerset.filter (fun (T : Finset (Sym2 (Fin 5))) =>
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
  let pairs := (Finset.univ : Finset (Fin 5)).powersetCard 2
  obtain ⟨hR4_eq, hdisj, hpd⟩ := rankSet5_4_disjoint_decomp
  have htree_decomp : trees_5 = stars ∪ pairs.biUnion (fun S => (R4 S).filter (fun T => T.card = 4)) := by
    ext T; constructor
    · intro hT
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      have hA := (Finset.mem_filter.mp hT).2
      have hmem4 : T ∈ rankSet5 4 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1,
        hA.isBipartite, by rw [graphRank_eq_edgeSet_ncard_of_acyclic hA,
          edgeSet_fromEdgeSet_ncard_of_subset_allEdges hP.1, hP.2]⟩
      rw [hR4_eq] at hmem4
      rcases Finset.mem_union.mp hmem4 with hSt | hBi
      · exact Finset.mem_union_left _ hSt
      · obtain ⟨S, hSp, hTR⟩ := Finset.mem_biUnion.mp hBi
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hSp, Finset.mem_filter.mpr ⟨hTR, hP.2⟩⟩)
    · intro hU
      rcases Finset.mem_union.mp hU with hSt | hBi
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hSt; exact starEdges_5_mem_trees_5 v
      · obtain ⟨S, hSp, hT4⟩ := Finset.mem_biUnion.mp hBi
        exact ((rank4_cross5_structure (Finset.mem_powersetCard.mp hSp).2).2.1 T hT4).1
  have htree_disj : Disjoint stars (pairs.biUnion (fun S => (R4 S).filter (fun T => T.card = 4))) :=
    hdisj.mono_right (Finset.biUnion_mono fun _ _ => Finset.filter_subset _ _)
  have htree_pd : (pairs : Set (Finset (Fin 5))).PairwiseDisjoint
      (fun S => (R4 S).filter (fun T => T.card = 4)) := fun S1 h1 S2 h2 hne =>
    (hpd h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [htree_decomp, Finset.sum_union htree_disj, Finset.sum_biUnion htree_pd]
  have hs_sum : ∑ T ∈ stars, w4_5 T = 5 := by
    rw [Finset.sum_image (fun u _ v _ h => starEdges_5_injective h)]
    have : ∀ v : Fin 5, w4_5 (starEdges_5 v) = 1 := fun v => by
      have hst : isStar_5 (starEdges_5 v) := ⟨v, fun _ he => (Finset.mem_filter.mp he).2⟩
      simp [w4_5, hst]
    simp [this]
  have hns_sum : ∑ S ∈ pairs, ∑ T ∈ (R4 S).filter (fun T => T.card = 4), w4_5 T = 70 := by
    have hpt : ∀ S ∈ pairs, ∑ T ∈ (R4 S).filter (fun T => T.card = 4), w4_5 T = 7 := by
      intro S hSp
      have hst := rank4_cross5_structure (Finset.mem_powersetCard.mp hSp).2
      have h1 : ∀ T ∈ (R4 S).filter (fun T => T.card = 4), w4_5 T = 7 / 12 := fun T hT => by
        simp [w4_5, (hst.2.1 T hT).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hst.1]; norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    norm_num [Nat.choose]
  linarith

/-- By `S_5` edge-transitivity, every edge has incident `w4_5`-weight `4 * 75 / 10 = 30`. -/
lemma edge_weight_w4_5 {e : Sym2 (Fin 5)} (he : e ∈ allEdges 5) :
    ∑ T ∈ trees_5.filter (fun T => e ∈ T), w4_5 T = 30 := by
  let wt (x : Sym2 (Fin 5)) : ℝ := ∑ T ∈ trees_5.filter (fun T => x ∈ T), w4_5 T
  have hcomp : ∀ (σ : Equiv.Perm (Fin 5)) (x : Sym2 (Fin 5)),
      Sym2.map σ (Sym2.map σ.symm x) = x := fun σ x => by
    induction x using Sym2.ind with | _ a b => simp
  have hcomp' : ∀ (σ : Equiv.Perm (Fin 5)) (x : Sym2 (Fin 5)),
      Sym2.map σ.symm (Sym2.map σ x) = x := fun σ x => by
    induction x using Sym2.ind with | _ a b => simp
  have hstar_perm : ∀ (σ : Equiv.Perm (Fin 5)) (T : Finset (Sym2 (Fin 5))),
      isStar_5 (T.image (Sym2.map σ)) ↔ isStar_5 T := by
    intro σ T; constructor
    · rintro ⟨v, hv⟩; refine ⟨σ.symm v, fun e he => ?_⟩
      have hm := hv (Sym2.map σ e) (Finset.mem_image_of_mem _ he)
      induction e using Sym2.ind with | _ a b =>
        change v ∈ s(σ a, σ b) at hm
        simp only [Sym2.mem_iff] at hm ⊢
        exact hm.elim (fun h => Or.inl ((Equiv.symm_apply_eq σ).mpr h))
          (fun h => Or.inr ((Equiv.symm_apply_eq σ).mpr h))
    · rintro ⟨v, hv⟩; refine ⟨σ v, fun e he => ?_⟩
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
      have hm := hv e0 he0
      induction e0 using Sym2.ind with | _ a b =>
        change σ v ∈ s(σ a, σ b)
        simp only [Sym2.mem_iff] at hm ⊢
        exact hm.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h]))
  have hwt_perm : ∀ (σ : Equiv.Perm (Fin 5)) (x : Sym2 (Fin 5)), wt (Sym2.map σ x) = wt x := by
    intro σ x; dsimp [wt]
    have hmap_tree : ∀ (τ : Equiv.Perm (Fin 5)) (T : Finset (Sym2 (Fin 5))),
        T ∈ trees_5 → T.image (Sym2.map τ) ∈ trees_5 := by
      intro τ T hT
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      have hA := (Finset.mem_filter.mp hT).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_allEdges_sym2_map_iff z τ).mpr (hP.1 hz)
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective τ.injective), hP.2]
      · rw [fromEdgeSet_image_perm T hP.1 τ]
        by_contra hna
        obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hna
        have hiso : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) ≃g
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).map τ :=
          ⟨τ, by
            intro a b; change (SimpleGraph.map τ.toEmbedding _).Adj _ _ ↔ _
            rw [SimpleGraph.map_adj]; constructor
            · rintro ⟨x, y, hxy, hx, hy⟩
              have := τ.injective hx; have := τ.injective hy; subst x; subst y; exact hxy
            · intro h; exact ⟨a, b, h, rfl, rfl⟩⟩
        exact hA (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)
    refine Finset.sum_bij (fun T _ => T.image (Sym2.map σ.symm)) ?_ ?_ ?_ ?_
    · intro T hT
      have hF := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hmap_tree σ.symm T hF.1,
        Finset.mem_image.mpr ⟨Sym2.map σ x, hF.2, hcomp' σ x⟩⟩
    · intro T1 _ T2 _ hEq
      have h1 : (T1.image (Sym2.map σ.symm)).image (Sym2.map σ) = T1 := by ext y; simp [hcomp, hcomp']
      have h2 : (T2.image (Sym2.map σ.symm)).image (Sym2.map σ) = T2 := by ext y; simp [hcomp, hcomp']
      rw [← h1, ← h2, hEq]
    · intro U hU
      have hF := Finset.mem_filter.mp hU
      exact ⟨U.image (Sym2.map σ), Finset.mem_filter.mpr ⟨hmap_tree σ U hF.1, Finset.mem_image_of_mem _ hF.2⟩,
        by ext y; simp [hcomp, hcomp']⟩
    · intro T _; unfold w4_5; simp [hstar_perm σ.symm T]
  have hsum : ∑ x ∈ allEdges 5, wt x = 4 * 75 := by
    dsimp [wt]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    have hpt : ∀ T ∈ trees_5, ∑ x ∈ allEdges 5, (if x ∈ T then w4_5 T else 0) = 4 * w4_5 T := by
      intro T hT; rw [← Finset.sum_filter]
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      have hEq : (allEdges 5).filter (fun x => x ∈ T) = T := by
        ext x; simp only [Finset.mem_filter]; exact ⟨And.right, fun hx => ⟨hP.1 hx, hx⟩⟩
      rw [hEq, Finset.sum_const, nsmul_eq_mul, hP.2]; norm_num
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, sum_w4_5]
  have hconst : ∑ x ∈ allEdges 5, wt x = 10 * wt e := by
    have hEq : ∀ x ∈ allEdges 5, wt x = wt e := fun x hx => by
      obtain ⟨σ, hσ⟩ := exists_perm_sym2_map_of_mem hx he
      simpa [hσ] using (hwt_perm σ x).symm
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul, card_allEdges_5]; norm_num
  linarith

/-- Regrouping identity at rank 3:
`∑ T ∈ rankSet5 3, (-1)^|T| * pbar μ R T = - ∑ T ∈ forests3_5, w3_5 T * pGraph μ R T`. -/
lemma rank3_pbar_eq_neg_S3 {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (μ : γ → ℝ) (R : PairRelations 5 γ) :
    ∑ T ∈ rankSet5 3, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
    = - ∑ T ∈ forests3_5, w3_5 T *
      pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
  have hsf_acyc : ∀ (G : SimpleGraph (Fin 5)), G.IsAcyclic → spanningForests G = {G} := by
    intro G hA; ext F; simp only [mem_spanningForests, Finset.mem_singleton]
    constructor
    · rintro ⟨hFG, _, hreach⟩
      have hrank : graphRank F = graphRank G :=
        graphRank_eq_of_reachable_eq (IsSpanningForest.reachable_eq ⟨hFG, hA.anti hFG, hreach⟩)
      have hFc := graphRank_eq_edgeSet_ncard_of_acyclic (hA.anti hFG)
      have hGc := graphRank_eq_edgeSet_ncard_of_acyclic hA
      have heq : F.edgeSet = G.edgeSet := by
        by_contra hne
        have := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeSet_mono hFG, hne⟩) (Set.toFinite _)
        omega
      rw [← SimpleGraph.fromEdgeSet_edgeSet F, ← SimpleGraph.fromEdgeSet_edgeSet G, heq]
    · rintro rfl; exact ⟨le_rfl, hA, fun _ _ h _ => h⟩
  rw [rankSet5_3_eq_union, Finset.sum_union disjoint_forests3_5_C4_5]
  have hFsum : ∑ T ∈ forests3_5, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = - ∑ T ∈ forests3_5, pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro T hT
    have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    rw [pbar_of_acyclic R (Finset.mem_filter.mp hT).2, hcard3]; norm_num
  have hCsum : ∑ T ∈ C4_5, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = (1 / 4 : ℝ) * ∑ T ∈ forests3_5,
          (((fourCycles 5).filter (fun C => T ⊆ fourEdgeFinset C)).card : ℝ) *
          pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
    unfold C4_5
    rw [Finset.sum_image fourEdgeFinset_injective_on_fourCycles]
    have hpt : ∀ C ∈ fourCycles 5,
        (-1 : ℝ) ^ (fourEdgeFinset C).card *
          pbar μ R (SimpleGraph.fromEdgeSet (fourEdgeFinset C : Set (Sym2 (Fin 5))))
        = (1 / 4 : ℝ) * ∑ T ∈ forests3_5.filter (fun T => T ⊆ fourEdgeFinset C),
            pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
      intro C hC
      have hCis := mem_fourCycles.mp hC
      unfold pbar
      rw [fromEdgeSet_fourEdgeFinset, fourEdgeFinset_card_of_isFourCycleGraph hCis,
        spanningForests_of_isFourCycleGraph hCis]
      have hinj_del : Set.InjOn (fun e : Sym2 (Fin 5) => C.deleteEdges {e})
          (fourEdgeFinset C : Set (Sym2 (Fin 5))) := by
        intro e1 he1 e2 he2 hEq; dsimp only at hEq; by_contra hne
        have h1 : e1 ∈ C.edgeSet := (Finset.mem_filter.mp he1).2
        have : e1 ∈ (C.deleteEdges {e2}).edgeSet := by
          rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨h1, by simpa using hne⟩
        rw [← hEq, SimpleGraph.edgeSet_deleteEdges] at this; exact this.2 (by simp)
      have hEdgeEq : (Finset.univ.filter (fun e : Sym2 (Fin 5) => e ∈ C.edgeSet)) = fourEdgeFinset C := rfl
      rw [hEdgeEq, Finset.card_image_of_injOn hinj_del,
        fourEdgeFinset_card_of_isFourCycleGraph hCis, Finset.sum_image hinj_del]
      have hmatch : ∑ e ∈ fourEdgeFinset C, pGraph μ R (C.deleteEdges {e})
          = ∑ T ∈ forests3_5.filter (fun T => T ⊆ fourEdgeFinset C),
              pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
        refine Finset.sum_bij (fun e _ => (fourEdgeFinset C).erase e) ?_ ?_ ?_ ?_
        · intro e he
          have hsf := delete_edge_isSpanningForest_of_isFourCycleGraph hCis (Finset.mem_filter.mp he).2
          have hEqD : SimpleGraph.fromEdgeSet (((fourEdgeFinset C).erase e : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))
              = C.deleteEdges {e} := by
            apply SimpleGraph.ext; funext a b; apply propext
            rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.deleteEdges_adj]
            simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_singleton_iff,
              fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
            exact ⟨fun ⟨⟨hne, h⟩, _⟩ => ⟨h, hne⟩, fun ⟨h, hne⟩ => ⟨⟨hne, h⟩, C.ne_of_adj h⟩⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨(Finset.erase_subset _ _).trans (fourEdgeFinset_subset_allEdges C), by
              rw [Finset.card_erase_of_mem he, fourEdgeFinset_card_of_isFourCycleGraph hCis]⟩,
            by rw [hEqD]; exact hsf.2.1⟩, Finset.erase_subset _ _⟩
        · intro e1 he1 e2 he2 hEq'; by_contra hne
          have : e1 ∈ (fourEdgeFinset C).erase e2 := Finset.mem_erase.mpr ⟨hne, he1⟩
          rw [← hEq'] at this; exact (Finset.mem_erase.mp this).1 rfl
        · intro T hT
          have hF := (Finset.mem_filter.mp hT).1; have hsub := (Finset.mem_filter.mp hT).2
          have hc3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).2
          have hdiff : (fourEdgeFinset C \ T).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card hsub
            rw [fourEdgeFinset_card_of_isFourCycleGraph hCis, hc3] at this; omega
          obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff
          have he_in : e ∈ fourEdgeFinset C := (Finset.mem_sdiff.mp (by rw [he]; simp)).1
          refine ⟨e, he_in, ?_⟩
          ext x; constructor
          · intro hx; have hxe := Finset.mem_erase.mp hx
            by_contra hxT
            exact hxe.1 (Finset.mem_singleton.mp (he ▸ Finset.mem_sdiff.mpr ⟨hxe.2, hxT⟩))
          · intro hx; exact Finset.mem_erase.mpr
              ⟨fun hxe => (Finset.mem_sdiff.mp (by rw [he, hxe]; simp)).2 hx, hsub hx⟩
        · intro e _; congr 1; apply SimpleGraph.ext; funext a b; apply propext
          rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.deleteEdges_adj]
          simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_singleton_iff,
            fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
          exact ⟨fun ⟨h, hne⟩ => ⟨⟨hne, h⟩, C.ne_of_adj h⟩, fun ⟨⟨hne, h⟩, _⟩ => ⟨h, hne⟩⟩
      rw [hmatch]; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    refine congrArg ((1 / 4 : ℝ) * ·) ?_
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hFsum, hCsum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro T _; unfold w3_5; ring

end K5Exact

/-- Single-edge sum `S` in five coordinates. -/
noncomputable def S_k5 {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations 5 γ) : ℝ :=
  ∑ e ∈ allEdges 5, pGraph μ R (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin 5))))

/-- Two-edge sum `I_2` in five coordinates. -/
noncomputable def I2_k5 {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations 5 γ) : ℝ :=
  ∑ T ∈ (allEdges 5).powersetCard 2, pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))

/-- Positive weighted rank-3 forest sum `S_3` in five coordinates (total weight `95`). -/
noncomputable def S3_k5 {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations 5 γ) : ℝ :=
  ∑ T ∈ K5Helpers.forests3_5, K5Helpers.w3_5 T *
    pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))

/-- Positive weighted rank-4 spanning-tree sum `S_4` in five coordinates
(weight `1` on stars, `7/12` on other trees; total weight `75`). -/
noncomputable def S4_k5 {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations 5 γ) : ℝ :=
  ∑ T ∈ K5Exact.trees_5, K5Exact.w4_5 T *
    pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))

/-- **Lemma `lem:k5-forests`** (Appendix A.2, exact positive forest representation in five
coordinates):
`L = 1 - S + I_2 - S_3 + S_4`, total weights `95` and `75`, and sharp moment bounds
`I_2 ≤ 45 h^2 + 9 h t + (9/4) V`,
`S_3 ≥ 95 h^3 + (57/2) h^2 t - 57 M V`,
`S_4 ≤ 75 h^4 + 30 h^3 t + 195 M^2 V`. -/
theorem lem_k5_forests {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 5 γ) {M h : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 < h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    forestFunctional μ R = 1 - S_k5 μ R + I2_k5 μ R - S3_k5 μ R + S4_k5 μ R ∧
    (∑ T ∈ K5Helpers.forests3_5, K5Helpers.w3_5 T = 95) ∧
    (∑ T ∈ K5Exact.trees_5, K5Exact.w4_5 T = 75) ∧
    I2_k5 μ R ≤ 45 * h ^ 2 + 9 * h * totalDelta μ R h + (9 / 4 : ℝ) * totalVe μ R h ∧
    95 * h ^ 3 + (57 / 2 : ℝ) * h ^ 2 * totalDelta μ R h - 57 * M * totalVe μ R h ≤ S3_k5 μ R ∧
    S4_k5 μ R ≤ 75 * h ^ 4 + 30 * h ^ 3 * totalDelta μ R h + 195 * M ^ 2 * totalVe μ R h := by
  have hsplit : ∀ (f : Finset (Sym2 (Fin 5)) → ℝ),
      (∑ T ∈ (allEdges 5).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite then f T else 0)
      = ∑ r ∈ Finset.range 5, ∑ T ∈ K5Helpers.rankSet5 r, f T := by
    intro f; rw [← Finset.sum_filter]
    have hbij : ∑ r ∈ Finset.range 5, ∑ T ∈ K5Helpers.rankSet5 r, f T
        = ∑ T ∈ (Finset.range 5).biUnion K5Helpers.rankSet5, f T := by
      rw [Finset.sum_biUnion]
      intro r1 _ r2 _ hne
      exact Finset.disjoint_left.mpr fun _ h1 h2 => hne
        ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hbij]; congr 1; ext T
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, K5Helpers.rankSet5]
    constructor
    · rintro ⟨hT, hB⟩
      have hlt : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) < 5 := by
        have := graphRank_le_pred_card (k := 5) (by omega)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))); omega
      exact ⟨_, hlt, hT, hB, rfl⟩
    · rintro ⟨_, _, hT, hB, _⟩; exact ⟨hT, hB⟩
  have hrank0_eq : K5Helpers.rankSet5 0 = {∅} := by
    ext T; simp only [K5Helpers.rankSet5, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hTsub, _, hr0⟩; by_contra hne
      obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hne_e := K5Helpers.edge_ne_of_mem_allEdges_5 (hTsub he)
      have hadj : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).Adj e.out.1 e.out.2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rwa [K5Exact.sym2_out_eq e], hne_e⟩
      set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
      haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
      rw [graphRank_eq_sum_component_sizes G] at hr0
      have h2 : 2 ≤ (G.connectedComponentMk e.out.1).supp.ncard := by
        have hsub2 : (({e.out.1, e.out.2} : Finset (Fin 5)) : Set (Fin 5)) ⊆ (G.connectedComponentMk e.out.1).supp := by
          intro x hx; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
        have hle := Set.ncard_le_ncard hsub2 (Set.toFinite _)
        rwa [Set.ncard_coe_finset, Finset.card_pair hne_e] at hle
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (G.connectedComponentMk e.out.1))
      omega
    · rintro rfl
      refine ⟨Finset.empty_subset _,
        ⟨SimpleGraph.Coloring.mk (fun _ : Fin 5 => (0 : Fin 2)) (fun {a b} h => by simp at h)⟩, ?_⟩
      have hA : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).IsAcyclic := by
        intro v c hc; have := hc.three_le_length
        have := c.adj_getVert_succ (i := 0) (by omega)
        simp [SimpleGraph.fromEdgeSet_adj] at this
      rw [graphRank_eq_edgeSet_ncard_of_acyclic hA]; simp
  have hrank1_eq : K5Helpers.rankSet5 1 = (allEdges 5).powersetCard 1 := by
    ext T; simp only [K5Helpers.rankSet5, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTsub, hB, hr1⟩
      have hA := isAcyclic_of_isBipartite_of_graphRank_le_two hB (by omega)
      exact ⟨hTsub, by rw [← edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub,
        ← graphRank_eq_edgeSet_ncard_of_acyclic hA, hr1]⟩
    · rintro ⟨hTsub, hcard1⟩
      have hA := isAcyclic_of_edgeSet_ncard_le_two (by
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard1]; omega)
      exact ⟨hTsub, hA.isBipartite, by rw [graphRank_eq_edgeSet_ncard_of_acyclic hA,
        edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard1]⟩
  have hrank2_eq : K5Helpers.rankSet5 2 = (allEdges 5).powersetCard 2 := by
    ext T; simp only [K5Helpers.rankSet5, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTsub, hB, hr2⟩
      have hA := isAcyclic_of_isBipartite_of_graphRank_eq_two hB hr2
      exact ⟨hTsub, by rw [← edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub,
        ← graphRank_eq_edgeSet_ncard_of_acyclic hA, hr2]⟩
    · rintro ⟨hTsub, hcard2⟩
      have hA := isAcyclic_of_edgeSet_ncard_le_two (by
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard2])
      exact ⟨hTsub, hA.isBipartite, by rw [graphRank_eq_edgeSet_ncard_of_acyclic hA,
        edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard2]⟩
  have hr0 : ∑ T ∈ K5Helpers.rankSet5 0, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 1 := by
    rw [hrank0_eq, Finset.sum_singleton]
    have hA : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).IsAcyclic := by
      intro v c hc; have := hc.three_le_length
      have := c.adj_getVert_succ (i := 0) (by omega)
      simp [SimpleGraph.fromEdgeSet_adj] at this
    rw [pbar_of_acyclic R hA, ← eventProb_BadAll_eq_pGraph (Finset.empty_subset _)]
    have hbad : eventProb μ (BadAll R ∅) = 1 := by
      unfold eventProb
      have htriv : ∀ w : Fin 5 → γ, BadAll R ∅ w := fun _ _ h => (Finset.notMem_empty _ h).elim
      simp_rw [if_pos (htriv _)]
      exact sum_wordWeight_eq_one hμ.2
    rw [hbad]; norm_num
  have hr1 : ∑ T ∈ K5Helpers.rankSet5 1, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = -S_k5 μ R := by
    rw [hrank1_eq, Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    unfold S_k5; rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro e he
    have hsub : ({e} : Finset (Sym2 (Fin 5))) ⊆ allEdges 5 := Finset.singleton_subset_iff.mpr he
    have hA := isAcyclic_of_edgeSet_ncard_le_two
      (by rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hsub]; simp)
    rw [pbar_of_acyclic R hA]; simp
  have hr2 : ∑ T ∈ K5Helpers.rankSet5 2, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = I2_k5 μ R := by
    rw [hrank2_eq]; unfold I2_k5
    apply Finset.sum_congr rfl; intro T hT
    have hP := Finset.mem_powersetCard.mp hT
    have hA := isAcyclic_of_edgeSet_ncard_le_two
      (by rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hP.1, hP.2])
    rw [pbar_of_acyclic R hA, hP.2]; norm_num
  have hr3 := K5Exact.rank3_pbar_eq_neg_S3 μ R
  have hr4 := K5Exact.rank4_pbar_eq_S4 μ R
  have hfunc : forestFunctional μ R = 1 - S_k5 μ R + I2_k5 μ R - S3_k5 μ R + S4_k5 μ R := by
    unfold forestFunctional; rw [hsplit]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hr0, hr1, hr2, hr3, hr4]; unfold S3_k5 S4_k5; ring
  have hI2 : I2_k5 μ R ≤ 45 * h ^ 2 + 9 * h * totalDelta μ R h + (9 / 4 : ℝ) * totalVe μ R h := by
    have h2 := I2_le_sharp (k := 5) (by omega) hμ R h
    have hc1 : (Nat.choose (Acoef 5) 2 : ℝ) = 45 := by norm_num [Acoef, Nat.choose]
    have hc2 : (Acoef 5 : ℝ) - 1 = 9 := by norm_num [Acoef]
    have hc3 : (((5 : ℕ) : ℝ) - 2) / 2 + (Nat.choose (5 - 2) 2 : ℝ) / 4 = 9 / 4 := by
      norm_num [Nat.choose]
    rw [hc1, hc2, hc3] at h2; exact h2
  have hS3 : 95 * h ^ 3 + (57 / 2 : ℝ) * h ^ 2 * totalDelta μ R h - 57 * M * totalVe μ R h ≤ S3_k5 μ R := by
    have h3 := (K5Helpers.rank3_main_and_err_5 hμ R hM0 hh0.le hh1 hhM hM).2
    rw [hr3] at h3; unfold S3_k5; linarith
  have hS4 : S4_k5 μ R ≤ 75 * h ^ 4 + 30 * h ^ 3 * totalDelta μ R h + 195 * M ^ 2 * totalVe μ R h := by
    have hcr4 : cr 4 = 13 / 2 := by unfold cr; norm_num
    have hpt : ∀ T ∈ K5Exact.trees_5,
        K5Exact.w4_5 T * pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        ≤ K5Exact.w4_5 T * (forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
            + (13 / 2 : ℝ) * M ^ 2 * ∑ e ∈ T, edgeVe μ R h e) := by
      intro T hT
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      have hA := (Finset.mem_filter.mp hT).2
      have hft := forest_taylor_general hμ R hM0 hh0.le hh1 hhM hM hA
      rw [K5Helpers.graphEdgeFinset_fromEdgeSet_5 hP.1, hP.2, if_pos (by omega : 2 ≤ 4), hcr4] at hft
      simp only [Nat.reduceSub] at hft
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hft).2]) (K5Exact.w4_5_nonneg T)
    have hmain : ∑ T ∈ K5Exact.trees_5,
        K5Exact.w4_5 T * forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = 75 * h ^ 4 + 30 * h ^ 3 * totalDelta μ R h := by
      have hp : ∀ T ∈ K5Exact.trees_5,
          K5Exact.w4_5 T * forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
          = K5Exact.w4_5 T * h ^ 4 + h ^ 3 * ∑ e ∈ allEdges 5,
              (if e ∈ T then K5Exact.w4_5 T * edgeDelta μ R h e else 0) := by
        intro T hT
        have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
        unfold forestTaylorMain
        rw [K5Helpers.graphEdgeFinset_fromEdgeSet_5 hP.1, hP.2]
        have hse : ∑ e ∈ allEdges 5, (if e ∈ T then K5Exact.w4_5 T * edgeDelta μ R h e else 0)
            = K5Exact.w4_5 T * ∑ e ∈ T, edgeDelta μ R h e := by
          rw [← Finset.sum_filter]
          have hEq : (allEdges 5).filter (fun e => e ∈ T) = T := by
            ext e; simp only [Finset.mem_filter]; exact ⟨And.right, fun he => ⟨hP.1 he, he⟩⟩
          rw [hEq, ← Finset.mul_sum]
        rw [hse]; norm_num; ring
      rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, ← Finset.sum_mul, K5Exact.sum_w4_5,
        ← Finset.mul_sum, Finset.sum_comm]
      have hlin : ∑ e ∈ allEdges 5, ∑ T ∈ K5Exact.trees_5,
            (if e ∈ T then K5Exact.w4_5 T * edgeDelta μ R h e else 0)
          = 30 * totalDelta μ R h := by
        unfold totalDelta; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e he
        rw [← Finset.sum_filter, ← Finset.sum_mul, K5Exact.edge_weight_w4_5 he]
      rw [hlin]; ring
    have herr : ∑ T ∈ K5Exact.trees_5,
        K5Exact.w4_5 T * ((13 / 2 : ℝ) * M ^ 2 * ∑ e ∈ T, edgeVe μ R h e)
        = 195 * M ^ 2 * totalVe μ R h := by
      have hp : ∀ T ∈ K5Exact.trees_5,
          K5Exact.w4_5 T * ((13 / 2 : ℝ) * M ^ 2 * ∑ e ∈ T, edgeVe μ R h e)
          = (13 / 2 : ℝ) * M ^ 2 * ∑ e ∈ allEdges 5,
              (if e ∈ T then K5Exact.w4_5 T * edgeVe μ R h e else 0) := by
        intro T hT
        have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
        have hse : ∑ e ∈ allEdges 5, (if e ∈ T then K5Exact.w4_5 T * edgeVe μ R h e else 0)
            = K5Exact.w4_5 T * ∑ e ∈ T, edgeVe μ R h e := by
          rw [← Finset.sum_filter]
          have hEq : (allEdges 5).filter (fun e => e ∈ T) = T := by
            ext e; simp only [Finset.mem_filter]; exact ⟨And.right, fun he => ⟨hP.1 he, he⟩⟩
          rw [hEq, ← Finset.mul_sum]
        rw [hse]; ring
      rw [Finset.sum_congr rfl hp, ← Finset.mul_sum, Finset.sum_comm]
      have hlin : ∑ e ∈ allEdges 5, ∑ T ∈ K5Exact.trees_5,
            (if e ∈ T then K5Exact.w4_5 T * edgeVe μ R h e else 0)
          = 30 * totalVe μ R h := by
        unfold totalVe; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e he
        rw [← Finset.sum_filter, ← Finset.sum_mul, K5Exact.edge_weight_w4_5 he]
      rw [hlin]; ring
    calc S4_k5 μ R
        ≤ ∑ T ∈ K5Exact.trees_5, K5Exact.w4_5 T *
            (forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
              + (13 / 2 : ℝ) * M ^ 2 * ∑ e ∈ T, edgeVe μ R h e) := Finset.sum_le_sum hpt
      _ = (∑ T ∈ K5Exact.trees_5, K5Exact.w4_5 T *
            forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))))
          + ∑ T ∈ K5Exact.trees_5, K5Exact.w4_5 T *
              ((13 / 2 : ℝ) * M ^ 2 * ∑ e ∈ T, edgeVe μ R h e) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro _ _; ring
      _ = 75 * h ^ 4 + 30 * h ^ 3 * totalDelta μ R h + 195 * M ^ 2 * totalVe μ R h := by
          rw [hmain, herr]
  exact ⟨hfunc, K5Helpers.sum_w3_5, K5Exact.sum_w4_5, hI2, hS3, hS4⟩

/-- The exact Appendix A.2 penalty factor `γ_5(q)`. -/
noncomputable def gamma5 (q : ℝ) : ℝ :=
  1 - 7209 / q - 18239943 / (2 * q ^ 2) - 1560000030 / q ^ 3

lemma gamma5_8400 : gamma5 8400 = 195639979 / 19756800000 := by
  unfold gamma5; norm_num

lemma gamma5_pos {q : ℝ} (hq : 8400 ≤ q) : 0 < gamma5 q := by
  have h84 : gamma5 8400 = 195639979 / 19756800000 := gamma5_8400
  have h1 : 7209 / q ≤ 7209 / 8400 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have h2 : 18239943 / (2 * q ^ 2) ≤ 18239943 / (2 * 8400 ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have h3 : 1560000030 / q ^ 3 ≤ 1560000030 / 8400 ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hmono : gamma5 8400 ≤ gamma5 q := by unfold gamma5; linarith
  linarith

/-- **Proposition `prop:k5-penalty`** (Appendix A.2, exact explicit five-coordinate excess
penalty): for `q ≥ 8400`, loopless `T_{q+1}`-free `R`, and `1/q ≤ M ≤ 50/q`,
`d ≤ B_5(q) - γ_5(q) t` with `γ_5(q) > 0`. -/
theorem prop_k5_penalty {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 5 γ) {q : ℕ} (hq : 8400 ≤ q)
    {M : ℝ} (hhM : (q : ℝ)⁻¹ ≤ M) (hM50 : M ≤ 50 * (q : ℝ)⁻¹)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloopless : AuxLoopless (by omega : 0 < 5) R)
    (hTFree : AuxTFree (by omega : 0 < 5) R (q + 1)) :
    eventProb μ (GoodWord R) ≤ Bk 5 q - gamma5 (q : ℝ) * totalDelta μ R (q : ℝ)⁻¹ ∧
    0 < gamma5 (q : ℝ) := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq84 : (8400 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hh84 : h ≤ 1 / 8400 := by
    dsimp [h]; rw [inv_le_comm₀ hqR (by norm_num : (0 : ℝ) < 1 / 8400)]; norm_num; linarith
  have hh1 : h ≤ 1 := by linarith
  have hM0 : 0 ≤ M := le_trans hh0.le hhM
  have hM168 : M ≤ 1 / 168 := by linarith
  have hcl := lem_k5_closure hμ hM0 hM
  have hc_tau : 0 ≤ 1 - (15 / 2 : ℝ) * M - (241 / 10 : ℝ) * M ^ 2 := by
    have hsq : M ^ 2 ≤ (1 / 168 : ℝ) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hM168 hM168 hM0 (by norm_num)
    linarith
  have hc_om : 0 ≤ 1 - 4 * M := by linarith
  have hle_L : eventProb μ (GoodWord R) ≤ forestFunctional μ R := by
    linarith [mul_nonneg hc_tau (tau_nonneg hμ.1 R), mul_nonneg hc_om (omega_nonneg hμ.1 R)]
  obtain ⟨hfunc, _, _, hI2, hS3, hS4⟩ := lem_k5_forests hμ R hM0 hh0 hh1 hhM hM
  have hS_eq : S_k5 μ R = 10 * h + totalDelta μ R h := by
    unfold S_k5 totalDelta
    have hpt : ∀ e ∈ allEdges 5,
        pGraph μ R (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin 5)))) = h + edgeDelta μ R h e := by
      intro e he
      have hsub : ({e} : Finset (Sym2 (Fin 5))) ⊆ allEdges 5 := Finset.singleton_subset_iff.mpr he
      have hEq_p := eventProb_BadAll_eq_pGraph (μ := μ) (R := R) hsub
      simp only [Finset.coe_singleton] at hEq_p
      rw [← hEq_p]
      have h1 : eventProb μ (BadAll R {e}) = eventProb μ (fun c => edgeBad R c e) := by
        unfold eventProb; apply Finset.sum_congr rfl; intro w _
        have hiff : BadAll R {e} w ↔ edgeBad R w e := by
          unfold BadAll; simp only [Finset.mem_singleton, forall_eq]
          exact K5Helpers.symBad_iff_edgeBad_5 R w he
        exact if_congr hiff rfl rfl
      rw [h1, eventProb_edgeBad_eq_h_add_edgeDelta R h he]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      K5Helpers.card_allEdges_5]; norm_num
  have hBk5 : Bk 5 q = 1 - 10 * h + 45 * h ^ 2 - 95 * h ^ 3 + 75 * h ^ 4 := by
    unfold Bk; exact bk_five_eq h (ne_of_gt hh0)
  have hvar := variance_bound (k := 5) (by omega) (by omega) hqpos hμ R hloopless hTFree hM0 rfl hM
  have hTeq : layerT (by omega : 0 < 5) μ R h = totalDelta μ R h :=
    layerT_eq_totalDelta (by omega : 0 < 5) μ R h
  have hVeq : layerV (by omega : 0 < 5) μ R h = totalVe μ R h :=
    layerV_eq_totalVe (by omega : 0 < 5) hμ R h
  have ht_nn : 0 ≤ totalDelta μ R h := by
    have ha0 := layerA0_nonneg (k := 5) (by omega) (by omega) hqpos hμ R hloopless hTFree hM0 hM rfl
    have hle := layerA0_le_two_mul_layerT (k := 5) (by omega) (by omega) hqpos hμ R hloopless hTFree rfl
    rw [hTeq] at hle; linarith
  have hV64 : totalVe μ R h ≤ 64 * M * totalDelta μ R h := by
    rw [hVeq, hTeq] at hvar; norm_num at hvar; exact hvar
  have hV3200 : totalVe μ R h ≤ 3200 * h * totalDelta μ R h :=
    hV64.trans (mul_le_mul_of_nonneg_right (by linarith) ht_nn)
  have hV_nn : 0 ≤ totalVe μ R h := Finset.sum_nonneg fun e _ => edgeVe_nonneg hμ R h e
  have hcoefV : (9 / 4 : ℝ) + 57 * M + 195 * M ^ 2
      ≤ (9 / 4 : ℝ) + 2850 * h + 487500 * h ^ 2 := by
    have hsq : M ^ 2 ≤ (50 * h) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hM50 hM50 hM0 (by linarith)
    linarith
  have hVterm : ((9 / 4 : ℝ) + 57 * M + 195 * M ^ 2) * totalVe μ R h
      ≤ (7200 * h + 9120000 * h ^ 2 + 1560000000 * h ^ 3) * totalDelta μ R h := by
    calc _ ≤ ((9 / 4 : ℝ) + 2850 * h + 487500 * h ^ 2) * totalVe μ R h :=
            mul_le_mul_of_nonneg_right hcoefV hV_nn
      _ ≤ ((9 / 4 : ℝ) + 2850 * h + 487500 * h ^ 2) * (3200 * h * totalDelta μ R h) :=
            mul_le_mul_of_nonneg_left hV3200 (by positivity)
      _ = (7200 * h + 9120000 * h ^ 2 + 1560000000 * h ^ 3) * totalDelta μ R h := by ring
  have hgam_eq : (-1 + 9 * h - (57 / 2 : ℝ) * h ^ 2 + 30 * h ^ 3)
      + (7200 * h + 9120000 * h ^ 2 + 1560000000 * h ^ 3) = -gamma5 (q : ℝ) := by
    unfold gamma5; dsimp [h]; field_simp [hqR.ne']; ring
  refine ⟨?_, gamma5_pos hq84⟩
  have h1 : eventProb μ (GoodWord R)
      ≤ Bk 5 q + (-1 + 9 * h - (57 / 2 : ℝ) * h ^ 2 + 30 * h ^ 3) * totalDelta μ R h
        + ((9 / 4 : ℝ) + 57 * M + 195 * M ^ 2) * totalVe μ R h := by
    linarith [hle_L, hfunc, hS_eq, hI2, hS3, hS4, hBk5]
  have h2 : eventProb μ (GoodWord R)
      ≤ Bk 5 q + ((-1 + 9 * h - (57 / 2 : ℝ) * h ^ 2 + 30 * h ^ 3)
        + (7200 * h + 9120000 * h ^ 2 + 1560000000 * h ^ 3)) * totalDelta μ R h := by
    linarith [h1, hVterm]
  rw [hgam_eq] at h2
  linarith [h2]

end UniformTuran
