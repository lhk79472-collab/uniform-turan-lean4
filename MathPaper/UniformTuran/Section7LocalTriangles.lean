import MathPaper.UniformTuran.Section7LocalTwoEdge
import MathPaper.UniformTuran.TriangleExtension
import MathPaper.UniformTuran.FourCycles
import MathPaper.UniformTuran.BipRankBound

/-!
# Step 4 of Lemma 8.1 (`lem:local`): Triangles and rank ≤ 3 classification

This file provides:
1. `fcond_rowGaugePairRelations_le`: conditional bad-edge bound `fcond ≤ (1 + √C) q⁻¹`.
2. `rowGaugeBadProb_constantRowLaw_eq_zero_of_contains_triangle`: every triangle-containing
   graph has zero bad probability on any constant-row law under `StandardTemplateChain`.
3. `sum_triangle_containing_rank_le_three_le_zero`: the alternating sum over all rank-≤-3
   triangle-containing subgraphs is `≤ 0` once `2^{|E|} · (1 + √C) q⁻¹ ≤ 1`.
4. `rank_le_three_triangleFree_not_acyclic_isFourCycle`: every non-acyclic triangle-free
   subgraph of rank `≤ 3` is a labelled four-cycle (with 4 edges and rank 3).
5. `sum_powerset_split_local`: disjoint partition of `(allEdges (m + 1)).powerset` into
   `∅`, single edges, 2-edge forests, `(rank ≥ 4) ∪ (3-edge forests)`, `Tri3`, and `fourCycles`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

/-- Conditional bad-edge probability bound for `rowGaugePairRelations P` under a
marginal deviation bound `coordinateMarginalDeviationSq μ s ≤ C / q⁴`. -/
lemma fcond_rowGaugePairRelations_le {m q : ℕ} (hq1 : 1 ≤ q)
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    ∀ (i j v : Fin (m + 1)), i < j → (v = i ∨ v = j) → ∀ a : Fin m → Fin q,
      μ a ≠ 0 →
      fcond μ (rowGaugePairRelations P) i j v a ≤ (1 + Real.sqrt C) * (q : ℝ)⁻¹ := by
  have hmarg : ∀ (s : Fin m) (b : Fin q),
      labelMarginal μ s b ≤ (1 + Real.sqrt C) * (q : ℝ)⁻¹ := by
    intro s b
    have habs := abs_labelMarginal_sub_uniform_le_of_dev hC0 hq1 hdev s b
    have hupper := (abs_le.mp habs).2
    have hinv_le : ((q : ℝ) ^ 2)⁻¹ ≤ (q : ℝ)⁻¹ := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hle : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      exact inv_anti₀ hqpos hle
    have hsqrt : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
    nlinarith
  intro i j v hij hv a ha
  unfold fcond condProb
  rw [if_neg ha]
  have hijne : i ≠ j := Fin.ne_of_lt hij
  have hijlt : i.val < j.val := hij
  let g : Equiv.Perm (Fin q) := (P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩
  rcases hv with hv | hv
  · rw [hv, condWeight_bad_left μ hμ.2 (rowGaugePairRelations P) hijne a]
    let b : Fin q := g (a ⟨j.val - 1, by omega⟩)
    have heq : (∑ y : Fin m → Fin q,
          μ y * (if (a, y) ∈ rowGaugePairRelations P i j then (0 : ℝ) else 1))
        = labelMarginal μ ⟨i.val, by omega⟩ b := by
      unfold labelMarginal
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ⟨i.val, by omega⟩ = b
      · have hnot : (a, y) ∉ rowGaugePairRelations P i j := by
          rw [mem_rowGaugePairRelations_iff P i j hijlt a y]
          simpa [g, b] using hy
        simp [hy, hnot]
      · have hmem : (a, y) ∈ rowGaugePairRelations P i j := by
          rw [mem_rowGaugePairRelations_iff P i j hijlt a y]
          simpa [g, b] using hy
        simp [hy, hmem]
    rw [heq]
    exact hmarg ⟨i.val, by omega⟩ b
  · rw [hv, condWeight_bad_right μ hμ.2 (rowGaugePairRelations P) hijne a]
    let b : Fin q := g⁻¹ (a ⟨i.val, by omega⟩)
    have heq : (∑ x : Fin m → Fin q,
          μ x * (if (x, a) ∈ rowGaugePairRelations P i j then (0 : ℝ) else 1))
        = labelMarginal μ ⟨j.val - 1, by omega⟩ b := by
      unfold labelMarginal
      apply Finset.sum_congr rfl
      intro x _
      have hiff : a ⟨i.val, by omega⟩ = g (x ⟨j.val - 1, by omega⟩)
          ↔ x ⟨j.val - 1, by omega⟩ = b := by
        constructor
        · intro h
          dsimp [b]
          rw [h]
          simp
        · intro h
          rw [h]
          simp [b]
      by_cases hx : x ⟨j.val - 1, by omega⟩ = b
      · have hnot : (x, a) ∉ rowGaugePairRelations P i j := by
          rw [mem_rowGaugePairRelations_iff P i j hijlt x a]
          push_neg
          exact hiff.mpr hx
        simp [hx, hnot]
      · have hmem : (x, a) ∈ rowGaugePairRelations P i j := by
          rw [mem_rowGaugePairRelations_iff P i j hijlt x a]
          intro h
          exact hx (hiff.mp h)
        simp [hx, hmem]
    rw [heq]
    exact hmarg ⟨j.val - 1, by omega⟩ b

/-- Any graph containing a triangle has zero bad probability on any constant-row law
under `StandardTemplateChain`. -/
lemma rowGaugeBadProb_constantRowLaw_eq_zero_of_contains_triangle {m q : ℕ}
    (hm : 0 < m) {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p (p⁻¹))
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    {w : Fin q → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : (∑ a : Fin q, w a) = 1)
    {H : SimpleGraph (Fin (m + 1))} (htri : ContainsTriangle H) :
    rowGaugeBadProb P (constantRowLaw (m := m) w) H = 0 := by
  obtain ⟨S, hcard, hle⟩ := htri
  let e : Fin 3 ↪o Fin (m + 1) := S.orderEmbOfFin hcard
  let i : Fin (m + 1) := e 0
  let j : Fin (m + 1) := e 1
  let k : Fin (m + 1) := e 2
  have hij : i.val < j.val := e.strictMono (by decide : (0 : Fin 3) < 1)
  have hjk : j.val < k.val := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hS : S = {i, j, k} := by
    ext x
    constructor
    · intro hx
      have hrange : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin S hcard]
        exact hx
      obtain ⟨t, rfl⟩ := hrange
      fin_cases t <;> simp [i, j, k]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.orderEmbOfFin_mem S hcard 0
      · exact Finset.orderEmbOfFin_mem S hcard 1
      · exact Finset.orderEmbOfFin_mem S hcard 2
  have hlaw := isLabelLaw_constantRowLaw (m := m) hw0 hw1
  apply le_antisymm
  · calc
      rowGaugeBadProb P (constantRowLaw (m := m) w) H
          ≤ rowGaugeBadProb P (constantRowLaw (m := m) w) (cliqueOn S) :=
            rowGaugeBadProb_anti P hlaw hle
      _ = rowGaugeBadProb P (constantRowLaw (m := m) w) (cliqueOn {i, j, k}) := by
            rw [hS]
      _ = 0 := rowGaugeBadProb_constantRowLaw_cliqueOn_three_eq_zero hm hgood hchain hij hjk w
  · exact rowGaugeBadProb_nonneg P hlaw H

/-- The edge finset of a subgraph `H` inside `allEdges (m + 1)`. -/
noncomputable def edgeFinsetOf {k : ℕ} (H : SimpleGraph (Fin k)) : Finset (Sym2 (Fin k)) :=
  (allEdges k).filter (fun e => e ∈ H.edgeSet)

lemma edgeFinsetOf_subset_allEdges {k : ℕ} (H : SimpleGraph (Fin k)) :
    edgeFinsetOf H ⊆ allEdges k :=
  Finset.filter_subset _ _

lemma coe_edgeFinsetOf {k : ℕ} (H : SimpleGraph (Fin k)) :
    ((edgeFinsetOf H : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k))) = H.edgeSet := by
  ext e
  simp only [edgeFinsetOf, Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
  intro he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
    simp [allEdges, hab.ne]

lemma fromEdgeSet_edgeFinsetOf {k : ℕ} (H : SimpleGraph (Fin k)) :
    SimpleGraph.fromEdgeSet ((edgeFinsetOf H : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))
      = H := by
  rw [coe_edgeFinsetOf]
  exact SimpleGraph.fromEdgeSet_edgeSet H

lemma edgeFinsetOf_fromEdgeSet {k : ℕ} {T : Finset (Sym2 (Fin k))}
    (hT : T ⊆ allEdges k) :
    edgeFinsetOf (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = T := by
  apply Finset.coe_injective
  rw [coe_edgeFinsetOf, edgeSet_fromEdgeSet_of_subset_allEdges hT]

lemma card_edgeFinsetOf {k : ℕ} (H : SimpleGraph (Fin k)) :
    (edgeFinsetOf H).card = H.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinsetOf]

lemma cliqueOn_three_card_edges {k : ℕ} {S : Finset (Fin k)} (hS : S.card = 3) :
    (edgeFinsetOf (cliqueOn S)).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  have heq : edgeFinsetOf (cliqueOn ({a, b, c} : Finset (Fin k))) = {s(a, b), s(a, c), s(b, c)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      have hx : s(x, y) ∈ edgeFinsetOf (cliqueOn ({a, b, c} : Finset (Fin k)))
          ↔ (cliqueOn ({a, b, c} : Finset (Fin k))).Adj x y := by
        rw [← Finset.mem_coe, coe_edgeFinsetOf, SimpleGraph.mem_edgeSet]
      rw [hx, cliqueOn_adj]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk]
      constructor
      · rintro ⟨hxy, hxS, hyS⟩
        rcases hxS with rfl | rfl | rfl <;> rcases hyS with rfl | rfl | rfl
        all_goals try exact absurd rfl hxy
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
        · exact ⟨hab, Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨hab.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
        · exact ⟨hac, Or.inl rfl, Or.inr (Or.inr rfl)⟩
        · exact ⟨hac.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩
        · exact ⟨hbc, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · exact ⟨hbc.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  rw [heq]
  have h1 : s(a, b) ≠ s(a, c) := by
    intro h
    rw [Sym2.eq, Sym2.rel_iff'] at h
    rcases h with h | h
    · exact hbc (by simpa using congrArg Prod.snd h)
    · exact hac (by simpa using congrArg Prod.fst h)
  have h2 : s(a, b) ≠ s(b, c) := by
    intro h
    rw [Sym2.eq, Sym2.rel_iff'] at h
    rcases h with h | h
    · exact hab (by simpa using congrArg Prod.fst h)
    · exact hac (by simpa using congrArg Prod.fst h)
  have h3 : s(a, c) ≠ s(b, c) := by
    intro h
    rw [Sym2.eq, Sym2.rel_iff'] at h
    rcases h with h | h
    · exact hab (by simpa using congrArg Prod.fst h)
    · exact hbc (by simpa using (congrArg Prod.snd h).symm)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h3]
  · simp [h1, h2]

lemma edgeFinsetOf_cliqueOn_injOn {k : ℕ} :
    Set.InjOn (fun S : Finset (Fin k) => edgeFinsetOf (cliqueOn S)) (triangles k : Set (Finset (Fin k))) := by
  intro S1 hS1 S2 hS2 h
  have hc1 : S1.card = 3 := mem_triangles.mp hS1
  have hc2 : S2.card = 3 := mem_triangles.mp hS2
  have hG : cliqueOn S1 = cliqueOn S2 := by
    dsimp only at h
    rw [← fromEdgeSet_edgeFinsetOf (cliqueOn S1), ← fromEdgeSet_edgeFinsetOf (cliqueOn S2), h]
  have hmem : ∀ (S : Finset (Fin k)), S.card = 3 → ∀ x : Fin k, x ∈ S ↔ ∃ y, (cliqueOn S).Adj x y := by
    intro S hS x
    constructor
    · intro hx
      have hne : (S.erase x).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem hx, hS]
        omega
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, (Finset.mem_erase.mp hy).1.symm, hx, (Finset.mem_erase.mp hy).2⟩
    · rintro ⟨y, _, hx, _⟩
      exact hx
  ext x
  rw [hmem S1 hc1 x, hmem S2 hc2 x, hG]

/-- The family of edge sets of rank-≤-3 triangle-containing subgraphs of `K_{m+1}`. -/
noncomputable def Tri3 (m : ℕ) : Finset (Finset (Sym2 (Fin (m + 1)))) :=
  (allEdges (m + 1)).powerset.filter (fun T =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) ≤ 3 ∧
    ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))

/-- The alternating sum over all rank-≤-3 triangle-containing subgraphs is `≤ 0`
once `2^{|E|} · (1 + √C) q⁻¹ ≤ 1`. -/
theorem sum_triangle_containing_rank_le_three_le_zero {m q : ℕ}
    (hm : 0 < m) (hq1 : 1 ≤ q)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p (p⁻¹))
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {w : Fin q → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : (∑ a : Fin q, w a) = 1)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (hsmall : (2 : ℝ) ^ (allEdges (m + 1)).card * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ≤ 1) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    (∑ T ∈ Tri3 m,
      (-1 : ℝ) ^ T.card *
        (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) w) (H T)))
      ≤ 0 := by
  intro H
  haveI : Nonempty (Fin m → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  let R : PairRelations (m + 1) (Fin m → Fin q) := rowGaugePairRelations P
  let M : ℝ := (1 + Real.sqrt C) * (q : ℝ)⁻¹
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hprob : IsProbability μ := ⟨hμ.1, hμ.2⟩
  have hM : ∀ (i j v : Fin (m + 1)), i < j → (v = i ∨ v = j) → ∀ a : Fin m → Fin q,
      μ a ≠ 0 → fcond μ R i j v a ≤ M :=
    fcond_rowGaugePairRelations_le hq1 P hμ hC0 hdev
  have hrew : (∑ T ∈ Tri3 m,
        (-1 : ℝ) ^ T.card *
          (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) w) (H T)))
      = ∑ T ∈ Tri3 m, (-1 : ℝ) ^ T.card * pGraph μ R (H T) := by
    apply Finset.sum_congr rfl
    intro T hT
    have htri := (Finset.mem_filter.mp hT).2.2
    rw [rowGaugeBadProb_constantRowLaw_eq_zero_of_contains_triangle hm hgood hchain hw0 hw1 htri,
      sub_zero, rowGaugeBadProb_eq_pGraph]
  rw [hrew, ← Finset.sum_filter_add_sum_filter_not (Tri3 m) (fun T => Even T.card)]
  let Tri3Even := (Tri3 m).filter (fun T => Even T.card)
  let Tri3Odd := (Tri3 m).filter (fun T => ¬ Even T.card)
  -- Odd part ≤ - tau μ R
  have hodd_le : (∑ T ∈ Tri3Odd, (-1 : ℝ) ^ T.card * pGraph μ R (H T)) ≤ - tau μ R := by
    let img := (triangles (m + 1)).image (fun S => edgeFinsetOf (cliqueOn S))
    have hsub : img ⊆ Tri3Odd := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
      have hScard : S.card = 3 := mem_triangles.mp hS
      have hTcard : (edgeFinsetOf (cliqueOn S)).card = 3 := cliqueOn_three_card_edges hScard
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact Finset.mem_powerset.mpr (edgeFinsetOf_subset_allEdges (cliqueOn S))
      · change graphRank (SimpleGraph.fromEdgeSet _) ≤ 3
        rw [fromEdgeSet_edgeFinsetOf]
        exact le_trans (graphRank_le_edgeSet_ncard _) (by rw [← card_edgeFinsetOf, hTcard])
      · change ContainsTriangle (SimpleGraph.fromEdgeSet _)
        rw [fromEdgeSet_edgeFinsetOf]
        exact ⟨S, hScard, le_rfl⟩
      · rw [hTcard]; decide
    have hnonpos : ∀ T ∈ Tri3Odd, (-1 : ℝ) ^ T.card * pGraph μ R (H T) ≤ 0 := by
      intro T hT
      have hodd : Odd T.card := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hT).2
      rw [hodd.neg_one_pow]
      have hp0 := pGraph_nonneg hμ.1 R (H T)
      linarith
    have hsum_img : (∑ T ∈ img, (-1 : ℝ) ^ T.card * pGraph μ R (H T)) = - tau μ R := by
      rw [Finset.sum_image edgeFinsetOf_cliqueOn_injOn]
      unfold tau
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S hS
      have hScard : S.card = 3 := mem_triangles.mp hS
      have hTcard : (edgeFinsetOf (cliqueOn S)).card = 3 := cliqueOn_three_card_edges hScard
      have hpow : (-1 : ℝ) ^ (edgeFinsetOf (cliqueOn S)).card = -1 := by
        rw [hTcard]; norm_num
      rw [hpow]
      change -1 * pGraph μ R (SimpleGraph.fromEdgeSet _) = - pGraph μ R (cliqueOn S)
      rw [fromEdgeSet_edgeFinsetOf]
      ring
    rw [← hsum_img]
    have hsplit := Finset.sum_sdiff hsub (f := fun T => (-1 : ℝ) ^ T.card * pGraph μ R (H T))
    have hsdiff : (∑ T ∈ Tri3Odd \ img, (-1 : ℝ) ^ T.card * pGraph μ R (H T)) ≤ 0 :=
      Finset.sum_nonpos (fun T hT => hnonpos T (Finset.mem_sdiff.mp hT).1)
    linarith
  -- Even part ≤ 2^{|E|} * M * tau μ R
  have heven_le : (∑ T ∈ Tri3Even, (-1 : ℝ) ^ T.card * pGraph μ R (H T))
      ≤ (2 : ℝ) ^ (allEdges (m + 1)).card * M * tau μ R := by
    have hterm : ∀ T ∈ Tri3Even, (-1 : ℝ) ^ T.card * pGraph μ R (H T) ≤ M * tau μ R := by
      intro T hT
      have hTtri3 := (Finset.mem_filter.mp hT).1
      have heven : Even T.card := (Finset.mem_filter.mp hT).2
      have hTsub : T ⊆ allEdges (m + 1) := Finset.mem_powerset.mp (Finset.mem_filter.mp hTtri3).1
      have hrle3 : graphRank (H T) ≤ 3 := (Finset.mem_filter.mp hTtri3).2.1
      have htri : ContainsTriangle (H T) := (Finset.mem_filter.mp hTtri3).2.2
      rw [heven.neg_one_pow, one_mul]
      have hevE : Even (H T).edgeSet.ncard := by
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]; exact heven
      have hrge3 : 3 ≤ graphRank (H T) :=
        three_le_graphRank_of_containsTriangle_even_card htri hevE
      have hr3 : graphRank (H T) = 3 := le_antisymm hrle3 hrge3
      obtain ⟨S, hScard, hSle⟩ := htri
      have hbound := pGraph_le_tau_of_contains_triangle hprob hScard
        (fun i j hi hj hij => hSle (by simp [cliqueOn_adj, hij, hi, hj])) hM0 hM
      rw [hr3, hScard] at hbound
      simpa using hbound
    have hcard : (Tri3Even.card : ℝ) ≤ (2 : ℝ) ^ (allEdges (m + 1)).card := by
      have hsub : Tri3Even ⊆ (allEdges (m + 1)).powerset :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_powerset] at hc
      exact_mod_cast hc
    calc
      (∑ T ∈ Tri3Even, (-1 : ℝ) ^ T.card * pGraph μ R (H T))
          ≤ ∑ _T ∈ Tri3Even, (M * tau μ R) := Finset.sum_le_sum hterm
      _ = (Tri3Even.card : ℝ) * (M * tau μ R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (allEdges (m + 1)).card * (M * tau μ R) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg hM0 (tau_nonneg hμ.1 R))
      _ = (2 : ℝ) ^ (allEdges (m + 1)).card * M * tau μ R := by ring
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  nlinarith

/-- Every labelled four-cycle graph has rank 3. -/
lemma IsFourCycleGraph.graphRank_eq_three {k : ℕ} {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) : graphRank H = 3 := by
  obtain ⟨e, he, hiff, hsurj⟩ := hH
  haveI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let c0 : H.ConnectedComponent := H.connectedComponentMk (e 0)
  have hreach_e : ∀ i : Fin 4, H.Reachable (e 0) (e i) := by
    have h01 : H.Adj (e 0) (e 1) := (hiff 0 1).mpr (by simp [cycle4Adj])
    have h12 : H.Adj (e 1) (e 2) := (hiff 1 2).mpr (by simp [cycle4Adj])
    have h23 : H.Adj (e 2) (e 3) := (hiff 2 3).mpr (by simp [cycle4Adj])
    intro i
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  have hc0_supp : c0.supp = (Finset.univ.image e : Set (Fin k)) := by
    ext x
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hx
      have hrx : H.Reachable (e 0) x := (SimpleGraph.ConnectedComponent.exact hx).symm
      by_cases hxe : x = e 0
      · exact ⟨0, Finset.mem_univ _, hxe.symm⟩
      · cases hwalk : hrx.some with
        | nil => exact absurd rfl hxe
        | cons h1 w =>
            obtain ⟨i, _, hi, _⟩ := hsurj _ _ h1
            have : H.Reachable x (e 0) := hrx.symm
            -- take the last edge ending at x
            have hrev : ∃ y, H.Adj x y := by
              have hnon : hrx.some.length ≠ 0 := by
                intro h0
                exact hxe (by
                  have := SimpleGraph.Walk.eq_of_length_eq_zero h0
                  exact this.symm)
              have hadj := hrx.some.adj_getVert_succ (i := hrx.some.length - 1) (by omega)
              refine ⟨hrx.some.getVert (hrx.some.length - 1), ?_⟩
              have hlast : hrx.some.getVert (hrx.some.length - 1 + 1) = x := by
                rw [Nat.sub_add_cancel (by omega), SimpleGraph.Walk.getVert_length]
              rw [hlast] at hadj
              exact hadj.symm
            obtain ⟨y, hxy⟩ := hrev
            obtain ⟨a, _, ha, _⟩ := hsurj x y hxy
            exact ⟨a, Finset.mem_univ _, ha.symm⟩
    · rintro ⟨i, _, rfl⟩
      exact (SimpleGraph.ConnectedComponent.sound (hreach_e i)).symm
  have hc0_card : c0.supp.ncard = 4 := by
    rw [hc0_supp, Set.ncard_coe_finset, Finset.card_image_of_injective _ he]
    simp
  have hother : ∀ c : H.ConnectedComponent, c ≠ c0 → c.supp.ncard = 1 := by
    intro c hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxe : ∀ i : Fin 4, x ≠ e i := by
      intro i hxi
      apply hc
      have hx0 : H.connectedComponentMk x = c :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
      rw [← hx0, hxi]
      exact (SimpleGraph.ConnectedComponent.sound (hreach_e i)).symm
    have hsupp : c.supp = {x} := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_singleton_iff]
        have hx' : H.connectedComponentMk x = c :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
        have hy' : H.connectedComponentMk y = c :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff c y).mp hy
        have hxy : H.Reachable x y :=
          SimpleGraph.ConnectedComponent.exact (hx'.trans hy'.symm)
        cases hw : hxy.some with
        | nil => rfl
        | cons hadj _ =>
            obtain ⟨i, _, hi, _⟩ := hsurj _ _ hadj
            exact absurd hi (hxe i)
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hx
    rw [hsupp, Set.ncard_singleton]
  rw [graphRank_eq_sum_component_sizes H]
  rw [← Finset.add_sum_erase Finset.univ (fun c : H.ConnectedComponent => c.supp.ncard - 1)
    (Finset.mem_univ c0)]
  have hrest : (∑ c ∈ Finset.univ.erase c0, (c.supp.ncard - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [hother c (Finset.mem_erase.mp hc).1]
    rfl
  rw [hrest, add_zero, hc0_card]

/-- Every non-acyclic triangle-free subgraph of rank `≤ 3` is a labelled four-cycle
with exactly 4 edges and rank 3. -/
theorem rank_le_three_triangleFree_not_acyclic_isFourCycle {k : ℕ}
    {T : Finset (Sym2 (Fin k))} (hT : T ⊆ allEdges k)
    (hrank : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) ≤ 3)
    (hNA : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsAcyclic)
    (htri : ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))) :
    IsFourCycleGraph (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) ∧
      T.card = 4 ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = 3 := by
  let H : SimpleGraph (Fin k) := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  have hrank' : graphRank H ≤ 3 := hrank
  have hB : H.IsBipartite := by
    by_contra hNB
    have h4 := four_le_graphRank_of_not_bipartite_not_containsTriangle hNB htri
    omega
  obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hNA
  have hL3 : 3 ≤ c.length := hc.isCircuit.three_le_length
  have hLne3 : c.length ≠ 3 := by
    intro h3
    exact htri (containsTriangle_of_odd_closed_walk_length_three (G := H) (v := v) (w := c) h3)
  have hlow : c.length - 1 ≤ graphRank H := length_sub_one_le_graphRank_of_isCycle hc
  have hlen4 : c.length = 4 := by omega
  have hrank3 : graphRank H = 3 := by omega
  have hedge4 : H.edgeSet.ncard = 4 :=
    edgeSet_ncard_eq_four_of_isBipartite_of_isCycle_length_four hB hc hlen4 hrank3
  have hTcard : T.card = 4 := by
    have hE : H.edgeSet.ncard = T.card := edgeSet_fromEdgeSet_ncard_of_subset_allEdges hT
    omega
  let e : Fin 4 → Fin k := fun i => c.getVert (i.val + 1)
  have hinj : Function.Injective e := by
    intro i j hij
    have hi : i.val + 1 ∈ Set.Ioc 0 c.length := by
      rw [hlen4]; exact ⟨Nat.succ_pos _, by have := i.isLt; omega⟩
    have hj : j.val + 1 ∈ Set.Ioc 0 c.length := by
      rw [hlen4]; exact ⟨Nat.succ_pos _, by have := j.isLt; omega⟩
    have hget := hc.getVert_injOn hi hj hij
    apply Fin.ext; omega
  let f : Fin 4 ↪ Fin k := ⟨e, hinj⟩
  have hle : cycle4Graph.map f ≤ H := by
    have h01 : H.Adj (e 0) (e 1) := c.adj_getVert_succ (i := 1) (by omega)
    have h12 : H.Adj (e 1) (e 2) := c.adj_getVert_succ (i := 2) (by omega)
    have h23 : H.Adj (e 2) (e 3) := c.adj_getVert_succ (i := 3) (by omega)
    have h30 : H.Adj (e 3) (e 0) := by
      have h0 : H.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (i := 0) (by omega)
      have hv4 : e 3 = v := by
        change c.getVert 4 = v
        rw [show (4 : ℕ) = c.length by omega]
        exact c.getVert_length
      have hv0 : c.getVert 0 = v := c.getVert_zero
      rw [hv4]
      rw [hv0] at h0
      exact h0
    intro a b hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨i, j, hij, ha, hb⟩ := hab
    subst ha; subst hb
    fin_cases i <;> fin_cases j <;> simp [cycle4Graph, cycle4Adj] at hij
    · exact h01
    · exact h30.symm
    · exact h01.symm
    · exact h12
    · exact h12.symm
    · exact h23
    · exact h30
    · exact h23.symm
  have hsub : (cycle4Graph.map f).edgeSet ⊆ H.edgeSet := SimpleGraph.edgeSet_mono hle
  have hcard_map : (cycle4Graph.map f).edgeSet.ncard = 4 := by
    rw [SimpleGraph.edgeSet_map f cycle4Graph]
    have hsym : Function.Injective (⇑f.sym2Map) := fun x y h => Sym2.map.injective hinj h
    rw [Set.ncard_image_of_injective _ hsym]
    exact cycle4Graph_edgeSet_ncard
  have hedge_eq : (cycle4Graph.map f).edgeSet = H.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hHeq : H = cycle4Graph.map f := by
    rw [← SimpleGraph.fromEdgeSet_edgeSet H, ← hedge_eq, SimpleGraph.fromEdgeSet_edgeSet]
  have h4c : IsFourCycleGraph H := by
    refine ⟨e, hinj, ?_, ?_⟩
    · intro i j
      rw [hHeq, SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        have hia := hinj ha.symm
        have hjb := hinj hb.symm
        subst hia; subst hjb
        exact hab
      · intro hij
        exact ⟨i, j, hij, rfl, rfl⟩
    · intro a b hab
      rw [hHeq, SimpleGraph.map_adj] at hab
      obtain ⟨i, j, _, ha, hb⟩ := hab
      exact ⟨i, j, ha.symm, hb.symm⟩
  exact ⟨h4c, hTcard, hrank3⟩

/-- The finite set of edge sets of labelled four-cycles in `K_{m+1}`. -/
noncomputable def fourCycleEdgeFinsets (m : ℕ) : Finset (Finset (Sym2 (Fin (m + 1)))) :=
  (allEdges (m + 1)).powerset.filter (fun T =>
    IsFourCycleGraph (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))

lemma sum_fourCycleEdgeFinsets_eq_sum_fourCycles (m : ℕ)
    (g : SimpleGraph (Fin (m + 1)) → ℝ) :
    (∑ T ∈ fourCycleEdgeFinsets m,
        g (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))
      = ∑ C ∈ fourCycles (m + 1), g C := by
  refine Finset.sum_bij (fun (T : Finset (Sym2 (Fin (m + 1)))) _ =>
      SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_fourCycles.mpr (Finset.mem_filter.mp hT).2
  · intro T1 hT1 T2 hT2 heq
    have h1 : T1 ⊆ allEdges (m + 1) := Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1
    have h2 : T2 ⊆ allEdges (m + 1) := Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1
    rw [← edgeFinsetOf_fromEdgeSet h1, ← edgeFinsetOf_fromEdgeSet h2, heq]
  · intro C hC
    refine ⟨edgeFinsetOf C, ?_, fromEdgeSet_edgeFinsetOf C⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (edgeFinsetOf_subset_allEdges C), ?_⟩
    rw [fromEdgeSet_edgeFinsetOf]
    exact mem_fourCycles.mp hC
  · intro _ _; rfl

/-- Disjoint partition of `(allEdges (m + 1)).powerset` into the six families used
in Lemma 8.1 (`lem:local`). -/
theorem sum_powerset_split_local (m : ℕ)
    (f : Finset (Sym2 (Fin (m + 1))) → ℝ) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    let P0 := (allEdges (m + 1)).powerset.filter (fun T => T.card = 0)
    let P1 := (allEdges (m + 1)).powerset.filter (fun T => T.card = 1)
    let P2 := (allEdges (m + 1)).powerset.filter (fun T => T.card = 2)
    let PR := (allEdges (m + 1)).powerset.filter (fun T =>
      4 ≤ graphRank (H T) ∨ (T.card = 3 ∧ (H T).IsAcyclic))
    let PT := Tri3 m
    let PC := fourCycleEdgeFinsets m
    (∑ T ∈ (allEdges (m + 1)).powerset, f T)
      = (∑ T ∈ P0, f T) + (∑ T ∈ P1, f T) + (∑ T ∈ P2, f T)
        + (∑ T ∈ PR, f T) + (∑ T ∈ PT, f T) + (∑ T ∈ PC, f T) := by
  intro H P0 P1 P2 PR PT PC
  have hle2_rank : ∀ T ∈ (allEdges (m + 1)).powerset, T.card ≤ 2 →
      graphRank (H T) ≤ 2 ∧ (H T).IsAcyclic ∧ ¬ ContainsTriangle (H T) ∧ ¬ IsFourCycleGraph (H T) := by
    intro T hT hcard
    have hTsub := Finset.mem_powerset.mp hT
    have hecard : (H T).edgeSet.ncard = T.card := edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub
    have hacyc : (H T).IsAcyclic := by
      by_contra hNA
      obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hNA
      have h3le : 3 ≤ c.length := hc.isCircuit.three_le_length
      have hle : c.length ≤ (H T).edgeSet.ncard := hc.isCircuit.isTrail.length_le_ncard_edgeSet
      omega
    have hrank : graphRank (H T) ≤ 2 := by
      rw [graphRank_eq_ncard_edgeSet_of_acyclic hacyc, hecard]; exact hcard
    have hnotri : ¬ ContainsTriangle (H T) := by
      rintro ⟨S, hSc, hSle⟩
      have hsub := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hSle) (Set.toFinite _)
      have hS3 : (cliqueOn S).edgeSet.ncard = 3 := by
        rw [← card_edgeFinsetOf, cliqueOn_three_card_edges hSc]
      omega
    have hno4 : ¬ IsFourCycleGraph (H T) := by
      intro h4
      have := h4.ncard_edgeSet_eq_four
      omega
    exact ⟨hrank, hacyc, hnotri, hno4⟩
  have hnot_tri_and_4c : ∀ T, ContainsTriangle (H T) → IsFourCycleGraph (H T) → False := by
    intro T htri h4
    have hB : (H T).IsBipartite := by
      obtain ⟨e, he, hiff, hsurj⟩ := h4
      let col : Fin (m + 1) → Fin 2 := fun x =>
        if h : ∃ i : Fin 4, x = e i then
          if (Classical.choose h).val % 2 = 0 then 0 else 1
        else 0
      refine ⟨⟨col, ?_⟩⟩
      intro a b hab
      obtain ⟨i, j, rfl, rfl⟩ := hsurj a b hab
      have hij : cycle4Adj i j := (hiff i j).mp hab
      have hi : ∃ t : Fin 4, e i = e t := ⟨i, rfl⟩
      have hj : ∃ t : Fin 4, e j = e t := ⟨j, rfl⟩
      have hci : Classical.choose hi = i := he (Classical.choose_spec hi).symm
      have hcj : Classical.choose hj = j := he (Classical.choose_spec hj).symm
      simp only [col, dif_pos hi, dif_pos hj, hci, hcj]
      fin_cases i <;> fin_cases j <;> simp [cycle4Graph, cycle4Adj] at hij ⊢
    exact not_containsTriangle_of_isBipartite hB htri
  have hrank_PR_of_tri_or_4c : ∀ T, (T ∈ PT ∨ T ∈ PC) → T ∉ PR := by
    intro T h hPR
    have hPr := (Finset.mem_filter.mp hPR).2
    rcases h with hT | hC
    · have hTr := (Finset.mem_filter.mp hT).2
      have hTr1 : graphRank (H T) ≤ 3 := hTr.1
      rcases hPr with h4 | ⟨hc3, hac⟩
      · omega
      · obtain ⟨S, hSc, hSle⟩ := hTr.2
        have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hsub : (cliqueOn S).edgeSet ⊆ (H T).edgeSet := SimpleGraph.edgeSet_mono hSle
        have hS3 : (cliqueOn S).edgeSet.ncard = 3 := by
          rw [← card_edgeFinsetOf, cliqueOn_three_card_edges hSc]
        have hHT3 : (H T).edgeSet.ncard = 3 := by
          rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hc3]
        have heq : (cliqueOn S).edgeSet = (H T).edgeSet :=
          Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
        obtain ⟨a, b, c, hab, hac', hbc, rfl⟩ := Finset.card_eq_three.mp hSc
        have hadj : ∀ x y, (cliqueOn ({a, b, c} : Finset (Fin (m + 1)))).Adj x y → (H T).Adj x y :=
          fun _ _ h => hSle h
        let w : (H T).Walk a a :=
          SimpleGraph.Walk.cons (hadj a b (by simp [cliqueOn_adj, hab]))
            (SimpleGraph.Walk.cons (hadj b c (by simp [cliqueOn_adj, hbc]))
              (SimpleGraph.Walk.cons (hadj c a (by simp [cliqueOn_adj, hac'.symm]))
                SimpleGraph.Walk.nil))
        have hwcyc : w.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨SimpleGraph.Walk.IsTrail.mk ?_, ?_, ?_⟩
          · simp [w, List.nodup_cons, hbc, hab.symm, hac', hac'.symm]
          · simp [w]
          · simp [w, hab, hbc, hac', hac'.symm, hab.symm, hbc.symm]
        exact hac w hwcyc
    · have h4 : IsFourCycleGraph (H T) := (Finset.mem_filter.mp hC).2
      have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
      rcases hPr with h4r | ⟨hc3, _⟩
      · have := h4.graphRank_eq_three; omega
      · have hE4 := h4.ncard_edgeSet_eq_four
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hc3] at hE4
        omega
  -- Check pairwise disjointness
  have hD01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun T h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hD02 : Disjoint P0 P2 := Finset.disjoint_left.mpr fun T h0 h2 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h2).2; omega
  have hD12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun T h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hDle2_rest : ∀ A ∈ ({P0, P1, P2} : Finset _), Disjoint A (PR ∪ PT ∪ PC) := by
    intro A hA
    apply Finset.disjoint_left.mpr
    intro T hTA hTrest
    have hTpow : T ∈ (allEdges (m + 1)).powerset := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;> exact (Finset.mem_filter.mp hTA).1
    have hcard : T.card ≤ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;> (have := (Finset.mem_filter.mp hTA).2; omega)
    obtain ⟨hrank, _, hnotri, hno4⟩ := hle2_rank T hTpow hcard
    simp only [Finset.mem_union] at hTrest
    rcases hTrest with (hPR | hPT) | hPC
    · rcases (Finset.mem_filter.mp hPR).2 with h4 | ⟨hc3, _⟩ <;> omega
    · exact hnotri (Finset.mem_filter.mp hPT).2.2
    · exact hno4 (Finset.mem_filter.mp hPC).2
  have hDPR_PT : Disjoint PR PT := Finset.disjoint_left.mpr fun T hR hT =>
    hrank_PR_of_tri_or_4c T (Or.inl hT) hR
  have hDPR_PC : Disjoint PR PC := Finset.disjoint_left.mpr fun T hR hC =>
    hrank_PR_of_tri_or_4c T (Or.inr hC) hR
  have hDPT_PC : Disjoint PT PC := Finset.disjoint_left.mpr fun T hT hC =>
    hnot_tri_and_4c T (Finset.mem_filter.mp hT).2.2 (Finset.mem_filter.mp hC).2
  -- Check union equals powerset
  have hunion : (allEdges (m + 1)).powerset = P0 ∪ P1 ∪ P2 ∪ PR ∪ PT ∪ PC := by
    ext T
    constructor
    · intro hT
      have hTsub := Finset.mem_powerset.mp hT
      by_cases hc0 : T.card = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hc0⟩)))))
      by_cases hc1 : T.card = 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hc1⟩)))))
      by_cases hc2 : T.card = 2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hc2⟩))))
      by_cases h4r : 4 ≤ graphRank (H T)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hT, Or.inl h4r⟩)))
      have hrle3 : graphRank (H T) ≤ 3 := by omega
      by_cases hac : (H T).IsAcyclic
      · have hecard : (H T).edgeSet.ncard = T.card := edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub
        have hreq := graphRank_eq_ncard_edgeSet_of_acyclic hac
        have hc3 : T.card = 3 := by omega
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hT, Or.inr ⟨hc3, hac⟩⟩)))
      by_cases htri : ContainsTriangle (H T)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hT, hrle3, htri⟩))
      · obtain ⟨h4c, _, _⟩ := rank_le_three_triangleFree_not_acyclic_isFourCycle hTsub hrle3 hac htri
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h4c⟩)
    · intro hT
      simp only [Finset.mem_union] at hT
      rcases hT with ((((h | h) | h) | h) | h) | h <;> exact (Finset.mem_filter.mp h).1
  rw [hunion]
  have hD0 := hDle2_rest P0 (by simp)
  have hD1 := hDle2_rest P1 (by simp)
  have hD2 := hDle2_rest P2 (by simp)
  rw [show P0 ∪ P1 ∪ P2 ∪ PR ∪ PT ∪ PC = (P0 ∪ P1 ∪ P2) ∪ (PR ∪ PT ∪ PC) by ext x; simp [or_assoc]]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hD0, hD1⟩, hD2⟩)]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩)]
  rw [Finset.sum_union hD01]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hDPR_PC, hDPT_PC⟩)]
  rw [Finset.sum_union hDPR_PT]
  ring

end UniformTuran
