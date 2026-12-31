import MathPaper.UniformTuran.CountingRecurrence
import MathPaper.UniformTuran.InclusionExclusion
import MathPaper.UniformTuran.ForestKernel
import MathPaper.UniformTuran.ClosureFunctional

/-!
# Inclusion--exclusion for `p`-avoiding words

This is the first step towards
`bk k h = ∑_{H bipartite} (-1)^|E(H)| h^{graphRank H}`:
it identifies `PAvoid p` with the good words of the relation
`b ≠ p a` and applies the general inclusion--exclusion theorem.
-/

namespace UniformTuran

open Finset

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def pAllowedRelation (p : γ → γ) : PairRelations k γ :=
  fun _ _ => Finset.univ.filter (fun ab : γ × γ => ab.2 ≠ p ab.1)

lemma goodWord_pAllowedRelation_iff (p : γ → γ) (y : Fin k → γ) :
    GoodWord (pAllowedRelation p) y ↔ PAvoid p y := by
  classical
  simp [GoodWord, PAvoid, pAllowedRelation]

lemma eventProb_uniform_eq_card_div {q : ℕ} (hq : 0 < q) (hcard : Fintype.card γ = q)
    (P : (Fin k → γ) → Prop) [DecidablePred P] :
    eventProb (fun _ : γ => (q : ℝ)⁻¹) P
      = ((Finset.univ.filter P).card : ℝ) / (q : ℝ) ^ k := by
  classical
  unfold eventProb wordWeight
  have hterm : ∀ y : Fin k → γ,
      (∏ i : Fin k, ((q : ℝ)⁻¹)) = ((q : ℝ) ^ k)⁻¹ := by
    intro y
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← inv_pow]
  calc
    (∑ y : Fin k → γ, if P y then ∏ i : Fin k, (q : ℝ)⁻¹ else 0)
        = ∑ y : Fin k → γ, if P y then ((q : ℝ) ^ k)⁻¹ else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hp : P y <;> simp [hp, hterm y]
    _ = ∑ y ∈ Finset.univ.filter P, ((q : ℝ) ^ k)⁻¹ := by
          rw [Finset.sum_filter]
    _ = ((Finset.univ.filter P).card : ℝ) * ((q : ℝ) ^ k)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Finset.univ.filter P).card : ℝ) / (q : ℝ) ^ k := by
          rw [div_eq_mul_inv]

set_option maxHeartbeats 2000000 in
lemma pAvoidWords_card_eq_sum_badAll {q : ℕ} (hq : 0 < q) (hcard : Fintype.card γ = q)
    (p : γ → γ) (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x)
    (hkq : 2 * k ≤ q) :
    ((pAvoidWords p k).card : ℝ)
      = ∑ T ∈ (allEdges k).powerset,
          (-1 : ℝ) ^ T.card *
            ((Finset.univ.filter (BadAll (pAllowedRelation (k := k) p) T)).card : ℝ) := by
  classical
  let μ : γ → ℝ := fun _ => (q : ℝ)⁻¹
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hμ : IsProbability μ := by
    constructor
    · intro a
      dsimp [μ]
      positivity
    · dsimp [μ]
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      rw [← div_eq_mul_inv]
      field_simp [ne_of_gt hqR]
  let R : PairRelations k γ := pAllowedRelation (k := k) p
  have hIE := inclusion_exclusion (μ := μ) R
  have hL : eventProb μ (GoodWord R) = ((pAvoidWords p k).card : ℝ) / (q : ℝ) ^ k := by
    rw [eventProb_uniform_eq_card_div hq hcard]
    have hcardgood : (Finset.univ.filter (GoodWord R)).card = (pAvoidWords p k).card := by
      congr 1
      ext y
      simp [R, pAvoidWords, goodWord_pAllowedRelation_iff]
    rw [hcardgood]
  have hRterm : ∀ T ∈ (allEdges k).powerset,
      eventProb μ (BadAll R T)
        = ((Finset.univ.filter (BadAll R T)).card : ℝ) / (q : ℝ) ^ k := by
    intro T _
    exact eventProb_uniform_eq_card_div hq hcard (BadAll R T)
  have hIE' : ((pAvoidWords p k).card : ℝ) / (q : ℝ) ^ k
      = ∑ T ∈ (allEdges k).powerset,
          (-1 : ℝ) ^ T.card *
            (((Finset.univ.filter (BadAll R T)).card : ℝ) / (q : ℝ) ^ k) := by
    rw [← hL]
    rw [hIE]
    apply Finset.sum_congr rfl
    intro T hT
    rw [hRterm T hT]
  have hqpow : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hqR)
  calc
    ((pAvoidWords p k).card : ℝ)
        = (((pAvoidWords p k).card : ℝ) / (q : ℝ) ^ k) * (q : ℝ) ^ k := by
          field_simp [hqpow]
    _ = (∑ T ∈ (allEdges k).powerset,
          (-1 : ℝ) ^ T.card *
            (((Finset.univ.filter (BadAll R T)).card : ℝ) / (q : ℝ) ^ k)) *
          (q : ℝ) ^ k := by rw [hIE']
    _ = ∑ T ∈ (allEdges k).powerset,
          (-1 : ℝ) ^ T.card *
            ((Finset.univ.filter (BadAll R T)).card : ℝ) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro T _
          field_simp [hqpow]

lemma badAll_pAllowedRelation_iff (p : γ → γ) {T : Finset (Sym2 (Fin k))}
    (hT : T ⊆ allEdges k) (y : Fin k → γ) :
    BadAll (pAllowedRelation (k := k) p) T y
      ↔ ∀ i j : Fin k, i < j → s(i, j) ∈ T → y j = p (y i) := by
  classical
  constructor
  · intro h i j hij hmem
    have hs := h (s(i, j)) hmem
    rw [symBad_mk] at hs
    simp only [pAllowedRelation, Finset.mem_filter, Finset.mem_univ, true_and,
      min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij)] at hs
    simpa using hs.2
  · intro h e he
    induction e using Sym2.ind with
    | _ i j =>
      have hne : i ≠ j := by
        have hi := hT he
        rw [mem_allEdges] at hi
        simpa [Sym2.mk_isDiag_iff] using hi
      rw [symBad_mk]
      by_cases hij : i < j
      · have hj : y j = p (y i) := h i j hij he
        simp only [pAllowedRelation, Finset.mem_filter, Finset.mem_univ, true_and,
          min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij), true_and]
        exact ⟨hne, by simpa using hj⟩
      · have hji : j < i := by omega
        have hi : y i = p (y j) := h j i hji (by simpa [Sym2.eq_swap] using he)
        simp only [pAllowedRelation, Finset.mem_filter, Finset.mem_univ, true_and,
          min_eq_right (le_of_lt hji), max_eq_left (le_of_lt hji), true_and]
        exact ⟨hne, by simpa using hi⟩

lemma edgeSet_subset_allEdges (H : SimpleGraph (Fin k)) :
    H.edgeSet ⊆ allEdges k := by
  intro e he
  change e ∈ allEdges k
  rw [mem_allEdges]
  exact H.not_isDiag_of_mem_edgeSet he

noncomputable def graphConstraintWords (p : γ → γ) (H : SimpleGraph (Fin k)) :
    Finset (Fin k → γ) := by
  classical
  exact Finset.univ.filter (fun y =>
    ∀ i j : Fin k, i < j → s(i, j) ∈ graphEdgeFinset H → y j = p (y i))

lemma graphEdgeFinset_subset_allEdges (H : SimpleGraph (Fin k)) :
    graphEdgeFinset H ⊆ allEdges k := by
  intro e he
  exact edgeSet_subset_allEdges H (mem_graphEdgeFinset.mp he)

lemma graphConstraintWords_eq_filter_badAll (p : γ → γ) (H : SimpleGraph (Fin k)) :
    graphConstraintWords p H
      = Finset.univ.filter (BadAll (pAllowedRelation (k := k) p) (graphEdgeFinset H)) := by
  classical
  ext y
  simp only [graphConstraintWords, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (badAll_pAllowedRelation_iff p (graphEdgeFinset_subset_allEdges H) y).symm

lemma graphConstraintWords_bot (p : γ → γ) :
    graphConstraintWords p (⊥ : SimpleGraph (Fin k)) = Finset.univ := by
  classical
  have hbot : graphEdgeFinset (⊥ : SimpleGraph (Fin k)) = ∅ := by
    ext e
    simp [graphEdgeFinset]
  ext y
  simp [graphConstraintWords, hbot]

lemma graphConstraintWords_bot_card (p : γ → γ) {q : ℕ} (hcard : Fintype.card γ = q) :
    (graphConstraintWords p (⊥ : SimpleGraph (Fin k))).card = q ^ k := by
  rw [graphConstraintWords_bot, Finset.card_univ]
  rw [Fintype.card_fun, Fintype.card_fin, hcard]
lemma graphConstraintWords_anti (p : γ → γ) {H H' : SimpleGraph (Fin k)} (h : H ≤ H') :
    graphConstraintWords p H' ⊆ graphConstraintWords p H := by
  classical
  intro y hy
  rw [graphConstraintWords] at hy ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  intro i j hij hmem
  apply hy i j hij
  rw [mem_graphEdgeFinset] at hmem ⊢
  exact SimpleGraph.edgeSet_mono h hmem
noncomputable def singleConstraintEquiv (p : γ → γ) (i j : Fin k) (hij : i ≠ j) :
    {y : Fin k → γ // y j = p (y i)} ≃ ({v : Fin k // v ≠ j} → γ) where
  toFun y v := y.1 v
  invFun z := ⟨fun v => if hv : v = j then p (z ⟨i, hij⟩) else z ⟨v, hv⟩, by
    simp [hij]
  ⟩
  left_inv y := by
    apply Subtype.ext
    funext v
    by_cases hv : v = j
    · subst v
      simp [hij, y.2]
    · simp [hv]
  right_inv z := by
    funext v
    simp [v.2]

lemma card_singleConstraint (p : γ → γ) (i j : Fin k) (hij : i ≠ j)
    {q : ℕ} (hcard : Fintype.card γ = q) :
    Fintype.card {y : Fin k → γ // y j = p (y i)} = q ^ (k - 1) := by
  classical
  calc
    Fintype.card {y : Fin k → γ // y j = p (y i)}
        = Fintype.card ({v : Fin k // v ≠ j} → γ) :=
          Fintype.card_congr (singleConstraintEquiv p i j hij)
    _ = (Fintype.card γ) ^ (Fintype.card {v : Fin k // v ≠ j}) := Fintype.card_fun
    _ = q ^ (k - 1) := by
          rw [hcard]
          congr 1
          rw [Fintype.card_subtype]
          have hfilter : (Finset.univ.filter (fun v : Fin k => v ≠ j)) =
              (Finset.univ : Finset (Fin k)).erase j := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · intro h
              exact ⟨h, by simp⟩
            · intro h
              exact h.1
          rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin]
lemma graphEdgeFinset_fromEdgeSet_singleton {i j : Fin k} (hij : i < j) :
    graphEdgeFinset
      (SimpleGraph.fromEdgeSet ({s(i, j)} : Finset (Sym2 (Fin k))) : SimpleGraph (Fin k))
      = {s(i, j)} := by
  classical
  have hsub : ({s(i, j)} : Finset (Sym2 (Fin k))) ⊆ allEdges k := by
    intro e he
    simp only [Finset.mem_singleton] at he
    subst e
    rw [mem_allEdges]
    simp [Sym2.mk_isDiag_iff, ne_of_lt hij]
  have hedge := edgeSet_fromEdgeSet_of_subset_allEdges hsub
  ext e
  simp [mem_graphEdgeFinset, hedge]
  rintro rfl
  simpa [Sym2.mk_isDiag_iff] using (ne_of_lt hij)

lemma graphConstraintWords_single {i j : Fin k} (hij : i < j) (p : γ → γ) :
    graphConstraintWords p
      (SimpleGraph.fromEdgeSet ({s(i, j)} : Finset (Sym2 (Fin k))) : SimpleGraph (Fin k))
      = Finset.univ.filter (fun y : Fin k → γ => y j = p (y i)) := by
  classical
  have hedge := graphEdgeFinset_fromEdgeSet_singleton hij
  ext y
  simp only [graphConstraintWords, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    apply h i j hij
    rw [hedge]
    simp
  · intro h a b hab hmem
    rw [hedge] at hmem
    rw [Finset.mem_singleton] at hmem
    have hEq := Sym2.eq_iff.mp hmem
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst a
      subst b
      exact h
    · subst a
      subst b
      omega

lemma graphConstraintWords_single_card {i j : Fin k} (hij : i < j) (p : γ → γ)
    {q : ℕ} (hcard : Fintype.card γ = q) :
    (graphConstraintWords p
      (SimpleGraph.fromEdgeSet ({s(i, j)} : Finset (Sym2 (Fin k))) : SimpleGraph (Fin k))).card
      = q ^ (k - 1) := by
  classical
  rw [graphConstraintWords_single hij p]
  rw [← Fintype.card_subtype]
  exact card_singleConstraint p i j (ne_of_lt hij) hcard
lemma forest_exists_leaf {F : SimpleGraph (Fin k)} (hF : F.IsAcyclic)
    {u v : Fin k} (huv : F.Adj u v) :
    ∃ w : Fin k, (F.neighborSet w).ncard = 1 := by
  classical
  let C : F.ConnectedComponent := F.connectedComponentMk u
  have hu : u ∈ C.supp := by
    simp [C]
  have hv : v ∈ C.supp := by
    exact (C.mem_supp_congr_adj huv).mp hu
  have huvne : u ≠ v := huv.ne
  have hnt : Nontrivial C := by
    refine ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, ?_⟩⟩
    intro h
    exact huvne (congrArg Subtype.val h)
  have hcyc : (C.toSimpleGraph).IsAcyclic := by
    simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using hF.induce C.supp
  have htree : (C.toSimpleGraph).IsTree :=
    ⟨C.connected_toSimpleGraph, hcyc⟩
  obtain ⟨x, hx⟩ := htree.exists_vert_degree_one_of_nontrivial
  have hsub : F.neighborSet x.1 ⊆ C.supp := by
    intro y hy
    have hxy : F.Adj x.1 y := by simpa using hy
    have hxmem : x.1 ∈ C.supp := x.2
    exact (C.mem_supp_congr_adj hxy).mp hxmem
  refine ⟨x.1, ?_⟩
  have hxN : (C.toSimpleGraph.neighborSet x).ncard = 1 :=
    (SimpleGraph.ncard_neighborSet (C.toSimpleGraph) x).trans hx
  have hneigh : (C.toSimpleGraph.neighborSet x).ncard
      = (F.neighborSet x.1).ncard := by
    apply Set.ncard_congr (f := fun y _ => y.1)
    · intro y hy
      have hadj : C.toSimpleGraph.Adj x y := by simpa using hy
      simpa using (C.toSimpleGraph_adj x.2 y.2).mp hadj
    · intro a b ha hb h
      exact Subtype.ext h
    · intro y hy
      have hyAdj : F.Adj x.1 y := by simpa using hy
      have hyC : y ∈ C.supp := (C.mem_supp_congr_adj hyAdj).mp x.2
      refine ⟨⟨y, hyC⟩, ?_, rfl⟩
      exact (C.toSimpleGraph_adj x.2 hyC).mpr hyAdj
  exact hneigh.symm.trans hxN
lemma exists_leaf_neighbor {F : SimpleGraph (Fin k)} (hF : F.IsAcyclic)
    {u v : Fin k} (huv : F.Adj u v) :
    ∃ w z : Fin k, F.Adj w z ∧ F.neighborSet w = {z} := by
  obtain ⟨w, hw⟩ := forest_exists_leaf hF huv
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hw
  have hzmem : z ∈ F.neighborSet w := by rw [hz]; simp
  exact ⟨w, z, hzmem, hz⟩
lemma graphEdgeFinset_fromEdgeSet_of_subset {T : Finset (Sym2 (Fin k))}
    (hT : T ⊆ allEdges k) :
    graphEdgeFinset
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))) : SimpleGraph (Fin k)) = T := by
  classical
  ext e
  rw [mem_graphEdgeFinset, edgeSet_fromEdgeSet_of_subset_allEdges hT]
  simp
end UniformTuran
