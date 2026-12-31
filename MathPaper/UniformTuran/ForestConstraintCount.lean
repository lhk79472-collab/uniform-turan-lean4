import MathPaper.UniformTuran.ForestPolynomialIdentity
import MathPaper.UniformTuran.ForestFunctionalExpansion
import MathPaper.UniformTuran.OddReductionGraph
import MathPaper.UniformTuran.EvenConstruction

namespace UniformTuran

open Finset

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

attribute [local instance] Classical.propDecidable

noncomputable def leafDelete (F : SimpleGraph (Fin k)) (w z : Fin k) : SimpleGraph (Fin k) :=
  F.deleteEdges {s(w, z)}

lemma leafDelete_acyclic {F : SimpleGraph (Fin k)} (hF : F.IsAcyclic) (w z : Fin k) :
    (leafDelete F w z).IsAcyclic := by
  classical
  exact hF.anti (SimpleGraph.deleteEdges_le {s(w, z)})

lemma leafDelete_neighborSet_empty {F : SimpleGraph (Fin k)} {w z : Fin k}
    (huniq : F.neighborSet w = {z}) :
    (leafDelete F w z).neighborSet w = ∅ := by
  classical
  ext x
  simp only [Set.mem_empty_iff_false]
  constructor
  · intro hx
    rw [SimpleGraph.mem_neighborSet] at hx
    unfold leafDelete at hx
    rw [SimpleGraph.deleteEdges_adj] at hx
    have hxmem : x ∈ F.neighborSet w := (SimpleGraph.mem_neighborSet F w x).mpr hx.1
    rw [huniq] at hxmem
    simp only [Set.mem_singleton_iff] at hxmem
    subst x
    exact hx.2 (by simp)
  · intro hx
    exact hx.elim

lemma leafDelete_ncard_edgeSet {F : SimpleGraph (Fin k)} {w z : Fin k}
    (hadj : F.Adj w z) :
    (leafDelete F w z).edgeSet.ncard = F.edgeSet.ncard - 1 := by
  classical
  unfold leafDelete
  rw [SimpleGraph.edgeSet_deleteEdges]
  rw [Set.ncard_sdiff_singleton_of_mem]
  exact (SimpleGraph.mem_edgeSet F).mpr hadj

lemma graphConstraintWords_leaf_value {F : SimpleGraph (Fin k)} {w z : Fin k}
    (hp : Function.Involutive p) (hadj : F.Adj w z)
    {y : Fin k → γ} (hy : y ∈ graphConstraintWords p F) :
    y w = p (y z) := by
  classical
  have hwz : w ≠ z := hadj.ne
  have hy' : ∀ i j : Fin k, i < j → s(i, j) ∈ graphEdgeFinset F → y j = p (y i) := by
    simpa [graphConstraintWords] using hy
  rcases lt_or_gt_of_ne hwz with hlt | hgt
  · have hmem : s(w, z) ∈ graphEdgeFinset F := by
      rw [mem_graphEdgeFinset]
      exact (SimpleGraph.mem_edgeSet F).mpr hadj
    have hcon := hy' w z hlt hmem
    calc
      y w = p (p (y w)) := (hp (y w)).symm
      _ = p (y z) := by rw [hcon]
  · have hmem : s(z, w) ∈ graphEdgeFinset F := by
      rw [mem_graphEdgeFinset]
      exact (SimpleGraph.mem_edgeSet F).mpr hadj.symm
    exact hy' z w hgt hmem
noncomputable def leafSet (p : γ → γ) (w z : Fin k) (y : Fin k → γ) : Fin k → γ :=
  Function.update y w (p (y z))

set_option maxHeartbeats 2000000 in
lemma leafSet_mem_of_mem_leafDelete {F : SimpleGraph (Fin k)} {w z : Fin k}
    (hp : Function.Involutive p) (hadj : F.Adj w z)
    (huniq : F.neighborSet w = {z})
    {y : Fin k → γ} (hy : y ∈ graphConstraintWords p (leafDelete F w z)) :
    leafSet p w z y ∈ graphConstraintWords p F := by
  classical
  have hleafempty := leafDelete_neighborSet_empty huniq
  have hy' : ∀ i j : Fin k, i < j →
      s(i, j) ∈ graphEdgeFinset (leafDelete F w z) → y j = p (y i) := by
    simpa [graphConstraintWords] using hy
  simp only [graphConstraintWords, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  intro i j hij hmem
  have hadjF : F.Adj i j := by
    rw [mem_graphEdgeFinset] at hmem
    exact (SimpleGraph.mem_edgeSet F).mp hmem
  by_cases hEq : s(i, j) = s(w, z)
  · rcases Sym2.eq_iff.mp hEq with ⟨hiw, hjz⟩ | ⟨hiz, hjw⟩
    · subst i
      subst j
      have hzw : z ≠ w := hadj.ne.symm
      simp only [leafSet, Function.update_self, Function.update_of_ne hzw]
      rw [hp]
    · subst i
      subst j
      have hzw : z ≠ w := hadj.ne.symm
      simp [leafSet, Function.update_of_ne hzw]
  · have hadjB : (leafDelete F w z).Adj i j := by
      unfold leafDelete
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hadjF, by simpa using hEq⟩
    have hine : i ≠ w := by
      intro h
      subst i
      have hmemB : j ∈ (leafDelete F w z).neighborSet w :=
        (SimpleGraph.mem_neighborSet _ w j).mpr hadjB
      rw [hleafempty] at hmemB
      exact hmemB
    have hjne : j ≠ w := by
      intro h
      subst j
      have hmemB : i ∈ (leafDelete F w z).neighborSet w :=
        (SimpleGraph.mem_neighborSet _ w i).mpr hadjB.symm
      rw [hleafempty] at hmemB
      exact hmemB
    have hmemB : s(i, j) ∈ graphEdgeFinset (leafDelete F w z) := by
      rw [mem_graphEdgeFinset]
      exact (SimpleGraph.mem_edgeSet _).mpr hadjB
    have hcon := hy' i j hij hmemB
    simpa [leafSet, hine, hjne] using hcon
lemma leafSet_eq_self_of_mem {F : SimpleGraph (Fin k)} {w z : Fin k}
    (hp : Function.Involutive p) (hadj : F.Adj w z)
    {y : Fin k → γ} (hy : y ∈ graphConstraintWords p F) :
    leafSet p w z y = y := by
  funext x
  by_cases hx : x = w
  · subst x
    simp [leafSet, graphConstraintWords_leaf_value hp hadj hy]
  · simp [leafSet, hx]

lemma update_mem_leafDelete_of_mem {F : SimpleGraph (Fin k)} {w z : Fin k}
    (huniq : F.neighborSet w = {z})
    {a : Fin k → γ} (ha : a ∈ graphConstraintWords p F) (b : γ) :
    Function.update a w b ∈ graphConstraintWords p (leafDelete F w z) := by
  classical
  have hleafempty := leafDelete_neighborSet_empty huniq
  have ha' : ∀ i j : Fin k, i < j → s(i, j) ∈ graphEdgeFinset F → a j = p (a i) := by
    simpa [graphConstraintWords] using ha
  simp only [graphConstraintWords, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  intro i j hij hmemB
  have hadjB : (leafDelete F w z).Adj i j := by
    rw [mem_graphEdgeFinset] at hmemB
    exact (SimpleGraph.mem_edgeSet _).mp hmemB
  have hine : i ≠ w := by
    intro h
    subst i
    have hmem : j ∈ (leafDelete F w z).neighborSet w :=
      (SimpleGraph.mem_neighborSet _ w j).mpr hadjB
    rw [hleafempty] at hmem
    exact hmem
  have hjne : j ≠ w := by
    intro h
    subst j
    have hmem : i ∈ (leafDelete F w z).neighborSet w :=
      (SimpleGraph.mem_neighborSet _ w i).mpr hadjB.symm
    rw [hleafempty] at hmem
    exact hmem
  have hadjF : F.Adj i j := by
    unfold leafDelete at hadjB
    rw [SimpleGraph.deleteEdges_adj] at hadjB
    exact hadjB.1
  have hmemF : s(i, j) ∈ graphEdgeFinset F := by
    rw [mem_graphEdgeFinset]
    exact (SimpleGraph.mem_edgeSet F).mpr hadjF
  have hcon := ha' i j hij hmemF
  simpa [Function.update_of_ne hine, Function.update_of_ne hjne] using hcon
noncomputable def leafConstraintEquiv {F : SimpleGraph (Fin k)} {w z : Fin k}
    (p : γ → γ) (hp : Function.Involutive p) (hadj : F.Adj w z)
    (huniq : F.neighborSet w = {z}) :
    {y : Fin k → γ // y ∈ graphConstraintWords p (leafDelete F w z)}
      ≃ {y : Fin k → γ // y ∈ graphConstraintWords p F} × γ where
  toFun y := ⟨⟨leafSet p w z y.1,
      leafSet_mem_of_mem_leafDelete hp hadj huniq y.2⟩, y.1 w⟩
  invFun q := ⟨Function.update q.1.1 w q.2,
    update_mem_leafDelete_of_mem huniq q.1.2 q.2⟩
  left_inv y := by
    apply Subtype.ext
    funext x
    by_cases hx : x = w
    · subst x
      simp [leafSet]
    · simp [leafSet, hx, Function.update_of_ne hx]
  right_inv q := by
    rcases q with ⟨a, b⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases hx : x = w
      · subst x
        have hzw : z ≠ w := hadj.ne.symm
        simp only [leafSet, Function.update_self, Function.update_of_ne hzw]
        exact (graphConstraintWords_leaf_value hp hadj a.2).symm
      · simp [leafSet, hx, Function.update_of_ne hx]
    · simp

lemma leafDelete_card_eq {F : SimpleGraph (Fin k)} {w z : Fin k}
    (p : γ → γ) (hp : Function.Involutive p) (hadj : F.Adj w z)
    (huniq : F.neighborSet w = {z}) {q : ℕ} (hcard : Fintype.card γ = q) :
    (graphConstraintWords p (leafDelete F w z)).card
      = q * (graphConstraintWords p F).card := by
  classical
  have hc := Fintype.card_congr (leafConstraintEquiv p hp hadj huniq)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hcard] at hc
  rw [hc]
  ring
set_option maxHeartbeats 4000000 in
theorem graphConstraintWords_forest_card (p : γ → γ) (hp : Function.Involutive p)
    (hq : 0 < Fintype.card γ) :
    ∀ (n : ℕ) (F : SimpleGraph (Fin k)), F.IsAcyclic → F.edgeSet.ncard = n →
      (graphConstraintWords p F).card = (Fintype.card γ) ^ (k - n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hF hn
    classical
    by_cases hzero : n = 0
    · have hn0 : F.edgeSet.ncard = 0 := by simpa [hzero] using hn
      have hE : F.edgeSet = ∅ := (Set.ncard_eq_zero (s := F.edgeSet)).mp hn0
      have hgf : graphEdgeFinset F = ∅ := by
        ext e
        rw [mem_graphEdgeFinset, hE]
        simp [Set.mem_empty_iff_false]
      have hwords : graphConstraintWords p F = Finset.univ := by
        ext y
        simp [graphConstraintWords, hgf]
      rw [hwords, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      rw [hzero]
      simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero hzero
      have hnnon : F.edgeSet.Nonempty := by
        apply Set.nonempty_of_ncard_ne_zero
        omega
      obtain ⟨e, he⟩ := hnnon
      induction e using Sym2.ind with
      | _ u v =>
        have huv : F.Adj u v := (SimpleGraph.mem_edgeSet F).mp he
        obtain ⟨w, z, hadj, huniq⟩ := exists_leaf_neighbor hF huv
        let F' : SimpleGraph (Fin k) := leafDelete F w z
        have hF' : F'.IsAcyclic := leafDelete_acyclic hF w z
        have hn' : F'.edgeSet.ncard = n - 1 := by
          dsimp [F']
          rw [leafDelete_ncard_edgeSet hadj, hn]
        have hrec := leafDelete_card_eq p hp hadj huniq
          (q := Fintype.card γ) rfl
        have hih := ih (n - 1) (by omega) F' hF' hn'
        have hnle : n ≤ k := by
          have hsum := hF.ncard_edgeSet_add_card_connectedComponent
          rw [hn] at hsum
          simp at hsum
          omega
        have hpow : (Fintype.card γ) ^ (k - (n - 1))
            = (Fintype.card γ) * (Fintype.card γ) ^ (k - n) := by
          have hexp : k - (n - 1) = (k - n) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        have hmul : (Fintype.card γ) * (graphConstraintWords p F).card
            = (Fintype.card γ) * ((Fintype.card γ) ^ (k - n)) := by
          calc
            (Fintype.card γ) * (graphConstraintWords p F).card
                = (graphConstraintWords p F').card := hrec.symm
            _ = (Fintype.card γ) ^ (k - (n - 1)) := hih
            _ = (Fintype.card γ) * (Fintype.card γ) ^ (k - n) := hpow
        exact Nat.mul_left_cancel hq hmul
set_option maxHeartbeats 2000000 in
lemma graphConstraintWords_walk_iter {F : SimpleGraph (Fin k)} {p : γ → γ}
    (hp : Function.Involutive p) {y : Fin k → γ}
    (hy : y ∈ graphConstraintWords p F) :
    ∀ {u v : Fin k} (w : F.Walk u v), y v = p^[w.length] (y u) := by
  classical
  have hadj_step : ∀ {a b : Fin k}, F.Adj a b → y b = p (y a) := by
    intro a b hab
    have hval := graphConstraintWords_leaf_value hp hab hy
    have h := congrArg p hval
    rw [hp (y b)] at h
    exact h.symm
  intro u v w
  induction w with
  | nil => simp
  | cons hadj tail ih =>
    have hstep := hadj_step hadj
    rw [SimpleGraph.Walk.length_cons]
    rw [Function.iterate_succ_apply]
    rw [← hstep]
    exact ih
set_option maxHeartbeats 2000000 in
lemma walk_length_mod_two_eq_of_coloring {F : SimpleGraph (Fin k)} (col : Fin k → Bool)
    (hcol : ∀ {u v : Fin k}, F.Adj u v → col u ≠ col v) :
    ∀ {u v : Fin k} (w : F.Walk u v),
      w.length % 2 = if col u = col v then 0 else 1 := by
  intro u v w
  induction w with
  | nil => simp
  | cons hadj tail ih =>
    rename_i u' v' w'
    have hne := hcol hadj
    rw [SimpleGraph.Walk.length_cons]
    by_cases hlast : col v' = col w'
    · have hnot : col u' ≠ col w' := by
        intro h
        exact hne (h.trans hlast.symm)
      simp only [hlast, if_true] at ih
      simp only [hnot, if_false]
      omega
    · have hsame : col u' = col w' := by
        have hu : col u' ≠ col v' := hne
        cases hu' : col u' <;> cases hv' : col v' <;> cases hw' : col w' <;> simp_all
      simp only [hlast, if_false] at ih
      simp only [hsame, if_true]
      omega
set_option maxHeartbeats 3000000 in
lemma graphConstraintWords_eq_of_spanningForest {H F : SimpleGraph (Fin k)}
    {p : γ → γ} (hp : Function.Involutive p)
    (hT : F ∈ spanningForests H) (hB : H.IsBipartite) :
    graphConstraintWords p H = graphConstraintWords p F := by
  classical
  obtain ⟨cfin⟩ := hB
  let cBool : H.Coloring Bool := (SimpleGraph.recolorOfEquiv H finTwoEquiv) cfin
  let col : Fin k → Bool := cBool
  have hcolH : ∀ {u v : Fin k}, H.Adj u v → col u ≠ col v := by
    intro u v huv
    exact cBool.valid huv
  have hcolF : ∀ {u v : Fin k}, F.Adj u v → col u ≠ col v := by
    intro u v huv
    exact hcolH ((mem_spanningForests.mp hT).1 huv)
  have hsub : graphConstraintWords p H ⊆ graphConstraintWords p F :=
    graphConstraintWords_anti p (mem_spanningForests.mp hT).1
  apply Finset.Subset.antisymm hsub
  intro y hyF
  rw [graphConstraintWords] at hyF ⊢
  have hyFmem : y ∈ graphConstraintWords p F := by
    rw [graphConstraintWords]
    exact hyF
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyF ⊢
  intro i j hij hmemH
  have hadjH : H.Adj i j := by
    rw [mem_graphEdgeFinset] at hmemH
    exact (SimpleGraph.mem_edgeSet H).mp hmemH
  have hreachF : F.Reachable i j := by
    rw [(mem_spanningForests.mp hT).reachable_eq]
    exact hadjH.reachable
  obtain ⟨w⟩ := hreachF
  have hpar := walk_length_mod_two_eq_of_coloring (F := F) col hcolF w
  have hne : col i ≠ col j := hcolH hadjH
  have hodd : w.length % 2 = 1 := by
    simpa [hne] using hpar
  have hiter := graphConstraintWords_walk_iter hp hyFmem w
  have hdm := Nat.div_add_mod w.length 2
  rw [hodd] at hdm
  obtain ⟨m, hm⟩ : ∃ m, w.length = 1 + 2 * m := ⟨w.length / 2, by omega⟩
  rw [hm] at hiter
  rw [iterate_add_two_mul_apply
    (Function.involutive_iff_iter_2_eq_id.mp hp) 1 m (y i)] at hiter
  simpa using hiter
set_option maxHeartbeats 2000000 in
lemma graphConstraintWords_eq_empty_of_not_bipartite {H : SimpleGraph (Fin k)} {p : γ → γ}
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x) (hB : ¬ H.IsBipartite) :
    graphConstraintWords p H = ∅ := by
  classical
  ext y
  constructor
  · intro hy
    have hyfun := hy
    rw [graphConstraintWords] at hyfun
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyfun
    obtain ⟨v, w, hodd⟩ := exists_odd_closed_walk_of_not_bipartite hB
    have hiter := graphConstraintWords_walk_iter hp hy w
    obtain ⟨m, hm⟩ := hodd
    have hm' : w.length = 1 + 2 * m := by omega
    rw [hm'] at hiter
    rw [iterate_add_two_mul_apply
      (Function.involutive_iff_iter_2_eq_id.mp hp) 1 m (y v)] at hiter
    have hpy : y v = p (y v) := by simpa using hiter
    exfalso
    exact hpf (y v) hpy.symm
  · intro h
    exact (by simpa using h)

set_option maxHeartbeats 2000000 in
lemma graphConstraintWords_card_of_bipartite {H : SimpleGraph (Fin k)} {p : γ → γ}
    (hp : Function.Involutive p) (hB : H.IsBipartite) (hq : 0 < Fintype.card γ) :
    (graphConstraintWords p H).card = (Fintype.card γ) ^ (k - graphRank H) := by
  classical
  obtain ⟨F, hF⟩ := spanningForests_nonempty H
  have hFs : IsSpanningForest F H := mem_spanningForests.mp hF
  rw [graphConstraintWords_eq_of_spanningForest hp hF hB]
  have hc := graphConstraintWords_forest_card p hp hq F.edgeSet.ncard F hFs.2.1 rfl
  rwa [IsSpanningForest.edgeSet_ncard_eq_graphRank hFs] at hc

theorem graphConstraintWords_card {H : SimpleGraph (Fin k)} {p : γ → γ}
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x) (hq : 0 < Fintype.card γ) :
    (graphConstraintWords p H).card
      = if H.IsBipartite then (Fintype.card γ) ^ (k - graphRank H) else 0 := by
  classical
  by_cases hB : H.IsBipartite
  · rw [if_pos hB]
    exact graphConstraintWords_card_of_bipartite hp hB hq
  · rw [if_neg hB, graphConstraintWords_eq_empty_of_not_bipartite hp hpf hB]
    simp
set_option maxHeartbeats 4000000 in
lemma bk_eq_bipPolynomial_inv_of_even {k q : ℕ} (hq : 0 < q) (heven : Even q)
    (hkq : 2 * k ≤ q) :
    bk k (q : ℝ)⁻¹ = bipPolynomial k (q : ℝ)⁻¹ := by
  classical
  obtain ⟨p, hp, hpf⟩ := exists_fixedPointFree_involutive_of_even heven
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hsum := pAvoidWords_card_eq_sum_badAll (γ := Fin q) hq (by simp) p hp hpf hkq
  have hsum2 : ((pAvoidWords p k).card : ℝ)
      = ∑ T ∈ (allEdges k).powerset,
          (-1 : ℝ) ^ T.card *
            (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
              (q : ℝ) ^ (k - graphRank
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
            else 0) := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro T hT
    have hTsub := Finset.mem_powerset.mp hT
    let H : SimpleGraph (Fin k) := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
    have hgf : graphEdgeFinset H = T := graphEdgeFinset_fromEdgeSet_of_subset hTsub
    have hcardT : ((Finset.univ.filter
          (BadAll (pAllowedRelation (k := k) p) T)).card : ℝ)
        = (graphConstraintWords p H).card := by
      rw [← hgf, graphConstraintWords_eq_filter_badAll p H]
    rw [hcardT]
    rw [graphConstraintWords_card hp hpf (by simpa using hq)]
    simp [H]
  have hcardp := card_pAvoidWords_eq_Pj (p := p) hp hpf (k := k) (γ := Fin q)
    (by simpa using hkq)
  have hcardp' : ((pAvoidWords p k).card : ℝ) = Pj k (q : ℝ) := by
    simpa using hcardp
  have hleft : bk k (q : ℝ)⁻¹ = ((pAvoidWords p k).card : ℝ) / (q : ℝ) ^ k := by
    unfold bk
    rw [inv_inv, hcardp']
    rw [div_eq_mul_inv, ← inv_pow]
    ring
  calc
    bk k (q : ℝ)⁻¹
        = ((pAvoidWords p k).card : ℝ) / (q : ℝ) ^ k := hleft
    _ = (∑ T ∈ (allEdges k).powerset,
          (-1 : ℝ) ^ T.card *
            (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
              (q : ℝ) ^ (k - graphRank
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
            else 0)) / (q : ℝ) ^ k := by rw [hsum2]
    _ = ∑ T ∈ (allEdges k).powerset,
          if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
            (-1 : ℝ) ^ T.card *
              (q : ℝ)⁻¹ ^ graphRank
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro T hT
        by_cases hpT : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
        · rw [if_pos hpT, if_pos hpT]
          have hrle : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) ≤ k := by
            unfold graphRank
            have hcardk : Nat.card (Fin k) = k := by simp
            rw [hcardk]
            exact Nat.sub_le _ _
          have hpow : (q : ℝ) ^ (k - graphRank
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))) * ((q : ℝ) ^ k)⁻¹
              = (q : ℝ)⁻¹ ^ graphRank
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
            let r := graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
            change (q : ℝ) ^ (k - r) * ((q : ℝ) ^ k)⁻¹ = (q : ℝ)⁻¹ ^ r
            have hkpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - r) * (q : ℝ) ^ r := by
              rw [← pow_add, Nat.sub_add_cancel hrle]
            rw [hkpow]
            field_simp [pow_ne_zero (k - r) hqne]
            rw [one_div_pow, one_div,
              mul_inv_cancel₀ (pow_ne_zero r hqne)]
          rw [mul_assoc, hpow]
        · rw [if_neg hpT, if_neg hpT]
          simp
    _ = bipPolynomial k (q : ℝ)⁻¹ := rfl

end UniformTuran
