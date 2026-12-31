import MathPaper.UniformTuran.SmallShared

/-!
# Explicit uniformity bound for `k = 5` (`q ≥ 8400`)

Implements Appendix A.2 of the paper (`thm:general` for `k = 5`):
1. `closure_k5`: for `0 ≤ M ≤ 1/168`, `eventProb μ (GoodWord R) ≤ forestFunctional μ R`.
2. `forestFunctional_k5_le`: sharp rank-2 bound (`I2_le_sharp`), rank-3 regrouping
   (`S_3` total weight `95`, `c_3 = 2`), and rank-4 bound via `hmain_of_polynomial`
   and `sum_spanningAverageError_rank_eq` (`nkr 5 4 ≤ 225`, `c_4 = 13/2`).
3. `admissible_palette_density_le_Bk_5`: rules out `B_5(q) < P.density` for `q ≥ 8400`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable
attribute [local irreducible] fourCycles allEdges

namespace K5Helpers

private lemma sym2_out_eq {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

lemma symBad_iff_edgeBad_5 {γ : Type*} [Fintype γ] [DecidableEq γ]
    (R : PairRelations 5 γ) (w : Fin 5 → γ) {e : Sym2 (Fin 5)} (he : e ∈ allEdges 5) :
    symBad R w e ↔ edgeBad R w e := by
  rw [mem_allEdges] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      intro hEq; subst hEq; exact he (by simp [Sym2.IsDiag])
    rw [symBad_mk, edgeBad_mk_iff_sym R w huv]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp [huv, hlt, min_eq_left hlt.le, max_eq_right hlt.le, BadEdge]
    · simp [huv, not_lt_of_gt hgt, min_eq_right hgt.le, max_eq_left hgt.le, BadEdge]

lemma card_allEdges_5 : (allEdges 5).card = 10 := by
  rw [card_allEdges]; norm_num [Nat.choose]

private lemma card_powerset_allEdges_5 : (allEdges 5).powerset.card = 1024 := by
  rw [Finset.card_powerset, card_allEdges_5]; norm_num

lemma graphEdgeFinset_fromEdgeSet_5 {T : Finset (Sym2 (Fin 5))}
    (hT : T ⊆ allEdges 5) :
    graphEdgeFinset (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = T := by
  ext e
  simp only [graphEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · exact And.left
  · intro he
    refine ⟨he, ?_⟩
    have hnd := mem_allEdges.mp (hT he)
    simpa [Sym2.mem_diagSet] using hnd

private lemma card_edgeFinset_fromEdgeSet_5 {T : Finset (Sym2 (Fin 5))}
    (hT : T ⊆ allEdges 5) :
    (graphEdgeFinset (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))).card = T.card := by
  rw [graphEdgeFinset_fromEdgeSet_5 hT]

lemma edge_ne_of_mem_allEdges_5 {e : Sym2 (Fin 5)} (he : e ∈ allEdges 5) :
    e.out.1 ≠ e.out.2 := by
  intro hEq
  rw [← sym2_out_eq e, hEq, mem_allEdges] at he
  exact he (by simp [Sym2.IsDiag])

private lemma mem_of_fromEdgeSet_adj {k : ℕ} {T : Finset (Sym2 (Fin k))} {a b : Fin k}
    (h : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).Adj a b) : s(a, b) ∈ T := by
  rw [SimpleGraph.fromEdgeSet_adj] at h; exact h.1

private lemma symFcond_le_M_5 {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} {R : PairRelations 5 γ} {M : ℝ}
    (hfcond : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {u v : Fin 5} (huv : u ≠ v) {a : γ} (ha : μ a ≠ 0) :
    symFcond μ R u v u a ≤ M := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [symFcond_eq_fcond_of_lt μ R hlt]
    exact hfcond u v u hlt (Or.inl rfl) a ha
  · rw [symFcond_comm, symFcond_eq_fcond_of_lt μ R hgt]
    exact hfcond v u u hgt (Or.inr rfl) a ha

/-! ### Section 1: Graph-theoretic helpers on `Fin 5` -/

private lemma walk_edges_getElem {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α} (w : G.Walk a b) (i : ℕ) (hi : i < w.edges.length),
      w.edges[i] = s(w.getVert i, w.getVert (i + 1)) := by
  intro a b w
  induction w with
  | nil => intro i hi; simp at hi
  | cons hxy rest ih =>
    intro i hi
    cases i with
    | zero => simp [SimpleGraph.Walk.getVert_cons_succ]
    | succ i' =>
      have hi' : i' < rest.edges.length := by simpa using hi
      simpa [SimpleGraph.Walk.getVert_cons_succ] using ih i' hi'

private lemma cycle_getVert_injOn_Ico {α : Type*} {G : SimpleGraph α} {v : α}
    {c : G.Walk v v} (hc : c.IsCycle) {i j : ℕ}
    (hi : i < c.length) (hj : j < c.length) (heq : c.getVert i = c.getVert j) : i = j := by
  have h1 : (if i = 0 then c.length else i) ∈ Set.Ioc 0 c.length := by
    split_ifs <;> exact ⟨by omega, by omega⟩
  have h2 : (if j = 0 then c.length else j) ∈ Set.Ioc 0 c.length := by
    split_ifs <;> exact ⟨by omega, by omega⟩
  have hv1 : c.getVert (if i = 0 then c.length else i) = c.getVert i := by
    split_ifs with h0
    · rw [h0, c.getVert_length, c.getVert_zero]
    · rfl
  have hv2 : c.getVert (if j = 0 then c.length else j) = c.getVert j := by
    split_ifs with h0
    · rw [h0, c.getVert_length, c.getVert_zero]
    · rfl
  have hres := hc.getVert_injOn h1 h2 (by rw [hv1, hv2, heq])
  split_ifs at hres <;> omega

private lemma exists_split_walk {k : ℕ} {G : SimpleGraph (Fin k)}
    {a b : Fin k} (p : G.Walk a b) (m : ℕ) (hm : m ≤ p.length) :
    ∃ (p1 : G.Walk a (p.getVert m)) (p2 : G.Walk (p.getVert m) b),
      p1.length = m ∧ p1.length + p2.length = p.length ∧
      ∀ t, p2.getVert t = p.getVert (m + t) := by
  induction p generalizing m with
  | nil =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    exact ⟨.nil, .nil, rfl, rfl, fun t => by simp⟩
  | @cons x y z hxy rest ihp =>
    cases m with
    | zero =>
      exact ⟨.nil, .cons hxy rest, rfl,
        by change 0 + (rest.length + 1) = rest.length + 1; omega,
        fun t => by rw [Nat.zero_add]; rfl⟩
    | succ m' =>
      have hm' : m' ≤ rest.length := by simpa using hm
      obtain ⟨p1', p2', hl1, hl2, hg⟩ := ihp m' hm'
      refine ⟨.cons hxy p1', p2', by simp [hl1], by simp [hl2]; omega, fun t => ?_⟩
      have hgt : p2'.getVert t = rest.getVert (m' + t) := hg t
      have hEq : m' + 1 + t = (m' + t) + 1 := by omega
      change p2'.getVert t = (SimpleGraph.Walk.cons hxy rest).getVert (m' + 1 + t)
      rw [hEq, SimpleGraph.Walk.getVert_cons_succ]
      exact hgt

private lemma exists_odd_cycle_of_odd_closed_walk {k : ℕ} {G : SimpleGraph (Fin k)} :
    ∀ n : ℕ, ∀ {v : Fin k} (w : G.Walk v v),
      w.length = n → Odd w.length → ∃ (u : Fin k) (c : G.Walk u u), c.IsCycle ∧ Odd c.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v w hlen hodd
    by_cases htail : w.support.tail.Nodup
    · have hl3 : 3 ≤ w.length := by
        rcases hodd with ⟨m, hm⟩
        by_cases h1 : w.length = 1
        · have hadj := w.adj_getVert_succ (i := 0) (by omega)
          have h0 : w.getVert 0 = v := w.getVert_zero
          have h1v : w.getVert 1 = v := by rw [← h1]; exact w.getVert_length
          rw [h0, h1v] at hadj; exact absurd rfl hadj.ne
        · omega
      refine ⟨v, w, ?_, hodd⟩
      have hne : w ≠ SimpleGraph.Walk.nil := by intro h; subst h; simp at hl3
      have htrail : w.IsTrail := by
        rw [SimpleGraph.Walk.isTrail_def, List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        change w.edges[i] = w.edges[j] at heq
        rw [walk_edges_getElem w i hi, walk_edges_getElem w j hj, Sym2.eq_iff] at heq
        rw [SimpleGraph.Walk.length_edges] at hi hj
        have htail_inj : ∀ a b : ℕ, a < w.length → b < w.length →
            w.getVert (a + 1) = w.getVert (b + 1) → a = b := by
          intro a b ha hb hval
          have ha' : a < w.support.tail.length := by
            rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
          have hb' : b < w.support.tail.length := by
            rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
          have h1 : w.support.tail[a] = w.getVert (a + 1) := by
            rw [List.getElem_tail]
            exact (SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)).symm
          have h2 : w.support.tail[b] = w.getVert (b + 1) := by
            rw [List.getElem_tail]
            exact (SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)).symm
          have hinj := List.nodup_iff_injective_getElem.mp htail
          exact congrArg Fin.val (@hinj ⟨a, ha'⟩ ⟨b, hb'⟩ (by
            change w.support.tail[a] = w.support.tail[b]; rw [h1, h2, hval]))
        have hget0 : w.getVert 0 = w.getVert w.length := by
          rw [w.getVert_zero, w.getVert_length]
        apply Fin.ext
        rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact htail_inj i j hi hj h2
        · exfalso
          have hnorm : ∀ a : ℕ, a < w.length →
              ∃ a' < w.length, w.getVert (a' + 1) = w.getVert a := by
            intro a ha
            by_cases ha0 : a = 0
            · refine ⟨w.length - 1, by omega, ?_⟩
              rw [show w.length - 1 + 1 = w.length by omega, ← hget0, ha0]
            · refine ⟨a - 1, by omega, ?_⟩
              rw [show a - 1 + 1 = a by omega]
          obtain ⟨i', hi', hvi'⟩ := hnorm i hi
          obtain ⟨j', hj', hvj'⟩ := hnorm j hj
          have ha : i' = j := htail_inj i' j hi' hj (hvi'.trans h1)
          have hb : i = j' := htail_inj i j' hi hj' (h2.trans hvj'.symm)
          by_cases hi0 : i = 0
          · have hi'_eq : i' = w.length - 1 := htail_inj i' (w.length - 1) hi' (by omega) (by
              rw [hvi', hi0, show w.length - 1 + 1 = w.length by omega, ← hget0])
            have hj0 : j ≠ 0 := by omega
            have hj'_eq : j' = j - 1 := htail_inj j' (j - 1) hj' (by omega) (by
              rw [hvj', show j - 1 + 1 = j by omega])
            omega
          · have hi'_eq : i' = i - 1 := htail_inj i' (i - 1) hi' (by omega) (by
              rw [hvi', show i - 1 + 1 = i by omega])
            by_cases hj0 : j = 0
            · have hj'_eq : j' = w.length - 1 := htail_inj j' (w.length - 1) hj' (by omega) (by
                rw [hvj', hj0, show w.length - 1 + 1 = w.length by omega, ← hget0])
              omega
            · have hj'_eq : j' = j - 1 := htail_inj j' (j - 1) hj' (by omega) (by
                rw [hvj', show j - 1 + 1 = j by omega])
              omega
      exact ⟨⟨htrail, hne⟩, htail⟩
    · rw [List.nodup_iff_injective_getElem] at htail
      unfold Function.Injective at htail
      push Not at htail
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq_val, hne_idx⟩ := htail
      have hne_ij : i ≠ j := fun h => hne_idx (Fin.ext h)
      wlog hij : i < j generalizing i j
      · exact this j hj i hi heq_val.symm (fun h => hne_idx h.symm) hne_ij.symm (by omega)
      rw [List.length_tail, SimpleGraph.Walk.length_support] at hi hj
      have hgi : w.getVert (i + 1) = w.support.tail[i] := by
        rw [List.getElem_tail]
        exact SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)
      have hgj : w.getVert (j + 1) = w.support.tail[j] := by
        rw [List.getElem_tail]
        exact SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)
      have hv_eq : w.getVert (i + 1) = w.getVert (j + 1) := by rw [hgi, hgj]; exact heq_val
      obtain ⟨A, BC, hA_len, hABC_len, hBC_get⟩ := exists_split_walk w (i + 1) (by omega)
      obtain ⟨B, C, hB_len, hBC_len, _⟩ := exists_split_walk BC (j - i) (by omega)
      have hmid_eq : BC.getVert (j - i) = w.getVert (i + 1) := by
        rw [hBC_get (j - i)]
        have : i + 1 + (j - i) = j + 1 := by omega
        rw [this, hv_eq]
      let B' : G.Walk (w.getVert (i + 1)) (w.getVert (i + 1)) := B.copy rfl hmid_eq
      let AC : G.Walk v v := A.append (C.copy hmid_eq rfl)
      have hB'_len : B'.length = j - i := by simpa [B'] using hB_len
      have hAC_len : AC.length = w.length - (j - i) := by
        simp only [AC, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy]
        omega
      have hlt_B : B'.length < n := by omega
      have hlt_AC : AC.length < n := by omega
      by_cases hBo : Odd B'.length
      · exact ih B'.length hlt_B B' rfl hBo
      · have hACo : Odd AC.length := by
          rcases hodd with ⟨m, hm⟩
          rw [Nat.not_odd_iff_even] at hBo
          rcases hBo with ⟨r, hr⟩
          exact ⟨m - r, by omega⟩
        exact ih AC.length hlt_AC AC rfl hACo

private lemma exists_odd_cycle_of_not_bipartite {k : ℕ} {G : SimpleGraph (Fin k)}
    (hNB : ¬ G.IsBipartite) :
    ∃ (v : Fin k) (c : G.Walk v v), c.IsCycle ∧ Odd c.length := by
  obtain ⟨v, w, hodd⟩ := exists_odd_closed_walk_of_not_bipartite hNB
  exact exists_odd_cycle_of_odd_closed_walk w.length w rfl hodd

lemma containsTriangle_of_not_bip_even_5 {G : SimpleGraph (Fin 5)}
    (hNB : ¬ G.IsBipartite) (hEven : Even G.edgeSet.ncard) :
    ContainsTriangle G := by
  by_contra hntri
  obtain ⟨v, c, hcyc, hodd⟩ := exists_odd_cycle_of_not_bipartite hNB
  have hle5 : c.length ≤ 5 := by
    have hnod : c.support.tail.Nodup := hcyc.support_nodup
    have hlen_t : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have := hnod.length_le_card
    rw [hlen_t, Fintype.card_fin] at this
    exact this
  have hge3 : 3 ≤ c.length := hcyc.three_le_length
  have hne3 : c.length ≠ 3 := fun h3 =>
    hntri (containsTriangle_of_odd_closed_walk_length_three h3)
  have hlen5 : c.length = 5 := by rcases hodd with ⟨m, hm⟩; omega
  let f : Fin 5 → Fin 5 := fun i => c.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (cycle_getVert_injOn_Ico hcyc (by omega) (by omega) hij)
  have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
  have hadj_cyc : ∀ i : Fin 5, G.Adj (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have h := c.adj_getVert_succ (i := i.val) (by omega)
    dsimp [f]
    by_cases h4 : i.val = 4
    · have : (i.val + 1) % 5 = 0 := by omega
      rw [this, c.getVert_zero]
      have heq : c.getVert (i.val + 1) = v := by
        rw [show i.val + 1 = c.length by omega]; exact c.getVert_length
      rwa [heq] at h
    · have : (i.val + 1) % 5 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rwa [this]
  have hno_chord : ∀ a b : Fin 5, G.Adj a b → s(a, b) ∈ c.edges.toFinset := by
    intro a b hab
    obtain ⟨i, rfl⟩ := hfsurj a
    obtain ⟨j, rfl⟩ := hfsurj b
    have hij : i ≠ j := fun h => G.ne_of_adj hab (by rw [h])
    have htri_contra : ∀ p q r : Fin 5, G.Adj p q → G.Adj q r → G.Adj p r → False := by
      intro p q r hpq hqr hpr
      have hpq_ne : p ≠ q := G.ne_of_adj hpq
      have hqr_ne : q ≠ r := G.ne_of_adj hqr
      have hpr_ne : p ≠ r := G.ne_of_adj hpr
      refine hntri ⟨{p, q, r}, ?_, ?_⟩
      · simp [Finset.card_insert_of_notMem, hpq_ne, hqr_ne, hpr_ne]
      · intro x y hxy
        rw [cliqueOn_adj] at hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
        rcases hxy.2.1 with rfl | rfl | rfl <;> rcases hxy.2.2 with rfl | rfl | rfl
        all_goals first | exact absurd rfl hxy.1 | exact hpq | exact hpq.symm | exact hqr | exact hqr.symm | exact hpr | exact hpr.symm
    have hmem_edge : ∀ t : Fin 5,
        s(f t, f ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) ∈ c.edges.toFinset := by
      intro t
      rw [List.mem_toFinset]
      have h1 : c.edges[t.val]'(by rw [SimpleGraph.Walk.length_edges]; omega) =
          s(c.getVert t.val, c.getVert (t.val + 1)) :=
        walk_edges_getElem c t.val (by rw [SimpleGraph.Walk.length_edges]; omega)
      have ht_mem : s(c.getVert t.val, c.getVert (t.val + 1)) ∈ c.edges := by
        rw [← h1]; exact List.getElem_mem _
      dsimp [f]
      by_cases h4 : t.val = 4
      · have hm : (t.val + 1) % 5 = 0 := by omega
        rw [hm, c.getVert_zero]
        have heq : c.getVert (t.val + 1) = v := by
          rw [show t.val + 1 = c.length by omega]; exact c.getVert_length
        rwa [heq] at ht_mem
      · have hm : (t.val + 1) % 5 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hm]
    have hcyc01 := hadj_cyc 0
    have hcyc12 := hadj_cyc 1
    have hcyc23 := hadj_cyc 2
    have hcyc34 := hadj_cyc 3
    have hcyc40 := hadj_cyc 4
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals first
      | exact hmem_edge 0
      | exact by rw [Sym2.eq_swap]; exact hmem_edge 0
      | exact hmem_edge 1
      | exact by rw [Sym2.eq_swap]; exact hmem_edge 1
      | exact hmem_edge 2
      | exact by rw [Sym2.eq_swap]; exact hmem_edge 2
      | exact hmem_edge 3
      | exact by rw [Sym2.eq_swap]; exact hmem_edge 3
      | exact hmem_edge 4
      | exact by rw [Sym2.eq_swap]; exact hmem_edge 4
      | exact (htri_contra (f 0) (f 1) (f 2) hcyc01 hcyc12 hab).elim
      | exact (htri_contra (f 0) (f 1) (f 2) hcyc01 hcyc12 hab.symm).elim
      | exact (htri_contra (f 1) (f 2) (f 3) hcyc12 hcyc23 hab).elim
      | exact (htri_contra (f 1) (f 2) (f 3) hcyc12 hcyc23 hab.symm).elim
      | exact (htri_contra (f 2) (f 3) (f 4) hcyc23 hcyc34 hab).elim
      | exact (htri_contra (f 2) (f 3) (f 4) hcyc23 hcyc34 hab.symm).elim
      | exact (htri_contra (f 3) (f 4) (f 0) hcyc34 hcyc40 hab).elim
      | exact (htri_contra (f 3) (f 4) (f 0) hcyc34 hcyc40 hab.symm).elim
      | exact (htri_contra (f 4) (f 0) (f 1) hcyc40 hcyc01 hab).elim
      | exact (htri_contra (f 4) (f 0) (f 1) hcyc40 hcyc01 hab.symm).elim
  have hedge_eq : G.edgeSet = (c.edges.toFinset : Set (Sym2 (Fin 5))) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with | _ a b =>
      exact hno_chord a b (by simpa [SimpleGraph.mem_edgeSet] using he)
    · intro he
      rw [Finset.mem_coe, List.mem_toFinset] at he
      exact c.edges_subset_edgeSet he
  have hncard : G.edgeSet.ncard = 5 := by
    rw [hedge_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hcyc.edges_nodup,
      SimpleGraph.Walk.length_edges, hlen5]
  rw [hncard] at hEven
  obtain ⟨r, hr⟩ := hEven
  omega

private lemma card_le_sum_choose_components {T : Finset (Sym2 (Fin 5))}
    (hTsub : T ⊆ allEdges 5)
    [Fintype (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).ConnectedComponent] :
    T.card ≤ ∑ c : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).ConnectedComponent,
      Nat.choose c.supp.ncard 2 := by
  let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  let ec (c : G.ConnectedComponent) : Finset (Sym2 (Fin 5)) :=
    T.filter (fun e => e.out.1 ∈ c.supp)
  have hT_card_sum : T.card = ∑ c : G.ConnectedComponent, (ec c).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ec, Finset.mem_filter]
      exact ⟨fun he => ⟨G.connectedComponentMk e.out.1, he, by simp⟩, fun ⟨_, he, _⟩ => he⟩
    · intro c1 _ c2 _ hne
      refine Finset.disjoint_left.mpr ?_
      intro e he1 he2
      simp only [ec, Finset.mem_filter] at he1 he2
      exact hne ((SimpleGraph.ConnectedComponent.mem_supp_iff c1 e.out.1).mp he1.2 |>.symm.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff c2 e.out.1).mp he2.2))
  have hec_le : ∀ c : G.ConnectedComponent, (ec c).card ≤ Nat.choose c.supp.ncard 2 := by
    intro c
    let Sc : Finset (Fin 5) := Finset.univ.filter (fun x : Fin 5 => x ∈ c.supp)
    have hSc_card : Sc.card = c.supp.ncard := by
      have hEq : (Sc : Set (Fin 5)) = c.supp := by ext x; simp [Sc]
      rw [← Set.ncard_coe_finset, hEq]
    have hsub_pair : ec c ⊆ Sc.offDiag.image Sym2.mk.uncurry := by
      intro e he
      simp only [ec, Finset.mem_filter] at he
      have hne := edge_ne_of_mem_allEdges_5 (hTsub he.1)
      have hadj : G.Adj e.out.1 e.out.2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [sym2_out_eq e]; exact he.1, hne⟩
      have h2 : e.out.2 ∈ c.supp := by
        have h1s : e.out.1 ∈ c.supp := he.2
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1s ⊢
        exact (SimpleGraph.ConnectedComponent.sound hadj.reachable.symm).trans h1s
      refine Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
        Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hne⟩,
        by simp [Function.uncurry, sym2_out_eq e]⟩
    calc (ec c).card ≤ (Sc.offDiag.image Sym2.mk.uncurry).card := Finset.card_le_card hsub_pair
      _ = Nat.choose Sc.card 2 := Sym2.card_image_offDiag Sc
      _ = Nat.choose c.supp.ncard 2 := by rw [hSc_card]
  calc T.card = ∑ c : G.ConnectedComponent, (ec c).card := hT_card_sum
    _ ≤ ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 :=
        Finset.sum_le_sum (fun c _ => hec_le c)

private lemma card_le_six_of_graphRank_eq_three {T : Finset (Sym2 (Fin 5))}
    (hTsub : T ⊆ allEdges 5)
    (hr : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 3) :
    T.card ≤ 6 := by
  let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) = 3 := by
    rw [← graphRank_eq_sum_component_sizes G]; exact hr
  have hcomp_bound : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 4 := by
    intro c
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
      (by intro d _; exact Nat.zero_le _) (Finset.mem_univ c)
    rw [hsum] at hs; omega
  have h1 : T.card ≤ ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 :=
    card_le_sum_choose_components hTsub
  have hch : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → Nat.choose m 2 ≤ 2 * (m - 1) := by
    intro m hm1 hm4; rcases m with _ | _ | _ | _ | _ | m <;> (try omega) <;> norm_num [Nat.choose]
  have h2 : ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2
      ≤ ∑ c : G.ConnectedComponent, 2 * (c.supp.ncard - 1) :=
    Finset.sum_le_sum (fun c _ => hch _ c.nonempty_supp.ncard_pos (hcomp_bound c))
  rw [← Finset.mul_sum, hsum] at h2
  exact h1.trans h2

set_option maxHeartbeats 1000000 in
lemma card_rank3_even_nonbip_5_le :
    (((allEdges 5).powerset.filter (fun T : Finset (Sym2 (Fin 5)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧
        Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 3))).card ≤ 75 := by
  let triPlus1 : Finset (Finset (Sym2 (Fin 5))) :=
    (triangles 5).biUnion (fun S =>
      ((allEdges 5) \ triangleEdgeSet S).image (fun e => insert e (triangleEdgeSet S)))
  let k4Fam : Finset (Finset (Sym2 (Fin 5))) :=
    (Finset.univ : Finset (Fin 5)).image (fun v =>
      (allEdges 5).filter (fun e => v ∉ e))
  have hsub : ((allEdges 5).powerset.filter (fun T : Finset (Sym2 (Fin 5)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧
        Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 3))
      ⊆ triPlus1 ∪ k4Fam := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp hT'.1
    set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
    have hNB : ¬ G.IsBipartite := hT'.2.1
    have hEvenT : Even T.card := hT'.2.2.1
    have hrank : graphRank G = 3 := hT'.2.2.2
    have hEvenG : Even G.edgeSet.ncard := by
      rwa [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]
    obtain ⟨S, hScard, hSclique⟩ := containsTriangle_of_not_bip_even_5 hNB hEvenG
    have htri_sub : triangleEdgeSet S ⊆ T := by
      intro e he
      rw [triangleEdgeSet, Finset.mem_image] at he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
      rw [Finset.mem_offDiag] at hxy
      exact mem_of_fromEdgeSet_adj (hSclique (by simp [cliqueOn_adj, hxy.1, hxy.2.1, hxy.2.2]))
    have hT_ge3 : 3 ≤ T.card :=
      (triangleEdgeSet_card hScard).symm.trans_le (Finset.card_le_card htri_sub)
    have hT_ge4 : 4 ≤ T.card := by obtain ⟨r, hr⟩ := hEvenT; omega
    haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hsum := graphRank_eq_sum_component_sizes G
    rw [hrank] at hsum
    have hcomp_bound : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 4 := by
      intro c
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
        (by intro d _; exact Nat.zero_le _) (Finset.mem_univ c)
      rw [← hsum] at hs; omega
    have hT_le6 : T.card ≤ 6 := card_le_six_of_graphRank_eq_three hTsub hrank
    have hT_4_or_6 : T.card = 4 ∨ T.card = 6 := by obtain ⟨r, hr⟩ := hEvenT; omega
    rcases hT_4_or_6 with h4 | h6
    · apply Finset.mem_union_left
      have hdiff_card : (T \ triangleEdgeSet S).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card htri_sub
        rw [triangleEdgeSet_card hScard, h4] at this; omega
      obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have he_mem : e ∈ T \ triangleEdgeSet S := by rw [he_eq]; simp
      have he_in_diff : e ∈ allEdges 5 \ triangleEdgeSet S :=
        Finset.mem_sdiff.mpr ⟨hTsub (Finset.mem_sdiff.mp he_mem).1, (Finset.mem_sdiff.mp he_mem).2⟩
      refine Finset.mem_biUnion.mpr ⟨S, mem_triangles.mpr hScard,
        Finset.mem_image.mpr ⟨e, he_in_diff, ?_⟩⟩
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxS
        · exact (Finset.mem_sdiff.mp he_mem).1
        · exact htri_sub hxS
      · intro hx
        by_cases hxS : x ∈ triangleEdgeSet S
        · exact Finset.mem_insert_of_mem hxS
        · have hx' : x ∈ T \ triangleEdgeSet S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
          rw [he_eq, Finset.mem_singleton] at hx'
          rw [hx']; exact Finset.mem_insert_self e _
    · apply Finset.mem_union_right
      have hex_4 : ∃ c : G.ConnectedComponent, c.supp.ncard = 4 := by
        by_contra hno4
        push_neg at hno4
        have hcle3 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 3 := by
          intro c; have := hcomp_bound c; have := hno4 c; omega
        -- Every component has size `≤ 3`, and `∑ m_i = 5` with `∑ (m_i - 1) = 3` forces `(3, 2)` (max `3+1=4 < 6`).
        have hsum_v : ∑ c : G.ConnectedComponent, c.supp.ncard = 5 := by
          have h1 : (∑ c : G.ConnectedComponent, c.supp.ncard)
              = ∑ c : G.ConnectedComponent,
                  (Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)).card := by
            apply Finset.sum_congr rfl; intro c _
            have hEq : c.supp = ((Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) : Set (Fin 5)) := by
              ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
            rw [hEq, Set.ncard_coe_finset]
          rw [h1, ← Finset.card_biUnion]
          · have hu : Finset.univ.biUnion (fun c : G.ConnectedComponent =>
                Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) = Finset.univ := by
              ext x; simp
            rw [hu, Finset.card_univ, Fintype.card_fin]
          · intro c1 _ c2 _ hne
            exact Finset.disjoint_left.mpr (fun x h1 h2 => hne
              ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        have hc_le : ∀ c : G.ConnectedComponent,
            Nat.choose c.supp.ncard 2 ≤ 3 * (c.supp.ncard - 1) / 2 := by
          intro c
          have hp := c.nonempty_supp.ncard_pos
          have h3 := hcle3 c
          rcases hm : c.supp.ncard with _ | _ | _ | _ | m <;> (try omega) <;> norm_num [Nat.choose]
        have h1 : T.card ≤ ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 :=
          card_le_sum_choose_components hTsub
        have h2 : 2 * ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2
            ≤ ∑ c : G.ConnectedComponent, 3 * (c.supp.ncard - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun c _ => ?_)
          have := hc_le c; omega
        have h3sum : ∑ c : G.ConnectedComponent, 3 * (c.supp.ncard - 1) = 9 := by
          rw [← Finset.mul_sum, ← hsum]; norm_num
        rw [h3sum] at h2
        have h12 : 2 * T.card ≤ 9 := (Nat.mul_le_mul_left 2 h1).trans h2
        omega
      obtain ⟨c0, hc0⟩ := hex_4
      have hrest_zero : ∀ c : G.ConnectedComponent, c ≠ c0 → c.supp.ncard = 1 := by
        intro c hcne
        have hdec := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
          (fun d => d.supp.ncard - 1) (Finset.mem_univ c0)
        rw [← hsum, hc0] at hdec
        have hsum0 : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
            (d.supp.ncard - 1) = 0 := by omega
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
          hsum0 c (Finset.mem_erase.mpr ⟨hcne, Finset.mem_univ c⟩)
        have hpos := c.nonempty_supp.ncard_pos
        omega
      have hex_v : ∃ v : Fin 5, v ∉ c0.supp := by
        by_contra hall; push_neg at hall
        have hEq : c0.supp = Set.univ := Set.eq_univ_iff_forall.mpr hall
        rw [hEq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc0; omega
      obtain ⟨v, hv⟩ := hex_v
      have hv_no : ∀ e ∈ T, v ∉ e := by
        intro e he hve
        have hne := edge_ne_of_mem_allEdges_5 (hTsub he)
        have hadj : G.Adj e.out.1 e.out.2 := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rwa [sym2_out_eq e], hne⟩
        have hve' : v = e.out.1 ∨ v = e.out.2 := by
          rw [← sym2_out_eq e] at hve; exact Sym2.mem_iff.mp hve
        have hcc_ne : G.connectedComponentMk v ≠ c0 := fun h =>
          hv ((SimpleGraph.ConnectedComponent.mem_supp_iff c0 v).mpr h)
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hrest_zero _ hcc_ne)
        have hvx : v = x := by
          have : v ∈ (G.connectedComponentMk v).supp := by simp
          simpa [hx] using this
        rcases hve' with rfl | rfl
        · have : e.out.2 ∈ (G.connectedComponentMk e.out.1).supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
          have : e.out.2 = x := by simpa [hx] using this
          exact hne (hvx.trans this.symm)
        · have : e.out.1 ∈ (G.connectedComponentMk e.out.2).supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            exact SimpleGraph.ConnectedComponent.sound hadj.reachable
          have : e.out.1 = x := by simpa [hx] using this
          exact hne (this.trans hvx.symm)
      refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
      have hsub_v : T ⊆ (allEdges 5).filter (fun e => v ∉ e) :=
        fun e he => Finset.mem_filter.mpr ⟨hTsub he, hv_no e he⟩
      have hcard_v : ((allEdges 5).filter (fun e => v ∉ e)).card = 6 := by
        have hEq : (allEdges 5).filter (fun e => v ∉ e)
            = (Finset.univ.erase v).offDiag.image Sym2.mk.uncurry := by
          ext e
          induction e using Sym2.ind with | _ a b =>
          simp only [Finset.mem_filter, mem_allEdges, Sym2.mk_isDiag_iff, Sym2.mem_iff,
            not_or, Finset.mem_image, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ,
            and_true, Function.uncurry]
          constructor
          · rintro ⟨hne, hva, hvb⟩
            exact ⟨(a, b), ⟨Ne.symm hva, Ne.symm hvb, hne⟩, rfl⟩
          · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, heq⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hxy, Ne.symm hx, Ne.symm hy⟩
            · exact ⟨hxy.symm, Ne.symm hy, Ne.symm hx⟩
        rw [hEq, Sym2.card_image_offDiag, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin]
        norm_num [Nat.choose]
      exact (Finset.eq_of_subset_of_card_le hsub_v (by omega)).symm
  have hcard1 : triPlus1.card ≤ 70 := by
    calc triPlus1.card
        ≤ ∑ S ∈ triangles 5, (((allEdges 5) \ triangleEdgeSet S).image
            (fun e => insert e (triangleEdgeSet S))).card := Finset.card_biUnion_le
      _ ≤ ∑ S ∈ triangles 5, ((allEdges 5) \ triangleEdgeSet S).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ _S ∈ triangles 5, 7 := by
          apply Finset.sum_congr rfl; intro S hS
          have h := Finset.card_sdiff_add_card_eq_card (triangleEdgeSet_subset_allEdges S)
          rw [triangleEdgeSet_card (mem_triangles.mp hS), card_allEdges_5] at h; omega
      _ = 70 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have htri_card : (triangles 5).card = 10 := by
            have hEq : triangles 5 = (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
              ext S; simp [triangles, mem_triangles]
            rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            norm_num [Nat.choose]
          rw [htri_card]; norm_num
  have hcard2 : k4Fam.card ≤ 5 := by
    calc k4Fam.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
      _ = 5 := by rw [Finset.card_univ, Fintype.card_fin]
  calc _ ≤ (triPlus1 ∪ k4Fam).card := Finset.card_le_card hsub
    _ ≤ triPlus1.card + k4Fam.card := Finset.card_union_le _ _
    _ ≤ 70 + 5 := Nat.add_le_add hcard1 hcard2
    _ = 75 := by norm_num

set_option maxHeartbeats 1000000 in
private lemma nonBipEvenSum_k5_le {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations 5 γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    nonBipEvenSum μ R ≤ (75 * M + 1024 * M ^ 2) * tau μ R := by
  let NB : Finset (Finset (Sym2 (Fin 5))) := (allEdges 5).powerset.filter (fun T =>
    ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧ Even T.card)
  let NB3 : Finset (Finset (Sym2 (Fin 5))) := NB.filter (fun T =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 3)
  let NB4 : Finset (Finset (Sym2 (Fin 5))) := NB.filter (fun T =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have hEq_sum : nonBipEvenSum μ R = ∑ T ∈ NB, eventProb μ (BadAll R T) := by
    unfold nonBipEvenSum; rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl; intro T hT
    exact (eventProb_BadAll_eq_pGraph (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)).symm
  have hpart : NB = NB3 ∪ NB4 := by
    ext T
    simp only [Finset.mem_union, NB3, NB4, Finset.mem_filter]
    constructor
    · intro hT
      have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
      have hNB : ¬ G.IsBipartite := (Finset.mem_filter.mp hT).2.1
      have hEvenT : Even T.card := (Finset.mem_filter.mp hT).2.2
      have hEvenG : Even G.edgeSet.ncard := by
        rwa [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]
      have htri : ContainsTriangle G := containsTriangle_of_not_bip_even_5 hNB hEvenG
      have hrank_le : graphRank G ≤ 4 := by
        have := graphRank_le_pred_card (k := 5) (by omega) G; omega
      have hrank_ge3 : 3 ≤ graphRank G := by
        obtain ⟨S, hScard, hSclique⟩ := htri
        have htri_sub : triangleEdgeSet S ⊆ T := by
          intro e he
          rw [triangleEdgeSet, Finset.mem_image] at he
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
          rw [Finset.mem_offDiag] at hxy
          exact mem_of_fromEdgeSet_adj
            (hSclique (by simp [cliqueOn_adj, hxy.1, hxy.2.1, hxy.2.2]))
        have hT_ge4 : 4 ≤ T.card := by
          have h3 := (triangleEdgeSet_card hScard).symm.trans_le (Finset.card_le_card htri_sub)
          obtain ⟨r, hr⟩ := hEvenT; omega
        by_contra hlt3
        haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
        have hsum := graphRank_eq_sum_component_sizes G
        have hcle3 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 3 := by
          intro c
          have hs := Finset.single_le_sum (s := Finset.univ)
            (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
            (by intro d _; exact Nat.zero_le _) (Finset.mem_univ c)
          omega
        -- Max edges when `∑ (m_i - 1) ≤ 2` is `3` (from `(3,1,1)` → `3`, `(2,2,1)` → `2`, etc.)
        have hmax : ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 ≤ 3 := by
          have hsum2 : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) ≤ 2 := by omega
          by_cases hex3 : ∃ c0 : G.ConnectedComponent, c0.supp.ncard = 3
          · obtain ⟨c0, hc0⟩ := hex3
            have hdec := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
              (fun d => d.supp.ncard - 1) (Finset.mem_univ c0)
            rw [hc0] at hdec
            have hrest0 : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
                (d.supp.ncard - 1) = 0 := by omega
            have hdec2 := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
              (fun d => Nat.choose d.supp.ncard 2) (Finset.mem_univ c0)
            rw [← hdec2, hc0]
            have hsum_c : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
                Nat.choose d.supp.ncard 2 = 0 := by
              apply Finset.sum_eq_zero; intro d hd
              have hd0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest0 d hd
              have hpos := d.nonempty_supp.ncard_pos
              have : d.supp.ncard = 1 := by omega
              rw [this]; norm_num [Nat.choose]
            rw [hsum_c]; norm_num [Nat.choose]
          · push_neg at hex3
            have hle2 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 2 := by
              intro c; have := hcle3 c; have := hex3 c; omega
            have hch : ∀ m : ℕ, 1 ≤ m → m ≤ 2 → Nat.choose m 2 ≤ m - 1 := by
              intro m h1 h2
              rcases m with _ | _ | _ | m <;> (try omega) <;> norm_num [Nat.choose]
            exact (Finset.sum_le_sum (fun c _ => hch _ c.nonempty_supp.ncard_pos (hle2 c))).trans
              (by omega)
        have := (card_le_sum_choose_components hTsub).trans hmax
        omega
      have : graphRank G = 3 ∨ graphRank G = 4 := by omega
      rcases this with h3 | h4
      · exact Or.inl ⟨hT, h3⟩
      · exact Or.inr ⟨hT, h4⟩
    · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
  have hdisj : Disjoint NB3 NB4 := by
    refine Finset.disjoint_left.mpr ?_
    intro T h3 h4
    have e3 := (Finset.mem_filter.mp h3).2
    have e4 := (Finset.mem_filter.mp h4).2
    omega
  rw [hEq_sum, hpart, Finset.sum_union hdisj]
  have hs3 : ∑ T ∈ NB3, eventProb μ (BadAll R T) ≤ 75 * M * tau μ R := by
    have hpt : ∀ T ∈ NB3, eventProb μ (BadAll R T) ≤ M * tau μ R := by
      intro T hT
      have hNB_mem := (Finset.mem_filter.mp hT).1
      have hrank3 := (Finset.mem_filter.mp hT).2
      have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp (Finset.mem_filter.mp hNB_mem).1
      have hEvenG : Even (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).edgeSet.ncard := by
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]
        exact (Finset.mem_filter.mp hNB_mem).2.2
      have htri := containsTriangle_of_not_bip_even_5 (Finset.mem_filter.mp hNB_mem).2.1 hEvenG
      rw [eventProb_BadAll_eq_pGraph hTsub]
      have hbd := odd_reduction_of_containsTriangle hμ hM0 hM htri
      rw [hrank3] at hbd
      simpa using hbd
    have hcard : NB3.card ≤ 75 :=
      (Finset.card_le_card (fun T hT => by
        have h1 := Finset.mem_filter.mp hT
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨h2.1, h2.2.1, h2.2.2, h1.2⟩)).trans card_rank3_even_nonbip_5_le
    calc ∑ T ∈ NB3, eventProb μ (BadAll R T)
        ≤ ∑ _T ∈ NB3, (M * tau μ R) := Finset.sum_le_sum hpt
      _ = (NB3.card : ℝ) * (M * tau μ R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 75 * (M * tau μ R) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hM0 htau0)
      _ = 75 * M * tau μ R := by ring
  have hs4 : ∑ T ∈ NB4, eventProb μ (BadAll R T) ≤ 1024 * M ^ 2 * tau μ R := by
    have hpt : ∀ T ∈ NB4, eventProb μ (BadAll R T) ≤ M ^ 2 * tau μ R := by
      intro T hT
      have hNB_mem := (Finset.mem_filter.mp hT).1
      have hrank4 := (Finset.mem_filter.mp hT).2
      have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp (Finset.mem_filter.mp hNB_mem).1
      have hEvenG : Even (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).edgeSet.ncard := by
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]
        exact (Finset.mem_filter.mp hNB_mem).2.2
      have htri := containsTriangle_of_not_bip_even_5 (Finset.mem_filter.mp hNB_mem).2.1 hEvenG
      rw [eventProb_BadAll_eq_pGraph hTsub]
      have hbd := odd_reduction_of_containsTriangle hμ hM0 hM htri
      rw [hrank4] at hbd
      simpa using hbd
    have hcard : NB4.card ≤ 1024 :=
      (Finset.card_le_card (fun T hT => (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1)).trans
        card_powerset_allEdges_5.le
    calc ∑ T ∈ NB4, eventProb μ (BadAll R T)
        ≤ ∑ _T ∈ NB4, (M ^ 2 * tau μ R) := Finset.sum_le_sum hpt
      _ = (NB4.card : ℝ) * (M ^ 2 * tau μ R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1024 * (M ^ 2 * tau μ R) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (sq_nonneg M) htau0)
      _ = 1024 * M ^ 2 * tau μ R := by ring
  linarith

/-! ### Section 2: Odd cyclic bipartite graphs on `Fin 5` (`4 M ω` bound) -/

private noncomputable def fourVerts (C : SimpleGraph (Fin 5)) : Finset (Fin 5) :=
  Finset.univ.filter (fun u => ∃ w, C.Adj u w)

private lemma mem_fourVerts_of_edge {C : SimpleGraph (Fin 5)} {e : Sym2 (Fin 5)}
    (he : e ∈ fourEdgeFinset C) {x : Fin 5} (hx : x ∈ e) : x ∈ fourVerts C := by
  simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at he
  induction e using Sym2.ind with | _ a b =>
  have hab : C.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
  simp only [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hab.symm⟩

private lemma card_fourVerts_of_isFourCycleGraph {C : SimpleGraph (Fin 5)}
    (hC : IsFourCycleGraph C) : (fourVerts C).card = 4 := by
  obtain ⟨e, he, hiff, hsurj⟩ := hC
  have hEq : fourVerts C = Finset.univ.image e := by
    ext u
    simp only [fourVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨w, huw⟩
      obtain ⟨i, _, hi, _⟩ := hsurj u w huw
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨e ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, (hiff _ _).mpr ?_⟩
      left; rfl
  rw [hEq, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]

private lemma exists_unique_outside_fourCycle {C : SimpleGraph (Fin 5)}
    (hC : IsFourCycleGraph C) : ∃! v : Fin 5, v ∉ fourVerts C := by
  have hc : (Finset.univ \ fourVerts C).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (fourVerts C))
    rw [card_fourVerts_of_isFourCycleGraph hC, Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
  refine ⟨v, ?_, ?_⟩
  · have : v ∈ Finset.univ \ fourVerts C := by rw [hv]; simp
    exact (Finset.mem_sdiff.mp this).2
  · intro w hw
    have : w ∈ Finset.univ \ fourVerts C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
    rw [hv, Finset.mem_singleton] at this
    exact this

private lemma pendant_edge_integration_le {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 5 γ)
    {u v : Fin 5} (huv : u ≠ v) {M : ℝ}
    (hM : ∀ a : γ, μ a ≠ 0 → symFcond μ R u v u a ≤ M)
    (g : (Fin 5 → γ) → ℝ)
    (hg_nonneg : ∀ w, 0 ≤ g w)
    (hg_indep : ∀ (w : Fin 5 → γ) (a : γ), g (Function.update w v a) = g w) :
    (∑ w : Fin 5 → γ, wordWeight μ w * g w * (if edgeBad R w s(u, v) then 1 else 0))
      ≤ M * ∑ w : Fin 5 → γ, wordWeight μ w * g w := by
  let eSplit : (Fin 5 → γ) ≃ ({x : Fin 5 // x ≠ v} → γ) × γ :=
    { toFun := fun w => (fun x => w x.val, w v)
      invFun := fun ⟨wr, a⟩ x => if hx : x = v then a else wr ⟨x, hx⟩
      left_inv := fun w => by funext x; by_cases hx : x = v <;> simp [hx]
      right_inv := fun ⟨wr, a⟩ => by
        apply Prod.ext
        · funext ⟨x, hx⟩; simp [hx]
        · simp }
  have hwt : ∀ (wr : {x : Fin 5 // x ≠ v} → γ) (a : γ),
      wordWeight μ (eSplit.symm (wr, a))
        = (∏ x : {x : Fin 5 // x ≠ v}, μ (wr x)) * μ a := by
    intro wr a
    unfold wordWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    have hv : eSplit.symm (wr, a) v = a := by simp [eSplit]
    rw [hv, mul_comm]
    congr 1; symm
    refine Finset.prod_bij (fun (x : {x : Fin 5 // x ≠ v}) _ => x.val) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩
    · intro x _ y _ h; exact Subtype.ext h
    · intro y hy; exact ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩
    · intro x _; simp [eSplit, x.property]
  have hLHS : (∑ w : Fin 5 → γ, wordWeight μ w * g w * (if edgeBad R w s(u, v) then 1 else 0))
      = ∑ wr : {x : Fin 5 // x ≠ v} → γ,
          (∏ x : {x : Fin 5 // x ≠ v}, μ (wr x)) * g (eSplit.symm (wr, wr ⟨u, huv⟩))
            * ∑ a : γ, μ a * (if edgeBad R (eSplit.symm (wr, a)) s(u, v) then 1 else 0) := by
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro wr _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    have hupd : eSplit.symm (wr, a) = Function.update (eSplit.symm (wr, wr ⟨u, huv⟩)) v a := by
      funext x; by_cases hx : x = v <;> simp [eSplit, Function.update, hx]
    rw [hwt wr a, hupd, hg_indep, ← hupd]; ring
  have hRHS : (∑ w : Fin 5 → γ, wordWeight μ w * g w)
      = ∑ wr : {x : Fin 5 // x ≠ v} → γ,
          (∏ x : {x : Fin 5 // x ≠ v}, μ (wr x)) * g (eSplit.symm (wr, wr ⟨u, huv⟩)) := by
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro wr _
    have hconst : ∀ a : γ,
        wordWeight μ (eSplit.symm (wr, a)) * g (eSplit.symm (wr, a))
          = (∏ x : {x : Fin 5 // x ≠ v}, μ (wr x)) * g (eSplit.symm (wr, wr ⟨u, huv⟩)) * μ a := by
      intro a
      have hupd : eSplit.symm (wr, a) = Function.update (eSplit.symm (wr, wr ⟨u, huv⟩)) v a := by
        funext x; by_cases hx : x = v <;> simp [eSplit, Function.update, hx]
      rw [hwt wr a, hupd, hg_indep]; ring
    rw [Finset.sum_congr rfl (fun a _ => hconst a), ← Finset.mul_sum, hμ.2, mul_one]
  rw [hLHS, hRHS, Finset.mul_sum]
  apply Finset.sum_le_sum; intro wr _
  by_cases hprod0 : ∏ x : {x : Fin 5 // x ≠ v}, μ (wr x) = 0
  · simp [hprod0]
  · have hmu_u : μ (wr ⟨u, huv⟩) ≠ 0 := by
      intro h0
      apply hprod0
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨u, huv⟩) h0
    have hinner : (∑ a : γ, μ a * (if edgeBad R (eSplit.symm (wr, a)) s(u, v) then 1 else 0))
        = symFcond μ R u v u (wr ⟨u, huv⟩) := by
      rw [← edgeBad_condWeight_eq μ hμ R huv hmu_u]
      apply Finset.sum_congr rfl; intro a _
      congr 1
      have hEq := edgeBad_mk_iff_sym R (eSplit.symm (wr, a)) huv
      have hu : eSplit.symm (wr, a) u = wr ⟨u, huv⟩ := by simp [eSplit, huv]
      have hv : eSplit.symm (wr, a) v = a := by simp [eSplit]
      simp only [BadEdge, hu, hv] at hEq
      by_cases hlt : u < v
      · simp only [if_pos hlt] at hEq ⊢
        by_cases hm : (wr ⟨u, huv⟩, a) ∈ R u v <;> simp [hEq, hm]
      · simp only [if_neg hlt] at hEq ⊢
        by_cases hm : (a, wr ⟨u, huv⟩) ∈ R v u <;> simp [hEq, hm]
    rw [hinner]
    have hcoef_nn : 0 ≤ (∏ x : {x : Fin 5 // x ≠ v}, μ (wr x)) * g (eSplit.symm (wr, wr ⟨u, huv⟩)) :=
      mul_nonneg (Finset.prod_nonneg (fun x _ => hμ.1 _)) (hg_nonneg _)
    have := mul_le_mul_of_nonneg_left (hM _ hmu_u) hcoef_nn
    linarith

set_option maxHeartbeats 1000000 in
private lemma pendant_fourCycle_defect_le {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 5 γ)
    {C : SimpleGraph (Fin 5)} (hC : IsFourCycleGraph C)
    {u v : Fin 5} (hu : u ∈ fourVerts C) (hv : v ∉ fourVerts C)
    {M : ℝ} (hM : ∀ (i j w : Fin 5), i < j → (w = i ∨ w = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j w a ≤ M) :
    let T := insert s(u, v) (fourEdgeFinset C)
    let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
    pbar μ R G - pGraph μ R G ≤ M * omegaComponent μ R C := by
  intro T G
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  have he_all : s(u, v) ∈ allEdges 5 := by rw [mem_allEdges]; simp [Sym2.mk_isDiag_iff, huv]
  have hCsub : fourEdgeFinset C ⊆ allEdges 5 := fourEdgeFinset_subset_allEdges C
  have hTsub : T ⊆ allEdges 5 := Finset.insert_subset he_all hCsub
  have he_notC : s(u, v) ∉ fourEdgeFinset C := fun h => hv (mem_fourVerts_of_edge h (by simp))
  have hC_card : (fourEdgeFinset C).card = 4 := fourEdgeFinset_card_of_isFourCycleGraph hC
  have hG_eq : G = C ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5))) := by
    apply SimpleGraph.ext; funext a b; apply propext
    rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj]
    simp only [T, Finset.mem_coe, Finset.mem_insert, Set.mem_singleton_iff,
      fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨heq | h, hne⟩
      · exact Or.inr ⟨heq, hne⟩
      · exact Or.inl h
    · rintro (h | ⟨h, hne⟩)
      · exact ⟨Or.inr h, C.ne_of_adj h⟩
      · exact ⟨Or.inl h, hne⟩
  have hG_rank : graphRank G = 4 := by
    have h1 := graphRank_of_isFourCycleGraph hC
    haveI : Fintype C.ConnectedComponent := Fintype.ofFinite _
    haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    -- `C` has 2 components: `fourVerts C` (size 4) and `{v}` (size 1); adding `s(u, v)` merges them.
    obtain ⟨w, huw⟩ := (Finset.mem_filter.mp hu).2
    have hpre : G.Preconnected := by
      intro x y
      have hreach_u : ∀ z : Fin 5, G.Reachable u z := by
        intro z
        by_cases hzv : z = v
        · subst hzv
          exact (SimpleGraph.Adj.reachable (by
            rw [hG_eq, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
            exact Or.inr ⟨rfl, huv⟩))
        · have hzC : z ∈ fourVerts C := by
            by_contra hzn
            have := (exists_unique_outside_fourCycle hC).unique hzn hv
            exact hzv this
          have hCreach : C.Reachable u z := by
            obtain ⟨e, he, hiff, hsurj⟩ := hC
            have hmem : ∀ a ∈ fourVerts C, ∃ i : Fin 4, e i = a := by
              intro a ha; obtain ⟨b, hab⟩ := (Finset.mem_filter.mp ha).2
              obtain ⟨i, _, hi, _⟩ := hsurj a b hab; exact ⟨i, hi.symm⟩
            obtain ⟨i, rfl⟩ := hmem u hu
            obtain ⟨j, rfl⟩ := hmem z hzC
            have hcyc_reach : ∀ a b : Fin 4, cycle4Graph.Reachable a b := by
              intro a b
              have h01 : cycle4Graph.Adj 0 1 := Or.inl (by decide)
              have h12 : cycle4Graph.Adj 1 2 := Or.inl (by decide)
              have h23 : cycle4Graph.Adj 2 3 := Or.inl (by decide)
              have h0 : ∀ x : Fin 4, cycle4Graph.Reachable 0 x := by
                intro x; fin_cases x
                · exact SimpleGraph.Reachable.refl 0
                · exact h01.reachable
                · exact h01.reachable.trans h12.reachable
                · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
              exact (h0 a).symm.trans (h0 b)
            let hom : cycle4Graph →g C := ⟨e, fun {x y} h => (hiff x y).mpr h⟩
            exact (hcyc_reach i j).map hom
          exact hCreach.mono (by rw [hG_eq]; exact le_sup_left)
      exact (hreach_u x).symm.trans (hreach_u y)
    have := graphRank_eq_sum_component_sizes G
    rw [this]
    have huniq : (G.connectedComponentMk u).supp = Set.univ := by
      ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.sound (hpre x u)]
    have hsum1 : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1)
        = (G.connectedComponentMk u).supp.ncard - 1 := by
      have hsing : (Finset.univ : Finset G.ConnectedComponent) = {G.connectedComponentMk u} := by
        ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.sound (hpre x u)
      rw [hsing, Finset.sum_singleton]
    rw [hsum1, huniq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- Every `C.deleteEdges {e} ⊔ edge(u,v)` is a spanning forest of `G`, and conversely.
  let SF : Finset (SimpleGraph (Fin 5)) :=
    (fourEdgeFinset C).image (fun e =>
      (C.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5))))
  have hSF_eq : spanningForests G = SF := by
    apply Finset.ext; intro F
    constructor
    · intro hF
      obtain ⟨hFG, hFacyc, -⟩ := mem_spanningForests.mp hF
      have hFreach := IsSpanningForest.reachable_eq (mem_spanningForests.mp hF)
      have hFrank : graphRank F = 4 := by
        rw [graphRank_eq_of_reachable_eq hFreach, hG_rank]
      have hFcard : F.edgeSet.ncard = 4 := by
        rw [← graphRank_eq_edgeSet_ncard_of_acyclic hFacyc, hFrank]
      have hv_deg : ∃ w, F.Adj v w := by
        have hr : F.Reachable v u := hFreach ▸ (by
          have : G.Adj u v := by
            rw [hG_eq, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
            exact Or.inr ⟨rfl, huv⟩
          exact this.symm.reachable)
        obtain ⟨p⟩ := hr
        cases p with
        | nil => exact absurd rfl huv.symm
        | cons h _ => exact ⟨_, h⟩
      have hvu_F : F.Adj v u := by
        obtain ⟨w, hvw⟩ := hv_deg
        have hvwG : G.Adj v w := hFG hvw
        rw [hG_eq, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at hvwG
        rcases hvwG with hCvw | ⟨heq, _⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, hCvw⟩) hv
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd rfl huv.symm
          · exact hvw
      -- `F \ {s(u,v)}` is a subset of `C` with `3` edges, hence `C.deleteEdges {e}` for some `e ∈ C`.
      let F0 := F.deleteEdges {s(u, v)}
      have hF0_sub : F0 ≤ C := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab
        have hG := hFG hab.1
        rw [hG_eq, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at hG
        rcases hG with hC' | ⟨heq, _⟩
        · exact hC'
        · exact absurd heq hab.2
      have hF0_card : F0.edgeSet.ncard = 3 := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        have hmem : s(u, v) ∈ F.edgeSet := by
          rw [SimpleGraph.mem_edgeSet]; exact hvu_F.symm
        have hsd := Set.ncard_sdiff (s := ({s(u, v)} : Set (Sym2 (Fin 5))))
          (t := F.edgeSet) (by simpa using hmem)
        rw [hsd, Set.ncard_singleton, hFcard]
      have hdiff_ne : (C.edgeSet \ F0.edgeSet).Nonempty := by
        by_contra hne
        have hsub : C.edgeSet ⊆ F0.edgeSet := fun x hx => by
          by_contra hnot; exact hne ⟨x, hx, hnot⟩
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [hC.ncard_edgeSet_eq_four, hF0_card] at this; omega
      obtain ⟨e, heC, heF0⟩ := hdiff_ne
      have hF0_eq : F0 = C.deleteEdges {e} := by
        have hle : F0 ≤ C.deleteEdges {e} := by
          intro a b hab
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hF0_sub hab, fun heq => heF0 ?_⟩
          rw [← heq]; exact (SimpleGraph.mem_edgeSet F0).mp hab
        have hcard_del : (C.deleteEdges {e}).edgeSet.ncard = 3 := by
          rw [SimpleGraph.edgeSet_deleteEdges,
            Set.ncard_sdiff (by simpa using heC), Set.ncard_singleton,
            hC.ncard_edgeSet_eq_four]
        have hedge_eq : F0.edgeSet = (C.deleteEdges {e}).edgeSet := by
          by_contra hne
          have hlt := Set.ncard_lt_ncard
            (Set.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeSet_mono hle, hne⟩)
          omega
        rw [← SimpleGraph.fromEdgeSet_edgeSet F0, ← SimpleGraph.fromEdgeSet_edgeSet (C.deleteEdges {e}), hedge_eq]
      refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩, ?_⟩
      apply SimpleGraph.ext; funext a b; apply propext
      rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, ← hF0_eq]
      simp only [F0, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hab, _⟩ | ⟨heq, _⟩)
        · exact hab
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvu_F.symm
          · exact hvu_F
      · intro hab
        by_cases heq : s(a, b) = s(u, v)
        · exact Or.inr ⟨heq, F.ne_of_adj hab⟩
        · exact Or.inl ⟨hab, heq⟩
    · intro hF
      rw [Finset.mem_image] at hF
      obtain ⟨e, he, rfl⟩ := hF
      have heC : e ∈ C.edgeSet := (Finset.mem_filter.mp he).2
      have hsf := delete_edge_isSpanningForest_of_isFourCycleGraph hC heC
      rw [mem_spanningForests]
      let P := C.deleteEdges {e}
      let F := P ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5)))
      have hFG : F ≤ G := by
        rw [hG_eq]; exact sup_le_sup_right (SimpleGraph.deleteEdges_le _) _
      have hFreach : F.Reachable = G.Reachable := by
        funext x y; apply propext; constructor
        · intro h; exact h.mono hFG
        · intro h
          rw [hG_eq] at h
          obtain ⟨p⟩ := h
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            have hstep : F.Reachable a b := by
              rw [SimpleGraph.sup_adj] at hab
              rcases hab with hCab | heq
              · have hPab : P.Reachable a b := by
                  have h1 : C.Reachable a b := hCab.reachable
                  exact hsf.reachable_eq ▸ h1
                exact hPab.mono le_sup_left
              · exact (SimpleGraph.Adj.reachable (Or.inr heq : F.Adj a b))
            exact hstep.trans ih
      have hFcard : F.edgeSet.ncard = 4 := by
        have hPcard : P.edgeSet.ncard = 3 := by
          rw [SimpleGraph.edgeSet_deleteEdges,
            Set.ncard_sdiff (by simpa using heC), Set.ncard_singleton,
            hC.ncard_edgeSet_eq_four]
        have hEq : F.edgeSet = insert s(u, v) P.edgeSet := by
          ext x; simp only [F, SimpleGraph.edgeSet_sup, Set.mem_union,
            SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff,
            Sym2.mem_diagSet, Set.mem_insert_iff]
          constructor
          · rintro (h | ⟨rfl, _⟩)
            · exact Or.inr h
            · exact Or.inl rfl
          · rintro (rfl | h)
            · exact Or.inr ⟨rfl, by simp [Sym2.mk_isDiag_iff, huv]⟩
            · exact Or.inl h
        have hnot : s(u, v) ∉ P.edgeSet := by
          intro hm; exact hv (mem_fourVerts_of_edge
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) hm⟩)
            (by simp))
        rw [hEq, Set.ncard_insert_of_notMem hnot (Set.toFinite _), hPcard]
      have hFrank : graphRank F = 4 := by rw [graphRank_eq_of_reachable_eq hFreach, hG_rank]
      have he_mem : s(u, v) ∈ F.edgeSet := by
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
        exact Or.inr ⟨rfl, huv⟩
      have hFacyc : F.IsAcyclic := by
        by_contra hna
        obtain ⟨x, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hna
        have hv_iso_P : ∀ w, ¬ P.Adj v w := fun w h =>
          hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, SimpleGraph.deleteEdges_le _ h⟩)
        have hnot_v : ∀ w ∈ c.support, w ≠ v := by
          intro w hw heqv
          subst w
          have hdeg : ∀ y, F.Adj v y → y = u := by
            intro y hvy
            rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at hvy
            rcases hvy with hP | ⟨heq, _⟩
            · exact (hv_iso_P y hP).elim
            · rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd rfl huv.symm
              · rfl
          have h1 : ∃ i, i < c.length ∧ c.getVert i = v := by
            obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hw
            rw [SimpleGraph.Walk.length_support] at hi
            by_cases hlast : i = c.length
            · refine ⟨0, by have := hc.three_le_length; omega, ?_⟩
              rw [c.getVert_zero, ← c.getVert_length, ← hlast,
                SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]; exact heq
            · exact ⟨i, by omega, by rw [SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]; exact heq⟩
          obtain ⟨i, hi, hgi⟩ := h1
          let ip := if i = 0 then c.length - 1 else i - 1
          let inx := i + 1
          have h1a : F.Adj v (c.getVert ip) := by
            by_cases h0 : i = 0
            · have : c.getVert c.length = v := by rw [c.getVert_length, ← c.getVert_zero, ← h0, hgi]
              have hadj := c.adj_getVert_succ (i := c.length - 1) (by have := hc.three_le_length; omega)
              rw [show c.length - 1 + 1 = c.length by have := hc.three_le_length; omega, this] at hadj
              simpa [ip, h0] using hadj.symm
            · have hadj := c.adj_getVert_succ (i := i - 1) (by omega)
              rw [show i - 1 + 1 = i by omega, hgi] at hadj
              simpa [ip, h0] using hadj.symm
          have h1b : F.Adj v (c.getVert inx) := by
            have hadj := c.adj_getVert_succ (i := i) hi
            rwa [hgi] at hadj
          have hsame : c.getVert ip = c.getVert inx := (hdeg _ h1a).trans (hdeg _ h1b).symm
          have hinx_eq : c.getVert inx = c.getVert (if inx = c.length then 0 else inx) := by
            by_cases hl : inx = c.length
            · rw [if_pos hl, hl, c.getVert_length, c.getVert_zero]
            · rw [if_neg hl]
          have h1i : ip < c.length := by
            have := hc.three_le_length; by_cases h0 : i = 0 <;> simp [ip, h0] <;> omega
          have h2i : (if inx = c.length then 0 else inx) < c.length := by
            by_cases hl : inx = c.length <;> simp [inx, hl] <;> omega
          have heq_i := cycle_getVert_injOn_Ico hc h1i h2i (hsame.trans hinx_eq)
          have h3 := hc.three_le_length
          have hinx_def : inx = i + 1 := rfl
          by_cases h0 : i = 0 <;> by_cases hl : inx = c.length
          · simp only [ip, h0, ↓reduceIte, hl] at heq_i; omega
          · simp only [ip, h0, ↓reduceIte, hl] at heq_i; omega
          · simp only [ip, h0, ↓reduceIte, hl] at heq_i; omega
          · simp only [ip, h0, ↓reduceIte, hl] at heq_i; omega
        have hPcyc : P.IsAcyclic := hsf.2.1
        have hmemP : ∀ e ∈ c.edges, e ∈ P.edgeSet := by
          intro e he
          have heF : e ∈ F.edgeSet := c.edges_subset_edgeSet he
          have hv_not : v ∉ e := by
            intro hve
            exact hnot_v v (by
              induction e using Sym2.ind with | _ a b =>
              simp only [Sym2.mem_iff] at hve
              rcases hve with rfl | rfl
              · exact c.fst_mem_support_of_mem_edges he
              · exact c.snd_mem_support_of_mem_edges he) rfl
          induction e using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at heF ⊢
          rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at heF
          rcases heF with hP | ⟨heq, _⟩
          · exact hP
          · exfalso; apply hv_not; rw [heq]; simp
        exact hPcyc (c.transfer P hmemP) (hc.transfer hmemP)
      exact ⟨hFG, hFacyc, fun a hFa haG haA => by
        have har : a.edgeSet.ncard ≤ 4 := by
          rw [← graphRank_eq_edgeSet_ncard_of_acyclic haA]
          exact graphRank_le_pred_card (k := 5) (by omega) a
        have hEq : a.edgeSet = F.edgeSet := by
          by_contra hne
          have hlt := Set.ncard_lt_ncard
            (Set.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.edgeSet_mono hFa, Ne.symm hne⟩)
            (Set.toFinite _)
          rw [hFcard] at hlt
          omega
        intro x y hxy
        have hm : s(x, y) ∈ F.edgeSet := by
          rw [← hEq]; exact (SimpleGraph.mem_edgeSet a).mpr hxy
        exact (SimpleGraph.mem_edgeSet F).mp hm⟩
  have hSF_card : SF.card = 4 := by
    rw [Finset.card_image_of_injOn]
    · exact hC_card
    · intro e1 he1 e2 he2 hEq
      have h1 : e1 ∈ C.edgeSet := (Finset.mem_filter.mp he1).2
      have h2 : e2 ∈ C.edgeSet := (Finset.mem_filter.mp he2).2
      have he1_ne : e1 ≠ s(u, v) := fun h => hv (mem_fourVerts_of_edge (h ▸ he1) (by simp))
      have hnot1 : e1 ∉ ((C.deleteEdges {e1}) ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5)))).edgeSet := by
        simp [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
          SimpleGraph.edgeSet_fromEdgeSet, he1_ne]
      have hnot2 : e1 ∉ ((C.deleteEdges {e2}) ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5)))).edgeSet := by
        dsimp only at hEq; rw [← hEq]; exact hnot1
      by_contra hne
      apply hnot2
      simp [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges, h1, hne]
  have hpbar_eq : pbar μ R G = (1 / 4 : ℝ) * ∑ e ∈ fourEdgeFinset C,
      pGraph μ R ((C.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5)))) := by
    unfold pbar
    rw [hSF_eq, hSF_card, Finset.sum_image]
    · ring
    · intro e1 he1 e2 he2 hEq
      have h1 : e1 ∈ C.edgeSet := (Finset.mem_filter.mp he1).2
      have he1_ne : e1 ≠ s(u, v) := fun h => hv (mem_fourVerts_of_edge (h ▸ he1) (by simp))
      have hnot1 : e1 ∉ ((C.deleteEdges {e1}) ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5)))).edgeSet := by
        simp [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
          SimpleGraph.edgeSet_fromEdgeSet, he1_ne]
      have hnot2 : e1 ∉ ((C.deleteEdges {e2}) ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5)))).edgeSet := by
        dsimp only at hEq; rw [← hEq]; exact hnot1
      by_contra hne; apply hnot2
      simp [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges, h1, hne]
  -- Define pointwise cycle defect `g w`
  let g : (Fin 5 → γ) → ℝ := fun w =>
    (1 / 4 : ℝ) * (∑ e ∈ fourEdgeFinset C,
      if ∀ f ∈ (fourEdgeFinset C).erase e, edgeBad R w f then (1 : ℝ) else 0)
    - (if ∀ f ∈ fourEdgeFinset C, edgeBad R w f then (1 : ℝ) else 0)
  have hg_nn : ∀ w, 0 ≤ g w := by
    intro w
    dsimp [g]
    by_cases hall : ∀ f ∈ fourEdgeFinset C, edgeBad R w f
    · rw [if_pos hall]
      have hsum : (∑ e ∈ fourEdgeFinset C,
          if ∀ f ∈ (fourEdgeFinset C).erase e, edgeBad R w f then (1 : ℝ) else 0) = 4 := by
        rw [Finset.sum_congr rfl (fun e _ => if_pos (fun f hf => hall f (Finset.mem_erase.mp hf).2)),
          Finset.sum_const, hC_card, nsmul_eq_mul]; norm_num
      rw [hsum]; norm_num
    · rw [if_neg hall, sub_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hg_indep : ∀ (w : Fin 5 → γ) (a : γ), g (Function.update w v a) = g w := by
    intro w a
    have hbd_eq : ∀ f ∈ fourEdgeFinset C, edgeBad R (Function.update w v a) f ↔ edgeBad R w f := by
      intro f hf
      have hv_not : v ∉ f := fun hvf => hv (mem_fourVerts_of_edge hf hvf)
      have hne := edge_ne_of_mem_allEdges_5 (hCsub hf)
      have h1 : f.out.1 ≠ v := fun h => hv_not (by rw [← sym2_out_eq f, h]; simp)
      have h2 : f.out.2 ≠ v := fun h => hv_not (by rw [← sym2_out_eq f, h]; simp)
      rw [← sym2_out_eq f, edgeBad_mk_iff_sym R _ hne, edgeBad_mk_iff_sym R _ hne]
      simp only [BadEdge, Function.update, h1, h2, ↓reduceDIte, ↓reduceIte]
    dsimp [g]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine congrArg ((1 / 4 : ℝ) * ·) ?_
      apply Finset.sum_congr rfl; intro e _
      exact if_congr (forall₂_congr (fun f hf => hbd_eq f (Finset.mem_erase.mp hf).2)) rfl rfl
    · exact if_congr (forall₂_congr hbd_eq) rfl rfl
  have hdiff_eq : pbar μ R G - pGraph μ R G
      = ∑ w : Fin 5 → γ, wordWeight μ w * g w * (if edgeBad R w s(u, v) then 1 else 0) := by
    have hp_edge : ∀ (S : Finset (Sym2 (Fin 5))), S ⊆ allEdges 5 →
        pGraph μ R (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 5))))
          = ∑ w : Fin 5 → γ, wordWeight μ w * (if ∀ f ∈ S, edgeBad R w f then (1 : ℝ) else 0) := by
      intro S hS
      rw [← eventProb_BadAll_eq_pGraph hS]
      unfold eventProb
      apply Finset.sum_congr rfl; intro w _
      have hiff : BadAll R S w ↔ ∀ f ∈ S, edgeBad R w f :=
        forall₂_congr (fun f hf => symBad_iff_edgeBad_5 R w (hS hf))
      by_cases h : BadAll R S w
      · rw [if_pos h, if_pos (hiff.mp h), mul_one]
      · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh)), mul_zero]
    have hG_p : pGraph μ R G = ∑ w : Fin 5 → γ,
        wordWeight μ w * (if ∀ f ∈ fourEdgeFinset C, edgeBad R w f then (1 : ℝ) else 0)
          * (if edgeBad R w s(u, v) then (1 : ℝ) else 0) := by
      change pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = _
      rw [hp_edge T hTsub]
      apply Finset.sum_congr rfl; intro w _
      by_cases h1 : edgeBad R w s(u, v) <;> by_cases h2 : ∀ f ∈ fourEdgeFinset C, edgeBad R w f <;>
        simp [T, h1, h2]
    have hP_p : ∀ e ∈ fourEdgeFinset C,
        pGraph μ R ((C.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5))))
          = ∑ w : Fin 5 → γ,
              wordWeight μ w * (if ∀ f ∈ (fourEdgeFinset C).erase e, edgeBad R w f then (1 : ℝ) else 0)
                * (if edgeBad R w s(u, v) then (1 : ℝ) else 0) := by
      intro e he
      let Pe := insert s(u, v) ((fourEdgeFinset C).erase e)
      have hPe_sub : Pe ⊆ allEdges 5 :=
        Finset.insert_subset he_all (Finset.erase_subset e (fourEdgeFinset C) |>.trans hCsub)
      have hEqG : (C.deleteEdges {e}) ⊔ SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 (Fin 5)))
          = SimpleGraph.fromEdgeSet (Pe : Set (Sym2 (Fin 5))) := by
        apply SimpleGraph.ext; funext a b; apply propext
        rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
          SimpleGraph.fromEdgeSet_adj]
        simp only [Pe, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase, Set.mem_singleton_iff,
          fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
        constructor
        · rintro (⟨hab, hne⟩ | ⟨heq, hne⟩)
          · exact ⟨Or.inr ⟨hne, hab⟩, C.ne_of_adj hab⟩
          · exact ⟨Or.inl heq, hne⟩
        · rintro ⟨heq | ⟨hne, hab⟩, hne'⟩
          · exact Or.inr ⟨heq, hne'⟩
          · exact Or.inl ⟨hab, hne⟩
      rw [hEqG, hp_edge Pe hPe_sub]
      apply Finset.sum_congr rfl; intro w _
      by_cases h1 : edgeBad R w s(u, v) <;>
        by_cases h2 : ∀ f ∈ (fourEdgeFinset C).erase e, edgeBad R w f <;>
        simp [Pe, h1, h2]
    rw [hpbar_eq, Finset.sum_congr rfl hP_p, hG_p, Finset.sum_comm, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro w _
    dsimp [g]
    have hmul : (1 / 4 : ℝ) * ∑ i ∈ fourEdgeFinset C,
        wordWeight μ w * (if ∀ f ∈ (fourEdgeFinset C).erase i, edgeBad R w f then (1 : ℝ) else 0)
          * (if edgeBad R w s(u, v) then 1 else 0)
        = wordWeight μ w * ((1 / 4 : ℝ) * ∑ i ∈ fourEdgeFinset C,
            if ∀ f ∈ (fourEdgeFinset C).erase i, edgeBad R w f then (1 : ℝ) else 0)
          * (if edgeBad R w s(u, v) then 1 else 0) := by
      have hpull : ∀ i ∈ fourEdgeFinset C,
          wordWeight μ w * (if ∀ f ∈ (fourEdgeFinset C).erase i, edgeBad R w f then (1 : ℝ) else 0)
            * (if edgeBad R w s(u, v) then 1 else 0)
          = (wordWeight μ w * (if edgeBad R w s(u, v) then 1 else 0))
            * (if ∀ f ∈ (fourEdgeFinset C).erase i, edgeBad R w f then (1 : ℝ) else 0) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]; ring
    linarith
  have homega_eq : omegaComponent μ R C = ∑ w : Fin 5 → γ, wordWeight μ w * g w := by
    have hp_edge : ∀ (S : Finset (Sym2 (Fin 5))), S ⊆ allEdges 5 →
        pGraph μ R (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 5))))
          = ∑ w : Fin 5 → γ, wordWeight μ w * (if ∀ f ∈ S, edgeBad R w f then (1 : ℝ) else 0) := by
      intro S hS
      rw [← eventProb_BadAll_eq_pGraph hS]
      unfold eventProb
      apply Finset.sum_congr rfl; intro w _
      have hiff : BadAll R S w ↔ ∀ f ∈ S, edgeBad R w f :=
        forall₂_congr (fun f hf => symBad_iff_edgeBad_5 R w (hS hf))
      by_cases h : BadAll R S w
      · rw [if_pos h, if_pos (hiff.mp h), mul_one]
      · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh)), mul_zero]
    unfold omegaComponent
    have hfilt : Finset.univ.filter (fun e : Sym2 (Fin 5) => e ∈ C.edgeSet) = fourEdgeFinset C := rfl
    rw [hfilt]
    have hC_p : pGraph μ R C = ∑ w : Fin 5 → γ,
        wordWeight μ w * (if ∀ f ∈ fourEdgeFinset C, edgeBad R w f then (1 : ℝ) else 0) := by
      conv_lhs => rw [← fromEdgeSet_fourEdgeFinset C]
      exact hp_edge _ hCsub
    have hdel_p : ∀ e ∈ fourEdgeFinset C,
        pGraph μ R (C.deleteEdges {e}) = ∑ w : Fin 5 → γ,
          wordWeight μ w * (if ∀ f ∈ (fourEdgeFinset C).erase e, edgeBad R w f then (1 : ℝ) else 0) := by
      intro e _
      have hEqD : C.deleteEdges {e}
          = SimpleGraph.fromEdgeSet (((fourEdgeFinset C).erase e : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) := by
        apply SimpleGraph.ext; funext a b; apply propext
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
        simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_singleton_iff,
          fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
        exact ⟨fun ⟨h, hne⟩ => ⟨⟨hne, h⟩, C.ne_of_adj h⟩, fun ⟨⟨hne, h⟩, _⟩ => ⟨h, hne⟩⟩
      rw [hEqD]; exact hp_edge _ ((Finset.erase_subset _ _).trans hCsub)
    rw [Finset.sum_congr rfl hdel_p, hC_p, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro w _
    dsimp [g]; rw [← Finset.mul_sum]; ring
  rw [hdiff_eq, homega_eq]
  exact pendant_edge_integration_le hμ R huv (fun a ha => symFcond_le_M_5 hM huv ha) g hg_nn hg_indep

private noncomputable def pendOf5 (C : SimpleGraph (Fin 5)) (u : Fin 5) : Finset (Sym2 (Fin 5)) :=
  if hC : IsFourCycleGraph C then
    insert s(u, Classical.choose (exists_unique_outside_fourCycle hC)) (fourEdgeFinset C)
  else ∅

private lemma bipDefectOdd_5_classify (T : Finset (Sym2 (Fin 5))) (hTsub : T ⊆ allEdges 5)
    (hB : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite)
    (hOddT : Odd T.card)
    (hNA : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsAcyclic) :
    ∃ C ∈ fourCycles 5, ∃ u ∈ fourVerts C, T = pendOf5 C u := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  have hOddG : Odd G.edgeSet.ncard := by
    rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]; exact hOddT
  have hr4 : 4 ≤ graphRank G :=
    four_le_graphRank_of_isBipartite_of_odd_card_of_not_isAcyclic hB hOddG hNA
  have hrank_le : graphRank G ≤ 4 := graphRank_le_pred_card (k := 5) (by omega) G
  have hr_eq : graphRank G = 4 := le_antisymm hrank_le hr4
  obtain ⟨w, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hNA
  have hc_le5 : c.length ≤ 5 := by
    have hnod := hc.support_nodup
    have hlt : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have := hnod.length_le_card; rw [hlt, Fintype.card_fin] at this; exact this
  have hc_ge3 : 3 ≤ c.length := hc.three_le_length
  have hc_ne3 : c.length ≠ 3 := fun h3 =>
    not_containsTriangle_of_isBipartite hB (containsTriangle_of_odd_closed_walk_length_three h3)
  have hc_ne5 : c.length ≠ 5 := by
    intro h5
    obtain ⟨col⟩ := hB
    have hpar : ∀ t : ℕ, t ≤ c.length →
        (col (c.getVert t) = col w ↔ Even t) := by
      intro t ht
      induction t with
      | zero => simp [c.getVert_zero]
      | succ t' ih =>
        have hadj := c.adj_getVert_succ (i := t') (by omega)
        have hne := col.valid hadj
        have := ih (by omega)
        have h3 : ∀ a b c : Fin 2, a ≠ b → (b = c ↔ ¬ a = c) := by decide
        rw [h3 (col (c.getVert t')) (col (c.getVert (t' + 1))) (col w) hne, this]
        constructor
        · intro hne; exact Nat.not_even_iff_odd.mp hne |> fun ⟨r, hr⟩ => ⟨r + 1, by omega⟩
        · intro hev hodd; obtain ⟨a, ha⟩ := hev; obtain ⟨b, hb⟩ := hodd; omega
    have h5ev := (hpar 5 (by omega)).mp (by
      have h5w : c.getVert 5 = w := by simpa [h5] using c.getVert_length
      rw [h5w])
    obtain ⟨r, hr⟩ := h5ev; omega
  have hclen : c.length = 4 := by omega
  let f4 : Fin 4 → Fin 5 := fun i => c.getVert i.val
  have hf4_inj : Function.Injective f4 := by
    intro i j hij
    exact Fin.ext (cycle_getVert_injOn_Ico hc (by omega) (by omega) hij)
  let C : SimpleGraph (Fin 5) := cycle4Graph.map f4
  have hC_is : IsFourCycleGraph C := by
    refine ⟨f4, hf4_inj, ?_, ?_⟩
    · intro i j
      change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 5)).Adj (f4 i) (f4 j) ↔ cycle4Adj i j
      rw [SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        have := hf4_inj ha; have := hf4_inj hb; subst a; subst b; exact hab
      · intro h; exact ⟨i, j, h, rfl, rfl⟩
    · intro a b hab
      change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 5)).Adj a b at hab
      rw [SimpleGraph.map_adj] at hab
      obtain ⟨i, j, _, hi, hj⟩ := hab
      exact ⟨i, j, hi.symm, hj.symm⟩
  have hC_le_G : C ≤ G := by
    intro a b hab
    change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 5)).Adj a b at hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨i, j, hij, rfl, rfl⟩ := hab
    have hstep : ∀ t : Fin 4, G.Adj (f4 t) (f4 ⟨(t.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      have h := c.adj_getVert_succ (i := t.val) (by omega)
      dsimp [f4]
      by_cases h3 : t.val = 3
      · have hm : (t.val + 1) % 4 = 0 := by omega
        rw [hm, c.getVert_zero]
        have heq : c.getVert (t.val + 1) = w := by
          rw [show t.val + 1 = c.length by omega]; exact c.getVert_length
        rwa [heq] at h
      · have hm : (t.val + 1) % 4 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hm]
    rcases hij with h1 | h2
    · have hi' : (⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = j := Fin.ext h1
      exact hi' ▸ hstep i
    · have hj' : (⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := Fin.ext h2
      exact hj' ▸ (hstep j).symm
  have hC_sub_T : fourEdgeFinset C ⊆ T := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : C.Adj a b := by
      simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeSet] at he
      exact he
    exact mem_of_fromEdgeSet_adj (hC_le_G hab)
  have hT_le6 : T.card ≤ 6 := by
    obtain ⟨col⟩ := hB
    let P0 := Finset.univ.filter (fun x : Fin 5 => col x = 0)
    let P1 := Finset.univ.filter (fun x : Fin 5 => col x = 1)
    have hcard_sum : P0.card + P1.card = 5 := by
      have hdisj : Disjoint P0 P1 := Finset.disjoint_left.mpr (fun x hx0 hx1 => by
        have h0 : col x = 0 := (Finset.mem_filter.mp hx0).2
        have h1 : col x = 1 := (Finset.mem_filter.mp hx1).2
        exact absurd (h0.symm.trans h1) (by decide))
      have hu : P0 ∪ P1 = Finset.univ := by
        ext x; simp only [Finset.mem_union, P0, P1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have h01 : (col x).val = 0 ∨ (col x).val = 1 := by omega
        rcases h01 with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
    have hprod_le : P0.card * P1.card ≤ 6 := by
      rcases h0 : P0.card with _ | _ | _ | _ | _ | _ | n <;> (rw [h0] at hcard_sum; omega)
    have hT_sub : T ⊆ (P0 ×ˢ P1).image Sym2.mk.uncurry := by
      intro e he
      have hne := edge_ne_of_mem_allEdges_5 (hTsub he)
      have hadj : G.Adj e.out.1 e.out.2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [sym2_out_eq e]; exact he, hne⟩
      have hcol_ne := col.valid hadj
      by_cases h0 : col e.out.1 = 0
      · have h1 : col e.out.2 = 1 := by
          have : ∀ a b : Fin 2, a ≠ b → a = 0 → b = 1 := by decide
          exact this _ _ hcol_ne h0
        refine Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩, by simp [Function.uncurry, sym2_out_eq e]⟩
      · have h1 : col e.out.1 = 1 := by
          have : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
          exact this _ h0
        have h2 : col e.out.2 = 0 := by
          have : ∀ a b : Fin 2, a ≠ b → a = 1 → b = 0 := by decide
          exact this _ _ hcol_ne h1
        refine Finset.mem_image.mpr ⟨(e.out.2, e.out.1),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩,
          by simp [Function.uncurry, Sym2.eq_swap, sym2_out_eq e]⟩
    calc T.card ≤ ((P0 ×ˢ P1).image Sym2.mk.uncurry).card := Finset.card_le_card hT_sub
      _ ≤ (P0 ×ˢ P1).card := Finset.card_image_le
      _ = P0.card * P1.card := Finset.card_product P0 P1
      _ ≤ 6 := hprod_le
  have hT_ge4 : 4 ≤ T.card :=
    (fourEdgeFinset_card_of_isFourCycleGraph hC_is).symm.trans_le (Finset.card_le_card hC_sub_T)
  have hT_5 : T.card = 5 := by obtain ⟨r, hr⟩ := hOddT; omega
  have hdiff_card : (T \ fourEdgeFinset C).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hC_sub_T
    rw [fourEdgeFinset_card_of_isFourCycleGraph hC_is, hT_5] at this; omega
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have he_mem : e ∈ T :=
    (Finset.mem_sdiff.mp (by rw [he_eq]; exact Finset.mem_singleton_self e : e ∈ T \ fourEdgeFinset C)).1
  have hT_eq : T = insert e (fourEdgeFinset C) := by
    ext x; constructor
    · intro hx; by_cases hxC : x ∈ fourEdgeFinset C
      · exact Finset.mem_insert_of_mem hxC
      · have hx' : x ∈ T \ fourEdgeFinset C := Finset.mem_sdiff.mpr ⟨hx, hxC⟩
        rw [he_eq, Finset.mem_singleton] at hx'
        rw [hx']; exact Finset.mem_insert_self e _
    · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact he_mem
      · exact hC_sub_T hxC
  let v := Classical.choose (exists_unique_outside_fourCycle hC_is)
  have hv : v ∉ fourVerts C := (Classical.choose_spec (exists_unique_outside_fourCycle hC_is)).1
  have hv_inc : ∃ x, G.Adj v x := by
    haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hsum := graphRank_eq_sum_component_sizes G
    rw [hr_eq] at hsum
    by_contra hno; push Not at hno
    have hv_sing : (G.connectedComponentMk v).supp = {v} := by
      ext x; constructor
      · intro hx
        have hrx : G.Reachable x v := SimpleGraph.ConnectedComponent.exact
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ x).mp hx)
        exact eq_of_reachable_of_no_adj hno hrx.symm
      · intro hx; rw [Set.mem_singleton_iff.mp hx]; simp
    have hdec := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
      (fun d => d.supp.ncard - 1) (Finset.mem_univ (G.connectedComponentMk v))
    rw [← hsum, hv_sing, Set.ncard_singleton] at hdec
    have hsum_v : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v),
        d.supp.ncard = 4 := by
      have htot : ∑ d : G.ConnectedComponent, d.supp.ncard = 5 := by
        have h1 : (∑ d : G.ConnectedComponent, d.supp.ncard)
            = ∑ d : G.ConnectedComponent,
                (Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = d)).card := by
          apply Finset.sum_congr rfl; intro d _
          have hEq : d.supp = ((Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = d)) : Set (Fin 5)) := by
            ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
          rw [hEq, Set.ncard_coe_finset]
        rw [h1, ← Finset.card_biUnion]
        · have : Finset.univ.biUnion (fun d : G.ConnectedComponent =>
              Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = d)) = Finset.univ := by
            ext x; simp
          rw [this, Finset.card_univ, Fintype.card_fin]
        · intro d1 _ d2 _ hne
          exact Finset.disjoint_left.mpr (fun x h1 h2 => hne
            ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hdec_v := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
        (fun d => d.supp.ncard) (Finset.mem_univ (G.connectedComponentMk v))
      rw [htot, hv_sing, Set.ncard_singleton] at hdec_v; omega
    have hpos_card : 1 ≤ ((Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v)).card := by
      by_contra h0
      have heq0 : ((Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v)) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      rw [heq0, Finset.sum_empty] at hsum_v; omega
    have hle_sum : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v),
        (d.supp.ncard - 1)
        = (∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v),
            d.supp.ncard)
          - ((Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v)).card := by
      have h1 := Finset.sum_add_distrib (s := (Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v))
        (f := fun d => d.supp.ncard - 1) (g := fun _ => 1)
      have hEq1 : (∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v),
          (d.supp.ncard - 1 + 1))
          = ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase (G.connectedComponentMk v),
              d.supp.ncard := by
        apply Finset.sum_congr rfl; intro d _
        have := d.nonempty_supp.ncard_pos; omega
      rw [← hEq1, h1, Finset.sum_const, smul_eq_mul, mul_one]; omega
    omega
  obtain ⟨u, hvu⟩ := hv_inc
  have he_vu : e = s(u, v) := by
    have hm : s(v, u) ∈ T := mem_of_fromEdgeSet_adj hvu
    rw [hT_eq, Finset.mem_insert] at hm
    rcases hm with h1 | h2
    · rw [← h1, Sym2.eq_swap]
    · exact absurd (mem_fourVerts_of_edge h2 (by simp)) hv
  have hu_in : u ∈ fourVerts C := by
    by_contra hun
    have huv_eq := (Classical.choose_spec (exists_unique_outside_fourCycle hC_is)).2 u hun
    exact G.ne_of_adj hvu huv_eq.symm
  refine ⟨C, mem_fourCycles.mpr hC_is, u, hu_in, ?_⟩
  unfold pendOf5; rw [dif_pos hC_is, ← he_vu, ← hT_eq]

private noncomputable def OB5 : Finset (Finset (Sym2 (Fin 5))) :=
  (allEdges 5).powerset.filter (fun T : Finset (Sym2 (Fin 5)) =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧ Odd T.card ∧
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsAcyclic)

private noncomputable def pendFam5 : Finset (Finset (Sym2 (Fin 5))) :=
  (fourCycles 5).biUnion (fun C => (fourVerts C).image (fun u => pendOf5 C u))

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
    linarith

lemma bipDefectOddSum_k5_le {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations 5 γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    bipDefectOddSum μ R ≤ 4 * M * omega μ R := by
  have hOB_sub : OB5 ⊆ pendFam5 := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    obtain ⟨C, hC, u, hu, hEq⟩ := bipDefectOdd_5_classify T
      (Finset.mem_powerset.mp hT'.1) hT'.2.1 hT'.2.2.1 hT'.2.2.2
    rw [hEq]
    unfold pendFam5
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  -- Bound `bipDefectOddSum` over `pendFam5`
  have hsum_eq : bipDefectOddSum μ R = ∑ T ∈ OB5,
      (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))) := by
    unfold bipDefectOddSum OB5
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro T hT
      have h := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1⟩
    · intro T hT hnot
      have h := Finset.mem_filter.mp hT
      have hA : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsAcyclic := by
        by_contra hna; exact hnot (Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2, hna⟩)
      rw [pbar_of_acyclic R hA]; ring
  rw [hsum_eq]
  have h1 : ∑ T ∈ OB5, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))))
      ≤ ∑ T ∈ pendFam5, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hOB_sub (fun T _ _ => pbar_sub_pGraph_nonneg hμ.1 R _)
  have h2 : ∑ T ∈ pendFam5, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))))
      ≤ ∑ C ∈ fourCycles 5, ∑ u ∈ fourVerts C,
          (pbar μ R (SimpleGraph.fromEdgeSet (pendOf5 C u : Set (Sym2 (Fin 5))))
            - pGraph μ R (SimpleGraph.fromEdgeSet (pendOf5 C u : Set (Sym2 (Fin 5))))) := by
    unfold pendFam5
    calc _ ≤ ∑ C ∈ fourCycles 5, ∑ T ∈ (fourVerts C).image (fun u => pendOf5 C u),
            (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
              - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))) :=
          sum_biUnion_le_of_nonneg (fun _ => pbar_sub_pGraph_nonneg hμ.1 R _)
      _ ≤ ∑ C ∈ fourCycles 5, ∑ u ∈ fourVerts C,
            (pbar μ R (SimpleGraph.fromEdgeSet (pendOf5 C u : Set (Sym2 (Fin 5))))
              - pGraph μ R (SimpleGraph.fromEdgeSet (pendOf5 C u : Set (Sym2 (Fin 5))))) := by
          apply Finset.sum_le_sum; intro C _
          exact Finset.sum_image_le_of_nonneg (fun _ _ => pbar_sub_pGraph_nonneg hμ.1 R _)
  have h3 : ∑ C ∈ fourCycles 5, ∑ u ∈ fourVerts C,
        (pbar μ R (SimpleGraph.fromEdgeSet (pendOf5 C u : Set (Sym2 (Fin 5))))
          - pGraph μ R (SimpleGraph.fromEdgeSet (pendOf5 C u : Set (Sym2 (Fin 5)))))
      ≤ ∑ C ∈ fourCycles 5, 4 * M * omegaComponent μ R C := by
    apply Finset.sum_le_sum; intro C hC
    have hCis := mem_fourCycles.mp hC
    let v := Classical.choose (exists_unique_outside_fourCycle hCis)
    have hv := (Classical.choose_spec (exists_unique_outside_fourCycle hCis)).1
    calc ∑ u ∈ fourVerts C,
            (pbar μ R (SimpleGraph.fromEdgeSet (pendOf5 C u : Set (Sym2 (Fin 5))))
              - pGraph μ R (SimpleGraph.fromEdgeSet (pendOf5 C u : Set (Sym2 (Fin 5)))))
        ≤ ∑ _u ∈ fourVerts C, (M * omegaComponent μ R C) := by
          apply Finset.sum_le_sum; intro u hu
          unfold pendOf5; rw [dif_pos hCis]
          exact pendant_fourCycle_defect_le hμ R hCis hu hv hM
      _ = ((fourVerts C).card : ℝ) * (M * omegaComponent μ R C) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * M * omegaComponent μ R C := by
          rw [card_fourVerts_of_isFourCycleGraph hCis]; norm_num; ring
  have h4 : ∑ C ∈ fourCycles 5, 4 * M * omegaComponent μ R C = 4 * M * omega μ R := by
    rw [← Finset.mul_sum]; rfl
  linarith

theorem closure_k5 {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations 5 γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM168 : M ≤ 1 / 168)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    eventProb μ (GoodWord R) ≤ forestFunctional μ R := by
  have hdec := closure_decomposition μ R
  have hnb := (nonBipSum_le_evenPart_sub_tau hμ R).trans
    (sub_le_sub_right (nonBipEvenSum_k5_le hμ hM0 hM) _)
  have hbd_eq := bipDefectSum_eq_even_sub_odd μ R
  have hfour := omega_le_bipDefectEvenSum hμ R
  have hodd := bipDefectOddSum_k5_le hμ hM0 hM
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have hc1 : 75 * M + 1024 * M ^ 2 ≤ 1 := by nlinarith
  have hc2 : 4 * M ≤ 1 := by linarith
  have hnb0 : nonBipSum μ R ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hc1 htau0
    linarith
  have hbd0 : 0 ≤ bipDefectSum μ R := by
    have := mul_le_mul_of_nonneg_right hc2 homega0
    linarith
  linarith

/-! ### Section 3: Forest functional bound for `k = 5` -/

noncomputable def rankSet5 (r : ℕ) : Finset (Finset (Sym2 (Fin 5))) :=
  (allEdges 5).powerset.filter (fun T =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = r)

private lemma rankSet5_card_eq_nkr (r : ℕ) : (rankSet5 r).card = nkr 5 r :=
  card_bip_rank_subsets 5 r

set_option maxHeartbeats 1000000 in
private lemma nkr_5_4_le_225 : nkr 5 4 ≤ 225 := by
  -- Every connected bipartite graph on `Fin 5` has a bipartition `(S, Sᶜ)` with `|S| = 1` or `|S| = 2`.
  let stars : Finset (Finset (Sym2 (Fin 5))) :=
    (Finset.univ : Finset (Fin 5)).image (fun v => (allEdges 5).filter (fun e => v ∈ e))
  let cross (S : Finset (Fin 5)) : Finset (Sym2 (Fin 5)) :=
    (allEdges 5).filter (fun e => (e.out.1 ∈ S ∧ e.out.2 ∉ S) ∨ (e.out.1 ∉ S ∧ e.out.2 ∈ S))
  let k23Fam : Finset (Finset (Sym2 (Fin 5))) :=
    ((Finset.univ : Finset (Fin 5)).powersetCard 2).biUnion (fun S =>
      (cross S).powerset.filter (fun T => 4 ≤ T.card))
  have hsub : rankSet5 4 ⊆ stars ∪ k23Fam := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp hT'.1
    set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
    have hB : G.IsBipartite := hT'.2.1
    have hrank : graphRank G = 4 := hT'.2.2
    obtain ⟨col⟩ := hB
    let P0 := Finset.univ.filter (fun x : Fin 5 => col x = 0)
    let P1 := Finset.univ.filter (fun x : Fin 5 => col x = 1)
    have hdisj : Disjoint P0 P1 := Finset.disjoint_left.mpr (fun x hx0 hx1 => by
      have h0 : col x = 0 := (Finset.mem_filter.mp hx0).2
      have h1 : col x = 1 := (Finset.mem_filter.mp hx1).2
      exact absurd (h0.symm.trans h1) (by decide))
    have hsum_c : P0.card + P1.card = 5 := by
      have hu : P0 ∪ P1 = Finset.univ := by
        ext x; simp only [Finset.mem_union, P0, P1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have h01 : (col x).val = 0 ∨ (col x).val = 1 := by omega
        rcases h01 with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
    -- Choose the smaller side `S` (`|S| ≤ 2`)
    let S := if P0.card ≤ P1.card then P0 else P1
    have hS_le2 : S.card ≤ 2 := by dsimp [S]; split_ifs <;> omega
    have hT_cross : T ⊆ cross S := by
      intro e he
      have hne := edge_ne_of_mem_allEdges_5 (hTsub he)
      have hadj : G.Adj e.out.1 e.out.2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rwa [sym2_out_eq e], hne⟩
      have hcol_ne := col.valid hadj
      refine Finset.mem_filter.mpr ⟨hTsub he, ?_⟩
      dsimp [S]
      split_ifs with hle
      · by_cases h1 : col e.out.1 = 0
        · left; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
          intro hm; exact hcol_ne (h1.trans (Finset.mem_filter.mp hm).2.symm)
        · right; refine ⟨fun hm => h1 (Finset.mem_filter.mp hm).2, ?_⟩
          have : ∀ a b : Fin 2, a ≠ b → a ≠ 0 → b = 0 := by decide
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this _ _ hcol_ne h1⟩
      · by_cases h1 : col e.out.1 = 1
        · left; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
          intro hm; exact hcol_ne (h1.trans (Finset.mem_filter.mp hm).2.symm)
        · right; refine ⟨fun hm => h1 (Finset.mem_filter.mp hm).2, ?_⟩
          have : ∀ a b : Fin 2, a ≠ b → a ≠ 1 → b = 1 := by decide
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this _ _ hcol_ne h1⟩
    -- Connected on 5 vertices ⇒ `|T| ≥ 4`
    have hT_ge4 : 4 ≤ T.card := by
      obtain ⟨F, hF⟩ := spanningForests_nonempty G
      have hFG := (mem_spanningForests.mp hF).1
      have hFacyc := (mem_spanningForests.mp hF).2.1
      have hFr : F.edgeSet.ncard = 4 := by
        rw [← graphRank_eq_edgeSet_ncard_of_acyclic hFacyc,
          graphRank_eq_of_reachable_eq (IsSpanningForest.reachable_eq (mem_spanningForests.mp hF)), hrank]
      have hle := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite _)
      rw [hFr, edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub] at hle
      exact hle
    have hcard_cross : (cross S).card = S.card * (5 - S.card) := by
      have hEq : cross S = (S ×ˢ (Finset.univ \ S)).image Sym2.mk.uncurry := by
        ext e
        simp only [cross, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_sdiff, Finset.mem_univ, true_and, Function.uncurry]
        constructor
        · rintro ⟨he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨(e.out.1, e.out.2), ⟨h1, h2⟩, sym2_out_eq e⟩
          · exact ⟨(e.out.2, e.out.1), ⟨h2, h1⟩, by rw [Sym2.eq_swap]; exact sym2_out_eq e⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          have hab : a ≠ b := fun h => hb (h ▸ ha)
          refine ⟨by rw [mem_allEdges]; simp [Sym2.mk_isDiag_iff, hab], ?_⟩
          have hmem_a : a ∈ s(a, b) := by simp
          have hmem_b : b ∈ s(a, b) := by simp
          have heq := sym2_out_eq s(a, b)
          rw [← heq, Sym2.mem_iff] at hmem_a hmem_b
          have hne_out : s(a, b).out.1 ≠ s(a, b).out.2 := by
            intro h; rw [h] at heq; exact absurd rfl (by rw [← Sym2.mk_isDiag_iff, heq]; simp [Sym2.mk_isDiag_iff, hab])
          rcases hmem_a with ha1 | ha2 <;> rcases hmem_b with hb1 | hb2
          · exact absurd (ha1.trans hb1.symm) hab
          · exact Or.inl ⟨ha1 ▸ ha, hb2 ▸ hb⟩
          · exact Or.inr ⟨hb1 ▸ hb, ha2 ▸ ha⟩
          · exact absurd (ha2.trans hb2.symm) hab
      rw [hEq, Finset.card_image_of_injOn]
      · rw [Finset.card_product]
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        rw [Finset.card_univ, Fintype.card_fin] at this
        have hb : (Finset.univ \ S).card = 5 - S.card := by omega
        rw [hb]
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
        rw [Function.uncurry, Function.uncurry, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h1.1 h2.2
    have hS_pos : 1 ≤ S.card := by
      by_contra h0
      have hSc0 : S.card = 0 := by omega
      rw [hSc0, zero_mul] at hcard_cross
      have := Finset.card_le_card hT_cross; omega
    have hS_cases : S.card = 1 ∨ S.card = 2 := by omega
    rcases hS_cases with h1 | h2
    · apply Finset.mem_union_left
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
      refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
      have hsub_star : T ⊆ (allEdges 5).filter (fun e => v ∈ e) := by
        intro e he
        have hc := Finset.mem_filter.mp (hT_cross he)
        refine Finset.mem_filter.mpr ⟨hc.1, ?_⟩
        rw [← sym2_out_eq e, Sym2.mem_iff]
        rcases hc.2 with ⟨hx, _⟩ | ⟨_, hx⟩
        · left; rw [hv_eq, Finset.mem_singleton] at hx; exact hx.symm
        · right; rw [hv_eq, Finset.mem_singleton] at hx; exact hx.symm
      have hcard_star : ((allEdges 5).filter (fun e => v ∈ e)).card = 4 := by
        have hEq : (allEdges 5).filter (fun e => v ∈ e) = cross S := by
          ext e
          simp only [cross, Finset.mem_filter, hv_eq, Finset.mem_singleton]
          constructor
          · rintro ⟨he, hve⟩
            refine ⟨he, ?_⟩
            have hne := edge_ne_of_mem_allEdges_5 he
            rw [← sym2_out_eq e, Sym2.mem_iff] at hve
            rcases hve with h1 | h2
            · exact Or.inl ⟨h1.symm, fun h => hne (h1.symm.trans h.symm)⟩
            · exact Or.inr ⟨fun h => hne (h.trans h2), h2.symm⟩
          · rintro ⟨he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · exact ⟨he, by rw [← sym2_out_eq e, h1]; simp⟩
            · exact ⟨he, by rw [← sym2_out_eq e, h2]; simp⟩
        rw [hEq, hcard_cross, h1]
      exact (Finset.eq_of_subset_of_card_le hsub_star (by omega)).symm
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨S,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_cross, hT_ge4⟩⟩
  have hcard_stars : stars.card ≤ 5 := by
    calc stars.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_image_le
      _ = 5 := by rw [Finset.card_univ, Fintype.card_fin]
  have hcard_cross_6 : ∀ S : Finset (Fin 5), S.card = 2 →
      ((cross S).powerset.filter (fun T => 4 ≤ T.card)).card ≤ 22 := by
    intro S hS2
    have hcc : (cross S).card = 6 := by
      have hEq : cross S = (S ×ˢ (Finset.univ \ S)).image Sym2.mk.uncurry := by
        ext e
        simp only [cross, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_sdiff, Finset.mem_univ, true_and, Function.uncurry]
        constructor
        · rintro ⟨he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ⟨(e.out.1, e.out.2), ⟨h1, h2⟩, sym2_out_eq e⟩
          · exact ⟨(e.out.2, e.out.1), ⟨h2, h1⟩, by rw [Sym2.eq_swap]; exact sym2_out_eq e⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          have hab : a ≠ b := fun h => hb (h ▸ ha)
          refine ⟨by rw [mem_allEdges]; simp [Sym2.mk_isDiag_iff, hab], ?_⟩
          have hmem_a : a ∈ s(a, b) := by simp
          have hmem_b : b ∈ s(a, b) := by simp
          have heq := sym2_out_eq s(a, b)
          rw [← heq, Sym2.mem_iff] at hmem_a hmem_b
          have hne_out : s(a, b).out.1 ≠ s(a, b).out.2 := by
            intro h; rw [h] at heq; exact absurd rfl (by rw [← Sym2.mk_isDiag_iff, heq]; simp [Sym2.mk_isDiag_iff, hab])
          rcases hmem_a with ha1 | ha2 <;> rcases hmem_b with hb1 | hb2
          · exact absurd (ha1.trans hb1.symm) hab
          · exact Or.inl ⟨ha1 ▸ ha, hb2 ▸ hb⟩
          · exact Or.inr ⟨hb1 ▸ hb, ha2 ▸ ha⟩
          · exact absurd (ha2.trans hb2.symm) hab
      rw [hEq, Finset.card_image_of_injOn]
      · rw [Finset.card_product]
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        rw [Finset.card_univ, Fintype.card_fin, hS2] at this
        have hb : (Finset.univ \ S).card = 3 := by omega
        rw [hS2, hb]
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
        rw [Function.uncurry, Function.uncurry, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h1.1 h2.2
    have hpart : (cross S).powerset.filter (fun T => 4 ≤ T.card)
        = (cross S).powersetCard 4 ∪ (cross S).powersetCard 5 ∪ (cross S).powersetCard 6 := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hT, h4⟩
        have hle6 : T.card ≤ 6 := (Finset.card_le_card hT).trans hcc.le
        have : T.card = 4 ∨ T.card = 5 ∨ T.card = 6 := by omega
        rcases this with h | h | h
        · exact Or.inl (Or.inl ⟨hT, h⟩)
        · exact Or.inl (Or.inr ⟨hT, h⟩)
        · exact Or.inr ⟨hT, h⟩
      · rintro ((⟨hT, h⟩ | ⟨hT, h⟩) | ⟨hT, h⟩) <;> exact ⟨hT, by omega⟩
    rw [hpart]
    calc _ ≤ ((cross S).powersetCard 4 ∪ (cross S).powersetCard 5).card
              + ((cross S).powersetCard 6).card := Finset.card_union_le _ _
      _ ≤ ((cross S).powersetCard 4).card + ((cross S).powersetCard 5).card
              + ((cross S).powersetCard 6).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = Nat.choose 6 4 + Nat.choose 6 5 + Nat.choose 6 6 := by
          simp only [Finset.card_powersetCard, hcc]
      _ = 22 := by norm_num [Nat.choose]
  have hcard_k23 : k23Fam.card ≤ 220 := by
    calc k23Fam.card
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
            ((cross S).powerset.filter (fun T => 4 ≤ T.card)).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, 22 :=
          Finset.sum_le_sum (fun S hS => hcard_cross_6 S (Finset.mem_powersetCard.mp hS).2)
      _ = 220 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]
          norm_num [Nat.choose]
  calc nkr 5 4 = (rankSet5 4).card := (rankSet5_card_eq_nkr 4).symm
    _ ≤ (stars ∪ k23Fam).card := Finset.card_le_card hsub
    _ ≤ stars.card + k23Fam.card := Finset.card_union_le _ _
    _ ≤ 5 + 220 := Nat.add_le_add hcard_stars hcard_k23
    _ = 225 := by norm_num

private lemma rankSet5_3_classification {T : Finset (Sym2 (Fin 5))} (hT : T ∈ rankSet5 3) :
    ((SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsAcyclic ∧ T.card = 3) ∨
      IsFourCycleGraph (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
  have hT' := Finset.mem_filter.mp hT
  have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp hT'.1
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
  have hB : G.IsBipartite := hT'.2.1
  have hr3 : graphRank G = 3 := hT'.2.2
  by_cases hA : G.IsAcyclic
  · left
    refine ⟨hA, ?_⟩
    rw [← edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub,
      ← graphRank_eq_edgeSet_ncard_of_acyclic hA, hr3]
  · right
    obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hA
    have hL3 : 3 ≤ c.length := hc.three_le_length
    have hLne3 : c.length ≠ 3 := fun h3 =>
      not_containsTriangle_of_isBipartite hB (containsTriangle_of_odd_closed_walk_length_three h3)
    have hL_le4 : c.length ≤ 4 := by
      have := length_sub_one_le_graphRank_of_isCycle hc; omega
    have hL4 : c.length = 4 := by omega
    have hG4 : G.edgeSet.ncard = 4 :=
      edgeSet_ncard_eq_four_of_isBipartite_of_isCycle_length_four hB hc hL4 hr3
    -- `c`'s 4 edges equal `G.edgeSet`, so `G` is a 4-cycle graph.
    have hlist_eq : (c.edges.toFinset : Set (Sym2 (Fin 5))) = G.edgeSet := by
      apply Set.eq_of_subset_of_ncard_le
      · intro e he; rw [Finset.mem_coe, List.mem_toFinset] at he; exact c.edges_subset_edgeSet he
      · rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.edges_nodup,
          SimpleGraph.Walk.length_edges, hL4, hG4]
      · exact Set.toFinite _
    let f : Fin 4 → Fin 5 := fun i => c.getVert i.val
    have hf_inj : Function.Injective f := fun i j hij =>
      Fin.ext (cycle_getVert_injOn_Ico hc (by omega) (by omega) hij)
    have hstep : ∀ t : Fin 4, G.Adj (f t) (f ⟨(t.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      have h := c.adj_getVert_succ (i := t.val) (by omega)
      dsimp [f]
      by_cases h3 : t.val = 3
      · have hm : (t.val + 1) % 4 = 0 := by omega
        rw [hm, c.getVert_zero]
        have heq : c.getVert (t.val + 1) = v := by
          rw [show t.val + 1 = c.length by omega]; exact c.getVert_length
        rwa [heq] at h
      · have hm : (t.val + 1) % 4 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hm]
    have hmem_e : ∀ t : Fin 4, s(f t, f ⟨(t.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) ∈ c.edges.toFinset := by
      intro t
      rw [List.mem_toFinset]
      have h1 : c.edges[t.val]'(by rw [SimpleGraph.Walk.length_edges]; omega)
          = s(c.getVert t.val, c.getVert (t.val + 1)) :=
        walk_edges_getElem c t.val (by rw [SimpleGraph.Walk.length_edges]; omega)
      have ht : s(c.getVert t.val, c.getVert (t.val + 1)) ∈ c.edges := by
        rw [← h1]; exact List.getElem_mem _
      dsimp [f]
      by_cases h3 : t.val = 3
      · have hm : (t.val + 1) % 4 = 0 := by omega
        rw [hm, c.getVert_zero]
        have heq : c.getVert (t.val + 1) = v := by
          rw [show t.val + 1 = c.length by omega]; exact c.getVert_length
        rwa [heq] at ht
      · have hm : (t.val + 1) % 4 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hm]
    have h4set : c.edges.toFinset = {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 0)} := by
      apply Finset.Subset.antisymm
      · intro e he
        rw [List.mem_toFinset] at he
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
        rw [walk_edges_getElem c t ht]
        rw [SimpleGraph.Walk.length_edges, hL4] at ht
        have heq4 : c.getVert 4 = f 0 := by
          change c.getVert 4 = c.getVert 0
          rw [← hL4, c.getVert_length, c.getVert_zero]
        rcases t with _ | _ | _ | _ | t <;> (try omega) <;> simp [f, heq4]
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact hmem_e 0
        · exact hmem_e 1
        · exact hmem_e 2
        · exact hmem_e 3
    refine ⟨f, hf_inj, ?_, ?_⟩
    · intro i j
      have : G.Adj (f i) (f j) ↔ s(f i, f j) ∈ ({s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 0)} : Finset (Sym2 (Fin 5))) := by
        rw [← h4set, ← Finset.mem_coe, hlist_eq, SimpleGraph.mem_edgeSet]
      rw [this]
      have hd : ∀ a b : Fin 4, f a = f b ↔ a = b := fun a b => hf_inj.eq_iff
      fin_cases i <;> fin_cases j <;> simp [cycle4Adj, Sym2.eq_iff, hd]
    · intro a b hab
      have hm : s(a, b) ∈ ({s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 0)} : Finset (Sym2 (Fin 5))) := by
        rw [← h4set, ← Finset.mem_coe, hlist_eq, SimpleGraph.mem_edgeSet]; exact hab
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, 1, rfl, rfl⟩
      · exact ⟨1, 0, rfl, rfl⟩
      · exact ⟨1, 2, rfl, rfl⟩
      · exact ⟨2, 1, rfl, rfl⟩
      · exact ⟨2, 3, rfl, rfl⟩
      · exact ⟨3, 2, rfl, rfl⟩
      · exact ⟨3, 0, rfl, rfl⟩
      · exact ⟨0, 3, rfl, rfl⟩

noncomputable def forests3_5 : Finset (Finset (Sym2 (Fin 5))) :=
  ((allEdges 5).powersetCard 3).filter (fun T =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsAcyclic)

private lemma card_forests3_5 : forests3_5.card = 110 := by
  have hpart : (allEdges 5).powersetCard 3
      = forests3_5 ∪ (triangles 5).image triangleEdgeSet := by
    ext T
    simp only [Finset.mem_union, forests3_5, Finset.mem_filter, Finset.mem_image,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTsub, hcard3⟩
      set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
      by_cases hA : G.IsAcyclic
      · exact Or.inl ⟨⟨hTsub, hcard3⟩, hA⟩
      · right
        obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hA
        have h3 := hc.three_le_length
        have hle3 : c.length ≤ 3 := by
          have hsub : (c.edges.toFinset : Set (Sym2 (Fin 5))) ⊆ G.edgeSet := fun e he => by
            rw [Finset.mem_coe, List.mem_toFinset] at he; exact c.edges_subset_edgeSet he
          have := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.edges_nodup,
            SimpleGraph.Walk.length_edges, edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard3] at this
          exact this
        have hlen3 : c.length = 3 := by omega
        obtain ⟨S, hScard, hSclique⟩ := containsTriangle_of_odd_closed_walk_length_three hlen3
        have hsub : triangleEdgeSet S ⊆ T := fun e he => by
          rw [triangleEdgeSet, Finset.mem_image] at he
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
          rw [Finset.mem_offDiag] at hxy
          exact mem_of_fromEdgeSet_adj (hSclique (by simp [cliqueOn_adj, hxy.1, hxy.2.1, hxy.2.2]))
        refine ⟨S, mem_triangles.mpr hScard,
          (Finset.eq_of_subset_of_card_le hsub (by rw [triangleEdgeSet_card hScard, hcard3]))⟩
    · rintro (⟨h, _⟩ | ⟨S, hS, rfl⟩)
      · exact h
      · exact ⟨triangleEdgeSet_subset_allEdges S, triangleEdgeSet_card (mem_triangles.mp hS)⟩
  have hdisj : Disjoint forests3_5 ((triangles 5).image triangleEdgeSet) := by
    refine Finset.disjoint_left.mpr ?_
    intro T hF hTr
    have hA := (Finset.mem_filter.mp hF).2
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hTr
    rw [fromEdgeSet_triangleEdgeSet] at hA
    exact cliqueOn_not_bipartite (mem_triangles.mp hS) (by
      have := hA.isBipartite; exact this)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [← hpart] at hsum
  have h120 : ((allEdges 5).powersetCard 3).card = 120 := by
    rw [Finset.card_powersetCard, card_allEdges_5]; norm_num [Nat.choose]
  have h10 : ((triangles 5).image triangleEdgeSet).card = 10 := by
    rw [Finset.card_image_of_injOn (fun S hS S' hS' h =>
      triangleEdgeSet_injective (mem_triangles.mp hS) (mem_triangles.mp hS') h)]
    have htr_eq : triangles 5 = (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
      ext S; simp [triangles]
    rw [htr_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    norm_num [Nat.choose]
  omega

private lemma fin4_cycle_cases_5 (a b c d : Fin 4)
    (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h12 : b ≠ c) (h13 : b ≠ d) (h23 : c ≠ d) :
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 4))) =
      {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} ∨
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 4))) =
      {s(0, 1), s(1, 3), s(3, 2), s(2, 0)} ∨
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 4))) =
      {s(0, 2), s(2, 1), s(1, 3), s(3, 0)} := by
  have hrot1 : ∀ x y z w : Fin 4,
      ({s(x, y), s(y, z), s(z, w), s(w, x)} : Finset (Sym2 (Fin 4)))
        = {s(y, z), s(z, w), s(w, x), s(x, y)} := fun x y z w => by
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hrev : ∀ x y z w : Fin 4,
      ({s(x, y), s(y, z), s(z, w), s(w, x)} : Finset (Sym2 (Fin 4)))
        = {s(x, w), s(w, z), s(z, y), s(y, x)} := fun x y z w => by
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := y) (b := z),
      Sym2.eq_swap (a := z) (b := w), Sym2.eq_swap (a := w) (b := x)]; tauto
  have hbase : ∀ x y z : Fin 4,
      (0 : Fin 4) ≠ x → (0 : Fin 4) ≠ y → (0 : Fin 4) ≠ z →
      x ≠ y → x ≠ z → y ≠ z →
      ({s(0, x), s(x, y), s(y, z), s(z, 0)} : Finset (Sym2 (Fin 4))) =
        {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} ∨
      ({s(0, x), s(x, y), s(y, z), s(z, 0)} : Finset (Sym2 (Fin 4))) =
        {s(0, 1), s(1, 3), s(3, 2), s(2, 0)} ∨
      ({s(0, x), s(x, y), s(y, z), s(z, 0)} : Finset (Sym2 (Fin 4))) =
        {s(0, 2), s(2, 1), s(1, 3), s(3, 0)} := by
    intro x y z hx0 hy0 hz0 hxy hxz hyz
    have hfin : ∀ t : Fin 4, t ≠ 0 → t = 1 ∨ t = 2 ∨ t = 3 := fun t ht => by
      have : t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := by
        have h0 : t.val ≠ 0 := fun h => ht (Fin.ext h); omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hfin x hx0.symm with rfl | rfl | rfl <;>
    rcases hfin y hy0.symm with rfl | rfl | rfl <;>
    rcases hfin z hz0.symm with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz
      | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      | (rw [hrev]; exact Or.inl rfl)
      | (rw [hrev]; exact Or.inr (Or.inl rfl))
      | (rw [hrev]; exact Or.inr (Or.inr rfl))
  have hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
    by_contra h; push Not at h
    have hle : ∀ t : Fin 4, t ≠ 0 → t.val = 1 ∨ t.val = 2 ∨ t.val = 3 := fun t ht => by
      have : t.val ≠ 0 := fun e => ht (Fin.ext e); omega
    have := hle a h.1; have := hle b h.2.1; have := hle c h.2.2.1; have := hle d h.2.2.2
    have : a.val ≠ b.val := fun e => h01 (Fin.ext e)
    have : a.val ≠ c.val := fun e => h02 (Fin.ext e)
    have : a.val ≠ d.val := fun e => h03 (Fin.ext e)
    have : b.val ≠ c.val := fun e => h12 (Fin.ext e)
    have : b.val ≠ d.val := fun e => h13 (Fin.ext e)
    have : c.val ≠ d.val := fun e => h23 (Fin.ext e)
    omega
  rcases hzero with rfl | rfl | rfl | rfl
  · exact hbase b c d h01 h02 h03 h12 h13 h23
  · rw [hrot1]; exact hbase c d a h12 h13 h01.symm h23 h02.symm h03.symm
  · rw [hrot1, hrot1]; exact hbase d a b h23 h02.symm h12.symm h03.symm h13.symm h01
  · rw [hrot1, hrot1, hrot1]; exact hbase a b c h03.symm h13.symm h23.symm h01 h02 h12

private def mkE5 (v : Fin 5) (a b c d : Fin 4) : Finset (Sym2 (Fin 5)) :=
  {s(v.succAbove a, v.succAbove b), s(v.succAbove b, v.succAbove c),
   s(v.succAbove c, v.succAbove d), s(v.succAbove d, v.succAbove a)}

private def E3_5 (v : Fin 5) : Finset (Finset (Sym2 (Fin 5))) :=
  {mkE5 v 0 1 2 3, mkE5 v 0 1 3 2, mkE5 v 0 2 1 3}

private lemma card_fourCycles_5_omitting (v : Fin 5) :
    ((fourCycles 5).filter (fun C => v ∉ fourVerts C)).card = 3 := by
  have he4_inj : Function.Injective (v.succAbove) := Fin.succAbove_right_injective
  have hcard_E3 : (E3_5 v).card = 3 := by
    have h12' : mkE5 v 0 1 2 3 ≠ mkE5 v 0 1 3 2 := by
      intro heq
      have hm : s(v.succAbove 1, v.succAbove 2) ∈ mkE5 v 0 1 3 2 := by rw [← heq]; simp [mkE5]
      simp only [mkE5, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, he4_inj.eq_iff] at hm
      revert hm; decide
    have h13' : mkE5 v 0 1 2 3 ≠ mkE5 v 0 2 1 3 := by
      intro heq
      have hm : s(v.succAbove 0, v.succAbove 1) ∈ mkE5 v 0 2 1 3 := by rw [← heq]; simp [mkE5]
      simp only [mkE5, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, he4_inj.eq_iff] at hm
      revert hm; decide
    have h23' : mkE5 v 0 1 3 2 ≠ mkE5 v 0 2 1 3 := by
      intro heq
      have hm : s(v.succAbove 0, v.succAbove 1) ∈ mkE5 v 0 2 1 3 := by rw [← heq]; simp [mkE5]
      simp only [mkE5, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, he4_inj.eq_iff] at hm
      revert hm; decide
    unfold E3_5
    rw [Finset.card_insert_of_notMem (by simp [h12', h13']),
      Finset.card_insert_of_notMem (by simp [h23']), Finset.card_singleton]
  have hEq_card : ((fourCycles 5).filter (fun C => v ∉ fourVerts C)).card = (E3_5 v).card := by
    refine Finset.card_bij (fun C _ => fourEdgeFinset C) ?_ ?_ ?_
    · intro C hC
      have hCis := mem_fourCycles.mp (Finset.mem_filter.mp hC).1
      have hv := (Finset.mem_filter.mp hC).2
      obtain ⟨g, hg_inj, hiff, hsurj⟩ := hCis
      have hrange : ∀ i : Fin 4, ∃ j : Fin 4, v.succAbove j = g i := fun i => by
        have hne : g i ≠ v := fun heq => hv (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, g ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩,
            by rw [← heq]; exact (hiff _ _).mpr (Or.inl rfl)⟩)
        exact Fin.exists_succAbove_eq hne
      let π : Fin 4 → Fin 4 := fun i => Classical.choose (hrange i)
      have hπ_spec : ∀ i, v.succAbove (π i) = g i := fun i => Classical.choose_spec (hrange i)
      have hπ_inj : Function.Injective π := fun i j h => hg_inj (by rw [← hπ_spec i, ← hπ_spec j, h])
      have hE_eq : fourEdgeFinset C
          = ({s(π 0, π 1), s(π 1, π 2), s(π 2, π 3), s(π 3, π 0)} : Finset (Sym2 (Fin 4))).image (Sym2.map v.succAbove) := by
        ext e; induction e using Sym2.ind with | _ x y =>
        simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hxy
          obtain ⟨i, j, rfl, rfl⟩ := hsurj x y hxy
          have hij := (hiff i j).mp hxy
          refine ⟨s(π i, π j), ?_, by simp [hπ_spec]⟩
          fin_cases i <;> fin_cases j <;> simp [cycle4Adj] at hij ⊢
        · rintro ⟨f, hf, hmap⟩
          rcases hf with rfl | rfl | rfl | rfl <;>
            simp only [Sym2.map_mk, hπ_spec, Sym2.eq_iff] at hmap <;>
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact (hiff _ _).mpr (by simp [cycle4Adj])
      have himg : ∀ a b c d : Fin 4,
          ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 4))).image (Sym2.map v.succAbove) = mkE5 v a b c d := by
        intro a b c d; simp [mkE5, Finset.image_insert, Finset.image_singleton]
      rw [hE_eq]
      unfold E3_5
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases fin4_cycle_cases_5 (π 0) (π 1) (π 2) (π 3)
          (fun h => absurd (hπ_inj h) (by decide)) (fun h => absurd (hπ_inj h) (by decide))
          (fun h => absurd (hπ_inj h) (by decide)) (fun h => absurd (hπ_inj h) (by decide))
          (fun h => absurd (hπ_inj h) (by decide)) (fun h => absurd (hπ_inj h) (by decide))
        with h | h | h
      · left; rw [h, himg]
      · right; left; rw [h, himg]
      · right; right; rw [h, himg]
    · intro C1 _ C2 _ hEq
      rw [← fromEdgeSet_fourEdgeFinset C1, ← fromEdgeSet_fourEdgeFinset C2, hEq]
    · intro E hE
      have hmk : ∀ a b c d : Fin 4,
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          ∃ C ∈ (fourCycles 5).filter (fun C => v ∉ fourVerts C), fourEdgeFinset C = mkE5 v a b c d := by
        intro a b c d hab hac had hbc hbd hcd
        let p : Fin 4 → Fin 4 := ![a, b, c, d]
        have hp_inj : Function.Injective p := by
          intro i j h; fin_cases i <;> fin_cases j <;> simp [p] at h
          all_goals first
            | rfl | exact absurd h hab | exact absurd h.symm hab
            | exact absurd h hac | exact absurd h.symm hac
            | exact absurd h had | exact absurd h.symm had
            | exact absurd h hbc | exact absurd h.symm hbc
            | exact absurd h hbd | exact absurd h.symm hbd
            | exact absurd h hcd | exact absurd h.symm hcd
        let C : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet (mkE5 v a b c d : Set (Sym2 (Fin 5)))
        have hC_adj : ∀ x y : Fin 5, C.Adj x y ↔ s(x, y) ∈ mkE5 v a b c d := by
          intro x y; rw [SimpleGraph.fromEdgeSet_adj]; constructor
          · exact And.left
          · intro hm; refine ⟨hm, ?_⟩
            rintro rfl; simp only [mkE5, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, he4_inj.eq_iff] at hm
            rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
              | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hab (he4_inj (h1.symm.trans h2))
            · exact hab (he4_inj (h2.symm.trans h1))
            · exact hbc (he4_inj (h1.symm.trans h2))
            · exact hbc (he4_inj (h2.symm.trans h1))
            · exact hcd (he4_inj (h1.symm.trans h2))
            · exact hcd (he4_inj (h2.symm.trans h1))
            · exact had (he4_inj (h2.symm.trans h1))
            · exact had (he4_inj (h1.symm.trans h2))
        refine ⟨C, Finset.mem_filter.mpr ⟨mem_fourCycles.mpr ⟨v.succAbove ∘ p, he4_inj.comp hp_inj, ?_, ?_⟩, ?_⟩, ?_⟩
        · intro i j; rw [hC_adj]; simp only [Function.comp_apply, mkE5, Finset.mem_insert,
            Finset.mem_singleton, Sym2.eq_iff, he4_inj.eq_iff]
          fin_cases i <;> fin_cases j <;>
            simp [p, cycle4Adj, hab, hac, had, hbc, hbd, hcd,
              hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
        · intro x y hxy; rw [hC_adj] at hxy
          simp only [mkE5, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hxy
          rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨0, 1, rfl, rfl⟩
          · exact ⟨1, 0, rfl, rfl⟩
          · exact ⟨1, 2, rfl, rfl⟩
          · exact ⟨2, 1, rfl, rfl⟩
          · exact ⟨2, 3, rfl, rfl⟩
          · exact ⟨3, 2, rfl, rfl⟩
          · exact ⟨3, 0, rfl, rfl⟩
          · exact ⟨0, 3, rfl, rfl⟩
        · intro hv
          have ⟨w, hvw⟩ : ∃ w, C.Adj v w := by unfold fourVerts at hv; simpa using hv
          rw [hC_adj] at hvw
          simp only [mkE5, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hvw
          rcases hvw with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
            | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;>
            exact Fin.succAbove_ne v _ h.symm
        · ext e; induction e using Sym2.ind with | _ x y =>
          simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            SimpleGraph.mem_edgeSet, hC_adj]
      unfold E3_5 at hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl | rfl
      · obtain ⟨C, hCm, hCe⟩ := hmk 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨C, hCm, hCe⟩
      · obtain ⟨C, hCm, hCe⟩ := hmk 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨C, hCm, hCe⟩
      · obtain ⟨C, hCm, hCe⟩ := hmk 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨C, hCm, hCe⟩
  rw [hEq_card, hcard_E3]

private lemma card_fourCycles_5 : (fourCycles 5).card = 15 := by
  have hbij : (fourCycles 5).card = ∑ v : Fin 5, ((fourCycles 5).filter (fun C => v ∉ fourVerts C)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext C
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hC; obtain ⟨v, hv, _⟩ := exists_unique_outside_fourCycle (mem_fourCycles.mp hC)
        exact ⟨v, hC, hv⟩
      · rintro ⟨_, hC, _⟩; exact hC
    · intro v1 _ v2 _ hne
      refine Finset.disjoint_left.mpr ?_
      intro C h1 h2
      have hC := mem_fourCycles.mp (Finset.mem_filter.mp h1).1
      exact hne ((exists_unique_outside_fourCycle hC).unique
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  rw [hbij, Finset.sum_congr rfl (fun v _ => card_fourCycles_5_omitting v), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_fin]

/-- Every 3-edge forest `T` is contained in at most one 4-cycle on `Fin 5`. -/
private lemma fourCycles_containing_card_le_one {T : Finset (Sym2 (Fin 5))}
    (hT : T ∈ forests3_5) :
    ((fourCycles 5).filter (fun C => T ⊆ fourEdgeFinset C)).card ≤ 1 := by
  have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
  have hTsub : T ⊆ allEdges 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
  refine Finset.card_le_one.mpr ?_
  intro C1 hC1 C2 hC2
  have h1 := mem_fourCycles.mp (Finset.mem_filter.mp hC1).1
  have h2 := mem_fourCycles.mp (Finset.mem_filter.mp hC2).1
  have hsub1 : T ⊆ fourEdgeFinset C1 := (Finset.mem_filter.mp hC1).2
  have hsub2 : T ⊆ fourEdgeFinset C2 := (Finset.mem_filter.mp hC2).2
  -- All 4 vertices of `C1` and `C2` must be the endpoints of `T`!
  have hv_sub : ∀ (C : SimpleGraph (Fin 5)), IsFourCycleGraph C → T ⊆ fourEdgeFinset C →
      (T.biUnion (fun e => {e.out.1, e.out.2})) = fourVerts C := by
    intro C hC hsub
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨e, heT, hxe⟩ := Finset.mem_biUnion.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      exact mem_fourVerts_of_edge (hsub heT) (by rw [← sym2_out_eq e, Sym2.mem_iff]; exact hxe)
    · rw [card_fourVerts_of_isFourCycleGraph hC]
      by_contra hlt
      have hcard_le3 : (T.biUnion (fun e => {e.out.1, e.out.2})).card ≤ 3 := by omega
      have hch : T.card ≤ Nat.choose (T.biUnion (fun e => {e.out.1, e.out.2})).card 2 := by
        let V := T.biUnion (fun e => {e.out.1, e.out.2})
        have hs : T ⊆ V.offDiag.image Sym2.mk.uncurry := fun e he => by
          have hne := edge_ne_of_mem_allEdges_5 (hTsub he)
          exact Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
            Finset.mem_offDiag.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩,
              Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, hne⟩,
            by simp [Function.uncurry, sym2_out_eq e]⟩
        calc T.card ≤ (V.offDiag.image Sym2.mk.uncurry).card := Finset.card_le_card hs
          _ = Nat.choose V.card 2 := Sym2.card_image_offDiag V
      have hV3 : (T.biUnion (fun e => {e.out.1, e.out.2})).card = 3 := by
        have hch3 : 3 ≤ Nat.choose (T.biUnion (fun e => {e.out.1, e.out.2})).card 2 := by
          rw [← hTcard]; exact hch
        set m := (T.biUnion (fun e => {e.out.1, e.out.2})).card
        by_contra hne3
        have hm2 : m ≤ 2 := by omega
        have : Nat.choose m 2 ≤ 1 := by
          rcases m with _ | _ | _ | m <;> (try omega) <;> norm_num [Nat.choose]
        omega
      -- Then `T` is a triangle on `V`, contradicting `IsAcyclic`!
      have hA := (Finset.mem_filter.mp hT).2
      obtain ⟨a, b, c, hab, hac, hbc, hVeq⟩ := Finset.card_eq_three.mp hV3
      have hTeq : T = triangleEdgeSet {a, b, c} := by
        apply Finset.eq_of_subset_of_card_le
        · intro e he
          have hne := edge_ne_of_mem_allEdges_5 (hTsub he)
          have h1v : e.out.1 ∈ ({a, b, c} : Finset (Fin 5)) :=
            hVeq ▸ Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
          have h2v : e.out.2 ∈ ({a, b, c} : Finset (Fin 5)) :=
            hVeq ▸ Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
          rw [← sym2_out_eq e, triangleEdgeSet, Finset.mem_image]
          exact ⟨(e.out.1, e.out.2), Finset.mem_offDiag.mpr ⟨h1v, h2v, hne⟩, rfl⟩
        · rw [triangleEdgeSet_card (by simp [Finset.card_insert_of_notMem, hab, hac, hbc]), hTcard]
      rw [hTeq, fromEdgeSet_triangleEdgeSet] at hA
      exact cliqueOn_not_bipartite (by simp [Finset.card_insert_of_notMem, hab, hac, hbc]) hA.isBipartite
  -- The missing edge in both `C1` and `C2` must connect the two odd-degree vertices of `T`!
  have hodd_pair : ∀ (C : SimpleGraph (Fin 5)), IsFourCycleGraph C → T ⊆ fourEdgeFinset C →
      ∀ e ∈ fourEdgeFinset C \ T,
        ∀ x : Fin 5, x ∈ e ↔ Odd ((T.filter (fun f => x ∈ f)).card) := by
    intro C hC hsub e he x
    have hdiff : (fourEdgeFinset C \ T).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [fourEdgeFinset_card_of_isFourCycleGraph hC, hTcard] at this; omega
    obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hdiff
    have he_eq : e = e0 := by simpa [he0] using he
    have hC_eq : fourEdgeFinset C = insert e T := by
      ext y; constructor
      · intro hy; by_cases hyT : y ∈ T
        · exact Finset.mem_insert_of_mem hyT
        · have : y ∈ fourEdgeFinset C \ T := Finset.mem_sdiff.mpr ⟨hy, hyT⟩
          rw [he0, Finset.mem_singleton] at this
          rw [he_eq, this]; exact Finset.mem_insert_self e0 T
      · intro hy; rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact (Finset.mem_sdiff.mp he).1
        · exact hsub hyT
    have he_notT : e ∉ T := (Finset.mem_sdiff.mp he).2
    have hdeg_C : (fourEdgeFinset C |>.filter (fun f => x ∈ f)).card = 2 ∨
        (fourEdgeFinset C |>.filter (fun f => x ∈ f)).card = 0 := by
      obtain ⟨g, hg_inj, hiff, hsurj⟩ := hC
      by_cases hx : ∃ i : Fin 4, g i = x
      · obtain ⟨i, rfl⟩ := hx; left
        have hEq : (fourEdgeFinset C).filter (fun f => g i ∈ f)
            = {s(g i, g ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩),
               s(g i, g ⟨(i.val + 3) % 4, Nat.mod_lt _ (by omega)⟩)} := by
          ext f; induction f using Sym2.ind with | _ a b =>
          simp only [Finset.mem_filter, fourEdgeFinset, Finset.mem_univ, true_and,
            SimpleGraph.mem_edgeSet, Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
          constructor
          · rintro ⟨hab, rfl | rfl⟩
            · obtain ⟨i', j, hi', hj⟩ := hsurj _ _ hab
              have : i' = i := hg_inj hi'.symm; subst i'; subst b
              have hadj := (hiff i j).mp hab
              fin_cases i <;> fin_cases j <;> simp [cycle4Adj, Sym2.eq_iff] at hadj ⊢
            · obtain ⟨j, i', hj, hi'⟩ := hsurj _ _ hab
              have : i' = i := hg_inj hi'.symm; subst i'; subst a
              have hadj := (hiff j i).mp hab
              fin_cases i <;> fin_cases j <;> simp [cycle4Adj, Sym2.eq_iff] at hadj ⊢
          · rintro (h | h) <;> rw [Sym2.eq_iff] at h <;>
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have ha : cycle4Adj i ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ := Or.inl rfl
              exact ⟨(hiff _ _).mpr ha, Or.inl rfl⟩
            · have ha : cycle4Adj ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩ i := by
                fin_cases i <;> simp [cycle4Adj]
              exact ⟨(hiff _ _).mpr ha, Or.inr rfl⟩
            · have ha : cycle4Adj i ⟨(i.val + 3) % 4, Nat.mod_lt _ (by omega)⟩ := by
                fin_cases i <;> simp [cycle4Adj]
              exact ⟨(hiff _ _).mpr ha, Or.inl rfl⟩
            · have ha : cycle4Adj ⟨(i.val + 3) % 4, Nat.mod_lt _ (by omega)⟩ i := by
                fin_cases i <;> simp [cycle4Adj]
              exact ⟨(hiff _ _).mpr ha, Or.inr rfl⟩
        rw [hEq, Finset.card_pair]
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · have := hg_inj h2; fin_cases i <;> simp at this
        · have := hg_inj h1; fin_cases i <;> simp at this
      · right
        apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        have hm := (Finset.mem_filter.mp hf).1
        have hxf := (Finset.mem_filter.mp hf).2
        induction f using Sym2.ind with | _ a b =>
        simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeSet] at hm
        obtain ⟨i, j, rfl, rfl⟩ := hsurj a b hm
        simp only [Sym2.mem_iff] at hxf
        rcases hxf with rfl | rfl
        · exact hx ⟨i, rfl⟩
        · exact hx ⟨j, rfl⟩
    have hsplit : ((fourEdgeFinset C).filter (fun f => x ∈ f)).card
        = (if x ∈ e then 1 else 0) + (T.filter (fun f => x ∈ f)).card := by
      rw [hC_eq, Finset.filter_insert]
      split_ifs with hxe
      · rw [Finset.card_insert_of_notMem (fun hm => he_notT (Finset.mem_filter.mp hm).1)]; omega
      · omega
    rcases hdeg_C with h2 | h0
    · constructor
      · intro hxe; rw [if_pos hxe] at hsplit; exact ⟨0, by omega⟩
      · intro ⟨r, hr⟩; by_contra hxe; rw [if_neg hxe] at hsplit; omega
    · constructor
      · intro hxe; rw [if_pos hxe] at hsplit; omega
      · intro ⟨r, hr⟩; by_contra hxe; rw [if_neg hxe] at hsplit; omega
  have hd1 : (fourEdgeFinset C1 \ T).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hsub1
    rw [fourEdgeFinset_card_of_isFourCycleGraph h1, hTcard] at this; omega
  have hd2 : (fourEdgeFinset C2 \ T).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hsub2
    rw [fourEdgeFinset_card_of_isFourCycleGraph h2, hTcard] at this; omega
  obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp hd1
  obtain ⟨e2, he2⟩ := Finset.card_eq_one.mp hd2
  have he_eq : e1 = e2 := by
    have hm1 : e1 ∈ fourEdgeFinset C1 \ T := by rw [he1]; exact Finset.mem_singleton_self e1
    have hm2 : e2 ∈ fourEdgeFinset C2 \ T := by rw [he2]; exact Finset.mem_singleton_self e2
    have hmem_iff : ∀ x : Fin 5, x ∈ e1 ↔ x ∈ e2 := fun x =>
      (hodd_pair C1 h1 hsub1 e1 hm1 x).trans (hodd_pair C2 h2 hsub2 e2 hm2 x).symm
    have hne1 := edge_ne_of_mem_allEdges_5 (fourEdgeFinset_subset_allEdges C1 (Finset.mem_sdiff.mp hm1).1)
    have hne2 := edge_ne_of_mem_allEdges_5 (fourEdgeFinset_subset_allEdges C2 (Finset.mem_sdiff.mp hm2).1)
    have ha : e1.out.1 ∈ e2 := (hmem_iff _).mp (by
      have hm : e1.out.1 ∈ s(e1.out.1, e1.out.2) := Sym2.mem_mk_left _ _
      rwa [sym2_out_eq e1] at hm)
    have hb : e1.out.2 ∈ e2 := (hmem_iff _).mp (by
      have hm : e1.out.2 ∈ s(e1.out.1, e1.out.2) := Sym2.mem_mk_right _ _
      rwa [sym2_out_eq e1] at hm)
    rw [← sym2_out_eq e2, Sym2.mem_iff] at ha hb
    rw [← sym2_out_eq e1, ← sym2_out_eq e2]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne1
    · rw [ha, hb]
    · rw [ha, hb, Sym2.eq_swap]
    · exact absurd (ha.trans hb.symm) hne1
  have hE_eq : fourEdgeFinset C1 = fourEdgeFinset C2 := by
    ext y; constructor
    · intro hy; by_cases hyT : y ∈ T
      · exact hsub2 hyT
      · have hy1 : y ∈ fourEdgeFinset C1 \ T := Finset.mem_sdiff.mpr ⟨hy, hyT⟩
        rw [he1, Finset.mem_singleton] at hy1
        exact (Finset.mem_sdiff.mp (by rw [he2, ← he_eq, ← hy1]; simp : y ∈ fourEdgeFinset C2 \ T)).1
    · intro hy; by_cases hyT : y ∈ T
      · exact hsub1 hyT
      · have hy2 : y ∈ fourEdgeFinset C2 \ T := Finset.mem_sdiff.mpr ⟨hy, hyT⟩
        rw [he2, Finset.mem_singleton] at hy2
        exact (Finset.mem_sdiff.mp (by rw [he1, he_eq, ← hy2]; simp : y ∈ fourEdgeFinset C1 \ T)).1
  rw [← fromEdgeSet_fourEdgeFinset C1, ← fromEdgeSet_fourEdgeFinset C2, hE_eq]

noncomputable def w3_5 (T : Finset (Sym2 (Fin 5))) : ℝ :=
  1 - (1 / 4 : ℝ) * (((fourCycles 5).filter (fun C => T ⊆ fourEdgeFinset C)).card : ℝ)

lemma w3_5_nonneg {T : Finset (Sym2 (Fin 5))} (hT : T ∈ forests3_5) : 0 ≤ w3_5 T := by
  unfold w3_5
  have hle : (((fourCycles 5).filter (fun C => T ⊆ fourEdgeFinset C)).card : ℝ) ≤ 1 := by
    exact_mod_cast fourCycles_containing_card_le_one hT
  linarith

lemma sum_w3_5 : ∑ T ∈ forests3_5, w3_5 T = 95 := by
  unfold w3_5
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hdc : ∑ T ∈ forests3_5, (((fourCycles 5).filter (fun C => T ⊆ fourEdgeFinset C)).card : ℝ)
      = ∑ C ∈ fourCycles 5, ((forests3_5.filter (fun T => T ⊆ fourEdgeFinset C)).card : ℝ) := by
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hdc]
  have h4 : ∀ C ∈ fourCycles 5, (forests3_5.filter (fun T => T ⊆ fourEdgeFinset C)).card = 4 := by
    intro C hC
    have hCis := mem_fourCycles.mp hC
    have hEq : forests3_5.filter (fun T => T ⊆ fourEdgeFinset C)
        = (fourEdgeFinset C).image (fun e => (fourEdgeFinset C).erase e) := by
      ext T; constructor
      · intro hT
        have hF := (Finset.mem_filter.mp hT).1
        have hsub := (Finset.mem_filter.mp hT).2
        have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).2
        have hdiff : (fourEdgeFinset C \ T).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hsub
          rw [fourEdgeFinset_card_of_isFourCycleGraph hCis, hcard3] at this; omega
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff
        have he_in : e ∈ fourEdgeFinset C :=
          (Finset.mem_sdiff.mp (by rw [he]; exact Finset.mem_singleton_self e : e ∈ fourEdgeFinset C \ T)).1
        refine Finset.mem_image.mpr ⟨e, he_in, ?_⟩
        ext x; constructor
        · intro hx; have hxe := Finset.mem_erase.mp hx
          by_contra hxT
          have : x ∈ fourEdgeFinset C \ T := Finset.mem_sdiff.mpr ⟨hxe.2, hxT⟩
          rw [he, Finset.mem_singleton] at this; exact hxe.1 this
        · intro hx; refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
          rintro rfl
          have hmem : x ∈ fourEdgeFinset C \ T := by rw [he]; exact Finset.mem_singleton_self x
          exact (Finset.mem_sdiff.mp hmem).2 hx
      · intro hT
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hT
        have heC : e ∈ C.edgeSet := (Finset.mem_filter.mp he).2
        have hsf := delete_edge_isSpanningForest_of_isFourCycleGraph hCis heC
        have hEqD : SimpleGraph.fromEdgeSet (((fourEdgeFinset C).erase e : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))
            = C.deleteEdges {e} := by
          apply SimpleGraph.ext; funext a b; apply propext
          rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.deleteEdges_adj]
          simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_singleton_iff,
            fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
          exact ⟨fun ⟨⟨hne, h⟩, _⟩ => ⟨h, hne⟩, fun ⟨h, hne⟩ => ⟨⟨hne, h⟩, C.ne_of_adj h⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
          Finset.erase_subset _ _⟩
        · exact (Finset.erase_subset _ _).trans (fourEdgeFinset_subset_allEdges C)
        · rw [Finset.card_erase_of_mem he, fourEdgeFinset_card_of_isFourCycleGraph hCis]
        · rw [hEqD]; exact hsf.2.1
    rw [hEq, Finset.card_image_of_injOn]
    · exact fourEdgeFinset_card_of_isFourCycleGraph hCis
    · intro e1 he1 e2 he2 hEq'
      by_contra hne
      dsimp only at hEq'
      have : e1 ∈ (fourEdgeFinset C).erase e2 := Finset.mem_erase.mpr ⟨hne, he1⟩
      rw [← hEq'] at this; exact (Finset.mem_erase.mp this).1 rfl
  rw [Finset.sum_congr rfl (fun C hC => by rw [h4 C hC]), Finset.sum_const, nsmul_eq_mul,
    card_forests3_5, card_fourCycles_5]
  norm_num

private lemma card_fourCycles_containing_perm (σ : Equiv.Perm (Fin 5))
    (T : Finset (Sym2 (Fin 5))) :
    ((fourCycles 5).filter (fun C => T.image (Sym2.map σ) ⊆ fourEdgeFinset C)).card
      = ((fourCycles 5).filter (fun C => T ⊆ fourEdgeFinset C)).card := by
  have hcomp' : ∀ (x : Sym2 (Fin 5)), Sym2.map σ.symm (Sym2.map σ x) = x := fun x => by
    induction x using Sym2.ind with | _ a b => simp
  have hmap_is : ∀ (τ : Equiv.Perm (Fin 5)) (C : SimpleGraph (Fin 5)),
      IsFourCycleGraph C → IsFourCycleGraph (C.map τ.toEmbedding) := by
    intro τ C ⟨f, hf_inj, hiff, hsurj⟩
    refine ⟨τ ∘ f, τ.injective.comp hf_inj, ?_, ?_⟩
    · intro i j
      change (C.map τ.toEmbedding).Adj (τ (f i)) (τ (f j)) ↔ cycle4Adj i j
      rw [SimpleGraph.map_adj]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        have ha' : a = f i := τ.injective ha
        have hb' : b = f j := τ.injective hb
        subst a; subst b; exact (hiff i j).mp hab
      · intro h; exact ⟨f i, f j, (hiff i j).mpr h, rfl, rfl⟩
    · intro a b hab
      rw [SimpleGraph.map_adj] at hab
      obtain ⟨x, y, hxy, hx, hy⟩ := hab
      obtain ⟨i, j, rfl, rfl⟩ := hsurj x y hxy
      exact ⟨i, j, hx.symm, hy.symm⟩
  have hmap_inv : ∀ (τ : Equiv.Perm (Fin 5)) (C : SimpleGraph (Fin 5)),
      (C.map τ.symm.toEmbedding).map τ.toEmbedding = C := by
    intro τ C; apply SimpleGraph.ext; funext a b; apply propext
    simp only [SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩; simpa using huv
    · intro hab; exact ⟨τ.symm a, τ.symm b, ⟨a, b, hab, rfl, rfl⟩, by simp, by simp⟩
  have hmap_inv' : ∀ (τ : Equiv.Perm (Fin 5)) (C : SimpleGraph (Fin 5)),
      (C.map τ.toEmbedding).map τ.symm.toEmbedding = C := by
    intro τ C; apply SimpleGraph.ext; funext a b; apply propext
    simp only [SimpleGraph.map_adj]
    constructor
    · rintro ⟨x, y, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩; simpa using huv
    · intro hab; exact ⟨τ a, τ b, ⟨a, b, hab, rfl, rfl⟩, by simp, by simp⟩
  refine Finset.card_bij (fun C _ => C.map σ.symm.toEmbedding) ?_ ?_ ?_
  · intro C hC
    have hCis := mem_fourCycles.mp (Finset.mem_filter.mp hC).1
    have hsub := (Finset.mem_filter.mp hC).2
    refine Finset.mem_filter.mpr ⟨mem_fourCycles.mpr (hmap_is σ.symm C hCis), ?_⟩
    intro x hx
    have hmx := hsub (Finset.mem_image_of_mem _ hx)
    simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.edgeSet_map, Set.mem_image] at hmx ⊢
    exact ⟨Sym2.map σ x, hmx, hcomp' x⟩
  · intro C1 _ C2 _ hEq
    rw [← hmap_inv σ C1, ← hmap_inv σ C2, hEq]
  · intro C hC
    have hCis := mem_fourCycles.mp (Finset.mem_filter.mp hC).1
    have hsub := (Finset.mem_filter.mp hC).2
    refine ⟨C.map σ.toEmbedding, Finset.mem_filter.mpr ⟨mem_fourCycles.mpr (hmap_is σ C hCis), ?_⟩,
      hmap_inv' σ C⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hmy := hsub hy
    simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.edgeSet_map, Set.mem_image] at hmy ⊢
    exact ⟨y, hmy, rfl⟩

lemma edge_weight_w3_5 {e : Sym2 (Fin 5)} (he : e ∈ allEdges 5) :
    ∑ T ∈ forests3_5.filter (fun T => e ∈ T), w3_5 T = 57 / 2 := by
  let wt (x : Sym2 (Fin 5)) : ℝ := ∑ T ∈ forests3_5.filter (fun T => x ∈ T), w3_5 T
  have hcomp : ∀ (σ : Equiv.Perm (Fin 5)) (x : Sym2 (Fin 5)),
      Sym2.map σ (Sym2.map σ.symm x) = x := fun σ x => by
    induction x using Sym2.ind with | _ a b => simp
  have hcomp' : ∀ (σ : Equiv.Perm (Fin 5)) (x : Sym2 (Fin 5)),
      Sym2.map σ.symm (Sym2.map σ x) = x := fun σ x => by
    induction x using Sym2.ind with | _ a b => simp
  have hw3_perm : ∀ (σ : Equiv.Perm (Fin 5)) (T : Finset (Sym2 (Fin 5))),
      w3_5 (T.image (Sym2.map σ)) = w3_5 T := by
    intro σ T; unfold w3_5; rw [card_fourCycles_containing_perm σ T]
  have hwt_perm : ∀ (σ : Equiv.Perm (Fin 5)) (x : Sym2 (Fin 5)), wt (Sym2.map σ x) = wt x := by
    intro σ x
    dsimp [wt]
    refine Finset.sum_bij (fun T _ => T.image (Sym2.map σ.symm)) ?_ ?_ ?_ ?_
    · intro T hT
      have hF := Finset.mem_filter.mp hT
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF.1).1
      have hA := (Finset.mem_filter.mp hF.1).2
      have hG := fromEdgeSet_image_perm T hP.1 σ.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_allEdges_sym2_map_iff z σ.symm).mpr (hP.1 hz)
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective σ.symm.injective), hP.2]
      · rw [hG]
        by_contra hna
        obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hna
        have hiso : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) ≃g
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).map σ.symm :=
          ⟨σ.symm, by
            intro a b
            change (SimpleGraph.map σ.symm.toEmbedding _).Adj _ _ ↔ _
            rw [SimpleGraph.map_adj]; constructor
            · rintro ⟨x, y, hxy, hx, hy⟩
              have := σ.symm.injective hx; have := σ.symm.injective hy; subst x; subst y; exact hxy
            · intro h; exact ⟨a, b, h, rfl, rfl⟩⟩
        exact hA (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)
      · exact (Finset.mem_image.mpr ⟨Sym2.map σ x, hF.2, hcomp' σ x⟩)
    · intro T1 _ T2 _ hEq
      have h1 : (T1.image (Sym2.map σ.symm)).image (Sym2.map σ) = T1 := by ext y; simp [hcomp, hcomp']
      have h2 : (T2.image (Sym2.map σ.symm)).image (Sym2.map σ) = T2 := by ext y; simp [hcomp, hcomp']
      rw [← h1, ← h2, hEq]
    · intro U hU
      have hF := Finset.mem_filter.mp hU
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF.1).1
      have hA := (Finset.mem_filter.mp hF.1).2
      have hG := fromEdgeSet_image_perm U hP.1 σ
      refine ⟨U.image (Sym2.map σ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, Finset.mem_image_of_mem _ hF.2⟩,
        by ext y; simp [hcomp, hcomp']⟩
      · intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_allEdges_sym2_map_iff z σ).mpr (hP.1 hz)
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective σ.injective), hP.2]
      · rw [hG]; by_contra hna
        obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hna
        have hiso : (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))) ≃g
            (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin 5)))).map σ :=
          ⟨σ, by
            intro a b
            change (SimpleGraph.map σ.toEmbedding _).Adj _ _ ↔ _
            rw [SimpleGraph.map_adj]; constructor
            · rintro ⟨x, y, hxy, hx, hy⟩
              have := σ.injective hx; have := σ.injective hy; subst x; subst y; exact hxy
            · intro h; exact ⟨a, b, h, rfl, rfl⟩⟩
        exact hA (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)
    · intro T _
      exact (hw3_perm σ.symm T).symm
  have hsum : ∑ x ∈ allEdges 5, wt x = 3 * 95 := by
    dsimp [wt]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    have hpt : ∀ T ∈ forests3_5, ∑ x ∈ allEdges 5, (if x ∈ T then w3_5 T else 0) = 3 * w3_5 T := by
      intro T hT
      rw [← Finset.sum_filter]
      have hEq : (allEdges 5).filter (fun x => x ∈ T) = T := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨And.right, fun hx => ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1 hx, hx⟩⟩
      rw [hEq, Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2]
      norm_num
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, sum_w3_5]
  have hconst : ∑ x ∈ allEdges 5, wt x = 10 * wt e := by
    have hEq : ∀ x ∈ allEdges 5, wt x = wt e := by
      intro x hx
      obtain ⟨σ, hσ⟩ := exists_perm_sym2_map_of_mem hx he
      simpa [hσ] using (hwt_perm σ x).symm
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, nsmul_eq_mul, card_allEdges_5]
    norm_num
  linarith

noncomputable def C4_5 : Finset (Finset (Sym2 (Fin 5))) :=
  (fourCycles 5).image fourEdgeFinset

lemma rankSet5_3_eq_union : rankSet5 3 = forests3_5 ∪ C4_5 := by
  ext T; constructor
  · intro hT
    rcases rankSet5_3_classification hT with ⟨hA, hcard3⟩ | h4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1, hcard3⟩, hA⟩)
    · refine Finset.mem_union_right _ ?_
      unfold C4_5
      exact Finset.mem_image.mpr
        ⟨SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))), mem_fourCycles.mpr h4,
          by ext e; simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
              SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
              Sym2.mem_diagSet]
             exact ⟨And.left, fun he => ⟨he, (mem_allEdges.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 he))⟩⟩⟩
  · intro hU
    rcases Finset.mem_union.mp hU with hF | hC
    · have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1
      have hA := (Finset.mem_filter.mp hF).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1, hA.isBipartite, ?_⟩
      rw [graphRank_eq_edgeSet_ncard_of_acyclic hA,
        edgeSet_fromEdgeSet_ncard_of_subset_allEdges hP.1, hP.2]
    · unfold C4_5 at hC
      obtain ⟨C, hCm, rfl⟩ := Finset.mem_image.mp hC
      have hCis := mem_fourCycles.mp hCm
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fourEdgeFinset_subset_allEdges C), ?_, ?_⟩
      · rw [fromEdgeSet_fourEdgeFinset]; exact isBipartite_of_isFourCycleGraph hCis
      · rw [fromEdgeSet_fourEdgeFinset]; exact graphRank_of_isFourCycleGraph hCis

lemma disjoint_forests3_5_C4_5 : Disjoint forests3_5 C4_5 := by
  refine Finset.disjoint_left.mpr ?_
  intro T hF hC
  have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).2
  unfold C4_5 at hC
  obtain ⟨C, hCm, rfl⟩ := Finset.mem_image.mp hC
  rw [fourEdgeFinset_card_of_isFourCycleGraph (mem_fourCycles.mp hCm)] at hcard3; omega

set_option maxHeartbeats 1000000 in
lemma rank3_main_and_err_5 {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 5 γ) {M h : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    (∑ T ∈ rankSet5 3, (-1 : ℝ) ^ T.card *
      spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))))
        = -(95 * h ^ 3 + (57 / 2 : ℝ) * h ^ 2 * totalDelta μ R h) ∧
    (∑ T ∈ rankSet5 3, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))))
        ≤ -(95 * h ^ 3 + (57 / 2 : ℝ) * h ^ 2 * totalDelta μ R h) + 57 * M * totalVe μ R h := by
  let F3 := forests3_5
  let C4 := C4_5
  have hpart : rankSet5 3 = F3 ∪ C4 := rankSet5_3_eq_union
  have hdisj : Disjoint F3 C4 := disjoint_forests3_5_C4_5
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
  -- Rewrite any symmetric sum `∑ T ∈ rankSet5 3, (-1)^|T| * avg(Φ, T)` as `- ∑ T ∈ F3, w3_5 T * Φ T`
  have hregroup : ∀ (Φ : SimpleGraph (Fin 5) → ℝ),
      (∑ T ∈ rankSet5 3, (-1 : ℝ) ^ T.card *
        ((1 / ((spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))).card : ℝ)) *
          ∑ U ∈ spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))), Φ U))
      = - ∑ T ∈ F3, w3_5 T * Φ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
    intro Φ
    rw [hpart, Finset.sum_union hdisj]
    have hFsum : ∑ T ∈ F3, (-1 : ℝ) ^ T.card *
        ((1 / ((spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))).card : ℝ)) *
          ∑ U ∈ spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))), Φ U)
        = - ∑ T ∈ F3, Φ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro T hT
      have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      have hA := (Finset.mem_filter.mp hT).2
      rw [hsf_acyc _ hA, Finset.card_singleton, Finset.sum_singleton, hcard3]
      norm_num
    have hCsum : ∑ T ∈ C4, (-1 : ℝ) ^ T.card *
        ((1 / ((spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))).card : ℝ)) *
          ∑ U ∈ spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))), Φ U)
        = (1 / 4 : ℝ) * ∑ T ∈ F3, (((fourCycles 5).filter (fun C => T ⊆ fourEdgeFinset C)).card : ℝ)
            * Φ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
      unfold C4 C4_5
      rw [Finset.sum_image fourEdgeFinset_injective_on_fourCycles]
      have hpt : ∀ C ∈ fourCycles 5,
          (-1 : ℝ) ^ (fourEdgeFinset C).card *
            ((1 / ((spanningForests (SimpleGraph.fromEdgeSet (fourEdgeFinset C : Set (Sym2 (Fin 5))))).card : ℝ)) *
              ∑ U ∈ spanningForests (SimpleGraph.fromEdgeSet (fourEdgeFinset C : Set (Sym2 (Fin 5)))), Φ U)
          = (1 / 4 : ℝ) * ∑ T ∈ F3.filter (fun T => T ⊆ fourEdgeFinset C),
              Φ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
        intro C hC
        have hCis := mem_fourCycles.mp hC
        rw [fromEdgeSet_fourEdgeFinset, fourEdgeFinset_card_of_isFourCycleGraph hCis,
          spanningForests_of_isFourCycleGraph hCis]
        have hinj_del : Set.InjOn (fun e : Sym2 (Fin 5) => C.deleteEdges {e})
            (fourEdgeFinset C : Set (Sym2 (Fin 5))) := by
          intro e1 he1 e2 he2 hEq
          dsimp only at hEq
          by_contra hne
          have h1 : e1 ∈ C.edgeSet := (Finset.mem_filter.mp he1).2
          have : e1 ∈ (C.deleteEdges {e2}).edgeSet := by
            rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨h1, by simpa using hne⟩
          rw [← hEq, SimpleGraph.edgeSet_deleteEdges] at this
          exact this.2 (by simp)
        have hEdgeEq : (Finset.univ.filter (fun e : Sym2 (Fin 5) => e ∈ C.edgeSet)) = fourEdgeFinset C := rfl
        have hsf_c : ((Finset.univ.filter (fun e : Sym2 (Fin 5) => e ∈ C.edgeSet)).image
            (fun e => C.deleteEdges {e})).card = 4 := by
          rw [hEdgeEq, Finset.card_image_of_injOn hinj_del]
          exact fourEdgeFinset_card_of_isFourCycleGraph hCis
        rw [hsf_c, hEdgeEq, Finset.sum_image hinj_del]
        have hmatch : ∑ e ∈ fourEdgeFinset C, Φ (C.deleteEdges {e})
            = ∑ T ∈ F3.filter (fun T => T ⊆ fourEdgeFinset C),
                Φ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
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
              ⟨(Finset.erase_subset _ _).trans (fourEdgeFinset_subset_allEdges C), ?_⟩, ?_⟩,
              Finset.erase_subset _ _⟩
            · rw [Finset.card_erase_of_mem he, fourEdgeFinset_card_of_isFourCycleGraph hCis]
            · rw [hEqD]; exact hsf.2.1
          · intro e1 he1 e2 he2 hEq'
            by_contra hne
            have : e1 ∈ (fourEdgeFinset C).erase e2 := Finset.mem_erase.mpr ⟨hne, he1⟩
            rw [← hEq'] at this; exact (Finset.mem_erase.mp this).1 rfl
          · intro T hT
            have hF := (Finset.mem_filter.mp hT).1
            have hsub := (Finset.mem_filter.mp hT).2
            have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).2
            have hdiff : (fourEdgeFinset C \ T).card = 1 := by
              have := Finset.card_sdiff_add_card_eq_card hsub
              rw [fourEdgeFinset_card_of_isFourCycleGraph hCis, hcard3] at this; omega
            obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff
            have he_in : e ∈ fourEdgeFinset C := (Finset.mem_sdiff.mp (by rw [he]; simp)).1
            refine ⟨e, he_in, ?_⟩
            ext x; constructor
            · intro hx; have hxe := Finset.mem_erase.mp hx
              by_contra hxT
              have : x ∈ fourEdgeFinset C \ T := Finset.mem_sdiff.mpr ⟨hxe.2, hxT⟩
              rw [he, Finset.mem_singleton] at this; exact hxe.1 this
            · intro hx; refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
              rintro rfl; exact (Finset.mem_sdiff.mp (by rw [he]; simp : x ∈ fourEdgeFinset C \ T)).2 hx
          · intro e _
            congr 1; apply SimpleGraph.ext; funext a b; apply propext
            rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.deleteEdges_adj]
            simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_singleton_iff,
              fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
            exact ⟨fun ⟨h, hne⟩ => ⟨⟨hne, h⟩, C.ne_of_adj h⟩, fun ⟨⟨hne, h⟩, _⟩ => ⟨h, hne⟩⟩
        rw [hmatch]
        norm_num
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hFsum, hCsum, Finset.mul_sum]
    have : - (∑ T ∈ F3, Φ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))))
        + ∑ T ∈ F3, (1 / 4 : ℝ) * (((fourCycles 5).filter (fun C => T ⊆ fourEdgeFinset C)).card : ℝ)
            * Φ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = - ∑ T ∈ F3, w3_5 T * Φ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro T _
      unfold w3_5; ring
    simpa [mul_assoc] using this
  have hmain_sum : ∑ T ∈ F3, w3_5 T *
      forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = 95 * h ^ 3 + (57 / 2 : ℝ) * h ^ 2 * totalDelta μ R h := by
    have hpt : ∀ T ∈ F3, w3_5 T * forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = w3_5 T * h ^ 3 + h ^ 2 * ∑ e ∈ allEdges 5, (if e ∈ T then w3_5 T * edgeDelta μ R h e else 0) := by
      intro T hT
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      unfold forestTaylorMain
      rw [graphEdgeFinset_fromEdgeSet_5 hP.1, hP.2]
      have hsum_e : ∑ e ∈ allEdges 5, (if e ∈ T then w3_5 T * edgeDelta μ R h e else 0)
          = w3_5 T * ∑ e ∈ T, edgeDelta μ R h e := by
        rw [← Finset.sum_filter]
        have hEq : (allEdges 5).filter (fun e => e ∈ T) = T := by
          ext e; simp only [Finset.mem_filter]
          exact ⟨And.right, fun he => ⟨hP.1 he, he⟩⟩
        rw [hEq, ← Finset.mul_sum]
      rw [hsum_e]; norm_num; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, sum_w3_5,
      ← Finset.mul_sum, Finset.sum_comm]
    have hlin : ∑ e ∈ allEdges 5, ∑ T ∈ F3, (if e ∈ T then w3_5 T * edgeDelta μ R h e else 0)
        = (57 / 2 : ℝ) * totalDelta μ R h := by
      unfold totalDelta
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e he
      rw [← Finset.sum_filter, ← Finset.sum_mul, edge_weight_w3_5 he]
    rw [hlin]; ring
  constructor
  · have hrg := hregroup (forestTaylorMain μ R h)
    unfold spanningAverageMain
    rw [hrg, hmain_sum]
  · have hrg := hregroup (pGraph μ R)
    unfold pbar at *
    have h1 : (∑ T ∈ rankSet5 3, (-1 : ℝ) ^ T.card *
        ((∑ U ∈ spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))), pGraph μ R U)
          / ((spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))).card : ℝ)))
        = - ∑ T ∈ F3, w3_5 T * pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
      convert hrg using 2; ring
    rw [h1]
    have hcr3 : cr 3 = 2 := by unfold cr; norm_num
    have hlow : ∑ T ∈ F3, w3_5 T *
        (forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
          - 2 * M * ∑ e ∈ T, edgeVe μ R h e)
        ≤ ∑ T ∈ F3, w3_5 T * pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
      apply Finset.sum_le_sum; intro T hT
      have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
      have hA := (Finset.mem_filter.mp hT).2
      have hft := forest_taylor_general hμ R hM0 hh0 hh1 hhM hM hA
      rw [graphEdgeFinset_fromEdgeSet_5 hP.1, hP.2, if_pos (by omega : 2 ≤ 3), hcr3] at hft
      simp only [Nat.reduceSub, pow_one] at hft
      have hge := (abs_le.mp hft).1
      exact mul_le_mul_of_nonneg_left (by linarith) (w3_5_nonneg hT)
    have herr_sum : ∑ T ∈ F3, w3_5 T * (2 * M * ∑ e ∈ T, edgeVe μ R h e)
        = 57 * M * totalVe μ R h := by
      have hpt : ∀ T ∈ F3, w3_5 T * (2 * M * ∑ e ∈ T, edgeVe μ R h e)
          = 2 * M * ∑ e ∈ allEdges 5, (if e ∈ T then w3_5 T * edgeVe μ R h e else 0) := by
        intro T hT
        have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
        have hsum_e : ∑ e ∈ allEdges 5, (if e ∈ T then w3_5 T * edgeVe μ R h e else 0)
            = w3_5 T * ∑ e ∈ T, edgeVe μ R h e := by
          rw [← Finset.sum_filter]
          have hEq : (allEdges 5).filter (fun e => e ∈ T) = T := by
            ext e; simp only [Finset.mem_filter]
            exact ⟨And.right, fun he => ⟨hP.1 he, he⟩⟩
          rw [hEq, ← Finset.mul_sum]
        rw [hsum_e]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
      have hlin : ∑ e ∈ allEdges 5, ∑ T ∈ F3, (if e ∈ T then w3_5 T * edgeVe μ R h e else 0)
          = (57 / 2 : ℝ) * totalVe μ R h := by
        unfold totalVe
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e he
        rw [← Finset.sum_filter, ← Finset.sum_mul, edge_weight_w3_5 he]
      rw [hlin]; ring
    have hexp : ∑ T ∈ F3, w3_5 T *
        (forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
          - 2 * M * ∑ e ∈ T, edgeVe μ R h e)
        = (95 * h ^ 3 + (57 / 2 : ℝ) * h ^ 2 * totalDelta μ R h) - 57 * M * totalVe μ R h := by
      have : ∀ T ∈ F3, w3_5 T * (forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
            - 2 * M * ∑ e ∈ T, edgeVe μ R h e)
          = w3_5 T * forestTaylorMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
            - w3_5 T * (2 * M * ∑ e ∈ T, edgeVe μ R h e) := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hmain_sum, herr_sum]
    linarith

set_option maxHeartbeats 1000000 in
lemma forestFunctional_k5_le {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 5 γ) {M h : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 < h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    forestFunctional μ R
      ≤ bk 5 h + (-1 + 9 * h - (57 / 2 : ℝ) * h ^ 2 + 30 * h ^ 3) * totalDelta μ R h
        + ((9 / 4 : ℝ) + 57 * M + 585 * M ^ 2) * totalVe μ R h := by
  -- Split `forestFunctional` by `graphRank ∈ {0, 1, 2, 3, 4}`
  have hsplit : ∀ (f : Finset (Sym2 (Fin 5)) → ℝ),
      (∑ T ∈ (allEdges 5).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite then f T else 0)
      = ∑ r ∈ Finset.range 5, ∑ T ∈ rankSet5 r, f T := by
    intro f
    rw [← Finset.sum_filter]
    have hbij : ∑ r ∈ Finset.range 5, ∑ T ∈ rankSet5 r, f T
        = ∑ T ∈ (Finset.range 5).biUnion rankSet5, f T := by
      rw [Finset.sum_biUnion]
      intro r1 _ r2 _ hne
      exact Finset.disjoint_left.mpr (fun T h1 h2 => hne
        ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
    rw [hbij]
    congr 1; ext T
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, rankSet5]
    constructor
    · rintro ⟨hT, hB⟩
      have hlt : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) < 5 := by
        have := graphRank_le_pred_card (k := 5) (by omega)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))); omega
      exact ⟨_, hlt, hT, hB, rfl⟩
    · rintro ⟨_, _, hT, hB, _⟩; exact ⟨hT, hB⟩
  -- Compute exact `r = 0, 1, 2` sums for `forestFunctional` and `spanningAverageMain`
  have hrank0_eq : rankSet5 0 = {∅} := by
    ext T; simp only [rankSet5, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hTsub, _, hr0⟩
      by_contra hne
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hne_e := edge_ne_of_mem_allEdges_5 (hTsub he)
      have hadj : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).Adj e.out.1 e.out.2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rwa [sym2_out_eq e], hne_e⟩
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
        (by intro d _; exact Nat.zero_le _) (Finset.mem_univ (G.connectedComponentMk e.out.1))
      omega
    · rintro rfl
      refine ⟨Finset.empty_subset _, ?_, ?_⟩
      · refine ⟨⟨fun _ => 0, by intro a b h; simp [SimpleGraph.fromEdgeSet_adj] at h⟩⟩
      · have hA : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).IsAcyclic := by
          intro v c hc; have := hc.three_le_length
          have := c.adj_getVert_succ (i := 0) (by omega)
          simp [SimpleGraph.fromEdgeSet_adj] at this
        rw [graphRank_eq_edgeSet_ncard_of_acyclic hA]; simp
  have hrank1_eq : rankSet5 1 = (allEdges 5).powersetCard 1 := by
    ext T; simp only [rankSet5, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTsub, hB, hr1⟩
      have hA := isAcyclic_of_isBipartite_of_graphRank_le_two hB (by omega)
      refine ⟨hTsub, ?_⟩
      rw [← edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub,
        ← graphRank_eq_edgeSet_ncard_of_acyclic hA, hr1]
    · rintro ⟨hTsub, hcard1⟩
      have hA := isAcyclic_of_edgeSet_ncard_le_two (by
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard1]; omega)
      refine ⟨hTsub, hA.isBipartite, ?_⟩
      rw [graphRank_eq_edgeSet_ncard_of_acyclic hA,
        edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard1]
  have hrank2_eq : rankSet5 2 = (allEdges 5).powersetCard 2 := by
    ext T; simp only [rankSet5, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTsub, hB, hr2⟩
      have hA := isAcyclic_of_isBipartite_of_graphRank_eq_two hB hr2
      refine ⟨hTsub, ?_⟩
      rw [← edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub,
        ← graphRank_eq_edgeSet_ncard_of_acyclic hA, hr2]
    · rintro ⟨hTsub, hcard2⟩
      have hA := isAcyclic_of_edgeSet_ncard_le_two (by
        rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard2])
      refine ⟨hTsub, hA.isBipartite, ?_⟩
      rw [graphRank_eq_edgeSet_ncard_of_acyclic hA,
        edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub, hcard2]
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
  -- `hmain` for `r = 0, 1, 2, 3, 4`
  have hm0 : ∑ T ∈ rankSet5 0, (-1 : ℝ) ^ T.card *
      spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 1 := by
    rw [hrank0_eq, Finset.sum_singleton]
    have hA : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).IsAcyclic := by
      intro v c hc; have := hc.three_le_length
      have := c.adj_getVert_succ (i := 0) (by omega)
      simp [SimpleGraph.fromEdgeSet_adj] at this
    unfold spanningAverageMain forestTaylorMain
    rw [hsf_acyc _ hA, Finset.card_singleton, Finset.sum_singleton,
      graphEdgeFinset_fromEdgeSet_5 (Finset.empty_subset _)]
    norm_num
  have hm1 : ∑ T ∈ rankSet5 1, (-1 : ℝ) ^ T.card *
      spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = -(10 * h + totalDelta μ R h) := by
    rw [hrank1_eq, Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hpt : ∀ e ∈ allEdges 5, (-1 : ℝ) ^ ({e} : Finset (Sym2 (Fin 5))).card *
        spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))))
        = -(h + edgeDelta μ R h e) := by
      intro e he
      have hsub : ({e} : Finset (Sym2 (Fin 5))) ⊆ allEdges 5 := Finset.singleton_subset_iff.mpr he
      have hA := isAcyclic_of_edgeSet_ncard_le_two
        (by rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hsub]; simp)
      unfold spanningAverageMain forestTaylorMain
      rw [hsf_acyc _ hA, Finset.card_singleton, Finset.sum_singleton,
        graphEdgeFinset_fromEdgeSet_5 hsub, Finset.card_singleton, Finset.sum_singleton]
      norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, card_allEdges_5]
    unfold totalDelta; norm_num
  have hm2 : ∑ T ∈ rankSet5 2, (-1 : ℝ) ^ T.card *
      spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = 45 * h ^ 2 + 9 * h * totalDelta μ R h := by
    rw [hrank2_eq]
    have hpt : ∀ T ∈ (allEdges 5).powersetCard 2, (-1 : ℝ) ^ T.card *
        spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = h ^ 2 + h * ∑ e ∈ allEdges 5, (if e ∈ T then edgeDelta μ R h e else 0) := by
      intro T hT
      have hP := Finset.mem_powersetCard.mp hT
      have hA := isAcyclic_of_edgeSet_ncard_le_two
        (by rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hP.1, hP.2])
      unfold spanningAverageMain forestTaylorMain
      rw [hsf_acyc _ hA, Finset.card_singleton, Finset.sum_singleton,
        graphEdgeFinset_fromEdgeSet_5 hP.1, hP.2]
      have hEq : (allEdges 5).filter (fun e => e ∈ T) = T := by
        ext e; simp only [Finset.mem_filter]; exact ⟨And.right, fun he => ⟨hP.1 he, he⟩⟩
      rw [← Finset.sum_filter, hEq]; norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, card_allEdges_5, ← Finset.mul_sum, Finset.sum_comm]
    have hlin : ∑ e ∈ allEdges 5, ∑ T ∈ (allEdges 5).powersetCard 2, (if e ∈ T then edgeDelta μ R h e else 0)
        = 9 * totalDelta μ R h := by
      unfold totalDelta; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e he
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (((allEdges 5).powersetCard 2).filter (fun T => e ∈ T)).card = 9 := by
        have hEq : ((allEdges 5).powersetCard 2).filter (fun T => e ∈ T)
            = ((allEdges 5).erase e).image (fun f => {e, f}) := by
          ext T; constructor
          · intro hT
            have hP := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
            have heT := (Finset.mem_filter.mp hT).2
            have hc1 : (T.erase e).card = 1 := by rw [Finset.card_erase_of_mem heT, hP.2]
            obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hc1
            have hf_m : f ∈ T.erase e := by rw [hf]; simp
            refine Finset.mem_image.mpr ⟨f, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hf_m).1, hP.1 (Finset.mem_erase.mp hf_m).2⟩, ?_⟩
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl)
              · exact heT
              · exact (Finset.mem_erase.mp hf_m).2
            · intro hx; by_cases hxe : x = e
              · exact Or.inl hxe
              · exact Or.inr (by have : x ∈ T.erase e := Finset.mem_erase.mpr ⟨hxe, hx⟩; simpa [hf] using this)
          · intro hT
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hT
            have hfe := Finset.mem_erase.mp hf
            exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset he (Finset.singleton_subset_iff.mpr hfe.2), Finset.card_pair hfe.1.symm⟩,
              by simp⟩
        rw [hEq, Finset.card_image_of_injOn]
        · rw [Finset.card_erase_of_mem he, card_allEdges_5]
        · intro f1 hf1 f2 hf2 hEq'
          have h1 := (Finset.mem_erase.mp hf1).1
          have h2 := (Finset.mem_erase.mp hf2).1
          dsimp only at hEq'
          have hm : f1 ∈ ({e, f2} : Finset (Sym2 (Fin 5))) := by rw [← hEq']; simp
          simpa [h1] using hm
      rw [hc]; norm_num
    rw [hlin]; norm_num [Nat.choose]; ring
  obtain ⟨hm3, hr3_le⟩ := rank3_main_and_err_5 hμ R hM0 hh0.le hh1 hhM hM
  -- Compute `hm4` from `hmain_of_polynomial`!
  have hbk5_deriv : bkPrime 5 h / 10 = -1 + 9 * h - (57 / 2 : ℝ) * h ^ 2 + 30 * h ^ 3 := by
    let f : ℝ → ℝ := fun x => 1 - 10 * x + 45 * x ^ 2 - 95 * x ^ 3 + 75 * x ^ 4
    have hEv : bk 5 =ᶠ[nhds h] f := by
      filter_upwards [Ioi_mem_nhds hh0] with x hx
      exact bk_five_eq x (ne_of_gt hx)
    unfold bkPrime; rw [hEv.deriv_eq]
    have hd : HasDerivAt f (-10 + 90 * h - 285 * h ^ 2 + 300 * h ^ 3) h := by
      have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 h := hasDerivAt_const h 1
      have h1 : HasDerivAt (fun x : ℝ => 10 * x) (10 * 1) h := (hasDerivAt_id h).const_mul 10
      have h2 : HasDerivAt (fun x : ℝ => 45 * x ^ 2) (45 * (2 * h ^ 1)) h := (hasDerivAt_pow 2 h).const_mul 45
      have h3 : HasDerivAt (fun x : ℝ => 95 * x ^ 3) (95 * (3 * h ^ 2)) h := (hasDerivAt_pow 3 h).const_mul 95
      have h4 : HasDerivAt (fun x : ℝ => 75 * x ^ 4) (75 * (4 * h ^ 3)) h := (hasDerivAt_pow 4 h).const_mul 75
      have hall := ((((h0.sub h1).add h2).sub h3).add h4)
      convert hall using 1; ring
    rw [hd.deriv]; ring
  have hm_all := hmain_of_polynomial (k := 5) (μ := μ) (by omega) R h hh0 (fun x hx => bk_eq_bipPolynomial_of_pos hx)
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, hm0, hm1, hm2, hm3] at hm_all
  have hA5 : (Acoef 5 : ℝ) = 10 := by norm_num [Acoef]
  rw [hA5] at hm_all
  have hbk5_eq := bk_five_eq h (ne_of_gt hh0)
  have hm4 : ∑ T ∈ rankSet5 4, (-1 : ℝ) ^ T.card *
      spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = 75 * h ^ 4 + 30 * h ^ 3 * totalDelta μ R h := by
    have hdiv : bkPrime 5 h / 10 * totalDelta μ R h
        = (-1 + 9 * h - (57 / 2 : ℝ) * h ^ 2 + 30 * h ^ 3) * totalDelta μ R h := by
      rw [hbk5_deriv]
    linarith
  -- Rank 0, 1, 2, 4 bounds for `forestFunctional`
  have hr0_eq : ∑ T ∈ rankSet5 0, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 1 := by
    rw [hrank0_eq, Finset.sum_singleton]
    have hA : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).IsAcyclic := by
      intro v c hc; have := hc.three_le_length
      have := c.adj_getVert_succ (i := 0) (by omega)
      simp [SimpleGraph.fromEdgeSet_adj] at this
    rw [pbar_of_acyclic R hA]
    have h0 : pGraph μ R (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))) = 1 := by
      rw [← eventProb_BadAll_eq_pGraph (Finset.empty_subset _)]
      unfold eventProb
      have hbad : ∀ w : Fin 5 → γ, BadAll R ∅ w := fun _ _ h => (Finset.notMem_empty _ h).elim
      simp_rw [if_pos (hbad _)]
      exact sum_wordWeight_eq_one hμ.2
    rw [h0]; norm_num
  have hr1_eq : ∑ T ∈ rankSet5 1, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      = -(10 * h + totalDelta μ R h) := by
    rw [hrank1_eq, sum_powersetCard_one]
    have hpt : ∀ e ∈ allEdges 5, (-1 : ℝ) ^ ({e} : Finset (Sym2 (Fin 5))).card *
        pbar μ R (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))))
        = -(h + edgeDelta μ R h e) := by
      intro e he
      have hsub : ({e} : Finset (Sym2 (Fin 5))) ⊆ allEdges 5 := Finset.singleton_subset_iff.mpr he
      have hA : (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).IsAcyclic :=
        isAcyclic_of_edgeSet_ncard_le_two
          (by rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hsub]; simp)
      rw [pbar_of_acyclic R hA, ← eventProb_BadAll_eq_pGraph hsub]
      have h1 : eventProb μ (BadAll R {e}) = eventProb μ (fun c => edgeBad R c e) := by
        unfold eventProb; apply Finset.sum_congr rfl; intro w _
        have hiff : BadAll R {e} w ↔ edgeBad R w e := by
          unfold BadAll; simp only [Finset.mem_singleton, forall_eq]; exact symBad_iff_edgeBad_5 R w he
        exact if_congr hiff rfl rfl
      rw [h1, eventProb_edgeBad_eq_h_add_edgeDelta R h he]; norm_num
    rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, card_allEdges_5]
    unfold totalDelta; norm_num
  have hr2_le : ∑ T ∈ rankSet5 2, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      ≤ 45 * h ^ 2 + 9 * h * totalDelta μ R h + (9 / 4 : ℝ) * totalVe μ R h := by
    rw [hrank2_eq]
    have hEq : ∑ T ∈ (allEdges 5).powersetCard 2, (-1 : ℝ) ^ T.card *
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = ∑ T ∈ (allEdges 5).powersetCard 2,
            pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
      apply Finset.sum_congr rfl; intro T hT
      have hP := Finset.mem_powersetCard.mp hT
      have hA := isAcyclic_of_edgeSet_ncard_le_two
        (by rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hP.1, hP.2])
      rw [pbar_of_acyclic R hA, hP.2]; norm_num
    rw [hEq]
    have h2 := I2_le_sharp (k := 5) (by omega) hμ R h
    have hc1 : (Nat.choose (Acoef 5) 2 : ℝ) = 45 := by norm_num [Acoef, Nat.choose]
    have hc2 : (Acoef 5 : ℝ) - 1 = 9 := by norm_num [Acoef]
    have hc3 : (((5 : ℕ) : ℝ) - 2) / 2 + (Nat.choose (5 - 2) 2 : ℝ) / 4 = 9 / 4 := by
      norm_num [Nat.choose]
    rw [hc1, hc2, hc3] at h2; exact h2
  have hr4_le : ∑ T ∈ rankSet5 4, (-1 : ℝ) ^ T.card *
      pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      ≤ 75 * h ^ 4 + 30 * h ^ 3 * totalDelta μ R h + 585 * M ^ 2 * totalVe μ R h := by
    have hdiff : ∑ T ∈ rankSet5 4, (-1 : ℝ) ^ T.card *
          pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        - ∑ T ∈ rankSet5 4, (-1 : ℝ) ^ T.card *
          spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        ≤ ∑ T ∈ rankSet5 4,
            spanningAverageError μ R (M := M) (h := h)
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro T _
      have habs := pbar_forest_taylor_average hμ R hM0 hh0.le hh1 hhM hM
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
      have hsign : |(-1 : ℝ) ^ T.card| = 1 := by simp [abs_pow]
      have h1 : (-1 : ℝ) ^ T.card * pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
          - (-1 : ℝ) ^ T.card * spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
          ≤ |(-1 : ℝ) ^ T.card * (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
              - spanningAverageMain μ R h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))))| := by
        rw [← mul_sub]; exact le_abs_self _
      rw [abs_mul, hsign, one_mul] at h1
      exact h1.trans habs
    have herr_eq := sum_spanningAverageError_rank_eq (k := 5) (r := 4) (by omega) (by omega) μ R M h
    have hcr4 : cr 4 = 13 / 2 := by unfold cr; norm_num
    have hV_nn : 0 ≤ totalVe μ R h := Finset.sum_nonneg (fun e _ => edgeVe_nonneg hμ R h e)
    have hn4 : (nkr 5 4 : ℝ) ≤ 225 := by exact_mod_cast nkr_5_4_le_225
    have hcoef : (Acoef 5 : ℝ)⁻¹ * (nkr 5 4 : ℝ) * (4 : ℝ) * cr 4 * M ^ (4 - 2)
        ≤ 585 * M ^ 2 := by
      rw [hA5, hcr4]
      have : (10 : ℝ)⁻¹ * (nkr 5 4 : ℝ) * 4 * (13 / 2) = (13 / 5 : ℝ) * (nkr 5 4 : ℝ) := by ring
      rw [show (4 : ℕ) - 2 = 2 by rfl, this]
      have h1 : (13 / 5 : ℝ) * (nkr 5 4 : ℝ) ≤ 585 := by linarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg M)
    have herr_le : ∑ T ∈ rankSet5 4,
        spanningAverageError μ R (M := M) (h := h)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        ≤ 585 * M ^ 2 * totalVe μ R h := by
      change ∑ T ∈ (allEdges 5).powerset.filter (fun T : Finset (Sym2 (Fin 5)) =>
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧
            graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4), _ ≤ _
      rw [herr_eq]
      exact mul_le_mul_of_nonneg_right hcoef hV_nn
    linarith
  have hf_eq : forestFunctional μ R
      = ∑ r ∈ Finset.range 5, ∑ T ∈ rankSet5 r, (-1 : ℝ) ^ T.card *
          pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
    unfold forestFunctional; exact hsplit _
  rw [hf_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

end K5Helpers

/-! ### Section 4: Main theorem for `k = 5`, `q ≥ 8400` -/

theorem admissible_palette_density_le_Bk_5 {q : ℕ} (hq : 8400 ≤ q)
    {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (F : SimpleGraph β) (hcol : F.Colorable (q + 1))
    {c : ℕ} (hc : 1 ≤ c) (P : Palette 5 (Fin c))
    (hP : Admissible P (suspension F 5)) :
    P.density ≤ Bk 5 q := by
  by_contra hlt_not
  push_neg at hlt_not
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq8400 : (8400 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hh8400 : h ≤ 1 / 8400 := by
    dsimp [h]
    rw [inv_le_comm₀ hqR (by norm_num : (0 : ℝ) < 1 / 8400)]
    norm_num; linarith
  have hh1 : h ≤ 1 := by linarith
  have hLk5 : Lk 5 = 50 := by norm_num [Lk, Acoef]
  have hck5 : ck 5 = 64 := by norm_num [ck]
  have hLq : Lk 5 ≤ (q : ℝ) := by rw [hLk5]; linarith
  obtain ⟨μ, M, hμ, _, _, _, hM0, hMle, _, hhM, hfcond, ht, hv, hBk_lt_d⟩ :=
    admissible_palette_setup (k := 5) (q := q) (by omega) hqpos F hcol hc P hP hlt_not
      (one_sub_Bk_5_le (by omega)) hLq
  haveI : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  let R : PairRelations 5 (Fin c) := projectionRelations P
  have hM50 : M ≤ 50 * h := by rwa [hLk5] at hMle
  have hM168 : M ≤ 1 / 168 := by linarith
  have hV64 : totalVe μ R h ≤ 64 * M * totalDelta μ R h := by rwa [hck5] at hv
  have hV3200 : totalVe μ R h ≤ 3200 * h * totalDelta μ R h :=
    hV64.trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  have hcl := K5Helpers.closure_k5 hμ hM0 hM168 hfcond
  have hff := K5Helpers.forestFunctional_k5_le hμ R hM0 hh0 hh1 hhM hfcond
  have hBk5 : Bk 5 q = bk 5 h := rfl
  have hV_nn : 0 ≤ totalVe μ R h := Finset.sum_nonneg (fun e _ => edgeVe_nonneg hμ R h e)
  have hcoef_V : (9 / 4 : ℝ) + 57 * M + 585 * M ^ 2
      ≤ (9 / 4 : ℝ) + 2850 * h + 1462500 * h ^ 2 := by
    have hsq : M ^ 2 ≤ (50 * h) ^ 2 := by nlinarith only [hM0, hM50]
    nlinarith only [hM0, hM50, hsq]
  have hV_term : ((9 / 4 : ℝ) + 57 * M + 585 * M ^ 2) * totalVe μ R h
      ≤ (7200 * h + 9120000 * h ^ 2 + 4680000000 * h ^ 3) * totalDelta μ R h := by
    have hpos : 0 ≤ (9 / 4 : ℝ) + 2850 * h + 1462500 * h ^ 2 := by positivity
    calc ((9 / 4 : ℝ) + 57 * M + 585 * M ^ 2) * totalVe μ R h
        ≤ ((9 / 4 : ℝ) + 2850 * h + 1462500 * h ^ 2) * totalVe μ R h :=
          mul_le_mul_of_nonneg_right hcoef_V hV_nn
      _ ≤ ((9 / 4 : ℝ) + 2850 * h + 1462500 * h ^ 2) * (3200 * h * totalDelta μ R h) :=
          mul_le_mul_of_nonneg_left hV3200 hpos
      _ = (7200 * h + 9120000 * h ^ 2 + 4680000000 * h ^ 3) * totalDelta μ R h := by ring
  have hgamma : (-1 + 9 * h - (57 / 2 : ℝ) * h ^ 2 + 30 * h ^ 3)
      + (7200 * h + 9120000 * h ^ 2 + 4680000000 * h ^ 3) ≤ 0 := by
    have hsq : h ^ 2 ≤ (1 / 8400 : ℝ) ^ 2 := by nlinarith only [hh0, hh8400]
    have hcu : h ^ 3 ≤ (1 / 8400 : ℝ) ^ 3 := by nlinarith only [hh0, hh8400, hsq]
    linarith
  have hneg : ((-1 + 9 * h - (57 / 2 : ℝ) * h ^ 2 + 30 * h ^ 3)
      + (7200 * h + 9120000 * h ^ 2 + 4680000000 * h ^ 3)) * totalDelta μ R h ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hgamma ht
  linarith

end UniformTuran
