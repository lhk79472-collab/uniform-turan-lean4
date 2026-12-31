import MathPaper.UniformTuran.SmallShared

/-!
# Explicit uniformity bound for `k = 6` (`q ≥ 150000`)

Implements Appendix A.3 of the paper (`thm:general` for `k = 6`):
1. `closure_k6`: for `0 ≤ M ≤ 3/5000`, `eventProb μ (GoodWord R) ≤ forestFunctional μ R`.
2. `Jk_6_le`: uses `card_bipartiteGraphs_two` (`nkr 6 2 = 105`) and `nkr_le_Nk`
   (`nkr 6 r ≤ 32768` for `r = 3, 4, 5`).
3. `admissible_palette_density_le_Bk_6`: rules out `B_6(q) < P.density` for `q ≥ 150000`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable
attribute [local irreducible] fourCycles allEdges

namespace K6Helpers

private lemma sym2_out_eq {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

private lemma card_allEdges_6 : (allEdges 6).card = 15 := by
  rw [card_allEdges]; norm_num [Nat.choose]

private lemma card_powerset_allEdges_6 : (allEdges 6).powerset.card = 32768 := by
  rw [Finset.card_powerset, card_allEdges_6]; norm_num

private lemma mem_of_fromEdgeSet_adj {k : ℕ} {T : Finset (Sym2 (Fin k))} {a b : Fin k}
    (h : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).Adj a b) : s(a, b) ∈ T := by
  rw [SimpleGraph.fromEdgeSet_adj] at h; exact h.1

private lemma edge_ne_of_mem_allEdges_6 {e : Sym2 (Fin 6)} (he : e ∈ allEdges 6) :
    e.out.1 ≠ e.out.2 := by
  intro hEq
  rw [← sym2_out_eq e, hEq, mem_allEdges] at he
  exact he (by simp [Sym2.IsDiag])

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

private lemma card_le_sum_choose_components_6 {T : Finset (Sym2 (Fin 6))}
    (hTsub : T ⊆ allEdges 6)
    [Fintype (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).ConnectedComponent] :
    T.card ≤ ∑ c : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).ConnectedComponent,
      Nat.choose c.supp.ncard 2 := by
  let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))
  let ec (c : G.ConnectedComponent) : Finset (Sym2 (Fin 6)) :=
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
    let Sc : Finset (Fin 6) := Finset.univ.filter (fun x : Fin 6 => x ∈ c.supp)
    have hSc_card : Sc.card = c.supp.ncard := by
      have hEq : (Sc : Set (Fin 6)) = c.supp := by ext x; simp [Sc]
      rw [← Set.ncard_coe_finset, hEq]
    have hsub_pair : ec c ⊆ Sc.offDiag.image Sym2.mk.uncurry := by
      intro e he
      simp only [ec, Finset.mem_filter] at he
      have hne := edge_ne_of_mem_allEdges_6 (hTsub he.1)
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

private lemma sum_component_sizes_6 (G : SimpleGraph (Fin 6))
    [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, c.supp.ncard = 6 := by
  have h1 : (∑ c : G.ConnectedComponent, c.supp.ncard)
      = ∑ c : G.ConnectedComponent,
          (Finset.univ.filter (fun x : Fin 6 => G.connectedComponentMk x = c)).card := by
    apply Finset.sum_congr rfl; intro c _
    have hEq : c.supp = ((Finset.univ.filter (fun x : Fin 6 => G.connectedComponentMk x = c)) : Set (Fin 6)) := by
      ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [hEq, Set.ncard_coe_finset]
  rw [h1, ← Finset.card_biUnion]
  · have hu : Finset.univ.biUnion (fun c : G.ConnectedComponent =>
        Finset.univ.filter (fun x : Fin 6 => G.connectedComponentMk x = c)) = Finset.univ := by
      ext x; simp
    rw [hu, Finset.card_univ, Fintype.card_fin]
  · intro c1 _ c2 _ hne
    exact Finset.disjoint_left.mpr (fun x h1 h2 => hne
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

/-! ### Section 1: Non-bipartite even-edge counts on `Fin 6` -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x hx =>
    hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1))
  linarith

private lemma card_le_six_of_graphRank_eq_three_6 {T : Finset (Sym2 (Fin 6))}
    (hTsub : T ⊆ allEdges 6)
    (hr : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3) :
    T.card ≤ 6 := by
  let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) = 3 := by
    rw [← graphRank_eq_sum_component_sizes G]; exact hr
  have hcomp_le4 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 4 := by
    intro c
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
      (by intro d _; exact Nat.zero_le _) (Finset.mem_univ c)
    rw [hsum] at hs; omega
  have h1 : T.card ≤ ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 :=
    card_le_sum_choose_components_6 hTsub
  have hch : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → Nat.choose m 2 ≤ 2 * (m - 1) := by
    intro m h1 h4; rcases m with _ | _ | _ | _ | _ | m <;> (try omega) <;> norm_num [Nat.choose]
  have h2 : ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2
      ≤ ∑ c : G.ConnectedComponent, 2 * (c.supp.ncard - 1) :=
    Finset.sum_le_sum (fun c _ => hch _ c.nonempty_supp.ncard_pos (hcomp_le4 c))
  rw [← Finset.mul_sum, hsum] at h2
  exact h1.trans h2

private lemma containsTriangle_of_len_three {k : ℕ} {G : SimpleGraph (Fin k)} {v : Fin k}
    (c : G.Walk v v) (h3 : c.length = 3) : ContainsTriangle G := by
  have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
  have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
  have h20 : G.Adj (c.getVert 2) (c.getVert 0) := by
    have h := c.adj_getVert_succ (i := 2) (by omega)
    rw [show (2 : ℕ) + 1 = c.length by omega, c.getVert_length] at h
    rw [c.getVert_zero]; exact h
  refine ⟨{c.getVert 0, c.getVert 1, c.getVert 2}, ?_, ?_⟩
  · have hne01 : c.getVert 0 ≠ c.getVert 1 := G.ne_of_adj h01
    have hne12 : c.getVert 1 ≠ c.getVert 2 := G.ne_of_adj h12
    have hne02 : c.getVert 0 ≠ c.getVert 2 := G.ne_of_adj h20.symm
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]; exact hne12),
      Finset.card_singleton]
  · intro x y hxy; rw [cliqueOn_adj] at hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy.2.1 with rfl | rfl | rfl <;> rcases hxy.2.2 with rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy.1 | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h20 | exact h20.symm

private lemma rank3_even_nonbip_6_classify (T : Finset (Sym2 (Fin 6))) (hTsub : T ⊆ allEdges 6)
    (hNB : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite)
    (hEvenT : Even T.card)
    (hrank : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3) :
    (∃ S ∈ triangles 6, ∃ e ∈ allEdges 6 \ triangleEdgeSet S, T = insert e (triangleEdgeSet S)) ∨
    (∃ Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4, T = Q.offDiag.image Sym2.mk.uncurry) := by
  let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) = 3 := by
    rw [← graphRank_eq_sum_component_sizes G]; exact hrank
  have hcomp_le4 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 4 := by
    intro c
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
      (by intro d _; exact Nat.zero_le _) (Finset.mem_univ c)
    rw [hsum] at hs; omega
  obtain ⟨v, c, hcyc, hodd⟩ := exists_odd_cycle_of_not_bipartite hNB
  have hc_le4 : c.length ≤ 4 := by
    have := length_sub_one_le_graphRank_of_isCycle hcyc; omega
  have hc_3 : c.length = 3 := by
    have := hcyc.three_le_length; obtain ⟨r, hr⟩ := hodd; omega
  obtain ⟨S, hScard, hSclique⟩ := containsTriangle_of_len_three c hc_3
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
  have hT_le6 : T.card ≤ 6 := card_le_six_of_graphRank_eq_three_6 hTsub hrank
  have h46 : T.card = 4 ∨ T.card = 6 := by obtain ⟨r, hr⟩ := hEvenT; omega
  rcases h46 with h4 | h6
  · left
    have hdiff_card : (T \ triangleEdgeSet S).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card htri_sub
      rw [triangleEdgeSet_card hScard, h4] at this; omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have he_mem : e ∈ T \ triangleEdgeSet S := by rw [he_eq]; simp
    refine ⟨S, mem_triangles.mpr hScard, e, Finset.mem_sdiff.mpr
      ⟨hTsub (Finset.mem_sdiff.mp he_mem).1, (Finset.mem_sdiff.mp he_mem).2⟩, ?_⟩
    ext x; constructor
    · intro hx; by_cases hxS : x ∈ triangleEdgeSet S
      · exact Finset.mem_insert_of_mem hxS
      · have hx' : x ∈ T \ triangleEdgeSet S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
        rw [he_eq, Finset.mem_singleton] at hx'
        rw [hx']; exact Finset.mem_insert_self e _
    · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact (Finset.mem_sdiff.mp he_mem).1
      · exact htri_sub hxS
  · right
    have hex4 : ∃ c0 : G.ConnectedComponent, c0.supp.ncard = 4 := by
      by_contra hno4; push Not at hno4
      have hcle3 : ∀ d : G.ConnectedComponent, d.supp.ncard ≤ 3 := by
        intro d; have := hcomp_le4 d; have := hno4 d; omega
      have hch : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → 2 * Nat.choose m 2 ≤ 3 * (m - 1) := by
        intro m h1 h3; rcases m with _ | _ | _ | _ | m <;> (try omega) <;> norm_num [Nat.choose]
      have h1 : T.card ≤ ∑ d : G.ConnectedComponent, Nat.choose d.supp.ncard 2 :=
        card_le_sum_choose_components_6 hTsub
      have h2 : 2 * ∑ d : G.ConnectedComponent, Nat.choose d.supp.ncard 2
          ≤ ∑ d : G.ConnectedComponent, 3 * (d.supp.ncard - 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun d _ => hch _ d.nonempty_supp.ncard_pos (hcle3 d))
      rw [← Finset.mul_sum (a := 3), hsum] at h2
      have h12 : 2 * T.card ≤ 9 := (Nat.mul_le_mul_left 2 h1).trans h2
      omega
    obtain ⟨c0, hc0⟩ := hex4
    have hrest : ∀ d : G.ConnectedComponent, d ≠ c0 → d.supp.ncard = 1 := by
      intro d hd
      have hdec := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
        (fun x => x.supp.ncard - 1) (Finset.mem_univ c0)
      rw [hsum, hc0] at hdec
      have hsum0 : ∑ x ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
          (x.supp.ncard - 1) = 0 := by omega
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
        hsum0 d (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩)
      have hpos := d.nonempty_supp.ncard_pos; omega
    let Q : Finset (Fin 6) := Finset.univ.filter (fun x : Fin 6 => x ∈ c0.supp)
    have hQ_card : Q.card = 4 := by
      have hEq : (Q : Set (Fin 6)) = c0.supp := by ext x; simp [Q]
      rw [← Set.ncard_coe_finset, hEq, hc0]
    have hsub_Q : T ⊆ Q.offDiag.image Sym2.mk.uncurry := by
      intro e he
      have hne := edge_ne_of_mem_allEdges_6 (hTsub he)
      have hadj : G.Adj e.out.1 e.out.2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [sym2_out_eq e]; exact he, hne⟩
      have h1Q : e.out.1 ∈ Q := by
        by_contra h1not
        have hcc_ne : G.connectedComponentMk e.out.1 ≠ c0 := fun h =>
          h1not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.ConnectedComponent.mem_supp_iff c0 _).mpr h⟩)
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hrest _ hcc_ne)
        have hz1 : e.out.1 = z := by
          have : e.out.1 ∈ (G.connectedComponentMk e.out.1).supp := by simp
          simpa [hz] using this
        have hz2 : e.out.2 = z := by
          have : e.out.2 ∈ (G.connectedComponentMk e.out.1).supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
            exact SimpleGraph.ConnectedComponent.sound hadj.reachable.symm
          simpa [hz] using this
        exact hne (hz1.trans hz2.symm)
      have h2Q : e.out.2 ∈ Q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1s : e.out.1 ∈ c0.supp := (Finset.mem_filter.mp h1Q).2
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1s ⊢
        exact (SimpleGraph.ConnectedComponent.sound hadj.reachable.symm).trans h1s
      exact Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
        Finset.mem_offDiag.mpr ⟨h1Q, h2Q, hne⟩, by simp [Function.uncurry, sym2_out_eq e]⟩
    have hQ_ec : (Q.offDiag.image Sym2.mk.uncurry).card = 6 := by
      rw [Sym2.card_image_offDiag Q, hQ_card]; norm_num [Nat.choose]
    exact ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ_card⟩,
      Finset.eq_of_subset_of_card_le hsub_Q (by omega)⟩

private noncomputable def triPlus1_6 : Finset (Finset (Sym2 (Fin 6))) :=
  (triangles 6).biUnion (fun S =>
    ((allEdges 6) \ triangleEdgeSet S).image (fun e => insert e (triangleEdgeSet S)))

private noncomputable def k4Fam_6 : Finset (Finset (Sym2 (Fin 6))) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 4).image (fun Q =>
    Q.offDiag.image Sym2.mk.uncurry)

private lemma mem_triPlus1_6 {T : Finset (Sym2 (Fin 6))} {S : Finset (Fin 6)} {e : Sym2 (Fin 6)}
    (hS : S ∈ triangles 6) (he : e ∈ (allEdges 6) \ triangleEdgeSet S)
    (hEq : T = insert e (triangleEdgeSet S)) :
    T ∈ triPlus1_6 := by
  unfold triPlus1_6
  exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_image.mpr ⟨e, he, hEq.symm⟩⟩

private lemma mem_k4Fam_6 {T : Finset (Sym2 (Fin 6))} {Q : Finset (Fin 6)}
    (hQ : Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4)
    (hEq : T = Q.offDiag.image Sym2.mk.uncurry) :
    T ∈ k4Fam_6 := by
  unfold k4Fam_6
  exact Finset.mem_image.mpr ⟨Q, hQ, hEq.symm⟩

private lemma card_rank3_even_nonbip_6_le :
    (((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
        Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3))).card ≤ 255 := by
  have hsub : ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
        Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3))
      ⊆ triPlus1_6 ∪ k4Fam_6 := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hTsub : T ⊆ allEdges 6 := Finset.mem_powerset.mp hT'.1
    have hcl := rank3_even_nonbip_6_classify T hTsub hT'.2.1 hT'.2.2.1 hT'.2.2.2
    refine Finset.mem_union.mpr ?_
    cases hcl with
    | inl h =>
      obtain ⟨S, hS, e, he, hEq⟩ := h
      exact Or.inl (mem_triPlus1_6 hS he hEq)
    | inr h =>
      obtain ⟨Q, hQ, hEq⟩ := h
      exact Or.inr (mem_k4Fam_6 hQ hEq)
  have hcard1 : triPlus1_6.card ≤ 240 := by
    unfold triPlus1_6
    calc ((triangles 6).biUnion (fun S =>
            ((allEdges 6) \ triangleEdgeSet S).image (fun e => insert e (triangleEdgeSet S)))).card
        ≤ ∑ S ∈ triangles 6, (((allEdges 6) \ triangleEdgeSet S).image
            (fun e => insert e (triangleEdgeSet S))).card := Finset.card_biUnion_le
      _ ≤ ∑ S ∈ triangles 6, ((allEdges 6) \ triangleEdgeSet S).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ _S ∈ triangles 6, 12 := by
          apply Finset.sum_congr rfl; intro S hS
          have h := Finset.card_sdiff_add_card_eq_card (triangleEdgeSet_subset_allEdges S)
          rw [triangleEdgeSet_card (mem_triangles.mp hS), card_allEdges_6] at h; omega
      _ = 240 := by
          have hEq : triangles 6 = (Finset.univ : Finset (Fin 6)).powersetCard 3 := by
            ext S; simp [triangles, mem_triangles]
          rw [Finset.sum_const, nsmul_eq_mul, hEq, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]; norm_num [Nat.choose]
  have hcard2 : k4Fam_6.card ≤ 15 := by
    unfold k4Fam_6
    calc (((Finset.univ : Finset (Fin 6)).powersetCard 4).image (fun Q =>
            Q.offDiag.image Sym2.mk.uncurry)).card
        ≤ ((Finset.univ : Finset (Fin 6)).powersetCard 4).card := Finset.card_image_le
      _ = Nat.choose 6 4 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = 15 := by norm_num [Nat.choose]
  calc _ ≤ (triPlus1_6 ∪ k4Fam_6).card := Finset.card_le_card hsub
    _ ≤ triPlus1_6.card + k4Fam_6.card := Finset.card_union_le _ _
    _ ≤ 240 + 15 := Nat.add_le_add hcard1 hcard2
    _ = 255 := by norm_num

/-- Every triangle-free even non-bipartite graph on `Fin 6` has rank `5` and is a 5-cycle plus one pendant edge. -/
private lemma rank5_and_card_trifree_even_nonbip_6 :
    (∀ T ∈ (allEdges 6).powerset,
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite →
      ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) →
      Even T.card →
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5) ∧
    (((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
      ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ∧
      Even T.card))).card ≤ 720 := by
  have hclassify : ∀ T ∈ (allEdges 6).powerset,
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite →
      ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) →
      Even T.card →
      ∃ (v : Fin 6) (f : Fin 5 → Fin 6) (u : Fin 5),
        Function.Injective f ∧ (∀ i, f i ≠ v) ∧
        T = insert s(v, f u)
          ({s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 4), s(f 4, f 0)} : Finset (Sym2 (Fin 6))) := by
    intro T hT hNB hntri hEvenT
    have hTsub : T ⊆ allEdges 6 := Finset.mem_powerset.mp hT
    set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))
    obtain ⟨w, c, hcyc, hodd⟩ := exists_odd_cycle_of_not_bipartite hNB
    have hc_le6 : c.length ≤ 6 := by
      have hnod := hcyc.support_nodup
      have hlt : c.support.tail.length = c.length := by
        rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
      have := hnod.length_le_card; rw [hlt, Fintype.card_fin] at this; exact this
    have hc_ne3 : c.length ≠ 3 := fun h3 =>
      hntri (containsTriangle_of_odd_closed_walk_length_three h3)
    have hc_5 : c.length = 5 := by
      have := hcyc.three_le_length; obtain ⟨r, hr⟩ := hodd; omega
    let f : Fin 5 → Fin 6 := fun i => c.getVert i.val
    have hfinj : Function.Injective f := fun i j hij =>
      Fin.ext (cycle_getVert_injOn_Ico hcyc (by omega) (by omega) hij)
    have hc_out : (Finset.univ \ Finset.univ.image f).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image f))
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin] at h; omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hc_out
    have hv_not : ∀ i : Fin 5, f i ≠ v := fun i hi => by
      have hm : v ∈ Finset.univ \ Finset.univ.image f := by rw [hv_eq]; simp
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have hv_cover : ∀ x : Fin 6, x = v ∨ ∃ i : Fin 5, f i = x := by
      intro x
      by_cases hx : x ∈ Finset.univ.image f
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact Or.inr ⟨i, hi⟩
      · left
        have : x ∈ Finset.univ \ Finset.univ.image f := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        simpa [hv_eq] using this
    have hadj_cyc : ∀ i : Fin 5, G.Adj (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      have h := c.adj_getVert_succ (i := i.val) (by omega)
      dsimp [f]
      by_cases h4 : i.val = 4
      · have hm : (i.val + 1) % 5 = 0 := by omega
        rw [hm, c.getVert_zero]
        have heq : c.getVert (i.val + 1) = w := by
          rw [show i.val + 1 = c.length by omega]; exact c.getVert_length
        rwa [heq] at h
      · have hm : (i.val + 1) % 5 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [hm]
    have htri_contra : ∀ p q r : Fin 6, G.Adj p q → G.Adj q r → G.Adj p r → False := by
      intro p q r hpq hqr hpr
      refine hntri ⟨{p, q, r},
        by simp [Finset.card_insert_of_notMem, G.ne_of_adj hpq, G.ne_of_adj hqr, G.ne_of_adj hpr],
        ?_⟩
      intro x y hxy; rw [cliqueOn_adj] at hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy.2.1 with rfl | rfl | rfl <;> rcases hxy.2.2 with rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy.1 | exact hpq | exact hpq.symm | exact hqr | exact hqr.symm | exact hpr | exact hpr.symm
    let C5 : Finset (Sym2 (Fin 6)) :=
      {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 4), s(f 4, f 0)}
    have hC5_sub : C5 ⊆ T := by
      intro e he
      simp only [C5, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact mem_of_fromEdgeSet_adj (hadj_cyc 0)
      · exact mem_of_fromEdgeSet_adj (hadj_cyc 1)
      · exact mem_of_fromEdgeSet_adj (hadj_cyc 2)
      · exact mem_of_fromEdgeSet_adj (hadj_cyc 3)
      · exact mem_of_fromEdgeSet_adj (hadj_cyc 4)
    have hC5_card : C5.card = 5 := by
      have hd : ∀ a b : Fin 5, f a = f b ↔ a = b := fun a b => hfinj.eq_iff
      have hne_pair : ∀ a b c d : Fin 5, (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
          s(f a, f b) ≠ s(f c, f d) := by
        intro a b c d h1 h2 heq
        rw [Sym2.eq_iff, hd, hd, hd, hd] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h1.elim (fun h => h ha) (fun h => h hb)
        · exact h2.elim (fun h => h ha) (fun h => h hb)
      dsimp [C5]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pair 0 1 1 2 (Or.inl (by decide)) (Or.inl (by decide)),
          hne_pair 0 1 2 3 (Or.inl (by decide)) (Or.inl (by decide)),
          hne_pair 0 1 3 4 (Or.inl (by decide)) (Or.inl (by decide)),
          hne_pair 0 1 4 0 (Or.inl (by decide)) (Or.inr (by decide))⟩)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pair 1 2 2 3 (Or.inl (by decide)) (Or.inl (by decide)),
          hne_pair 1 2 3 4 (Or.inl (by decide)) (Or.inl (by decide)),
          hne_pair 1 2 4 0 (Or.inl (by decide)) (Or.inl (by decide))⟩)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pair 2 3 3 4 (Or.inl (by decide)) (Or.inl (by decide)),
          hne_pair 2 3 4 0 (Or.inl (by decide)) (Or.inl (by decide))⟩)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]
        exact hne_pair 3 4 4 0 (Or.inl (by decide)) (Or.inl (by decide)))]
      rw [Finset.card_singleton]
    -- No chords among `{f 0, ..., f 4}`
    have hno_chord : ∀ i j : Fin 5, G.Adj (f i) (f j) → s(f i, f j) ∈ C5 := by
      intro i j hij
      have hne : i ≠ j := fun h => G.ne_of_adj hij (by rw [h])
      have h01 := hadj_cyc 0; have h12 := hadj_cyc 1; have h23 := hadj_cyc 2
      have h34 := hadj_cyc 3; have h40 := hadj_cyc 4
      have h02_f : G.Adj (f 0) (f 2) → False := fun hij => htri_contra (f 0) (f 1) (f 2) h01 h12 hij
      have h13_f : G.Adj (f 1) (f 3) → False := fun hij => htri_contra (f 1) (f 2) (f 3) h12 h23 hij
      have h24_f : G.Adj (f 2) (f 4) → False := fun hij => htri_contra (f 2) (f 3) (f 4) h23 h34 hij
      have h30_f : G.Adj (f 3) (f 0) → False := fun hij => htri_contra (f 3) (f 4) (f 0) h34 h40 hij
      have h41_f : G.Adj (f 4) (f 1) → False := fun hij => htri_contra (f 4) (f 0) (f 1) h40 h01 hij
      fin_cases i <;> fin_cases j <;> dsimp only at hij hne
      all_goals first
        | exact absurd rfl hne
        | exact (h02_f (by simpa using hij)).elim
        | exact (h02_f (by simpa using hij.symm)).elim
        | exact (h13_f (by simpa using hij)).elim
        | exact (h13_f (by simpa using hij.symm)).elim
        | exact (h24_f (by simpa using hij)).elim
        | exact (h24_f (by simpa using hij.symm)).elim
        | exact (h30_f (by simpa using hij)).elim
        | exact (h30_f (by simpa using hij.symm)).elim
        | exact (h41_f (by simpa using hij)).elim
        | exact (h41_f (by simpa using hij.symm)).elim
        | simp [C5]
    -- Neighbors of `v` on the 5-cycle form an independent set, so at most 2!
    let N : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => G.Adj v (f i))
    have hN_le2 : N.card ≤ 2 := by
      have hindep : ∀ i j : Fin 5, i ∈ N → j ∈ N →
          ¬ ((i.val + 1) % 5 = j.val) := by
        intro i j hi hj hstep
        have hai := (Finset.mem_filter.mp hi).2
        have haj := (Finset.mem_filter.mp hj).2
        have hcyc_ij : G.Adj (f i) (f j) := by
          have h := hadj_cyc i; convert h using 2; exact Fin.ext hstep.symm
        exact htri_contra v (f i) (f j) hai hcyc_ij haj
      by_contra hge3
      have h3 : 3 ≤ N.card := by omega
      -- Pigeonhole: if `|N| ≥ 3` in `Fin 5`, two elements are adjacent mod 5.
      have hbad : ∀ S : Finset (Fin 5), 3 ≤ S.card →
          ∃ i ∈ S, ∃ j ∈ S, (i.val + 1) % 5 = j.val := by
        intro S hS; by_contra hno; push Not at hno
        have h01 := fun h0 h1 => hno 0 h0 1 h1 (by decide)
        have h12 := fun h1 h2 => hno 1 h1 2 h2 (by decide)
        have h23 := fun h2 h3 => hno 2 h2 3 h3 (by decide)
        have h34 := fun h3 h4 => hno 3 h3 4 h4 (by decide)
        have h40 := fun h4 h0 => hno 4 h4 0 h0 (by decide)
        have hsum : (if (0 : Fin 5) ∈ S then 1 else 0) + (if (1 : Fin 5) ∈ S then 1 else 0)
            + (if (2 : Fin 5) ∈ S then 1 else 0) + (if (3 : Fin 5) ∈ S then 1 else 0)
            + (if (4 : Fin 5) ∈ S then 1 else 0) = S.card := by
          have : S.card = ∑ i : Fin 5, if i ∈ S then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, smul_eq_mul, mul_one]
          rw [this, Fin.sum_univ_five]
        by_cases c0 : (0 : Fin 5) ∈ S <;> by_cases c1 : (1 : Fin 5) ∈ S <;>
          by_cases c2 : (2 : Fin 5) ∈ S <;> by_cases c3 : (3 : Fin 5) ∈ S <;>
          by_cases c4 : (4 : Fin 5) ∈ S <;> simp only [c0, c1, c2, c3, c4, ↓reduceIte] at hsum
        all_goals first
          | exact (h01 c0 c1).elim
          | exact (h12 c1 c2).elim
          | exact (h23 c2 c3).elim
          | exact (h34 c3 c4).elim
          | exact (h40 c4 c0).elim
          | omega
      obtain ⟨i, hi, j, hj, hstep⟩ := hbad N h3
      exact hindep i j hi hj hstep
    have hT_eq_union : T = C5 ∪ N.image (fun i => s(v, f i)) := by
      ext e; constructor
      · intro he
        have hne := edge_ne_of_mem_allEdges_6 (hTsub he)
        have hadj : G.Adj e.out.1 e.out.2 := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [sym2_out_eq e]; exact he, hne⟩
        rcases hv_cover e.out.1 with h1 | ⟨i, h1⟩ <;> rcases hv_cover e.out.2 with h2 | ⟨j, h2⟩
        · exact absurd (h1.trans h2.symm) hne
        · apply Finset.mem_union_right
          rw [← sym2_out_eq e, h1, ← h2]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := hadj; rw [h1, ← h2] at this; exact this⟩, rfl⟩
        · apply Finset.mem_union_right
          rw [← sym2_out_eq e, ← h1, h2, Sym2.eq_swap]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := hadj.symm; rw [h2, ← h1] at this; exact this⟩, rfl⟩
        · apply Finset.mem_union_left
          rw [← sym2_out_eq e, ← h1, ← h2]
          exact hno_chord i j (by rw [h1, h2]; exact hadj)
      · intro he; rcases Finset.mem_union.mp he with hC | hN
        · exact hC5_sub hC
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hN
          exact mem_of_fromEdgeSet_adj (Finset.mem_filter.mp hi).2
    have hdisj : Disjoint C5 (N.image (fun i => s(v, f i))) := by
      refine Finset.disjoint_left.mpr ?_
      intro e hC hN
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hN
      simp only [C5, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hC
      rcases hC with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
        | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
      all_goals exact hv_not _ h.symm
    have hT_card_eq : T.card = 5 + N.card := by
      rw [hT_eq_union, Finset.card_union_of_disjoint hdisj, hC5_card,
        Finset.card_image_of_injOn]
      intro i _ j _ hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hfinj h
      · exact (hv_not _ h.symm).elim
    have hN_1 : N.card = 1 := by obtain ⟨r, hr⟩ := hEvenT; omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hN_1
    refine ⟨v, f, u, hfinj, hv_not, ?_⟩
    rw [hT_eq_union, hu_eq, Finset.image_singleton, Finset.union_comm, Finset.singleton_union]
  constructor
  · intro T hT hNB hntri hEvenT
    obtain ⟨v, f, u, hfinj, hv_not, hTeq⟩ := hclassify T hT hNB hntri hEvenT
    set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))
    have hpre : G.Preconnected := by
      have hadj_cyc : ∀ i : Fin 5, G.Adj (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) := by
        intro i
        have hm : s(f i, f ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) ∈ T := by
          rw [hTeq]; apply Finset.mem_insert_of_mem; fin_cases i <;> simp
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨hm, fun h => by have := hfinj h; fin_cases i <;> simp at this⟩
      have hv_adj : G.Adj v (f u) := by
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨by rw [hTeq]; simp, (hv_not u).symm⟩
      have hr0 : ∀ x : Fin 6, G.Reachable (f 0) x := by
        have hrf : ∀ i : Fin 5, G.Reachable (f 0) (f i) := by
          intro i; fin_cases i
          · exact SimpleGraph.Reachable.refl _
          · exact (hadj_cyc 0).reachable
          · exact (hadj_cyc 0).reachable.trans (hadj_cyc 1).reachable
          · exact (hadj_cyc 0).reachable.trans ((hadj_cyc 1).reachable.trans (hadj_cyc 2).reachable)
          · exact (hadj_cyc 4).symm.reachable
        intro x
        by_cases hx : x = v
        · subst hx; exact (hrf u).trans hv_adj.symm.reachable
        · have hcov : ∃ i : Fin 5, f i = x := by
            by_contra hno
            have hsub : insert v (Finset.univ.image f) ⊆ Finset.univ.erase x := by
              intro y hy; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              rcases Finset.mem_insert.mp hy with rfl | hyf
              · exact Ne.symm hx
              · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyf
                exact fun heq => hno ⟨i, heq⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by
              intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact hv_not i hi),
              Finset.card_image_of_injective _ hfinj, Finset.card_erase_of_mem (Finset.mem_univ x),
              Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
            omega
          obtain ⟨i, rfl⟩ := hcov; exact hrf i
      exact fun a b => (hr0 a).symm.trans (hr0 b)
    haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    rw [graphRank_eq_sum_component_sizes G]
    have huniq : (Finset.univ : Finset G.ConnectedComponent) = {G.connectedComponentMk v} := by
      ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      obtain ⟨x, rfl⟩ := c.exists_rep
      exact SimpleGraph.ConnectedComponent.sound (hpre x v)
    rw [huniq, Finset.sum_singleton]
    have hsupp : (G.connectedComponentMk v).supp = Set.univ := by
      ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.sound (hpre x v)]
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · -- Surject `(v : Fin 6) × Equiv.Perm (Fin 4) × (u : Fin 5)` onto the family (`6 * 24 * 5 = 720`).
    let mkT (v : Fin 6) (π : Equiv.Perm (Fin 4)) (u : Fin 5) : Finset (Sym2 (Fin 6)) :=
      let g : Fin 5 → Fin 6 := fun i =>
        if h : i.val = 0 then v.succAbove 0
        else v.succAbove (π ⟨i.val - 1, by omega⟩ |>.succ)
      insert s(v, g u)
        ({s(g 0, g 1), s(g 1, g 2), s(g 2, g 3), s(g 3, g 4), s(g 4, g 0)} : Finset (Sym2 (Fin 6)))
    let dom := (Finset.univ : Finset (Fin 6 × Equiv.Perm (Fin 4) × Fin 5))
    have hsub : ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
        ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧
        ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ∧
        Even T.card)) ⊆ dom.image (fun p => mkT p.1 p.2.1 p.2.2) := by
      intro T hT
      have hT' := Finset.mem_filter.mp hT
      obtain ⟨v, f, u, hfinj, hv_not, hTeq⟩ := hclassify T hT'.1 hT'.2.1 hT'.2.2.1 hT'.2.2.2
      -- Rotate `f` so that `f 0 = v.succAbove 0`
      have hex0 : ∃ r : Fin 5, f r = v.succAbove 0 := by
        have hsurj : Function.Surjective (fun i : Fin 5 => f i) → True := fun _ => trivial
        have hmem : v.succAbove 0 ∈ Finset.univ.image f := by
          by_contra hnot
          have hsub' : insert v (Finset.univ.image f) ⊆ Finset.univ.erase (v.succAbove 0) := by
            intro y hy; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            rcases Finset.mem_insert.mp hy with hyv | hyf
            · rw [hyv]; exact (Fin.succAbove_ne v 0).symm
            · intro heq; exact hnot (heq ▸ hyf)
          have hc := Finset.card_le_card hsub'
          rw [Finset.card_insert_of_notMem (by
            intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact hv_not i hi),
            Finset.card_image_of_injective _ hfinj, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
          omega
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
        exact ⟨r, hr⟩
      obtain ⟨r, hr⟩ := hex0
      let f' : Fin 5 → Fin 6 := fun i => f ⟨(r.val + i.val) % 5, Nat.mod_lt _ (by omega)⟩
      have hf'_inj : Function.Injective f' := by
        intro i j hij; have h1 := hfinj hij
        have h2 : (r.val + i.val) % 5 = (r.val + j.val) % 5 := congrArg Fin.val h1
        exact Fin.ext (by omega)
      have hf'_0 : f' 0 = v.succAbove 0 := by
        dsimp [f']; simpa [Nat.mod_eq_of_lt r.isLt] using hr
      have hf'_ne_v : ∀ i : Fin 5, f' i ≠ v := fun i => hv_not _
      have hsucc : ∀ i : Fin 4, ∃ j : Fin 4, v.succAbove j.succ = f' ⟨i.val + 1, by omega⟩ := by
        intro i
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (hf'_ne_v ⟨i.val + 1, by omega⟩)
        have hk0 : k ≠ 0 := fun h0 => by
          rw [h0, ← hf'_0] at hk
          have := congrArg Fin.val (hf'_inj hk); simp at this
        exact ⟨k.pred hk0, by simpa [Fin.succ_pred] using hk⟩
      let πfun : Fin 4 → Fin 4 := fun i => Classical.choose (hsucc i)
      have hπ_spec : ∀ i : Fin 4, v.succAbove (πfun i).succ = f' ⟨i.val + 1, by omega⟩ :=
        fun i => Classical.choose_spec (hsucc i)
      have hπ_inj : Function.Injective πfun := fun i j hij => by
        have h1 : f' ⟨i.val + 1, by omega⟩ = f' ⟨j.val + 1, by omega⟩ := by
          rw [← hπ_spec i, ← hπ_spec j, hij]
        have h2 := congrArg Fin.val (hf'_inj h1)
        simp only [Fin.val_mk] at h2
        exact Fin.ext (by omega)
      let π : Equiv.Perm (Fin 4) := Equiv.ofBijective πfun (Finite.injective_iff_bijective.mp hπ_inj)
      let u' : Fin 5 := ⟨(u.val + 5 - r.val) % 5, Nat.mod_lt _ (by omega)⟩
      refine Finset.mem_image.mpr ⟨(v, π, u'), Finset.mem_univ _, ?_⟩
      have hg_eq : ∀ i : Fin 5,
          (if h : i.val = 0 then v.succAbove 0 else v.succAbove (π ⟨i.val - 1, by omega⟩).succ) = f' i := by
        intro i
        by_cases h0 : i.val = 0
        · rw [dif_pos h0, ← hf'_0]; congr 1; exact Fin.ext h0.symm
        · rw [dif_neg h0]; change v.succAbove (πfun ⟨i.val - 1, by omega⟩).succ = f' i
          rw [hπ_spec]; congr 1; apply Fin.ext; change i.val - 1 + 1 = i.val; omega
      have hgu : f' u' = f u := by
        dsimp [f', u']; congr 1; apply Fin.ext
        have : (r.val + (u.val + 5 - r.val) % 5) % 5 = u.val := by omega
        exact this
      have hC5_rot :
          ({s(f' 0, f' 1), s(f' 1, f' 2), s(f' 2, f' 3), s(f' 3, f' 4), s(f' 4, f' 0)} : Finset (Sym2 (Fin 6)))
          = {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 4), s(f 4, f 0)} := by
        have hf'_eq : ∀ i : Fin 5, f' i = f (r + i) := fun i => by
          dsimp [f']; congr 1
        simp_rw [hf'_eq]
        fin_cases r
        · simp
        · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hg0 := hg_eq 0; have hg1 := hg_eq 1; have hg2 := hg_eq 2
      have hg3 := hg_eq 3; have hg4 := hg_eq 4; have hgu' := hg_eq u'
      dsimp only [mkT]
      rw [hgu', hg0, hg1, hg2, hg3, hg4, hgu, hC5_rot, ← hTeq]
    calc _ ≤ (dom.image (fun p => mkT p.1 p.2.1 p.2.2)).card := Finset.card_le_card hsub
      _ ≤ dom.card := Finset.card_image_le
      _ = 720 := by
          simp only [dom, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm]
          norm_num [Nat.factorial]

/-! ### Section 2: Odd cyclic bipartite counts on `Fin 6` -/

private noncomputable def fourVerts6 (C : SimpleGraph (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter (fun u => ∃ w, C.Adj u w)

private lemma mem_fourVerts6_of_edge {C : SimpleGraph (Fin 6)} {e : Sym2 (Fin 6)}
    (he : e ∈ fourEdgeFinset C) {x : Fin 6} (hx : x ∈ e) : x ∈ fourVerts6 C := by
  simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at he
  induction e using Sym2.ind with | _ a b =>
  have hab : C.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
  simp only [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hab⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hab.symm⟩

private lemma card_fourVerts6_of_isFourCycleGraph {C : SimpleGraph (Fin 6)}
    (hC : IsFourCycleGraph C) : (fourVerts6 C).card = 4 := by
  obtain ⟨e, he, hiff, hsurj⟩ := hC
  have hEq : fourVerts6 C = Finset.univ.image e := by
    ext u; simp only [fourVerts6, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨w, huw⟩; obtain ⟨i, _, hi, _⟩ := hsurj u w huw; exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, (hiff _ _).mpr (Or.inl rfl)⟩
  rw [hEq, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]

private lemma fin4_cycle_cases (a b c d : Fin 4)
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

private def mkE4_6 (f : Fin 4 → Fin 6) : Finset (Sym2 (Fin 6)) :=
  {s(f 0, f 1), s(f 1, f 2), s(f 2, f 3), s(f 3, f 0)}

private noncomputable def cycOn6 (Q : Finset (Fin 6)) : Finset (Finset (Sym2 (Fin 6))) :=
  if hQ : Q.card = 4 then
    let eQ : Fin 4 ≃ Q := (Fintype.equivFinOfCardEq (by simp [hQ])).symm
    let e4 : Fin 4 → Fin 6 := fun i => (eQ i).val
    {mkE4_6 e4,
     mkE4_6 (fun i => e4 (![0, 1, 3, 2] i)),
     mkE4_6 (fun i => e4 (![0, 2, 1, 3] i))}
  else ∅

private lemma fourEdgeFinset_mem_cycOn6_self {C : SimpleGraph (Fin 6)} (hCis : IsFourCycleGraph C) :
    fourEdgeFinset C ∈ cycOn6 (fourVerts6 C) := by
  let Q := fourVerts6 C
  have hQ4 : Q.card = 4 := card_fourVerts6_of_isFourCycleGraph hCis
  change fourEdgeFinset C ∈ cycOn6 Q
  unfold cycOn6; rw [dif_pos hQ4]
  let eQ : Fin 4 ≃ Q := (Fintype.equivFinOfCardEq (by simp [hQ4])).symm
  let e4 : Fin 4 → Fin 6 := fun i => (eQ i).val
  obtain ⟨g, hg_inj, hiff, hsurj⟩ := hCis
  have hrange : ∀ i : Fin 4, ∃ j : Fin 4, e4 j = g i := fun i => by
    have hm : g i ∈ Q := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, g ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩, (hiff _ _).mpr (Or.inl rfl)⟩
    exact ⟨eQ.symm ⟨g i, hm⟩, by simp [e4]⟩
  let π : Fin 4 → Fin 4 := fun i => Classical.choose (hrange i)
  have hπ_spec : ∀ i, e4 (π i) = g i := fun i => Classical.choose_spec (hrange i)
  have hπ_inj : Function.Injective π := fun i j h => hg_inj (by rw [← hπ_spec i, ← hπ_spec j, h])
  have hE_eq : fourEdgeFinset C
      = ({s(π 0, π 1), s(π 1, π 2), s(π 2, π 3), s(π 3, π 0)} : Finset (Sym2 (Fin 4))).image (Sym2.map e4) := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hxy
      obtain ⟨i, j, rfl, rfl⟩ := hsurj x y hxy
      have hij := (hiff i j).mp hxy
      refine ⟨s(π i, π j), ?_, by simp [hπ_spec]⟩
      fin_cases i <;> fin_cases j <;> simp [cycle4Adj, Sym2.eq_iff] at hij ⊢
    · rintro ⟨f, hf, hmap⟩
      rcases hf with rfl | rfl | rfl | rfl <;>
        simp only [Sym2.map_mk, hπ_spec, Sym2.eq_iff] at hmap <;>
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact (hiff _ _).mpr (by simp [cycle4Adj])
  have himg : ∀ a b c d : Fin 4,
      ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 4))).image (Sym2.map e4)
        = {s(e4 a, e4 b), s(e4 b, e4 c), s(e4 c, e4 d), s(e4 d, e4 a)} := by
    intro a b c d; simp [Finset.image_insert, Finset.image_singleton]
  rw [hE_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, mkE4_6]
  rcases fin4_cycle_cases (π 0) (π 1) (π 2) (π 3)
      (fun h => absurd (hπ_inj h) (by decide)) (fun h => absurd (hπ_inj h) (by decide))
      (fun h => absurd (hπ_inj h) (by decide)) (fun h => absurd (hπ_inj h) (by decide))
      (fun h => absurd (hπ_inj h) (by decide)) (fun h => absurd (hπ_inj h) (by decide))
    with h | h | h
  · left; rw [h, himg]
  · right; left; rw [h, himg]; simp [e4, eQ]
  · right; right; rw [h, himg]; simp [e4, eQ]

private noncomputable def extEdgesOfQ6 (Q : Finset (Fin 6)) : Finset (Sym2 (Fin 6)) :=
  (allEdges 6).filter (fun e => ¬ (e.out.1 ∈ Q ∧ e.out.2 ∈ Q))

private noncomputable def famRank4_6 : Finset (Finset (Sym2 (Fin 6))) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 4).biUnion (fun Q =>
    (cycOn6 Q).biUnion (fun E => (extEdgesOfQ6 Q).image (fun e => insert e E)))

private lemma rank4_odd_cyc_bip_6_classify {T : Finset (Sym2 (Fin 6))} (hTsub : T ⊆ allEdges 6)
    (hB : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite)
    (hOddT : Odd T.card)
    (hNA : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic)
    (hr4 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4) :
    ∃ Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      ∃ E ∈ cycOn6 Q, ∃ e ∈ extEdgesOfQ6 Q, T = insert e E := by
    set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))
    obtain ⟨w, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hNA
    have hc_le5 : c.length ≤ 5 := by
      have := length_sub_one_le_graphRank_of_isCycle hc; omega
    have hc_ge3 : 3 ≤ c.length := hc.three_le_length
    have hc_even : Even c.length := by
      obtain ⟨col⟩ := hB
      have hpar : ∀ t : ℕ, t ≤ c.length → (col (c.getVert t) = col w ↔ Even t) := by
        intro t ht
        induction t with
        | zero => simp [c.getVert_zero]
        | succ t' ih =>
          have hadj := c.adj_getVert_succ (i := t') (by omega)
          have hne := col.valid hadj
          have h3 : ∀ a b d : Fin 2, a ≠ b → (b = d ↔ ¬ a = d) := by decide
          rw [h3 (col (c.getVert t')) (col (c.getVert (t' + 1))) (col w) hne, ih (by omega)]
          constructor
          · intro hno; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hno; exact ⟨r + 1, by omega⟩
          · intro ⟨r, hr⟩ ⟨s, hs⟩; omega
      exact (hpar c.length le_rfl).mp (by rw [c.getVert_length])
    have hc_4 : c.length = 4 := by obtain ⟨r, hr⟩ := hc_even; omega
    let f4 : Fin 4 → Fin 6 := fun i => c.getVert i.val
    have hf4_inj : Function.Injective f4 := fun i j hij =>
      Fin.ext (cycle_getVert_injOn_Ico hc (by omega) (by omega) hij)
    let C : SimpleGraph (Fin 6) := cycle4Graph.map f4
    have hC_is : IsFourCycleGraph C := by
      refine ⟨f4, hf4_inj, ?_, ?_⟩
      · intro i j
        change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 6)).Adj (f4 i) (f4 j) ↔ cycle4Adj i j
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨a, b, hab, ha, hb⟩
          have := hf4_inj ha; have := hf4_inj hb; subst a; subst b; exact hab
        · intro h; exact ⟨i, j, h, rfl, rfl⟩
      · intro a b hab
        change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 6)).Adj a b at hab
        rw [SimpleGraph.map_adj] at hab
        obtain ⟨i, j, _, hi, hj⟩ := hab
        exact ⟨i, j, hi.symm, hj.symm⟩
    have hC_le_G : C ≤ G := by
      intro a b hab
      change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 6)).Adj a b at hab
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
      simp only [fourEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeSet] at he
      exact mem_of_fromEdgeSet_adj (hC_le_G he)
    haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hsum := graphRank_eq_sum_component_sizes G
    rw [hr4] at hsum
    have hsum_v := sum_component_sizes_6 G
    -- Component `c0` containing `C` has size `4` or `5`.
    let c0 := G.connectedComponentMk (f4 0)
    have hC_in_c0 : ∀ i : Fin 4, f4 i ∈ c0.supp := by
      intro i
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      apply SimpleGraph.ConnectedComponent.sound
      have h0 : ∀ t : Fin 4, C.Reachable (f4 t) (f4 0) := by
        intro t
        have ha : ∀ s : Fin 4, C.Adj (f4 s) (f4 ⟨(s.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := fun s => by
          change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 6)).Adj _ _
          rw [SimpleGraph.map_adj]; exact ⟨s, _, Or.inl rfl, rfl, rfl⟩
        fin_cases t
        · exact SimpleGraph.Reachable.refl _
        · exact (ha 0).symm.reachable
        · exact (ha 1).symm.reachable.trans (ha 0).symm.reachable
        · exact (ha 3).reachable
      exact (h0 i).mono hC_le_G
    have hc0_ge4 : 4 ≤ c0.supp.ncard := by
      have hsub4 : ((Finset.univ.image f4 : Finset (Fin 6)) : Set (Fin 6)) ⊆ c0.supp := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact hC_in_c0 i
      have hle := Set.ncard_le_ncard hsub4 (Set.toFinite _)
      rwa [Set.ncard_coe_finset, Finset.card_image_of_injective _ hf4_inj,
        Finset.card_univ, Fintype.card_fin] at hle
    have hc0_le5 : c0.supp.ncard ≤ 5 := by
      have hs := Finset.single_le_sum (s := Finset.univ)
        (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
        (by intro d _; exact Nat.zero_le _) (Finset.mem_univ c0)
      rw [← hsum] at hs; omega
    -- Max edges in `G` is `5` (for `(5,1)` with odd count) or `5` (for `(4,2)`): hence `T.card = 5`!
    have hT_5 : T.card = 5 := by
      have hT_ge5 : 5 ≤ T.card := by
        have h4 := (fourEdgeFinset_card_of_isFourCycleGraph hC_is).symm.trans_le
          (Finset.card_le_card hC_sub_T)
        obtain ⟨r, hr⟩ := hOddT; omega
      have hT_le6 : T.card ≤ 6 := by
        obtain ⟨col⟩ := hB
        have hc0_eq : c0.supp.ncard = 4 ∨ c0.supp.ncard = 5 := by omega
        rcases hc0_eq with h4 | h5
        · -- Component sizes are `(4, 2)`: `c0` has ≤ 4 edges (bipartite on 4), other has ≤ 1 edge → total ≤ 5!
          have hdec := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
            (fun d => d.supp.ncard - 1) (Finset.mem_univ c0)
          rw [← hsum, h4] at hdec
          have hrest1 : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
              (d.supp.ncard - 1) = 1 := by omega
          let Q0 : Finset (Fin 6) := Finset.univ.filter (fun x : Fin 6 => x ∈ c0.supp)
          have hQ0 : Q0.card = 4 := by
            have hEq : (Q0 : Set (Fin 6)) = c0.supp := by ext x; simp [Q0]
            rw [← Set.ncard_coe_finset, hEq, h4]
          let P0 := Q0.filter (fun x => col x = 0)
          let P1 := Q0.filter (fun x => col x = 1)
          have hdisj : Disjoint P0 P1 := Finset.disjoint_left.mpr (fun x h0 h1 =>
            absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide))
          have hPQ : P0.card + P1.card = 4 := by
            have hu : P0 ∪ P1 = Q0 := by
              ext x; simp only [Finset.mem_union, P0, P1, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hx
                have h01 : (col x).val = 0 ∨ (col x).val = 1 := by omega
                rcases h01 with h | h
                · exact Or.inl ⟨hx, Fin.ext h⟩
                · exact Or.inr ⟨hx, Fin.ext h⟩
            rw [← Finset.card_union_of_disjoint hdisj, hu, hQ0]
          have hprod4 : P0.card * P1.card ≤ 4 := by
            rcases h0 : P0.card with _ | _ | _ | _ | _ | n <;> (rw [h0] at hPQ; omega)
          let T0 := T.filter (fun e => e.out.1 ∈ c0.supp)
          let T1 := T.filter (fun e => e.out.1 ∉ c0.supp)
          have hT_split : T.card = T0.card + T1.card := by
            have h := Finset.card_filter_add_card_filter_not (s := T)
              (p := fun e => e.out.1 ∈ c0.supp)
            exact h.symm
          have hT0_le4 : T0.card ≤ 4 := by
            have hsub0 : T0 ⊆ (P0 ×ˢ P1).image Sym2.mk.uncurry := by
              intro e he
              have hm := Finset.mem_filter.mp he
              have hne := edge_ne_of_mem_allEdges_6 (hTsub hm.1)
              have hadj : G.Adj e.out.1 e.out.2 := by
                rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [sym2_out_eq e]; exact hm.1, hne⟩
              have h1Q : e.out.1 ∈ Q0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩
              have h2Q : e.out.2 ∈ Q0 := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have h1s := hm.2
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1s ⊢
                exact (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans h1s
              have hcne := col.valid hadj
              by_cases hc1 : col e.out.1 = 0
              · have hc2 : col e.out.2 = 1 := by
                  have : ∀ a b : Fin 2, a ≠ b → a = 0 → b = 1 := by decide
                  exact this _ _ hcne hc1
                exact Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
                  Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1Q, hc1⟩, Finset.mem_filter.mpr ⟨h2Q, hc2⟩⟩,
                  by simp [Function.uncurry, sym2_out_eq e]⟩
              · have hc1' : col e.out.1 = 1 := by
                  have : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
                  exact this _ hc1
                have hc2 : col e.out.2 = 0 := by
                  have : ∀ a b : Fin 2, a ≠ b → a = 1 → b = 0 := by decide
                  exact this _ _ hcne hc1'
                exact Finset.mem_image.mpr ⟨(e.out.2, e.out.1),
                  Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h2Q, hc2⟩, Finset.mem_filter.mpr ⟨h1Q, hc1'⟩⟩,
                  by simp [Function.uncurry, Sym2.eq_swap, sym2_out_eq e]⟩
            calc T0.card ≤ ((P0 ×ˢ P1).image Sym2.mk.uncurry).card := Finset.card_le_card hsub0
              _ ≤ (P0 ×ˢ P1).card := Finset.card_image_le
              _ = P0.card * P1.card := Finset.card_product P0 P1
              _ ≤ 4 := hprod4
          have hT1_le1 : T1.card ≤ 1 := by
            let ec (d : G.ConnectedComponent) : Finset (Sym2 (Fin 6)) :=
              T1.filter (fun e => e.out.1 ∈ d.supp)
            have hT1_sum : T1.card ≤ ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0, (ec d).card := by
              have hsub1 : T1 ⊆ ((Finset.univ : Finset G.ConnectedComponent).erase c0).biUnion ec := by
                intro e he
                have hm := Finset.mem_filter.mp he
                refine Finset.mem_biUnion.mpr ⟨G.connectedComponentMk e.out.1, ?_,
                  Finset.mem_filter.mpr ⟨he, by simp⟩⟩
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                intro heq; exact hm.2 ((SimpleGraph.ConnectedComponent.mem_supp_iff c0 _).mpr heq)
              exact (Finset.card_le_card hsub1).trans Finset.card_biUnion_le
            have hec_le : ∀ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
                (ec d).card ≤ d.supp.ncard - 1 := by
              intro d hd
              have hs := Finset.single_le_sum (s := (Finset.univ : Finset G.ConnectedComponent).erase c0)
                (f := fun x => x.supp.ncard - 1) (by intro _ _; exact Nat.zero_le _) hd
              have hm : d.supp.ncard ≤ 2 := by omega
              let Sd : Finset (Fin 6) := Finset.univ.filter (fun x : Fin 6 => x ∈ d.supp)
              have hSd : Sd.card = d.supp.ncard := by
                have hEq : (Sd : Set (Fin 6)) = d.supp := by ext x; simp [Sd]
                rw [← Set.ncard_coe_finset, hEq]
              have hsubd : ec d ⊆ Sd.offDiag.image Sym2.mk.uncurry := by
                intro e he
                have he1 := (Finset.mem_filter.mp he).1
                have he2 := (Finset.mem_filter.mp he).2
                have hT_e := (Finset.mem_filter.mp he1).1
                have hne := edge_ne_of_mem_allEdges_6 (hTsub hT_e)
                have hadj : G.Adj e.out.1 e.out.2 := by
                  rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [sym2_out_eq e]; exact hT_e, hne⟩
                have h2d : e.out.2 ∈ d.supp := by
                  have h1s := he2
                  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1s ⊢
                  exact (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans h1s
                exact Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
                  Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2d⟩, hne⟩,
                  by simp [Function.uncurry, sym2_out_eq e]⟩
              have hch : Nat.choose d.supp.ncard 2 ≤ d.supp.ncard - 1 := by
                have hp := d.nonempty_supp.ncard_pos
                rcases h : d.supp.ncard with _ | _ | _ | n <;> (try omega) <;> norm_num [Nat.choose]
              calc (ec d).card ≤ (Sd.offDiag.image Sym2.mk.uncurry).card := Finset.card_le_card hsubd
                _ = Nat.choose Sd.card 2 := Sym2.card_image_offDiag Sd
                _ = Nat.choose d.supp.ncard 2 := by rw [hSd]
                _ ≤ d.supp.ncard - 1 := hch
            exact hT1_sum.trans ((Finset.sum_le_sum hec_le).trans hrest1.le)
          omega
        · -- `c0.supp.ncard = 5`: bipartite on 5 vertices has ≤ 2 * 3 = 6 edges!
          let Q : Finset (Fin 6) := Finset.univ.filter (fun x : Fin 6 => x ∈ c0.supp)
          have hQ5 : Q.card = 5 := by
            have hEq : (Q : Set (Fin 6)) = c0.supp := by ext x; simp [Q]
            rw [← Set.ncard_coe_finset, hEq, h5]
          have hrest0 : ∀ d : G.ConnectedComponent, d ≠ c0 → d.supp.ncard = 1 := by
            intro d hd
            have hdec := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
              (fun x => x.supp.ncard - 1) (Finset.mem_univ c0)
            rw [← hsum, h5] at hdec
            have hsum0 : ∑ x ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
                (x.supp.ncard - 1) = 0 := by omega
            have ht0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
              hsum0 d (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩)
            have := d.nonempty_supp.ncard_pos; omega
          let P0 := Q.filter (fun x => col x = 0)
          let P1 := Q.filter (fun x => col x = 1)
          have hdisj : Disjoint P0 P1 := Finset.disjoint_left.mpr (fun x h0 h1 =>
            absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide))
          have hPQ : P0.card + P1.card = 5 := by
            have hu : P0 ∪ P1 = Q := by
              ext x; simp only [Finset.mem_union, P0, P1, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hx
                have h01 : (col x).val = 0 ∨ (col x).val = 1 := by omega
                rcases h01 with h | h
                · exact Or.inl ⟨hx, Fin.ext h⟩
                · exact Or.inr ⟨hx, Fin.ext h⟩
            rw [← Finset.card_union_of_disjoint hdisj, hu, hQ5]
          have hprod : P0.card * P1.card ≤ 6 := by
            rcases h0 : P0.card with _ | _ | _ | _ | _ | _ | n <;> (rw [h0] at hPQ; omega)
          have hT_sub_bip : T ⊆ (P0 ×ˢ P1).image Sym2.mk.uncurry := by
            intro e he
            have hne := edge_ne_of_mem_allEdges_6 (hTsub he)
            have hadj : G.Adj e.out.1 e.out.2 := by
              rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rwa [sym2_out_eq e], hne⟩
            have h1Q : e.out.1 ∈ Q := by
              by_contra h1n
              have hcc_ne : G.connectedComponentMk e.out.1 ≠ c0 := fun h =>
                h1n (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.ConnectedComponent.mem_supp_iff c0 _).mpr h⟩)
              obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hrest0 _ hcc_ne)
              have hz1 : e.out.1 = z := by
                have : e.out.1 ∈ (G.connectedComponentMk e.out.1).supp := by simp
                simpa [hz] using this
              have hz2 : e.out.2 = z := by
                have : e.out.2 ∈ (G.connectedComponentMk e.out.1).supp := by
                  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
                  exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
                simpa [hz] using this
              exact hne (hz1.trans hz2.symm)
            have h2Q : e.out.2 ∈ Q := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have h1s : e.out.1 ∈ c0.supp := (Finset.mem_filter.mp h1Q).2
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1s ⊢
              exact (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans h1s
            have hcne := col.valid hadj
            by_cases hc1 : col e.out.1 = 0
            · have hc2 : col e.out.2 = 1 := by
                have : ∀ a b : Fin 2, a ≠ b → a = 0 → b = 1 := by decide
                exact this _ _ hcne hc1
              exact Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
                Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1Q, hc1⟩, Finset.mem_filter.mpr ⟨h2Q, hc2⟩⟩,
                by simp [Function.uncurry, sym2_out_eq e]⟩
            · have hc1' : col e.out.1 = 1 := by
                have hfin2 : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
                exact hfin2 _ hc1
              have hc2 : col e.out.2 = 0 := by
                have : ∀ a b : Fin 2, a ≠ b → a = 1 → b = 0 := by decide
                exact this _ _ hcne hc1'
              exact Finset.mem_image.mpr ⟨(e.out.2, e.out.1),
                Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h2Q, hc2⟩, Finset.mem_filter.mpr ⟨h1Q, hc1'⟩⟩,
                by simp [Function.uncurry, Sym2.eq_swap, sym2_out_eq e]⟩
          calc T.card ≤ ((P0 ×ˢ P1).image Sym2.mk.uncurry).card := Finset.card_le_card hT_sub_bip
            _ ≤ (P0 ×ˢ P1).card := Finset.card_image_le
            _ = P0.card * P1.card := Finset.card_product P0 P1
            _ ≤ 6 := hprod
      obtain ⟨r, hr⟩ := hOddT; omega
    have hdiff : (T \ fourEdgeFinset C).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hC_sub_T
      rw [fourEdgeFinset_card_of_isFourCycleGraph hC_is, hT_5] at this; omega
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff
    have he_mem : e ∈ T \ fourEdgeFinset C := by rw [he_eq]; simp
    have he_T : e ∈ T := (Finset.mem_sdiff.mp he_mem).1
    have he_notC : e ∉ fourEdgeFinset C := (Finset.mem_sdiff.mp he_mem).2
    -- `e` cannot have both endpoints in `fourVerts6 C`, since `G` is bipartite and `C` is a 4-cycle!
    have he_ext : e ∈ extEdgesOfQ6 (fourVerts6 C) := by
      refine Finset.mem_filter.mpr ⟨hTsub he_T, ?_⟩
      rintro ⟨h1, h2⟩
      have hne := edge_ne_of_mem_allEdges_6 (hTsub he_T)
      have hadj : G.Adj e.out.1 e.out.2 :=
        (SimpleGraph.fromEdgeSet_adj _).mpr ⟨by rw [sym2_out_eq e]; exact he_T, hne⟩
      have hmem4 : ∀ x ∈ fourVerts6 C, ∃ i : Fin 4, f4 i = x := by
        intro x hx
        have ⟨y, hxy⟩ : ∃ y, C.Adj x y := by unfold fourVerts6 at hx; simpa using hx
        change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 6)).Adj x y at hxy
        rw [SimpleGraph.map_adj] at hxy
        obtain ⟨i, _, _, hi, _⟩ := hxy; exact ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hmem4 e.out.1 h1
      obtain ⟨j, hj⟩ := hmem4 e.out.2 h2
      have hC_ij : ¬ C.Adj (f4 i) (f4 j) := by
        intro hc'
        apply he_notC
        rw [← sym2_out_eq e, ← hi, ← hj]
        unfold fourEdgeFinset; simpa [SimpleGraph.mem_edgeSet] using hc'
      have hij : i ≠ j := fun h => hne (by rw [← hi, ← hj, h])
      -- The only non-edges of `C_4` are `(0, 2)` and `(1, 3)`, which create triangles in `G`!
      obtain ⟨col⟩ := hB
      have hcol_adj : ∀ t : Fin 4, col (f4 t) ≠ col (f4 ⟨(t.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := fun t =>
        col.valid (hC_le_G (by
          change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 6)).Adj _ _
          rw [SimpleGraph.map_adj]; exact ⟨t, _, Or.inl rfl, rfl, rfl⟩))
      have hsame02 : col (f4 0) = col (f4 2) := by
        have a := hcol_adj 0; have b := hcol_adj 1
        have : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
        exact this _ _ _ a b
      have hsame13 : col (f4 1) = col (f4 3) := by
        have a := hcol_adj 1; have b := hcol_adj 2
        have : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
        exact this _ _ _ a b
      have hcol_e : col (f4 i) ≠ col (f4 j) := col.valid (by rwa [hi, hj])
      have hcyc_ij : cycle4Adj i j := by
        fin_cases i <;> fin_cases j <;>
          first
            | exact absurd rfl hij
            | exact absurd hsame02 hcol_e
            | exact absurd hsame02.symm hcol_e
            | exact absurd hsame13 hcol_e
            | exact absurd hsame13.symm hcol_e
            | exact Or.inl rfl
            | exact Or.inr rfl
      apply hC_ij
      change (cycle4Graph.map (⟨f4, hf4_inj⟩ : Fin 4 ↪ Fin 6)).Adj _ _
      rw [SimpleGraph.map_adj]
      exact ⟨i, j, hcyc_ij, rfl, rfl⟩
    refine ⟨fourVerts6 C,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_fourVerts6_of_isFourCycleGraph hC_is⟩,
      fourEdgeFinset C, fourEdgeFinset_mem_cycOn6_self hC_is, e, he_ext, ?_⟩
    ext x; constructor
    · intro hx; by_cases hxC : x ∈ fourEdgeFinset C
      · exact Finset.mem_insert_of_mem hxC
      · have hx' : x ∈ T \ fourEdgeFinset C := Finset.mem_sdiff.mpr ⟨hx, hxC⟩
        rw [he_eq, Finset.mem_singleton] at hx'
        rw [hx']; exact Finset.mem_insert_self e _
    · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact he_T
      · exact hC_sub_T hxC

private lemma card_rank4_odd_cyc_bip_6_le :
    (((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4))).card ≤ 405 := by
  have hsub : ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4)) ⊆ famRank4_6 := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    obtain ⟨Q, hQ, E, hE, e, he, hEq⟩ := rank4_odd_cyc_bip_6_classify
      (Finset.mem_powerset.mp hT'.1) hT'.2.1 hT'.2.2.1 hT'.2.2.2.1 hT'.2.2.2.2
    unfold famRank4_6
    exact Finset.mem_biUnion.mpr ⟨Q, hQ, Finset.mem_biUnion.mpr ⟨E, hE, Finset.mem_image.mpr ⟨e, he, hEq.symm⟩⟩⟩
  have hcyc_le3 : ∀ Q : Finset (Fin 6), (cycOn6 Q).card ≤ 3 := by
    intro Q; unfold cycOn6; split_ifs
    · calc _ ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ (_ + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ (1 + 1) + 1 := by simp
        _ = 3 := by norm_num
    · simp
  have hext_le9 : ∀ Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4, (extEdgesOfQ6 Q).card ≤ 9 := by
    intro Q hQ
    have hV4 : Q.card = 4 := (Finset.mem_powersetCard.mp hQ).2
    have hVc2 : (Finset.univ \ Q).card = 2 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
      rw [hV4, Finset.card_univ, Fintype.card_fin] at h; omega
    have hsub9 : extEdgesOfQ6 Q ⊆
        ((Q ×ˢ (Finset.univ \ Q)).image Sym2.mk.uncurry)
        ∪ ((Finset.univ \ Q).offDiag.image Sym2.mk.uncurry) := by
      intro e he
      have hm := (Finset.mem_filter.mp he).1
      have hno := (Finset.mem_filter.mp he).2
      have hne := edge_ne_of_mem_allEdges_6 hm
      by_cases h1 : e.out.1 ∈ Q
      · have h2 : e.out.2 ∉ Q := fun h => hno ⟨h1, h⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
          Finset.mem_product.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩,
          by simp [Function.uncurry, sym2_out_eq e]⟩)
      · by_cases h2 : e.out.2 ∈ Q
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(e.out.2, e.out.1),
            Finset.mem_product.mpr ⟨h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩,
            by simp [Function.uncurry, Sym2.eq_swap, sym2_out_eq e]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e.out.1, e.out.2),
            Finset.mem_offDiag.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, hne⟩,
            by simp [Function.uncurry, sym2_out_eq e]⟩)
    calc (extEdgesOfQ6 Q).card
        ≤ ((Q ×ˢ (Finset.univ \ Q)).image Sym2.mk.uncurry).card
          + ((Finset.univ \ Q).offDiag.image Sym2.mk.uncurry).card :=
          (Finset.card_le_card hsub9).trans (Finset.card_union_le _ _)
      _ ≤ (Q ×ˢ (Finset.univ \ Q)).card + Nat.choose 2 2 := by
          apply Nat.add_le_add Finset.card_image_le
          rw [Sym2.card_image_offDiag, hVc2]
      _ = 9 := by rw [Finset.card_product, hV4, hVc2]; norm_num [Nat.choose]
  calc _ ≤ famRank4_6.card := Finset.card_le_card hsub
    _ ≤ ∑ Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
          ((cycOn6 Q).biUnion (fun E => (extEdgesOfQ6 Q).image (fun e => insert e E))).card := by
        unfold famRank4_6; exact Finset.card_biUnion_le
    _ ≤ ∑ Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
          ∑ E ∈ cycOn6 Q, ((extEdgesOfQ6 Q).image (fun e => insert e E)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
          ∑ _E ∈ cycOn6 Q, (extEdgesOfQ6 Q).card :=
        Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
    _ ≤ ∑ _Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4, 27 := by
        apply Finset.sum_le_sum; intro Q hQ
        calc ∑ _E ∈ cycOn6 Q, (extEdgesOfQ6 Q).card
            = (cycOn6 Q).card * (extEdgesOfQ6 Q).card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 3 * 9 := Nat.mul_le_mul (hcyc_le3 Q) (hext_le9 Q hQ)
          _ = 27 := by norm_num
    _ = 405 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        norm_num [Nat.choose]

private noncomputable def cross6 (S : Finset (Fin 6)) : Finset (Sym2 (Fin 6)) :=
  (allEdges 6).filter (fun e => (e.out.1 ∈ S ∧ e.out.2 ∉ S) ∨ (e.out.1 ∉ S ∧ e.out.2 ∈ S))

private noncomputable def fam2_6 : Finset (Finset (Sym2 (Fin 6))) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 2).biUnion (fun S =>
    (cross6 S).powerset.filter (fun T => 7 ≤ T.card ∧ Odd T.card))

private noncomputable def fam3_6 : Finset (Finset (Sym2 (Fin 6))) :=
  ((Finset.univ.erase (0 : Fin 6)).powersetCard 2).biUnion (fun S' =>
    (cross6 (insert (0 : Fin 6) S')).powerset.filter (fun T => 7 ≤ T.card ∧ Odd T.card))

private lemma card_cross6 (S : Finset (Fin 6)) : (cross6 S).card = S.card * (6 - S.card) := by
    have hEq : cross6 S = (S ×ˢ (Finset.univ \ S)).image Sym2.mk.uncurry := by
      ext e
      simp only [cross6, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Function.uncurry]
      constructor
      · rintro ⟨he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨(e.out.1, e.out.2), ⟨h1, h2⟩, sym2_out_eq e⟩
        · exact ⟨(e.out.2, e.out.1), ⟨h2, h1⟩, by rw [Sym2.eq_swap]; exact sym2_out_eq e⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        have hab : a ≠ b := fun h => hb (h ▸ ha)
        refine ⟨by rw [mem_allEdges]; simp [Sym2.mk_isDiag_iff, hab], ?_⟩
        have heq := sym2_out_eq s(a, b)
        have hma : a ∈ s(s(a, b).out.1, s(a, b).out.2) := by rw [heq]; simp
        have hmb : b ∈ s(s(a, b).out.1, s(a, b).out.2) := by rw [heq]; simp
        have hne_out : s(a, b).out.1 ≠ s(a, b).out.2 := by
          intro h; rw [h] at heq; exact absurd rfl (by rw [← Sym2.mk_isDiag_iff, heq]; simp [Sym2.mk_isDiag_iff, hab])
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
      have hb : (Finset.univ \ S).card = 6 - S.card := by omega
      rw [hb]
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
      rw [Function.uncurry, Function.uncurry, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h1.1 h2.2

private lemma graphRank_le_ncard_edgeSet_6 :
    ∀ (n : ℕ) (H : SimpleGraph (Fin 6)), H.edgeSet.ncard = n → graphRank H ≤ n := by
  intro n
  induction n with
  | zero =>
    intro H h0
    have hA : H.IsAcyclic := by
      intro v c hc
      have he : c.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; have := hc.three_le_length; omega) ∈ H.edgeSet :=
        c.edges_subset_edgeSet (List.getElem_mem _)
      have hpos : 0 < H.edgeSet.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨_, he⟩
      omega
    rw [graphRank_eq_ncard_edgeSet_of_acyclic hA, h0]
  | succ m ih =>
    intro H hsm
    have hne : H.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ a b =>
    let H' := H.deleteEdges {s(a, b)}
    have hcard' : H'.edgeSet.ncard = m := by
      rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_diff_singleton_of_mem he, hsm]; omega
    have hih := ih H' hcard'
    haveI : Fintype H.ConnectedComponent := Fintype.ofFinite _
    haveI : Fintype H'.ConnectedComponent := Fintype.ofFinite _
    have hrank_le : graphRank H ≤ graphRank H' + 1 := by
      rw [graphRank_eq_sum_component_sizes H, graphRank_eq_sum_component_sizes H']
      -- Compare component counts: `card CC(H') ≤ card CC(H) + 1`!
      have hsumH : ∑ c : H.ConnectedComponent, (c.supp.ncard - 1)
          = 6 - Fintype.card H.ConnectedComponent := by
        have h1 : (∑ c : H.ConnectedComponent, (c.supp.ncard - 1)) + Fintype.card H.ConnectedComponent
            = ∑ c : H.ConnectedComponent, c.supp.ncard := by
          rw [show Fintype.card H.ConnectedComponent = ∑ _c : H.ConnectedComponent, 1 by simp,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro c _
          have := c.nonempty_supp.ncard_pos; omega
        rw [sum_component_sizes_6 H] at h1; omega
      have hsumH' : ∑ c : H'.ConnectedComponent, (c.supp.ncard - 1)
          = 6 - Fintype.card H'.ConnectedComponent := by
        have h1 : (∑ c : H'.ConnectedComponent, (c.supp.ncard - 1)) + Fintype.card H'.ConnectedComponent
            = ∑ c : H'.ConnectedComponent, c.supp.ncard := by
          rw [show Fintype.card H'.ConnectedComponent = ∑ _c : H'.ConnectedComponent, 1 by simp,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro c _
          have := c.nonempty_supp.ncard_pos; omega
        rw [sum_component_sizes_6 H'] at h1; omega
      have hreach_or : ∀ x y : Fin 6, H.Reachable x y →
          H'.Reachable x y ∨ H'.Reachable y a ∨ H'.Reachable y b := by
        intro x y ⟨w⟩
        induction w with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons u v z huv _ ihw =>
          rcases ihw with h | ha | hb
          · by_cases heq : s(u, v) = s(a, b)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr h.symm)
              · exact Or.inr (Or.inl h.symm)
            · exact Or.inl ((SimpleGraph.Adj.reachable (by
                rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, by simpa using heq⟩)).trans h)
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr hb)
      let f : H.ConnectedComponent → H'.ConnectedComponent := fun c =>
        if c = H.connectedComponentMk a then H'.connectedComponentMk a
        else H'.connectedComponentMk c.exists_rep.choose
      have hsub : (Finset.univ : Finset H'.ConnectedComponent)
          ⊆ insert (H'.connectedComponentMk b)
              ((Finset.univ : Finset H.ConnectedComponent).image f) := by
        intro c _
        by_cases hcb : c = H'.connectedComponentMk b
        · rw [hcb]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          obtain ⟨x, rfl⟩ := c.exists_rep
          have hnb : ¬ H'.Reachable x b := fun h => hcb (SimpleGraph.ConnectedComponent.sound h)
          refine Finset.mem_image.mpr ⟨H.connectedComponentMk x, Finset.mem_univ _, ?_⟩
          dsimp only [f]
          split_ifs with hca
          · have hax : H.Reachable a x := SimpleGraph.ConnectedComponent.exact hca.symm
            rcases hreach_or a x hax with h | ha | hb
            · exact SimpleGraph.ConnectedComponent.sound h
            · exact SimpleGraph.ConnectedComponent.sound ha.symm
            · exact absurd hb hnb
          · have hna : ¬ H.Reachable a x := fun h => hca (SimpleGraph.ConnectedComponent.sound h.symm)
            have hrep : H.Reachable (H.connectedComponentMk x).exists_rep.choose x :=
              SimpleGraph.ConnectedComponent.exact (H.connectedComponentMk x).exists_rep.choose_spec
            rcases hreach_or _ x hrep with h | ha | hb
            · exact SimpleGraph.ConnectedComponent.sound h
            · exact absurd (ha.symm.mono (SimpleGraph.deleteEdges_le _)) hna
            · exact absurd hb hnb
      have hc_le : Fintype.card H'.ConnectedComponent ≤ Fintype.card H.ConnectedComponent + 1 := by
        calc Fintype.card H'.ConnectedComponent
            = (Finset.univ : Finset H'.ConnectedComponent).card := rfl
          _ ≤ (insert (H'.connectedComponentMk b)
                ((Finset.univ : Finset H.ConnectedComponent).image f)).card := Finset.card_le_card hsub
          _ ≤ ((Finset.univ : Finset H.ConnectedComponent).image f).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ : Finset H.ConnectedComponent).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
          _ = Fintype.card H.ConnectedComponent + 1 := rfl
      omega
    omega

private lemma rank5_odd_cyc_bip_6_mem {T : Finset (Sym2 (Fin 6))} (hTsub : T ⊆ allEdges 6)
    (hB : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite)
    (hOddT : Odd T.card)
    (hNA : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic)
    (hr5 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5) :
    T ∈ fam2_6 ∪ fam3_6 := by
    set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))
    -- Cyclic and rank 5 ⇒ `|T| ≥ 6`, odd ⇒ `|T| ≥ 7`!
    have hT_ge7 : 7 ≤ T.card := by
      obtain ⟨w, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hNA
      have hlen3 := hc.three_le_length
      have hadj0 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (i := 0) (by omega)
      have he0_mem : s(c.getVert 0, c.getVert 1) ∈ G.edgeSet := hadj0
      let G' := G.deleteEdges {s(c.getVert 0, c.getVert 1)}
      obtain ⟨p1, B, hp1_len, hB_len, hB_get⟩ := exists_split_walk c 1 (by omega)
      have hB_in_G' : ∀ e ∈ B.edges, e ∈ G'.edgeSet := by
        intro e he
        have heG : e ∈ G.edgeSet := B.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_deleteEdges]
        refine ⟨heG, ?_⟩
        intro heq; rw [Set.mem_singleton_iff] at heq
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp he
        have hj' : j < B.length := by rwa [SimpleGraph.Walk.length_edges] at hj
        have hBj : B.edges[j]'hj = s(B.getVert j, B.getVert (j + 1)) := walk_edges_getElem B j hj
        have hcj : c.edges[1 + j]'(by rw [SimpleGraph.Walk.length_edges]; omega)
            = s(c.getVert (1 + j), c.getVert (1 + j + 1)) :=
          walk_edges_getElem c (1 + j) (by rw [SimpleGraph.Walk.length_edges]; omega)
        have hc0 : c.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega)
            = s(c.getVert 0, c.getVert 1) :=
          walk_edges_getElem c 0 (by rw [SimpleGraph.Walk.length_edges]; omega)
        have hEq_edge : c.edges[1 + j]'(by rw [SimpleGraph.Walk.length_edges]; omega)
            = c.edges[0]'(by rw [SimpleGraph.Walk.length_edges]; omega) := by
          rw [hcj, hc0, Nat.add_assoc 1 j 1, ← hB_get j, ← hB_get (j + 1), ← hBj, hje, heq]
        have hidx : (⟨1 + j, by rw [SimpleGraph.Walk.length_edges]; omega⟩ : Fin c.edges.length)
            = ⟨0, by rw [SimpleGraph.Walk.length_edges]; omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hc.edges_nodup) hEq_edge
        have hval := congrArg Fin.val hidx
        simp at hval
      have hreach01 : G'.Reachable (c.getVert 1) (c.getVert 0) := by
        rw [c.getVert_zero]
        exact ⟨B.transfer G' hB_in_G'⟩
      have hreach_eq : G'.Reachable = G.Reachable := by
        funext x y; apply propext; constructor
        · intro h; exact h.mono (SimpleGraph.deleteEdges_le _)
        · intro ⟨pw⟩
          induction pw with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u v z huv _ ihw =>
            have hstep : G'.Reachable u v := by
              by_cases heq : s(u, v) = s(c.getVert 0, c.getVert 1)
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hreach01.symm
                · exact hreach01
              · exact SimpleGraph.Adj.reachable (by
                  rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, by simpa using heq⟩)
            exact hstep.trans ihw
      have hrank' : graphRank G' = 5 := by
        rw [graphRank_eq_of_reachable_eq hreach_eq, hr5]
      have hcard' : G'.edgeSet.ncard = T.card - 1 := by
        rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_diff_singleton_of_mem he0_mem,
          edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]
      have hle := graphRank_le_ncard_edgeSet_6 (T.card - 1) G' hcard'
      rw [hrank'] at hle
      obtain ⟨r, hr⟩ := hOddT; omega
    obtain ⟨col⟩ := hB
    let P0 := Finset.univ.filter (fun x : Fin 6 => col x = 0)
    let P1 := Finset.univ.filter (fun x : Fin 6 => col x = 1)
    have hdisj : Disjoint P0 P1 := Finset.disjoint_left.mpr (fun x h0 h1 =>
      absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide))
    have hsum6 : P0.card + P1.card = 6 := by
      have hu : P0 ∪ P1 = Finset.univ := by
        ext x; simp only [Finset.mem_union, P0, P1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have h01 : (col x).val = 0 ∨ (col x).val = 1 := by omega
        rcases h01 with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
    let S := if P0.card ≤ P1.card then P0 else P1
    have hS_le3 : S.card ≤ 3 := by dsimp [S]; split_ifs <;> omega
    have hT_cross : T ⊆ cross6 S := by
      intro e he
      have hne := edge_ne_of_mem_allEdges_6 (hTsub he)
      have hadj : G.Adj e.out.1 e.out.2 := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [sym2_out_eq e]; exact he, hne⟩
      have hcne := col.valid hadj
      refine Finset.mem_filter.mpr ⟨hTsub he, ?_⟩
      dsimp [S]; split_ifs
      · by_cases h1 : col e.out.1 = 0
        · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, fun h => hcne (h1.trans (Finset.mem_filter.mp h).2.symm)⟩
        · right; refine ⟨fun h => h1 (Finset.mem_filter.mp h).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have : ∀ a b : Fin 2, a ≠ b → a ≠ 0 → b = 0 := by decide
          exact this _ _ hcne h1
      · by_cases h1 : col e.out.1 = 1
        · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, fun h => hcne (h1.trans (Finset.mem_filter.mp h).2.symm)⟩
        · right; refine ⟨fun h => h1 (Finset.mem_filter.mp h).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have : ∀ a b : Fin 2, a ≠ b → a ≠ 1 → b = 1 := by decide
          exact this _ _ hcne h1
    have hS_ge2 : 2 ≤ S.card := by
      have hle := (Finset.card_le_card hT_cross).trans (card_cross6 S).le
      have : S.card ≤ 3 := hS_le3
      by_contra hlt2
      have h01 : S.card = 0 ∨ S.card = 1 := by omega
      rcases h01 with h0 | h0 <;> rw [h0] at hle <;> omega
    have h23 : S.card = 2 ∨ S.card = 3 := by omega
    rcases h23 with h2 | h3
    · refine Finset.mem_union_left _ ?_
      unfold fam2_6
      exact Finset.mem_biUnion.mpr ⟨S,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_cross, hT_ge7, hOddT⟩⟩
    · let S0 := if (0 : Fin 6) ∈ S then S else Finset.univ \ S
      have h0S0 : (0 : Fin 6) ∈ S0 := by
        dsimp [S0]; split_ifs with h0
        · exact h0
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
      have hS0_card : S0.card = 3 := by
        dsimp [S0]; split_ifs
        · exact h3
        · have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
          rw [Finset.card_univ, Fintype.card_fin, h3] at hsd; omega
      have hcross_eq : cross6 S0 = cross6 S := by
        dsimp [S0]; split_ifs
        · rfl
        · ext e; simp only [cross6, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
          tauto
      refine Finset.mem_union_right _ ?_
      unfold fam3_6
      refine Finset.mem_biUnion.mpr ⟨S0.erase 0,
        Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
          by rw [Finset.card_erase_of_mem h0S0, hS0_card]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hT_ge7, hOddT⟩⟩
      rw [Finset.insert_erase h0S0, hcross_eq]; exact hT_cross

private lemma card_rank5_odd_cyc_bip_6_le :
    (((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5))).card ≤ 505 := by
  have hsub : ((allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5)) ⊆ fam2_6 ∪ fam3_6 := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    exact rank5_odd_cyc_bip_6_mem (Finset.mem_powerset.mp hT'.1) hT'.2.1 hT'.2.2.1 hT'.2.2.2.1 hT'.2.2.2.2
  have hc2 : fam2_6.card ≤ 135 := by
    unfold fam2_6
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2,
            ((cross6 S).powerset.filter (fun T => 7 ≤ T.card ∧ Odd T.card)).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 2, 9 := by
          apply Finset.sum_le_sum; intro S hS
          have hc8 : (cross6 S).card = 8 := by rw [card_cross6, (Finset.mem_powersetCard.mp hS).2]
          have hsub' : (cross6 S).powerset.filter (fun T => 7 ≤ T.card ∧ Odd T.card)
              ⊆ (cross6 S).powersetCard 7 ∪ (cross6 S).powersetCard 8 := by
            intro T hT
            have h1 := Finset.mem_filter.mp hT
            have hle8 : T.card ≤ 8 := (Finset.card_le_card (Finset.mem_powerset.mp h1.1)).trans hc8.le
            have : T.card = 7 ∨ T.card = 8 := by omega
            rcases this with h | h
            · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp h1.1, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp h1.1, h⟩)
          calc _ ≤ ((cross6 S).powersetCard 7).card + ((cross6 S).powersetCard 8).card :=
                (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
            _ = Nat.choose 8 7 + Nat.choose 8 8 := by simp only [Finset.card_powersetCard, hc8]
            _ = 9 := by norm_num [Nat.choose]
      _ = 135 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          norm_num [Nat.choose]
  have hc3 : fam3_6.card ≤ 370 := by
    unfold fam3_6
    calc _ ≤ ∑ S' ∈ (Finset.univ.erase (0 : Fin 6)).powersetCard 2,
            ((cross6 (insert (0 : Fin 6) S')).powerset.filter (fun T => 7 ≤ T.card ∧ Odd T.card)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S' ∈ (Finset.univ.erase (0 : Fin 6)).powersetCard 2, 37 := by
          apply Finset.sum_le_sum; intro S' hS'
          have hP := Finset.mem_powersetCard.mp hS'
          have h0n : (0 : Fin 6) ∉ S' := fun h => (Finset.mem_erase.mp (hP.1 h)).1 rfl
          have hS3 : (insert (0 : Fin 6) S').card = 3 := by
            rw [Finset.card_insert_of_notMem h0n, hP.2]
          have hc9 : (cross6 (insert (0 : Fin 6) S')).card = 9 := by rw [card_cross6, hS3]
          have hsub' : (cross6 (insert (0 : Fin 6) S')).powerset.filter (fun T => 7 ≤ T.card ∧ Odd T.card)
              ⊆ (cross6 (insert (0 : Fin 6) S')).powersetCard 7 ∪ (cross6 (insert (0 : Fin 6) S')).powersetCard 9 := by
            intro T hT
            have h1 := Finset.mem_filter.mp hT
            have hle9 : T.card ≤ 9 := (Finset.card_le_card (Finset.mem_powerset.mp h1.1)).trans hc9.le
            have : T.card = 7 ∨ T.card = 9 := by obtain ⟨r, hr⟩ := h1.2.2; omega
            rcases this with h | h
            · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp h1.1, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp h1.1, h⟩)
          calc _ ≤ ((cross6 (insert (0 : Fin 6) S')).powersetCard 7).card
                    + ((cross6 (insert (0 : Fin 6) S')).powersetCard 9).card :=
                (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
            _ = Nat.choose 9 7 + Nat.choose 9 9 := by simp only [Finset.card_powersetCard, hc9]
            _ = 37 := by norm_num [Nat.choose]
      _ = 370 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          norm_num [Nat.choose]
  calc _ ≤ (fam2_6 ∪ fam3_6).card := Finset.card_le_card hsub
    _ ≤ fam2_6.card + fam3_6.card := Finset.card_union_le _ _
    _ ≤ 135 + 370 := Nat.add_le_add hc2 hc3
    _ = 505 := by norm_num

/-! ### Section 3: Closure bound and `Jk 6 M` upper bound -/

private lemma four_le_graphRank_of_containsTriangle_ne_three_6
    {T : Finset (Sym2 (Fin 6))} (hTsub : T ⊆ allEdges 6) (hEvenT : Even T.card)
    (htri : ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))))
    (hne3 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ≠ 3) :
    4 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))
  obtain ⟨S, hScard, hSclique⟩ := htri
  have htri_sub : triangleEdgeSet S ⊆ T := fun e he => by
    rw [triangleEdgeSet, Finset.mem_image] at he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he; rw [Finset.mem_offDiag] at hxy
    exact mem_of_fromEdgeSet_adj
      (hSclique (by simp [cliqueOn_adj, hxy.1, hxy.2.1, hxy.2.2]))
  have hT_ge4 : 4 ≤ T.card := by
    have := (triangleEdgeSet_card hScard).symm.trans_le (Finset.card_le_card htri_sub)
    obtain ⟨r, hr⟩ := hEvenT; omega
  by_contra hlt4
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsum := graphRank_eq_sum_component_sizes G
  have hsum2 : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) ≤ 2 := by omega
  have hcle3 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 3 := by
    intro c; have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
      (by intro _ _; exact Nat.zero_le _) (Finset.mem_univ c); omega
  have hmax : ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 ≤ 3 := by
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
      have hz : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
          Nat.choose d.supp.ncard 2 = 0 := by
        apply Finset.sum_eq_zero; intro d hd
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest0 d hd
        have := d.nonempty_supp.ncard_pos
        have : d.supp.ncard = 1 := by omega
        rw [this]; norm_num [Nat.choose]
      rw [hz]; norm_num [Nat.choose]
    · push Not at hex3
      have hle2 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 2 := fun c => by
        have := hcle3 c; have := hex3 c; omega
      have hch : ∀ m : ℕ, 1 ≤ m → m ≤ 2 → Nat.choose m 2 ≤ m - 1 := fun m h1 h2 => by
        rcases m with _ | _ | _ | m <;> (try omega) <;> norm_num [Nat.choose]
      exact (Finset.sum_le_sum (fun c _ => hch _ c.nonempty_supp.ncard_pos (hle2 c))).trans (by omega)
  have := (card_le_sum_choose_components_6 hTsub).trans hmax; omega

private noncomputable def NB_6 : Finset (Finset (Sym2 (Fin 6))) :=
  (allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
    ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Even T.card)

private noncomputable def NB3_6 : Finset (Finset (Sym2 (Fin 6))) :=
  NB_6.filter (fun T : Finset (Sym2 (Fin 6)) =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3)

private noncomputable def NBtri_6 : Finset (Finset (Sym2 (Fin 6))) :=
  NB_6.filter (fun T : Finset (Sym2 (Fin 6)) =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ≠ 3 ∧
    ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))))

private noncomputable def NBtf_6 : Finset (Finset (Sym2 (Fin 6))) :=
  NB_6.filter (fun T : Finset (Sym2 (Fin 6)) =>
    ¬ ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))))

private lemma nonBipEvenSum_k6_le {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations 6 γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hM : ∀ (i j v : Fin 6), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    nonBipEvenSum μ R
      ≤ (255 * M + 32768 * M ^ 2 + 720 * M ^ 3) * tau μ R + (2880 * M ^ 2) * omega μ R := by
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have hcov : nonBipEvenSum μ R
      ≤ (∑ T ∈ NB3_6, eventProb μ (BadAll R T))
        + (∑ T ∈ NBtri_6, eventProb μ (BadAll R T))
        + (∑ T ∈ NBtf_6, eventProb μ (BadAll R T)) := by
    unfold nonBipEvenSum
    rw [← Finset.sum_filter]
    have hsub_u : NB_6 ⊆ NB3_6 ∪ NBtri_6 ∪ NBtf_6 := by
      intro T hT
      by_cases htri : ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
      · by_cases h3 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h3⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h3, htri⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, htri⟩)
    calc ∑ T ∈ NB_6, pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
        = ∑ T ∈ NB_6, eventProb μ (BadAll R T) :=
          Finset.sum_congr rfl (fun T hT => (eventProb_BadAll_eq_pGraph
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)).symm)
      _ ≤ ∑ T ∈ NB3_6 ∪ NBtri_6 ∪ NBtf_6, eventProb μ (BadAll R T) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => eventProb_nonneg hμ.1 _)
      _ ≤ (∑ T ∈ NB3_6 ∪ NBtri_6, eventProb μ (BadAll R T)) + ∑ T ∈ NBtf_6, eventProb μ (BadAll R T) :=
          sum_union_le_of_nonneg (fun _ _ => eventProb_nonneg hμ.1 _)
      _ ≤ (∑ T ∈ NB3_6, eventProb μ (BadAll R T)) + (∑ T ∈ NBtri_6, eventProb μ (BadAll R T))
            + ∑ T ∈ NBtf_6, eventProb μ (BadAll R T) :=
          add_le_add (sum_union_le_of_nonneg (fun _ _ => eventProb_nonneg hμ.1 _)) le_rfl
  have h1 : ∑ T ∈ NB3_6, eventProb μ (BadAll R T) ≤ 255 * M * tau μ R := by
    have hpt : ∀ T ∈ NB3_6, eventProb μ (BadAll R T) ≤ M * tau μ R := by
      intro T hT
      have hNBm := (Finset.mem_filter.mp hT).1
      have hr3 := (Finset.mem_filter.mp hT).2
      have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hNBm).1
      obtain ⟨_, c, hc, hodd⟩ := exists_odd_cycle_of_not_bipartite (Finset.mem_filter.mp hNBm).2.1
      have hle4 : c.length ≤ 4 := by have := length_sub_one_le_graphRank_of_isCycle hc; omega
      have hc3 : c.length = 3 := by have := hc.three_le_length; obtain ⟨r, hr⟩ := hodd; omega
      have htri := containsTriangle_of_len_three c hc3
      rw [eventProb_BadAll_eq_pGraph hTsub]
      have := odd_reduction_of_containsTriangle hμ hM0 hM htri
      rw [hr3] at this; simpa using this
    have hc : NB3_6.card ≤ 255 :=
      (Finset.card_le_card (fun T hT => by
        have a := Finset.mem_filter.mp hT; have b := Finset.mem_filter.mp a.1
        exact Finset.mem_filter.mpr ⟨b.1, b.2.1, b.2.2, a.2⟩)).trans card_rank3_even_nonbip_6_le
    calc _ ≤ ∑ _T ∈ NB3_6, (M * tau μ R) := Finset.sum_le_sum hpt
      _ = (NB3_6.card : ℝ) * (M * tau μ R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 255 * (M * tau μ R) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hM0 htau0)
      _ = 255 * M * tau μ R := by ring
  have h2 : ∑ T ∈ NBtri_6, eventProb μ (BadAll R T) ≤ 32768 * M ^ 2 * tau μ R := by
    have hpt : ∀ T ∈ NBtri_6, eventProb μ (BadAll R T) ≤ M ^ 2 * tau μ R := by
      intro T hT
      have hNBm := (Finset.mem_filter.mp hT).1
      have hne3 := (Finset.mem_filter.mp hT).2.1
      have htri := (Finset.mem_filter.mp hT).2.2
      have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hNBm).1
      have hEvenT := (Finset.mem_filter.mp hNBm).2.2
      have hr_ge4 := four_le_graphRank_of_containsTriangle_ne_three_6 hTsub hEvenT htri hne3
      rw [eventProb_BadAll_eq_pGraph hTsub]
      have hbd := odd_reduction_of_containsTriangle hμ hM0 hM htri
      have hpow : M ^ (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) + 1 - 3) ≤ M ^ 2 :=
        pow_le_pow_of_le_one hM0 hM1 (by omega)
      exact hbd.trans (mul_le_mul_of_nonneg_right hpow htau0)
    have hc : NBtri_6.card ≤ 32768 :=
      (Finset.card_le_card (fun T hT => (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1)).trans
        card_powerset_allEdges_6.le
    calc _ ≤ ∑ _T ∈ NBtri_6, (M ^ 2 * tau μ R) := Finset.sum_le_sum hpt
      _ = (NBtri_6.card : ℝ) * (M ^ 2 * tau μ R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 32768 * (M ^ 2 * tau μ R) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg (sq_nonneg M) htau0)
      _ = 32768 * M ^ 2 * tau μ R := by ring
  have h3 : ∑ T ∈ NBtf_6, eventProb μ (BadAll R T)
      ≤ 720 * M ^ 3 * tau μ R + 2880 * M ^ 2 * omega μ R := by
    have hpt : ∀ T ∈ NBtf_6, eventProb μ (BadAll R T) ≤ M ^ 3 * tau μ R + 4 * M ^ 2 * omega μ R := by
      intro T hT
      have hNBm := (Finset.mem_filter.mp hT).1
      have hntri := (Finset.mem_filter.mp hT).2
      have hTpow := (Finset.mem_filter.mp hNBm).1
      have hTsub := Finset.mem_powerset.mp hTpow
      have hNB_G := (Finset.mem_filter.mp hNBm).2.1
      have hEvenT := (Finset.mem_filter.mp hNBm).2.2
      have hr5 := rank5_and_card_trifree_even_nonbip_6.1 T hTpow hNB_G hntri hEvenT
      rw [eventProb_BadAll_eq_pGraph hTsub]
      have hbd := odd_reduction_triangleFree hμ hM0 hM hNB_G hntri
      rw [hr5] at hbd; simpa [mul_assoc, mul_left_comm, mul_comm] using hbd
    have hc : NBtf_6.card ≤ 720 :=
      (Finset.card_le_card (fun T hT => by
        have a := Finset.mem_filter.mp hT; have b := Finset.mem_filter.mp a.1
        exact Finset.mem_filter.mpr ⟨b.1, b.2.1, a.2, b.2.2⟩)).trans
        rank5_and_card_trifree_even_nonbip_6.2
    calc _ ≤ ∑ _T ∈ NBtf_6, (M ^ 3 * tau μ R + 4 * M ^ 2 * omega μ R) := Finset.sum_le_sum hpt
      _ = (NBtf_6.card : ℝ) * (M ^ 3 * tau μ R + 4 * M ^ 2 * omega μ R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 720 * (M ^ 3 * tau μ R + 4 * M ^ 2 * omega μ R) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = 720 * M ^ 3 * tau μ R + 2880 * M ^ 2 * omega μ R := by ring
  linarith

private noncomputable def OB_6 : Finset (Finset (Sym2 (Fin 6))) :=
  (allEdges 6).powerset.filter (fun T : Finset (Sym2 (Fin 6)) =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsBipartite ∧ Odd T.card ∧
    ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic)

private noncomputable def OB4_6 : Finset (Finset (Sym2 (Fin 6))) :=
  OB_6.filter (fun T : Finset (Sym2 (Fin 6)) =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4)

private noncomputable def OB5_6 : Finset (Finset (Sym2 (Fin 6))) :=
  OB_6.filter (fun T : Finset (Sym2 (Fin 6)) =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5)

private lemma bipDefectOddSum_k6_le {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations 6 γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 6), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    bipDefectOddSum μ R ≤ (1620 * M + 2020 * M ^ 2) * omega μ R := by
  have hsum_eq : bipDefectOddSum μ R = ∑ T ∈ OB_6,
      (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))) := by
    unfold bipDefectOddSum OB_6; rw [← Finset.sum_filter]; symm
    apply Finset.sum_subset
    · intro T hT; have h := Finset.mem_filter.mp hT; exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1⟩
    · intro T hT hnot
      have h := Finset.mem_filter.mp hT
      have hA : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).IsAcyclic := by
        by_contra hna; exact hnot (Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2, hna⟩)
      rw [pbar_of_acyclic R hA]; ring
  have hpart : OB_6 ⊆ OB4_6 ∪ OB5_6 := by
    intro T hT
    have h := Finset.mem_filter.mp hT
    have hOddG : Odd (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))).edgeSet.ncard := by
      rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges (Finset.mem_powerset.mp h.1)]; exact h.2.2.1
    have h4 := four_le_graphRank_of_isBipartite_of_odd_card_of_not_isAcyclic h.2.1 hOddG h.2.2.2
    have h5 : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) ≤ 5 := by
      have := graphRank_le_pred_card (k := 6) (by omega)
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))); omega
    have : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 4 ∨
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))) = 5 := by omega
    rcases this with r4 | r5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, r4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, r5⟩)
  rw [hsum_eq]
  have hsplit : ∑ T ∈ OB_6, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))))
      ≤ (∑ T ∈ OB4_6, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
          - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))))
        + ∑ T ∈ OB5_6, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
          - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => pbar_sub_pGraph_nonneg hμ.1 R _)).trans
      (sum_union_le_of_nonneg (fun _ _ => pbar_sub_pGraph_nonneg hμ.1 R _))
  have h4 : ∑ T ∈ OB4_6, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))))
      ≤ 1620 * M * omega μ R := by
    have hpt : ∀ T ∈ OB4_6,
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
          - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
        ≤ 4 * M * omega μ R := by
      intro T hT
      have hOBm := (Finset.mem_filter.mp hT).1
      have hr4 := (Finset.mem_filter.mp hT).2
      have hbc := (bip_completion hμ (Finset.mem_filter.mp hOBm).2.1 hM0 hM).2
      rw [hr4] at hbc; simpa [mul_assoc, mul_left_comm, mul_comm] using hbc
    have hc : OB4_6.card ≤ 405 :=
      (Finset.card_le_card (fun T hT => by
        have a := Finset.mem_filter.mp hT; have b := Finset.mem_filter.mp a.1
        exact Finset.mem_filter.mpr ⟨b.1, b.2.1, b.2.2.1, b.2.2.2, a.2⟩)).trans
        card_rank4_odd_cyc_bip_6_le
    calc _ ≤ ∑ _T ∈ OB4_6, (4 * M * omega μ R) := Finset.sum_le_sum hpt
      _ = (OB4_6.card : ℝ) * (4 * M * omega μ R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 405 * (4 * M * omega μ R) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg (by positivity) (omega_nonneg hμ.1 R))
      _ = 1620 * M * omega μ R := by ring
  have h5 : ∑ T ∈ OB5_6, (pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
        - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6)))))
      ≤ 2020 * M ^ 2 * omega μ R := by
    have hpt : ∀ T ∈ OB5_6,
        pbar μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
          - pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 6))))
        ≤ 4 * M ^ 2 * omega μ R := by
      intro T hT
      have hOBm := (Finset.mem_filter.mp hT).1
      have hr5 := (Finset.mem_filter.mp hT).2
      have hbc := (bip_completion hμ (Finset.mem_filter.mp hOBm).2.1 hM0 hM).2
      rw [hr5] at hbc; simpa [mul_assoc, mul_left_comm, mul_comm] using hbc
    have hc : OB5_6.card ≤ 505 :=
      (Finset.card_le_card (fun T hT => by
        have a := Finset.mem_filter.mp hT; have b := Finset.mem_filter.mp a.1
        exact Finset.mem_filter.mpr ⟨b.1, b.2.1, b.2.2.1, b.2.2.2, a.2⟩)).trans
        card_rank5_odd_cyc_bip_6_le
    calc _ ≤ ∑ _T ∈ OB5_6, (4 * M ^ 2 * omega μ R) := Finset.sum_le_sum hpt
      _ = (OB5_6.card : ℝ) * (4 * M ^ 2 * omega μ R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 505 * (4 * M ^ 2 * omega μ R) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg (by positivity) (omega_nonneg hμ.1 R))
      _ = 2020 * M ^ 2 * omega μ R := by ring
  linarith

theorem closure_k6 {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations 6 γ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM_le : M ≤ 3 / 5000)
    (hM : ∀ (i j v : Fin 6), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    eventProb μ (GoodWord R) ≤ forestFunctional μ R := by
  have hM1 : M ≤ 1 := by linarith
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have hnb := nonBipEvenSum_k6_le hμ hM0 hM1 hM
  have hodd := bipDefectOddSum_k6_le hμ hM0 hM
  have hdec := closure_decomposition μ R
  have hnb_s := nonBipSum_le_evenPart_sub_tau hμ R
  have hbd_eq := bipDefectSum_eq_even_sub_odd μ R
  have hfour := omega_le_bipDefectEvenSum hμ R
  have hc_tau : 255 * M + 32768 * M ^ 2 + 720 * M ^ 3 ≤ 1 := by
    have hsq : M ^ 2 ≤ (3 / 5000 : ℝ) ^ 2 := by nlinarith only [hM0, hM_le]
    have hcu : M ^ 3 ≤ (3 / 5000 : ℝ) ^ 3 := by nlinarith only [hM0, hM_le, hsq]
    linarith
  have hc_om : 1620 * M + 4900 * M ^ 2 ≤ 1 := by
    have hsq : M ^ 2 ≤ (3 / 5000 : ℝ) ^ 2 := by nlinarith only [hM0, hM_le]
    linarith
  have ht0 := mul_le_mul_of_nonneg_right hc_tau htau0
  have ho0 := mul_le_mul_of_nonneg_right hc_om homega0
  linarith

lemma Jk_6_le {M : ℝ} (hM0 : 0 ≤ M) :
    Jk 6 M ≤ 7 + (65536 / 5 : ℝ) * M + (851968 / 15 : ℝ) * M ^ 2
      + (655360 / 3 : ℝ) * M ^ 3 := by
  have hA6 : (Acoef 6 : ℝ) = 15 := by norm_num [Acoef]
  have hNk6 : Nk 6 = 32768 := by norm_num [Nk, Acoef]
  have hn2 : (nkr 6 2 : ℝ) = 105 := by
    rw [card_bipartiteGraphs_two 6]; norm_num [Acoef, Nat.choose]
  have hn3 : (nkr 6 3 : ℝ) ≤ 32768 := by have := nkr_le_Nk 6 3; rwa [hNk6] at this
  have hn4 : (nkr 6 4 : ℝ) ≤ 32768 := by have := nkr_le_Nk 6 4; rwa [hNk6] at this
  have hn5 : (nkr 6 5 : ℝ) ≤ 32768 := by have := nkr_le_Nk 6 5; rwa [hNk6] at this
  have hcr2 : cr 2 = 1 / 2 := by unfold cr; norm_num
  have hcr3 : cr 3 = 2 := by unfold cr; norm_num
  have hcr4 : cr 4 = 13 / 2 := by unfold cr; norm_num
  have hcr5 : cr 5 = 20 := by unfold cr; norm_num
  unfold Jk
  rw [hA6, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub, pow_zero, pow_one, mul_one,
    Nat.cast_ofNat, hn2, hcr2, hcr3, hcr4, hcr5, zero_add]
  nlinarith only [hM0, sq_nonneg M, pow_nonneg hM0 3, hn3, hn4, hn5]

end K6Helpers

/-! ### Section 4: Main theorem for `k = 6`, `q ≥ 150000` -/

theorem admissible_palette_density_le_Bk_6 {q : ℕ} (hq : 150000 ≤ q)
    {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (F : SimpleGraph β) (hcol : F.Colorable (q + 1))
    {c : ℕ} (hc : 1 ≤ c) (P : Palette 6 (Fin c))
    (hP : Admissible P (suspension F 6)) :
    P.density ≤ Bk 6 q := by
  by_contra hlt_not
  push_neg at hlt_not
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq150k : (150000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hh150k : h ≤ 1 / 150000 := by
    dsimp [h]
    rw [inv_le_comm₀ hqR (by norm_num : (0 : ℝ) < 1 / 150000)]
    norm_num; linarith
  have hh1 : h ≤ 1 := by linarith
  have hLk6 : Lk 6 = 90 := by norm_num [Lk, Acoef]
  have hck6 : ck 6 = 88 := by norm_num [ck]
  have hLq : Lk 6 ≤ (q : ℝ) := by rw [hLk6]; linarith
  obtain ⟨μ, M, hμ, _, _, _, hM0, hMle, _, hhM, hfcond, ht, hv, hBk_lt_d⟩ :=
    admissible_palette_setup (k := 6) (q := q) (by omega) hqpos F hcol hc P hP hlt_not
      (one_sub_Bk_6_le (by omega)) hLq
  haveI : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  let R : PairRelations 6 (Fin c) := projectionRelations P
  have hM90 : M ≤ 90 * h := by rwa [hLk6] at hMle
  have hM_le : M ≤ 3 / 5000 := by linarith
  have hV88 : totalVe μ R h ≤ 88 * M * totalDelta μ R h := by rwa [hck6] at hv
  have hcl := K6Helpers.closure_k6 hμ hM0 hM_le hfcond
  have hmain := hmain_of_polynomial (k := 6) (μ := μ) (by omega) R h hh0 (fun x hx => bk_eq_bipPolynomial_of_pos hx)
  have herr := herror_bound (k := 6) (μ := μ) (by omega) R M h
  have hfexp := functional_expansion_of_sum_identities hμ R hM0 hh0.le hh1 hhM hfcond hmain herr
  have hff_le : forestFunctional μ R ≤ bk 6 h + bkPrime 6 h / 15 * totalDelta μ R h
      + Jk 6 M * totalVe μ R h := by
    have hA6 : (Acoef 6 : ℝ) = 15 := by norm_num [Acoef]
    rw [hA6] at hfexp
    linarith [(abs_le.mp hfexp).2]
  have hV_nn : 0 ≤ totalVe μ R h := Finset.sum_nonneg (fun e _ => edgeVe_nonneg hμ R h e)
  have hJk := K6Helpers.Jk_6_le hM0
  have hJk_bd : Jk 6 M ≤ 15 := by
    have hsq : M ^ 2 ≤ (3 / 5000 : ℝ) ^ 2 := by nlinarith only [hM0, hM_le]
    have hcu : M ^ 3 ≤ (3 / 5000 : ℝ) ^ 3 := by nlinarith only [hM0, hM_le, hsq]
    linarith
  have hV_bd : Jk 6 M * totalVe μ R h ≤ (15 * 88 * (3 / 5000 : ℝ)) * totalDelta μ R h := by
    calc Jk 6 M * totalVe μ R h
        ≤ 15 * totalVe μ R h := mul_le_mul_of_nonneg_right hJk_bd hV_nn
      _ ≤ 15 * (88 * M * totalDelta μ R h) := mul_le_mul_of_nonneg_left hV88 (by norm_num)
      _ ≤ 15 * (88 * (3 / 5000 : ℝ) * totalDelta μ R h) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (by linarith) ht
      _ = (15 * 88 * (3 / 5000 : ℝ)) * totalDelta μ R h := by ring
  have hbp : bkPrime 6 h / 15 ≤ -1 + 14 * h := by
    rw [bkPrime_six_eq h hh0]
    have h1 : 196 * h ^ 3 ≤ 78 * h ^ 2 := by nlinarith only [hh0, hh150k, sq_nonneg h]
    have h2 : 0 ≤ (541 / 3 : ℝ) * h ^ 4 := by positivity
    linarith
  have hgamma : bkPrime 6 h / 15 + (15 * 88 * (3 / 5000 : ℝ)) ≤ 0 := by linarith
  have hneg : (bkPrime 6 h / 15 + (15 * 88 * (3 / 5000 : ℝ))) * totalDelta μ R h ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hgamma ht
  have hBk6 : Bk 6 q = bk 6 h := rfl
  linarith

end UniformTuran
