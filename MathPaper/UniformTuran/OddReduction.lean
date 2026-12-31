import MathPaper.UniformTuran.OddReductionGraph

/-!
# Odd-cycle reduction

Iterating the shortest-odd-cycle closing step gives
`p(G) ≤ M^(r-2) τ + M^(r-3) ∑ remaining path defects`.
As in bip-completion, a `used` set of already-charged cycle-edge pairs keeps
the bookkeeping of the defect budget `4ω`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 2000000 in
lemma odd_reduction_aux [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    ∀ n, ∀ (G : SimpleGraph (Fin k)), ∀ (hNB : ¬ G.IsBipartite),
      oddGirth G hNB = n →
      ∀ (used : Finset (Σ C : SimpleGraph (Fin k), Sym2 (Fin k))),
        (∀ p ∈ used, p ∈ cycleEdgePairs k ∧ p.2 ∈ G.edgeSet) →
        pGraph μ R G ≤ M ^ (graphRank G + 1 - 3) * tau μ R
          + M ^ (graphRank G + 1 - 4) *
              ∑ p ∈ cycleEdgePairs k \ used, cyclePairDefect μ R p := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro G hNB hgirth used hused
      by_cases htri : ContainsTriangle G
      · obtain ⟨S, hS, hSclique⟩ := htri
        have hgeo : ∀ i j, i ∈ S → j ∈ S → i ≠ j → G.Adj i j := by
          intro i j hi hj hij
          exact hSclique (by simpa [cliqueOn_adj] using And.intro hij (And.intro hi hj))
        have hbound := pGraph_le_tau_of_contains_triangle (k := k) (γ := γ)
          hμ hS hgeo hM0 hM
        rw [hS] at hbound
        refine hbound.trans ?_
        have hnonneg : 0 ≤ M ^ (graphRank G + 1 - 4) *
            ∑ p ∈ cycleEdgePairs k \ used, cyclePairDefect μ R p := by
          apply mul_nonneg (pow_nonneg hM0 _)
          apply Finset.sum_nonneg
          intro p hp
          exact cycleEdgePairs_term_nonneg hμ.1 R (Finset.mem_sdiff.mp hp).1
        exact le_add_of_nonneg_right hnonneg
      · obtain ⟨v, w, hodd, hwlen⟩ := oddGirth_spec hNB
        have hmin : ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length := by
          intro u q hq
          rw [hwlen]
          exact oddGirth_le hNB hq
        have h4 : 4 ≤ w.length :=
          four_le_length_of_shortest_odd_closed_walk hodd hmin htri
        let e : Fin 4 ↪ Fin k := firstFourWalkEmbedding hodd hmin h4
        have hpathle : pathOn e ≤ G := firstFourWalkEmbedding_path_le hodd hmin h4
        have hchord : ¬ G.Adj (e 0) (e 3) := by
          change ¬ G.Adj (w.getVert 0) (w.getVert 3)
          exact shortest_odd_closed_walk_chord_not_adj hodd hmin h4
        let a : Fin k := e 0
        let b : Fin k := e 3
        have hab_ne : a ≠ b := by
          intro h
          exact (e.injective.ne (by decide : (0 : Fin 4) ≠ 3)) h
        let G' : SimpleGraph (Fin k) := G ⊔ SimpleGraph.edge a b
        have hNB' : ¬ G'.IsBipartite := by
          intro hB'
          apply hNB
          obtain ⟨c⟩ := hB'
          refine ⟨SimpleGraph.Coloring.mk c (by
            intro u v huv
            exact c.valid (by simp [G', SimpleGraph.sup_adj]; exact Or.inl huv))⟩
        have hRGab : G.Reachable a b := by
          have h0 : (pathOn e).Reachable a b :=
            pathOn_connected e a (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
              b (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩)
          obtain ⟨ww⟩ := h0
          exact ⟨ww.mapLe hpathle⟩
        have hreachEq : G'.Reachable = G.Reachable :=
          reachable_sup_edge_eq_of_reachable hRGab
        have hrank : graphRank G' = graphRank G :=
          graphRank_eq_of_reachable_eq hreachEq
        have hG'odd : ∃ q : G'.Walk v v, Odd q.length ∧ q.length = w.length - 2 := by
          have hadj' : G'.Adj v (w.getVert 3) := by
            have h0 : w.getVert 0 = v := w.getVert_zero
            have h1 : G'.Adj (w.getVert 0) (w.getVert 3) := by
              change G'.Adj a b
              simp [G', SimpleGraph.sup_adj, SimpleGraph.edge_adj, hab_ne]
            simpa [h0] using h1
          let q : G'.Walk v v := SimpleGraph.Walk.cons hadj' ((w.drop 3).mapLe le_sup_left)
          refine ⟨q, ?_, ?_⟩
          · have hmod : w.length % 2 = 1 := Nat.odd_iff.mp hodd
            have hqlen : q.length = w.length - 2 := by
              simp [q, SimpleGraph.Walk.drop_length, SimpleGraph.Walk.length_mapLe]
              omega
            rw [hqlen]
            exact Nat.odd_iff.mpr (by omega)
          · simp [q, SimpleGraph.Walk.drop_length, SimpleGraph.Walk.length_mapLe]
            omega
        obtain ⟨q, hqodd, hqlen⟩ := hG'odd
        have hlt : oddGirth G' hNB' < n := by
          have hle := oddGirth_le hNB' hqodd
          omega
        let p : Σ C : SimpleGraph (Fin k), Sym2 (Fin k) :=
          ⟨closePath e, s(a, b)⟩
        have hp_mem : p ∈ cycleEdgePairs k := closePath_pair_mem e
        have hp_edge : p.2 ∈ G'.edgeSet := by
          have hadj : G'.Adj a b := by
            simp [G', SimpleGraph.sup_adj, SimpleGraph.edge_adj, hab_ne]
          change s(a, b) ∈ G'.edgeSet
          simpa using hadj
        have hp_not_used : p ∉ used := by
          intro hpused
          have hmem := (hused p hpused).2
          have hadjG : G.Adj a b := by simpa [p] using hmem
          exact hchord hadjG
        have hused' : ∀ q ∈ insert p used, q ∈ cycleEdgePairs k ∧ q.2 ∈ G'.edgeSet := by
          intro q hq
          rw [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · exact ⟨hp_mem, hp_edge⟩
          · have qq := hused q hq
            exact ⟨qq.1, SimpleGraph.edgeSet_mono le_sup_left qq.2⟩
        let E : (Fin k → γ) → Prop := fun c =>
          ¬ (if a < b then BadEdge R a b c else BadEdge R b a c)
        have hEind : IndepOfSet (Finset.univ.image (e : Fin 4 → Fin k)) E := by
          intro c d hcd
          have hca : c a = d a := hcd a (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
          have hcb : c b = d b := hcd b (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩)
          simp only [E, BadEdge, hca, hcb]
        have hcore := path4_core_extension hμ e hpathle hM0 hM hEind
        rw [pathOn_image_card e] at hcore
        have hremEq : pGraph μ R G - pGraph μ R G'
            = eventProb μ (fun c => GraphEvent R G c ∧ E c) := by
          have hstep := eventProb_eq_add_graphEvent_sup_edge
            (μ := μ) (R := R) (G := G) (a := a) (b := b) hab_ne
          rw [hstep]
          unfold E
          ring
        have hpairEvent : eventProb μ (fun c => GraphEvent R (pathOn e) c ∧ E c)
            = cyclePairDefect μ R p := by
          have hstep := eventProb_eq_add_graphEvent_sup_edge
            (μ := μ) (R := R) (G := pathOn e) (a := a) (b := b) hab_ne
          unfold cyclePairDefect
          change eventProb μ (fun c => GraphEvent R (pathOn e) c ∧ E c)
            = pGraph μ R (p.1.deleteEdges ({p.2} : Set (Sym2 (Fin k)))) - pGraph μ R p.1
          have hp1 : p.1 = closePath e := rfl
          have hp2 : p.2 = s(a, b) := rfl
          rw [hp1, hp2, closePath_delete_eq_pathOn]
          change eventProb μ (fun c => GraphEvent R (pathOn e) c ∧ E c)
            = pGraph μ R (pathOn e) - pGraph μ R (pathOn e ⊔ SimpleGraph.edge a b)
          unfold E
          rw [hstep]
          rw [add_sub_cancel_left]
        have hstepBound : pGraph μ R G - pGraph μ R G'
            ≤ M ^ (graphRank G + 1 - 4) * cyclePairDefect μ R p := by
          rw [hremEq, ← hpairEvent]
          exact hcore
        have hrec := ih (oddGirth G' hNB') hlt G' hNB' rfl (insert p used) hused'
        rw [hrank] at hrec
        have hsum : cyclePairDefect μ R p
              + ∑ q ∈ cycleEdgePairs k \ insert p used, cyclePairDefect μ R q
            = ∑ q ∈ cycleEdgePairs k \ used, cyclePairDefect μ R q := by
          have hp_in : p ∈ cycleEdgePairs k \ used :=
            Finset.mem_sdiff.mpr ⟨hp_mem, hp_not_used⟩
          have herase : (cycleEdgePairs k \ used).erase p
              = cycleEdgePairs k \ insert p used := by
            ext q
            simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hqp, hqS, hqu⟩
              exact ⟨hqS, fun h => h.elim (fun h' => hqp h') (fun h' => hqu h')⟩
            · rintro ⟨hqS, hnot⟩
              exact ⟨fun h => hnot (Or.inl h), hqS,
                fun h => hnot (Or.inr h)⟩
          rw [← herase, Finset.add_sum_erase _ _ hp_in]
        calc
          pGraph μ R G
              = (pGraph μ R G - pGraph μ R G') + pGraph μ R G' := by ring
          _ ≤ M ^ (graphRank G + 1 - 4) * cyclePairDefect μ R p
                + (M ^ (graphRank G + 1 - 3) * tau μ R
                  + M ^ (graphRank G + 1 - 4) *
                      ∑ q ∈ cycleEdgePairs k \ insert p used, cyclePairDefect μ R q) := by
                exact add_le_add hstepBound hrec
          _ = M ^ (graphRank G + 1 - 3) * tau μ R
                + M ^ (graphRank G + 1 - 4) *
                    ∑ q ∈ cycleEdgePairs k \ used, cyclePairDefect μ R q := by
                have hmul := congrArg
                  (fun x => M ^ (graphRank G + 1 - 4) * x) hsum
                rw [mul_add] at hmul
                calc
                  M ^ (graphRank G + 1 - 4) * cyclePairDefect μ R p
                      + (M ^ (graphRank G + 1 - 3) * tau μ R
                        + M ^ (graphRank G + 1 - 4) *
                            ∑ q ∈ cycleEdgePairs k \ insert p used,
                              cyclePairDefect μ R q)
                      = M ^ (graphRank G + 1 - 3) * tau μ R
                          + (M ^ (graphRank G + 1 - 4) * cyclePairDefect μ R p
                            + M ^ (graphRank G + 1 - 4) *
                                ∑ q ∈ cycleEdgePairs k \ insert p used,
                                  cyclePairDefect μ R q) := by ring
                  _ = M ^ (graphRank G + 1 - 3) * tau μ R
                          + M ^ (graphRank G + 1 - 4) *
                              ∑ q ∈ cycleEdgePairs k \ used,
                                cyclePairDefect μ R q := by rw [hmul]

set_option maxHeartbeats 1000000 in
theorem odd_reduction_of_containsTriangle [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {G : SimpleGraph (Fin k)} (htri : ContainsTriangle G) :
    pGraph μ R G ≤ M ^ (graphRank G + 1 - 3) * tau μ R := by
  classical
  obtain ⟨S, hS, hSclique⟩ := htri
  have hgeo : ∀ i j, i ∈ S → j ∈ S → i ≠ j → G.Adj i j := by
    intro i j hi hj hij
    exact hSclique (by simpa [cliqueOn_adj] using And.intro hij (And.intro hi hj))
  have hbound := pGraph_le_tau_of_contains_triangle (k := k) (γ := γ)
    hμ hS hgeo hM0 hM
  rwa [hS] at hbound

set_option maxHeartbeats 1000000 in
/-- **Odd reduction**, triangle-free case. -/
theorem odd_reduction_triangleFree [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {G : SimpleGraph (Fin k)} (hNB : ¬ G.IsBipartite) (htri : ¬ ContainsTriangle G) :
    pGraph μ R G ≤ M ^ (graphRank G + 1 - 3) * tau μ R
      + M ^ (graphRank G + 1 - 4) * (4 * omega μ R) := by
  classical
  have h := odd_reduction_aux (k := k) (γ := γ) hμ hM0 hM
    (oddGirth G hNB) G hNB rfl ∅ (by simp)
  have hsum : (∑ p ∈ cycleEdgePairs k, cyclePairDefect μ R p) = 4 * omega μ R := by
    unfold cyclePairDefect
    rw [← four_mul_omega_eq_sum_cycleEdgePairs]
  simpa [Finset.sdiff_empty, hsum] using h

end UniformTuran
