import MathPaper.UniformTuran.EventProbTools

/-!
# Bipartite completion bound (probabilistic part)

Iterating the missing-edge step of `BipCompletionGraph` gives the bound
`p(G) - p(K) ≤ M^(r-3) * sum of remaining path defects` until the graph is
complete on every component.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def cyclePairDefect (μ : γ → ℝ) (R : PairRelations k γ)
    (p : Σ C : SimpleGraph (Fin k), Sym2 (Fin k)) : ℝ :=
  pGraph μ R (p.1.deleteEdges ({p.2} : Set (Sym2 (Fin k)))) - pGraph μ R p.1

/-- Completeness of a graph on each component with respect to a fixed
Boolean 2-colouring. -/
def ColorCompleteFunc (G : SimpleGraph (Fin k)) (col : Fin k → Bool) : Prop :=
  ∀ u v, G.Reachable u v → col u ≠ col v → G.Adj u v

set_option maxHeartbeats 2000000 in
lemma bip_completion_aux [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) (col : Fin k → Bool) :
    ∀ n, ∀ (G : SimpleGraph (Fin k)),
      (∀ u v, G.Adj u v → col u ≠ col v) → (missingPairs G col).card = n →
      ∀ (used : Finset (Σ C : SimpleGraph (Fin k), Sym2 (Fin k))),
        (∀ p ∈ used, p ∈ cycleEdgePairs k ∧ p.2 ∈ G.edgeSet) →
        ∃ K, G ≤ K ∧ G.Reachable = K.Reachable ∧
          (∀ u v, K.Adj u v → col u ≠ col v) ∧ ColorCompleteFunc K col ∧
          pGraph μ R G - pGraph μ R K
            ≤ M ^ (graphRank G + 1 - 4) *
                ∑ p ∈ cycleEdgePairs k \ used, cyclePairDefect μ R p := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro G hcolvalid hcard used hused
      by_cases hcomplete : ColorCompleteFunc G col
      · refine ⟨G, le_rfl, rfl, hcolvalid, hcomplete, ?_⟩
        rw [sub_self]
        apply mul_nonneg (pow_nonneg hM0 _)
        apply Finset.sum_nonneg
        intro p hp
        exact cycleEdgePairs_term_nonneg hμ.1 R (Finset.mem_sdiff.mp hp).1
      · have hnot : ∃ u v, G.Reachable u v ∧ col u ≠ col v ∧ ¬ G.Adj u v := by
          by_contra h
          apply hcomplete
          intro u v hR hc
          by_contra hn
          exact h ⟨u, v, hR, hc, hn⟩
        obtain ⟨u, v, hRuv, hcuv, hnonadj⟩ := hnot
        let cG : G.Coloring Bool := SimpleGraph.Coloring.mk col
          (by intro x y hxy; exact hcolvalid x y hxy)
        obtain ⟨e, hpathle, hchord, hcediff⟩ :=
          exists_closePath_of_not_complete cG hRuv hcuv hnonadj
        let a : Fin k := e 0
        let b : Fin k := e 3
        have hab_ne : a ≠ b := by
          intro hab
          exact hcediff (by simpa [a, b] using hab)
        let G' : SimpleGraph (Fin k) := G ⊔ SimpleGraph.edge a b
        have hRGab : G.Reachable a b := by
          have h0 : (pathOn e).Reachable (e 0) (e 3) :=
            pathOn_connected e (e 0) (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
              (e 3) (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩)
          obtain ⟨w⟩ := h0
          exact ⟨w.mapLe hpathle⟩
        have hcolG' : ∀ u v, G'.Adj u v → col u ≠ col v :=
          coloring_sup_edge_valid hcolvalid hcediff
        have hreachEq : G'.Reachable = G.Reachable :=
          reachable_sup_edge_eq_of_reachable hRGab
        have hcardlt : (missingPairs G' col).card < n := by
          rw [← hcard]
          exact missingPairs_sup_edge_card_lt hab_ne hRGab hcediff hchord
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
          have hadjG : G.Adj a b := by
            simpa [p] using hmem
          exact hchord hadjG
        have hused' : ∀ q ∈ insert p used, q ∈ cycleEdgePairs k ∧ q.2 ∈ G'.edgeSet := by
          intro q hq
          rw [Finset.mem_insert] at hq
          rcases hq with rfl | hq
          · exact ⟨hp_mem, hp_edge⟩
          · have qq := hused q hq
            exact ⟨qq.1, SimpleGraph.edgeSet_mono le_sup_left qq.2⟩
        -- the probability cost of adding the closing edge
        let E : (Fin k → γ) → Prop := fun c =>
          ¬ (if a < b then BadEdge R a b c else BadEdge R b a c)
        have hEind : IndepOfSet (Finset.univ.image (e : Fin 4 → Fin k)) E := by
          intro c d hcd
          have hca : c a = d a := hcd a (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
          have hcb : c b = d b := hcd b (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩)
          simp only [E, BadEdge, hca, hcb]
        have hpathG' : pathOn e ≤ G' := le_trans hpathle le_sup_left
        have hcore := path4_core_extension hμ e hpathle hM0 hM hEind
        rw [pathOn_image_card e] at hcore
        have hremEq : pGraph μ R G - pGraph μ R G'
            = eventProb μ (fun c => GraphEvent R G c ∧ E c) := by
          have hstep := eventProb_eq_add_graphEvent_sup_edge
            (μ := μ) (R := R) (G := G) (a := a) (b := b) hab_ne
          unfold E
          rw [hstep]
          change (pGraph μ R G' + eventProb μ (fun c => GraphEvent R G c ∧ E c))
              - pGraph μ R G' = eventProb μ (fun c => GraphEvent R G c ∧ E c)
          rw [add_sub_cancel_left]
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
        have hrank : graphRank G' = graphRank G :=
          graphRank_eq_of_reachable_eq hreachEq
        obtain ⟨K, hG'K, hKreach, hKcol, hKcomplete, hboundK⟩ :=
          ih (missingPairs G' col).card hcardlt G' hcolG' rfl
            (insert p used) hused'
        rw [hrank] at hboundK
        refine ⟨K, le_trans le_sup_left hG'K, hreachEq.symm.trans hKreach,
          hKcol, hKcomplete, ?_⟩
        have hpow : 0 ≤ M ^ (graphRank G + 1 - 4) := pow_nonneg hM0 _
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
          pGraph μ R G - pGraph μ R K
              = (pGraph μ R G - pGraph μ R G')
                  + (pGraph μ R G' - pGraph μ R K) := by ring
          _ ≤ M ^ (graphRank G + 1 - 4) * cyclePairDefect μ R p
                + M ^ (graphRank G + 1 - 4) *
                    ∑ q ∈ cycleEdgePairs k \ insert p used, cyclePairDefect μ R q := by
                gcongr
          _ = M ^ (graphRank G + 1 - 4) *
                ∑ q ∈ cycleEdgePairs k \ used, cyclePairDefect μ R q := by
                rw [← mul_add, hsum]

lemma IsSpanningForest.reachable_eq {T H : SimpleGraph (Fin k)}
    (hT : IsSpanningForest T H) : T.Reachable = H.Reachable := by
  obtain ⟨hTH, hTacyc, hmax⟩ := hT
  obtain ⟨F, hTF, hFH, hFacyc, hFreach⟩ :=
    H.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hTH hTacyc
  have hFT := hmax F hTF hFH hFacyc
  have hEq : F = T := le_antisymm hFT hTF
  rwa [hEq] at hFreach

lemma pbar_sub_le_of_forall {μ : γ → ℝ} {R : PairRelations k γ}
    {H : SimpleGraph (Fin k)} {B : ℝ}
    (hB : ∀ T ∈ spanningForests H, pGraph μ R T - pGraph μ R H ≤ B) :
    pbar μ R H - pGraph μ R H ≤ B := by
  classical
  let s := spanningForests H
  have hsne : s.Nonempty := spanningForests_nonempty H
  have hcardpos : 0 < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hsne
  have hsum : (∑ T ∈ s, (pGraph μ R T - pGraph μ R H))
      ≤ (s.card : ℝ) * B := by
    calc
      (∑ T ∈ s, (pGraph μ R T - pGraph μ R H))
          ≤ ∑ T ∈ s, B := Finset.sum_le_sum hB
      _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hdiv : (∑ T ∈ s, pGraph μ R T) / (s.card : ℝ) - pGraph μ R H
      = (∑ T ∈ s, (pGraph μ R T - pGraph μ R H)) / (s.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hcardpos]

  unfold pbar
  change (∑ T ∈ s, pGraph μ R T) / (s.card : ℝ) - pGraph μ R H ≤ B
  rw [hdiv]
  rw [div_le_iff₀ hcardpos]
  simpa [mul_comm] using hsum

set_option maxHeartbeats 1000000 in
lemma spanningForest_bip_bound [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {H : SimpleGraph (Fin k)} (hbip : H.IsBipartite) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {T : SimpleGraph (Fin k)} (hT : T ∈ spanningForests H) :
    pGraph μ R T - pGraph μ R H ≤ M ^ (graphRank H + 1 - 4) * (4 * omega μ R) := by
  classical
  obtain ⟨cfin⟩ := hbip
  let cBool : H.Coloring Bool := (SimpleGraph.recolorOfEquiv H finTwoEquiv) cfin
  let col : Fin k → Bool := cBool
  let TFs : IsSpanningForest T H := mem_spanningForests.mp hT
  have hTH : T ≤ H := TFs.1
  have hTreach : T.Reachable = H.Reachable := TFs.reachable_eq
  have hcolT : ∀ u v, T.Adj u v → col u ≠ col v := by
    intro u v huv
    exact cBool.valid (hTH huv)
  obtain ⟨K, hTK, hKTreach, -, hKcomplete, hbound⟩ :=
    bip_completion_aux (k := k) (γ := γ) hμ hM0 hM col
      (missingPairs T col).card T hcolT rfl ∅ (by simp)
  rw [Finset.sdiff_empty] at hbound
  have hsum : (∑ p ∈ cycleEdgePairs k, cyclePairDefect μ R p) = 4 * omega μ R := by
    unfold cyclePairDefect
    rw [← four_mul_omega_eq_sum_cycleEdgePairs]
  rw [hsum] at hbound
  have hKreach : K.Reachable = H.Reachable := by
    exact hKTreach.symm.trans hTreach

  have hHK : H ≤ K := by
    intro u v huv
    have hRuv : H.Reachable u v := huv.reachable
    have hne : col u ≠ col v := cBool.valid huv
    exact hKcomplete u v (by rw [hKreach]; exact hRuv) hne
  have hKle : pGraph μ R K ≤ pGraph μ R H :=
    pGraph_anti hμ.1 hHK
  have hrank : graphRank T = graphRank H :=
    graphRank_eq_of_reachable_eq hTreach
  rw [hrank] at hbound
  have hdiff : pGraph μ R T - pGraph μ R H
      ≤ pGraph μ R T - pGraph μ R K := by linarith
  exact hdiff.trans hbound

set_option maxHeartbeats 1000000 in
/-- **Bipartite completion** in the averaged form used in Section 4. -/
theorem bip_completion [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {H : SimpleGraph (Fin k)} (hbip : H.IsBipartite) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    0 ≤ pbar μ R H - pGraph μ R H ∧
      pbar μ R H - pGraph μ R H
        ≤ M ^ (graphRank H + 1 - 4) * (4 * omega μ R) := by
  classical
  refine ⟨pbar_sub_pGraph_nonneg hμ.1 R H, ?_⟩
  apply pbar_sub_le_of_forall
  intro T hT
  exact spanningForest_bip_bound hμ hbip hM0 hM hT

end UniformTuran
