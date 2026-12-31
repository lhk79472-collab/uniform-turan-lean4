import MathPaper.UniformTuran.ForestFunctionalExpansion

/-!
# Symmetry of the forest expansion under relabeling

This file collects the relabeling invariance lemmas needed to show that the
linear edge coefficient is independent of the chosen edge.
-/

namespace UniformTuran

open Finset

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

attribute [local instance] Classical.propDecidable

lemma graphRank_eq_of_iso {k : ℕ} {H H' : SimpleGraph (Fin k)}
    (φ : H ≃g H') : graphRank H = graphRank H' := by
  unfold graphRank
  have hcard : Nat.card H.ConnectedComponent = Nat.card H'.ConnectedComponent :=
    Nat.card_congr φ.connectedComponentEquiv
  rw [hcard]

lemma graphRank_map_perm {k : ℕ} (H : SimpleGraph (Fin k)) (σ : Equiv.Perm (Fin k)) :
    graphRank (H.map σ) = graphRank H := by
  exact (graphRank_eq_of_iso (SimpleGraph.Iso.map σ H)).symm

lemma isBipartite_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsBipartite) : H.IsBipartite := by
  classical
  obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
  rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
  refine ⟨e '' s, e '' t, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    intro x hx hxt
    rcases hx with ⟨a, ha, rfl⟩
    rcases hxt with ⟨b, hb, hba⟩
    have hab : a = b := e.injective hba.symm
    subst b
    exact Set.disjoint_left.mp hst.disjoint ha hb
  · intro x y hxy
    rcases e.surjective x with ⟨u, rfl⟩
    rcases e.surjective y with ⟨v, rfl⟩
    have huv : G.Adj u v := e.map_rel_iff.mp hxy
    rcases hst.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left
      exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · right
      exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩

lemma isBipartite_map_perm_iff {k : ℕ} (H : SimpleGraph (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    (H.map σ).IsBipartite ↔ H.IsBipartite := by
  constructor
  · intro h
    exact isBipartite_of_iso (SimpleGraph.Iso.map σ H).symm h
  · intro h
    exact isBipartite_of_iso (SimpleGraph.Iso.map σ H) h
lemma map_perm_symm_map {k : ℕ} (G : SimpleGraph (Fin k)) (σ : Equiv.Perm (Fin k)) :
    (G.map σ).map σ.symm = G := by
  ext u v
  change (SimpleGraph.map (σ.symm.toEmbedding)
    (SimpleGraph.map (σ.toEmbedding) G)).Adj u v ↔ G.Adj u v
  rw [SimpleGraph.map_adj (σ.symm.toEmbedding)
    (SimpleGraph.map (σ.toEmbedding) G) u v]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hx' : σ.symm x = u := by simpa using hx
    have hy' : σ.symm y = v := by simpa using hy
    subst u
    subst v
    rw [SimpleGraph.map_adj (σ.toEmbedding) G] at hxy
    rcases hxy with ⟨a, b, hab, ha, hb⟩
    have ha' : a = σ.symm x := by
      have := congrArg σ.symm ha
      simpa using this
    have hb' : b = σ.symm y := by
      have := congrArg σ.symm hb
      simpa using this
    subst a
    subst b
    exact hab
  · intro huv
    have huv' : (SimpleGraph.map (σ.toEmbedding) G).Adj (σ u) (σ v) := by
      rw [SimpleGraph.map_adj (σ.toEmbedding) G]
      exact ⟨u, v, huv, rfl, rfl⟩
    exact ⟨σ u, σ v, huv', by simp, by simp⟩
lemma map_perm_le_map_iff {k : ℕ} (G H : SimpleGraph (Fin k)) (σ : Equiv.Perm (Fin k)) :
    G.map σ ≤ H.map σ ↔ G ≤ H := by
  constructor
  · intro h x y hxy
    have hxy' : (G.map (σ.toEmbedding)).Adj (σ x) (σ y) := by
      rw [SimpleGraph.map_adj (σ.toEmbedding) G]
      exact ⟨x, y, hxy, rfl, rfl⟩
    have hh := h hxy'
    change (SimpleGraph.map (σ.toEmbedding) H).Adj (σ x) (σ y) at hh
    rw [SimpleGraph.map_adj (σ.toEmbedding) H] at hh
    rcases hh with ⟨a, b, hab, ha, hb⟩
    have ha' : a = x := by simpa using ha
    have hb' : b = y := by simpa using hb
    subst a
    subst b
    exact hab
  · intro h x y hxy
    change (SimpleGraph.map (σ.toEmbedding) G).Adj x y at hxy
    rw [SimpleGraph.map_adj (σ.toEmbedding) G] at hxy
    change (SimpleGraph.map (σ.toEmbedding) H).Adj x y
    rw [SimpleGraph.map_adj (σ.toEmbedding) H]
    rcases hxy with ⟨a, b, hab, rfl, rfl⟩
    exact ⟨a, b, h hab, rfl, rfl⟩

lemma isSpanningForest_map_perm_iff {k : ℕ} (T H : SimpleGraph (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    IsSpanningForest (T.map σ) (H.map σ) ↔ IsSpanningForest T H := by
  constructor
  · intro h
    refine ⟨(map_perm_le_map_iff T H σ).mp h.1, ?_, ?_⟩
    · exact (SimpleGraph.Iso.map σ T).isAcyclic_iff.mpr h.2.1
    · intro U hTU hUH hUa
      have hmapU : (U.map σ).IsAcyclic :=
        (SimpleGraph.Iso.map σ U).isAcyclic_iff.mp hUa
      have hle1 : T.map σ ≤ U.map σ := (map_perm_le_map_iff T U σ).mpr hTU
      have hle2 : U.map σ ≤ H.map σ := (map_perm_le_map_iff U H σ).mpr hUH
      have hres := h.2.2 (U.map σ) hle1 hle2 hmapU
      exact (map_perm_le_map_iff U T σ).mp hres
  · intro h
    refine ⟨(map_perm_le_map_iff T H σ).mpr h.1, ?_, ?_⟩
    · exact (SimpleGraph.Iso.map σ T).isAcyclic_iff.mp h.2.1
    · intro U hTU hUH hUa
      let V := U.map σ.symm
      have hVmap : V.map σ = U := by
        dsimp [V]
        simpa using map_perm_symm_map U σ.symm
      have hVH : V ≤ H := by
        have h := (map_perm_le_map_iff U (H.map σ) σ.symm).mpr hUH
        dsimp [V]
        simpa [map_perm_symm_map H σ] using h
      have hTV : T ≤ V := by
        have h := (map_perm_le_map_iff (T.map σ) U σ.symm).mpr hTU
        dsimp [V]
        simpa [map_perm_symm_map T σ] using h
      have hVa : V.IsAcyclic := by
        have h := (SimpleGraph.Iso.map σ.symm U).isAcyclic_iff.mp hUa
        simpa [V] using h
      have hres := h.2.2 V hTV hVH hVa
      rw [← hVmap]
      exact (map_perm_le_map_iff V T σ).mpr hres
lemma sym2_map_perm_injective {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Function.Injective (Sym2.map σ) := by
  intro e e' h
  have hleft : ∀ x : Sym2 (Fin k), Sym2.map σ.symm (Sym2.map σ x) = x := by
    intro x
    have hc := congrArg (fun f : Sym2 (Fin k) → Sym2 (Fin k) => f x)
      (Sym2.map_comp (f := (σ : Fin k → Fin k)) (g := (σ.symm : Fin k → Fin k)))
    rw [show (σ.symm : Fin k → Fin k) ∘ (σ : Fin k → Fin k) = id by
      funext y; simp] at hc
    simpa using hc.symm
  have h' := congrArg (Sym2.map σ.symm) h
  exact (hleft e).symm.trans (h'.trans (hleft e'))

lemma graphEdgeFinset_map_perm {k : ℕ} (H : SimpleGraph (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    graphEdgeFinset (H.map σ)
      = (graphEdgeFinset H).image (Sym2.map σ) := by
  classical
  have hsym : ∀ a : Sym2 (Fin k), (σ.toEmbedding).sym2Map a = Sym2.map σ a := by
    intro a
    induction a using Sym2.ind with
    | _ x y => rfl
  ext e
  rw [mem_graphEdgeFinset]
  change e ∈ (SimpleGraph.map (σ.toEmbedding) H).edgeSet ↔
    e ∈ (graphEdgeFinset H).image (Sym2.map σ)
  rw [SimpleGraph.edgeSet_map (σ.toEmbedding) H, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, (mem_graphEdgeFinset).mpr ha, ?_⟩
    exact (hsym a).symm
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, mem_graphEdgeFinset.mp ha, hsym a⟩
lemma sum_spanningForests_map_perm {k : ℕ} (H : SimpleGraph (Fin k))
    (σ : Equiv.Perm (Fin k)) (f : SimpleGraph (Fin k) → ℝ) :
    (∑ T ∈ spanningForests (H.map σ), f T)
      = ∑ T ∈ spanningForests H, f (T.map σ) := by
  classical
  have hmapinv : ∀ T : SimpleGraph (Fin k), (T.map σ.symm).map σ = T := by
    intro T
    simpa using map_perm_symm_map T σ.symm
  apply Finset.sum_bij (fun T _ => T.map σ.symm)
  · intro T hT
    rw [mem_spanningForests] at hT ⊢
    apply (isSpanningForest_map_perm_iff (T.map σ.symm) H σ).mp
    simpa [hmapinv T] using hT
  · intro T1 _ T2 _ h
    have h' := congrArg (fun G => G.map σ) h
    simpa [hmapinv] using h'
  · intro U hU
    refine ⟨U.map σ, ?_, ?_⟩
    · rw [mem_spanningForests] at hU ⊢
      exact (isSpanningForest_map_perm_iff U H σ).mpr hU
    · simp [hmapinv]
  · intro T _
    simp [hmapinv]
lemma mem_allEdges_sym2_map_iff {k : ℕ} (e : Sym2 (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    Sym2.map σ e ∈ allEdges k ↔ e ∈ allEdges k := by
  induction e using Sym2.ind with
  | _ a b =>
      simp only [Sym2.map_mk, mem_allEdges, Sym2.mk_isDiag_iff]
      constructor
      · intro h hab
        exact h (congrArg σ hab)
      · intro h hab
        exact h (σ.injective hab)

lemma fromEdgeSet_image_perm {k : ℕ} (T : Finset (Sym2 (Fin k)))
    (hT : T ⊆ allEdges k) (σ : Equiv.Perm (Fin k)) :
    SimpleGraph.fromEdgeSet ((T.image (Sym2.map σ) : Finset (Sym2 (Fin k))) :
        Set (Sym2 (Fin k)))
      = (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).map σ := by
  classical
  have himg_sub : T.image (Sym2.map σ) ⊆ allEdges k := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨a, ha, rfl⟩
    exact (mem_allEdges_sym2_map_iff a σ).mpr (hT ha)
  have hedgeL : (SimpleGraph.fromEdgeSet
      ((T.image (Sym2.map σ) : Finset (Sym2 (Fin k))) :
        Set (Sym2 (Fin k)))).edgeSet = T.image (Sym2.map σ) :=
    edgeSet_fromEdgeSet_of_subset_allEdges himg_sub
  have hedgeR : ((SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).map σ).edgeSet
      = T.image (Sym2.map σ) := by
    change (SimpleGraph.map (σ.toEmbedding)
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))).edgeSet
        = T.image (Sym2.map σ)
    rw [SimpleGraph.edgeSet_map (σ.toEmbedding)
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))]
    have hTedge : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet = T :=
      edgeSet_fromEdgeSet_of_subset_allEdges hT
    rw [hTedge]
    ext e
    rw [Set.mem_image]
    change (∃ x ∈ T, (σ.toEmbedding).sym2Map x = e) ↔ e ∈ T.image (Sym2.map σ)
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      rfl
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
  have hedge : (SimpleGraph.fromEdgeSet
      ((T.image (Sym2.map σ) : Finset (Sym2 (Fin k))) :
        Set (Sym2 (Fin k)))).edgeSet
      = ((SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).map σ).edgeSet :=
    hedgeL.trans hedgeR.symm
  ext u v
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet, hedge]
lemma spanningForests_card_map_perm {k : ℕ} (H : SimpleGraph (Fin k))
    (σ : Equiv.Perm (Fin k)) :
    (spanningForests (H.map σ)).card = (spanningForests H).card := by
  have h := sum_spanningForests_map_perm H σ (fun _ : SimpleGraph (Fin k) => (1 : ℝ))
  simpa [Finset.sum_const] using h

lemma sum_spanningForests_indicator_map_perm {k : ℕ} (H : SimpleGraph (Fin k))
    (σ : Equiv.Perm (Fin k)) (e : Sym2 (Fin k)) :
    (∑ F ∈ spanningForests (H.map σ),
        if Sym2.map σ e ∈ graphEdgeFinset F then (1 : ℝ) else 0)
      = ∑ F ∈ spanningForests H,
          if e ∈ graphEdgeFinset F then (1 : ℝ) else 0 := by
  classical
  have hmem : ∀ F : SimpleGraph (Fin k),
      (Sym2.map σ e ∈ (graphEdgeFinset F).image (Sym2.map σ)
        ↔ e ∈ graphEdgeFinset F) := by
    intro F
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, heq⟩
      rw [← (sym2_map_perm_injective σ heq)]
      exact ha
    · intro he
      exact ⟨e, he, rfl⟩
  rw [sum_spanningForests_map_perm H σ
    (fun F => if Sym2.map σ e ∈ graphEdgeFinset F then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro F _
  rw [graphEdgeFinset_map_perm F σ]
  simp [hmem F]
set_option maxHeartbeats 4000000 in
lemma linearCoeff_perm {k : ℕ} (h : ℝ) (σ : Equiv.Perm (Fin k))
    (e : Sym2 (Fin k)) :
    linearCoeff h (Sym2.map σ e) = linearCoeff h e := by
  classical
  let fσ : Sym2 (Fin k) → Sym2 (Fin k) := Sym2.map σ.symm
  have hcomp : Sym2.map σ ∘ Sym2.map σ.symm = id := by
    funext x
    have h := congrArg (fun F : Sym2 (Fin k) → Sym2 (Fin k) => F x)
      (Sym2.map_comp (f := (σ.symm : Fin k → Fin k)) (g := (σ : Fin k → Fin k)))
    simpa [Function.comp_def] using h.symm
  have hcomp' : Sym2.map σ.symm ∘ Sym2.map σ = id := by
    funext x
    have h := congrArg (fun F : Sym2 (Fin k) → Sym2 (Fin k) => F x)
      (Sym2.map_comp (f := (σ : Fin k → Fin k)) (g := (σ.symm : Fin k → Fin k)))
    simpa [Function.comp_def] using h.symm
  have hsub : ∀ T ∈ (allEdges k).powerset, T.image fσ ∈ (allEdges k).powerset := by
    intro T hT
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact (mem_allEdges_sym2_map_iff a σ.symm).mpr (Finset.mem_powerset.mp hT ha)
  have hinj : ∀ T1 ∈ (allEdges k).powerset, ∀ T2 ∈ (allEdges k).powerset,
      T1.image fσ = T2.image fσ → T1 = T2 := by
    intro T1 _ T2 _ h
    exact Finset.image_injective (sym2_map_perm_injective σ.symm) h
  have hsurj : ∀ U ∈ (allEdges k).powerset,
      ∃ T, ∃ (_ : T ∈ (allEdges k).powerset), T.image fσ = U := by
    intro U hU
    refine ⟨U.image (Sym2.map σ), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact (mem_allEdges_sym2_map_iff a σ).mpr (Finset.mem_powerset.mp hU ha)
    · dsimp [fσ]
      rw [Finset.image_image]
      simp [hcomp', Function.comp_def]
  unfold linearCoeff
  apply Finset.sum_bij (fun T _ => T.image fσ)
  · exact hsub
  · exact hinj
  · intro U hU
    obtain ⟨T, hT, hEq⟩ := hsurj U hU
    exact ⟨T, hT, hEq⟩
  · intro T hT
    let U : Finset (Sym2 (Fin k)) := T.image fσ
    have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp hT
    have hUsub : U ⊆ allEdges k := Finset.mem_powerset.mp (hsub T hT)
    have hUT : U.image (Sym2.map σ) = T := by
      dsimp [U, fσ]
      rw [Finset.image_image]
      simp [hcomp, Function.comp_def]
    have hG : SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
        = (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).map σ := by
      have h := fromEdgeSet_image_perm U hUsub σ
      rw [hUT] at h
      exact h
    have hcard : U.card = T.card := by
      dsimp [U]
      exact Finset.card_image_of_injective T (sym2_map_perm_injective σ.symm)
    have hbip : (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).IsBipartite
        ↔ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite := by
      rw [hG]
      exact (isBipartite_map_perm_iff
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ).symm
    have hrank : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        = graphRank (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) := by
      rw [hG]
      exact graphRank_map_perm
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ
    have hdcard : (spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))).card
        = (spanningForests (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k))))).card := by
      rw [hG]
      exact spanningForests_card_map_perm
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ
    have hsum : (∑ F ∈ spanningForests
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))),
        if Sym2.map σ e ∈ graphEdgeFinset F then (1 : ℝ) else 0)
        = ∑ F ∈ spanningForests
          (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))),
          if e ∈ graphEdgeFinset F then (1 : ℝ) else 0 := by
      rw [hG]
      exact sum_spanningForests_indicator_map_perm
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ e
    dsimp [U] at *
    by_cases hp : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
    · have hpU : (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).IsBipartite :=
        hbip.mpr hp
      have hpU' : (SimpleGraph.fromEdgeSet (T.image fσ : Set (Sym2 (Fin k)))).IsBipartite := by
        simpa [U] using hpU
      simp only [hp, hpU', if_true]
      unfold spanningLinearWeight
      rw [hcard, hrank, hdcard, hsum]
    · have hpU : ¬ (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).IsBipartite := by
        intro hU
        exact hp (hbip.mp hU)
      have hpU' : ¬ (SimpleGraph.fromEdgeSet (T.image fσ : Set (Sym2 (Fin k)))).IsBipartite := by
        simpa [U] using hpU
      simp only [hp, hpU', if_false]
lemma exists_perm_sym2_map_of_mem {k : ℕ} {e e' : Sym2 (Fin k)}
    (he : e ∈ allEdges k) (he' : e' ∈ allEdges k) :
    ∃ σ : Equiv.Perm (Fin k), Sym2.map σ e = e' := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    induction e' using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := by
        simpa [mem_allEdges, Sym2.mk_isDiag_iff] using he
      have hcd : c ≠ d := by
        simpa [mem_allEdges, Sym2.mk_isDiag_iff] using he'
      let f : Bool → Fin k := fun x => if x then b else a
      let g : Bool → Fin k := fun x => if x then d else c
      have hf : Function.Injective f := by
        intro x y hxy
        cases x <;> cases y
        · rfl
        · have hxy' : a = b := by simpa [f] using hxy
          exact absurd hxy' hab
        · have hxy' : b = a := by simpa [f] using hxy
          exact absurd hxy'.symm hab
        · rfl
      have hg : Function.Injective g := by
        intro x y hxy
        cases x <;> cases y
        · rfl
        · have hxy' : c = d := by simpa [g] using hxy
          exact absurd hxy' hcd
        · have hxy' : d = c := by simpa [g] using hxy
          exact absurd hxy'.symm hcd
        · rfl
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
      have ha : σ a = c := by simpa [f, g] using hσ false
      have hb : σ b = d := by simpa [f, g] using hσ true
      refine ⟨σ, ?_⟩
      simp [Sym2.map_mk, ha, hb]

lemma linearCoeff_eq_of_mem {k : ℕ} (h : ℝ) {e e' : Sym2 (Fin k)}
    (he : e ∈ allEdges k) (he' : e' ∈ allEdges k) :
    linearCoeff h e = linearCoeff h e' := by
  obtain ⟨σ, hσ⟩ := exists_perm_sym2_map_of_mem he he'
  have hp := linearCoeff_perm h σ e
  simpa [hσ] using hp.symm

set_option maxHeartbeats 2000000 in
lemma linearCoeff_eq_bkPrime_div {k : ℕ} (hk : 4 ≤ k) {h : ℝ} (hh : 0 < h)
    (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x)
    {e : Sym2 (Fin k)} (he : e ∈ allEdges k) :
    linearCoeff h e = bkPrime k h / (Acoef k : ℝ) := by
  classical
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let e0 : Sym2 (Fin k) := s(i0, i1)
  have he0 : e0 ∈ allEdges k := by
    rw [mem_allEdges]
    simp [e0, Sym2.mk_isDiag_iff, i0, i1]
  have hconst : ∀ x ∈ allEdges k, linearCoeff h x = linearCoeff h e0 := by
    intro x hx
    exact linearCoeff_eq_of_mem h hx he0
  have hsum : (∑ x ∈ allEdges k, linearCoeff h x) = bkPrime k h :=
    sum_linearCoeff_eq_bkPrime (by omega : 1 ≤ k) hh hpoly
  have hsum2 : (∑ x ∈ allEdges k, linearCoeff h x)
      = (Acoef k : ℝ) * linearCoeff h e0 := by
    calc
      (∑ x ∈ allEdges k, linearCoeff h x)
          = ∑ _x ∈ allEdges k, linearCoeff h e0 := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hconst x hx
      _ = (Acoef k : ℝ) * linearCoeff h e0 := by
            rw [Finset.sum_const, nsmul_eq_mul, card_allEdges]
            have hchoose : Nat.choose k 2 = Acoef k := by
              unfold Acoef
              exact Nat.choose_two_right k
            rw [hchoose]
  have hA : (Acoef k : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Acoef_pos (by omega : 2 ≤ k))
  have hprod : (Acoef k : ℝ) * linearCoeff h e0 = bkPrime k h := by
    exact hsum2.symm.trans hsum
  have hval0 : linearCoeff h e0 = bkPrime k h / (Acoef k : ℝ) := by
    rw [eq_div_iff hA]
    simpa [mul_comm] using hprod
  rw [hconst e he, hval0]
lemma hmain_of_polynomial {k : ℕ} (hk : 4 ≤ k) {μ : γ → ℝ}
    (R : PairRelations k γ) (h : ℝ) (hh : 0 < h)
    (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x) :
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        (-1 : ℝ) ^ T.card *
          spanningAverageMain μ R h
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
      = bk k h + bkPrime k h / (Acoef k : ℝ) * totalDelta μ R h := by
  apply hmain_of_linearCoeff_eq R hh hpoly
  intro e he
  exact linearCoeff_eq_bkPrime_div hk hh hpoly he
end UniformTuran
