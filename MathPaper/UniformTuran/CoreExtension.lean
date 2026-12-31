import MathPaper.UniformTuran.RootedForest

/-!
# General core extension

We lift the rooted-forest core estimate to an arbitrary graph `G` containing
a connected core `J` on a vertex set `U`.  The graph-theoretic input is that
a spanning forest of `G` containing a spanning tree of `J` can be peeled
from outside `U`.
-/

namespace UniformTuran

open Finset

section CoreGraphTheory

variable {k : ℕ}

/-- Every vertex of a walk in a graph whose edges lie inside `U` belongs to
`U`. -/
lemma walk_support_subset_of_edges_mem {G : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hG : ∀ i j, G.Adj i j → i ∈ U ∧ j ∈ U) {u v : Fin k} (p : G.Walk u v)
    (hu : u ∈ U) : ∀ w ∈ p.support, w ∈ U := by
  induction p with
  | nil => simp [hu]
  | cons hadj q ih =>
      have hy : _ ∈ U := (hG _ _ hadj).2
      have hx : _ ∈ U := (hG _ _ hadj).1
      intro w hw
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hx
      · exact ih hy w hw

/-- A vertex outside `U` cannot be adjacent to two distinct vertices of a
tree whose edge set lies in `U`. -/
lemma not_two_core_neighbors {F T : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hF : F.IsAcyclic) (hTF : T ≤ F)
    (hT : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U)
    (hconn : ∀ i ∈ U, ∀ j ∈ U, T.Reachable i j)
    {z u₁ u₂ : Fin k} (hz : z ∉ U) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U)
    (hne : u₁ ≠ u₂) (h₁ : F.Adj z u₁) (h₂ : F.Adj z u₂) : False := by
  classical
  obtain ⟨w⟩ := hconn u₁ hu₁ u₂ hu₂
  have hwU : ∀ x ∈ w.support, x ∈ U :=
    walk_support_subset_of_edges_mem hT w hu₁
  let wF : F.Walk u₁ u₂ := w.mapLe hTF
  have hwFU : ∀ x ∈ wF.support, x ∈ U := by
    intro x hx
    apply hwU x
    simpa [wF, SimpleGraph.Walk.support_mapLe_eq_support] using hx
  let p : F.Path u₁ u₂ := wF.toPath
  have hpU : ∀ x ∈ (p : F.Walk u₁ u₂).support, x ∈ U := by
    intro x hx
    exact hwFU x (SimpleGraph.Walk.support_toPath_subset_support wF hx)
  let qwalk : F.Walk u₁ u₂ :=
    SimpleGraph.Walk.cons h₁.symm (SimpleGraph.Walk.cons h₂ SimpleGraph.Walk.nil)
  have hqpath : qwalk.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    constructor
    · rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨SimpleGraph.Walk.IsPath.nil, ?_⟩
      intro h
      simp [SimpleGraph.Walk.support_nil] at h
      apply hz
      rw [h]
      exact hu₂
    · intro h
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at h
      rcases h with h | h
      · apply hz
        rw [← h]
        exact hu₁
      · exact hne h
  let q : F.Path u₁ u₂ := ⟨qwalk, hqpath⟩
  have heq : p = q := hF.subsingleton_path u₁ u₂ |>.elim p q
  have hsupp : (p : F.Walk u₁ u₂).support = (q : F.Walk u₁ u₂).support :=
    congrArg (fun r : F.Path u₁ u₂ => (r : F.Walk u₁ u₂).support) heq
  have hzmem : z ∈ (q : F.Walk u₁ u₂).support := by
    simp [q, qwalk]
  have hzU : z ∈ U := hpU z (hsupp ▸ hzmem)
  exact hz hzU

/-- If two core vertices are adjacent in `F` then they are adjacent in the
tree `T` (otherwise the tree path and the edge form a cycle). -/
lemma adj_of_adj_of_mem_core {F T : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hF : F.IsAcyclic) (hTF : T ≤ F)
    (hT : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U)
    (hconn : ∀ i ∈ U, ∀ j ∈ U, T.Reachable i j)
    {a b : Fin k} (ha : a ∈ U) (hb : b ∈ U) (hab : F.Adj a b) : T.Adj a b := by
  classical
  by_contra hnot
  obtain ⟨w⟩ := hconn a ha b hb
  let wF : F.Walk a b := w.mapLe hTF
  let p : F.Path a b := wF.toPath
  let q : F.Path a b := SimpleGraph.Path.singleton hab
  have hpq : p = q := hF.subsingleton_path a b |>.elim p q
  have hmem : s(a, b) ∈ (p : F.Walk a b).edges := by
    rw [hpq]
    simp [q, SimpleGraph.Path.singleton]
  have hsub : ∀ e ∈ (p : F.Walk a b).edges, e ∈ T.edgeSet := by
    intro e he
    have he1 : e ∈ wF.edges :=
      SimpleGraph.Walk.edges_toPath_subset_edges wF he
    have he2 : e ∈ w.edges := by simpa [wF] using he1
    exact w.edges_subset_edgeSet he2
  have hTab : s(a, b) ∈ T.edgeSet := hsub _ hmem
  have hadj : T.Adj a b := by simpa using hTab
  exact hnot hadj

/-- The graph induced on `U` by a graph whose edges all lie in `U` is
connected if every pair of vertices in `U` is reachable. -/
lemma connected_induce_of_core {T : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hT : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U)
    (hconn : ∀ i ∈ U, ∀ j ∈ U, T.Reachable i j) {x : Fin k} (hx : x ∈ U) :
    (T.induce (U : Set (Fin k))).Connected := by
  classical
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, hx⟩, ?_⟩
  intro b
  obtain ⟨w⟩ := hconn x hx b.val b.2
  have hw : ∀ y ∈ w.support, y ∈ (U : Set (Fin k)) :=
    walk_support_subset_of_edges_mem hT w hx
  have w' := w.induce (U : Set (Fin k)) hw
  exact ⟨w'.copy rfl (Subtype.ext rfl)⟩

/-- Deleting a leaf of the core tree preserves reachability among the
remaining core vertices. -/
lemma core_delete_leaf_reachable {T : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hT : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U)
    (hconn : ∀ i ∈ U, ∀ j ∈ U, T.Reachable i j)
    {x y : Fin k} (hxU : x ∈ U) (hyU : y ∈ U) (hxy : T.Adj x y)
    (huniq : ∀ z, T.Adj x z → z = y) :
    ∀ a ∈ U.erase x, ∀ b ∈ U.erase x,
      (T.deleteIncidenceSet x).Reachable a b := by
  classical
  by_cases hx : U = ({x} : Finset (Fin k))
  · intro a ha b hb
    have hax := Finset.mem_erase.mp ha
    have hnot : a = x := by
      have := Finset.mem_singleton.mp (hx ▸ hax.2)
      exact this
    exact absurd hnot hax.1
  · have hUne : U.Nonempty := ⟨x, hxU⟩
    let H : SimpleGraph {v : Fin k // v ∈ U} := T.induce (U : Set (Fin k))
    have hHconn : H.Connected := connected_induce_of_core hT hconn hxU
    let xs : {v : Fin k // v ∈ U} := ⟨x, hxU⟩
    let ys : {v : Fin k // v ∈ U} := ⟨y, hyU⟩
    have hHxy : H.Adj xs ys := by
      simp [H, xs, ys, hxy]
    have hdeg : H.degree xs = 1 := by
      apply (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mpr
      refine ⟨ys, hHxy, ?_⟩
      intro z hz
      have hTz : T.Adj x z.val := by simpa [H, xs] using hz
      exact Subtype.ext (huniq z.val hTz)
    have hcompl : (H.induce ({xs}ᶜ : Set {v : Fin k // v ∈ U})).Connected :=
      hHconn.induce_compl_singleton_of_degree_eq_one hdeg
    let f : H.induce ({xs}ᶜ : Set {v : Fin k // v ∈ U}) →g
        T.deleteIncidenceSet x :=
      { toFun := fun z => z.val.val
        map_rel' := by
          intro u v huv
          have huv' : H.Adj u.val v.val := by simpa using huv
          have hTuv : T.Adj u.val.val v.val.val := by simpa [H] using huv'
          have hune : u.val.val ≠ x := by
            have hu : (u.val : {v : Fin k // v ∈ U}) ≠ xs := u.2
            intro h
            exact hu (Subtype.ext h)
          have hvne : v.val.val ≠ x := by
            have hv : (v.val : {v : Fin k // v ∈ U}) ≠ xs := v.2
            intro h
            exact hv (Subtype.ext h)
          exact (SimpleGraph.deleteIncidenceSet_adj).mpr ⟨hTuv, hune, hvne⟩ }
    intro a ha b hb
    obtain ⟨hax, hau⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbx, hbu⟩ := Finset.mem_erase.mp hb
    let as : {z : {v : Fin k // v ∈ U} // z ∈ ({xs}ᶜ : Set {v : Fin k // v ∈ U})} :=
      ⟨⟨a, hau⟩, by simpa [xs, Set.mem_compl_iff] using hax⟩
    let bs : {z : {v : Fin k // v ∈ U} // z ∈ ({xs}ᶜ : Set {v : Fin k // v ∈ U})} :=
      ⟨⟨b, hbu⟩, by simpa [xs, Set.mem_compl_iff] using hbx⟩
    obtain ⟨w⟩ := hcompl as bs
    have wf := w.map f
    have hb_eq : f bs = b := by simp [f, bs]
    exact ⟨wf.copy rfl hb_eq⟩

/-- A nonempty finite forest has at least two distinct leaves. -/
lemma exists_two_leaves_of_isAcyclic {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic)
    (hne : H.edgeSet.Nonempty) :
    ∃ x y, x ≠ y ∧
      (∃ wx, H.Adj x wx ∧ ∀ z, H.Adj x z → z = wx) ∧
      (∃ wy, H.Adj y wy ∧ ∀ z, H.Adj y z → z = wy) := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
      have hab : H.Adj a b := by simpa using he
      have hneab : a ≠ b := hab.ne
      let C : H.ConnectedComponent := H.connectedComponentMk a
      let Gc : SimpleGraph C := C.toSimpleGraph
      have htree : Gc.IsTree := hH.isTree_connectedComponent C
      haveI : Nontrivial C :=
        ⟨⟨⟨a, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,
            ⟨b, by
             change H.connectedComponentMk b = H.connectedComponentMk a
             exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
               (G := H) hab).symm⟩,
           by
             intro h
             exact hneab (congrArg Subtype.val h)⟩⟩
      obtain ⟨u, v, huv, hudeq, hvdeg⟩ := htree.exists_ne_and_degree_eq_one
      obtain ⟨wu, hu, huuniq⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hudeq
      obtain ⟨wv, hv, hvuniq⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hvdeg
      have huw : H.Adj u.val wu.val :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C u.2 wu.2).mp hu
      have hvw : H.Adj v.val wv.val :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C v.2 wv.2).mp hv
      have hune : u.val ≠ v.val := by
        intro h
        exact huv (Subtype.ext h)
      have huuniqH : ∀ z, H.Adj u.val z → z = wu.val := by
        intro z huz
        have hzC : z ∈ C := by
          have h1 : H.connectedComponentMk z = H.connectedComponentMk u.val :=
            (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
              (G := H) huz).symm
          exact h1.trans u.2
        have huz' : Gc.Adj u ⟨z, hzC⟩ :=
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C u.2 hzC).mpr huz
        have := huuniq ⟨z, hzC⟩ huz'
        exact congrArg Subtype.val this
      have hvuniqH : ∀ z, H.Adj v.val z → z = wv.val := by
        intro z hvz
        have hzC : z ∈ C := by
          have h1 : H.connectedComponentMk z = H.connectedComponentMk v.val :=
            (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
              (G := H) hvz).symm
          exact h1.trans v.2
        have hvz' : Gc.Adj v ⟨z, hzC⟩ :=
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C v.2 hzC).mpr hvz
        have := hvuniq ⟨z, hzC⟩ hvz'
        exact congrArg Subtype.val this
      exact ⟨u.val, v.val, hune, ⟨wu.val, huw, huuniqH⟩,
        ⟨wv.val, hvw, hvuniqH⟩⟩

/-- If `x` is a leaf with unique neighbor `y`, then deleting the incident
edges of `x` removes exactly the edge `xy`. -/
lemma eq_edge_sup_deleteIncidenceSet_of_leaf {F : SimpleGraph (Fin k)} {x y : Fin k}
    (hxy : F.Adj x y) (huniq : ∀ z, F.Adj x z → z = y) :
    F = SimpleGraph.edge x y ⊔ F.deleteIncidenceSet x := by
  classical
  apply SimpleGraph.ext
  funext a b
  apply propext
  constructor
  · intro hab
    by_cases hax : a = x
    · subst a
      have hby : b = y := huniq b hab
      subst b
      simp [SimpleGraph.edge_adj, hxy.ne, hxy.ne.symm]
    · by_cases hbx : b = x
      · subst b
        have hay : a = y := by
          apply huniq a
          exact hab.symm
        subst a
        simp [SimpleGraph.edge_adj, hxy.ne, hxy.ne.symm]
      · rw [SimpleGraph.sup_adj]
        exact Or.inr ((SimpleGraph.deleteIncidenceSet_adj).mpr ⟨hab, hax, hbx⟩)
  · intro h
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      SimpleGraph.deleteIncidenceSet_adj] at h
    rcases h with ⟨hcase, hne⟩ | ⟨hF, -, -⟩
    · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
    · exact hF

lemma edgeSet_nonempty_of_ne {F T : SimpleGraph (Fin k)} (hTF : T ≤ F) (hne : F ≠ T) :
    F.edgeSet.Nonempty := by
  by_contra hE
  apply hne
  have hFbot : F = ⊥ := SimpleGraph.edgeSet_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hE)
  have hTle : T ≤ ⊥ := by simpa [hFbot] using hTF
  have hTbot : T = ⊥ := le_antisymm hTle bot_le
  exact hFbot.trans hTbot.symm

/-- If `F` is a forest containing the core `T` on `U`, and `F ≠ T`, then
some vertex outside `U` is a leaf of `F`. -/
lemma exists_leaf_outside_of_ne {F T : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hF : F.IsAcyclic) (hTF : T ≤ F)
    (hT : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U)
    (hconn : ∀ i ∈ U, ∀ j ∈ U, T.Reachable i j) (hne : F ≠ T) :
    ∃ x y, x ∉ U ∧ F.Adj x y ∧ ∀ z, F.Adj x z → z = y := by
  classical
  have main : ∀ n, ∀ {U : Finset (Fin k)} {F T : SimpleGraph (Fin k)},
      U.card = n → F.IsAcyclic → T ≤ F →
      (∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U) →
      (∀ i ∈ U, ∀ j ∈ U, T.Reachable i j) → F ≠ T →
      ∃ x y, x ∉ U ∧ F.Adj x y ∧ ∀ z, F.Adj x z → z = y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro U F T hcard hF hTF hT hconn hne
        by_cases hzero : U.card = 0
        · have hU : U = ∅ := Finset.card_eq_zero.mp hzero
          have hTbot : T = ⊥ := by
            apply SimpleGraph.edgeSet_eq_empty.mp
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
                have hab : T.Adj a b := by simpa using he
                have := (hT a b hab).1
                simp [hU] at this
          have hFne : F.edgeSet.Nonempty := edgeSet_nonempty_of_ne hTF hne
          obtain ⟨x, y, hxy, hxyadj, huniq⟩ :=
            exists_leaf_of_isAcyclic_local hF hFne
          exact ⟨x, y, by simp [hU], hxyadj, huniq⟩
        · have hFne : F.edgeSet.Nonempty := edgeSet_nonempty_of_ne hTF hne
          obtain ⟨x, y, hxy, hxyadj, huniq⟩ :=
            exists_leaf_of_isAcyclic_local hF hFne
          by_cases hxU : x ∈ U
          · by_cases hUone : U = ({x} : Finset (Fin k))
            · obtain ⟨a, b, habne, ⟨wa, ha, hauniq⟩, ⟨wb, hb, hbuniq⟩⟩ :=
                exists_two_leaves_of_isAcyclic hF hFne
              by_cases hax : a = x
              · refine ⟨b, wb, ?_, hb, hbuniq⟩
                intro hbU
                apply habne
                have hb_eq : b = x := by simpa [hUone] using hbU
                exact hax.trans hb_eq.symm
              · refine ⟨a, wa, ?_, ha, hauniq⟩
                have hax_h : a ≠ x := by simpa [hUone] using hax
                simpa [hUone] using hax_h
            · have hex : ∃ u, u ∈ U ∧ u ≠ x := by
                by_contra h
                push Not at h
                apply hUone
                ext u
                simp only [Finset.mem_singleton]
                constructor
                · exact h u
                · intro hu
                  simpa [hu] using hxU
              obtain ⟨u, huU, hux⟩ := hex
              have hTxy : T.Adj x y := by
                obtain ⟨w⟩ := hconn x hxU u huU
                cases w with
                | nil => exact (hux rfl).elim
                | cons hstep rest =>
                    have hy_eq : _ = y := huniq _ (hTF hstep)
                    simpa [hy_eq] using hstep
              have hyU : y ∈ U := (hT x y hTxy).2
              have huniqT : ∀ z, T.Adj x z → z = y := by
                intro z hz
                exact huniq z (hTF hz)
              let F' : SimpleGraph (Fin k) := F.deleteIncidenceSet x
              let T' : SimpleGraph (Fin k) := T.deleteIncidenceSet x
              let U' : Finset (Fin k) := U.erase x
              have hF' : F'.IsAcyclic := hF.anti (SimpleGraph.deleteIncidenceSet_le F x)
              have hTF' : T' ≤ F' := by
                intro a b hab
                have hab' := (SimpleGraph.deleteIncidenceSet_adj).mp hab
                exact (SimpleGraph.deleteIncidenceSet_adj).mpr
                  ⟨hTF hab'.1, hab'.2.1, hab'.2.2⟩
              have hT' : ∀ i j, T'.Adj i j → i ∈ U' ∧ j ∈ U' := by
                intro a b hab
                have hab' := (SimpleGraph.deleteIncidenceSet_adj).mp hab
                have habU := hT a b hab'.1
                refine ⟨Finset.mem_erase.mpr ⟨hab'.2.1, habU.1⟩,
                  Finset.mem_erase.mpr ⟨hab'.2.2, habU.2⟩⟩
              have hconn' : ∀ a ∈ U', ∀ b ∈ U', T'.Reachable a b :=
                core_delete_leaf_reachable hT hconn hxU hyU hTxy huniqT
              have hne' : F' ≠ T' := by
                intro hEq
                apply hne
                have hFeq := eq_edge_sup_deleteIncidenceSet_of_leaf hxyadj huniq
                have hTeq := eq_edge_sup_deleteIncidenceSet_of_leaf hTxy huniqT
                rw [hFeq, hTeq]
                change SimpleGraph.edge x y ⊔ F' = SimpleGraph.edge x y ⊔ T'
                rw [hEq]
              obtain ⟨z, w, hzU', hzw, huniq'⟩ :=
                ih U'.card (by rw [Finset.card_erase_of_mem hxU]; omega)
                  (U := U') (F := F') (T := T') rfl hF' hTF' hT' hconn' hne'
              have hzw' := (SimpleGraph.deleteIncidenceSet_adj).mp hzw
              have hzx : z ≠ x := hzw'.2.1
              have hznotU : z ∉ U := by
                intro hzU
                exact hzU' (Finset.mem_erase.mpr ⟨hzx, hzU⟩)
              refine ⟨z, w, hznotU, hzw'.1, ?_⟩
              intro v hzv
              by_cases hvx : v = x
              · subst v
                have hzy : z = y := huniq z hzv.symm
                exact absurd (hzy ▸ hyU) hznotU
              · have hzw'' := (SimpleGraph.deleteIncidenceSet_adj).mpr
                    ⟨hzv, hzx, hvx⟩
                exact huniq' v hzw''
          · exact ⟨x, y, hxU, hxyadj, huniq⟩
  exact main U.card rfl hF hTF hT hconn hne

/-- Every used vertex outside the core is incident to an edge of the graph
build from the peeling list. -/
lemma used_incident_of_attachValid {J : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hJ : ∀ i j, J.Adj i j → i ∈ U ∧ j ∈ U) :
    ∀ {l : List (Fin k × Fin k)}, AttachValid U l →
      ∀ {v : Fin k}, v ∈ used U l → v ∉ U →
        ∃ w, (attachGraph J l).Adj v w := by
  intro l
  induction l with
  | nil =>
      intro hval v hv hvU
      exact absurd hv hvU
  | cons p rest ih =>
      rcases p with ⟨leaf, parent⟩
      intro hval v hv hvU
      obtain ⟨hleaf, hne, hrest⟩ := hval
      rw [used, Finset.mem_insert, Finset.mem_insert] at hv
      rcases hv with rfl | rfl | hvrest
      · refine ⟨parent, ?_⟩
        rw [attachGraph, SimpleGraph.sup_adj]
        exact Or.inl (by simp [SimpleGraph.edge_adj, hne])
      · refine ⟨leaf, ?_⟩
        rw [attachGraph, SimpleGraph.sup_adj]
        exact Or.inl (by simp [SimpleGraph.edge_adj, hne.symm])

      · obtain ⟨w, hw⟩ := ih hrest hvrest hvU
        refine ⟨w, ?_⟩
        rw [attachGraph, SimpleGraph.sup_adj]
        exact Or.inr hw

/-- Every forest `F` containing a connected core `T` on `U` can be obtained
from `T` by a valid sequence of leaf attachments. -/
lemma exists_attach_list_of_forest {F T : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hF : F.IsAcyclic) (hTF : T ≤ F)
    (hT : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U)
    (hconn : ∀ i ∈ U, ∀ j ∈ U, T.Reachable i j) :
    ∃ l, AttachValid U l ∧ attachGraph T l = F := by
  classical
  have main : ∀ n, ∀ {F T : SimpleGraph (Fin k)} {U : Finset (Fin k)},
      F.edgeSet.ncard = n → F.IsAcyclic → T ≤ F →
      (∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U) →
      (∀ i ∈ U, ∀ j ∈ U, T.Reachable i j) →
      ∃ l, AttachValid U l ∧ attachGraph T l = F := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro F T U hcard hF hTF hT hconn
        by_cases hEq : F = T
        · subst hEq
          exact ⟨[], trivial, rfl⟩
        · have hne : F ≠ T := hEq
          obtain ⟨x, y, hxU, hxy, huniq⟩ :=
            exists_leaf_outside_of_ne hF hTF hT hconn hne
          let F' : SimpleGraph (Fin k) := F.deleteIncidenceSet x
          have hF' : F'.IsAcyclic := hF.anti (SimpleGraph.deleteIncidenceSet_le F x)
          have hTF' : T ≤ F' := by
            intro a b hab
            have habU := hT a b hab
            exact (SimpleGraph.deleteIncidenceSet_adj).mpr
              ⟨hTF hab, by intro h; apply hxU; rw [← h]; exact habU.1,
                by intro h; apply hxU; rw [← h]; exact habU.2⟩
          have hlt : F'.edgeSet.ncard < F.edgeSet.ncard := by
            apply Set.ncard_lt_ncard
            constructor
            · intro e he
              exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteIncidenceSet_le F x) he
            · intro hsub
              have hmem : s(x, y) ∈ F'.edgeSet := by
                apply hsub
                exact (by simpa using hxy)
              have hadj : F'.Adj x y := by simpa using hmem
              exact (SimpleGraph.deleteIncidenceSet_adj).mp hadj |>.2.1 rfl
            · exact Set.toFinite _
          obtain ⟨l, hval, hgraph⟩ :=
            ih F'.edgeSet.ncard (by simpa [hcard] using hlt) (F := F') (T := T) (U := U) rfl hF' hTF' hT hconn
          have hxnot : x ∉ used U l := by
            intro hxused
            obtain ⟨w, hw⟩ := used_incident_of_attachValid hT hval hxused hxU
            have hw' : F'.Adj x w := by simpa [hgraph] using hw
            exact (SimpleGraph.deleteIncidenceSet_adj).mp hw' |>.2.1 rfl
          refine ⟨(x, y) :: l, ⟨hxnot, hxy.ne, hval⟩, ?_⟩
          rw [attachGraph, hgraph]
          exact (eq_edge_sup_deleteIncidenceSet_of_leaf hxy huniq).symm
  exact main F.edgeSet.ncard rfl hF hTF hT hconn

/-- A valid attach list adds exactly one new edge per step. -/
lemma ncard_edgeSet_attachGraph {J : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hJ : ∀ i j, J.Adj i j → i ∈ U ∧ j ∈ U) :
    ∀ {l : List (Fin k × Fin k)}, AttachValid U l →
      (attachGraph J l).edgeSet.ncard = J.edgeSet.ncard + l.length := by
  intro l
  induction l with
  | nil => intro _; simp [attachGraph]
  | cons p rest ih =>
      rcases p with ⟨leaf, parent⟩
      intro hval
      obtain ⟨hleaf, hne, hrest⟩ := hval
      have ih' := ih hrest
      have hnotmem : s(leaf, parent) ∉ (attachGraph J rest).edgeSet := by
        intro hm
        have hadj : (attachGraph J rest).Adj leaf parent := by simpa using hm
        have hno := not_adj_of_not_mem_used hJ hrest hleaf parent
        exact hno.2 hadj
      have hset : (attachGraph J ((leaf, parent) :: rest)).edgeSet =
          insert s(leaf, parent) (attachGraph J rest).edgeSet := by
        rw [attachGraph, SimpleGraph.edgeSet_sup,
          SimpleGraph.edgeSet_edge_of_ne hne]
        ext e
        simp [Set.mem_insert_iff, or_comm]
      rw [hset, Set.ncard_insert_of_notMem hnotmem, ih']
      simp
      omega
/-- A bijection of connected components induced by equal reachability
relations. -/
def connectedComponentEquivOfReachableEq {F G : SimpleGraph (Fin k)}
    (h : F.Reachable = G.Reachable) :
    F.ConnectedComponent ≃ G.ConnectedComponent where
  toFun := Quot.lift (fun v => G.connectedComponentMk v) (by
    intro a b hab
    apply SimpleGraph.ConnectedComponent.sound
    rw [← h]
    exact hab)
  invFun := Quot.lift (fun v => F.connectedComponentMk v) (by
    intro a b hab
    apply SimpleGraph.ConnectedComponent.sound
    rw [h]
    exact hab)
  left_inv := by
    intro c
    induction c using Quot.inductionOn with
    | _ v => rfl
  right_inv := by
    intro c
    induction c using Quot.inductionOn with
    | _ v => rfl

lemma graphRank_eq_of_reachable_eq {F G : SimpleGraph (Fin k)}
    (h : F.Reachable = G.Reachable) : graphRank F = graphRank G := by
  have hcard : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr (connectedComponentEquivOfReachableEq h)
  unfold graphRank
  rw [hcard]

lemma graphRank_eq_edgeSet_ncard_of_acyclic {F : SimpleGraph (Fin k)} (hF : F.IsAcyclic) :
    graphRank F = F.edgeSet.ncard :=
  graphRank_eq_ncard_edgeSet_of_acyclic hF
/-- Inducing on a set containing the support does not change the number of
edges (version stated with `Set.ncard`). -/
lemma ncard_edgeSet_induce_of_support_subset {T : SimpleGraph (Fin k)} {s : Set (Fin k)}
    (hs : T.support ⊆ s) :
    (T.induce s).edgeSet.ncard = T.edgeSet.ncard := by
  classical
  let f : s → Fin k := Subtype.val
  have hinj : Function.Injective (Sym2.map f) :=
    Sym2.map.injective Subtype.val_injective
  have himage : Sym2.map f '' (T.induce s).edgeSet = T.edgeSet := by
    ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
          have hab : (T.induce s).Adj a b := by simpa using he'
          have hTab : T.Adj a.val b.val := by simpa using hab
          exact by simpa using hTab
    · intro he
      induction e using Sym2.ind with
      | _ a b =>
          have hab : T.Adj a b := by simpa using he
          have ha : a ∈ s := hs (by rw [SimpleGraph.mem_support]; exact ⟨b, hab⟩)
          have hb : b ∈ s := hs (by rw [SimpleGraph.mem_support]; exact ⟨a, hab.symm⟩)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
          · have : (T.induce s).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by simpa using hab
            simpa using this
          · simp [f]
  calc
    (T.induce s).edgeSet.ncard
        = (Sym2.map f '' (T.induce s).edgeSet).ncard :=
          (Set.ncard_image_of_injective _ hinj).symm
    _ = T.edgeSet.ncard := by rw [himage]
lemma attachGraph_eq_sup_of_le {J T : SimpleGraph (Fin k)} (hTJ : T ≤ J) :
    ∀ l : List (Fin k × Fin k), attachGraph J l = J ⊔ attachGraph T l := by
  intro l
  induction l with
  | nil => simp [attachGraph, sup_eq_left.mpr hTJ]
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      rw [attachGraph, attachGraph, ih]
      simp [sup_assoc, sup_comm, sup_left_comm]
end CoreGraphTheory

end UniformTuran
