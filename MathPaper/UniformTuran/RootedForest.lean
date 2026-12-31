import MathPaper.UniformTuran.LeafIntegral

/-!
# Rooted forests and the core-extension estimate

A list of pairs `(leaf, parent)` in peeling order records a forest whose
vertices outside a core set `U` are successively removed as leaves.  Using
`leaf_bound`/`leaf_bound_first` once per pair gives the core-extension
estimate `Pr(E_G ∩ E) ≤ M^s Pr(E_J ∩ E)` for these rooted forests.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

section Rooted

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The vertex set obtained from `U` by adding all leaves of the list. -/
def used (U : Finset (Fin k)) : List (Fin k × Fin k) → Finset (Fin k)
  | [] => U
  | (leaf, parent) :: l => insert leaf (insert parent (used U l))

/-- A valid peeling list: each `(leaf,parent)` has a fresh leaf and a parent
that is already present in the remaining rooted forest. -/
def AttachValid (U : Finset (Fin k)) : List (Fin k × Fin k) → Prop
  | [] => True
  | (leaf, parent) :: l => leaf ∉ used U l ∧ leaf ≠ parent ∧ AttachValid U l

/-- The graph obtained by adding the listed leaf edges to `J`. -/
noncomputable def attachGraph (J : SimpleGraph (Fin k)) :
    List (Fin k × Fin k) → SimpleGraph (Fin k)
  | [] => J
  | (leaf, parent) :: l => SimpleGraph.edge leaf parent ⊔ attachGraph J l

lemma not_adj_of_not_mem_used {J : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hJ : ∀ i j, J.Adj i j → i ∈ U ∧ j ∈ U) :
    ∀ {l : List (Fin k × Fin k)}, AttachValid U l →
      ∀ {j : Fin k}, j ∉ used U l →
        ∀ i : Fin k, ¬ (attachGraph J l).Adj i j ∧ ¬ (attachGraph J l).Adj j i := by
  intro l
  induction l with
  | nil =>
      intro _ j hj i
      constructor
      · intro hij
        exact hj (hJ i j hij).2
      · intro hji
        exact hj (hJ j i hji).1
  | cons p l ih =>
      rcases p with ⟨leaf, parent⟩
      intro hval j hj i
      obtain ⟨hleaf, hne, htail⟩ := hval
      rw [used, Finset.mem_insert, Finset.mem_insert, not_or, not_or] at hj
      obtain ⟨hjne, hjnep, hj⟩ := hj
      have hrest := ih htail (j := j) hj i
      constructor
      · intro h
        rw [attachGraph] at h
        have h' : (SimpleGraph.edge leaf parent).Adj i j ∨
            (attachGraph J l).Adj i j := by simpa using h
        rcases h' with he | hr
        · rw [SimpleGraph.edge_adj] at he
          rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hjnep rfl
          · exact hjne rfl
        · exact hrest.1 hr
      · intro h
        rw [attachGraph] at h
        have h' : (SimpleGraph.edge leaf parent).Adj j i ∨
            (attachGraph J l).Adj j i := by simpa using h
        rcases h' with he | hr
        · rw [SimpleGraph.edge_adj] at he
          rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hjne rfl
          · exact hjnep rfl
        · exact hrest.2 hr

lemma graphEvent_indep_of_isolated {R : PairRelations k γ}
    {H : SimpleGraph (Fin k)} {j : Fin k}
    (hnot : ∀ i, ¬ H.Adj i j ∧ ¬ H.Adj j i) :
    IndepOfCoord j (fun c => GraphEvent R H c) := by
  intro r b b'
  have hval : ∀ (t : Fin k) (ht : t ≠ j) (x : γ),
      splitCoord j (r, x) t = r ⟨t, ht⟩ := by
    intro t ht x
    dsimp [splitCoord]
    rw [dif_neg ht]
  constructor
  · intro h i j' hij hadj
    have hne_i : i ≠ j := by
      intro hji; subst hji; exact (hnot j').2 hadj
    have hne_j : j' ≠ j := by
      intro hjj; subst hjj; exact (hnot i).1 hadj
    have hi := hval i hne_i b
    have hj := hval j' hne_j b
    have hi' := hval i hne_i b'
    have hj' := hval j' hne_j b'
    have := h i j' hij hadj
    rw [hi, hj] at this
    rw [hi', hj']
    exact this
  · intro h i j' hij hadj
    have hne_i : i ≠ j := by
      intro hji; subst hji; exact (hnot j').2 hadj
    have hne_j : j' ≠ j := by
      intro hjj; subst hjj; exact (hnot i).1 hadj
    have hi := hval i hne_i b
    have hj := hval j' hne_j b
    have hi' := hval i hne_i b'
    have hj' := hval j' hne_j b'
    have := h i j' hij hadj
    rw [hi', hj'] at this
    rw [hi, hj]
    exact this

/-- Independence of all coordinates in a set. -/
def IndepOfSet (U : Finset (Fin k)) (E : (Fin k → γ) → Prop) : Prop :=
  ∀ c d : Fin k → γ, (∀ t ∈ U, c t = d t) → (E c ↔ E d)

lemma subset_used (U : Finset (Fin k)) : ∀ l : List (Fin k × Fin k), U ⊆ used U l
  | [] => fun _ h => h
  | _ :: l => fun _ h => by
      simp only [used, Finset.mem_insert]
      exact Or.inr (Or.inr (subset_used U l h))

section PeelList

variable {k : ℕ}

/-- Local copy of the forest-leaf lemma (kept here so that this file only
depends on `LeafIntegral`). -/
lemma exists_leaf_of_isAcyclic_local {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic)
    (hne : H.edgeSet.Nonempty) :
    ∃ (x y : Fin k), x ≠ y ∧ H.Adj x y ∧ ∀ z : Fin k, H.Adj x z → z = y := by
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
      obtain ⟨x, hxdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
      obtain ⟨y, hxy, hyuniq⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hxdeg
      have hxH : H.Adj x.val y.val :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C x.2 y.2).mp hxy
      refine ⟨x.val, y.val, hxH.ne, hxH, ?_⟩
      intro z hxz
      have hzC : z ∈ C := by
        have h1 : H.connectedComponentMk z = H.connectedComponentMk x.val :=
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (G := H) hxz).symm
        exact h1.trans x.2
      have hxz' : Gc.Adj x ⟨z, hzC⟩ :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C x.2 hzC).mpr hxz
      have hy := hyuniq ⟨z, hzC⟩ hxz'
      exact congrArg Subtype.val hy

lemma sup_edge_deleteEdges_eq_of_adj {H : SimpleGraph (Fin k)} {x y : Fin k}
    (hxy : H.Adj x y) :
    H.deleteEdges ({s(x, y)} : Set (Sym2 (Fin k))) ⊔ SimpleGraph.edge x y = H := by
  classical
  ext a b
  rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (⟨hab, hnot⟩ | he)
    · exact hab
    · rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  · intro hab
    by_cases hp : s(a, b) = s(x, y)
    · right
      exact ⟨Sym2.eq_iff.mp hp, hab.ne⟩
    · left
      exact ⟨hab, by simpa [hp]⟩

/-- Every finite forest is `attachGraph ⊥ l` for a valid peel list `l`. -/
theorem exists_peel_list_of_isAcyclic {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic) :
    ∃ l : List (Fin k × Fin k), AttachValid ∅ l ∧ attachGraph ⊥ l = H ∧
      ∀ v ∈ used ∅ l, ∃ w : Fin k, H.Adj v w := by
  classical
  let P : ℕ → Prop := fun n => ∀ H : SimpleGraph (Fin k), H.edgeSet.ncard = n →
    H.IsAcyclic → ∃ l : List (Fin k × Fin k), AttachValid ∅ l ∧ attachGraph ⊥ l = H ∧
      ∀ v ∈ used ∅ l, ∃ w : Fin k, H.Adj v w
  have key : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro H hn hH
        by_cases hne : H.edgeSet.Nonempty
        · obtain ⟨x, y, hxyne, hxy, huniq⟩ :=
            exists_leaf_of_isAcyclic_local hH hne
          let H' : SimpleGraph (Fin k) :=
            H.deleteEdges ({s(x, y)} : Set (Sym2 (Fin k)))
          have hH' : H'.IsAcyclic := hH.anti (SimpleGraph.deleteEdges_le _)
          have hssub : H'.edgeSet ⊂ H.edgeSet := by
            refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro e he
              rw [SimpleGraph.edgeSet_deleteEdges] at he
              exact he.1
            · intro hEq
              have heH : s(x, y) ∈ H.edgeSet := by
                simpa [SimpleGraph.mem_edgeSet] using hxy
              have heH' : s(x, y) ∈ H'.edgeSet := by
                rw [hEq]; exact heH
              rw [SimpleGraph.edgeSet_deleteEdges] at heH'
              exact heH'.2 (by simp)
          have hlt : H'.edgeSet.ncard < n := by
            rw [← hn]
            exact Set.ncard_lt_ncard hssub (Set.toFinite _)
          obtain ⟨l, hval, hgraph, hvert⟩ := ih H'.edgeSet.ncard hlt H' rfl hH'
          have hxnot : x ∉ used ∅ l := by
            intro hx
            obtain ⟨w, hxw⟩ := hvert x hx
            have hxwH : H.Adj x w := by
              exact (SimpleGraph.deleteEdges_le _ hxw)
            have hw : w = y := huniq w hxwH
            subst w
            simp [H', SimpleGraph.deleteEdges_adj] at hxw
          refine ⟨(x, y) :: l, ?_, ?_, ?_⟩
          · show x ∉ used ∅ l ∧ x ≠ y ∧ AttachValid ∅ l
            exact ⟨hxnot, hxyne, hval⟩
          · show SimpleGraph.edge x y ⊔ attachGraph ⊥ l = H
            rw [hgraph]
            rw [sup_comm]
            exact sup_edge_deleteEdges_eq_of_adj hxy
          · intro v hv
            rw [show used ∅ ((x, y) :: l) = insert x (insert y (used ∅ l)) by rfl] at hv
            rw [Finset.mem_insert, Finset.mem_insert] at hv
            rcases hv with rfl | rfl | hv
            · exact ⟨y, hxy⟩
            · exact ⟨x, hxy.symm⟩
            · have hmem : v ∈ used ∅ l := hv
              obtain ⟨w, hw⟩ := hvert v hmem
              refine ⟨w, ?_⟩
              exact SimpleGraph.deleteEdges_le _ hw
        · -- no edges: the empty graph
          have hempty : H = ⊥ := by
            apply SimpleGraph.ext
            funext a b
            apply propext
            constructor
            · intro hab
              exact absurd ⟨s(a, b), by simpa [SimpleGraph.mem_edgeSet] using hab⟩ hne
            · intro hab
              simp at hab
          subst hempty
          refine ⟨[], trivial, rfl, ?_⟩
          simp [used]
  exact key H.edgeSet.ncard H rfl hH


end PeelList

lemma indepOfCoord_of_indepOfSet {U : Finset (Fin k)} {E : (Fin k → γ) → Prop}
    {j : Fin k} (hj : j ∉ U) (hE : IndepOfSet U E) :
    IndepOfCoord j E := by
  intro r b b'
  apply hE
  intro t ht
  have htj : t ≠ j := fun h => hj (h ▸ ht)
  dsimp [splitCoord]
  rw [dif_neg htj, dif_neg htj]

lemma graphEvent_edge_sup {R : PairRelations k γ} {leaf parent : Fin k}
    (hne : leaf ≠ parent) (H : SimpleGraph (Fin k)) (c : Fin k → γ) :
    GraphEvent R (SimpleGraph.edge leaf parent ⊔ H) c
      ↔ ((if leaf < parent then BadEdge R leaf parent c
            else BadEdge R parent leaf c) ∧ GraphEvent R H c) := by
  constructor
  · intro h
    have hH : GraphEvent R H c := by
      intro i j hij hadj
      exact h i j hij (by simp [hadj])
    refine ⟨?_, hH⟩
    by_cases hlp : leaf < parent
    · rw [if_pos hlp]
      exact h leaf parent hlp (by simp [SimpleGraph.edge_adj, hne])
    · have hpl : parent < leaf := lt_of_le_of_ne (le_of_not_gt hlp) (Ne.symm hne)
      rw [if_neg hlp]
      have hedge : (SimpleGraph.edge leaf parent).Adj parent leaf := by
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm hne⟩
      have hsupadj : (SimpleGraph.edge leaf parent ⊔ H).Adj parent leaf := by
        simp [hedge]
      exact h parent leaf hpl hsupadj
  · rintro ⟨hbad, hH⟩ i j hij hadj
    have hsup : (SimpleGraph.edge leaf parent).Adj i j ∨ H.Adj i j := by
      simpa using hadj
    rcases hsup with he | hh
    · rw [SimpleGraph.edge_adj] at he
      rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst i
        subst j
        by_cases hlp : leaf < parent
        · simpa [hlp] using hbad
        · exact absurd hij hlp
      · subst i
        subst j
        by_cases hlp : leaf < parent
        · exact absurd hlp (not_lt_of_gt hij)
        · simpa [hlp] using hbad
    · exact hH i j hij hh

/-- Core-extension estimate for rooted forests: if `E` depends only on
coordinates in `U`, and all leaf edges are valid, then
`Pr(E_G ∩ E) ≤ M^{#leaves} Pr(E_J ∩ E)`. -/
theorem core_extension_rooted
    [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {J : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hJ : ∀ i j, J.Adj i j → i ∈ U ∧ j ∈ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {E : (Fin k → γ) → Prop} [DecidablePred E] (hE : IndepOfSet U E)
    {l : List (Fin k × Fin k)} (hval : AttachValid U l) :
    eventProb μ (fun c => GraphEvent R (attachGraph J l) c ∧ E c)
      ≤ M ^ l.length * eventProb μ (fun c => GraphEvent R J c ∧ E c) := by
  classical
  induction l with
  | nil =>
      simp [attachGraph]
      exact le_rfl
  | cons p tail ih =>
      rcases p with ⟨leaf, parent⟩
      obtain ⟨hfresh, hne, hvalid⟩ := hval
      have hleafU : leaf ∉ U := fun h => hfresh (subset_used U tail h)
      have hEind : IndepOfCoord leaf E := indepOfCoord_of_indepOfSet hleafU hE
      have hIsol := not_adj_of_not_mem_used (J := J) (U := U) hJ hvalid hfresh
      have hGind := graphEvent_indep_of_isolated (R := R)
        (H := attachGraph J tail) (j := leaf) hIsol
      have hEmix : IndepOfCoord leaf
          (fun c => GraphEvent R (attachGraph J tail) c ∧ E c) := by
        intro r b b'
        constructor
        · rintro ⟨hg, he⟩
          exact ⟨(hGind r b b').mp hg, (hEind r b b').mp he⟩
        · rintro ⟨hg, he⟩
          exact ⟨(hGind r b b').mpr hg, (hEind r b b').mpr he⟩
      have hEqEvent : (fun c => GraphEvent R
          (attachGraph J ((leaf, parent) :: tail)) c ∧ E c)
      = fun c => ((if leaf < parent then BadEdge R leaf parent c
              else BadEdge R parent leaf c)
            ∧ (GraphEvent R (attachGraph J tail) c ∧ E c)) := by
        funext c
        apply propext
        rw [attachGraph, graphEvent_edge_sup hne]
        constructor
        · rintro ⟨⟨a, b⟩, e⟩
          exact ⟨a, b, e⟩
        · rintro ⟨a, b, e⟩
          exact ⟨⟨a, b⟩, e⟩
      have hbase : eventProb μ (fun c =>
          (if leaf < parent then BadEdge R leaf parent c
              else BadEdge R parent leaf c)
            ∧ (GraphEvent R (attachGraph J tail) c ∧ E c))
          ≤ M * eventProb μ (fun c =>
              GraphEvent R (attachGraph J tail) c ∧ E c) := by
        by_cases hlt : leaf < parent
        · have hbound : ∀ a : γ, μ a ≠ 0 →
              fcond μ R leaf parent parent a ≤ M :=
            fun a ha => hM leaf parent parent hlt (Or.inr rfl) a ha
          have h := leaf_bound_first hμ R hne hEmix hbound
          simpa [hlt] using h
        · have hple : parent < leaf := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
          have hbound : ∀ a : γ, μ a ≠ 0 →
              fcond μ R parent leaf parent a ≤ M :=
            fun a ha => hM parent leaf parent hple (Or.inl rfl) a ha
          have h := leaf_bound hμ R (Ne.symm hne) hEmix hbound
          simpa [hlt] using h
      have hIH := ih hvalid
      have hpow : M * (M ^ tail.length *
          eventProb μ (fun c => GraphEvent R J c ∧ E c))
          = M ^ (tail.length + 1) *
            eventProb μ (fun c => GraphEvent R J c ∧ E c) := by
        rw [pow_succ']; ring
      calc
        eventProb μ (fun c => GraphEvent R
            (attachGraph J ((leaf, parent) :: tail)) c ∧ E c)
            = eventProb μ (fun c => ((if leaf < parent then BadEdge R leaf parent c
                else BadEdge R parent leaf c)
              ∧ (GraphEvent R (attachGraph J tail) c ∧ E c))) :=
            eventProb_congr (fun c => by rw [congrFun hEqEvent c])
        _ ≤ M * eventProb μ (fun c =>
              GraphEvent R (attachGraph J tail) c ∧ E c) := hbase
        _ ≤ M * (M ^ tail.length *
              eventProb μ (fun c => GraphEvent R J c ∧ E c)) :=
            mul_le_mul_of_nonneg_left hIH hM0
        _ = M ^ (tail.length + 1) *
              eventProb μ (fun c => GraphEvent R J c ∧ E c) := hpow
        _ = M ^ (((leaf, parent) :: tail).length) *
              eventProb μ (fun c => GraphEvent R J c ∧ E c) := by rfl


lemma adj_vertices_mem_used_attachGraph_bot :
    ∀ (l : List (Fin k × Fin k)) {i j : Fin k},
      (attachGraph (⊥ : SimpleGraph (Fin k)) l).Adj i j →
        i ∈ used (∅ : Finset (Fin k)) l ∧ j ∈ used (∅ : Finset (Fin k)) l := by
  intro l
  induction l with
  | nil =>
      intro i j h
      simp [attachGraph] at h
  | cons p tail ih =>
      rcases p with ⟨x, y⟩
      intro i j h
      rw [attachGraph] at h
      have h' : (SimpleGraph.edge x y).Adj i j ∨
          (attachGraph (⊥ : SimpleGraph (Fin k)) tail).Adj i j := by
        simpa using h
      rcases h' with he | ht
      · rw [SimpleGraph.edge_adj] at he
        rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [used]
        · constructor <;> simp [used]
      · have htail := ih ht
        have hsub : used (∅ : Finset (Fin k)) tail ⊆
            used (∅ : Finset (Fin k)) ((x, y) :: tail) := by
          intro v hv
          show v ∈ insert x (insert y (used (∅ : Finset (Fin k)) tail))
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
        constructor
        · exact hsub htail.1
        · exact hsub htail.2

lemma ncard_edgeSet_attachGraph_bot (l : List (Fin k × Fin k)) :
    ∀ (hval : AttachValid (∅ : Finset (Fin k)) l),
      (attachGraph (⊥ : SimpleGraph (Fin k)) l).edgeSet.ncard = l.length := by
  induction l with
  | nil =>
      intro _
      simp [attachGraph]
  | cons p tail ih =>
      rcases p with ⟨x, y⟩
      intro hval
      obtain ⟨hfresh, hne, htail⟩ := hval
      let T : SimpleGraph (Fin k) := attachGraph (⊥ : SimpleGraph (Fin k)) tail
      have hnot : s(x, y) ∉ T.edgeSet := by
        intro he
        have hadj : T.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using he
        have hxmem := (adj_vertices_mem_used_attachGraph_bot tail hadj).1
        exact hfresh hxmem
      have hset : (attachGraph (⊥ : SimpleGraph (Fin k)) ((x, y) :: tail)).edgeSet
          = insert s(x, y) T.edgeSet := by
        rw [attachGraph, SimpleGraph.edgeSet_sup,
          SimpleGraph.edgeSet_edge_of_ne hne]
        rfl
      rw [hset, Set.ncard_insert_of_notMem hnot, ih htail]
      simp [T]

/-- Forest core bound: a forest `H` with `s` edges has
`p(H) ≤ M^s` whenever all conditional bad probabilities are at most `M`. -/
theorem pGraph_le_pow_of_acyclic [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    ∃ l : List (Fin k × Fin k), AttachValid ∅ l ∧ attachGraph ⊥ l = H ∧
      pGraph μ R H ≤ M ^ H.edgeSet.ncard := by
  classical
  obtain ⟨l, hval, hgraph, -⟩ := exists_peel_list_of_isAcyclic hH
  have hJ : ∀ i j, (⊥ : SimpleGraph (Fin k)).Adj i j → i ∈ (∅ : Finset (Fin k)) ∧
      j ∈ (∅ : Finset (Fin k)) := by
    intro i j h
    simpa using h
  have hE : IndepOfSet (∅ : Finset (Fin k)) (fun _ : Fin k → γ => True) := by
    intro c d _
    constructor <;> intro _ <;> trivial
  have h := core_extension_rooted (k := k) (γ := γ) (R := R)
    hμ hJ hM0 hM hE hval
  rw [hgraph] at h
  have hleft : eventProb μ (fun c => GraphEvent R H c ∧ True)
      = pGraph μ R H := by
    unfold pGraph
    apply eventProb_congr
    intro c
    simp
  have hright : eventProb μ (fun c => GraphEvent R (⊥ : SimpleGraph (Fin k)) c ∧ True)
      = 1 := by
    have hb := pGraph_bot (k := k) hμ R
    unfold pGraph at hb
    simpa using hb
  rw [hleft, hright, mul_one] at h
  have hlen : H.edgeSet.ncard = l.length := by
    rw [← hgraph]
    exact ncard_edgeSet_attachGraph_bot l hval
  rw [← hlen] at h
  exact ⟨l, hval, hgraph, h⟩

lemma eventProb_graphEvent_anti {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    {R : PairRelations k γ} {H K : SimpleGraph (Fin k)} (hHK : H ≤ K)
    {E : (Fin k → γ) → Prop} [DecidablePred E] :
    eventProb μ (fun c => GraphEvent R K c ∧ E c)
      ≤ eventProb μ (fun c => GraphEvent R H c ∧ E c) := by
  apply eventProb_mono hμ
  intro c hc
  exact ⟨graphEvent_mono hHK hc.1, hc.2⟩

/-- Core extension for any graph `G` that contains `attachGraph J l`:
`Pr(E_G ∩ E) ≤ M^{|l|} Pr(E_J ∩ E)`. -/
theorem core_extension_of_le [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {J G : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hJ : ∀ i j, J.Adj i j → i ∈ U ∧ j ∈ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {E : (Fin k → γ) → Prop} [DecidablePred E] (hE : IndepOfSet U E)
    {l : List (Fin k × Fin k)} (hval : AttachValid U l)
    (hle : attachGraph J l ≤ G) :
    eventProb μ (fun c => GraphEvent R G c ∧ E c)
      ≤ M ^ l.length * eventProb μ (fun c => GraphEvent R J c ∧ E c) := by
  have h1 := eventProb_graphEvent_anti hμ.1 hle (R := R) (E := E)
  have h2 := core_extension_rooted hμ hJ hM0 hM hE hval
  exact h1.trans h2

/-- One-edge core extension: adding an edge from a fresh vertex `x` to a core
vertex `y` costs a factor `M`. -/
theorem core_extension_one_edge [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {J : SimpleGraph (Fin k)} {U : Finset (Fin k)} {x y : Fin k}
    (hJ : ∀ i j, J.Adj i j → i ∈ U ∧ j ∈ U)
    (hx : x ∉ U) (hxy : x ≠ y)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {E : (Fin k → γ) → Prop} [DecidablePred E] (hE : IndepOfSet U E) :
    eventProb μ (fun c => GraphEvent R (attachGraph J [(x, y)]) c ∧ E c)
      ≤ M * eventProb μ (fun c => GraphEvent R J c ∧ E c) := by
  have hval : AttachValid U [(x, y)] := ⟨hx, hxy, trivial⟩
  have h := core_extension_rooted hμ hJ hM0 hM hE hval
  simpa using h

end Rooted

end UniformTuran
