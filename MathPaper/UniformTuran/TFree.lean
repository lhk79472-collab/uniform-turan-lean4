import MathPaper.UniformTuran.TFreeOrder
import MathPaper.UniformTuran.Extension

/-!
# Assembling the `T_{q+1}`-free part

Auxiliary order and symmetry facts for the transitive-tournament argument.
-/

namespace UniformTuran

open Finset

lemma AuxArc_symm_of_layer_ne {k : ℕ} {γ : Type*} [DecidableEq γ]
    (hk : 0 < k) (R : PairRelations k γ) {x y : Fin (k - 1) × γ}
    (hne : x.1 ≠ y.1) : AuxArc hk R x y ↔ AuxArc hk R y x := by
  unfold AuxArc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [if_pos (le_of_lt hlt), if_neg (not_le_of_gt hlt)]
  · rw [if_neg (not_le_of_gt hgt), if_pos (le_of_lt hgt)]

lemma tfreeOrder_layer_le_of_vertex_lt {β : Type*} [Fintype β] [DecidableEq β] (k q : ℕ)
    (layer : β → Fin (k - 1)) (C : β → Fin (q + 1)) {u v : β}
    (h : @LT.lt _ (tfreeOrder β k q layer C).toLT
      (Sum.inl u : β ⊕ Fin (k - 2)) (Sum.inl v)) :
    (layer u).val ≤ (layer v).val := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := tfreeOrder β k q layer C
  have hle : ((coreSet β k).filter (fun z => z < (Sum.inl u : β ⊕ Fin (k - 2)))).card
      ≤ ((coreSet β k).filter (fun z => z < (Sum.inl v : β ⊕ Fin (k - 2)))).card := by
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 h⟩
  rw [tfreeOrder_core_count k q layer C u, tfreeOrder_core_count k q layer C v] at hle
  exact hle

private lemma tfree_color_le_contra {W N t cu cv eu ev : ℕ} (hN : 0 < N) (hev : ev < N)
    (hcv : cv < cu)
    (h : (2 * t * W + cu) * N + eu < (2 * t * W + cv) * N + ev) : False := by
  have hA : 2 * t * W + cv + 1 ≤ 2 * t * W + cu := by omega
  have hmul := Nat.mul_le_mul_right N hA
  have hring : (2 * t * W + cv + 1) * N = (2 * t * W + cv) * N + N := by ring
  rw [hring] at hmul
  have h1 : (2 * t * W + cv) * N + ev < (2 * t * W + cv) * N + N :=
    Nat.add_lt_add_left hev _
  have hchain : (2 * t * W + cv) * N + ev < (2 * t * W + cu) * N + eu := by
    refine lt_of_lt_of_le h1 ?_
    refine le_trans hmul ?_
    exact Nat.le_add_right _ _
  exact (lt_irrefl _ (lt_trans h hchain))

/-- In the same layer, the `tfreeOrder` comparison of two graph vertices
agrees with the comparison of their colour indices. -/
lemma tfreeOrder_same_layer_color_le {β : Type*} [Fintype β] [DecidableEq β] (k q : ℕ)
    (layer : β → Fin (k - 1)) (C : β → Fin (q + 1)) {u v : β}
    (hl : (layer u).val = (layer v).val)
    (h : @LT.lt _ (tfreeOrder β k q layer C).toLT
      (Sum.inl u : β ⊕ Fin (k - 2)) (Sum.inl v)) :
    (C u).val ≤ (C v).val := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := tfreeOrder β k q layer C
  by_contra hle
  have hcv : (C v).val < (C u).val := by omega
  have h' := h
  rw [tfreeOrder_lt_iff] at h'
  simp only [tfreeRank] at h'
  rw [hl] at h'
  have hN : 0 < Fintype.card β + 1 := Nat.succ_pos _
  have hev : (Fintype.equivFin β v).val < Fintype.card β + 1 := by
    have := (Fintype.equivFin β v).isLt
    omega
  exact tfree_color_le_contra hN hev hcv h'

lemma inl_mem_vertexFace_iff {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ) {u x : β} :
    (Sum.inl u : β ⊕ Fin (k - 2)) ∈ vertexFace β k x ↔ u = x := by
  simp [vertexFace, coreSet]

/-- A facet of `suspensionEdge k u v` equals a vertex-face exactly when the
deleted vertex is one of the two graph endpoints. -/
lemma erase_vertexFace_iff {k : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    [LinearOrder (β ⊕ Fin (k - 2))] {u v : β} (huv : u ≠ v)
    (heuv : (suspensionEdge k u v).card = k) (i : Fin k) (x : β) :
    (suspensionEdge k u v).erase ((suspensionEdge k u v).orderEmbOfFin heuv i)
        = vertexFace β k x
      ↔ ((suspensionEdge k u v).orderEmbOfFin heuv i = Sum.inl u ∧ x = v) ∨
        ((suspensionEdge k u v).orderEmbOfFin heuv i = Sum.inl v ∧ x = u) := by
  let z := (suspensionEdge k u v).orderEmbOfFin heuv i
  have hzmem : z ∈ suspensionEdge k u v := by
    simpa [z] using Finset.orderEmbOfFin_mem (suspensionEdge k u v) heuv i
  have hzmem' : z ∈ coreSet β k ∪ ({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2))) := by
    simpa [suspensionEdge] using hzmem
  constructor
  · intro hface
    rcases Finset.mem_union.mp hzmem' with hzc | hzp
    · exfalso
      rw [coreSet] at hzc
      rw [Finset.mem_image] at hzc
      obtain ⟨r, -, hr⟩ := hzc
      have hz_eq : z = Sum.inr r := hr.symm
      have hu_in : Sum.inl u ∈ (suspensionEdge k u v).erase z := by
        rw [Finset.mem_erase, hz_eq]
        exact ⟨by simp, by simp [suspensionEdge]⟩
      have hv_in : Sum.inl v ∈ (suspensionEdge k u v).erase z := by
        rw [Finset.mem_erase, hz_eq]
        exact ⟨by simp, by simp [suspensionEdge]⟩
      have hu_in' : (Sum.inl u : β ⊕ Fin (k - 2)) ∈ vertexFace β k x := by
        rw [← hface]
        exact hu_in
      have hv_in' : (Sum.inl v : β ⊕ Fin (k - 2)) ∈ vertexFace β k x := by
        rw [← hface]
        exact hv_in
      have hux : u = x := (inl_mem_vertexFace_iff k).mp hu_in'
      have hvx : v = x := (inl_mem_vertexFace_iff k).mp hv_in'
      exact huv (hux.trans hvx.symm)
    · rw [Finset.mem_insert, Finset.mem_singleton] at hzp
      rcases hzp with hzu | hzv
      · left
        constructor
        · exact hzu
        · have hf : (suspensionEdge k u v).erase (Sum.inl u) = vertexFace β k x := by
            rw [← hzu]
            exact hface
          rw [erase_inl_left huv] at hf
          exact (vertexFace_injective k hf).symm
      · right
        constructor
        · exact hzv
        · have hf : (suspensionEdge k u v).erase (Sum.inl v) = vertexFace β k x := by
            rw [← hzv]
            exact hface
          rw [erase_inl_right huv] at hf
          exact (vertexFace_injective k hf).symm
  · rintro (⟨hz, hxv⟩ | ⟨hz, hxu⟩)
    · subst hxv
      have hzz : (suspensionEdge k u x).orderEmbOfFin heuv i = Sum.inl u := by simpa [z] using hz
      rw [hzz]
      exact erase_inl_left huv
    · subst hxu
      have hzz : (suspensionEdge k x v).orderEmbOfFin heuv i = Sum.inl v := by simpa [z] using hz
      rw [hzz]
      exact erase_inl_right huv

/-- The auxiliary digraph of the projections of an admissible palette is
`T_{q+1}`-free, provided `F` is `(q+1)`-colorable. -/
theorem auxTFree_of_admissible {k q : ℕ} (hk : 2 ≤ k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : Palette k γ) {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (F : SimpleGraph β) (hP : Admissible P (suspension F k))
    (hcolor : F.Colorable (q + 1)) :
    AuxTFree (by omega : 0 < k) (projectionRelations P) (q + 1) := by
  classical
  rw [AuxTFree, HasTransitiveTournament]
  rintro ⟨f, hf_inj, hf_arc⟩
  let C : F.Coloring (Fin (q + 1)) := Classical.choice hcolor
  let layer : β → Fin (k - 1) := fun v => (f (C v)).1
  let a : β → γ := fun v => (f (C v)).2
  letI : LinearOrder (β ⊕ Fin (k - 2)) := tfreeOrder β k q layer C
  have hk0 : 0 < k := by omega
  apply hP
  apply colorable_of_extension hk P F a
  intro e he_mem he
  have hem := he_mem
  simp only [suspension, Finset.mem_filter, Finset.mem_univ, true_and] at hem
  obtain ⟨u, v, huv, hAdj, rfl⟩ := hem
  -- the key: if `inl u < inl v`, use the arc `f (C u) → f (C v)` to get a word
  have key : ∀ {u v : β} (huv : u ≠ v) (hAdj : F.Adj u v)
      (heuv : (suspensionEdge k u v).card = k)
      (hlt : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inl v),
      ∃ w ∈ P.allowed, ∀ (i : Fin k) (x : β),
        (suspensionEdge k u v).erase ((suspensionEdge k u v).orderEmbOfFin heuv i)
          = vertexFace β k x → w i = a x := by
    intro u v huv hAdj heuv hlt
    let e := suspensionEdge k u v
    have hu_mem : (Sum.inl u : β ⊕ Fin (k - 2)) ∈ e := by simp [e, suspensionEdge]
    have hv_mem : (Sum.inl v : β ⊕ Fin (k - 2)) ∈ e := by simp [e, suspensionEdge]
    let iu : Fin k := (e.orderIsoOfFin heuv).symm ⟨Sum.inl u, hu_mem⟩
    let iv : Fin k := (e.orderIsoOfFin heuv).symm ⟨Sum.inl v, hv_mem⟩
    have hiu : e.orderEmbOfFin heuv iu = Sum.inl u := by
      have hh := congrArg Subtype.val ((e.orderIsoOfFin heuv).apply_symm_apply ⟨Sum.inl u, hu_mem⟩)
      change e.orderEmbOfFin heuv iu = Sum.inl u at hh
      exact hh
    have hiv : e.orderEmbOfFin heuv iv = Sum.inl v := by
      have hh := congrArg Subtype.val ((e.orderIsoOfFin heuv).apply_symm_apply ⟨Sum.inl v, hv_mem⟩)
      change e.orderEmbOfFin heuv iv = Sum.inl v at hh
      exact hh
    have hle_val := tfreeOrder_layer_le_of_vertex_lt k q layer C hlt
    have hle_fin : layer u ≤ layer v := by
      rw [Fin.le_def]
      exact hle_val
    have harc : AuxArc hk0 (projectionRelations P) (f (C u)) (f (C v)) := by
      have hclt_or : (C u).val < (C v).val ∨ (C v).val < (C u).val := by
        have hne : C u ≠ C v := C.valid hAdj
        have hne' : (C u).val ≠ (C v).val := by
          intro hEq
          exact hne (Fin.ext hEq)
        omega
      rcases hclt_or with hclt | hcgt
      · exact hf_arc (C u) (C v) (by simpa using hclt)
      · have hlayer_ne : (f (C u)).1 ≠ (f (C v)).1 := by
          intro hEq
          have hcolorle := tfreeOrder_same_layer_color_le k q layer C
            (by simpa [layer] using congrArg Fin.val hEq) hlt
          omega
        have hba := hf_arc (C v) (C u) (by simpa using hcgt)
        exact (AuxArc_symm_of_layer_ne hk0 (projectionRelations P)
          (x := f (C u)) (y := f (C v)) hlayer_ne).mpr hba
    rw [AuxArc, if_pos hle_fin] at harc
    rw [projectionRelations] at harc
    rw [projectionRelation, Finset.mem_image] at harc
    obtain ⟨w, hwP, hww⟩ := harc
    have hiu_val : iu.val = (layer u).val := by
      have h1 := index_val_suspensionEdge_left hlt heuv hiu
      rw [h1]
      exact tfreeOrder_core_count k q layer C u
    have hiv_val : iv.val = (layer v).val + 1 := by
      have h1 := index_val_suspensionEdge_right hlt heuv hiv
      rw [h1]
      rw [tfreeOrder_core_count k q layer C v]
    have hiu_eq : iu = layerPos hk0 (layer u) := by
      apply Fin.ext
      simpa [layerPos] using hiu_val
    have hiv_eq : iv = layerSuccPos hk0 (layer v) := by
      apply Fin.ext
      simpa [layerSuccPos] using hiv_val
    have hwiu : w iu = a v := by
      have h := congrArg Prod.fst hww
      simpa [hiu_eq, a] using h
    have hwiv : w iv = a u := by
      have h := congrArg Prod.snd hww
      simpa [hiv_eq, a] using h
    refine ⟨w, hwP, ?_⟩
    intro i x hface
    rcases (erase_vertexFace_iff huv heuv i x).mp hface with ⟨hzu, hxv⟩ | ⟨hzv, hxu⟩
    · have hii : i = iu := by
        apply (e.orderEmbOfFin heuv).injective
        rw [hzu, hiu]
      rw [hii, hxv]
      exact hwiu
    · have hii : i = iv := by
        apply (e.orderEmbOfFin heuv).injective
        rw [hzv, hiv]
      rw [hii, hxu]
      exact hwiv
  have hne_inl : (Sum.inl u : β ⊕ Fin (k - 2)) ≠ Sum.inl v := by
    intro h
    exact huv (Sum.inl.inj h)
  rcases lt_or_gt_of_ne hne_inl with hlt | hgt
  · exact key huv hAdj he hlt
  · have heswap : (suspensionEdge k v u).card = k := by
      rw [suspensionEdge_comm v u]
      exact he
    have hres := key huv.symm hAdj.symm heswap hgt
    simpa [suspensionEdge_comm v u] using hres

end UniformTuran