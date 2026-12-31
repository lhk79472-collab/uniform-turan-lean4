import MathPaper.UniformTuran.BlockOrder
import MathPaper.UniformTuran.Construction

/-!
# Proving `lem:free`: the loopless part

This file starts the construction turning a loop of the auxiliary digraph into
a colouring of the suspension by the original palette.
-/

namespace UniformTuran

open Finset

/-- The `(k-1)`-element face consisting of the core plus one vertex of `F`. -/
noncomputable def vertexFace (β : Type*) [Fintype β] [DecidableEq β] (k : ℕ) (v : β) :
    Finset (β ⊕ Fin (k - 2)) :=
  coreSet β k ∪ {Sum.inl v}

/-- The position in a block-ordered suspension edge of the core vertex `r`. -/
noncomputable def corePos (k sN : ℕ) (hsN : sN ≤ k - 2) (r : Fin (k - 2)) : Fin k :=
  ⟨if r.val < sN then r.val else r.val + 2, by
    have hr := r.isLt
    split_ifs with h <;> omega⟩

/-- The colouring of faces associated with a loop word `w` at layer `sN`:
a vertex-face gets the loop colour `c`, a core-deleted face gets the entry of
`w` at the position of the missing core vertex, and all other faces get `c`. -/
noncomputable def loopColoring {γ : Type*} (β : Type*) [Fintype β] [DecidableEq β]
    (k : ℕ) (sN : ℕ) (hsN : sN ≤ k - 2) (c : γ) (w : Fin k → γ) :
    Finset (β ⊕ Fin (k - 2)) → γ :=
  fun f =>
    if h1 : ∃ v : β, f = vertexFace β k v then c
    else if h2 : ∃ r : Fin (k - 2),
        Sum.inr r ∉ f ∧ ∀ j : Fin (k - 2), Sum.inr j ∉ f → j = r then
      w (corePos k sN hsN (Classical.choose h2))
    else c

lemma loopColoring_vertex {γ : Type*} (β : Type*) [Fintype β] [DecidableEq β]
    (k : ℕ) (sN : ℕ) (hsN : sN ≤ k - 2) (c : γ) (w : Fin k → γ)
    {f : Finset (β ⊕ Fin (k - 2))} (h : ∃ v : β, f = vertexFace β k v) :
    loopColoring β k sN hsN c w f = c := by
  simp [loopColoring, h]

lemma loopColoring_core {γ : Type*} (β : Type*) [Fintype β] [DecidableEq β]
    (k : ℕ) (sN : ℕ) (hsN : sN ≤ k - 2) (c : γ) (w : Fin k → γ)
    {f : Finset (β ⊕ Fin (k - 2))} {r : Fin (k - 2)}
    (h1 : ¬ ∃ v : β, f = vertexFace β k v)
    (hr : Sum.inr r ∉ f) (huniq : ∀ j : Fin (k - 2), Sum.inr j ∉ f → j = r) :
    loopColoring β k sN hsN c w f = w (corePos k sN hsN r) := by
  unfold loopColoring
  rw [dif_neg h1]
  have h2 : ∃ r : Fin (k - 2),
      Sum.inr r ∉ f ∧ ∀ j : Fin (k - 2), Sum.inr j ∉ f → j = r := ⟨r, hr, huniq⟩
  rw [dif_pos h2]
  have hchoose : Classical.choose h2 = r := by
    have hspec := Classical.choose_spec h2
    exact (hspec.2 r hr).symm
  rw [hchoose]


/-- The auxiliary digraph of the projections of an admissible palette is
loopless. -/
theorem auxLoopless_of_admissible {k : ℕ} (hk : 0 < k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : Palette k γ) {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hP : Admissible P (suspension F k)) :
    AuxLoopless hk (projectionRelations P) := by
  classical
  intro x hx
  rcases x with ⟨s, c⟩
  have hxproj : (c, c) ∈ projectionRelations P (layerPos hk s) (layerSuccPos hk s) := by
    simpa [AuxArc] using hx
  have hxproj' : (c, c) ∈ projectionRelation P.allowed (layerPos hk s) (layerSuccPos hk s) := by
    simpa [projectionRelations] using hxproj
  rw [projectionRelation, Finset.mem_image] at hxproj'
  obtain ⟨w, hwA, hwcc⟩ := hxproj'
  have hw1 : w (layerPos hk s) = c := congrArg Prod.fst hwcc
  have hw2 : w (layerSuccPos hk s) = c := congrArg Prod.snd hwcc
  let sN : ℕ := s.val
  have hsN : sN ≤ k - 2 := by
    have := s.isLt
    omega
  letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k sN hsN
  let ψ : Finset (β ⊕ Fin (k - 2)) → γ := loopColoring β k sN hsN c w
  apply hP
  refine ⟨blockOrder β k sN hsN, ψ, ?_⟩
  intro e he_mem he
  have he_mem' : ∃ u v : β, u ≠ v ∧ F.Adj u v ∧ e = suspensionEdge k u v := by
    simpa [suspension] using he_mem
  obtain ⟨u, v, huv, hAdj, rfl⟩ := he_mem'
  have hnee : (Sum.inl u : β ⊕ Fin (k - 2)) ≠ Sum.inl v := by
    intro h
    exact huv (Sum.inl.inj h)
  have hdir : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inl v ∨ Sum.inl v < Sum.inl u :=
    lt_or_gt_of_ne hnee
  have hword : (fun i : Fin k => ψ ((suspensionEdge k u v).erase
      ((suspensionEdge k u v).orderEmbOfFin he i))) = w := by
    funext i
    let z : β ⊕ Fin (k - 2) := (suspensionEdge k u v).orderEmbOfFin he i
    have hzmem : z ∈ suspensionEdge k u v := Finset.orderEmbOfFin_mem (suspensionEdge k u v) he i
    rw [suspensionEdge] at hzmem
    rcases Finset.mem_union.mp hzmem with hzcore | hzinl
    · -- core vertex deleted
      rw [coreSet] at hzcore
      rw [Finset.mem_image] at hzcore
      obtain ⟨r, -, hr⟩ := hzcore
      have hi : (suspensionEdge k u v).orderEmbOfFin he i = Sum.inr r := by
        simpa [z] using hr.symm
      let f : Finset (β ⊕ Fin (k - 2)) := (suspensionEdge k u v).erase (Sum.inr r)
      have hf_eq : (suspensionEdge k u v).erase ((suspensionEdge k u v).orderEmbOfFin he i) = f := by
        rw [hi]
      have hf_u : Sum.inl u ∈ f := by
        rw [Finset.mem_erase]
        exact ⟨by simp, by simp [suspensionEdge]⟩
      have hf_v : Sum.inl v ∈ f := by
        rw [Finset.mem_erase]
        exact ⟨by simp, by simp [suspensionEdge]⟩
      have hnot1 : ¬ ∃ v0 : β, f = vertexFace β k v0 := by
        rintro ⟨v0, hv0⟩
        have hu0 : Sum.inl u ∈ vertexFace β k v0 := by simpa [hv0] using hf_u
        have hv0' : Sum.inl v ∈ vertexFace β k v0 := by simpa [hv0] using hf_v
        rw [vertexFace] at hu0 hv0'
        rcases Finset.mem_union.mp hu0 with hc | hmem
        · simp [coreSet] at hc
        · rw [Finset.mem_singleton] at hmem
          rcases Finset.mem_union.mp hv0' with hc | hmem'
          · simp [coreSet] at hc
          · rw [Finset.mem_singleton] at hmem'
            exact huv (Sum.inl.inj (hmem.trans hmem'.symm))
      have hr_notin : Sum.inr r ∉ f := by
        simp [f]
      have huniq : ∀ j : Fin (k - 2), Sum.inr j ∉ f → j = r := by
        intro j hj
        by_contra hne
        apply hj
        rw [Finset.mem_erase]
        exact ⟨by simpa using hne, by simp [suspensionEdge, coreSet]⟩
      have hψ : ψ f = w (corePos k sN hsN r) :=
        loopColoring_core β k sN hsN c w hnot1 hr_notin huniq
      have hpsi' : ψ ((suspensionEdge k u v).erase ((suspensionEdge k u v).orderEmbOfFin he i))
          = w (corePos k sN hsN r) := by
        rw [hf_eq]
        exact hψ
      rw [hpsi']
      have hival := index_val_suspensionEdge_core_blockOrder β k sN hsN huv he hi
      have hpos : corePos k sN hsN r = i := by
        apply Fin.ext
        simp [corePos, hival]
      rw [hpos]
    · -- one of the graph vertices deleted
      rw [Finset.mem_insert, Finset.mem_singleton] at hzinl
      rcases hzinl with hzu | hzv
      · -- z = inl u
        have hi : (suspensionEdge k u v).orderEmbOfFin he i = Sum.inl u := by
          simpa [z] using hzu
        have hf : (suspensionEdge k u v).erase ((suspensionEdge k u v).orderEmbOfFin he i)
            = vertexFace β k v := by
          rw [hi]
          exact erase_inl_left huv
        rw [hf]
        have hψv : ψ (vertexFace β k v) = c := loopColoring_vertex β k sN hsN c w ⟨v, rfl⟩
        rw [hψv]
        rcases hdir with hlt | hgt
        · have hival : i.val = sN := by
            have h1 := index_val_suspensionEdge_left hlt he hi
            have h2 := coreSet_filter_lt_blockOrder k sN hsN u
            exact h1.trans h2
          have hi_eq : i = layerPos hk s := by
            apply Fin.ext
            simpa [layerPos, sN] using hival
          rw [hi_eq]
          exact hw1.symm
        · have hival : i.val = sN + 1 := by
            have h1 := index_val_suspensionEdge_right' hgt he hi
            have h2 := coreSet_filter_lt_blockOrder k sN hsN u
            rw [h2] at h1
            exact h1
          have hi_eq : i = layerSuccPos hk s := by
            apply Fin.ext
            simpa [layerSuccPos, sN] using hival
          rw [hi_eq]
          exact hw2.symm
      · -- z = inl v
        have hi : (suspensionEdge k u v).orderEmbOfFin he i = Sum.inl v := by
          simpa [z] using hzv
        have hf : (suspensionEdge k u v).erase ((suspensionEdge k u v).orderEmbOfFin he i)
            = vertexFace β k u := by
          rw [hi]
          exact erase_inl_right huv
        rw [hf]
        have hψu : ψ (vertexFace β k u) = c := loopColoring_vertex β k sN hsN c w ⟨u, rfl⟩
        rw [hψu]
        rcases hdir with hlt | hgt
        · have hival : i.val = sN + 1 := by
            have h1 := index_val_suspensionEdge_right hlt he hi
            have h2 := coreSet_filter_lt_blockOrder k sN hsN v
            rw [h2] at h1
            exact h1
          have hi_eq : i = layerSuccPos hk s := by
            apply Fin.ext
            simpa [layerSuccPos, sN] using hival
          rw [hi_eq]
          exact hw2.symm
        · have hival : i.val = sN := by
            have h1 := index_val_suspensionEdge_left' hgt he hi
            have h2 := coreSet_filter_lt_blockOrder k sN hsN v
            exact h1.trans h2
          have hi_eq : i = layerPos hk s := by
            apply Fin.ext
            simpa [layerPos, sN] using hival
          rw [hi_eq]
          exact hw1.symm
  rw [hword]
  exact hwA

end UniformTuran