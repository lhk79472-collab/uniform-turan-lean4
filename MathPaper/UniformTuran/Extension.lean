import MathPaper.UniformTuran.Free

/-!
# Gluing edge words into a colouring of a suspension

This file proves the elementary uniqueness facts needed to glue the allowed
words attached to the edges of `S_F^(k)` into one colouring.
-/

namespace UniformTuran

open Finset

lemma vertexFace_injective {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ) :
    Function.Injective (vertexFace β k) := by
  intro v w h
  have hv : Sum.inl v ∈ vertexFace β k w := by rw [← h]; simp [vertexFace]
  rw [vertexFace] at hv
  rcases Finset.mem_union.mp hv with hc | hs
  · rw [coreSet] at hc
    rw [Finset.mem_image] at hc
    obtain ⟨r, -, hr⟩ := hc
    simp at hr
  · rw [Finset.mem_singleton] at hs
    exact Sum.inl.inj hs

lemma mem_core_of_mem_suspension {k : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {F : SimpleGraph β} {e : Finset (β ⊕ Fin (k - 2))} (he : e ∈ suspension F k)
    (r : Fin (k - 2)) : Sum.inr r ∈ e := by
  have h := he
  simp only [suspension, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨u, v, -, -, rfl⟩ := h
  simp [suspensionEdge, coreSet]

lemma orderEmb_eq_inr_of_not_vertexFace {k : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    [LinearOrder (β ⊕ Fin (k - 2))] {F : SimpleGraph β}
    {e : Finset (β ⊕ Fin (k - 2))} (he_mem : e ∈ suspension F k)
    (hcard : e.card = k) {i : Fin k}
    (hnot : ¬ ∃ v : β, e.erase (e.orderEmbOfFin hcard i) = vertexFace β k v) :
    ∃ r : Fin (k - 2), e.orderEmbOfFin hcard i = Sum.inr r := by
  have hmem := Finset.orderEmbOfFin_mem e hcard i
  have heq := he_mem
  simp only [suspension, Finset.mem_filter, Finset.mem_univ, true_and] at heq
  obtain ⟨u, v, huv, -, rfl⟩ := heq
  simp only [suspensionEdge] at hmem
  simp only [suspensionEdge] at hnot ⊢
  rcases Finset.mem_union.mp hmem with hc | hp
  · simp only [coreSet, Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨r, hr⟩ := hc
    exact ⟨r, hr.symm⟩
  · rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hx | hx
    · apply absurd ?_ hnot
      refine ⟨v, ?_⟩
      rw [hx]
      exact erase_inl_left huv
    · apply absurd ?_ hnot
      refine ⟨u, ?_⟩
      rw [hx]
      exact erase_inl_right huv

lemma facet_unique_of_not_vertexFace {k : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    [LinearOrder (β ⊕ Fin (k - 2))] {F : SimpleGraph β}
    {e e' : Finset (β ⊕ Fin (k - 2))} (he : e ∈ suspension F k)
    (he' : e' ∈ suspension F k) {hcard : e.card = k} {hcard' : e'.card = k}
    {i i' : Fin k}
    (h : e.erase (e.orderEmbOfFin hcard i) = e'.erase (e'.orderEmbOfFin hcard' i'))
    (hnot : ¬ ∃ v : β, e.erase (e.orderEmbOfFin hcard i) = vertexFace β k v) :
    e = e' ∧ i = i' := by
  have hnot' : ¬ ∃ v : β, e'.erase (e'.orderEmbOfFin hcard' i') = vertexFace β k v := by
    rintro ⟨v, hv⟩
    exact hnot ⟨v, h.trans hv⟩
  obtain ⟨r, hi⟩ := orderEmb_eq_inr_of_not_vertexFace he hcard hnot
  obtain ⟨r', hi'⟩ := orderEmb_eq_inr_of_not_vertexFace he' hcard' hnot'
  have hf : e.erase (Sum.inr r) = e'.erase (Sum.inr r') := by
    rw [← hi, ← hi']
    exact h
  have hmemr' : Sum.inr r' ∈ e := mem_core_of_mem_suspension he r'
  have hr : r = r' := by
    by_contra hne
    have hmem : Sum.inr r' ∈ e.erase (Sum.inr r) := by
      rw [Finset.mem_erase]
      refine ⟨?_, hmemr'⟩
      intro hEq
      exact hne (Sum.inr.inj hEq).symm
    rw [hf] at hmem
    simp at hmem
  subst hr
  have heq : e = e' := by
    calc e = insert (Sum.inr r) (e.erase (Sum.inr r)) :=
          (Finset.insert_erase (mem_core_of_mem_suspension he r)).symm
      _ = insert (Sum.inr r) (e'.erase (Sum.inr r)) := by rw [hf]
      _ = e' := Finset.insert_erase (mem_core_of_mem_suspension he' r)
  constructor
  · exact heq
  · subst e'
    apply (e.orderEmbOfFin hcard).injective
    rw [hi, hi']


/-- **Gluing lemma.**  Fix a linear order on the vertices of `S_F^(k)` and a
colour `a v` for every vertex-face `core ∪ {v}`.  Suppose every edge `e` has
an allowed word whose entries agree with `a` on all vertex-faces of `e`.
Then there is a colouring of `S_F^(k)` by `P`. -/
lemma colorable_of_extension {k : ℕ} (hk : 2 ≤ k) {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Nonempty β]
    [LinearOrder (β ⊕ Fin (k - 2))] (P : Palette k γ) (F : SimpleGraph β) (a : β → γ)
    (h : ∀ e ∈ suspension F k, ∀ he : e.card = k, ∃ w ∈ P.allowed,
          ∀ (i : Fin k) (v : β), e.erase (e.orderEmbOfFin he i) = vertexFace β k v → w i = a v) :
    Colourable P (suspension F k) := by
  classical
  let hcard : ∀ e ∈ suspension F k, e.card = k :=
    fun e he => suspension_isKUniform F k hk e he
  have hex : ∀ (e : Finset (β ⊕ Fin (k - 2))) (he_mem : e ∈ suspension F k),
      ∃ w ∈ P.allowed, ∀ (i : Fin k) (v : β),
        e.erase (e.orderEmbOfFin (hcard e he_mem) i) = vertexFace β k v → w i = a v := by
    intro e he_mem
    exact h e he_mem (hcard e he_mem)
  let extWord : (e : Finset (β ⊕ Fin (k - 2))) → e ∈ suspension F k → Fin k → γ :=
    fun e he_mem => Classical.choose (hex e he_mem)
  have extWord_mem : ∀ e he_mem, extWord e he_mem ∈ P.allowed := by
    intro e he_mem
    exact (Classical.choose_spec (hex e he_mem)).1
  have extWord_prop : ∀ e he_mem i v,
      e.erase (e.orderEmbOfFin (hcard e he_mem) i) = vertexFace β k v →
      extWord e he_mem i = a v := by
    intro e he_mem i v hv
    exact (Classical.choose_spec (hex e he_mem)).2 i v hv
  let φ : Finset (β ⊕ Fin (k - 2)) → γ := fun f =>
    if h1 : ∃ v : β, f = vertexFace β k v then a (Classical.choose h1)
    else if h2 : ∃ e : Finset (β ⊕ Fin (k - 2)), ∃ he_mem : e ∈ suspension F k,
        ∃ i : Fin k, f = e.erase (e.orderEmbOfFin (hcard e he_mem) i) then
      let e := Classical.choose h2
      let he_mem := Classical.choose (Classical.choose_spec h2)
      let i := Classical.choose (Classical.choose_spec (Classical.choose_spec h2))
      extWord e he_mem i
    else a (Classical.choice inferInstance)
  refine ⟨‹LinearOrder (β ⊕ Fin (k - 2))›, ?_⟩
  refine ⟨φ, ?_⟩
  intro e he_mem he
  have hword : (fun i : Fin k => φ (e.erase (e.orderEmbOfFin he i))) = extWord e he_mem := by
    funext i
    let f : Finset (β ⊕ Fin (k - 2)) := e.erase (e.orderEmbOfFin he i)
    by_cases h1 : ∃ v : β, f = vertexFace β k v
    · have h1' : ∃ v : β, f = vertexFace β k v := h1
      obtain ⟨v, hv⟩ := h1
      have hch : Classical.choose h1' = v := by
        apply vertexFace_injective k
        exact (Classical.choose_spec h1').symm.trans hv
      have hφ : φ f = a v := by
        have hφ' : φ f = a (Classical.choose h1') := by
          change (if h1 : ∃ v : β, f = vertexFace β k v then a (Classical.choose h1)
            else _) = a (Classical.choose h1')
          rw [dif_pos h1']
        rw [hφ', hch]
      have hw : extWord e he_mem i = a v := by
        apply extWord_prop e he_mem i v
        simpa [f] using hv
      rw [hφ, hw]
    · have h2 : ∃ e0 : Finset (β ⊕ Fin (k - 2)), ∃ he0 : e0 ∈ suspension F k,
          ∃ i0 : Fin k, f = e0.erase (e0.orderEmbOfFin (hcard e0 he0) i0) := by
        refine ⟨e, he_mem, i, ?_⟩
        simpa [f]
      have hφ : φ f = (let e0 := Classical.choose h2
          let he0 := Classical.choose (Classical.choose_spec h2)
          let i0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h2))
          extWord e0 he0 i0) := by
        change (if h1 : ∃ v : β, f = vertexFace β k v then a (Classical.choose h1)
          else if h2 : ∃ e0 : Finset (β ⊕ Fin (k - 2)), ∃ he0 : e0 ∈ suspension F k,
              ∃ i0 : Fin k, f = e0.erase (e0.orderEmbOfFin (hcard e0 he0) i0) then
            let e0 := Classical.choose h2
            let he0 := Classical.choose (Classical.choose_spec h2)
            let i0 := Classical.choose (Classical.choose_spec (Classical.choose_spec h2))
            extWord e0 he0 i0
          else _) = _
        rw [dif_neg h1, dif_pos h2]
      -- extract the chosen representation
      let e0 := Classical.choose h2
      let he0 : e0 ∈ suspension F k := Classical.choose (Classical.choose_spec h2)
      let hspec0 := Classical.choose_spec (Classical.choose_spec h2)
      let i0 : Fin k := Classical.choose hspec0
      have hrepr : f = e0.erase (e0.orderEmbOfFin (hcard e0 he0) i0) :=
        Classical.choose_spec hspec0
      have hnot : ¬ ∃ v : β, e.erase (e.orderEmbOfFin (hcard e he_mem) i) = vertexFace β k v := by
        rintro ⟨v0, hv0⟩
        exact h1 ⟨v0, by simpa [f] using hv0⟩
      have hfeq : f = e.erase (e.orderEmbOfFin (hcard e he_mem) i) := by simp [f]
      have hbase : e.erase (e.orderEmbOfFin (hcard e he_mem) i)
          = e0.erase (e0.orderEmbOfFin (hcard e0 he0) i0) := by
        rw [← hfeq, hrepr]
      obtain ⟨he_eq, hi_eq⟩ := facet_unique_of_not_vertexFace he_mem he0 hbase hnot
      have hφval : φ f = extWord e0 he0 i0 := by rw [hφ]
      rw [hφval]
      simpa [he_eq, hi_eq]
  rw [hword]
  exact extWord_mem e he_mem

end UniformTuran