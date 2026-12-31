import MathPaper.UniformTuran.TFree

/-!
# Pair closure preserves admissibility

Remaining part of `lem:free`: if a palette is admissible for `S_F^(k)`, then
its pair closure is admissible as well.
-/

namespace UniformTuran

open Finset

theorem pairClosure_admissible {k : ℕ} (hk : 2 ≤ k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : Palette k γ) {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (F : SimpleGraph β) (hP : Admissible P (suspension F k)) :
    Admissible (pairClosurePalette P) (suspension F k) := by
  classical
  intro hcol
  rcases hcol with ⟨o, φ, hφ⟩
  letI : LinearOrder (β ⊕ Fin (k - 2)) := o
  let a : β → γ := fun v => φ (vertexFace β k v)
  apply hP
  apply colorable_of_extension hk P F a
  intro e he_mem he
  have hem := he_mem
  simp only [suspension, Finset.mem_filter, Finset.mem_univ, true_and] at hem
  obtain ⟨u, v, huv, hAdj, rfl⟩ := hem
  let e := suspensionEdge k u v
  have hem_e : e ∈ suspension F k := he_mem
  have hee : e.card = k := he
  have hu_mem : (Sum.inl u : β ⊕ Fin (k - 2)) ∈ e := by simp [e, suspensionEdge]
  have hv_mem : (Sum.inl v : β ⊕ Fin (k - 2)) ∈ e := by simp [e, suspensionEdge]
  let iu : Fin k := (e.orderIsoOfFin hee).symm ⟨Sum.inl u, hu_mem⟩
  let iv : Fin k := (e.orderIsoOfFin hee).symm ⟨Sum.inl v, hv_mem⟩
  have hiu : e.orderEmbOfFin hee iu = Sum.inl u := by
    have hh := congrArg Subtype.val ((e.orderIsoOfFin hee).apply_symm_apply ⟨Sum.inl u, hu_mem⟩)
    change e.orderEmbOfFin hee iu = Sum.inl u at hh
    exact hh
  have hiv : e.orderEmbOfFin hee iv = Sum.inl v := by
    have hh := congrArg Subtype.val ((e.orderIsoOfFin hee).apply_symm_apply ⟨Sum.inl v, hv_mem⟩)
    change e.orderEmbOfFin hee iv = Sum.inl v at hh
    exact hh
  let zword : Fin k → γ := fun i => φ (e.erase (e.orderEmbOfFin hee i))
  have hzword : zword ∈ (pairClosurePalette P).allowed := hφ e he_mem hee
  have hcl : ∀ i j : Fin k, i < j → (zword i, zword j) ∈ projectionRelations P i j := by
    have h : zword ∈ pairClosure (projectionRelations P) := by
      simpa [pairClosurePalette] using hzword
    have h2 := (mem_pairClosure.mp h)
    simpa [projectionRelations] using h2
  have hzU : zword iu = a v := by
    change φ (e.erase (e.orderEmbOfFin hee iu)) = φ (vertexFace β k v)
    rw [hiu]
    exact congrArg φ (erase_inl_left huv)
  have hzV : zword iv = a u := by
    change φ (e.erase (e.orderEmbOfFin hee iv)) = φ (vertexFace β k u)
    rw [hiv]
    exact congrArg φ (erase_inl_right huv)
  have finish : ∀ (w : Fin k → γ), w ∈ P.allowed → w iu = a v → w iv = a u →
      ∃ w ∈ P.allowed, ∀ (i : Fin k) (x : β),
        e.erase (e.orderEmbOfFin hee i) = vertexFace β k x → w i = a x := by
    intro w hwP hwiu hwiv
    refine ⟨w, hwP, ?_⟩
    intro i x hface
    rcases (erase_vertexFace_iff huv hee i x).mp hface with ⟨hzu, hxv⟩ | ⟨hzv, hxu⟩
    · have hii : i = iu := by
        apply (e.orderEmbOfFin hee).injective
        rw [hzu, hiu]
      rw [hii, hxv]
      exact hwiu
    · have hii : i = iv := by
        apply (e.orderEmbOfFin hee).injective
        rw [hzv, hiv]
      rw [hii, hxu]
      exact hwiv
  have hne : (Sum.inl u : β ⊕ Fin (k - 2)) ≠ Sum.inl v := by
    intro h
    exact huv (Sum.inl.inj h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hil : iu < iv := by
      have hlt' : e.orderEmbOfFin hee iu < e.orderEmbOfFin hee iv := by
        simpa [hiu, hiv] using hlt
      exact (e.orderEmbOfFin hee).lt_iff_lt.mp hlt'
    have hR := hcl iu iv hil
    rw [hzU, hzV] at hR
    rw [projectionRelations, projectionRelation, Finset.mem_image] at hR
    obtain ⟨w, hwP, hwp⟩ := hR
    exact finish w hwP (congrArg Prod.fst hwp) (congrArg Prod.snd hwp)
  · have hgt' : iv < iu := by
      have hgt'' : e.orderEmbOfFin hee iv < e.orderEmbOfFin hee iu := by
        simpa [hiu, hiv] using hgt
      exact (e.orderEmbOfFin hee).lt_iff_lt.mp hgt''
    have hR := hcl iv iu hgt'
    rw [hzV, hzU] at hR
    rw [projectionRelations, projectionRelation, Finset.mem_image] at hR
    obtain ⟨w, hwP, hwp⟩ := hR
    exact finish w hwP (congrArg Prod.snd hwp) (congrArg Prod.fst hwp)

end UniformTuran