import MathPaper.UniformTuran.Palette
import MathPaper.UniformTuran.Index

/-!
# Constructions from label maps (Section 2.2 of the paper)

This file defines the palette associated with a sequence of label maps
`lam s : γ → Fin q` and proves that such a palette is admissible whenever
`F` is not `q`-colorable.
-/

namespace UniformTuran

open Finset

/-- The allowed words of the label-map construction:
for `i < j`, the labels `lam (j-1)` of the `i`-th entry and `lam i` of the
`j`-th entry must differ.  (Indices are spelled as natural numbers; only
`0 ≤ i < j < k` is ever used.) -/
def labelAllowed (k q : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (lam : ℕ → γ → Fin q) : Finset (Fin k → γ) := by
  classical
  exact Finset.univ.filter (fun c => ∀ i j : Fin k, i < j →
    lam (j.val - 1) (c i) ≠ lam i.val (c j))

/-- The palette whose allowed words come from the label maps `lam`. -/
def labelPalette (k q : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (lam : ℕ → γ → Fin q) : Palette k γ :=
  ⟨labelAllowed k q lam⟩

lemma mem_labelAllowed {k q : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (lam : ℕ → γ → Fin q) (c : Fin k → γ) :
    c ∈ labelAllowed k q lam ↔
      ∀ i j : Fin k, i < j → lam (j.val - 1) (c i) ≠ lam i.val (c j) := by
  simp [labelAllowed]

lemma erase_inl_left {k : ℕ} {β : Type*} [DecidableEq β] {u v : β} (huv : u ≠ v) :
    (suspensionEdge k u v).erase (Sum.inl u)
      = coreSet β k ∪ ({Sum.inl v} : Finset (β ⊕ Fin (k - 2))) := by
  ext z
  simp [suspensionEdge, coreSet, huv, Ne.symm huv]

lemma erase_inl_right {k : ℕ} {β : Type*} [DecidableEq β] {u v : β} (huv : u ≠ v) :
    (suspensionEdge k u v).erase (Sum.inl v)
      = coreSet β k ∪ ({Sum.inl u} : Finset (β ⊕ Fin (k - 2))) := by
  ext z
  simp only [suspensionEdge, coreSet, Finset.mem_erase, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hz, hcore | hzu | hzv⟩
    · exact Or.inl hcore
    · exact Or.inr hzu
    · exact (hz hzv).elim
  · rintro (hcore | hzu)
    · rcases hcore with ⟨i, rfl⟩
      refine ⟨?_, Or.inl ⟨i, rfl⟩⟩
      simp
    · subst z
      refine ⟨?_, Or.inr (Or.inl rfl)⟩
      intro h
      exact huv (Sum.inl.inj h)

/-- The label-map palette is admissible for `S_F^(k)` whenever `F` is not
`q`-colorable. -/
theorem labelPalette_admissible
    {γ : Type*} [Fintype γ] [DecidableEq γ] {k q : ℕ} (hk : 4 ≤ k)
    (lam : ℕ → γ → Fin q)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hcolor : ¬ F.Colorable q) :
    Admissible (labelPalette k q lam) (suspension F k) := by
  classical
  intro hcol
  rcases hcol with ⟨o, φ, hφ⟩
  letI : LinearOrder (β ⊕ Fin (k - 2)) := o
  -- the colour attached to the face `core ∪ {v}`
  let a : β → γ := fun v => φ (coreSet β k ∪ {Sum.inl v})
  -- the number of core vertices preceding `v`
  let s : β → ℕ := fun v => ((coreSet β k).filter (fun z => z < Sum.inl v)).card
  let c : β → Fin q := fun v => lam (s v) (a v)
  have hc : F.Colorable q := by
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro u v huv
    -- orient the edge so that `inl u < inl v`
    have hidx : (Sum.inl u : β ⊕ Fin (k - 2)) ≠ Sum.inl v := by
      intro hEq
      exact F.ne_of_adj huv (Sum.inl.inj hEq)
    rcases lt_or_gt_of_ne hidx with hlt | hlt
    · -- main orientation
      have he_mem : suspensionEdge k u v ∈ suspension F k := by
        simp [suspension, F.ne_of_adj huv, huv]
        exact ⟨u, v, F.ne_of_adj huv, huv, rfl⟩
      have he : (suspensionEdge k u v).card = k :=
        suspension_isKUniform F k (by omega) _ he_mem
      let e : Finset (β ⊕ Fin (k - 2)) := suspensionEdge k u v
      have hu_mem : (Sum.inl u : β ⊕ Fin (k - 2)) ∈ e := by
        simp [e, suspensionEdge]
      have hv_mem : (Sum.inl v : β ⊕ Fin (k - 2)) ∈ e := by
        simp [e, suspensionEdge]
      let i : Fin k := (e.orderIsoOfFin he).symm ⟨Sum.inl u, hu_mem⟩
      let j : Fin k := (e.orderIsoOfFin he).symm ⟨Sum.inl v, hv_mem⟩
      have hi : e.orderEmbOfFin he i = Sum.inl u := by
        have hh := congrArg Subtype.val ((e.orderIsoOfFin he).apply_symm_apply ⟨Sum.inl u, hu_mem⟩)
        change e.orderEmbOfFin he i = Sum.inl u at hh
        exact hh
      have hj : e.orderEmbOfFin he j = Sum.inl v := by
        have hh := congrArg Subtype.val ((e.orderIsoOfFin he).apply_symm_apply ⟨Sum.inl v, hv_mem⟩)
        change e.orderEmbOfFin he j = Sum.inl v at hh
        exact hh
      have hival : i.val = s u := by
        have := index_val_suspensionEdge_left (k := k) hlt he hi
        simpa [s, e] using this
      have hjval : j.val = s v + 1 := by
        have := index_val_suspensionEdge_right (k := k) hlt he hj
        simpa [s, e] using this
      have hsub : s u ≤ s v := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hlt⟩
      have hij : i < j := by
        rw [Fin.lt_iff_val_lt_val, hival, hjval]
        omega
      have hw : (fun l : Fin k => φ (e.erase (e.orderEmbOfFin he l))) ∈ labelAllowed k q lam :=
        hφ e he_mem he
      rw [mem_labelAllowed] at hw
      have hneq := hw i j hij
      have hwi : φ (e.erase (e.orderEmbOfFin he i)) = a v := by
        simp only [e]
        rw [hi]
        rw [erase_inl_left (F.ne_of_adj huv)]
      have hwj : φ (e.erase (e.orderEmbOfFin he j)) = a u := by
        simp only [e]
        rw [hj]
        rw [erase_inl_right (F.ne_of_adj huv)]
      rw [hwi, hwj, hjval, hival] at hneq
      simpa [c, Nat.add_sub_cancel] using hneq.symm
    · -- the opposite orientation is the same with `u` and `v` swapped
      have he_mem : suspensionEdge k v u ∈ suspension F k := by
        simp [suspension, F.ne_of_adj huv, huv.symm]
        exact ⟨v, u, (F.ne_of_adj huv).symm, huv.symm, rfl⟩
      have he : (suspensionEdge k v u).card = k :=
        suspension_isKUniform F k (by omega) _ he_mem
      let e : Finset (β ⊕ Fin (k - 2)) := suspensionEdge k v u
      have hu_mem : (Sum.inl v : β ⊕ Fin (k - 2)) ∈ e := by simp [e, suspensionEdge]
      have hv_mem : (Sum.inl u : β ⊕ Fin (k - 2)) ∈ e := by simp [e, suspensionEdge]
      let i : Fin k := (e.orderIsoOfFin he).symm ⟨Sum.inl v, hu_mem⟩
      let j : Fin k := (e.orderIsoOfFin he).symm ⟨Sum.inl u, hv_mem⟩
      have hi : e.orderEmbOfFin he i = Sum.inl v := by
        have hh := congrArg Subtype.val ((e.orderIsoOfFin he).apply_symm_apply ⟨Sum.inl v, hu_mem⟩)
        change e.orderEmbOfFin he i = Sum.inl v at hh
        exact hh
      have hj : e.orderEmbOfFin he j = Sum.inl u := by
        have hh := congrArg Subtype.val ((e.orderIsoOfFin he).apply_symm_apply ⟨Sum.inl u, hv_mem⟩)
        change e.orderEmbOfFin he j = Sum.inl u at hh
        exact hh
      have hival : i.val = s v := by
        have := index_val_suspensionEdge_left (k := k) hlt he hi
        simpa [s, e] using this
      have hjval : j.val = s u + 1 := by
        have := index_val_suspensionEdge_right (k := k) hlt he hj
        simpa [s, e] using this
      have hsub : s v ≤ s u := by
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hlt⟩
      have hij : i < j := by
        rw [Fin.lt_iff_val_lt_val, hival, hjval]
        omega
      have hw : (fun l : Fin k => φ (e.erase (e.orderEmbOfFin he l))) ∈ labelAllowed k q lam :=
        hφ e he_mem he
      rw [mem_labelAllowed] at hw
      have hneq := hw i j hij
      have hwi : φ (e.erase (e.orderEmbOfFin he i)) = a u := by
        simp only [e]
        rw [hi]
        rw [erase_inl_left (F.ne_of_adj huv).symm]
      have hwj : φ (e.erase (e.orderEmbOfFin he j)) = a v := by
        simp only [e]
        rw [hj]
        rw [erase_inl_right (F.ne_of_adj huv).symm]
      rw [hwi, hwj, hjval, hival] at hneq
      simpa [c, Nat.add_sub_cancel] using hneq
  exact hcolor hc

end UniformTuran