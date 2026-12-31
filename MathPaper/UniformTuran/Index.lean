import MathPaper.UniformTuran.Palette
import Mathlib.Order.Interval.Finset.Fin

open Finset

namespace UniformTuran

lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] [DecidableEq α]
    (s : Finset α) {k : ℕ} (h : s.card = k) (i : Fin k) :
    (s.filter (fun x => x < s.orderEmbOfFin h i)).card = i.val := by
  classical
  let e := s.orderIsoOfFin h
  have hset : s.filter (fun x => x < s.orderEmbOfFin h i)
      = (Finset.Iio i).image (fun j => s.orderEmbOfFin h j) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxs, hlt⟩ := hx
      refine Finset.mem_image.mpr ⟨e.symm ⟨x, hxs⟩, ?_, ?_⟩
      · rw [Finset.mem_Iio]
        have hsub : (⟨x, hxs⟩ : s) < ⟨s.orderEmbOfFin h i, s.orderEmbOfFin_mem h i⟩ := hlt
        have hlt' := e.symm.strictMono hsub
        have hii : (⟨s.orderEmbOfFin h i, s.orderEmbOfFin_mem h i⟩ : ↥s) = e i := rfl
        rw [hii] at hlt'
        simpa using hlt'
      · have hh := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxs⟩)
        change s.orderEmbOfFin h (e.symm ⟨x, hxs⟩) = x at hh
        exact hh
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_Iio] at hj
      rw [Finset.mem_filter]
      exact ⟨s.orderEmbOfFin_mem h j, (s.orderEmbOfFin h).strictMono hj⟩
  rw [hset]
  rw [Finset.card_image_of_injective _ (s.orderEmbOfFin h).injective]
  exact Fin.card_Iio i

/-- If `s.orderEmbOfFin h i = x`, then `i` is the cardinality of the elements
of `s` strictly below `x`. -/
lemma index_val_of_orderEmbOfFin_eq {α : Type*} [LinearOrder α] [DecidableEq α]
    {s : Finset α} {k : ℕ} (h : s.card = k) {i : Fin k} {x : α}
    (hi : s.orderEmbOfFin h i = x) :
    i.val = (s.filter (fun y => y < x)).card := by
  rw [← card_filter_lt_orderEmbOfFin s h i, hi]

section SuspensionIndex

variable {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}
  [LinearOrder (β ⊕ Fin (k - 2))]

lemma filter_lt_inl_left {u v : β}
    (huv : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inl v) :
    (suspensionEdge k u v).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl u)
      = (coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl u) := by
  ext z
  simp only [Finset.mem_filter, suspensionEdge, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hz | hz | hz, hlt⟩
    · exact ⟨hz, hlt⟩
    · -- z = inl u
      subst hz
      exact (lt_irrefl _ hlt).elim
    · subst hz
      exact (not_lt_of_gt huv hlt).elim
  · rintro ⟨hz, hlt⟩
    exact ⟨Or.inl hz, hlt⟩

lemma filter_lt_inl_right {u v : β}
    (huv : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inl v) :
    (suspensionEdge k u v).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl v)
      = insert (Sum.inl u) ((coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl v)) := by
  ext z
  simp only [Finset.mem_filter, suspensionEdge, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hz | hz | hz, hlt⟩
    · exact Or.inr ⟨hz, hlt⟩
    · subst hz
      exact Or.inl rfl
    · subst hz
      exact (lt_irrefl _ hlt).elim
  · rintro (hz | ⟨hz, hlt⟩)
    · subst hz
      exact ⟨Or.inr (Or.inl rfl), huv⟩
    · exact ⟨Or.inl hz, hlt⟩

lemma card_filter_suspensionEdge_left {u v : β}
    (huv : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inl v) :
    ((suspensionEdge k u v).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl u)).card
      = ((coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl u)).card := by
  rw [filter_lt_inl_left huv]

lemma card_filter_suspensionEdge_right {u v : β}
    (huv : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inl v) :
    ((suspensionEdge k u v).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl v)).card
      = ((coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl v)).card + 1 := by
  rw [filter_lt_inl_right huv, Finset.card_insert_of_notMem (by simp [coreSet])]

lemma index_val_suspensionEdge_left {u v : β}
    (huv : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inl v)
    (he : (suspensionEdge k u v).card = k) {i : Fin k}
    (hi : (suspensionEdge k u v).orderEmbOfFin he i = Sum.inl u) :
    i.val = ((coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl u)).card := by
  rw [index_val_of_orderEmbOfFin_eq he hi, card_filter_suspensionEdge_left huv]

lemma index_val_suspensionEdge_right {u v : β}
    (huv : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inl v)
    (he : (suspensionEdge k u v).card = k) {j : Fin k}
    (hj : (suspensionEdge k u v).orderEmbOfFin he j = Sum.inl v) :
    j.val = ((coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl v)).card + 1 := by
  rw [index_val_of_orderEmbOfFin_eq he hj, card_filter_suspensionEdge_right huv]

end SuspensionIndex


lemma suspensionEdge_comm {β : Type*} [DecidableEq β] {k : ℕ} (u v : β) :
    suspensionEdge k u v = suspensionEdge k v u := by
  ext z
  simp [suspensionEdge]
  tauto

lemma filter_lt_inl_left' {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ} [LinearOrder (β ⊕ Fin (k - 2))] {u v : β}
    (hgt : (Sum.inl v : β ⊕ Fin (k - 2)) < Sum.inl u) :
    (suspensionEdge k u v).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl v)
      = (coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl v) := by
  rw [suspensionEdge_comm u v]
  exact filter_lt_inl_left hgt

lemma filter_lt_inl_right' {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ} [LinearOrder (β ⊕ Fin (k - 2))] {u v : β}
    (hgt : (Sum.inl v : β ⊕ Fin (k - 2)) < Sum.inl u) :
    (suspensionEdge k u v).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl u)
      = insert (Sum.inl v) ((coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl u)) := by
  rw [suspensionEdge_comm u v]
  exact filter_lt_inl_right hgt

lemma index_val_suspensionEdge_left' {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ} [LinearOrder (β ⊕ Fin (k - 2))] {u v : β}
    (hgt : (Sum.inl v : β ⊕ Fin (k - 2)) < Sum.inl u)
    (he : (suspensionEdge k u v).card = k) {i : Fin k}
    (hi : (suspensionEdge k u v).orderEmbOfFin he i = Sum.inl v) :
    i.val = ((coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl v)).card := by
  rw [index_val_of_orderEmbOfFin_eq he hi, filter_lt_inl_left' hgt]

lemma index_val_suspensionEdge_right' {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ} [LinearOrder (β ⊕ Fin (k - 2))] {u v : β}
    (hgt : (Sum.inl v : β ⊕ Fin (k - 2)) < Sum.inl u)
    (he : (suspensionEdge k u v).card = k) {i : Fin k}
    (hi : (suspensionEdge k u v).orderEmbOfFin he i = Sum.inl u) :
    i.val = ((coreSet β k).filter (fun z : β ⊕ Fin (k - 2) => z < Sum.inl u)).card + 1 := by
  rw [index_val_of_orderEmbOfFin_eq he hi, filter_lt_inl_right' hgt,
    Finset.card_insert_of_notMem]
  simp [coreSet]

end UniformTuran