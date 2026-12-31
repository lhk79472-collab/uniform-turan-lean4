import MathPaper.UniformTuran.Palette
import MathPaper.UniformTuran.Index

/-!
# Block order on the vertices of a suspension

For a layer `s`, put `s` core vertices first, then all vertices of `F`, then the
remaining core vertices.  This is the order used when a loop at layer `s`
(or a transitive tournament) is turned into a colouring.
-/

namespace UniformTuran

open Finset

noncomputable def blockRank (β : Type*) [Fintype β] (k s : ℕ) :
    β ⊕ Fin (k - 2) → ℕ :=
  fun x =>
    match x with
    | Sum.inl v => s + (Fintype.equivFin β v).val
    | Sum.inr j => if j.val < s then j.val else s + Fintype.card β + (j.val - s)

lemma blockRank_injective (β : Type*) [Fintype β] (k s : ℕ) (hs : s ≤ k - 2) :
    Function.Injective (blockRank β k s) := by
  intro x y h
  cases x with
  | inl v =>
    cases y with
    | inl w =>
      simp only [blockRank] at h
      have hval : (Fintype.equivFin β v).val = (Fintype.equivFin β w).val := by omega
      exact congrArg Sum.inl ((Fintype.equivFin β).injective (Fin.ext hval))
    | inr j =>
      by_cases hj : j.val < s
      · simp [blockRank, hj] at h
        have hv := (Fintype.equivFin β v).isLt
        omega
      · simp [blockRank, hj] at h
        have hv := (Fintype.equivFin β v).isLt
        omega
  | inr j =>
    cases y with
    | inl w =>
      by_cases hj : j.val < s
      · simp [blockRank, hj] at h
        omega
      · simp [blockRank, hj] at h
        have hw := (Fintype.equivFin β w).isLt
        omega
    | inr l =>
      by_cases hj : j.val < s <;> by_cases hl : l.val < s
      · simp [blockRank, hj, hl] at h
        exact congrArg Sum.inr (Fin.ext (by omega))
      · simp [blockRank, hj, hl] at h
        omega
      · simp [blockRank, hj, hl] at h
        omega
      · simp [blockRank, hj, hl] at h
        exact congrArg Sum.inr (Fin.ext (by omega))
noncomputable def blockOrder (β : Type*) [Fintype β] (k s : ℕ) (hs : s ≤ k - 2) :
    LinearOrder (β ⊕ Fin (k - 2)) :=
  LinearOrder.lift' (blockRank β k s) (blockRank_injective β k s hs)

/-- The order induced by `blockOrder` is the order of ranks. -/
lemma blockOrder_lt_iff {β : Type*} [Fintype β] (k s : ℕ) (hs : s ≤ k - 2)
    (x y : β ⊕ Fin (k - 2)) :
    @LT.lt _ (blockOrder β k s hs).toLT x y ↔ blockRank β k s x < blockRank β k s y := by
  rfl

/-- Under `blockOrder`, exactly the first `s` core vertices precede every
vertex of `F`. -/
lemma coreSet_filter_lt_blockOrder {β : Type*} [Fintype β] [DecidableEq β] (k s : ℕ) (hs : s ≤ k - 2)
    (v : β) :
    letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k s hs
    ((coreSet β k).filter (fun z => z < (Sum.inl v : β ⊕ Fin (k - 2)))).card = s := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k s hs
  have hval := (Fintype.equivFin β v).isLt
  have hn : 0 < Fintype.card β := by omega
  have hset : (coreSet β k).filter (fun z => z < (Sum.inl v : β ⊕ Fin (k - 2)))
      = (Finset.univ.filter (fun j : Fin (k - 2) => j.val < s)).image Sum.inr := by
    ext z
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hzcore, hlt⟩
      rw [coreSet] at hzcore
      rw [Finset.mem_image] at hzcore
      obtain ⟨j, -, rfl⟩ := hzcore
      rw [blockOrder_lt_iff] at hlt
      simp only [blockRank] at hlt
      by_cases hj : j.val < s
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      · simp only [hj, if_false] at hlt
        omega
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      obtain ⟨-, hj⟩ := hj
      refine ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · rw [blockOrder_lt_iff]
        simp only [blockRank]
        rw [if_pos hj]
        omega
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective]
  have himg : (Finset.univ.filter (fun j : Fin (k - 2) => j.val < s))
      = Finset.univ.image (fun i : Fin s => (⟨i.val, by omega⟩ : Fin (k - 2))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [himg, Finset.card_image_of_injective _ (by
    intro a b ab
    apply Fin.ext
    simpa using congrArg Fin.val ab)]
  simp


/-- The first `m` elements of `Fin n` form a finset of cardinality `m`
(provided `m ≤ n`). -/
lemma card_fin_filter_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
  have himg : (Finset.univ.filter (fun j : Fin n => j.val < m))
      = Finset.univ.image (fun i : Fin m => (⟨i.val, by omega⟩ : Fin n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [himg, Finset.card_image_of_injective _ (by
    intro a b ab
    apply Fin.ext
    simpa using congrArg Fin.val ab)]
  simp

/-- Under `blockOrder` with `s = 0`, exactly the first `r.val` core vertices
precede the core vertex `r`. -/
lemma coreSet_card_below_core (β : Type*) [Fintype β] [DecidableEq β] (k : ℕ)
    (r : Fin (k - 2)) :
    letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k 0 (Nat.zero_le _)
    ((coreSet β k).filter (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))).card = r.val := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k 0 (Nat.zero_le _)
  have hset : (coreSet β k).filter (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))
      = (Finset.univ.filter (fun j : Fin (k - 2) => j.val < r.val)).image Sum.inr := by
    ext z
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hlt⟩
      rw [coreSet] at hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, -, rfl⟩ := hz
      rw [blockOrder_lt_iff] at hlt
      simp [blockRank] at hlt
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt⟩, rfl⟩
    · intro hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      rw [Finset.mem_filter] at hj
      obtain ⟨-, hj⟩ := hj
      refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [blockOrder_lt_iff]
      have hrj : blockRank β k 0 (Sum.inr j) = Fintype.card β + j.val := by simp [blockRank]
      have hrr : blockRank β k 0 (Sum.inr r) = Fintype.card β + r.val := by simp [blockRank]
      rw [hrj, hrr]
      omega
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective]
  have hrlt := r.isLt
  exact card_fin_filter_lt (k - 2) r.val (by omega)


/-- Comparing a graph vertex with a core vertex in `blockRank`:
`inl v` is below `inr r` exactly when `s ≤ r.val`. -/
lemma blockRank_inl_lt_inr_iff {β : Type*} [Fintype β] (k s : ℕ) (v : β)
    (r : Fin (k - 2)) :
    blockRank β k s (Sum.inl v) < blockRank β k s (Sum.inr r) ↔ s ≤ r.val := by
  have hv := (Fintype.equivFin β v).isLt
  by_cases hr : r.val < s
  · simp [blockRank, hr]
    omega
  · have hge : s ≤ r.val := by omega
    simp [blockRank, hr, hge]
    omega

/-- Comparing two core vertices in `blockRank` is comparing their indices. -/
lemma blockRank_inr_lt_inr_iff {β : Type*} [Fintype β] (k s : ℕ)
    (j r : Fin (k - 2)) :
    blockRank β k s (Sum.inr j) < blockRank β k s (Sum.inr r) ↔ j.val < r.val := by
  by_cases hjs : j.val < s <;> by_cases hrs : r.val < s <;>
    simp [blockRank, hjs, hrs] <;> omega

/-- Under `blockOrder`, exactly `r.val` core vertices are below the core vertex `r`
(independent of `s`). -/
lemma coreSet_card_below_core_blockOrder (β : Type*) [Fintype β] [DecidableEq β] (k s : ℕ)
    (hs : s ≤ k - 2) (r : Fin (k - 2)) :
    letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k s hs
    ((coreSet β k).filter (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))).card = r.val := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k s hs
  have hset : (coreSet β k).filter (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))
      = (Finset.univ.filter (fun j : Fin (k - 2) => j.val < r.val)).image Sum.inr := by
    ext z
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hlt⟩
      rw [coreSet] at hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, -, rfl⟩ := hz
      rw [blockOrder_lt_iff] at hlt
      rw [blockRank_inr_lt_inr_iff] at hlt
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · intro hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      rw [Finset.mem_filter] at hj
      obtain ⟨-, hj⟩ := hj
      refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [blockOrder_lt_iff, blockRank_inr_lt_inr_iff]
      exact hj
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective]
  have hrlt := r.isLt
  exact card_fin_filter_lt (k - 2) r.val (by omega)


/-- In `blockOrder` with parameter `s`, the number of vertices of the
suspension edge `suspensionEdge k u v` below the core vertex `r` is:
`r.val` if `r.val < s`, and `r.val + 2` otherwise (both graph vertices lie
below the remaining core vertices). -/
lemma card_filter_lt_core_suspensionEdge_blockOrder (β : Type*) [Fintype β] [DecidableEq β]
    (k s : ℕ) (hs : s ≤ k - 2) {u v : β} (huv : u ≠ v) (r : Fin (k - 2)) :
    letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k s hs
    ((suspensionEdge k u v).filter
        (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))).card
      = if r.val < s then r.val else r.val + 2 := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k s hs
  have hdecomp : (suspensionEdge k u v).filter
        (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))
      = ((coreSet β k).filter (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2))))
        ∪ (({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2))).filter
            (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))) := by
    rw [suspensionEdge, Finset.filter_union]
  rw [hdecomp]
  have hdisj : Disjoint
      ((coreSet β k).filter (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2))))
      (({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2))).filter
            (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    rw [coreSet] at hz1
    rw [Finset.mem_image] at hz1
    obtain ⟨i, -, rfl⟩ := hz1.1
    simp at hz2
  rw [Finset.card_union_of_disjoint hdisj, coreSet_card_below_core_blockOrder β k s hs r]
  by_cases hr : r.val < s
  · have hnotu : ¬ (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inr r := by
      rw [blockOrder_lt_iff, blockRank_inl_lt_inr_iff]
      omega
    have hnotv : ¬ (Sum.inl v : β ⊕ Fin (k - 2)) < Sum.inr r := by
      rw [blockOrder_lt_iff, blockRank_inl_lt_inr_iff]
      omega
    have hzero : (({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2))).filter
        (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2)))) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨hz, hlt⟩
      rcases hz with rfl | rfl
      · exact hnotu hlt
      · exact hnotv hlt
    rw [hzero, Finset.card_empty, add_zero]
    simp [hr]
  · have hge : s ≤ r.val := by omega
    have hltu : (Sum.inl u : β ⊕ Fin (k - 2)) < Sum.inr r := by
      rw [blockOrder_lt_iff, blockRank_inl_lt_inr_iff]
      exact hge
    have hltv : (Sum.inl v : β ⊕ Fin (k - 2)) < Sum.inr r := by
      rw [blockOrder_lt_iff, blockRank_inl_lt_inr_iff]
      exact hge
    have hfull : (({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2))).filter
        (fun z => z < (Sum.inr r : β ⊕ Fin (k - 2))))
        = {Sum.inl u, Sum.inl v} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · intro hz
        exact ⟨hz, by rcases hz with rfl | rfl <;> assumption⟩
    rw [hfull, Finset.card_pair (by
      intro h
      exact huv (Sum.inl.inj h))]
    simp [hr]


/-- The position in the sorted suspension edge of the core vertex `r` is
`r.val` if `r.val < s`, and `r.val + 2` otherwise. -/
lemma index_val_suspensionEdge_core_blockOrder (β : Type*) [Fintype β] [DecidableEq β]
    (k s : ℕ) (hs : s ≤ k - 2) {u v : β} (huv : u ≠ v) (he : (suspensionEdge k u v).card = k) :
    letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k s hs
    ∀ {r : Fin (k - 2)} {i : Fin k},
      (suspensionEdge k u v).orderEmbOfFin he i = Sum.inr r →
      i.val = if r.val < s then r.val else r.val + 2 := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := blockOrder β k s hs
  intro r i hi
  rw [index_val_of_orderEmbOfFin_eq he hi]
  exact card_filter_lt_core_suspensionEdge_blockOrder β k s hs huv r

end UniformTuran