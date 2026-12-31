import MathPaper.UniformTuran.BlockOrder
import MathPaper.UniformTuran.Construction

/-!
# A layered order for the `T_{q+1}`-free part of `lem:free`

Given a proper `(q+1)`-colouring `C` of `F` and a transitive tournament indexed
by the colours, we order the vertices of the suspension by the layer of the
assigned state (ties by colour index, then by an arbitrary enumeration).
Between layer `t` vertices and core vertex `t`, the vertices come first.
-/

namespace UniformTuran

open Finset

/-- If `e, f < N` and `N > 0`, then `A * N + e = B * N + f` determines `A` and `e`. -/
lemma nat_mul_add_inj {A B e f N : ℕ} (hN : 0 < N) (he : e < N) (hf : f < N)
    (h : A * N + e = B * N + f) : A = B ∧ e = f := by
  have hAB : A = B := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (A + 1) * N ≤ B * N :=
        Nat.mul_le_mul_right N (Nat.succ_le_of_lt hlt)
      have hlt' : A * N + e < (A + 1) * N := by
        rw [Nat.succ_mul]
        omega
      omega
    · have hle : (B + 1) * N ≤ A * N :=
        Nat.mul_le_mul_right N (Nat.succ_le_of_lt hgt)
      have hlt' : B * N + f < (B + 1) * N := by
        rw [Nat.succ_mul]
        omega
      omega
  subst hAB
  have hef : e = f := by omega
  exact ⟨rfl, hef⟩

/-- Rank implementing the layered order. -/
noncomputable def tfreeRank (β : Type*) [Fintype β] (k q : ℕ)
    (layer : β → Fin (k - 1)) (C : β → Fin (q + 1)) :
    β ⊕ Fin (k - 2) → ℕ :=
  fun x =>
    let W := q + 1
    let N := Fintype.card β + 1
    match x with
    | Sum.inl v => (2 * (layer v).val * W + (C v).val) * N + (Fintype.equivFin β v).val
    | Sum.inr j => (2 * j.val + 1) * W * N

lemma tfreeRank_injective (β : Type*) [Fintype β] (k q : ℕ)
    (layer : β → Fin (k - 1)) (C : β → Fin (q + 1)) :
    Function.Injective (tfreeRank β k q layer C) := by
  classical
  have hW : 0 < q + 1 := Nat.succ_pos q
  have hN : 0 < Fintype.card β + 1 := Nat.succ_pos _
  have hb : ∀ v : β, (Fintype.equivFin β v).val < Fintype.card β + 1 := by
    intro v
    have := (Fintype.equivFin β v).isLt
    omega
  have hc : ∀ v : β, (C v).val < q + 1 := fun v => (C v).isLt
  intro x y h
  cases x with
  | inl v =>
    cases y with
    | inl w =>
      simp only [tfreeRank] at h
      obtain ⟨hA, he⟩ := nat_mul_add_inj hN (hb v) (hb w) h
      obtain ⟨h2t, hcv⟩ := nat_mul_add_inj hW (hc v) (hc w) hA
      have ht : (layer v).val = (layer w).val := by omega
      have hCv : C v = C w := Fin.ext hcv
      have hev : Fintype.equivFin β v = Fintype.equivFin β w := Fin.ext he
      have hvw : v = w := (Fintype.equivFin β).injective hev
      rw [hvw]
    | inr j =>
      simp only [tfreeRank] at h
      have h' : (2 * (layer v).val * (q + 1) + (C v).val) * (Fintype.card β + 1) +
          (Fintype.equivFin β v).val = ((2 * j.val + 1) * (q + 1)) * (Fintype.card β + 1) + 0 := by
        simpa using h
      obtain ⟨hA, -⟩ := nat_mul_add_inj hN (hb v) hN h'
      have hA' : 2 * (layer v).val * (q + 1) + (C v).val = (2 * j.val + 1) * (q + 1) + 0 := by
        simpa using hA
      obtain ⟨h2t, -⟩ := nat_mul_add_inj hW (hc v) hW hA'
      omega
  | inr j =>
    cases y with
    | inl w =>
      simp only [tfreeRank] at h
      have h' : ((2 * j.val + 1) * (q + 1)) * (Fintype.card β + 1) + 0 =
          (2 * (layer w).val * (q + 1) + (C w).val) * (Fintype.card β + 1) +
            (Fintype.equivFin β w).val := by
        simpa using h
      obtain ⟨hA, -⟩ := nat_mul_add_inj hN hN (hb w) h'
      have hA' : (2 * j.val + 1) * (q + 1) + 0 =
          2 * (layer w).val * (q + 1) + (C w).val := by
        simpa using hA
      obtain ⟨h2t, -⟩ := nat_mul_add_inj hW hW (hc w) hA'
      omega
    | inr j' =>
      simp only [tfreeRank] at h
      have h' : ((2 * j.val + 1) * (q + 1)) * (Fintype.card β + 1) + 0 =
          ((2 * j'.val + 1) * (q + 1)) * (Fintype.card β + 1) + 0 := by
        simpa using h
      obtain ⟨hA, -⟩ := nat_mul_add_inj hN hN hN h'
      have hA' : (2 * j.val + 1) * (q + 1) + 0 = (2 * j'.val + 1) * (q + 1) + 0 := by
        simpa using hA
      obtain ⟨h2t, -⟩ := nat_mul_add_inj hW hW hW hA'
      have hjj : j = j' := Fin.ext (by omega)
      rw [hjj]

/-- The layered linear order on `β ⊕ Fin(k−2)`. -/
noncomputable def tfreeOrder (β : Type*) [Fintype β] (k q : ℕ)
    (layer : β → Fin (k - 1)) (C : β → Fin (q + 1)) :
    LinearOrder (β ⊕ Fin (k - 2)) :=
  LinearOrder.lift' (tfreeRank β k q layer C) (tfreeRank_injective β k q layer C)


lemma tfreeOrder_lt_iff (β : Type*) [Fintype β] (k q : ℕ)
    (layer : β → Fin (k - 1)) (C : β → Fin (q + 1))
    (x y : β ⊕ Fin (k - 2)) :
    @LT.lt _ (tfreeOrder β k q layer C).toLT x y
      ↔ tfreeRank β k q layer C x < tfreeRank β k q layer C y := by
  rfl

private lemma tfree_core_lt_contra {W N t j c e : ℕ} (hW : 0 < W) (hc : c < W) (he : e < N)
    (htj : t ≤ j)
    (h : (2 * j + 1) * W * N < (2 * t * W + c) * N + e) : False := by
  have hcoef : 2 * t + 1 ≤ 2 * j + 1 := by omega
  have hmul : (2 * t + 1) * W ≤ (2 * j + 1) * W := Nat.mul_le_mul_right W hcoef
  have hmulN : (2 * t + 1) * W * N ≤ (2 * j + 1) * W * N := Nat.mul_le_mul_right N hmul
  have hA : 2 * t * W + c + 1 ≤ (2 * t + 1) * W := by
    have hcw : c + 1 ≤ W := by omega
    calc
      2 * t * W + c + 1 = 2 * t * W + (c + 1) := by omega
      _ ≤ 2 * t * W + W := Nat.add_le_add_left hcw _
      _ = (2 * t + 1) * W := by ring
  have hlt1 : (2 * t * W + c) * N + e < (2 * t * W + c + 1) * N := by
    have h1 : (2 * t * W + c) * N + e < (2 * t * W + c) * N + N :=
      Nat.add_lt_add_left he ((2 * t * W + c) * N)
    have h2 : (2 * t * W + c) * N + N = (2 * t * W + c + 1) * N := by ring
    rw [← h2]
    exact h1
  have hle2 : (2 * t * W + c + 1) * N ≤ (2 * t + 1) * W * N :=
    Nat.mul_le_mul_right N hA
  have hchain : (2 * t * W + c) * N + e < (2 * j + 1) * W * N :=
    lt_of_lt_of_le hlt1 (le_trans hle2 hmulN)
  exact (lt_irrefl _ (lt_trans h hchain))

private lemma tfree_core_lt_converse {W N t j c e : ℕ} (hW : 0 < W) (hN : 0 < N) (hjt : j < t) :
    (2 * j + 1) * W * N < (2 * t * W + c) * N + e := by
  have hcoef : 2 * j + 1 < 2 * t := by omega
  have hmul : (2 * j + 1) * W < (2 * t) * W := Nat.mul_lt_mul_of_pos_right hcoef hW
  have hA : (2 * t) * W ≤ (2 * t * W + c) := by omega
  have hmul2 : (2 * j + 1) * W * N < (2 * t * W + c) * N := by
    have h1 : (2 * j + 1) * W < (2 * t * W + c) := lt_of_lt_of_le hmul hA
    simpa [mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 hN
  exact lt_of_lt_of_le hmul2 (Nat.le_add_right _ _)

lemma tfreeOrder_core_lt_iff {β : Type*} [Fintype β] (k q : ℕ)
    (layer : β → Fin (k - 1)) (C : β → Fin (q + 1)) (v : β) (j : Fin (k - 2)) :
    letI : LinearOrder (β ⊕ Fin (k - 2)) := tfreeOrder β k q layer C
    ((Sum.inr j : β ⊕ Fin (k - 2)) < Sum.inl v) ↔ j.val < (layer v).val := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := tfreeOrder β k q layer C
  rw [tfreeOrder_lt_iff]
  simp only [tfreeRank]
  have hW : 0 < q + 1 := Nat.succ_pos q
  have hN : 0 < Fintype.card β + 1 := Nat.succ_pos _
  have hc : (C v).val < q + 1 := (C v).isLt
  have he : (Fintype.equivFin β v).val < Fintype.card β + 1 := by
    have := (Fintype.equivFin β v).isLt
    omega
  constructor
  · intro h
    by_contra hjt
    have htj : (layer v).val ≤ j.val := by omega
    exact tfree_core_lt_contra hW hc he htj h
  · intro h
    exact tfree_core_lt_converse hW hN h


/-- Under `tfreeOrder`, exactly `(layer v).val` core vertices precede `v`. -/
lemma tfreeOrder_core_count {β : Type*} [Fintype β] [DecidableEq β] (k q : ℕ)
    (layer : β → Fin (k - 1)) (C : β → Fin (q + 1)) (v : β) :
    letI : LinearOrder (β ⊕ Fin (k - 2)) := tfreeOrder β k q layer C
    ((coreSet β k).filter (fun z => z < (Sum.inl v : β ⊕ Fin (k - 2)))).card
      = (layer v).val := by
  letI : LinearOrder (β ⊕ Fin (k - 2)) := tfreeOrder β k q layer C
  have hset : (coreSet β k).filter (fun z => z < (Sum.inl v : β ⊕ Fin (k - 2)))
      = (Finset.univ.filter (fun j : Fin (k - 2) => j.val < (layer v).val)).image Sum.inr := by
    ext z
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hlt⟩
      rw [coreSet] at hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, -, rfl⟩ := hz
      rw [tfreeOrder_core_lt_iff] at hlt
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · intro hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      rw [Finset.mem_filter] at hj
      obtain ⟨-, hj⟩ := hj
      refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [tfreeOrder_core_lt_iff]
      exact hj
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective]
  have hlt := (layer v).isLt
  exact card_fin_filter_lt (k - 2) (layer v).val (by omega)

end UniformTuran