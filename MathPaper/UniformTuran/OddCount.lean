import MathPaper.UniformTuran.Counting
import MathPaper.UniformTuran.BlockOrder

/-!
# Words over a three-cycle

For the odd construction of Section 2.2 the exceptional set `E` carries a
three-cycle.  This file counts the `p3`-avoiding words of length `j`: there are
`3j` of them for `j ≥ 1` and one (the empty word) for `j = 0`.
-/

namespace UniformTuran

open Finset

/-- The three-cycle `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3`. -/
def p3 (i : Fin 3) : Fin 3 := if i.val = 0 then 1 else if i.val = 1 then 2 else 0

/-- The inverse of `p3`, i.e. `0 ↦ 2 ↦ 1 ↦ 0`. -/
def pc3 (i : Fin 3) : Fin 3 := if i.val = 0 then 2 else if i.val = 1 then 0 else 1

lemma p3_zero : p3 0 = 1 := by simp [p3]
lemma p3_one : p3 1 = 2 := by simp [p3]
lemma p3_two : p3 2 = 0 := by simp [p3]
lemma pc3_zero : pc3 0 = 2 := by simp [pc3]
lemma pc3_one : pc3 1 = 0 := by simp [pc3]
lemma pc3_two : pc3 2 = 1 := by simp [pc3]

lemma p3_ne_self (x : Fin 3) : p3 x ≠ x := by
  fin_cases x <;> simp [p3]

lemma pc3_ne_self (x : Fin 3) : pc3 x ≠ x := by
  fin_cases x <;> simp [pc3]

lemma p3_pc3 (x : Fin 3) : p3 (pc3 x) = x := by
  fin_cases x <;> simp [p3, pc3]

lemma p3_ne_pc3 (x : Fin 3) : p3 x ≠ pc3 x := by
  fin_cases x <;> simp [p3, pc3]

/-- Every element of `Fin 3` is `u`, `p3 u` or `pc3 u`. -/
lemma eq_or_p3_or_pc3 (x u : Fin 3) : x = u ∨ x = p3 u ∨ x = pc3 u := by
  fin_cases x <;> fin_cases u <;> simp [p3, pc3]

/-- The two-valued word with the first `s` entries equal to `u` and the rest
equal to `pc3 u`. -/
def ctWord {j : ℕ} (u : Fin 3) (s : ℕ) : Fin j → Fin 3 :=
  fun i => if i.val < s then u else pc3 u

lemma ctWord_avoid {j : ℕ} {u : Fin 3} {s : ℕ} (hs : 1 ≤ s) :
    PAvoid p3 (ctWord (j := j) u s) := by
  intro i l hil
  simp only [ctWord]
  by_cases hi : i.val < s <;> by_cases hl : l.val < s
  · rw [if_pos hi, if_pos hl]
    exact (p3_ne_self u).symm
  · rw [if_pos hi, if_neg hl]
    exact (p3_ne_pc3 u).symm
  · omega
  · rw [if_neg hi, if_neg hl, p3_pc3]
    exact pc3_ne_self u

/-- The number of entries equal to `u` in `ctWord u s` is `s`. -/
lemma count_ctWord {j : ℕ} {u : Fin 3} {s : ℕ} (hs : s ≤ j) :
    (Finset.univ.filter (fun i : Fin j => ctWord u s i = u)).card = s := by
  have hiff : ∀ i : Fin j, (ctWord u s i = u) ↔ i.val < s := by
    intro i
    simp only [ctWord]
    by_cases hi : i.val < s
    · rw [if_pos hi]
      exact ⟨fun _ => hi, fun _ => rfl⟩
    · rw [if_neg hi]
      exact ⟨fun h => (pc3_ne_self u h).elim, fun h => absurd h hi⟩
  have hset : (Finset.univ.filter (fun i : Fin j => ctWord u s i = u))
      = Finset.univ.filter (fun i : Fin j => i.val < s) := by
    exact Finset.filter_congr (fun i _ => hiff i)
  rw [hset, card_fin_filter_lt j s hs]

/-- A `p3`-avoiding word is determined by its first letter and the number of
leading copies of that letter. -/
lemma avoid_eq_ctWord {j : ℕ} (hj : 1 ≤ j) {y : Fin j → Fin 3} (hy : PAvoid p3 y) :
    ∃ (u : Fin 3) (s : ℕ), 1 ≤ s ∧ s ≤ j ∧ y = ctWord u s := by
  classical
  let u : Fin 3 := y ⟨0, hj⟩
  have hmem0 : y ⟨0, hj⟩ = u := rfl
  have hbase : ∀ i : Fin j, 0 < i.val → y i ≠ p3 u := by
    intro i hi
    exact hy ⟨0, hj⟩ i (by show (⟨0, hj⟩ : Fin j).val < i.val; simpa using hi)
  have htwo : ∀ i : Fin j, 0 < i.val → y i = u ∨ y i = pc3 u := by
    intro i hi
    have hne := hbase i hi
    rcases eq_or_p3_or_pc3 (y i) u with h | h | h
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr h
  have htail : ∀ i l : Fin j, i < l → y i = pc3 u → y l = pc3 u := by
    intro i l hil hpc
    have hpos : 0 < l.val := by omega
    have hne1 : y l ≠ u := by
      have h := hy i l hil
      rw [hpc, p3_pc3] at h
      exact h
    have hne2 : y l ≠ p3 u := hbase l hpos
    rcases eq_or_p3_or_pc3 (y l) u with h | h | h
    · exact absurd h hne1
    · exact absurd h hne2
    · exact h
  have hdc : ∀ i l : Fin j, l ≤ i → y i = u → y l = u := by
    intro i l hli hyu
    by_contra hne
    have hne' : l ≠ i := by
      intro h; exact hne (h ▸ hyu)
    have hlt : l < i := lt_of_le_of_ne hli hne'
    have hpos : 0 < l.val := by
      rcases Nat.eq_zero_or_pos l.val with h0 | h0
      · exfalso
        exact hne (by rw [show l = ⟨0, hj⟩ from Fin.ext h0])
      · exact h0
    rcases htwo l hpos with h | h
    · exact hne h
    · have h2 := htail l i hlt h
      rw [h2] at hyu
      exact pc3_ne_self u hyu
  let S : Finset (Fin j) := Finset.univ.filter (fun i => y i = u)
  let c : ℕ := S.card
  have hmemS : ∀ i : Fin j, i ∈ S ↔ y i = u := by
    intro i; simp [S]
  have hlow : ∀ i : Fin j, y i = u → i.val < c := by
    intro i hyu
    have hsub : (Finset.univ.filter (fun l : Fin j => l.val < i.val + 1)) ⊆ S := by
      intro l hl
      rw [Finset.mem_filter] at hl
      exact (hmemS l).mpr (hdc i l (by omega) hyu)
    have hle := Finset.card_le_card hsub
    have hcard : (Finset.univ.filter (fun l : Fin j => l.val < i.val + 1)).card
        = i.val + 1 := card_fin_filter_lt j (i.val + 1) (by omega)
    rw [hcard] at hle
    show i.val < c
    exact hle
  have hcle : c ≤ j := by
    have h := Finset.card_le_univ S
    simpa using h
  have hhigh : ∀ i : Fin j, i.val < c → y i = u := by
    intro i hi
    have hsub : S ⊆ Finset.univ.filter (fun l : Fin j => l.val < c) := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow l ((hmemS l).mp hl)⟩
    have hcardt : (Finset.univ.filter (fun l : Fin j => l.val < c)).card = c :=
      card_fin_filter_lt j c hcle
    have heq : S = Finset.univ.filter (fun l : Fin j => l.val < c) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardt])
    have : i ∈ S := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact (hmemS i).mp this
  refine ⟨u, c, ?_, hcle, ?_⟩
  · have h0 : (⟨0, hj⟩ : Fin j) ∈ S := (hmemS _).mpr hmem0
    exact Finset.card_pos.mpr ⟨_, h0⟩
  · funext i
    show y i = (if i.val < c then u else pc3 u)
    by_cases hi : i.val < c
    · simp only [if_pos hi]
      exact hhigh i hi
    · simp only [if_neg hi]
      have hne : y i ≠ u := fun h => hi (hlow i h)
      have hpos : 0 < i.val := by
        rcases Nat.eq_zero_or_pos i.val with h0 | h0
        · exfalso
          exact hne (by rw [show i = ⟨0, hj⟩ from Fin.ext h0])
        · exact h0
      rcases htwo i hpos with h | h
      · exact absurd h hne
      · exact h

/-- The `p3`-avoiding words of length `j ≥ 1` are exactly the `3j` words
`ctWord u s` with `u : Fin 3` and `1 ≤ s ≤ j`. -/
theorem card_pAvoidWords_p3_succ {j : ℕ} (hj : 1 ≤ j) :
    (pAvoidWords p3 j).card = 3 * j := by
  classical
  have hbij : (Finset.univ : Finset (Fin 3 × Fin j)).card = (pAvoidWords p3 j).card := by
    refine Finset.card_bij
      (fun (x : Fin 3 × Fin j) (_ : x ∈ (Finset.univ : Finset (Fin 3 × Fin j))) =>
        ctWord (j := j) x.1 (x.2.val + 1)) ?_ ?_ ?_
    · intro x _
      have hs : 1 ≤ x.2.val + 1 := by omega
      exact (mem_pAvoidWords p3 _).mpr (ctWord_avoid (j := j) (u := x.1) (s := x.2.val + 1) hs)
    · intro x _ x' _ hEq
      have hfirst : x.1 = x'.1 := by
        have h := congrFun hEq ⟨0, hj⟩
        have h1 : ctWord (j := j) x.1 (x.2.val + 1) ⟨0, hj⟩ = x.1 := by
          simp only [ctWord]
          rw [if_pos (show (⟨0, hj⟩ : Fin j).val < x.2.val + 1 by simp)]
        have h2 : ctWord (j := j) x'.1 (x'.2.val + 1) ⟨0, hj⟩ = x'.1 := by
          simp only [ctWord]
          rw [if_pos (show (⟨0, hj⟩ : Fin j).val < x'.2.val + 1 by simp)]
        rw [h1, h2] at h
        exact h
      have hcountEq : x.2.val = x'.2.val := by
        have h1 := count_ctWord (j := j) (u := x.1) (s := x.2.val + 1) (by omega)
        have h2 := count_ctWord (j := j) (u := x'.1) (s := x'.2.val + 1) (by omega)
        have hsets : (Finset.univ.filter (fun i : Fin j =>
              ctWord (j := j) x.1 (x.2.val + 1) i = x.1))
            = (Finset.univ.filter (fun i : Fin j =>
              ctWord (j := j) x'.1 (x'.2.val + 1) i = x'.1)) := by
          rw [hEq, hfirst]
        rw [hsets] at h1
        omega
      exact Prod.ext hfirst (Fin.ext hcountEq)
    · intro w hw
      obtain ⟨u, s, hs1, hsj, hwe⟩ := avoid_eq_ctWord (j := j) hj ((mem_pAvoidWords p3 w).mp hw)
      refine ⟨(u, ⟨s - 1, by omega⟩), Finset.mem_univ _, ?_⟩
      show ctWord (j := j) u (s - 1 + 1) = w
      rw [show s - 1 + 1 = s from by omega]
      exact hwe.symm
  rw [← hbij]
  simp [Fintype.card_prod]

/-- The empty word is the only `p3`-avoiding word of length zero. -/
theorem card_pAvoidWords_p3_zero : (pAvoidWords p3 0).card = 1 := by
  have h : pAvoidWords p3 0 = Finset.univ := by
    ext f
    simp [pAvoidWords, PAvoid]
  rw [h]
  simp [Fintype.card_fun]

/-- The number of `p3`-avoiding words of length `j`. -/
theorem card_pAvoidWords_p3 (j : ℕ) :
    (pAvoidWords p3 j).card = if j = 0 then 1 else 3 * j := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [card_pAvoidWords_p3_zero]
    simp
  · rw [card_pAvoidWords_p3_succ hpos]
    have : ¬ (j = 0) := by omega
    simp [this]

end UniformTuran