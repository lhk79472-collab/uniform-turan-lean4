import MathPaper.UniformTuran.Section5UnionBound

/-!
# Finite weighted union bounds for events on colourings

We package the pointwise indicator inequalities for finite unions into two
induction lemmas (union upper bound and Bonferroni lower bound) for an
arbitrary nonnegative weight function on the words.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]

/-- Weighted probability of an event under an arbitrary weight on words. -/
noncomputable def wEv (W : α → ℝ) (P : α → Prop) [DecidablePred P] : ℝ :=
  ∑ x : α, W x * (if P x then (1 : ℝ) else 0)

lemma wEv_nonneg {W : α → ℝ} (hW : ∀ x, 0 ≤ W x) (P : α → Prop) [DecidablePred P] :
    0 ≤ wEv W P := by
  unfold wEv
  exact Finset.sum_nonneg (fun x _ => by
    by_cases h : P x <;> simp [h, hW x])

lemma wEv_congr {W : α → ℝ} {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x) :
    wEv W P = wEv W Q := by
  unfold wEv
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : P x
  · have hq : Q x := (h x).mp hp
    simp [hp, hq]
  · have hq : ¬ Q x := fun hh => hp ((h x).mpr hh)
    simp [hp, hq]

lemma wEv_or_le {W : α → ℝ} (hW : ∀ x, 0 ≤ W x) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] :
    wEv W (fun x => P x ∨ Q x) ≤ wEv W P + wEv W Q := by
  unfold wEv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq, hW x]

lemma wEv_or_add_and {W : α → ℝ} {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] :
    wEv W (fun x => P x ∨ Q x) + wEv W (fun x => P x ∧ Q x)
      = wEv W P + wEv W Q := by
  unfold wEv
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

lemma wEv_union_le_sum {W : α → ℝ} (hW : ∀ x, 0 ≤ W x)
    (s : Finset ι) (Q : ι → α → Prop) [∀ i, DecidablePred (Q i)] :
    wEv W (fun x => ∃ i ∈ s, Q i x) ≤ ∑ i ∈ s, wEv W (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [wEv]
  | insert a s ha ih =>
      have hrew : (fun x => ∃ i ∈ insert a s, Q i x)
          = (fun x => Q a x ∨ ∃ i ∈ s, Q i x) := by
        funext x
        apply propext
        constructor
        · intro h
          rcases h with ⟨i, hi, hQi⟩
          rw [Finset.mem_insert] at hi
          rcases hi with rfl | hi
          · exact Or.inl hQi
          · exact Or.inr ⟨i, hi, hQi⟩
        · intro h
          rcases h with h | ⟨i, hi, hQi⟩
          · exact ⟨a, Finset.mem_insert_self a s, h⟩
          · exact ⟨i, Finset.mem_insert_of_mem hi, hQi⟩
      have hwEq : wEv W (fun x => ∃ i ∈ insert a s, Q i x)
          = wEv W (fun x => Q a x ∨ ∃ i ∈ s, Q i x) := by
        apply wEv_congr
        intro x
        exact iff_of_eq (congrFun hrew x)
      rw [hwEq]
      calc
        wEv W (fun x => Q a x ∨ ∃ i ∈ s, Q i x)
            ≤ wEv W (Q a) + wEv W (fun x => ∃ i ∈ s, Q i x) :=
              wEv_or_le hW
        _ ≤ wEv W (Q a) + ∑ i ∈ s, wEv W (Q i) := by
              gcongr
        _ = ∑ i ∈ insert a s, wEv W (Q i) := by
              rw [Finset.sum_insert ha]

lemma wEv_union_ge_sum_sub_pairs {W : α → ℝ} (hW : ∀ x, 0 ≤ W x)
    (s : Finset ι) (Q : ι → α → Prop) [∀ i, DecidablePred (Q i)] :
    wEv W (fun x => ∃ i ∈ s, Q i x)
      ≥ (∑ i ∈ s, wEv W (Q i))
        - (1 / 2) * (∑ i ∈ s, ∑ j ∈ s,
            if i ≠ j then wEv W (fun x => Q i x ∧ Q j x) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [wEv]
  | insert a s ha ih =>
      let U : α → Prop := fun x => ∃ i ∈ s, Q i x
      let E : ι → ι → ℝ := fun i j => wEv W (fun x => Q i x ∧ Q j x)
      let pairs : Finset ι → ℝ := fun t =>
        ∑ i ∈ t, ∑ j ∈ t, if i ≠ j then E i j else 0
      have hU' : (fun x => ∃ i ∈ insert a s, Q i x)
          = (fun x => Q a x ∨ U x) := by
        funext x
        apply propext
        constructor
        · intro h
          rcases h with ⟨i, hi, hQi⟩
          rw [Finset.mem_insert] at hi
          rcases hi with rfl | hi
          · exact Or.inl hQi
          · exact Or.inr ⟨i, hi, hQi⟩
        · intro h
          rcases h with h | ⟨i, hi, hQi⟩
          · exact ⟨a, Finset.mem_insert_self a s, h⟩
          · exact ⟨i, Finset.mem_insert_of_mem hi, hQi⟩
      have hsymm : ∀ i : ι, E a i = E i a := by
        intro i
        apply wEv_congr
        intro x
        exact and_comm
      have hpair : pairs (insert a s) = pairs s + 2 * ∑ i ∈ s, E a i := by
        dsimp [pairs]
        rw [Finset.sum_insert ha]
        have hrowA : (∑ j ∈ insert a s, if a ≠ j then E a j else 0)
            = ∑ j ∈ s, E a j := by
          rw [Finset.sum_insert ha]
          simp
          apply Finset.sum_congr rfl
          intro j hj
          have haj : a ≠ j := fun h => ha (h ▸ hj)
          simp [haj]
        have hrow : ∀ i ∈ s,
            (∑ j ∈ insert a s, if i ≠ j then E i j else 0)
              = (∑ j ∈ s, if i ≠ j then E i j else 0) + E i a := by
          intro i hi
          rw [Finset.sum_insert ha]
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          simp [hia]
          ring
        rw [hrowA]
        rw [Finset.sum_congr rfl hrow]
        rw [Finset.sum_add_distrib]
        have hsymsum : (∑ i ∈ s, E i a) = ∑ i ∈ s, E a i := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hsymm i).symm
        rw [hsymsum]
        ring
      have hUor : wEv W (fun x => ∃ i ∈ insert a s, Q i x)
          = wEv W (fun x => Q a x ∨ U x) := by
        apply wEv_congr
        intro x
        exact iff_of_eq (congrFun hU' x)
      rw [hUor]
      have hor := wEv_or_add_and (W := W) (P := Q a) (Q := U)
      have hpair_a : pairs (insert a s) = pairs s + 2 * ∑ i ∈ s, E a i := hpair
      have hUint : wEv W (fun x => Q a x ∧ U x)
          ≤ ∑ i ∈ s, E a i := by
        have hle := wEv_union_le_sum hW s (fun i x => Q a x ∧ Q i x)
        have heq : (fun x => ∃ i ∈ s, Q a x ∧ Q i x)
            = (fun x => Q a x ∧ U x) := by
          funext x
          apply propext
          constructor
          · intro h
            rcases h with ⟨i, hi, h1, h2⟩
            exact ⟨h1, ⟨i, hi, h2⟩⟩
          · intro h
            rcases h with ⟨h1, i, hi, h2⟩
            exact ⟨i, hi, h1, h2⟩
        have hweq : wEv W (fun x => ∃ i ∈ s, Q a x ∧ Q i x)
            = wEv W (fun x => Q a x ∧ U x) := by
          apply wEv_congr
          intro x
          exact iff_of_eq (congrFun heq x)
        rw [hweq] at hle
        exact hle
      have hIH : (∑ i ∈ s, wEv W (Q i)) - (1 / 2) * pairs s
          ≤ wEv W U := by
        simpa [pairs] using ih
      have hstep : wEv W (fun x => Q a x ∨ U x)
          ≥ (∑ i ∈ s, wEv W (Q i)) - (1 / 2) * pairs s + wEv W (Q a)
              - ∑ i ∈ s, E a i := by
        linarith
      calc
        wEv W (fun x => Q a x ∨ U x)
            ≥ (∑ i ∈ s, wEv W (Q i)) - (1 / 2) * pairs s + wEv W (Q a)
                - ∑ i ∈ s, E a i := hstep
        _ = (∑ i ∈ insert a s, wEv W (Q i))
              - (1 / 2) * pairs (insert a s) := by
            rw [Finset.sum_insert ha]
            rw [hpair_a]
            ring
        _ = (∑ i ∈ insert a s, wEv W (Q i))
              - (1 / 2) * (∑ i ∈ insert a s, ∑ j ∈ insert a s,
                if i ≠ j then wEv W (fun x => Q i x ∧ Q j x) else 0) := rfl

end UniformTuran
