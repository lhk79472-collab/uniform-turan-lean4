import MathPaper.UniformTuran.ForestTaylorEstimate

/-!
# Summing the centered-forest remainder

This file combines the centered forest moment bound with the incidence
count to evaluate the Taylor remainder's edge coefficient.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma sum_powerset_filter_mem_two_pow (S : Finset (Sym2 (Fin k)))
    (e : Sym2 (Fin k)) (he : e ∈ S) :
    (∑ u ∈ S.powerset.filter (fun u => 2 ≤ u.card ∧ e ∈ u),
        (2 : ℝ) ^ (u.card - 2))
      = ∑ s ∈ Finset.range (S.card + 1),
          if 2 ≤ s then (2 : ℝ) ^ (s - 2) *
            ((Nat.choose (S.card - 1) (s - 1)) : ℝ) else 0 := by
  classical
  rw [Finset.sum_filter, Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hs2 : 2 ≤ s
  · have hinner : (∑ u ∈ S.powersetCard s,
        if 2 ≤ u.card ∧ e ∈ u then (2 : ℝ) ^ (u.card - 2) else 0)
        = ∑ u ∈ S.powersetCard s,
            if e ∈ u then (2 : ℝ) ^ (s - 2) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      have hucard : u.card = s := (Finset.mem_powersetCard.mp hu).2
      rw [hucard]
      simp [hs2]
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [card_powersetCard_filter_mem he hs2, Finset.card_erase_of_mem he]
    simp [hs2]
    ring
  · have hinner : (∑ u ∈ S.powersetCard s,
        if 2 ≤ u.card ∧ e ∈ u then (2 : ℝ) ^ (u.card - 2) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hucard : u.card = s := (Finset.mem_powersetCard.mp hu).2
      rw [hucard]
      simp [hs2]
    rw [hinner]
    simp [hs2]

lemma sum_powerset_two_pow_mul_sum_edges (S : Finset (Sym2 (Fin k)))
    (w : Sym2 (Fin k) → ℝ) :
    (∑ u ∈ S.powerset.filter (fun u => 2 ≤ u.card),
        (2 : ℝ) ^ (u.card - 2) * ∑ e ∈ u, w e)
      = ∑ e ∈ S, w e *
          (∑ s ∈ Finset.range (S.card + 1),
            if 2 ≤ s then (2 : ℝ) ^ (s - 2) *
              ((Nat.choose (S.card - 1) (s - 1)) : ℝ) else 0) := by
  classical
  rw [Finset.sum_filter]
  calc
    (∑ u ∈ S.powerset, if 2 ≤ u.card then
        (2 : ℝ) ^ (u.card - 2) * ∑ e ∈ u, w e else 0)
        = ∑ u ∈ S.powerset, ∑ e ∈ S, if 2 ≤ u.card ∧ e ∈ u then
            (2 : ℝ) ^ (u.card - 2) * w e else 0 := by
          apply Finset.sum_congr rfl
          intro u hu
          have hsub : u ⊆ S := Finset.mem_powerset.mp hu
          have hsw : (∑ e ∈ u, w e) = ∑ e ∈ S, if e ∈ u then w e else 0 := by
            symm
            rw [← Finset.sum_filter]
            apply Finset.sum_subset
            · intro x hx
              exact (Finset.mem_filter.mp hx).2
            · intro x hx hxnot
              exact absurd (Finset.mem_filter.mpr ⟨hsub hx, hx⟩) hxnot
          rw [hsw]
          by_cases hu2 : 2 ≤ u.card
          · simp only [hu2, true_and]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            split_ifs with heu <;> ring
          · simp [hu2]
    _ = ∑ e ∈ S, ∑ u ∈ S.powerset,
          if 2 ≤ u.card ∧ e ∈ u then
            (2 : ℝ) ^ (u.card - 2) * w e else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ e ∈ S, w e *
          (∑ u ∈ S.powerset.filter (fun u => 2 ≤ u.card ∧ e ∈ u),
            (2 : ℝ) ^ (u.card - 2)) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum]
          rw [← Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro u hu
          ring
    _ = ∑ e ∈ S, w e *
          (∑ s ∈ Finset.range (S.card + 1),
            if 2 ≤ s then (2 : ℝ) ^ (s - 2) *
              ((Nat.choose (S.card - 1) (s - 1)) : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [sum_powerset_filter_mem_two_pow S e he]
end UniformTuran
