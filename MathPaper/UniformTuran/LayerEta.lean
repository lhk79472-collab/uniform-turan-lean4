import MathPaper.UniformTuran.VarianceBound

/-!
# The sum of the two-layer slacks

This file proves equation `(eq:mixture-slacks)` of Section 3 of the paper:
the `η_{sr}` sum up to `((m-3)A_0 + 2t)/4`.
-/

namespace UniformTuran

open Finset

section SumAlgebra

/-- Splitting a double sum of `X + Y - Z` into the three double sums. -/
lemma sum_sum_add_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Y Z : ι → κ → ℝ) :
    (∑ i, ∑ j, (X i j + Y i j - Z i j))
      = (∑ i, ∑ j, X i j) + (∑ i, ∑ j, Y i j) - (∑ i, ∑ j, Z i j) := by
  have hinner : ∀ i : ι, (∑ j, (X i j + Y i j - Z i j))
      = (∑ j, X i j) + (∑ j, Y i j) - (∑ j, Z i j) := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Pulling a constant out of a double sum. -/
lemma sum_sum_mul_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℝ) (X : ι → κ → ℝ) :
    (∑ i, ∑ j, c * X i j) = c * ∑ i, ∑ j, X i j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

end SumAlgebra

section EtaSum

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- `(eq:mixture-slacks)`: the sum of the two-layer slacks `η_{sr}`. -/
lemma sum_eta_eq (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) :
    (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then
          (delta μ R (layerPos hk s) (layerSuccPos hk s)
            + delta μ R (layerPos hk r) (layerSuccPos hk r)
            + 2 * delta μ R (layerPos hk s) (layerSuccPos hk r)) / 4 - h
        else 0)
      = (((((k - 1 : ℕ) : ℝ) - 3) * layerA0 hk μ R h
        + 2 * layerT hk μ R h) / 4) := by
  classical
  have hpt : ∀ s r : Fin (k - 1),
      (if s < r then
        ((delta μ R (layerPos hk s) (layerSuccPos hk s)
          + delta μ R (layerPos hk r) (layerSuccPos hk r)
          + 2 * delta μ R (layerPos hk s) (layerSuccPos hk r)) / 4 - h)
      else 0)
      = (1 / 4) * (if s < r then
            (delta μ R (layerPos hk s) (layerSuccPos hk s)
              + delta μ R (layerPos hk r) (layerSuccPos hk r)) else 0)
        + (1 / 2) * (if s < r then
            delta μ R (layerPos hk s) (layerSuccPos hk r) else 0)
        - h * (if s < r then (1 : ℝ) else 0) := by
    intro s r
    by_cases hsr : s < r <;> simp [hsr] <;> ring
  have hS1 : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then
          (delta μ R (layerPos hk s) (layerSuccPos hk s)
            + delta μ R (layerPos hk r) (layerSuccPos hk r)) else 0)
      = (((k - 1 : ℕ) : ℝ) - 1) * layerD0 hk μ R := by
    have h := sum_lt_add (k - 1)
      (fun s : Fin (k - 1) => delta μ R (layerPos hk s) (layerSuccPos hk s))
    simpa [layerD0] using h
  have hS2 : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then delta μ R (layerPos hk s) (layerSuccPos hk r) else 0)
      = layerD1 hk μ R := rfl
  have hS3 : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then (1 : ℝ) else 0)
      = (((k - 1 : ℕ) : ℝ) * ((((k - 1 : ℕ) : ℝ) - 1) / 2)) := by
    have h := sum_lt_add (k - 1) (fun _ : Fin (k - 1) => (1 : ℝ))
    have hsum1 : (∑ s : Fin (k - 1), (1 : ℝ)) = ((k - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    have h2 : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then ((1 : ℝ) + 1) else 0)
        = 2 * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            if s < r then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hsr : s < r <;> simp [hsr] <;> norm_num
    rw [h2, hsum1] at h
    linarith
  have hA : (Acoef k : ℝ)
      = ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) + 1) / 2 := by
    have hk1 : 1 ≤ k := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]
      norm_num
    rw [Acoef_cast hk1, hcast]
    ring
  calc
    (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then
          (delta μ R (layerPos hk s) (layerSuccPos hk s)
            + delta μ R (layerPos hk r) (layerSuccPos hk r)
            + 2 * delta μ R (layerPos hk s) (layerSuccPos hk r)) / 4 - h
        else 0)
        = ∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            ((1 / 4) * (if s < r then
                (delta μ R (layerPos hk s) (layerSuccPos hk s)
                  + delta μ R (layerPos hk r) (layerSuccPos hk r)) else 0)
              + (1 / 2) * (if s < r then
                  delta μ R (layerPos hk s) (layerSuccPos hk r) else 0)
              - h * (if s < r then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro r _
          exact hpt s r
    _ = (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            (1 / 4) * (if s < r then
              (delta μ R (layerPos hk s) (layerSuccPos hk s)
                + delta μ R (layerPos hk r) (layerSuccPos hk r)) else 0))
          + (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            (1 / 2) * (if s < r then
              delta μ R (layerPos hk s) (layerSuccPos hk r) else 0))
          - (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            h * (if s < r then (1 : ℝ) else 0)) :=
        sum_sum_add_sub _ _ _
    _ = (1 / 4) * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            if s < r then
              (delta μ R (layerPos hk s) (layerSuccPos hk s)
                + delta μ R (layerPos hk r) (layerSuccPos hk r)) else 0)
          + (1 / 2) * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            if s < r then delta μ R (layerPos hk s) (layerSuccPos hk r) else 0)
          - h * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            if s < r then (1 : ℝ) else 0) := by
        simp only [sum_sum_mul_left]
    _ = (1 / 4) * ((((k - 1 : ℕ) : ℝ) - 1) * layerD0 hk μ R)
          + (1 / 2) * layerD1 hk μ R
          - h * (((k - 1 : ℕ) : ℝ) * ((((k - 1 : ℕ) : ℝ) - 1) / 2)) := by
        rw [hS1, hS2, hS3]
    _ = (((((k - 1 : ℕ) : ℝ) - 3) * layerA0 hk μ R h
          + 2 * layerT hk μ R h) / 4) := by
        dsimp [layerA0, layerT, layerS]
        rw [hA]
        ring

end EtaSum

end UniformTuran
