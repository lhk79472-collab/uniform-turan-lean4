import MathPaper.UniformTuran.ForestTaylor

/-!
# The `L²` operator bound for a centered bad-edge kernel

For functions `a,b` of a single colour, the centered kernel `Z_e` satisfies
`|E[Z_e a(C_i)b(C_j)]| ≤ 2M ‖a‖₂‖b‖₂`.  We prove the slice form first; the
passage from word expectations to two-coordinate sums is a separate Fubini
step.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The absolute slice kernel `|1_{bad} - h|`. -/
noncomputable def absSlice (R : PairRelations k γ) (i j : Fin k) (h : ℝ)
    (x y : γ) : ℝ :=
  |badSlice R i j x y - h|

/-- The two-coordinate integral of a slice kernel against one-coordinate
functions. -/
noncomputable def pairIntegral (μ : γ → ℝ) (F : γ → γ → ℝ)
    (a b : γ → ℝ) : ℝ :=
  ∑ x, μ x * ∑ y, μ y * F x y * a x * b y

set_option maxHeartbeats 2000000 in
lemma abs_pairIntegral_centered_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (hij : i < j) {M h : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M) (a b : γ → ℝ) :
    |pairIntegral μ (fun x y => badSlice R i j x y - h) a b|
      ≤ 2 * M *
          Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
          Real.sqrt (expectColor μ (fun y => (b y) ^ 2)) := by
  classical
  let K : γ → γ → ℝ := absSlice R i j h
  let inner : γ → ℝ := fun x => ∑ y, μ y * K x y * |b y|
  have hKnonneg : ∀ x y, 0 ≤ K x y := fun x y => abs_nonneg _
  have hAb : 0 ≤ expectColor μ (fun x => (a x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have hBb : 0 ≤ expectColor μ (fun y => (b y) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (hμ.1 y) (sq_nonneg _))
  -- absolute value of the signed pair integral is bounded by the absolute
  -- kernel integral
  have hS : |pairIntegral μ (fun x y => badSlice R i j x y - h) a b|
      ≤ ∑ x, μ x * |a x| * inner x := by
    unfold pairIntegral
    calc
      |∑ x, μ x * ∑ y, μ y * (badSlice R i j x y - h) * a x * b y|
          ≤ ∑ x, |μ x * ∑ y, μ y * (badSlice R i j x y - h) * a x * b y| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, μ x * ∑ y, μ y * K x y * |a x| * |b y| := by
            apply Finset.sum_le_sum
            intro x _
            rw [abs_mul, abs_of_nonneg (hμ.1 x)]
            apply mul_le_mul_of_nonneg_left _ (hμ.1 x)
            calc
              |∑ y, μ y * (badSlice R i j x y - h) * a x * b y|
                  ≤ ∑ y, |μ y * (badSlice R i j x y - h) * a x * b y| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ y, μ y * K x y * |a x| * |b y| := by
                    apply Finset.sum_le_sum
                    intro y _
                    simp only [abs_mul, abs_of_nonneg (hμ.1 y)]
                    simp [K, absSlice]
      _ = ∑ x, μ x * |a x| * inner x := by
            apply Finset.sum_congr rfl
            intro x _
            unfold inner
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            ring
  -- inner Cauchy--Schwarz
  have hInnerSq : ∀ x, inner x ^ 2
      ≤ (∑ y, μ y * K x y) * (∑ y, μ y * K x y * (b y) ^ 2) := by
    intro x
    have hcs := weighted_cs (fun y => μ y * K x y)
      (fun y => mul_nonneg (hμ.1 y) (hKnonneg x y)) (fun y => |b y|) (fun _ => 1)
    simpa [inner, sq_abs, mul_comm] using hcs
  -- bound the weighted sum of squared inner terms
  have hSumInner : ∑ x, μ x * inner x ^ 2
      ≤ 2 * M * (2 * M * expectColor μ (fun y => (b y) ^ 2)) := by
    have hstep1 : ∑ x, μ x * inner x ^ 2
        ≤ ∑ x, (2 * M * μ x) * (∑ y, μ y * K x y * (b y) ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      calc
        μ x * inner x ^ 2
            ≤ μ x * ((∑ y, μ y * K x y) *
                (∑ y, μ y * K x y * (b y) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hInnerSq x) (hμ.1 x)
        _ = (μ x * ∑ y, μ y * K x y) *
                (∑ y, μ y * K x y * (b y) ^ 2) := by ring
        _ ≤ (2 * M * μ x) * (∑ y, μ y * K x y * (b y) ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg
                (fun y _ => mul_nonneg (mul_nonneg (hμ.1 y) (hKnonneg x y)) (sq_nonneg _)))
              exact row_sum_abs_centered_le hμ R hij hM0 hh0 hh1 hhM hM x
    have hstep2 : ∑ x, (2 * M * μ x) * (∑ y, μ y * K x y * (b y) ^ 2)
        = 2 * M * ∑ x, μ x * (∑ y, μ y * K x y * (b y) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    have hstep3 : ∑ x, μ x * (∑ y, μ y * K x y * (b y) ^ 2)
        ≤ 2 * M * expectColor μ (fun y => (b y) ^ 2) := by
      calc
        ∑ x, μ x * (∑ y, μ y * K x y * (b y) ^ 2)
            = ∑ x, ∑ y, μ x * (μ y * K x y * (b y) ^ 2) := by
                apply Finset.sum_congr rfl
                intro x _
                rw [Finset.mul_sum]
        _ = ∑ y, ∑ x, μ x * (μ y * K x y * (b y) ^ 2) := Finset.sum_comm
        _ = ∑ y, μ y * (b y) ^ 2 * (∑ x, μ x * K x y) := by
                apply Finset.sum_congr rfl
                intro y _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro x _
                ring
        _ ≤ ∑ y, μ y * (b y) ^ 2 * (2 * M) := by
                apply Finset.sum_le_sum
                intro y _
                have hc := col_sum_abs_centered_le hμ R hij hM0 hh0 hh1 hhM hM y
                by_cases hy : μ y = 0
                · simp [hy]
                · have hypos : 0 < μ y := lt_of_le_of_ne (hμ.1 y) (Ne.symm hy)
                  have hc' : μ y * (∑ x, μ x * K x y) ≤ μ y * (2 * M) := by
                    simpa [mul_comm, K, absSlice] using hc
                  have hle : ∑ x, μ x * K x y ≤ 2 * M :=
                    le_of_mul_le_mul_left hc' hypos
                  exact mul_le_mul_of_nonneg_left hle
                    (mul_nonneg (hμ.1 y) (sq_nonneg _))
        _ = 2 * M * expectColor μ (fun y => (b y) ^ 2) := by
                unfold expectColor
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro y _
                ring
    calc
      ∑ x, μ x * inner x ^ 2
          ≤ ∑ x, (2 * M * μ x) * (∑ y, μ y * K x y * (b y) ^ 2) := hstep1
      _ = 2 * M * ∑ x, μ x * (∑ y, μ y * K x y * (b y) ^ 2) := hstep2
      _ ≤ 2 * M * (2 * M * expectColor μ (fun y => (b y) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left hstep3
            positivity
  -- outer Cauchy--Schwarz
  have houter := weighted_cs μ hμ.1 (fun x => |a x|) inner
  have hSsq : (∑ x, μ x * |a x| * inner x) ^ 2
      ≤ expectColor μ (fun x => (a x) ^ 2) *
          (2 * M * (2 * M * expectColor μ (fun y => (b y) ^ 2))) := by
    calc
      (∑ x, μ x * |a x| * inner x) ^ 2
          ≤ (∑ x, μ x * |a x| ^ 2) * ∑ x, μ x * inner x ^ 2 := houter
      _ = expectColor μ (fun x => (a x) ^ 2) * ∑ x, μ x * inner x ^ 2 := by
            rw [show (∑ x, μ x * |a x| ^ 2) = expectColor μ (fun x => (a x) ^ 2) by
              unfold expectColor
              apply Finset.sum_congr rfl
              intro x _
              rw [sq_abs]]
      _ ≤ expectColor μ (fun x => (a x) ^ 2) *
            (2 * M * (2 * M * expectColor μ (fun y => (b y) ^ 2))) := by
            apply mul_le_mul_of_nonneg_left hSumInner hAb
  have hSnonneg : 0 ≤ ∑ x, μ x * |a x| * inner x := by
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg
    · apply mul_nonneg (hμ.1 x) (abs_nonneg _)
    · unfold inner
      apply Finset.sum_nonneg
      intro y _
      exact mul_nonneg (mul_nonneg (hμ.1 y) (hKnonneg x y)) (abs_nonneg _)
  have hRnonneg : 0 ≤ 2 * M *
      Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
      Real.sqrt (expectColor μ (fun y => (b y) ^ 2)) := by positivity
  have hRpow : (2 * M *
      Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
      Real.sqrt (expectColor μ (fun y => (b y) ^ 2))) ^ 2
      = expectColor μ (fun x => (a x) ^ 2) *
          (2 * M * (2 * M * expectColor μ (fun y => (b y) ^ 2))) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hAb, Real.sq_sqrt hBb]
    ring
  have hFinSq : (∑ x, μ x * |a x| * inner x) ^ 2 ≤
      (2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
        Real.sqrt (expectColor μ (fun y => (b y) ^ 2))) ^ 2 := by
    rw [hRpow]
    exact hSsq
  have hFin := (sq_le_sq.mp hFinSq)
  rw [abs_of_nonneg hSnonneg, abs_of_nonneg hRnonneg] at hFin
  exact hS.trans hFin

end UniformTuran
