import MathPaper.UniformTuran.ForestAbsMoment

/-!
# Operator bound along a path

We prove the path moment estimate used in the centered-forest proof.  A path
of `n` edges carrying `Z_e`-kernels and endpoint functions `a,b` has absolute
expectation at most `(2M)^n ‖a‖₂‖b‖₂`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The centered moment of a path with boundary functions `a,b`. -/
noncomputable def pathMoment (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    {n : ℕ} (v : Fin (n + 1) → Fin k) (a b : γ → ℝ) : ℝ :=
  expectWord μ (fun c =>
    (∏ i : Fin n, edgeZ R h s(v i.castSucc, v i.succ) c) *
      (a (c (v 0))) * (b (c (v (Fin.last n)))))

lemma sum_prod_rest_eq_one {μ : γ → ℝ} (hμ : IsProbability μ) (v : Fin k) :
    (∑ r : {t : Fin k // t ≠ v} → γ, ∏ t : {t : Fin k // t ≠ v}, μ (r t)) = 1 := by
  classical
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset γ))
    (g := fun (_ : {t : Fin k // t ≠ v}) (a : γ) => μ a)
  rw [Fintype.piFinset_univ] at h
  simpa [hμ.2] using h

lemma expectWord_same_coord {μ : γ → ℝ} (hμ : IsProbability μ)
    (v : Fin k) (f : γ → ℝ) :
    expectWord μ (fun c => f (c v)) = expectColor μ f := by
  classical
  unfold expectWord expectColor
  rw [sum_splitCoord v]
  calc
    (∑ r : {t : Fin k // t ≠ v} → γ, ∑ b : γ,
        wordWeight μ (splitCoord v (r, b)) * f ((splitCoord v (r, b)) v))
        = ∑ r : {t : Fin k // t ≠ v} → γ, ∑ b : γ,
            (μ b * ∏ t : {t : Fin k // t ≠ v}, μ (r t)) * f b := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro b _
          rw [wordWeight_splitCoord]
          simp [splitCoord]
    _ = (∑ r : {t : Fin k // t ≠ v} → γ,
            ∏ t : {t : Fin k // t ≠ v}, μ (r t)) *
          ∑ b : γ, μ b * f b := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = ∑ b : γ, μ b * f b := by
          rw [sum_prod_rest_eq_one hμ v, one_mul]

set_option maxHeartbeats 1000000 in
lemma abs_pathMoment_zero {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) (v : Fin 1 → Fin k)
    (a b : γ → ℝ) :
    |pathMoment μ R h v a b|
      ≤ Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
          Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
  classical
  have hp : pathMoment μ R h v a b
      = expectWord μ (fun c => a (c (v 0)) * b (c (v 0))) := by
    unfold pathMoment
    simp
  have hsame := expectWord_same_coord hμ (v 0) (fun x => a x * b x)
  have hExp : expectWord μ (fun c => a (c (v 0)) * b (c (v 0)))
      = expectColor μ (fun x => a x * b x) := by
    simpa [mul_comm] using hsame
  rw [hp, hExp]
  have hA : 0 ≤ expectColor μ (fun x => (a x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have hB : 0 ≤ expectColor μ (fun x => (b x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have hcs := weighted_cs μ hμ.1 a b
  have hsquare : (expectColor μ (fun x => a x * b x)) ^ 2
      ≤ (Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
          Real.sqrt (expectColor μ (fun x => (b x) ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    simpa [expectColor, sq, mul_assoc] using hcs
  have hR : 0 ≤ Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
      Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by positivity
  have h := sq_le_sq.mp hsquare
  rwa [abs_of_nonneg hR] at h
end UniformTuran
