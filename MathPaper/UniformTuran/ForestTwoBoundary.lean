import MathPaper.UniformTuran.ForestWeightedAbs

/-!
# A two-boundary forest bound from weighted Cauchy–Schwarz

Combining `abs_weighted_forest_moment_le` for `φ = a²` and `φ = b²` with
Cauchy–Schwarz in the colouring space gives, for any two boundary vertices
`u,v` (possibly equal),
`|E[a(C_u)b(C_v)∏Z_e]| ≤ (2M)^{|E(H)|} ‖a‖₂‖b‖₂`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1000000 in
lemma expectWord_abs_boundary_product_le [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {H : SimpleGraph (Fin k)} (hHa : H.IsAcyclic) (u v : Fin k) (a b : γ → ℝ) :
    expectWord μ (fun c => |a (c u)| * |b (c v)| *
        ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|)
      ≤ (2 * M) ^ H.edgeSet.ncard *
          Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
          Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
  classical
  let W : (Fin k → γ) → ℝ := fun c =>
    ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|
  let ν : (Fin k → γ) → ℝ := fun c => wordWeight μ c * W c
  have hW0 : ∀ c, 0 ≤ W c := by
    intro c
    dsimp [W]
    exact Finset.prod_nonneg (fun e _ => abs_nonneg _)
  have hν0 : ∀ c, 0 ≤ ν c := by
    intro c
    dsimp [ν, wordWeight]
    exact mul_nonneg (Finset.prod_nonneg (fun t _ => hμ.1 (c t))) (hW0 c)
  have hcs := weighted_cs ν hν0 (fun c => |a (c u)|) (fun c => |b (c v)|)
  let A : ℝ := ∑ c : Fin k → γ, ν c * (|a (c u)|) ^ 2
  let B : ℝ := ∑ c : Fin k → γ, ν c * (|b (c v)|) ^ 2
  let L : ℝ := ∑ c : Fin k → γ, ν c * |a (c u)| * |b (c v)|
  have hA_abs : A = expectWord μ (fun c => (a (c u)) ^ 2 * W c) := by
    dsimp [A, ν, expectWord]
    apply Finset.sum_congr rfl
    intro c _
    simp [sq_abs]
    ring
  have hB_abs : B = expectWord μ (fun c => (b (c v)) ^ 2 * W c) := by
    dsimp [B, ν, expectWord]
    apply Finset.sum_congr rfl
    intro c _
    simp [sq_abs]
    ring
  have hAraw := abs_weighted_forest_moment_le (μ := μ) hμ R hM0 hh0 hh1 hhM hM
    hHa u (φ := fun x => (a x) ^ 2) (fun x => sq_nonneg _)
  have hBraw := abs_weighted_forest_moment_le (μ := μ) hμ R hM0 hh0 hh1 hhM hM
    hHa v (φ := fun x => (b x) ^ 2) (fun x => sq_nonneg _)
  have hA_le : A ≤ (2 * M) ^ H.edgeSet.ncard *
      expectColor μ (fun x => (a x) ^ 2) := by
    rw [hA_abs]
    simpa [W] using hAraw
  have hB_le : B ≤ (2 * M) ^ H.edgeSet.ncard *
      expectColor μ (fun x => (b x) ^ 2) := by
    rw [hB_abs]
    simpa [W] using hBraw
  have hA0 : 0 ≤ expectColor μ (fun x => (a x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have hB0 : 0 ≤ expectColor μ (fun x => (b x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg (fun c _ => by
      have := hν0 c
      positivity)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg (fun c _ => mul_nonneg (hν0 c) (sq_nonneg _))
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg (fun c _ => mul_nonneg (hν0 c) (sq_nonneg _))
  have hL_eq : expectWord μ (fun c => |a (c u)| * |b (c v)| *
      ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|) = L := by
    dsimp [L, ν, W, expectWord]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hL_eq]
  have hcs' : L ^ 2 ≤ A * B := by
    dsimp [L, A, B] at hcs ⊢
    simpa [pow_two] using hcs
  have hAB : 0 ≤ A * B := mul_nonneg hA_nonneg hB_nonneg
  have hA_mul_nonneg : 0 ≤ (2 * M) ^ H.edgeSet.ncard *
      expectColor μ (fun x => (a x) ^ 2) := by positivity
  have hB_mul_nonneg : 0 ≤ (2 * M) ^ H.edgeSet.ncard *
      expectColor μ (fun x => (b x) ^ 2) := by positivity
  have hsq : L ^ 2 ≤ ((2 * M) ^ H.edgeSet.ncard *
      Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
      Real.sqrt (expectColor μ (fun x => (b x) ^ 2))) ^ 2 := by
    calc
      L ^ 2 ≤ A * B := hcs'
      _ ≤ ((2 * M) ^ H.edgeSet.ncard *
            expectColor μ (fun x => (a x) ^ 2)) *
          ((2 * M) ^ H.edgeSet.ncard *
            expectColor μ (fun x => (b x) ^ 2)) := by
            exact mul_le_mul hA_le hB_le hB_nonneg hA_mul_nonneg
      _ = ((2 * M) ^ H.edgeSet.ncard) ^ 2 *
            (expectColor μ (fun x => (a x) ^ 2) *
              expectColor μ (fun x => (b x) ^ 2)) := by ring
      _ = ((2 * M) ^ H.edgeSet.ncard *
            Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
            Real.sqrt (expectColor μ (fun x => (b x) ^ 2))) ^ 2 := by
            have hring : ((2 * M) ^ H.edgeSet.ncard *
                Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
                Real.sqrt (expectColor μ (fun x => (b x) ^ 2))) ^ 2
                = (((2 * M) ^ H.edgeSet.ncard) ^ 2 *
                    (Real.sqrt (expectColor μ (fun x => (a x) ^ 2))) ^ 2 *
                    (Real.sqrt (expectColor μ (fun x => (b x) ^ 2))) ^ 2) := by ring
            rw [hring, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
            ring
  have hR_nonneg : 0 ≤ (2 * M) ^ H.edgeSet.ncard *
      Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
      Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
    positivity
  have h := sq_le_sq.mp hsq
  simpa [abs_of_nonneg hL_nonneg, abs_of_nonneg hR_nonneg] using h

set_option maxHeartbeats 1000000 in
theorem two_boundary_forest_moment_le [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {H : SimpleGraph (Fin k)} (hHa : H.IsAcyclic) (u v : Fin k) (a b : γ → ℝ) :
    |expectWord μ (fun c => a (c u) * b (c v) *
        ∏ e ∈ graphEdgeFinset H, edgeZ R h e c)|
      ≤ (2 * M) ^ H.edgeSet.ncard *
          Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
          Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
  classical
  let F : (Fin k → γ) → ℝ := fun c => a (c u) * b (c v) *
    ∏ e ∈ graphEdgeFinset H, edgeZ R h e c
  have h1 : |expectWord μ F| ≤ expectWord μ (fun c => |F c|) := by
    have hw0 : ∀ c : Fin k → γ, 0 ≤ wordWeight μ c := by
      intro c
      unfold wordWeight
      exact Finset.prod_nonneg (fun t _ => hμ.1 (c t))
    unfold expectWord
    calc
      |∑ c : Fin k → γ, wordWeight μ c * F c|
          ≤ ∑ c : Fin k → γ, |wordWeight μ c * F c| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c : Fin k → γ, wordWeight μ c * |F c| := by
            apply Finset.sum_congr rfl
            intro c _
            rw [abs_mul, abs_of_nonneg (hw0 c)]
  have h2 : (fun c : Fin k → γ => |F c|) =
      (fun c => |a (c u)| * |b (c v)| *
        ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|) := by
    funext c
    dsimp [F]
    simp [abs_mul, Finset.abs_prod]
  rw [h2] at h1
  exact le_trans h1 (expectWord_abs_boundary_product_le (μ := μ) hμ R
    hM0 hh0 hh1 hhM hM hHa u v a b)

end UniformTuran
