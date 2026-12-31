import MathPaper.UniformTuran.LeafIntegral

/-!
# Residuals `ε_e^v`, `Δ_e`, `V_e`

This file introduces the residuals of Section 4 (equation `(eq:residuals)`)
and proves the basic Cauchy--Schwarz consequence `Δ_e^2 ≤ V_e / 2`.
-/

namespace UniformTuran

open Finset

section VarianceIdentity

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The variance identity `(E f)^2 ≤ E(f^2)` for a probability law. -/
lemma sq_expectColor_le_expectColor_sq {μ : γ → ℝ} (hμ : IsProbability μ)
    (f : γ → ℝ) :
    (expectColor μ f) ^ 2 ≤ expectColor μ (fun a => (f a) ^ 2) := by
  classical
  let e : ℝ := expectColor μ f
  have hnonneg : 0 ≤ expectColor μ (fun a => (f a - e) ^ 2) :=
    expectColor_nonneg hμ.1 _ (fun a => sq_nonneg _)
  have hcalc : expectColor μ (fun a => (f a - e) ^ 2)
      = expectColor μ (fun a => (f a) ^ 2) - e ^ 2 := by
    dsimp [e, expectColor]
    calc
      (∑ a : γ, μ a * (f a - ∑ b : γ, μ b * f b) ^ 2)
          = ∑ a : γ, (μ a * (f a) ^ 2
              - 2 * (∑ b : γ, μ b * f b) * (μ a * f a)
              + (∑ b : γ, μ b * f b) ^ 2 * μ a) := by
                apply Finset.sum_congr rfl
                intro a _
                ring
      _ = (∑ a : γ, μ a * (f a) ^ 2)
            - 2 * (∑ b : γ, μ b * f b) * (∑ a : γ, μ a * f a)
            + (∑ b : γ, μ b * f b) ^ 2 * ∑ a : γ, μ a := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ a : γ, μ a * (f a) ^ 2)
            - (∑ b : γ, μ b * f b) ^ 2 := by
                rw [hμ.2]
                ring
  have h := hnonneg
  rw [hcalc] at h
  dsimp [e] at h
  linarith

end VarianceIdentity

section ResidualDefs

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The two directed residuals of an edge: `(f_{ij}^i − h)^2` and
`(f_{ij}^j − h)^2` averaged over the colour. -/
noncomputable def Ve (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (i j : Fin k) : ℝ :=
  expectColor μ (fun a => (fcond μ R i j i a - h) ^ 2)
    + expectColor μ (fun a => (fcond μ R i j j a - h) ^ 2)

/-- `Δ_e = δ_e - h`. -/
noncomputable def Delta (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (i j : Fin k) : ℝ :=
  delta μ R i j - h

lemma delta_sub_eq_expect_fcond_sub {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (i j v : Fin k) (h : ℝ) :
    delta μ R i j - h
      = expectColor μ (fun a => fcond μ R i j v a - h) := by
  calc
    delta μ R i j - h
        = expectColor μ (fun a => fcond μ R i j v a)
            - expectColor μ (fun _ : γ => h) := by
              rw [delta_eq_expect_fcond μ R i j v, expectColor_const h hμ.2]
    _ = expectColor μ (fun a => fcond μ R i j v a - h) := by
              rw [← expectColor_sub]

lemma Delta_sq_le_half_Ve {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (_hij : i < j) (h : ℝ) :
    (Delta μ R h i j) ^ 2 ≤ Ve μ R h i j / 2 := by
  classical
  have hD : Delta μ R h i j
      = expectColor μ (fun a => fcond μ R i j i a - h) :=
    delta_sub_eq_expect_fcond_sub hμ R i j i h
  have hD' : Delta μ R h i j
      = expectColor μ (fun a => fcond μ R i j j a - h) :=
    delta_sub_eq_expect_fcond_sub hμ R i j j h
  have h1 := sq_expectColor_le_expectColor_sq hμ
    (fun a => fcond μ R i j i a - h)
  have h2 := sq_expectColor_le_expectColor_sq hμ
    (fun a => fcond μ R i j j a - h)
  rw [← hD] at h1
  rw [← hD'] at h2
  dsimp [Ve]
  nlinarith

end ResidualDefs

end UniformTuran
