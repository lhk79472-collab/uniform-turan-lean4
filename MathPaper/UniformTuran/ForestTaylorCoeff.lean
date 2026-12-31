import MathPaper.UniformTuran.ForestTaylorRemainderBound

/-!
# The binomial coefficient identity for `cr`

`forestTaylorCoeff r = (3^(r-1)-1)/4 = cr r` for `r ≥ 2`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma forestTaylorCoeff_eq_cr {r : ℕ} (hr : 2 ≤ r) :
    forestTaylorCoeff r = cr r := by
  classical
  set n : ℕ := r - 1 with hn
  have hr_eq : r = n + 1 := by omega
  rw [hr_eq]
  unfold forestTaylorCoeff cr
  have hsub1 : n + 1 - 1 = n := by omega
  simp only [hsub1]
  have hshift : (∑ s ∈ Finset.range (n + 1 + 1),
      if 2 ≤ s then (2 : ℝ) ^ (s - 2) *
        ((Nat.choose (n) (s - 1)) : ℝ) else 0)
      = ∑ k ∈ Finset.range n,
          (2 : ℝ) ^ k * ((Nat.choose n (k + 1)) : ℝ) := by
    have h := Finset.sum_range_add
      (f := fun s : ℕ => if 2 ≤ s then (2 : ℝ) ^ (s - 2) *
          ((Nat.choose (n) (s - 1)) : ℝ) else 0)
      2 n
    have hfirst : (∑ s ∈ Finset.range 2,
        (if 2 ≤ s then (2 : ℝ) ^ (s - 2) *
          ((Nat.choose (n) (s - 1)) : ℝ) else 0)) = 0 := by
      simp [Finset.sum_range_succ]
    rw [show n + 1 + 1 = 2 + n by omega, h, hfirst, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    have hk : 2 ≤ k + 2 := by omega
    have hsub : k + 2 - 1 = k + 1 := by omega
    have hsub2 : k + 2 - 2 = k := by omega
    simp [hk, hsub, hsub2]
    rw [show 1 + k = k + 1 by omega]
  have hbin := add_pow (2 : ℝ) 1 n
  norm_num at hbin
  have hbin' : (3 : ℝ) ^ n
      = ∑ m ∈ Finset.range (n + 1),
          (2 : ℝ) ^ m * ((Nat.choose n m) : ℝ) := by
    simpa using hbin
  have hsplit := Finset.sum_range_succ' (fun m : ℕ =>
      (2 : ℝ) ^ m * ((Nat.choose n m) : ℝ)) n
  have hdouble : (∑ k ∈ Finset.range n,
      (2 : ℝ) ^ (k + 1) * ((Nat.choose n (k + 1)) : ℝ))
      = 2 * ∑ k ∈ Finset.range n,
          (2 : ℝ) ^ k * ((Nat.choose n (k + 1)) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring
  have hsplit' : (∑ m ∈ Finset.range (n + 1),
      (2 : ℝ) ^ m * ((Nat.choose n m) : ℝ))
      = 2 * ∑ k ∈ Finset.range n,
          (2 : ℝ) ^ k * ((Nat.choose n (k + 1)) : ℝ) + 1 := by
    rw [hsplit, hdouble]
    simp
  rw [hshift, hbin']
  rw [hsplit']
  ring

theorem forest_taylor_of_centered_cr {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) (H : SimpleGraph (Fin k)) {M : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hhM : h ≤ M)
    (hcenter : ∀ u, u ⊆ graphEdgeFinset H → 2 ≤ u.card →
      |centeredForestMoment μ R h u|
        ≤ (1 / 2) * (2 * M) ^ (u.card - 2) *
            ∑ e ∈ u, edgeVe μ R h e)
    (hr : 2 ≤ (graphEdgeFinset H).card) :
    |pGraph μ R H - h ^ (graphEdgeFinset H).card -
        h ^ ((graphEdgeFinset H).card - 1) *
          (∑ e ∈ graphEdgeFinset H, edgeDelta μ R h e)|
      ≤ cr (graphEdgeFinset H).card *
          M ^ ((graphEdgeFinset H).card - 2) *
          ∑ e ∈ graphEdgeFinset H, edgeVe μ R h e := by
  have h := forest_taylor_of_centered hμ R h H hM0 hh0 hhM hcenter
  rwa [forestTaylorCoeff_eq_cr hr] at h
