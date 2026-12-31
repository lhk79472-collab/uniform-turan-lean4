import MathPaper.UniformTuran.ForestRank
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Constants for the forest expansion

This file records the numerical and combinatorial constants appearing in
Section 4 of the paper: `c_r`, the counts `n_{k,r}` of bipartite graphs of
rank `r`, the quantity `J_k(M)` and the derivative `b_k'`.
-/

namespace UniformTuran

open Finset

section Constants

/-- The Taylor constant `c_r = (3^(r-1) - 1)/4` for `r ≥ 2`. -/
noncomputable def cr (r : ℕ) : ℝ := ((3 : ℝ) ^ (r - 1) - 1) / 4

lemma cr_nonneg {r : ℕ} (hr : 2 ≤ r) : 0 ≤ cr r := by
  unfold cr
  have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ (r - 1) := by
    have hpos : 0 < r - 1 := by omega
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  nlinarith

/-- The bipartite graphs on `Fin k` of graphic-matroid rank `r`. -/
noncomputable def bipartiteGraphs (k r : ℕ) : Finset (SimpleGraph (Fin k)) := by
  classical
  exact Finset.univ.filter (fun H : SimpleGraph (Fin k) =>
    H.IsBipartite ∧ graphRank H = r)

/-- `n_{k,r}`, the number of bipartite edge sets of rank `r` in `K_k`. -/
noncomputable def nkr (k r : ℕ) : ℕ := (bipartiteGraphs k r).card

/-- `J_k(M)` from equation `(eq:Jk)` of the paper. -/
noncomputable def Jk (k : ℕ) (M : ℝ) : ℝ :=
  ((Acoef k : ℝ))⁻¹ *
    ∑ r ∈ Finset.range k,
      if 2 ≤ r then (nkr k r : ℝ) * (r : ℝ) * cr r * M ^ (r - 2) else 0

lemma Jk_nonneg (k : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ Jk k M := by
  unfold Jk
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro r _
    split_ifs with hr
    · have hcr := cr_nonneg hr
      have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
      have hm : 0 ≤ M ^ (r - 2) := pow_nonneg hM _
      positivity
    · exact le_rfl

/-- The derivative `b_k'` of the polynomial `b_k`. -/
noncomputable def bkPrime (k : ℕ) (h : ℝ) : ℝ := deriv (bk k) h

end Constants

end UniformTuran
