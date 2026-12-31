import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# The polynomials and weight functions appearing in the main theorem
-/

namespace UniformTuran

open Finset

/-- `A = binom(k, 2)`. -/
def Acoef (k : ℕ) : ℕ := k * (k - 1) / 2

/-- `D = 3 * binom(k, 4)`. -/
def Dcoef (k : ℕ) : ℕ := 3 * Nat.choose k 4

/-- `P_j(y) = sum_{i=0}^j S(j,i) * prod_{s=0}^{i-1} (y - 2s)`,
where `S(j,i)` is the Stirling number of the second kind. -/
noncomputable def Pj (j : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1),
    (Nat.stirlingSecond j i : ℝ) * ∏ s ∈ Finset.range i, (y - 2 * (s : ℝ))

/-- `b_k(h) = h^k P_k(1/h)`, evaluated as a real function. -/
noncomputable def bk (k : ℕ) (h : ℝ) : ℝ := h ^ k * Pj k h⁻¹

/-- `B_k(q) = b_k(1/q)`. -/
noncomputable def Bk (k : ℕ) (q : ℕ) : ℝ := bk k ((q : ℝ)⁻¹)

/-- Coefficients `α_0 = 1`, `α_j = 3j` for `j ≥ 1`. -/
noncomputable def exWeight (j : ℕ) : ℝ := if j = 0 then 1 else 3 * (j : ℝ)

/-- `W(x) = sum_{j=0}^k binom(k,j) α_j x^j P_{k-j}(q-3)`. -/
noncomputable def Wk (k q : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * exWeight j * x ^ j * Pj (k - j) ((q : ℝ) - 3)

/-- `G(x) = W(x) / (q - 3 + 3x)^k`. -/
noncomputable def Gk (k q : ℕ) (x : ℝ) : ℝ :=
  Wk k q x / ((q : ℝ) - 3 + 3 * x) ^ k

/-! ### Constants for the explicit threshold `Q_k` of Theorem 1.3 -/

noncomputable def Lk (k : ℕ) : ℝ := (k : ℝ) * (Acoef k : ℝ)
noncomputable def ck (k : ℕ) : ℝ := 24 * (k : ℝ) - 56
noncomputable def Nk (k : ℕ) : ℝ := (2 : ℝ) ^ Acoef k
noncomputable def Cstar (k : ℕ) : ℝ := ((3 : ℝ) ^ (k - 2) - 1) / 4
noncomputable def Ek (k : ℕ) : ℝ := Nk k * ((k : ℝ) - 1) / (Acoef k : ℝ)
noncomputable def Uk (k : ℕ) : ℝ := ((Acoef k : ℝ) - 1) * (1 + ck k * Lk k / 2)
noncomputable def Vstar (k : ℕ) : ℝ := Ek k * (1 + ck k * Cstar k * Lk k ^ 2)

/-- The explicit threshold `Q_k` from the paper. -/
noncomputable def Qk (k : ℕ) : ℕ :=
  Nat.ceil (max (max (8 * Nk k * Lk k) (4 * Uk k)) (2 * Real.sqrt (Vstar k)))

end UniformTuran