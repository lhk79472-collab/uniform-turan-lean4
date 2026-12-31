import MathPaper.UniformTuran.ForestConstraintCount
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial extension of the identity `b_k(1/q) = ∑_{H bipartite} (-1)^|H| q^{-r(H)}`
-/

namespace UniformTuran

open Finset Polynomial

attribute [local instance] Classical.propDecidable

noncomputable def bipPoly (k : ℕ) : Polynomial ℝ :=
  ∑ T ∈ (allEdges k).powerset,
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
      Polynomial.C ((-1 : ℝ) ^ T.card) *
        Polynomial.X ^ graphRank
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
    else 0

lemma eval_bipPoly (k : ℕ) (x : ℝ) :
    Polynomial.eval x (bipPoly k) = bipPolynomial k x := by
  classical
  unfold bipPoly bipPolynomial
  simp only [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hT : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
  · simp [hT]
  · simp [hT]

noncomputable def bkPoly (k : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (Nat.stirlingSecond k i : ℝ) *
      Polynomial.X ^ (k - i) *
        ∏ s ∈ Finset.range i,
          (1 - Polynomial.C (2 * (s : ℝ)) * Polynomial.X)

lemma eval_bkPoly (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Polynomial.eval x (bkPoly k) = bk k x := by
  classical
  unfold bkPoly bk Pj
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_le : i ≤ k := by
    have := Finset.mem_range.mp hi
    omega
  have hprod : (∏ s ∈ Finset.range i, (x⁻¹ - 2 * (s : ℝ)))
      = x⁻¹ ^ i * ∏ s ∈ Finset.range i, (1 - 2 * (s : ℝ) * x) := by
    have hfactor : ∀ s : ℕ, x⁻¹ - 2 * (s : ℝ) = x⁻¹ * (1 - 2 * (s : ℝ) * x) := by
      intro s
      field_simp [hx]
    rw [Finset.prod_congr rfl (fun s _ => hfactor s), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  have hpowmain : x ^ k * x⁻¹ ^ i = x ^ (k - i) := by
    rw [inv_pow]
    have hkpow : x ^ k = x ^ (k - i) * x ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [hkpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hx), mul_one]
  rw [hprod, ← hpowmain]
  ring

set_option maxHeartbeats 4000000 in
lemma bk_eq_bipPolynomial_of_pos {k : ℕ} {x : ℝ} (hx : 0 < x) :
    bk k x = bipPolynomial k x := by
  classical
  let P : Polynomial ℝ := bkPoly k
  let Q : Polynomial ℝ := bipPoly k
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    let f : ℕ → ℝ := fun n => ((2 * (n + k + 1) : ℕ) : ℝ)⁻¹
    have hinj : Function.Injective f := by
      intro n m h
      have hq := congrArg Inv.inv h
      have hqeq : (2 * (n + k + 1) : ℕ) = (2 * (m + k + 1) : ℕ) := by
        have h' : ((2 * (n + k + 1) : ℕ) : ℝ) = ((2 * (m + k + 1) : ℕ) : ℝ) := by
          simpa [f] using hq
        exact_mod_cast h'
      omega
    have hmem : ∀ n : ℕ, f n ∈ {y : ℝ | Polynomial.eval y P = Polynomial.eval y Q} := by
      intro n
      set q : ℕ := 2 * (n + k + 1) with hqdef
      have hqpos : 0 < q := by omega
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
      have hq : (q : ℝ) ≠ 0 := ne_of_gt hqR
      have heven : Even q := ⟨n + k + 1, by omega⟩
      have hkq : 2 * k ≤ q := by omega
      change Polynomial.eval (f n) P = Polynomial.eval (f n) Q
      have hfn : f n = (q : ℝ)⁻¹ := rfl
      rw [hfn, show P = bkPoly k from rfl, show Q = bipPoly k from rfl,
        eval_bkPoly k (inv_ne_zero hq), eval_bipPoly k]
      exact bk_eq_bipPolynomial_inv_of_even hqpos heven hkq
    exact Set.infinite_of_injective_forall_mem hinj hmem
  calc
    bk k x = Polynomial.eval x P := (eval_bkPoly k (ne_of_gt hx)).symm
    _ = Polynomial.eval x Q := by rw [hPQ]
    _ = bipPolynomial k x := eval_bipPoly k x

end UniformTuran
