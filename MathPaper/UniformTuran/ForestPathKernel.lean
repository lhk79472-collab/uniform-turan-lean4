import MathPaper.UniformTuran.ForestPathOperator

/-!
# Applying a leaf kernel to a boundary function

The generalized leaf conditioning identity with an arbitrary boundary
function at the leaf endpoint.  It produces the finite-dimensional kernel
`T a` at the neighbour endpoint:

`(T_right a)(x) = ∑_y μ y (badSlice x y - h) a(y)`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def kernelApplyRight (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (i j : Fin k) (a : γ → ℝ) : γ → ℝ :=
  fun x => ∑ y : γ, μ y * (badSlice R i j x y - h) * a y

noncomputable def kernelApplyLeft (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (i j : Fin k) (a : γ → ℝ) : γ → ℝ :=
  fun y => ∑ x : γ, μ x * (badSlice R i j x y - h) * a x

set_option maxHeartbeats 1000000 in
lemma expectWord_centeredBad_mul_indep_right_weighted [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {i j : Fin k} (hij : i < j)
    {h : ℝ} {F : (Fin k → γ) → ℝ} (hF : IndepOfCoordFun j F)
    (a : γ → ℝ) :
    expectWord μ (fun c => centeredBad R i j h c * a (c j) * F c)
      = expectWord μ (fun c => kernelApplyRight μ R h i j a (c i) * F c) := by
  classical
  let b0 : γ := Classical.arbitrary γ
  unfold expectWord
  rw [sum_splitCoord j, sum_splitCoord j]
  apply Finset.sum_congr rfl
  intro r _
  let aa : γ := r ⟨i, ne_of_lt hij⟩
  let q : ℝ := ∏ t : {t : Fin k // t ≠ j}, μ (r t)
  let Fr : ℝ := F (splitCoord j (r, b0))
  have hFr : ∀ b : γ, F (splitCoord j (r, b)) = Fr := fun b => hF r b b0
  have ha : ∀ b : γ, (splitCoord j (r, b)) i = aa := by
    intro b
    simp [aa, splitCoord, ne_of_lt hij]
  have hbj : ∀ b : γ, (splitCoord j (r, b)) j = b := by
    intro b
    simp [splitCoord]
  have hw : ∀ b : γ, wordWeight μ (splitCoord j (r, b)) = μ b * q :=
    fun b => wordWeight_splitCoord μ j r b
  have hK : kernelApplyRight μ R h i j a aa
      = ∑ b : γ, μ b * (badSlice R i j aa b - h) * a b := rfl
  calc
    (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
        (centeredBad R i j h (splitCoord j (r, b)) * a (splitCoord j (r, b) j) *
          F (splitCoord j (r, b))))
        = ∑ b : γ, (μ b * q) *
            ((badSlice R i j aa b - h) * a b * Fr) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hw b, hFr b, hbj b]
          unfold centeredBad badSlice BadEdge
          rw [ha b, hbj b]
          by_cases hmem : (aa, b) ∈ R i j <;> simp [hmem]
    _ = q * Fr * (∑ b : γ, μ b * (badSlice R i j aa b - h) * a b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = q * Fr * kernelApplyRight μ R h i j a aa := by rw [hK]
    _ = ∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
          (kernelApplyRight μ R h i j a ((splitCoord j (r, b)) i) *
            F (splitCoord j (r, b))) := by
          symm
          calc
            (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
                (kernelApplyRight μ R h i j a ((splitCoord j (r, b)) i) *
                  F (splitCoord j (r, b))))
                = ∑ b : γ, (μ b * q) *
                    (kernelApplyRight μ R h i j a aa * Fr) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  rw [hw b, hFr b, ha b]
            _ = ∑ b : γ, μ b * (q * Fr * kernelApplyRight μ R h i j a aa) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  ring
            _ = q * Fr * kernelApplyRight μ R h i j a aa := by
                  rw [← Finset.sum_mul, hμ.2, one_mul]

set_option maxHeartbeats 1000000 in
lemma expectWord_centeredBad_mul_indep_left_weighted [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {i j : Fin k} (hij : i < j)
    {h : ℝ} {F : (Fin k → γ) → ℝ} (hF : IndepOfCoordFun i F)
    (a : γ → ℝ) :
    expectWord μ (fun c => centeredBad R i j h c * a (c i) * F c)
      = expectWord μ (fun c => kernelApplyLeft μ R h i j a (c j) * F c) := by
  classical
  let b0 : γ := Classical.arbitrary γ
  unfold expectWord
  rw [sum_splitCoord i, sum_splitCoord i]
  apply Finset.sum_congr rfl
  intro r _
  let aa : γ := r ⟨j, ne_of_gt hij⟩
  let q : ℝ := ∏ t : {t : Fin k // t ≠ i}, μ (r t)
  let Fr : ℝ := F (splitCoord i (r, b0))
  have hFr : ∀ b : γ, F (splitCoord i (r, b)) = Fr := fun b => hF r b b0
  have ha : ∀ b : γ, (splitCoord i (r, b)) j = aa := by
    intro b
    simp [aa, splitCoord, ne_of_gt hij]
  have hbi : ∀ b : γ, (splitCoord i (r, b)) i = b := by
    intro b
    simp [splitCoord]
  have hw : ∀ b : γ, wordWeight μ (splitCoord i (r, b)) = μ b * q :=
    fun b => wordWeight_splitCoord μ i r b
  have hK : kernelApplyLeft μ R h i j a aa
      = ∑ b : γ, μ b * (badSlice R i j b aa - h) * a b := rfl
  calc
    (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
        (centeredBad R i j h (splitCoord i (r, b)) * a (splitCoord i (r, b) i) *
          F (splitCoord i (r, b))))
        = ∑ b : γ, (μ b * q) *
            ((badSlice R i j b aa - h) * a b * Fr) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hw b, hFr b, hbi b]
          unfold centeredBad badSlice BadEdge
          rw [hbi b, ha b]
          by_cases hmem : (b, aa) ∈ R i j <;> simp [hmem]
    _ = q * Fr * (∑ b : γ, μ b * (badSlice R i j b aa - h) * a b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = q * Fr * kernelApplyLeft μ R h i j a aa := by rw [hK]
    _ = ∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
          (kernelApplyLeft μ R h i j a ((splitCoord i (r, b)) j) *
            F (splitCoord i (r, b))) := by
          symm
          calc
            (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
                (kernelApplyLeft μ R h i j a ((splitCoord i (r, b)) j) *
                  F (splitCoord i (r, b))))
                = ∑ b : γ, (μ b * q) *
                    (kernelApplyLeft μ R h i j a aa * Fr) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  rw [hw b, hFr b, ha b]
            _ = ∑ b : γ, μ b * (q * Fr * kernelApplyLeft μ R h i j a aa) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  ring
            _ = q * Fr * kernelApplyLeft μ R h i j a aa := by
                  rw [← Finset.sum_mul, hμ.2, one_mul]
lemma expectColor_kernelApplyRight_sq_eq {μ : γ → ℝ} (R : PairRelations k γ)
    {h : ℝ} {i j : Fin k} (hij : i < j) (a : γ → ℝ) :
    expectColor μ (fun x => (kernelApplyRight μ R h i j a x) ^ 2)
      = pairIntegral μ (fun x y => badSlice R i j x y - h)
          (kernelApplyRight μ R h i j a) a := by
  classical
  unfold expectColor pairIntegral
  apply Finset.sum_congr rfl
  intro x _
  let S : ℝ := ∑ y : γ, μ y * (badSlice R i j x y - h) * a y
  have hS : kernelApplyRight μ R h i j a x = S := rfl
  change μ x * (kernelApplyRight μ R h i j a x) ^ 2
      = μ x * ∑ y : γ, μ y * (badSlice R i j x y - h) *
          kernelApplyRight μ R h i j a x * a y
  rw [hS]
  congr 1
  calc
    S ^ 2 = S * (∑ y : γ, μ y * (badSlice R i j x y - h) * a y) := by
          rw [sq]
    _ = ∑ y : γ, S * (μ y * (badSlice R i j x y - h) * a y) := by
          rw [Finset.mul_sum]
    _ = ∑ y : γ, μ y * (badSlice R i j x y - h) * S * a y := by
          apply Finset.sum_congr rfl
          intro y _
          ring

set_option maxHeartbeats 1000000 in
lemma sqrt_expectColor_kernelApplyRight_le [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {i j : Fin k} (hij : i < j)
    {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M) (a : γ → ℝ) :
    Real.sqrt (expectColor μ
        (fun x => (kernelApplyRight μ R h i j a x) ^ 2))
      ≤ 2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) := by
  classical
  let K := kernelApplyRight μ R h i j a
  have hA : 0 ≤ expectColor μ (fun x => (K x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have hB : 0 ≤ expectColor μ (fun x => (a x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have heq := expectColor_kernelApplyRight_sq_eq (μ := μ) (h := h) R hij a
  have hbound := abs_pairIntegral_centered_le (μ := μ) hμ R hij
    hM0 hh0 hh1 hhM hM K a
  have hbound' : expectColor μ (fun x => (K x) ^ 2)
      ≤ 2 * M * Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) *
          Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) := by
    have h := hbound
    rw [← heq] at h
    simpa [K, abs_of_nonneg hA] using h
  by_cases hzero : Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) = 0
  · rw [hzero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM0) (Real.sqrt_nonneg _)
  · have hpos : 0 < Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    have hineq : Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) ^ 2
        ≤ (2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2))) *
          Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) := by
      rw [Real.sq_sqrt hA]
      calc
        expectColor μ (fun x => (K x) ^ 2)
            ≤ 2 * M * Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) *
                Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) := hbound'
        _ = (2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2))) *
              Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) := by ring
    exact (mul_le_mul_iff_right₀ hpos).mp (by simpa [K, sq, mul_comm] using hineq)
lemma expectColor_kernelApplyLeft_sq_eq {μ : γ → ℝ} (R : PairRelations k γ)
    {h : ℝ} {i j : Fin k} (hij : i < j) (a : γ → ℝ) :
    expectColor μ (fun y => (kernelApplyLeft μ R h i j a y) ^ 2)
      = pairIntegral μ (fun x y => badSlice R i j x y - h)
          a (kernelApplyLeft μ R h i j a) := by
  classical
  let K := kernelApplyLeft μ R h i j a
  have hK : ∀ y, K y = ∑ x : γ, μ x * (badSlice R i j x y - h) * a x :=
    fun y => rfl
  unfold expectColor pairIntegral
  change (∑ y : γ, μ y * (K y) ^ 2)
      = ∑ x : γ, μ x * ∑ y : γ, μ y * (badSlice R i j x y - h) *
          a x * K y
  calc
    (∑ y : γ, μ y * (K y) ^ 2)
        = ∑ y : γ, μ y * K y *
            (∑ x : γ, μ x * (badSlice R i j x y - h) * a x) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hK y]
          ring
    _ = ∑ y : γ, ∑ x : γ, μ y * K y *
          (μ x * (badSlice R i j x y - h) * a x) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
    _ = ∑ x : γ, ∑ y : γ, μ y * K y *
          (μ x * (badSlice R i j x y - h) * a x) := by
          rw [Finset.sum_comm]
    _ = ∑ x : γ, μ x * ∑ y : γ, μ y * (badSlice R i j x y - h) *
          a x * K y := by
          apply Finset.sum_congr rfl
          intro x _
          calc
            ∑ y : γ, μ y * K y * (μ x * (badSlice R i j x y - h) * a x)
                = ∑ y : γ, μ x * (μ y * (badSlice R i j x y - h) *
                    a x * K y) := by
                      apply Finset.sum_congr rfl
                      intro y _
                      ring
            _ = μ x * ∑ y : γ, μ y * (badSlice R i j x y - h) *
                  a x * K y := by rw [Finset.mul_sum]

set_option maxHeartbeats 1000000 in
lemma sqrt_expectColor_kernelApplyLeft_le [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {i j : Fin k} (hij : i < j)
    {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M) (a : γ → ℝ) :
    Real.sqrt (expectColor μ
        (fun y => (kernelApplyLeft μ R h i j a y) ^ 2))
      ≤ 2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) := by
  classical
  let K := kernelApplyLeft μ R h i j a
  have hA : 0 ≤ expectColor μ (fun x => (K x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have hB : 0 ≤ expectColor μ (fun x => (a x) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
  have heq := expectColor_kernelApplyLeft_sq_eq (μ := μ) (h := h) R hij a
  have hbound := abs_pairIntegral_centered_le (μ := μ) hμ R hij
    hM0 hh0 hh1 hhM hM a K
  have hbound' : expectColor μ (fun x => (K x) ^ 2)
      ≤ 2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
          Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) := by
    have h := hbound
    rw [← heq] at h
    simpa [K, abs_of_nonneg hA, mul_comm] using h
  by_cases hzero : Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) = 0
  · rw [hzero]
    exact mul_nonneg (mul_nonneg (by norm_num) hM0) (Real.sqrt_nonneg _)
  · have hpos : 0 < Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    have hineq : Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) ^ 2
        ≤ (2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2))) *
          Real.sqrt (expectColor μ (fun x => (K x) ^ 2)) := by
      rw [Real.sq_sqrt hA]
      exact hbound'
    exact (mul_le_mul_iff_right₀ hpos).mp (by simpa [K, sq, mul_comm] using hineq)

end UniformTuran
