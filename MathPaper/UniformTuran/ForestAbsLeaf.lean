import MathPaper.UniformTuran.ForestConditioning

/-!
# Absolute leaf integration for centered kernels

For a leaf edge `ij`, integrating the leaf coordinate against any
nonnegative function independent of that coordinate costs at most `2M`.
These are the two orientations of the absolute row/column-sum bound used in
the centered-forest moment proof.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma abs_centeredBad_eq_abs_badSlice {R : PairRelations k γ} {h : ℝ}
    (i j : Fin k) (c : Fin k → γ) :
    |centeredBad R i j h c| = |badSlice R i j (c i) (c j) - h| := by
  unfold centeredBad badSlice
  by_cases hm : (c i, c j) ∈ R i j <;> simp [BadEdge, hm]

set_option maxHeartbeats 1000000 in
lemma expectWord_abs_centeredBad_mul_indep_right [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {i j : Fin k} (hij : i < j)
    {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {F : (Fin k → γ) → ℝ} (hF : IndepOfCoordFun j F) (hF0 : ∀ c, 0 ≤ F c) :
    expectWord μ (fun c => |centeredBad R i j h c| * F c)
      ≤ 2 * M * expectWord μ F := by
  classical
  let b0 : γ := Classical.arbitrary γ
  unfold expectWord
  rw [sum_splitCoord j, sum_splitCoord j]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let a : γ := r ⟨i, ne_of_lt hij⟩
  let q : ℝ := ∏ t : {t : Fin k // t ≠ j}, μ (r t)
  let Fr : ℝ := F (splitCoord j (r, b0))
  have hFr : ∀ b : γ, F (splitCoord j (r, b)) = Fr := fun b => hF r b b0
  have ha : ∀ b : γ, (splitCoord j (r, b)) i = a := by
    intro b
    simp [a, splitCoord, ne_of_lt hij]
  have hbj : ∀ b : γ, (splitCoord j (r, b)) j = b := by
    intro b
    simp [splitCoord]
  have hw : ∀ b : γ, wordWeight μ (splitCoord j (r, b)) = μ b * q :=
    fun b => wordWeight_splitCoord μ j r b
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact Finset.prod_nonneg (fun t _ => hμ.1 (r t))
  have hFr0 : 0 ≤ Fr := by
    dsimp [Fr]
    exact hF0 _
  let idx : {t : Fin k // t ≠ j} := ⟨i, ne_of_lt hij⟩
  let qo : ℝ := ∏ t ∈ Finset.univ.erase idx, μ (r t)
  have hqsplit : q = μ a * qo := by
    dsimp [q, qo, a]
    rw [← Finset.mul_prod_erase Finset.univ (fun t => μ (r t)) (Finset.mem_univ idx)]
  have hqo0 : 0 ≤ qo := by
    dsimp [qo]
    exact Finset.prod_nonneg (fun t _ => hμ.1 (r t))
  have hrow := row_sum_abs_centered_le hμ R hij hM0 hh0 hh1 hhM hM a
  have hS_eq : (∑ b : γ, μ b * |centeredBad R i j h (splitCoord j (r, b))|)
      = ∑ y : γ, μ y * |badSlice R i j a y - h| := by
    apply Finset.sum_congr rfl
    intro b _
    rw [abs_centeredBad_eq_abs_badSlice, ha b, hbj b]
  have hSbound : q * (∑ b : γ, μ b * |centeredBad R i j h (splitCoord j (r, b))|)
      ≤ 2 * M * q := by
    rw [hS_eq]
    calc
      q * (∑ y : γ, μ y * |badSlice R i j a y - h|)
          = (μ a * (∑ y : γ, μ y * |badSlice R i j a y - h|)) * qo := by
                rw [hqsplit]; ring
      _ ≤ (2 * M * μ a) * qo := by
                exact mul_le_mul_of_nonneg_right hrow hqo0
      _ = 2 * M * q := by rw [hqsplit]; ring
  have hinnerF : (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
      F (splitCoord j (r, b))) = q * Fr := by
    calc
      (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
          F (splitCoord j (r, b)))
          = ∑ b : γ, (μ b * q) * Fr := by
                apply Finset.sum_congr rfl
                intro b _
                rw [hw b, hFr b]
      _ = (∑ b : γ, μ b * q) * Fr := by rw [Finset.sum_mul]
      _ = ((∑ b : γ, μ b) * q) * Fr := by rw [← Finset.sum_mul]
      _ = q * Fr := by rw [hμ.2, one_mul]
  calc
    (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
        (|centeredBad R i j h (splitCoord j (r, b))| * F (splitCoord j (r, b))))
        = ∑ b : γ, (μ b * q) *
            (|centeredBad R i j h (splitCoord j (r, b))| * Fr) := by
              apply Finset.sum_congr rfl
              intro b _
              rw [hw b, hFr b]
    _ = q * Fr * (∑ b : γ, μ b *
            |centeredBad R i j h (splitCoord j (r, b))|) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
    _ ≤ q * Fr * (2 * M) := by
              calc
                q * Fr * (∑ b : γ, μ b *
                    |centeredBad R i j h (splitCoord j (r, b))|)
                    = (q * (∑ b : γ, μ b *
                        |centeredBad R i j h (splitCoord j (r, b))|)) * Fr := by ring
                _ ≤ (2 * M * q) * Fr := by
                      exact mul_le_mul_of_nonneg_right hSbound hFr0
                _ = q * Fr * (2 * M) := by ring
    _ = 2 * M * (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
          F (splitCoord j (r, b))) := by
              rw [hinnerF]
              ring

set_option maxHeartbeats 1000000 in
lemma expectWord_abs_centeredBad_mul_indep_left [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {i j : Fin k} (hij : i < j)
    {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {F : (Fin k → γ) → ℝ} (hF : IndepOfCoordFun i F) (hF0 : ∀ c, 0 ≤ F c) :
    expectWord μ (fun c => |centeredBad R i j h c| * F c)
      ≤ 2 * M * expectWord μ F := by
  classical
  let b0 : γ := Classical.arbitrary γ
  unfold expectWord
  rw [sum_splitCoord i, sum_splitCoord i]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let a : γ := r ⟨j, ne_of_gt hij⟩
  let q : ℝ := ∏ t : {t : Fin k // t ≠ i}, μ (r t)
  let Fr : ℝ := F (splitCoord i (r, b0))
  have hFr : ∀ b : γ, F (splitCoord i (r, b)) = Fr := fun b => hF r b b0
  have ha : ∀ b : γ, (splitCoord i (r, b)) j = a := by
    intro b
    simp [a, splitCoord, ne_of_gt hij]
  have hbi : ∀ b : γ, (splitCoord i (r, b)) i = b := by
    intro b
    simp [splitCoord]
  have hw : ∀ b : γ, wordWeight μ (splitCoord i (r, b)) = μ b * q :=
    fun b => wordWeight_splitCoord μ i r b
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact Finset.prod_nonneg (fun t _ => hμ.1 (r t))
  have hFr0 : 0 ≤ Fr := by
    dsimp [Fr]
    exact hF0 _
  let idx : {t : Fin k // t ≠ i} := ⟨j, ne_of_gt hij⟩
  let qo : ℝ := ∏ t ∈ Finset.univ.erase idx, μ (r t)
  have hqsplit : q = μ a * qo := by
    dsimp [q, qo, a]
    rw [← Finset.mul_prod_erase Finset.univ (fun t => μ (r t)) (Finset.mem_univ idx)]
  have hqo0 : 0 ≤ qo := by
    dsimp [qo]
    exact Finset.prod_nonneg (fun t _ => hμ.1 (r t))
  have hcol := col_sum_abs_centered_le hμ R hij hM0 hh0 hh1 hhM hM a
  have hS_eq : (∑ b : γ, μ b * |centeredBad R i j h (splitCoord i (r, b))|)
      = ∑ x : γ, μ x * |badSlice R i j x a - h| := by
    apply Finset.sum_congr rfl
    intro b _
    rw [abs_centeredBad_eq_abs_badSlice, hbi b, ha b]
  have hSbound : q * (∑ b : γ, μ b * |centeredBad R i j h (splitCoord i (r, b))|)
      ≤ 2 * M * q := by
    rw [hS_eq]
    calc
      q * (∑ x : γ, μ x * |badSlice R i j x a - h|)
          = (μ a * (∑ x : γ, μ x * |badSlice R i j x a - h|)) * qo := by
                rw [hqsplit]; ring
      _ ≤ (2 * M * μ a) * qo := by
                exact mul_le_mul_of_nonneg_right hcol hqo0
      _ = 2 * M * q := by rw [hqsplit]; ring
  have hinnerF : (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
      F (splitCoord i (r, b))) = q * Fr := by
    calc
      (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
          F (splitCoord i (r, b)))
          = ∑ b : γ, (μ b * q) * Fr := by
                apply Finset.sum_congr rfl
                intro b _
                rw [hw b, hFr b]
      _ = (∑ b : γ, μ b * q) * Fr := by rw [Finset.sum_mul]
      _ = ((∑ b : γ, μ b) * q) * Fr := by rw [← Finset.sum_mul]
      _ = q * Fr := by rw [hμ.2, one_mul]
  calc
    (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
        (|centeredBad R i j h (splitCoord i (r, b))| * F (splitCoord i (r, b))))
        = ∑ b : γ, (μ b * q) *
            (|centeredBad R i j h (splitCoord i (r, b))| * Fr) := by
              apply Finset.sum_congr rfl
              intro b _
              rw [hw b, hFr b]
    _ = q * Fr * (∑ b : γ, μ b *
            |centeredBad R i j h (splitCoord i (r, b))|) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
    _ ≤ q * Fr * (2 * M) := by
              calc
                q * Fr * (∑ b : γ, μ b *
                    |centeredBad R i j h (splitCoord i (r, b))|)
                    = (q * (∑ b : γ, μ b *
                        |centeredBad R i j h (splitCoord i (r, b))|)) * Fr := by ring
                _ ≤ (2 * M * q) * Fr := by
                      exact mul_le_mul_of_nonneg_right hSbound hFr0
                _ = q * Fr * (2 * M) := by ring
    _ = 2 * M * (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
          F (splitCoord i (r, b))) := by
              rw [hinnerF]
              ring
end UniformTuran
