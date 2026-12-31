import MathPaper.UniformTuran.Residuals

/-!
# Word expectations and the centered bad-edge kernels

We introduce the expectation under the product law (`expectWord`) and the
centered kernels `Z_e = 1_{B_e} - h`.  Their first moments are the
conditional residuals `Delta_e = delta_e - h`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Expectation of a function on colourings under the product law. -/
noncomputable def expectWord (μ : γ → ℝ) (f : (Fin k → γ) → ℝ) : ℝ :=
  ∑ c : Fin k → γ, wordWeight μ c * f c

lemma expectWord_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    {f : (Fin k → γ) → ℝ} (hf : ∀ c, 0 ≤ f c) : 0 ≤ expectWord μ f := by
  classical
  unfold expectWord
  exact Finset.sum_nonneg (fun c _ => mul_nonneg (wordWeight_nonneg hμ c) (hf c))

lemma expectWord_add (μ : γ → ℝ) (f g : (Fin k → γ) → ℝ) :
    expectWord μ (fun c => f c + g c) = expectWord μ f + expectWord μ g := by
  classical
  unfold expectWord
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma expectWord_sub (μ : γ → ℝ) (f g : (Fin k → γ) → ℝ) :
    expectWord μ (fun c => f c - g c) = expectWord μ f - expectWord μ g := by
  classical
  unfold expectWord
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma expectWord_const (μ : γ → ℝ) (hμ : IsProbability μ) (a : ℝ) :
    expectWord μ (fun _ : Fin k → γ => a) = a := by
  classical
  unfold expectWord
  rw [← Finset.sum_mul, sum_wordWeight_eq_one hμ.2]
  ring

lemma expectWord_indicator {μ : γ → ℝ} (P : (Fin k → γ) → Prop) [DecidablePred P] :
    expectWord μ (fun c => if P c then (1 : ℝ) else 0) = eventProb μ P := by
  classical
  unfold expectWord eventProb
  apply Finset.sum_congr rfl
  intro c _
  by_cases hp : P c <;> simp [hp, mul_comm]

/-- The centered bad-edge indicator `Z_e = 1_{B_e} - h`. -/
noncomputable def centeredBad (R : PairRelations k γ) (i j : Fin k) (h : ℝ)
    (c : Fin k → γ) : ℝ :=
  (if BadEdge R i j c then (1 : ℝ) else 0) - h

lemma expectWord_centeredBad {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (i j : Fin k) (h : ℝ) :
    expectWord μ (centeredBad R i j h) = Delta μ R h i j := by
  classical
  unfold centeredBad
  rw [expectWord_sub]
  have hind : expectWord μ (fun c => if BadEdge R i j c then (1 : ℝ) else 0)
      = delta μ R i j := by
    rw [expectWord_indicator]
    rfl
  rw [hind, expectWord_const _ hμ h]
  rfl

/-- The indicator of a bad edge as a function of two colours. -/
noncomputable def badSlice (R : PairRelations k γ) (i j : Fin k) (x y : γ) : ℝ :=
  if (x, y) ∈ R i j then 0 else 1

lemma mul_fcond_left_eq_sum_badSlice {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j) (a : γ) :
    μ a * fcond μ R i j i a = μ a * ∑ y, μ y * badSlice R i j a y := by
  classical
  by_cases ha : μ a = 0
  · simp [ha]
  · have hcw := condWeight_bad_left μ hμ.2 R hij a
    unfold fcond condProb
    rw [if_neg ha, hcw]
    simp [badSlice]

lemma mul_fcond_right_eq_sum_badSlice {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j) (a : γ) :
    μ a * fcond μ R i j j a = μ a * ∑ x, μ x * badSlice R i j x a := by
  classical
  by_cases ha : μ a = 0
  · simp [ha]
  · have hcw := condWeight_bad_right μ hμ.2 R hij a
    unfold fcond condProb
    rw [if_neg ha, hcw]
    simp [badSlice]

lemma abs_badSlice_sub_le {R : PairRelations k γ} {i j : Fin k} {x y : γ} {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |badSlice R i j x y - h| ≤ badSlice R i j x y + h := by
  unfold badSlice
  by_cases hm : (x, y) ∈ R i j
  · simp [hm]
    rw [abs_of_nonneg hh0]

  · simp [hm]
    rw [abs_of_nonneg (by linarith)]
    linarith

set_option maxHeartbeats 1000000 in
lemma row_sum_abs_centered_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (hij : i < j) {M h : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M) (x : γ) :
    μ x * ∑ y, μ y * |badSlice R i j x y - h| ≤ 2 * M * μ x := by
  classical
  by_cases hx : μ x = 0
  · simp [hx]
  · have hrowAbs : ∑ y, μ y * |badSlice R i j x y - h|
        ≤ ∑ y, μ y * (badSlice R i j x y + h) := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (abs_badSlice_sub_le hh0 hh1) (hμ.1 y)
    have hrowEq : ∑ y, μ y * (badSlice R i j x y + h)
        = (∑ y, μ y * badSlice R i j x y) + h := by
      calc
        ∑ y, μ y * (badSlice R i j x y + h)
            = (∑ y, μ y * badSlice R i j x y)
              + ∑ y, μ y * h := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro y _
                ring
        _ = (∑ y, μ y * badSlice R i j x y) + h := by
                rw [← Finset.sum_mul, hμ.2, one_mul]
    have hmul := mul_le_mul_of_nonneg_left (hrowAbs.trans (le_of_eq hrowEq)) (hμ.1 x)
    have hf := mul_fcond_left_eq_sum_badSlice (k := k) (γ := γ) hμ R (ne_of_lt hij) x
    have hfM : fcond μ R i j i x ≤ M :=
      hM i j i hij (Or.inl rfl) x hx
    have hmulM := mul_le_mul_of_nonneg_left hfM (hμ.1 x)
    have hfin : μ x * (∑ y, μ y * badSlice R i j x y + h)
        ≤ 2 * M * μ x := by
      have hf' : μ x * (∑ y, μ y * badSlice R i j x y) = μ x * fcond μ R i j i x := by
        rw [hf]
      have hh' : μ x * h ≤ μ x * M := mul_le_mul_of_nonneg_left hhM (hμ.1 x)
      calc
        μ x * (∑ y, μ y * badSlice R i j x y + h)
            = μ x * (∑ y, μ y * badSlice R i j x y) + μ x * h := by ring
        _ = μ x * fcond μ R i j i x + μ x * h := by rw [hf']
        _ ≤ μ x * M + μ x * M := add_le_add hmulM hh'
        _ = 2 * M * μ x := by ring
    exact hmul.trans hfin

set_option maxHeartbeats 1000000 in
lemma col_sum_abs_centered_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (hij : i < j) {M h : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M) (y : γ) :
    μ y * ∑ x, μ x * |badSlice R i j x y - h| ≤ 2 * M * μ y := by
  classical
  by_cases hy : μ y = 0
  · simp [hy]
  · have hcolAbs : ∑ x, μ x * |badSlice R i j x y - h|
        ≤ ∑ x, μ x * (badSlice R i j x y + h) := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (abs_badSlice_sub_le hh0 hh1) (hμ.1 x)
    have hcolEq : ∑ x, μ x * (badSlice R i j x y + h)
        = (∑ x, μ x * badSlice R i j x y) + h := by
      calc
        ∑ x, μ x * (badSlice R i j x y + h)
            = (∑ x, μ x * badSlice R i j x y)
              + ∑ x, μ x * h := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro x _
                ring
        _ = (∑ x, μ x * badSlice R i j x y) + h := by
                rw [← Finset.sum_mul, hμ.2, one_mul]
    have hmul := mul_le_mul_of_nonneg_left (hcolAbs.trans (le_of_eq hcolEq)) (hμ.1 y)
    have hf := mul_fcond_right_eq_sum_badSlice (k := k) (γ := γ) hμ R (ne_of_lt hij) y
    have hfM : fcond μ R i j j y ≤ M :=
      hM i j j hij (Or.inr rfl) y hy
    have hmulM := mul_le_mul_of_nonneg_left hfM (hμ.1 y)
    have hfin : μ y * (∑ x, μ x * badSlice R i j x y + h)
        ≤ 2 * M * μ y := by
      have hf' : μ y * (∑ x, μ x * badSlice R i j x y) = μ y * fcond μ R i j j y := by
        rw [hf]
      have hh' : μ y * h ≤ μ y * M := mul_le_mul_of_nonneg_left hhM (hμ.1 y)
      calc
        μ y * (∑ x, μ x * badSlice R i j x y + h)
            = μ y * (∑ x, μ x * badSlice R i j x y) + μ y * h := by ring
        _ = μ y * fcond μ R i j j y + μ y * h := by rw [hf']
        _ ≤ μ y * M + μ y * M := add_le_add hmulM hh'
        _ = 2 * M * μ y := by ring
    exact hmul.trans hfin
/-- Weighted Cauchy--Schwarz on a finite type. -/
lemma weighted_cs {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f g : α → ℝ) :
    (∑ i, w i * f i * g i) ^ 2
      ≤ (∑ i, w i * (f i) ^ 2) * ∑ i, w i * (g i) ^ 2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun i => Real.sqrt (w i) * f i) (fun i => Real.sqrt (w i) * g i)
  have hf : (∑ i, (Real.sqrt (w i) * f i) ^ 2) = ∑ i, w i * (f i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hg : (∑ i, (Real.sqrt (w i) * g i) ^ 2) = ∑ i, w i * (g i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hfg : (∑ i, (Real.sqrt (w i) * f i) * (Real.sqrt (w i) * g i))
      = ∑ i, w i * f i * g i := by
    apply Finset.sum_congr rfl
    intro i _
    have hw' : Real.sqrt (w i) * Real.sqrt (w i) = w i := by
      rw [← sq, Real.sq_sqrt (hw i)]
    calc
      (Real.sqrt (w i) * f i) * (Real.sqrt (w i) * g i)
          = (Real.sqrt (w i) * Real.sqrt (w i)) * f i * g i := by ring
      _ = w i * f i * g i := by rw [hw']
  rwa [hfg, hf, hg] at h
end UniformTuran
