import MathPaper.UniformTuran.LayerEta

/-!
# The total variance bound

This file assembles the estimates of Section 3 of
"Uniform Turán densities of graph suspensions" into
`(eq:variance-bound)`: with `c = 24k - 56`,

  `V ≤ c * M * t`.
-/

namespace UniformTuran

open Finset

section TotalVarianceBound

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Splitting a double sum of a sum. -/
lemma sum_sum_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Y : ι → κ → ℝ) :
    (∑ i, ∑ j, (X i j + Y i j)) = (∑ i, ∑ j, X i j) + (∑ i, ∑ j, Y i j) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]

/-- `∑_{s<r} η_{sr}` written out. -/
noncomputable def layerEta (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (h : ℝ) (s r : Fin (k - 1)) : ℝ :=
  (delta μ R (layerPos hk s) (layerSuccPos hk s)
    + delta μ R (layerPos hk r) (layerSuccPos hk r)
    + 2 * delta μ R (layerPos hk s) (layerSuccPos hk r)) / 4 - h

lemma layerEta_nonneg (hk : 0 < k) {q : ℕ} (hq : 0 < q) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless hk R) (hTfree : AuxTFree hk R (q + 1))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (i j : Fin k) (v : Fin k), i < j → (v = i ∨ v = j) → ∀ a,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {h : ℝ} (hh : h = (q : ℝ)⁻¹) {s r : Fin (k - 1)} (hsr : s < r) :
    0 ≤ layerEta hk μ R h s r := by
  have h2 := twoLayer_variance hk hq hμ R hsr hloop hTfree hM hbound
  have := h2.1
  simpa [layerEta, hh] using this

lemma layerZ_le (hk : 0 < k) {q : ℕ} (hq : 0 < q) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless hk R) (hTfree : AuxTFree hk R (q + 1))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (i j : Fin k) (v : Fin k), i < j → (v = i ∨ v = j) → ∀ a,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {h : ℝ} (hh : h = (q : ℝ)⁻¹) {s r : Fin (k - 1)} (hsr : s < r) :
    layerZ hk μ R s r h ≤ 4 * M * layerEta hk μ R h s r := by
  have h2 := twoLayer_variance hk hq hμ R hsr hloop hTfree hM hbound
  have := h2.2
  simpa [layerZ, layerEta, hh] using this

lemma layerW_le (hk : 0 < k) {q : ℕ} (hq : 0 < q) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless hk R) (hTfree : AuxTFree hk R (q + 1))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (i j : Fin k) (v : Fin k), i < j → (v = i ∨ v = j) → ∀ a,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {h : ℝ} (hh : h = (q : ℝ)⁻¹) (s : Fin (k - 1)) :
    layerW hk μ R s h
      ≤ 4 * M * (delta μ R (layerPos hk s) (layerSuccPos hk s) - h) := by
  have h1 := oneLayer_variance hk hq hμ R s hloop hTfree hM hbound
  have := h1.2
  simpa [layerW, hh] using this

lemma layerA0_nonneg (hk : 0 < k) (hk2 : 2 ≤ k) {q : ℕ} (hq : 0 < q) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless hk R) (hTfree : AuxTFree hk R (q + 1))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (i j : Fin k) (v : Fin k), i < j → (v = i ∨ v = j) → ∀ a,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {h : ℝ} (hh : h = (q : ℝ)⁻¹) :
    0 ≤ layerA0 hk μ R h := by
  have hd := layerD0_ge_of_bound (k := k) hk2 hq hμ R hloop hTfree hM hbound
  have hD0 : layerD0 hk μ R
      = ∑ s : Fin (k - 1), delta μ R (layerPos hk s) (layerSuccPos hk s) := rfl
  rw [hD0] at hd
  dsimp [layerA0, layerD0]
  rw [hh]
  linarith

/-- `A_0 ≤ 2t`. -/
lemma layerA0_le_two_mul_layerT (hk : 0 < k) (hk2 : 2 ≤ k) {q : ℕ} (hq : 0 < q)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless hk R) (hTfree : AuxTFree hk R (q + 1))
    {h : ℝ} (hh : h = (q : ℝ)⁻¹) :
    layerA0 hk μ R h ≤ 2 * layerT hk μ R h := by
  have hd := layerD0_twoD1_ge (k := k) hk2 hq hμ R hloop hTfree
  have hA : (Acoef k : ℝ)
      = ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) + 1) / 2 := by
    have hk1 : 1 ≤ k := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]
      norm_num
    rw [Acoef_cast hk1, hcast]
    ring
  have key : 2 * layerT hk μ R h - layerA0 hk μ R h
      = layerD0 hk μ R + 2 * layerD1 hk μ R
        - (((k - 1 : ℕ) : ℝ)) ^ 2 * h := by
    dsimp [layerT, layerS, layerA0]
    rw [hA]
    ring
  rw [hh] at key ⊢
  linarith

end TotalVarianceBound

section VarianceBound

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- `(eq:variance-bound)`: the total squared conditional deviation is at most
`(24k-56) * M * t`. -/
theorem variance_bound
    (hk : 0 < k) (hk3 : 3 ≤ k) {q : ℕ} (hq : 0 < q) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless hk R) (hTfree : AuxTFree hk R (q + 1))
    {M h : ℝ} (hM : 0 ≤ M) (hh : h = (q : ℝ)⁻¹)
    (hbound : ∀ (i j : Fin k) (v : Fin k), i < j → (v = i ∨ v = j) → ∀ a,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    layerV hk μ R h ≤ (24 * (k : ℝ) - 56) * M * layerT hk μ R h := by
  have hWsum : (∑ s : Fin (k - 1), layerW hk μ R s h)
      ≤ 4 * M * layerA0 hk μ R h := by
    have h1 : (∑ s : Fin (k - 1), layerW hk μ R s h)
        ≤ ∑ s : Fin (k - 1),
            4 * M * (delta μ R (layerPos hk s) (layerSuccPos hk s) - h) :=
      Finset.sum_le_sum (fun s _ =>
        layerW_le hk hq hμ R hloop hTfree hM hbound hh s)
    have h2 : (∑ s : Fin (k - 1),
          4 * M * (delta μ R (layerPos hk s) (layerSuccPos hk s) - h))
        = 4 * M * ∑ s : Fin (k - 1),
            (delta μ R (layerPos hk s) (layerSuccPos hk s) - h) := by
      rw [Finset.mul_sum]
    have h3 : (∑ s : Fin (k - 1),
          (delta μ R (layerPos hk s) (layerSuccPos hk s) - h))
        = layerA0 hk μ R h := sum_a_eq_layerA0 hk μ R h
    calc
      (∑ s : Fin (k - 1), layerW hk μ R s h)
          ≤ ∑ s : Fin (k - 1),
              4 * M * (delta μ R (layerPos hk s) (layerSuccPos hk s) - h) := h1
      _ = 4 * M * ∑ s : Fin (k - 1),
            (delta μ R (layerPos hk s) (layerSuccPos hk s) - h) := h2
      _ = 4 * M * layerA0 hk μ R h := by rw [h3]
  have hU2 : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then layerU hk μ R s r h else 0)
      ≤ ∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then
            (8 * layerZ hk μ R s r h + layerW hk μ R s h
              + layerW hk μ R r h) else 0 := by
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro r _
    by_cases hsr : s < r
    · rw [if_pos hsr, if_pos hsr]
      exact layerU_le hk hμ R hsr h
    · rw [if_neg hsr, if_neg hsr]
  have hsplit : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then
          (8 * layerZ hk μ R s r h + layerW hk μ R s h
            + layerW hk μ R r h) else 0)
      = (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then 8 * layerZ hk μ R s r h else 0)
        + (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then (layerW hk μ R s h + layerW hk μ R r h) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hsr : s < r
    · rw [if_pos hsr, if_pos hsr, if_pos hsr]
      ring
    · rw [if_neg hsr, if_neg hsr, if_neg hsr]
      ring
  have h8Z : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then 8 * layerZ hk μ R s r h else 0)
      = 8 * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then layerZ hk μ R s r h else 0) := by
    have hpt : ∀ s r : Fin (k - 1),
        (if s < r then (8 : ℝ) * layerZ hk μ R s r h else 0)
          = 8 * (if s < r then layerZ hk μ R s r h else 0) := by
      intro s r
      by_cases hsr : s < r <;> simp [hsr]
    simp only [hpt]
    exact sum_sum_mul_left 8
      (fun s r => if s < r then layerZ hk μ R s r h else 0)
  have hWW : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then (layerW hk μ R s h + layerW hk μ R r h) else 0)
      = (((k - 1 : ℕ) : ℝ) - 1) * ∑ s : Fin (k - 1), layerW hk μ R s h :=
    sum_lt_add (k - 1) (fun s => layerW hk μ R s h)
  have hZsum : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then layerZ hk μ R s r h else 0)
      ≤ 4 * M * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then layerEta hk μ R h s r else 0) := by
    have h1 : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then layerZ hk μ R s r h else 0)
        ≤ ∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            if s < r then 4 * M * layerEta hk μ R h s r else 0 := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro r _
      by_cases hsr : s < r
      · rw [if_pos hsr, if_pos hsr]
        exact layerZ_le hk hq hμ R hloop hTfree hM hbound hh hsr
      · rw [if_neg hsr, if_neg hsr]
    have h2 : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then 4 * M * layerEta hk μ R h s r else 0)
        = 4 * M * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            if s < r then layerEta hk μ R h s r else 0) := by
      have hpt : ∀ s r : Fin (k - 1),
          (if s < r then (4 * M) * layerEta hk μ R h s r else 0)
            = (4 * M) * (if s < r then layerEta hk μ R h s r else 0) := by
        intro s r
        by_cases hsr : s < r <;> simp [hsr]
      simp only [hpt]
      exact sum_sum_mul_left (4 * M)
        (fun s r => if s < r then layerEta hk μ R h s r else 0)
    linarith
  have heta : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then layerEta hk μ R h s r else 0)
      = ((((k - 1 : ℕ) : ℝ) - 3) * layerA0 hk μ R h
        + 2 * layerT hk μ R h) / 4 := by
    simpa [layerEta] using sum_eta_eq hk μ R h
  have hUle : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then layerU hk μ R s r h else 0)
      ≤ 8 * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then layerZ hk μ R s r h else 0)
        + (((k - 1 : ℕ) : ℝ) - 1) * (∑ s : Fin (k - 1), layerW hk μ R s h) := by
    calc
      (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
          if s < r then layerU hk μ R s r h else 0)
          ≤ ∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
              if s < r then
                (8 * layerZ hk μ R s r h + layerW hk μ R s h
                  + layerW hk μ R r h) else 0 := hU2
      _ = (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
              if s < r then 8 * layerZ hk μ R s r h else 0)
            + (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
              if s < r then (layerW hk μ R s h + layerW hk μ R r h)
                else 0) := hsplit
      _ = 8 * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
              if s < r then layerZ hk μ R s r h else 0)
            + ((((k - 1 : ℕ) : ℝ) - 1)
              * (∑ s : Fin (k - 1), layerW hk μ R s h)) := by
            rw [h8Z, hWW]
  have hA0le := layerA0_le_two_mul_layerT hk (by omega) hq hμ R hloop hTfree hh
  -- the total bound
  have hm1 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k - 1)
    linarith
  have hZ8 : 8 * (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then layerZ hk μ R s r h else 0)
      ≤ 8 * (4 * M * ((((((k - 1 : ℕ) : ℝ) - 3) * layerA0 hk μ R h
        + 2 * layerT hk μ R h)) / 4)) := by
    rw [← heta]
    exact mul_le_mul_of_nonneg_left hZsum (by norm_num)
  have hWscaled : (((k - 1 : ℕ) : ℝ) - 1) * (∑ s : Fin (k - 1), layerW hk μ R s h)
      ≤ (((k - 1 : ℕ) : ℝ) - 1) * (4 * M * layerA0 hk μ R h) :=
    mul_le_mul_of_nonneg_left hWsum hm1
  have hUle' : (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then layerU hk μ R s r h else 0)
      ≤ 8 * (4 * M * ((((((k - 1 : ℕ) : ℝ) - 3) * layerA0 hk μ R h
        + 2 * layerT hk μ R h)) / 4))
        + (((k - 1 : ℕ) : ℝ) - 1) * (4 * M * layerA0 hk μ R h) := by
    linarith [hUle, hZ8, hWscaled]
  have hV1 : layerV hk μ R h
      ≤ 4 * M * layerA0 hk μ R h
        + (8 * (4 * M * ((((((k - 1 : ℕ) : ℝ) - 3) * layerA0 hk μ R h
            + 2 * layerT hk μ R h)) / 4))
          + (((k - 1 : ℕ) : ℝ) - 1) * (4 * M * layerA0 hk μ R h)) := by
    dsimp [layerV]
    linarith [hWsum, hUle']
  have harith : 4 * M * layerA0 hk μ R h
        + (8 * (4 * M * ((((((k - 1 : ℕ) : ℝ) - 3) * layerA0 hk μ R h
            + 2 * layerT hk μ R h)) / 4))
          + (((k - 1 : ℕ) : ℝ) - 1) * (4 * M * layerA0 hk μ R h))
      ≤ (24 * (k : ℝ) - 56) * M * layerT hk μ R h := by
    have hkcast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      have hk1 : 1 ≤ k := by omega
      have h : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1]
        norm_num
      linarith
    have hm2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      have h2 : 2 ≤ k - 1 := by omega
      exact_mod_cast h2
    have hcoef : 0 ≤ (12 * ((k - 1 : ℕ) : ℝ) - 24) * M := by
      apply mul_nonneg _ hM
      linarith
    have h1 : (12 * ((k - 1 : ℕ) : ℝ) - 24) * M * layerA0 hk μ R h
        ≤ (12 * ((k - 1 : ℕ) : ℝ) - 24) * M * (2 * layerT hk μ R h) :=
      mul_le_mul_of_nonneg_left hA0le hcoef
    have h2 : (12 * ((k - 1 : ℕ) : ℝ) - 24) * M * (2 * layerT hk μ R h)
        + 16 * M * layerT hk μ R h
        = (24 * (k : ℝ) - 56) * M * layerT hk μ R h := by
      rw [hkcast]
      ring
    have h3 : 4 * M * layerA0 hk μ R h
          + (8 * (4 * M * ((((((k - 1 : ℕ) : ℝ) - 3) * layerA0 hk μ R h
              + 2 * layerT hk μ R h)) / 4))
            + (((k - 1 : ℕ) : ℝ) - 1) * (4 * M * layerA0 hk μ R h))
        = (12 * ((k - 1 : ℕ) : ℝ) - 24) * M * layerA0 hk μ R h
          + 16 * M * layerT hk μ R h := by
      ring
    linarith
  linarith

end VarianceBound

end UniformTuran
