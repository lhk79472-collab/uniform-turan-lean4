import MathPaper.UniformTuran.VarianceBound

/-!
# Positivity of the explicit constants

Elementary bounds for the constants `N_k, c_k, C_*, L_k, E_k, U_k, V_k^*`
appearing in Section 4 and in the explicit threshold `Q_k`.
-/


namespace UniformTuran

open Finset

lemma Acoef_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Acoef k := by
  have hcast := Acoef_cast (by omega : 1 ≤ k)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hposR : (0 : ℝ) < (Acoef k : ℝ) := by
    rw [hcast]
    nlinarith
  exact_mod_cast hposR

lemma Nk_pos (k : ℕ) : 0 < Nk k := by
  unfold Nk
  positivity

lemma Nk_nonneg (k : ℕ) : 0 ≤ Nk k := le_of_lt (Nk_pos k)

lemma ck_pos {k : ℕ} (hk : 3 ≤ k) : 0 < ck k := by
  unfold ck
  have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

lemma Cstar_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ Cstar k := by
  unfold Cstar
  have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ (k - 2) := by
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  linarith

lemma Lk_nonneg (k : ℕ) : 0 ≤ Lk k := by
  unfold Lk
  positivity

lemma Ek_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ Ek k := by
  unfold Ek
  have hA : (0 : ℝ) < (Acoef k : ℝ) := by exact_mod_cast Acoef_pos hk
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact div_nonneg (mul_nonneg (Nk_nonneg k) hk1) hA.le

lemma Uk_nonneg {k : ℕ} (hk : 3 ≤ k) : 0 ≤ Uk k := by
  unfold Uk
  have hk1 : 1 ≤ k := by omega
  have hAcast : (Acoef k : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := Acoef_cast hk1
  have hA : (0 : ℝ) ≤ (Acoef k : ℝ) - 1 := by
    rw [hAcast]
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have h1 : (0 : ℝ) ≤ 1 + ck k * Lk k / 2 := by
    have hc := le_of_lt (ck_pos hk)
    have hL := Lk_nonneg k
    have hmul : 0 ≤ ck k * Lk k := mul_nonneg hc hL
    have h2 : 0 ≤ ck k * Lk k / 2 := div_nonneg hmul (by norm_num)
    linarith
  exact mul_nonneg hA h1

lemma Vstar_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ Vstar k := by
  unfold Vstar
  have hE := Ek_nonneg hk
  have hC := Cstar_nonneg hk
  have hL := Lk_nonneg k
  have h1 : (0 : ℝ) ≤ 1 + ck k * Cstar k * Lk k ^ 2 := by
    by_cases hk2 : k = 2
    · subst k
      norm_num [Cstar]
    · have hk3 : 3 ≤ k := by omega
      have hc := le_of_lt (ck_pos hk3)
      have hsq : 0 ≤ Lk k ^ 2 := sq_nonneg _
      have : 0 ≤ ck k * Cstar k * Lk k ^ 2 :=
        mul_nonneg (mul_nonneg hc hC) hsq
      linarith
  exact mul_nonneg hE h1

end UniformTuran
