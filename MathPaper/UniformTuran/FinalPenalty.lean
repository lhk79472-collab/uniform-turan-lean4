import MathPaper.UniformTuran.ForestFunctionalExpansion
import MathPaper.UniformTuran.BipRankBound
import MathPaper.UniformTuran.ConstantPos
import MathPaper.UniformTuran.ForestJkBound
import MathPaper.UniformTuran.ForestLayerVariance
import MathPaper.UniformTuran.ForestDerivativeBound
import MathPaper.UniformTuran.ForestSymmetry
import MathPaper.UniformTuran.ForestErrorBound
import MathPaper.UniformTuran.ForestPolynomialExtend

/-!
# Final penalty estimate (conditional on functional expansion)

Combines `closure_master` with the functional expansion and the variance
bound to obtain the penalty estimate preceding the proof of the general upper
bound.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1000000 in
theorem general_penalty_of_bounds [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    {R : PairRelations k γ} {M : ℝ} {q : ℕ} (hk : 4 ≤ k) (hq : 0 < q)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hfunc : |forestFunctional μ R - bk k ((q : ℝ)⁻¹) -
        bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) *
          totalDelta μ R ((q : ℝ)⁻¹)|
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (hvariance : totalVe μ R ((q : ℝ)⁻¹)
      ≤ ck k * M * totalDelta μ R ((q : ℝ)⁻¹))
    (hcoef : bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) + ck k * M * Jk k M
      ≤ -1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2)
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hN1 : 0 ≤ 1 - Nk k * M)
    (hN2 : 0 ≤ 1 - 8 * Nk k * M) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2) *
          totalDelta μ R ((q : ℝ)⁻¹) := by
  classical
  have hcl := closure_master (k := k) (γ := γ) (R := R) (M := M)
    hμ hM0 hM1 hMbound
  have hfunc' := (abs_le.mp hfunc).2
  let h : ℝ := (q : ℝ)⁻¹
  let t : ℝ := totalDelta μ R h
  let V : ℝ := totalVe μ R h
  let J : ℝ := Jk k M
  have hJnonneg : 0 ≤ J := Jk_nonneg k hM0
  have hJv : J * V ≤ J * (ck k * M * t) := by
    exact mul_le_mul_of_nonneg_left hvariance hJnonneg
  have hL : forestFunctional μ R
      ≤ bk k h + (bkPrime k h / (Acoef k : ℝ) + ck k * M * J) * t := by
    have hpos : 0 ≤ ck k * M := by
      unfold ck
      have hkreal : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    nlinarith [hfunc', hJv, hJnonneg]
  have hcoef' : bkPrime k h / (Acoef k : ℝ) + ck k * M * J ≤
      -1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2 := hcoef
  have hbundle : forestFunctional μ R
      ≤ bk k h + (-1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2) * t := by
    have ht' : 0 ≤ t := ht
    nlinarith [hL, hcoef']
  have hcl2 : eventProb μ (GoodWord R)
      ≤ bk k h + (-1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2) * t
        - (1 - Nk k * M) * tau μ R - (1 - 8 * Nk k * M) * omega μ R := by
    calc
      eventProb μ (GoodWord R)
          ≤ forestFunctional μ R - (1 - Nk k * M) * tau μ R
              - (1 - 8 * Nk k * M) * omega μ R := hcl
      _ ≤ (bk k h + (-1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2) * t)
              - (1 - Nk k * M) * tau μ R - (1 - 8 * Nk k * M) * omega μ R := by
            have ht0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
            have ho0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
            nlinarith [hbundle]
  have hdrop : bk k h + (-1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2) * t
        - (1 - Nk k * M) * tau μ R - (1 - 8 * Nk k * M) * omega μ R
      ≤ Bk k q - (1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2) * t := by
    have ht0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
    have ho0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
    have hBt : bk k h = Bk k q := by
      unfold Bk
      rfl
    have htau : 0 ≤ (1 - Nk k * M) * tau μ R := mul_nonneg hN1 ht0
    have homega : 0 ≤ (1 - 8 * Nk k * M) * omega μ R := mul_nonneg hN2 ho0
    nlinarith [hBt, htau, homega]
  exact le_trans hcl2 hdrop

set_option maxHeartbeats 1000000 in
theorem general_penalty [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    {R : PairRelations k γ} {M : ℝ} {q : ℕ} (hk : 4 ≤ k) (hq : 0 < q)
    (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hfunc : |forestFunctional μ R - bk k ((q : ℝ)⁻¹) -
        bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) *
          totalDelta μ R ((q : ℝ)⁻¹)|
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (hvariance : totalVe μ R ((q : ℝ)⁻¹)
      ≤ ck k * M * totalDelta μ R ((q : ℝ)⁻¹))
    (hderiv : bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ)
      ≤ -1 + ((Acoef k : ℝ) - 1) * (q : ℝ)⁻¹
          + Ek k * ((q : ℝ)⁻¹) ^ 2)
    (hJ : Jk k M
      ≤ ((Acoef k : ℝ) - 1) / 2 + Ek k * Cstar k * M)
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2) *
          totalDelta μ R ((q : ℝ)⁻¹) := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQ : max (max (8 * Nk k * Lk k) (4 * Uk k))
      (2 * Real.sqrt (Vstar k)) ≤ (q : ℝ) := by
    unfold Qk at hqQ
    exact Nat.ceil_le.mp hqQ
  have h8 : 8 * Nk k * Lk k ≤ (q : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hQ)
  have h4U : 4 * Uk k ≤ (q : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hQ)
  have h2V : 2 * Real.sqrt (Vstar k) ≤ (q : ℝ) :=
    le_trans (le_max_right _ _) hQ
  have hN2 : 0 ≤ 1 - 8 * Nk k * M := by
    have hlin : 8 * Nk k * M ≤ 1 := by
      calc
        8 * Nk k * M ≤ 8 * Nk k * (Lk k * (q : ℝ)⁻¹) := by
          apply mul_le_mul_of_nonneg_left hMle
          have := Nk_nonneg k
          positivity
        _ = (8 * Nk k * Lk k) * (q : ℝ)⁻¹ := by ring
        _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact (div_le_one hqR).mpr h8
    linarith
  have hN1 : 0 ≤ 1 - Nk k * M := by
    have hNnonneg : 0 ≤ Nk k := Nk_nonneg k
    nlinarith [hN2, hM0]
  have hcoef : bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) + ck k * M * Jk k M
      ≤ -1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2 := by
    have hck0 : 0 ≤ ck k := le_of_lt (ck_pos (by omega : 3 ≤ k))
    have hcM : 0 ≤ ck k * M := by positivity
    have hJ' : ck k * M * Jk k M ≤
        ck k * M * (((Acoef k : ℝ) - 1) / 2 + Ek k * Cstar k * M) := by
      apply mul_le_mul_of_nonneg_left hJ hcM
    have hMlin : ck k * M * (((Acoef k : ℝ) - 1) / 2 + Ek k * Cstar k * M)
        ≤ ck k * (Lk k * (q : ℝ)⁻¹) *
            (((Acoef k : ℝ) - 1) / 2 + Ek k * Cstar k * (Lk k * (q : ℝ)⁻¹)) := by
      have hA1 : 0 ≤ ((Acoef k : ℝ) - 1) / 2 := by
        have hAcast := Acoef_cast (by omega : 1 ≤ k)
        have hA : (0 : ℝ) ≤ (Acoef k : ℝ) - 1 := by
          rw [hAcast]
          have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
          nlinarith
        linarith
      have hE0 : 0 ≤ Ek k := Ek_nonneg (by omega : 2 ≤ k)
      have hC0 : 0 ≤ Cstar k := Cstar_nonneg (by omega : 2 ≤ k)
      have hL0 : 0 ≤ Lk k := Lk_nonneg k
      have hMh : M ≤ Lk k * (q : ℝ)⁻¹ := hMle
      have hqinv0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hqR.le
      have hY0 : 0 ≤ Lk k * (q : ℝ)⁻¹ := mul_nonneg hL0 hqinv0
      have hEC0 : 0 ≤ Ek k * Cstar k := mul_nonneg hE0 hC0
      have hsq : M ^ 2 ≤ (Lk k * (q : ℝ)⁻¹) ^ 2 := by
        nlinarith [hM0, hMh, hY0]
      have hAterm : ck k * M * (((Acoef k : ℝ) - 1) / 2)
          ≤ ck k * (Lk k * (q : ℝ)⁻¹) * (((Acoef k : ℝ) - 1) / 2) := by
        have h := mul_le_mul_of_nonneg_right hMh (mul_nonneg hck0 hA1)
        nlinarith [h]
      have hEterm : ck k * M * (Ek k * Cstar k * M)
          ≤ ck k * (Lk k * (q : ℝ)⁻¹) *
              (Ek k * Cstar k * (Lk k * (q : ℝ)⁻¹)) := by
        have hs := mul_le_mul_of_nonneg_left hsq hEC0
        have h := mul_le_mul_of_nonneg_left hs hck0
        nlinarith [h]
      nlinarith [hAterm, hEterm]
    have hbase := hderiv
    have hUkV : ck k * (Lk k * (q : ℝ)⁻¹) *
          (((Acoef k : ℝ) - 1) / 2 + Ek k * Cstar k * (Lk k * (q : ℝ)⁻¹))
        = ((Acoef k : ℝ) - 1) * (ck k * Lk k / 2) * (q : ℝ)⁻¹
          + Ek k * Cstar k * (Lk k ^ 2) * (q : ℝ)⁻¹ ^ 2 * ck k := by ring
    have hUkdef : Uk k = ((Acoef k : ℝ) - 1) * (1 + ck k * Lk k / 2) := rfl
    have hVsdef : Vstar k = Ek k * (1 + ck k * Cstar k * Lk k ^ 2) := rfl
    have hEk0 : 0 ≤ Ek k := Ek_nonneg (by omega : 2 ≤ k)
    have hC0 : 0 ≤ Cstar k := Cstar_nonneg (by omega : 2 ≤ k)
    have hL0 : 0 ≤ Lk k := Lk_nonneg k
    have hck0 : 0 ≤ ck k := le_of_lt (ck_pos (by omega : 3 ≤ k))
    have hE0 : 0 ≤ Ek k := hEk0
    have hRhs : -1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2
        = -1 + ((Acoef k : ℝ) - 1) * (q : ℝ)⁻¹ + Ek k * (q : ℝ)⁻¹ ^ 2
          + ck k * (Lk k * (q : ℝ)⁻¹) *
              (((Acoef k : ℝ) - 1) / 2 +
                Ek k * Cstar k * (Lk k * (q : ℝ)⁻¹)) := by
      rw [hUkdef, hVsdef, hUkV]
      ring
    rw [hRhs]
    nlinarith [hbase, hJ', hMlin]
  exact general_penalty_of_bounds hμ hk hq hM0 hM1 hMbound hfunc hvariance
    hcoef ht hN1 hN2
set_option maxHeartbeats 1000000 in
theorem general_penalty_half [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    {R : PairRelations k γ} {M : ℝ} {q : ℕ} (hk : 4 ≤ k) (hq : 0 < q)
    (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hfunc : |forestFunctional μ R - bk k ((q : ℝ)⁻¹) -
        bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) *
          totalDelta μ R ((q : ℝ)⁻¹)|
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (hvariance : totalVe μ R ((q : ℝ)⁻¹)
      ≤ ck k * M * totalDelta μ R ((q : ℝ)⁻¹))
    (hderiv : bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ)
      ≤ -1 + ((Acoef k : ℝ) - 1) * (q : ℝ)⁻¹
          + Ek k * ((q : ℝ)⁻¹) ^ 2)
    (hJ : Jk k M
      ≤ ((Acoef k : ℝ) - 1) / 2 + Ek k * Cstar k * M)
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹) := by
  classical
  have hmain := general_penalty hμ hk hq hqQ hM0 hM1 hMle hMbound
    hfunc hvariance hderiv hJ ht
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQ : max (max (8 * Nk k * Lk k) (4 * Uk k))
      (2 * Real.sqrt (Vstar k)) ≤ (q : ℝ) := by
    unfold Qk at hqQ
    exact Nat.ceil_le.mp hqQ
  have h4U : 4 * Uk k ≤ (q : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hQ)
  have h2V : 2 * Real.sqrt (Vstar k) ≤ (q : ℝ) :=
    le_trans (le_max_right _ _) hQ
  have hUle : Uk k / (q : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hqR]
    nlinarith [h4U]
  have hVs0 : 0 ≤ Vstar k := Vstar_nonneg (by omega : 2 ≤ k)
  have hsqV : 4 * Vstar k ≤ (q : ℝ) ^ 2 := by
    have hmul : (2 * Real.sqrt (Vstar k)) * (2 * Real.sqrt (Vstar k))
        ≤ (q : ℝ) * (q : ℝ) := by
      exact mul_le_mul h2V h2V (by positivity) (le_of_lt hqR)
    have hs := Real.sq_sqrt hVs0
    nlinarith [hmul, hs]
  have hVle : Vstar k / (q : ℝ) ^ 2 ≤ 1 / 4 := by
    have hq2pos : 0 < (q : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hq2pos]
    nlinarith [hsqV]
  have hcoeff_nonneg : 1 / 2 ≤ 1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2 := by
    linarith
  have hmul : (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹)
      ≤ (1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2) *
          totalDelta μ R ((q : ℝ)⁻¹) := by
    nlinarith [hcoeff_nonneg, ht]
  linarith
set_option maxHeartbeats 1000000 in
theorem general_penalty_removing_Jk [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    {R : PairRelations k γ} {M : ℝ} {q : ℕ} (hk : 4 ≤ k) (hq : 0 < q)
    (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hfunc : |forestFunctional μ R - bk k ((q : ℝ)⁻¹) -
        bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) *
          totalDelta μ R ((q : ℝ)⁻¹)|
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (hvariance : totalVe μ R ((q : ℝ)⁻¹)
      ≤ ck k * M * totalDelta μ R ((q : ℝ)⁻¹))
    (hderiv : bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ)
      ≤ -1 + ((Acoef k : ℝ) - 1) * (q : ℝ)⁻¹
          + Ek k * ((q : ℝ)⁻¹) ^ 2)
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2) *
          totalDelta μ R ((q : ℝ)⁻¹) := by
  exact general_penalty hμ hk hq hqQ hM0 hM1 hMle hMbound hfunc hvariance
    hderiv (Jk_le hk hM0 hM1) ht

set_option maxHeartbeats 1000000 in
theorem general_penalty_half_removing_Jk [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hfunc : |forestFunctional μ R - bk k ((q : ℝ)⁻¹) -
        bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) *
          totalDelta μ R ((q : ℝ)⁻¹)|
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (hvariance : totalVe μ R ((q : ℝ)⁻¹)
      ≤ ck k * M * totalDelta μ R ((q : ℝ)⁻¹))
    (hderiv : bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ)
      ≤ -1 + ((Acoef k : ℝ) - 1) * (q : ℝ)⁻¹
          + Ek k * ((q : ℝ)⁻¹) ^ 2)
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹) := by
  exact general_penalty_half hμ hk hq hqQ hM0 hM1 hMle hMbound hfunc hvariance
    hderiv (Jk_le hk hM0 hM1) ht
set_option maxHeartbeats 1000000 in
theorem general_penalty_half_final [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (hfunc : |forestFunctional μ R - bk k ((q : ℝ)⁻¹) -
        bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) *
          totalDelta μ R ((q : ℝ)⁻¹)|
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (hderiv : bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ)
      ≤ -1 + ((Acoef k : ℝ) - 1) * (q : ℝ)⁻¹
          + Ek k * ((q : ℝ)⁻¹) ^ 2)
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹) := by
  have hv := variance_bound_totalVe (by omega : 3 ≤ k) hq hμ R hloop hTfree hM0 hMbound
  exact general_penalty_half_removing_Jk hμ hk hq hqQ hM0 hM1 hMle hMbound
    hfunc hv hderiv ht
set_option maxHeartbeats 1000000 in
theorem general_penalty_half_with_sum_identities [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (hmain : (∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
          (-1 : ℝ) ^ T.card *
            spanningAverageMain μ R ((q : ℝ)⁻¹)
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      = bk k ((q : ℝ)⁻¹) + bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) *
          totalDelta μ R ((q : ℝ)⁻¹))
    (herror : (∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
          spanningAverageError μ R (M := M) (h := (q : ℝ)⁻¹)
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (hderiv : bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ)
      ≤ -1 + ((Acoef k : ℝ) - 1) * (q : ℝ)⁻¹
          + Ek k * ((q : ℝ)⁻¹) ^ 2)
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hfunc := functional_expansion_of_sum_identities hμ R hM0
    (le_of_lt (inv_pos.mpr hqR)) (inv_le_one_of_one_le₀ hq1) hhM hMbound hmain herror
  exact general_penalty_half_final hμ hk hq hqQ hM0 hM1 hMle hMbound hloop hTfree
    hfunc hderiv ht
set_option maxHeartbeats 1000000 in
theorem general_penalty_half_from_polynomial [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹) (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x)
    (hmain : (∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
          (-1 : ℝ) ^ T.card *
            spanningAverageMain μ R ((q : ℝ)⁻¹)
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      = bk k ((q : ℝ)⁻¹) + bkPrime k ((q : ℝ)⁻¹) / (Acoef k : ℝ) *
          totalDelta μ R ((q : ℝ)⁻¹))
    (herror : (∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
          spanningAverageError μ R (M := M) (h := (q : ℝ)⁻¹)
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hderiv := bkPrime_bound_of_polynomial hk (inv_pos.mpr hqR)
    (inv_le_one_of_one_le₀ hq1) hpoly
  exact general_penalty_half_with_sum_identities hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree hmain herror hderiv ht
set_option maxHeartbeats 1000000 in
theorem general_penalty_half_of_polynomial [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹) (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x)
    (herror : (∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
          spanningAverageError μ R (M := M) (h := (q : ℝ)⁻¹)
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      ≤ Jk k M * totalVe μ R ((q : ℝ)⁻¹))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmain := hmain_of_polynomial hk (μ := μ) R ((q : ℝ)⁻¹)
    (inv_pos.mpr hqR) hpoly
  exact general_penalty_half_from_polynomial hμ hk hq hqQ hM0 hM1 hMle hhM hMbound
    hloop hTfree hpoly hmain herror ht
set_option maxHeartbeats 1000000 in
theorem general_penalty_half_of_polynomial_only [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹) (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x)
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹) := by
  have herror := herror_bound (μ := μ) hk R M ((q : ℝ)⁻¹)
  exact general_penalty_half_of_polynomial hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree hpoly herror ht
set_option maxHeartbeats 1000000 in
theorem general_penalty_half_complete [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹) (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) :
    eventProb μ (GoodWord R)
      ≤ Bk k q - (1 / 2) * totalDelta μ R ((q : ℝ)⁻¹) := by
  exact general_penalty_half_of_polynomial_only hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree (fun x hx => bk_eq_bipPolynomial_of_pos hx) ht

end UniformTuran
