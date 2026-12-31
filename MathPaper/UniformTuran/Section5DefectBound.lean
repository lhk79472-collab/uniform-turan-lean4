import MathPaper.UniformTuran.FinalPenalty

/-!
# Retaining the `tau` and `omega` terms in the penalty inequality

The final penalty statements used for the upper-bound proof dropped the
nonnegative `tau` and `omega` terms.  Section 5 needs the quantitative
version: from near-extremality one must obtain that `t`, `tau`, and `omega`
are all `O(h^4)`.  This file re-runs the penalty proof while retaining those
terms.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1000000 in
theorem general_penalty_of_bounds_full [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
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
      ≤ bk k ((q : ℝ)⁻¹)
        + (-1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2) *
            totalDelta μ R ((q : ℝ)⁻¹)
        - (1 - Nk k * M) * tau μ R
        - (1 - 8 * Nk k * M) * omega μ R := by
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
  calc
    eventProb μ (GoodWord R)
        ≤ forestFunctional μ R - (1 - Nk k * M) * tau μ R
            - (1 - 8 * Nk k * M) * omega μ R := hcl
    _ ≤ (bk k h + (-1 + Uk k / (q : ℝ) + Vstar k / (q : ℝ) ^ 2) * t)
            - (1 - Nk k * M) * tau μ R
            - (1 - 8 * Nk k * M) * omega μ R := by
          have ht0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
          have ho0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
          nlinarith [hbundle]

/-- If the density is within `δ` of `B_k(q)`, the retained penalty inequality
implies a weighted sum of `t`, `tau`, and `omega` bounded by `δ`. -/
theorem defect_weighted_sum_le_of_near_extreme [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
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
    (hN2 : 0 ≤ 1 - 8 * Nk k * M) {δ : ℝ}
    (hd : Bk k q - δ ≤ eventProb μ (GoodWord R)) :
    (1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2) *
        totalDelta μ R ((q : ℝ)⁻¹)
      + (1 - Nk k * M) * tau μ R
      + (1 - 8 * Nk k * M) * omega μ R ≤ δ := by
  have hfull := general_penalty_of_bounds_full hμ hk hq hM0 hM1 hMbound
    hfunc hvariance hcoef ht hN1 hN2
  have hBk : Bk k q = bk k ((q : ℝ)⁻¹) := rfl
  linarith

set_option maxHeartbeats 2000000 in
theorem defect_weighted_sum_le_complete [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹)) {δ : ℝ}
    (hd : Bk k q - δ ≤ eventProb μ (GoodWord R)) :
    (1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2) *
        totalDelta μ R ((q : ℝ)⁻¹)
      + (1 - Nk k * M) * tau μ R
      + (1 - 8 * Nk k * M) * omega μ R ≤ δ := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x :=
    fun x hx => bk_eq_bipPolynomial_of_pos hx
  have hh0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqR
  have hh1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hmain := hmain_of_polynomial hk (μ := μ) R ((q : ℝ)⁻¹) hh0 hpoly
  have herror := herror_bound (μ := μ) hk R M ((q : ℝ)⁻¹)
  have hfunc := functional_expansion_of_sum_identities hμ R hM0
    (le_of_lt hh0) hh1 hhM hMbound hmain herror
  have hvariance := variance_bound_totalVe (by omega : 3 ≤ k) hq hμ R
    hloop hTfree hM0 hMbound
  have hderiv := bkPrime_bound_of_polynomial hk hh0 hh1 hpoly
  have hJ := Jk_le hk hM0 hM1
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
  exact defect_weighted_sum_le_of_near_extreme hμ hk hq hM0 hM1 hMbound
    hfunc hvariance hcoef ht hN1 hN2 hd

set_option maxHeartbeats 2000000 in
theorem totalDelta_add_tau_add_omega_le_two_mul_delta [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {δ : ℝ}
    (hd : Bk k q - δ ≤ eventProb μ (GoodWord R)) :
    totalDelta μ R ((q : ℝ)⁻¹) + tau μ R + omega μ R ≤ 2 * δ := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hW := defect_weighted_sum_le_complete hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hd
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
        ≤ (q : ℝ) * (q : ℝ) :=
      mul_le_mul h2V h2V (by positivity) (le_of_lt hqR)
    have hs := Real.sq_sqrt hVs0
    nlinarith [hmul, hs]
  have hVle : Vstar k / (q : ℝ) ^ 2 ≤ 1 / 4 := by
    have hq2pos : 0 < (q : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hq2pos]
    nlinarith [hsqV]
  have hck : 0 ≤ Nk k := Nk_nonneg k
  have hNM : Nk k * M ≤ 1 / 16 := by
    calc
      Nk k * M ≤ Nk k * (Lk k * (q : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hMle hck
      _ = (Nk k * Lk k) / (q : ℝ) := by ring
      _ ≤ 1 / 16 := by
        rw [div_le_iff₀ hqR]
        nlinarith [hqbig]
  have hct : (1 / 2 : ℝ) ≤ 1 - Uk k / (q : ℝ) - Vstar k / (q : ℝ) ^ 2 := by
    linarith
  have hctau : (1 / 2 : ℝ) ≤ 1 - Nk k * M := by linarith
  have hcomega : (1 / 2 : ℝ) ≤ 1 - 8 * Nk k * M := by linarith
  have ht0 : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹) := ht
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  nlinarith [hW, hct, hctau, hcomega, ht0, htau0, homega0]

theorem totalDelta_add_tau_add_omega_le_inv_four [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {C : ℝ}
    (hd : Bk k q - C * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R)) :
    totalDelta μ R ((q : ℝ)⁻¹) + tau μ R + omega μ R
      ≤ 2 * C * ((q : ℝ) ^ 4)⁻¹ := by
  simpa [mul_assoc] using
    (totalDelta_add_tau_add_omega_le_two_mul_delta hμ hk hq hqQ hM0 hM1
      hMle hhM hMbound hloop hTfree ht hqbig hd)

end UniformTuran
