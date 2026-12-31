import MathPaper.UniformTuran.Section5IncidenceFinal
import MathPaper.UniformTuran.Section5IncidenceUpper

/-!
# Final Section 5 theorem for a positive probability weight

We instantiate the conditional final theorem with the incidence upper bound.
Zero-weight colours are handled separately; in this file we assume every
colour has positive weight, so that the pointwise upper bound applies to all
colours.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma sqrt_le_half (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ≤ (x + 1) / 2 := by
  have hs := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

lemma sqrt_mul_inv_four_le {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    Real.sqrt (x * (q ^ 4)⁻¹) ≤ ((x + 1) / 2) * (q ^ 2)⁻¹ := by
  have hq0 : 0 < q := by linarith
  have hq2nonneg : 0 ≤ (q ^ 2)⁻¹ := by positivity
  have hrew : x * (q ^ 4)⁻¹ = x * ((q ^ 2)⁻¹) ^ 2 := by
    have hqne : q ≠ 0 := by linarith
    field_simp [hqne]
  rw [hrew, Real.sqrt_mul hx, Real.sqrt_sq hq2nonneg]
  exact mul_le_mul_of_nonneg_right (sqrt_le_half x hx) hq2nonneg

/-- An explicit threshold on `q = r+1` which forces the numerical gap
condition used in the final Section 5 theorem. -/
noncomputable def gapConstant (k : ℕ) (C : ℝ) : ℝ :=
  let A : ℝ := ((orderedEdges k).card : ℝ)
  let m : ℝ := ((k - 1 : ℕ) : ℝ)
  let Kε : ℝ := (8 * C + 1) / 2
  let Kt : ℝ := 4 * C + 1
  let K1 : ℝ := (k : ℝ) / 2 * A ^ 2 * (Lk k) ^ 2
  let Kη : ℝ := (2 * (2 * C) + K1
    + (m - 1) * ((m + 1) * Kε + 2 * m * Kt) + Kε + m * Kt) / m
  5 * Kε + 4 * Kη + 5 * Kt

set_option maxHeartbeats 6000000 in
theorem aux_partition_arcFree_of_isMax_positive [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {r : ℕ}
    (hk : 4 ≤ k) (hqQ : Qk k ≤ r + 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * ((r + 1 : ℕ) : ℝ)⁻¹)
    (hhM : ((r + 1 : ℕ) : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (r + 2))
    (ht : 0 ≤ totalDelta μ R (((r + 1 : ℕ) : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ ((r + 1 : ℕ) : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k (r + 1) - C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹
      ≤ eventProb μ (GoodWord R))
    (hpos : ∀ a : γ, μ a ≠ 0)
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      eventProb ν (GoodWord R) ≤ eventProb μ (GoodWord R))
    (hgap :
      let δ0 : ℝ := (4 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹) /
        (((k - 1 : ℕ) : ℝ) ^ 2)
      let t0 : ℝ := 2 * Real.sqrt δ0
      let ε : ℝ := Real.sqrt (8 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹)
      let m : ℝ := ((k - 1 : ℕ) : ℝ)
      let E0 : ℝ := (k : ℝ) * (1 / 2 *
        (((orderedEdges k).card : ℝ) ^ 2) * M ^ 2)
      let η : ℝ := (2 * totalDelta μ R (((r + 1 : ℕ) : ℝ)⁻¹) + E0
        + (m - 1) * ((m + 1) * ε + 2 * m * t0) + ε + m * t0) / m
      5 * ε + 4 * η + 5 * t0 < ((r + 1 : ℕ) : ℝ)⁻¹) :
    ∃ rpart : Fin (k - 1) × γ → Fin (r + 1),
      AuxArcFreeSupport (hk := (by omega : 0 < k)) R μ (r + 1) rpart := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  let E0 : ℝ := (k : ℝ) * (1 / 2 *
    (((orderedEdges k).card : ℝ) ^ 2) * M ^ 2)
  have hEnn : 0 ≤ E0 := by
    dsimp [E0]
    positivity
  have hTupper : ∀ c : γ,
      (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        ≤ 2 * layerS hk0 μ R + E0 := by
    intro c
    have hc := hpos c
    have h := incidence_upper_of_isMax (μ := μ) hμ R hk0 hk2 hmax hM0 hMbound hc
    dsimp [E0]
    simpa [mul_assoc] using h
  exact aux_partition_arcFree_of_incidence_upper hμ hk hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd hpos hEnn hTupper hgap

set_option maxHeartbeats 8000000 in
theorem aux_partition_arcFree_of_isMax_positive_large [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {r : ℕ}
    (hk : 4 ≤ k) (hqQ : Qk k ≤ r + 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * ((r + 1 : ℕ) : ℝ)⁻¹)
    (hhM : ((r + 1 : ℕ) : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (r + 2))
    (ht : 0 ≤ totalDelta μ R (((r + 1 : ℕ) : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ ((r + 1 : ℕ) : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k (r + 1) - C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹
      ≤ eventProb μ (GoodWord R))
    (hpos : ∀ a : γ, μ a ≠ 0)
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      eventProb ν (GoodWord R) ≤ eventProb μ (GoodWord R))
    (hqlarge : gapConstant k C < ((r + 1 : ℕ) : ℝ)) :
    ∃ rpart : Fin (k - 1) × γ → Fin (r + 1),
      AuxArcFreeSupport (hk := (by omega : 0 < k)) R μ (r + 1) rpart := by
  classical
  let Q : ℝ := ((r + 1 : ℕ) : ℝ)
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hQ1 : 1 ≤ Q := by dsimp [Q]; exact_mod_cast (by omega : 1 ≤ r + 1)
  have hq : 0 < r + 1 := by omega
  let m : ℝ := ((k - 1 : ℕ) : ℝ)
  have hm3 : 3 ≤ m := by
    dsimp [m]
    exact_mod_cast (by omega : 3 ≤ k - 1)
  have hm1 : 1 ≤ m := by linarith
  have hmpos : 0 < m := by linarith
  let A : ℝ := ((orderedEdges k).card : ℝ)
  let Kε : ℝ := (8 * C + 1) / 2
  let Kt : ℝ := 4 * C + 1
  let K1 : ℝ := (k : ℝ) / 2 * A ^ 2 * (Lk k) ^ 2
  let Kη : ℝ := (2 * (2 * C) + K1
    + (m - 1) * ((m + 1) * Kε + 2 * m * Kt) + Kε + m * Kt) / m
  let δ0 : ℝ := (4 * C * (Q ^ 4)⁻¹) / (m ^ 2)
  let t0 : ℝ := 2 * Real.sqrt δ0
  let ε : ℝ := Real.sqrt (8 * C * (Q ^ 4)⁻¹)
  let E0 : ℝ := (k : ℝ) * (1 / 2 * A ^ 2 * M ^ 2)
  let η : ℝ := (2 * totalDelta μ R Q⁻¹ + E0
    + (m - 1) * ((m + 1) * ε + 2 * m * t0) + ε + m * t0) / m
  have hlarge : Kε * 5 + Kη * 4 + Kt * 5 < Q := by
    simpa [gapConstant, A, m, Kε, Kt, K1, Kη, Q, mul_comm, mul_left_comm,
      mul_assoc, add_comm, add_left_comm] using hqlarge
  have hεle : ε ≤ Kε * (Q ^ 2)⁻¹ := by
    dsimp [ε, Kε]
    simpa using sqrt_mul_inv_four_le (x := 8 * C) (q := Q) (by positivity) hQ1
  have hδle : δ0 ≤ 4 * C * (Q ^ 4)⁻¹ := by
    dsimp [δ0]
    have hm2 : 1 ≤ m ^ 2 := by nlinarith [hm3]
    have hc0 : 0 ≤ 4 * C * (Q ^ 4)⁻¹ := by positivity
    have hsinv : (m ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm2
    have h := mul_le_mul_of_nonneg_left hsinv hc0
    simpa [div_eq_mul_inv] using h
  have ht0le : t0 ≤ Kt * (Q ^ 2)⁻¹ := by
    dsimp [t0, Kt]
    have hsqrt : Real.sqrt δ0 ≤ ((4 * C + 1) / 2) * (Q ^ 2)⁻¹ := by
      apply le_trans (Real.sqrt_le_sqrt hδle)
      simpa using sqrt_mul_inv_four_le (x := 4 * C) (q := Q) (by positivity) hQ1
    calc
      2 * Real.sqrt δ0 ≤ 2 * (((4 * C + 1) / 2) * (Q ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = (4 * C + 1) * (Q ^ 2)⁻¹ := by ring
  have hMleQ : M ≤ Lk k * Q⁻¹ := by simpa [Q] using hMle
  have hMsq : M ^ 2 ≤ (Lk k * Q⁻¹) ^ 2 :=
    pow_le_pow_left₀ hM0 hMleQ 2
  have hMsq' : M ^ 2 ≤ (Lk k) ^ 2 * (Q ^ 2)⁻¹ := by
    calc
      M ^ 2 ≤ (Lk k * Q⁻¹) ^ 2 := hMsq
      _ = (Lk k) ^ 2 * (Q ^ 2)⁻¹ := by
        field_simp [ne_of_gt hQpos]
  have hE0le : E0 ≤ K1 * (Q ^ 2)⁻¹ := by
    have hcoef : 0 ≤ (k : ℝ) / 2 * A ^ 2 := by dsimp [A]; positivity
    calc
      E0 = ((k : ℝ) / 2 * A ^ 2) * M ^ 2 := by dsimp [E0]; ring
      _ ≤ ((k : ℝ) / 2 * A ^ 2) * ((Lk k) ^ 2 * (Q ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hMsq' hcoef
      _ = K1 * (Q ^ 2)⁻¹ := by dsimp [K1]; ring
  have hΔsum := totalDelta_add_tau_add_omega_le_inv_four (k := k) (μ := μ) (R := R)
    (M := M) (q := r + 1) hμ hk hq hqQ hM0 hM1 hMle hhM hMbound hloop hTfree ht
    hqbig hd
  have htau0 := tau_nonneg hμ.1 R
  have homega0 := omega_nonneg hμ.1 R
  have hΔle : totalDelta μ R Q⁻¹ ≤ 2 * C * (Q ^ 4)⁻¹ := by
    have := hΔsum
    dsimp [Q]
    linarith
  have h64 : (Q ^ 4)⁻¹ ≤ (Q ^ 2)⁻¹ := by
    field_simp [ne_of_gt hQpos]
    nlinarith [hQ1, sq_nonneg Q]
  have hΔq2 : totalDelta μ R Q⁻¹ ≤ 2 * C * (Q ^ 2)⁻¹ := by
    have hc0 : 0 ≤ 2 * C := by linarith
    calc
      totalDelta μ R Q⁻¹ ≤ 2 * C * (Q ^ 4)⁻¹ := hΔle
      _ ≤ 2 * C * (Q ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h64 hc0
  have hKε0 : 0 ≤ Kε := by dsimp [Kε]; positivity
  have hKt0 : 0 ≤ Kt := by dsimp [Kt]; positivity
  have hm1sub : 0 ≤ m - 1 := by linarith
  have hbracketle : (m + 1) * ε + 2 * m * t0
      ≤ (m + 1) * Kε * (Q ^ 2)⁻¹ + 2 * m * Kt * (Q ^ 2)⁻¹ := by
    apply add_le_add
    · simpa [mul_assoc] using mul_le_mul_of_nonneg_left hεle (by linarith : 0 ≤ m + 1)
    · calc
        2 * m * t0 ≤ 2 * m * (Kt * (Q ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left ht0le (by linarith)
        _ = 2 * m * Kt * (Q ^ 2)⁻¹ := by ring
  have hnumle : 2 * totalDelta μ R Q⁻¹ + E0
        + (m - 1) * ((m + 1) * ε + 2 * m * t0) + ε + m * t0
      ≤ (2 * (2 * C) + K1
          + (m - 1) * ((m + 1) * Kε + 2 * m * Kt) + Kε + m * Kt)
          * (Q ^ 2)⁻¹ := by
    have hΔ2 : 2 * totalDelta μ R Q⁻¹ ≤ 2 * (2 * C) * (Q ^ 2)⁻¹ := by
      nlinarith [hΔq2]
    have hmul := mul_le_mul_of_nonneg_left hbracketle hm1sub
    have hrest : ε + m * t0 ≤ Kε * (Q ^ 2)⁻¹ + m * Kt * (Q ^ 2)⁻¹ := by
      apply add_le_add hεle
      calc m * t0 ≤ m * (Kt * (Q ^ 2)⁻¹) := mul_le_mul_of_nonneg_left ht0le hmpos.le
        _ = m * Kt * (Q ^ 2)⁻¹ := by ring
    nlinarith [hΔ2, hE0le, hmul, hrest]
  have hηle : η ≤ Kη * (Q ^ 2)⁻¹ := by
    have hmpos : 0 < m := hmpos
    have hdiv := div_le_div_of_nonneg_right hnumle hmpos.le
    have hrewrite : (2 * (2 * C) + K1
          + (m - 1) * ((m + 1) * Kε + 2 * m * Kt) + Kε + m * Kt)
          * (Q ^ 2)⁻¹ / m = Kη * (Q ^ 2)⁻¹ := by
      dsimp [Kη]
      ring
    rw [hrewrite] at hdiv
    simpa [η] using hdiv
  have hsumgap : Kε * 5 + Kη * 4 + Kt * 5 < Q := hlarge
  have hgap : 5 * ε + 4 * η + 5 * t0 < Q⁻¹ := by
    have hle : 5 * ε + 4 * η + 5 * t0
        ≤ (Kε * 5 + Kη * 4 + Kt * 5) * (Q ^ 2)⁻¹ := by
      nlinarith [hεle, hηle, ht0le, hKε0, hKt0]
    have hpos2 : 0 < (Q ^ 2)⁻¹ := by positivity
    have hlt : (Kε * 5 + Kη * 4 + Kt * 5) * (Q ^ 2)⁻¹ < Q * (Q ^ 2)⁻¹ :=
      mul_lt_mul_of_pos_right hsumgap hpos2
    have hQinv : Q * (Q ^ 2)⁻¹ = Q⁻¹ := by
      field_simp [ne_of_gt hQpos]
    rw [hQinv] at hlt
    linarith [hle, hlt]
  have hgap' : (let δ0 : ℝ := (4 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹) /
        (((k - 1 : ℕ) : ℝ) ^ 2)
      let t0 : ℝ := 2 * Real.sqrt δ0
      let ε : ℝ := Real.sqrt (8 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹)
      let m : ℝ := ((k - 1 : ℕ) : ℝ)
      let E0 : ℝ := (k : ℝ) * (1 / 2 *
        (((orderedEdges k).card : ℝ) ^ 2) * M ^ 2)
      let η : ℝ := (2 * totalDelta μ R (((r + 1 : ℕ) : ℝ)⁻¹) + E0
        + (m - 1) * ((m + 1) * ε + 2 * m * t0) + ε + m * t0) / m
      5 * ε + 4 * η + 5 * t0 < ((r + 1 : ℕ) : ℝ)⁻¹) := by
    dsimp only
    simpa [Q, δ0, t0, ε, m, E0, η] using hgap
  exact aux_partition_arcFree_of_isMax_positive hμ hk hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd hpos hmax hgap'
end UniformTuran
