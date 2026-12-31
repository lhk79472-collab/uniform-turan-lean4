import MathPaper.UniformTuran.Section5Bracket

/-!
# Pointwise defect upper bounds from an incidence-sum estimate

The remaining analytic input from the paper is the union-bound estimate for
the incidence sum of conditional edge defects.  Assuming it for every
positive-weight colour, together with the already proved pointwise lower
bounds, this file derives the pointwise upper bounds used by the final
assembly of Section 5.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 6000000 in
theorem gOut_gIn_le_of_incidence_upper {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ}
    (hq : 0 < q) {ε t E : ℝ}
    (hlayer : ∀ (s : Fin (k - 1)) (c : γ),
      (q : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t ≤ layerGOut hk μ R s c ∧
      (q : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t ≤ layerGIn hk μ R s c)
    (hglobal : ∀ v : Fin (k - 1) × γ,
      (q : ℝ)⁻¹ - ε - t
          ≤ gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) v ∧
        (q : ℝ)⁻¹ - ε - t
          ≤ gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) v)
    (hTupper : ∀ c : γ, μ c ≠ 0 →
      (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        ≤ 2 * layerS hk μ R + E) :
    let m : ℝ := ((k - 1 : ℕ) : ℝ)
    let h : ℝ := (q : ℝ)⁻¹
    let η : ℝ := (2 * totalDelta μ R h
      + E
      + (m - 1) * ((m + 1) * ε + 2 * m * t)
      + ε + m * t) / m
    ∀ (s : Fin (k - 1)) (c : γ), μ c ≠ 0 →
      gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c) ≤ h + η ∧
      gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c) ≤ h + η := by
  classical
  let m : ℝ := ((k - 1 : ℕ) : ℝ)
  let h : ℝ := (q : ℝ)⁻¹
  have hmpos : 0 < m := by
    dsimp [m]
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : m ≠ 0 := ne_of_gt hmpos
  let L : ℝ := (m + 1) * h - (m + 1) * ε - 2 * m * t
  have hlayerS : layerS hk μ R = (Acoef k : ℝ) * h + totalDelta μ R h := by
    have hlt := layerT_eq_totalDelta hk μ R h
    dsimp [layerT] at hlt
    linarith
  have hAc : (Acoef k : ℝ) = m * (m + 1) / 2 := by
    have hk1 : 1 ≤ k := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]
      norm_num
    rw [Acoef_cast hk1]
    dsimp [m]
    rw [hcast]
    ring
  have h2A : 2 * layerS hk μ R = m * (m + 1) * h + 2 * totalDelta μ R h := by
    rw [hlayerS, hAc]
    ring
  have hSumBase : 2 * layerS hk μ R - (m - 1) * L
      = (m + 1) * h + 2 * totalDelta μ R h
          + (m - 1) * ((m + 1) * ε + 2 * m * t) := by
    dsimp [L]
    rw [h2A]
    ring
  let η : ℝ := (2 * totalDelta μ R h
    + E
    + (m - 1) * ((m + 1) * ε + 2 * m * t)
    + ε + m * t) / m
  dsimp only
  intro s c hc
  have hTc := hTupper c hc
  have hB1low : ∀ t' : Fin (k - 1),
      L ≤ layerGIn hk μ R t' c
        + m * gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (t', c) := by
    intro t'
    have h1 := (hlayer t' c).2
    have h2 := (hglobal (t', c)).1
    have h2' := mul_le_mul_of_nonneg_left h2 hmpos.le
    dsimp [L]
    nlinarith
  have hB2low : ∀ t' : Fin (k - 1),
      L ≤ layerGOut hk μ R t' c
        + m * gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (t', c) := by
    intro t'
    have h1 := (hlayer t' c).1
    have h2 := (hglobal (t', c)).2
    have h2' := mul_le_mul_of_nonneg_left h2 hmpos.le
    dsimp [L]
    nlinarith
  have hsum1 := sum_layerBracket_eq_incidence (hk := hk) hk2 hμ R hc
  have hsum2 := sum_layerBracketIn_eq_incidence (hk := hk) hk2 hμ R hc
  let B1 : Fin (k - 1) → ℝ := fun t' =>
    layerGIn hk μ R t' c
      + m * gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (t', c)
  let B2 : Fin (k - 1) → ℝ := fun t' =>
    layerGOut hk μ R t' c
      + m * gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (t', c)
  have hsumB1 : (∑ t' : Fin (k - 1), B1 t')
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0 := by
    dsimp [B1]
    exact hsum1
  have hsumB2 : (∑ t' : Fin (k - 1), B2 t')
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0 := by
    dsimp [B2]
    exact hsum2
  have herase1 : L * (m - 1) ≤ ∑ t' ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, B1 t' := by
    have hsumconst : (∑ t' ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, L)
        = L * (m - 1) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((k - 1 - 1 : ℕ) : ℝ) = m - 1 := by
        dsimp [m]
        have hk1 : 1 ≤ k - 1 := by omega
        rw [Nat.cast_sub hk1]
        norm_num
      rw [hcast]
      ring
    rw [← hsumconst]
    apply Finset.sum_le_sum
    intro t' _
    exact hB1low t'
  have herase2 : L * (m - 1) ≤ ∑ t' ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, B2 t' := by
    have hsumconst : (∑ t' ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, L)
        = L * (m - 1) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((k - 1 - 1 : ℕ) : ℝ) = m - 1 := by
        dsimp [m]
        have hk1 : 1 ≤ k - 1 := by omega
        rw [Nat.cast_sub hk1]
        norm_num
      rw [hcast]
      ring
    rw [← hsumconst]
    apply Finset.sum_le_sum
    intro t' _
    exact hB2low t'
  have hB1le : B1 s ≤ 2 * layerS hk μ R + E - (m - 1) * L := by
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin (k - 1))) B1
      (Finset.mem_univ s)).symm
    have htot : (∑ t' : Fin (k - 1), B1 t')
        = (∑ i : Fin k, ∑ j : Fin k,
            if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0) := hsumB1
    have hsplit2 : (∑ i : Fin k, ∑ j : Fin k,
            if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        = B1 s + ∑ t' ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, B1 t' := by
      rw [← htot]; exact hsplit
    nlinarith
  have hB2le : B2 s ≤ 2 * layerS hk μ R + E - (m - 1) * L := by
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin (k - 1))) B2
      (Finset.mem_univ s)).symm
    have htot : (∑ t' : Fin (k - 1), B2 t')
        = (∑ i : Fin k, ∑ j : Fin k,
            if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0) := hsumB2
    have hsplit2 : (∑ i : Fin k, ∑ j : Fin k,
            if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        = B2 s + ∑ t' ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, B2 t' := by
      rw [← htot]; exact hsplit
    nlinarith
  constructor
  · have h1 := (hlayer s c).2
    have hsub : m * gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)
        ≤ 2 * layerS hk μ R + E - (m - 1) * L
          - (h - ε - m * t) := by
      have hB := hB1le
      dsimp [B1] at hB
      linarith
    have hcalc : 2 * layerS hk μ R + E - (m - 1) * L
          - (h - ε - m * t)
        = m * h + (2 * totalDelta μ R h + E
          + (m - 1) * ((m + 1) * ε + 2 * m * t) + ε + m * t) := by
      linarith [hSumBase]
    have hmη : m * η = 2 * totalDelta μ R h + E
        + (m - 1) * ((m + 1) * ε + 2 * m * t) + ε + m * t := by
      dsimp [η]
      field_simp [hmne]
    have hmul : m * gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)
        ≤ m * (h + η) := by
      calc
        m * gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)
            ≤ 2 * layerS hk μ R + E - (m - 1) * L - (h - ε - m * t) := hsub
        _ = m * h + (2 * totalDelta μ R h + E
            + (m - 1) * ((m + 1) * ε + 2 * m * t) + ε + m * t) := hcalc
        _ = m * (h + η) := by
              nlinarith [hmη]
    exact le_of_mul_le_mul_left hmul hmpos
  · have h1 := (hlayer s c).1
    have hsub : m * gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)
        ≤ 2 * layerS hk μ R + E - (m - 1) * L
          - (h - ε - m * t) := by
      have hB := hB2le
      dsimp [B2] at hB
      linarith
    have hcalc : 2 * layerS hk μ R + E - (m - 1) * L
          - (h - ε - m * t)
        = m * h + (2 * totalDelta μ R h + E
          + (m - 1) * ((m + 1) * ε + 2 * m * t) + ε + m * t) := by
      linarith [hSumBase]
    have hmη : m * η = 2 * totalDelta μ R h + E
        + (m - 1) * ((m + 1) * ε + 2 * m * t) + ε + m * t := by
      dsimp [η]
      field_simp [hmne]
    have hmul : m * gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)
        ≤ m * (h + η) := by
      calc
        m * gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)
            ≤ 2 * layerS hk μ R + E - (m - 1) * L - (h - ε - m * t) := hsub
        _ = m * h + (2 * totalDelta μ R h + E
            + (m - 1) * ((m + 1) * ε + 2 * m * t) + ε + m * t) := hcalc
        _ = m * (h + η) := by
              nlinarith [hmη]
    exact le_of_mul_le_mul_left hmul hmpos

end UniformTuran
