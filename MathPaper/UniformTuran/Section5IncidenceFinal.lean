import MathPaper.UniformTuran.Section5UpperFromUnion
import MathPaper.UniformTuran.Section5FinalAssembly

/-!
# Conditional final theorem for Section 5 from the incidence-sum estimate

This assembles the Furedi partition, the pointwise defect lower bounds, the
incidence upper estimate, and the final partition construction.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 6000000 in
theorem aux_partition_arcFree_of_incidence_upper [Nonempty γ] {μ : γ → ℝ}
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
    {E : ℝ} (hE : 0 ≤ E)
    (hTupper : ∀ c : γ,
      (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        ≤ 2 * layerS (by omega : 0 < k) μ R + E)
    (hgapE :
      let δ0 : ℝ := (4 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹) /
        (((k - 1 : ℕ) : ℝ) ^ 2)
      let t0 : ℝ := 2 * Real.sqrt δ0
      let ε : ℝ := Real.sqrt (8 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹)
      let m : ℝ := ((k - 1 : ℕ) : ℝ)
      let η : ℝ := (2 * totalDelta μ R (((r + 1 : ℕ) : ℝ)⁻¹) + E
        + (m - 1) * ((m + 1) * ε + 2 * m * t0) + ε + m * t0) / m
      5 * ε + 4 * η + 5 * t0 < ((r + 1 : ℕ) : ℝ)⁻¹) :
    ∃ rpart : Fin (k - 1) × γ → Fin (r + 1),
      AuxArcFreeSupport (hk := (by omega : 0 < k)) R μ (r + 1) rpart := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hq : 0 < r + 1 := by omega
  let δ0 : ℝ := (4 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹) /
    (((k - 1 : ℕ) : ℝ) ^ 2)
  let t0 : ℝ := 2 * Real.sqrt δ0
  let ε : ℝ := Real.sqrt (8 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹)
  let m : ℝ := ((k - 1 : ℕ) : ℝ)
  let η : ℝ := (2 * totalDelta μ R (((r + 1 : ℕ) : ℝ)⁻¹) + E
    + (m - 1) * ((m + 1) * ε + 2 * m * t0) + ε + m * t0) / m
  have hdata := aux_partition_defect_lower_bounds hμ hk hq hqQ hM0 hM1
    hMle hhM hMbound hloop hTfree ht hqbig hC hd
  dsimp only at hdata
  obtain ⟨p, hI, hmiss, hbi, hout, hin, hWabs, hLayer, hGlobal⟩ := hdata
  have hLayer' : ∀ (s : Fin (k - 1)) (c : γ),
      ((r + 1 : ℕ) : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t0
          ≤ layerGOut hk0 μ R s c ∧
        ((r + 1 : ℕ) : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t0
          ≤ layerGIn hk0 μ R s c := by
    simpa [ε, t0, δ0, m] using hLayer
  have hGlobal' : ∀ v : Fin (k - 1) × γ,
      ((r + 1 : ℕ) : ℝ)⁻¹ - ε - t0
          ≤ gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk0 R) v ∧
        ((r + 1 : ℕ) : ℝ)⁻¹ - ε - t0
          ≤ gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk0 R) v := by
    simpa [ε, t0, δ0, m] using hGlobal
  have hTup : ∀ c : γ, μ c ≠ 0 →
      (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        ≤ 2 * layerS hk0 μ R + E := by
    intro c _
    exact hTupper c
  have hUp := gOut_gIn_le_of_incidence_upper (hk := hk0) hk2 hμ R hq
    (ε := ε) (t := t0) (E := E) hLayer' hGlobal' hTup
  dsimp only at hUp
  have hupper : ∀ v : Fin (k - 1) × γ,
      gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk0 R) v
          ≤ ((r + 1 : ℕ) : ℝ)⁻¹ + η ∧
        gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk0 R) v
          ≤ ((r + 1 : ℕ) : ℝ)⁻¹ + η := by
    intro v
    have hv := hUp v.1 v.2 (hpos v.2)
    simpa [η, m] using hv
  have hgap' : t0 < ((r + 1 : ℕ) : ℝ)⁻¹ - 5 * ε - 4 * η - 4 * t0 := by
    dsimp only at hgapE
    dsimp [η, m] at hgapE ⊢
    linarith
  have hη : 0 ≤ η := by
    dsimp [η, m]
    have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    have hnonneg : 0 ≤ 2 * totalDelta μ R (((r + 1 : ℕ) : ℝ)⁻¹) + E
        + (((k - 1 : ℕ) : ℝ) - 1) * ((((k - 1 : ℕ) : ℝ) + 1) * ε
          + 2 * ((k - 1 : ℕ) : ℝ) * t0)
        + ε + ((k - 1 : ℕ) : ℝ) * t0 := by
      have ht0 : 0 ≤ t0 := by
        dsimp [t0]; positivity
      have hε : 0 ≤ ε := Real.sqrt_nonneg _
      have hm0 : 0 ≤ ((k - 1 : ℕ) : ℝ) - 1 := by
        have : (1 : ℕ) ≤ k - 1 := by omega
        have hc : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hbracket_nonneg : 0 ≤ (((k - 1 : ℕ) : ℝ) + 1) * ε
          + 2 * ((k - 1 : ℕ) : ℝ) * t0 := by positivity
      have := mul_nonneg hm0 hbracket_nonneg
      have hm0' : 0 ≤ ((k - 1 : ℕ) : ℝ) * t0 := by positivity
      nlinarith
    exact div_nonneg hnonneg hmpos.le
  exact aux_partition_arcFree_of_defect_upper hμ hk hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd hη hupper hgap'

end UniformTuran
