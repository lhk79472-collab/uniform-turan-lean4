import MathPaper.UniformTuran.LayerPartWeights

/-!
# Final conditional assembly of Section 5

Under the two global directional-defect upper bounds (the remaining input from
the weight-optimality/bracket argument of the paper), this file assembles the
exceptional-part assignment and proves the arc-free partition conclusion.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma commonBidir_self_eq_bidirNbr (arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop)
    (part : Fin (k - 1) × γ → Fin q) (S : Finset (Fin (k - 1) × γ))
    (v : Fin (k - 1) × γ) (b : Fin q) :
    commonBidir arc part S v v b = bidirNbr arc part S v b := by
  classical
  ext z
  simp [commonBidir, bidirNbr, and_assoc, and_left_comm, and_comm]

set_option maxHeartbeats 6000000 in
theorem aux_partition_arcFree_of_defect_upper [Nonempty γ] {μ : γ → ℝ}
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
    {η : ℝ} (hη : 0 ≤ η)
    (hupper : ∀ v : Fin (k - 1) × γ,
      gOut (layerMeasure μ (uniformLayerWeight k))
          (AuxArc (by omega : 0 < k) R) v ≤ ((r + 1 : ℕ) : ℝ)⁻¹ + η ∧
      gIn (layerMeasure μ (uniformLayerWeight k))
          (AuxArc (by omega : 0 < k) R) v ≤ ((r + 1 : ℕ) : ℝ)⁻¹ + η)
    (hgap :
      let δ0 : ℝ := (4 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹) /
        (((k - 1 : ℕ) : ℝ) ^ 2)
      let t0 : ℝ := 2 * Real.sqrt δ0
      let ε : ℝ := Real.sqrt (8 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹)
      t0 < ((r + 1 : ℕ) : ℝ)⁻¹ - 5 * ε - 4 * η - 4 * t0) :
    ∃ rpart : Fin (k - 1) × γ → Fin (r + 1),
      AuxArcFreeSupport (hk := (by omega : 0 < k)) R μ (r + 1) rpart := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hq : 0 < r + 1 := by omega
  let hqR : ℝ := ((r + 1 : ℕ) : ℝ)
  let h : ℝ := hqR⁻¹
  let δ0 : ℝ := (4 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹) /
    (((k - 1 : ℕ) : ℝ) ^ 2)
  let t0 : ℝ := 2 * Real.sqrt δ0
  let ε : ℝ := Real.sqrt (8 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹)
  let η' : ℝ := η
  let τ : ℝ := h - 5 * ε - 4 * η - 4 * t0
  let D : ℝ := η + ε + t0
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    positivity
  have ht0pos : 0 < t0 := by
    dsimp [t0]; positivity
  have hgap' : t0 < τ := by simpa [τ, h, hqR, ε, t0, δ0] using hgap
  have hτpos : 0 < τ := lt_trans ht0pos hgap'
  have hεnonneg : 0 ≤ ε := Real.sqrt_nonneg _
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hνnonneg : ∀ x, 0 ≤ ν x :=
    layerMeasure_nonneg hμ.1 (uniformLayerWeight_isProbability hk2).1
  have hνprob : IsProbability ν :=
    layerMeasure_isProbability hμ (uniformLayerWeight_isProbability hk2)
  have hTuniv : TFreeOn (AuxArc hk0 R) Finset.univ (r + 2) :=
    (auxTFreeOn_univ_iff (k := k) (R := R) (r := r + 2)).2 hTfree
  have hloopuniv : ∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)),
      ¬ AuxArc hk0 R x x := by intro x _; exact hloop x
  -- Furedi partition plus all lower bounds
  have hdata := aux_partition_defect_lower_bounds hμ hk hq hqQ hM0 hM1
    hMle hhM hMbound hloop hTfree ht hqbig hC hd
  dsimp only at hdata
  obtain ⟨p, hI, hmiss2, hbi, houtS, hinS, hWabs, hLayer, hGlobal⟩ := hdata
  have hmiss : missingCrossMass (AuxArc hk0 R) ν p < t0 ^ 2 := by
    have hs := Real.sq_sqrt (le_of_lt hδ0pos)
    dsimp [t0]
    nlinarith [hmiss2, hs, hδ0pos]
  have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hmpos
  have hWlow : ∀ a : Fin (r + 1),
      h - ε ≤ partWeight ν p a := by
    intro a
    dsimp [h]
    rw [show ν = layerMeasure μ (uniformLayerWeight k) from rfl,
      partWeight_layerMeasure_uniform μ p a]
    have hsumlow : ∑ s : Fin (k - 1), (hqR⁻¹ - ε)
        ≤ ∑ s : Fin (k - 1), layerPartWeight μ p s a := by
      apply Finset.sum_le_sum
      intro s _
      have habs : |layerPartWeight μ p s a - hqR⁻¹| ≤ ε := by
        simpa [ε, hqR] using hWabs s a
      linarith [(abs_le.mp habs).1]
    have hsumconst : ∑ s : Fin (k - 1), (hqR⁻¹ - ε)
        = ((k - 1 : ℕ) : ℝ) * (hqR⁻¹ - ε) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left (hsumconst ▸ hsumlow)
      (inv_nonneg.mpr hmpos.le)
    have hid : ((k - 1 : ℕ) : ℝ)⁻¹ *
        (((k - 1 : ℕ) : ℝ) * (hqR⁻¹ - ε)) = hqR⁻¹ - ε := by
      rw [← mul_assoc, inv_mul_cancel₀ hmne, one_mul]
    linarith
  -- concentration for out- and in-defects
  have houtconc : ∀ v : Fin (k - 1) × γ,
      ∃ a : Fin (r + 1),
        (∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v a, ν x) < t0 ∧
        ∑ b ∈ (Finset.univ : Finset (Fin (r + 1))).erase a,
            (partWeight ν p b
              - ∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x)
          ≤ η + ε + t0 := by
    intro v
    exact exists_small_outPart_and_restDefect_le hk2 hμ R hq p hloop hTfree
      ht0pos hmiss hWlow v (hupper v).1
  have hinconc : ∀ v : Fin (k - 1) × γ,
      ∃ a : Fin (r + 1),
        (∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v a, ν x) < t0 ∧
        ∑ b ∈ (Finset.univ : Finset (Fin (r + 1))).erase a,
            (partWeight ν p b
              - ∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x)
          ≤ η + ε + t0 := by
    intro v
    exact exists_small_inPart_and_restDefect_le hk2 hμ R hq p hloop hTfree
      ht0pos hmiss hWlow v (hupper v).2
  let aout : Fin (k - 1) × γ → Fin (r + 1) :=
    fun v => Classical.choose (houtconc v)
  have haout : ∀ v : Fin (k - 1) × γ,
      (∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v (aout v), ν x) < t0 ∧
      ∑ b ∈ (Finset.univ : Finset (Fin (r + 1))).erase (aout v),
          (partWeight ν p b
            - ∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x)
        ≤ η + ε + t0 := by
    intro v
    exact Classical.choose_spec (houtconc v)
  let ain : Fin (k - 1) × γ → Fin (r + 1) :=
    fun v => Classical.choose (hinconc v)
  have hain : ∀ v : Fin (k - 1) × γ,
      (∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v (ain v), ν x) < t0 ∧
      ∑ b ∈ (Finset.univ : Finset (Fin (r + 1))).erase (ain v),
          (partWeight ν p b
            - ∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x)
        ≤ η + ε + t0 := by
    intro v
    exact Classical.choose_spec (hinconc v)
  -- individual defect bounds from the concentration sum bound
  have houtDefLe : ∀ (v : Fin (k - 1) × γ) (b : Fin (r + 1)),
      b ≠ aout v →
      partWeight ν p b
        - ∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x
        ≤ η + ε + t0 := by
    intro v b hb
    have hmem : b ∈ (Finset.univ : Finset (Fin (r + 1))).erase (aout v) := by
      simp [hb]
    have hnonneg : ∀ c ∈ (Finset.univ : Finset (Fin (r + 1))).erase (aout v),
        0 ≤ partWeight ν p c
          - ∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v c, ν x := by
      intro c _
      exact sub_nonneg.mpr (outPartNbr_mass_le_partWeight hνnonneg p Finset.univ v c)
    exact (Finset.single_le_sum hnonneg hmem).trans (haout v).2
  have hinDefLe : ∀ (v : Fin (k - 1) × γ) (b : Fin (r + 1)),
      b ≠ ain v →
      partWeight ν p b
        - ∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x
        ≤ η + ε + t0 := by
    intro v b hb
    have hmem : b ∈ (Finset.univ : Finset (Fin (r + 1))).erase (ain v) := by
      simp [hb]
    have hnonneg : ∀ c ∈ (Finset.univ : Finset (Fin (r + 1))).erase (ain v),
        0 ≤ partWeight ν p c
          - ∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v c, ν x := by
      intro c _
      exact sub_nonneg.mpr (inPartNbr_mass_le_partWeight hνnonneg p Finset.univ v c)
    exact (Finset.single_le_sum hnonneg hmem).trans (hain v).2
  -- the two exceptional parts coincide
  have hcoincide : ∀ v : Fin (k - 1) × γ, aout v = ain v := by
    intro v
    by_contra hne
    have hmissτ : missingCrossMass (AuxArc hk0 R) ν p < τ ^ 2 := by
      have hle : t0 ^ 2 ≤ τ ^ 2 := by nlinarith [ht0pos, hgap']
      exact lt_of_lt_of_le hmiss hle
    have hin0 : τ ≤ ∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v (aout v), ν x := by
      have hle := hinDefLe v (aout v) (by intro h; exact hne h)
      have hw := hWlow (aout v)
      have hD : τ = h - ε - 4 * D := by
        dsimp [τ, D]; ring
      have hD2 : D = η + ε + t0 := rfl
      have : τ = h - 5 * ε - 4 * η - 4 * t0 := rfl
      nlinarith [hle, hw, hη, hεnonneg, ht0pos.le, this]
    have hout1 : τ ≤ ∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v (ain v), ν x := by
      have hle := houtDefLe v (ain v) (by intro h; exact hne h.symm)
      have hw := hWlow (ain v)
      nlinarith [hle, hw, hη, hεnonneg, ht0pos.le]
    have hboth : ∀ b : Fin (r + 1), b ≠ aout v → b ≠ ain v →
        τ ≤ ∑ x ∈ bidirNbr (AuxArc hk0 R) p Finset.univ v b, ν x := by
      intro b hb0 hb1
      have hbo := houtDefLe v b hb0
      have hbi := hinDefLe v b hb1
      have hbid := commonBidir_mass_ge_of_four_defects hk2 hμ R p v v b
        hbo hbi hbo hbi
      have heqself := commonBidir_self_eq_bidirNbr (AuxArc hk0 R) p Finset.univ v b
      rw [heqself] at hbid
      have hw := hWlow b
      nlinarith [hbid, hw, hη, hεnonneg, ht0pos.le]
    exact exceptional_parts_eq_of_lower_bounds_q hq (AuxArc hk0 R) ν hνnonneg
      Finset.univ p v (Finset.mem_univ v) hloopuniv hTuniv hτpos hmissτ
      (lt_of_lt_of_le (haout v).1 (le_of_lt hgap'))
      hin0 (lt_of_lt_of_le (hain v).1 (le_of_lt hgap')) hout1 hboth hne
  -- define the final exceptional assignment
  let rpart : Fin (k - 1) × γ → Fin (r + 1) := aout
  have hrpart_in : ∀ v, rpart v = ain v := by
    intro v; exact hcoincide v
  have hcommon : ∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)),
      ∀ y ∈ (Finset.univ : Finset (Fin (k - 1) × γ)),
        rpart x = rpart y → AuxArc hk0 R x y → ∀ i : Fin r,
          τ ≤ ∑ z ∈ commonBidir (AuxArc hk0 R) p Finset.univ x y
              ((rpart x).succAbove i), ν z := by
    intro x _ y _ hxy harc i
    let b : Fin (r + 1) := (rpart x).succAbove i
    have hba : b ≠ rpart x := by
      exact Fin.succAbove_ne (rpart x) i
    have hby : b ≠ rpart y := by
      intro h; exact hba (by simpa [hxy] using h)
    have hboX := houtDefLe x b (by simpa [rpart] using hba)
    have hbiX := hinDefLe x b (by simpa [rpart, hcoincide x] using hba)
    have hboY := houtDefLe y b (by simpa [rpart] using hby)
    have hbiY := hinDefLe y b (by simpa [rpart, hcoincide y] using hby)
    have hmass := commonBidir_mass_ge_of_four_defects hk2 hμ R p x y b
      hboX hbiX hboY hbiY
    have hw := hWlow b
    have hD : D = η + ε + t0 := rfl
    nlinarith [hmass, hw, hη, hεnonneg, ht0pos.le]
  have hmissτ : missingCrossMass (AuxArc hk0 R) ν p < τ ^ 2 := by
    have hle : t0 ^ 2 ≤ τ ^ 2 := by nlinarith [ht0pos, hgap']
    exact lt_of_lt_of_le hmiss hle
  have hfree : PartIsArcFreeOn (AuxArc hk0 R) Finset.univ rpart :=
    arcFree_of_commonBidir_rpart (AuxArc hk0 R) ν hνnonneg Finset.univ p rpart
      hloopuniv hTuniv hτpos hmissτ hcommon
  refine ⟨rpart, ?_⟩
  intro x y hx hy hxy harc
  exact hfree x (Finset.mem_univ x) y (Finset.mem_univ y) hxy harc

set_option maxHeartbeats 6000000 in
theorem aux_partition_arcFree_of_defect_upper_qinv2 [Nonempty γ] {μ : γ → ℝ}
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
    (hupper : ∀ v : Fin (k - 1) × γ,
      gOut (layerMeasure μ (uniformLayerWeight k))
          (AuxArc (by omega : 0 < k) R) v ≤ ((r + 1 : ℕ) : ℝ)⁻¹
            + (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ∧
      gIn (layerMeasure μ (uniformLayerWeight k))
          (AuxArc (by omega : 0 < k) R) v ≤ ((r + 1 : ℕ) : ℝ)⁻¹
            + (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹)
    (hgap :
      let δ0 : ℝ := (4 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹) /
        (((k - 1 : ℕ) : ℝ) ^ 2)
      let t0 : ℝ := 2 * Real.sqrt δ0
      let ε : ℝ := Real.sqrt (8 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹)
      5 * ε + 5 * t0 + 4 * (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹
        < ((r + 1 : ℕ) : ℝ)⁻¹) :
    ∃ rpart : Fin (k - 1) × γ → Fin (r + 1),
      AuxArcFreeSupport (hk := (by omega : 0 < k)) R μ (r + 1) rpart := by
  classical
  let δ0 : ℝ := (4 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹) /
    (((k - 1 : ℕ) : ℝ) ^ 2)
  let t0 : ℝ := 2 * Real.sqrt δ0
  let ε : ℝ := Real.sqrt (8 * C * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹)
  have hη : (0 : ℝ) ≤ (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
  apply aux_partition_arcFree_of_defect_upper hμ hk hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd hη hupper
  dsimp only
  dsimp only at hgap
  linarith

end UniformTuran
