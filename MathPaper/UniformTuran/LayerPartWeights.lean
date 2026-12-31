import MathPaper.UniformTuran.AuxPartition

/-!
# Layer-resolved part weights in Section 5

We start translating the Furedi partition into conditional part-weight
estimates on each layer.
-/

namespace UniformTuran

open Finset

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

attribute [local instance] Classical.propDecidable

lemma layerD0_eq_sum_nonArc (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) :
    layerD0 hk μ R
      = ∑ s : Fin (k - 1), ∑ c : γ, ∑ d : γ,
          if ¬ AuxArc hk R (s, c) (s, d) then μ c * μ d else 0 := by
  classical
  unfold layerD0
  apply Finset.sum_congr rfl
  intro s _
  rw [delta_succ_eq_expect_layerGOut hk hμ R s]
  unfold expectColor layerGOut layerOut
  calc
    (∑ a : γ, μ a *
        (1 - ∑ b : γ, μ b * (if AuxArc hk R (s, a) (s, b) then (1 : ℝ) else 0)))
        = ∑ a : γ, μ a * ∑ b : γ,
            (if ¬ AuxArc hk R (s, a) (s, b) then μ b else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          congr 1
          have hsplit : (∑ b : γ, μ b * (if AuxArc hk R (s, a) (s, b) then (1 : ℝ) else 0))
              + (∑ b : γ, μ b * (if ¬ AuxArc hk R (s, a) (s, b) then (1 : ℝ) else 0))
              = ∑ b : γ, μ b := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro b _
            by_cases h : AuxArc hk R (s, a) (s, b) <;> simp [h]
          rw [hμ.2] at hsplit
          have h2 : (∑ b : γ, μ b * (if ¬ AuxArc hk R (s, a) (s, b) then (1 : ℝ) else 0))
              = ∑ b : γ, (if ¬ AuxArc hk R (s, a) (s, b) then μ b else 0) := by
            apply Finset.sum_congr rfl
            intro b _
            by_cases h : ¬ AuxArc hk R (s, a) (s, b) <;> simp [h]
          rw [h2] at hsplit
          linarith
    _ = ∑ c : γ, ∑ d : γ,
          if ¬ AuxArc hk R (s, c) (s, d) then μ c * μ d else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          by_cases h : ¬ AuxArc hk R (s, c) (s, d) <;> simp [h]

section LayerPartWeights

variable {q : ℕ}

/-- Conditional weight of part `a` inside layer `s`. -/
noncomputable def layerPartWeight (μ : γ → ℝ) (p : Fin (k - 1) × γ → Fin q)
    (s : Fin (k - 1)) (a : Fin q) : ℝ :=
  ∑ c : γ, if p (s, c) = a then μ c else 0

noncomputable def layerArcSameMass (arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop)
    (μ : γ → ℝ) (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) : ℝ := by
  classical
  exact ∑ c : γ, ∑ d : γ,
    if p (s, c) = p (s, d) ∧ arc (s, c) (s, d) then μ c * μ d else 0

noncomputable def layerNonArcSameMass
    (arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop)
    (μ : γ → ℝ) (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) : ℝ := by
  classical
  exact ∑ c : γ, ∑ d : γ,
    if p (s, c) = p (s, d) ∧ ¬ arc (s, c) (s, d) then μ c * μ d else 0

noncomputable def layerNonArcMass (arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop)
    (μ : γ → ℝ) (s : Fin (k - 1)) : ℝ := by
  classical
  exact ∑ c : γ, ∑ d : γ,
    if ¬ arc (s, c) (s, d) then μ c * μ d else 0

lemma sum_layerPartWeight_sq (μ : γ → ℝ) (p : Fin (k - 1) × γ → Fin q)
    (s : Fin (k - 1)) :
    (∑ a : Fin q, (layerPartWeight μ p s a) ^ 2)
      = ∑ c : γ, ∑ d : γ,
          if p (s, c) = p (s, d) then μ c * μ d else 0 := by
  classical
  unfold layerPartWeight
  change (∑ a : Fin q, (partWeight μ (fun c : γ => p (s, c)) a) ^ 2)
      = ∑ c : γ, ∑ d : γ,
          if p (s, c) = p (s, d) then μ c * μ d else 0
  exact (sum_samePart_eq_sum_partWeight_sq (V := γ) μ
    (fun c : γ => p (s, c))).symm

lemma layer_sq_eq_arc_add_nonarc
    (arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop)
    (μ : γ → ℝ) (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) :
    (∑ a : Fin q, (layerPartWeight μ p s a) ^ 2)
      = layerArcSameMass arc μ p s + layerNonArcSameMass arc μ p s := by
  classical
  rw [sum_layerPartWeight_sq]
  unfold layerArcSameMass layerNonArcSameMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hp : p (s, c) = p (s, d)
  · by_cases ha : arc (s, c) (s, d) <;> simp [hp, ha]
  · simp [hp]

lemma layerNonArcSameMass_le_layerNonArcMass
    (arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop)
    (μ : γ → ℝ) (hμnonneg : ∀ c, 0 ≤ μ c)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) :
    layerNonArcSameMass arc μ p s ≤ layerNonArcMass arc μ s := by
  classical
  unfold layerNonArcSameMass layerNonArcMass
  apply Finset.sum_le_sum
  intro c _
  apply Finset.sum_le_sum
  intro d _
  by_cases hp : p (s, c) = p (s, d)
  · by_cases ha : arc (s, c) (s, d)
    · simp [hp, ha]
    · simp [hp, ha]
  · by_cases ha : arc (s, c) (s, d)
    · simp [hp, ha]
    · simp [hp, ha, mul_nonneg (hμnonneg c) (hμnonneg d)]

lemma partInternalMass_eq_sum_layers
    (arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop)
    (ν : Fin (k - 1) × γ → ℝ) (p : Fin (k - 1) × γ → Fin q) :
    partInternalMass arc ν p
      = ∑ s : Fin (k - 1), ∑ t : Fin (k - 1), ∑ c : γ, ∑ d : γ,
          if p (s, c) = p (t, d) ∧ arc (s, c) (t, d)
            then ν (s, c) * ν (t, d) else 0 := by
  classical
  unfold partInternalMass
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp [and_comm]

lemma sum_layerArcSameMass_le_partInternalMass {hk2 : 2 ≤ k} (hk : 0 < k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) :
    (∑ s : Fin (k - 1), layerArcSameMass (AuxArc hk R) μ p s)
      ≤ (((k - 1 : ℕ) : ℝ) ^ 2) *
          partInternalMass (AuxArc hk R)
            (layerMeasure μ (uniformLayerWeight k)) p := by
  classical
  let mR : ℝ := ((k - 1 : ℕ) : ℝ)
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hmpos : 0 < mR := by
    dsimp [mR]
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : mR ≠ 0 := ne_of_gt hmpos
  have hνnonneg : ∀ x, 0 ≤ ν x :=
    layerMeasure_nonneg (k := k) hμ.1 (uniformLayerWeight_isProbability hk2).1
  let f : Fin (k - 1) → Fin (k - 1) → γ → γ → ℝ := fun s t c d =>
    if p (s, c) = p (t, d) ∧ AuxArc hk R (s, c) (t, d)
      then ν (s, c) * ν (t, d) else 0
  have hfnonneg : ∀ s t c d, 0 ≤ f s t c d := by
    intro s t c d
    by_cases h : p (s, c) = p (t, d) ∧ AuxArc hk R (s, c) (t, d)
    · simp [f, h, mul_nonneg (hνnonneg (s, c)) (hνnonneg (t, d))]
    · simp [f, h]
  have harc_s : ∀ s : Fin (k - 1),
      layerArcSameMass (AuxArc hk R) μ p s
        = (mR ^ 2) * ∑ c : γ, ∑ d : γ, f s s c d := by
    intro s
    unfold layerArcSameMass
    calc
      (∑ c : γ, ∑ d : γ,
          if p (s, c) = p (s, d) ∧ AuxArc hk R (s, c) (s, d)
            then μ c * μ d else 0)
          = ∑ c : γ, ∑ d : γ,
              (mR ^ 2) * f s s c d := by
            apply Finset.sum_congr rfl
            intro c _
            apply Finset.sum_congr rfl
            intro d _
            by_cases h : p (s, c) = p (s, d) ∧ AuxArc hk R (s, c) (s, d)
            · have hνc : μ c = mR * ν (s, c) := by
                dsimp [ν, layerMeasure, uniformLayerWeight, mR]
                field_simp [hmne]
                rw [mul_div_cancel_right₀ _ hmne]
              have hνd : μ d = mR * ν (s, d) := by
                dsimp [ν, layerMeasure, uniformLayerWeight, mR]
                field_simp [hmne]
                rw [mul_div_cancel_right₀ _ hmne]
              simp [f, h, hνc, hνd]
              ring
            · simp [f, h]
      _ = (mR ^ 2) * ∑ c : γ, ∑ d : γ, f s s c d := by
            simp_rw [Finset.mul_sum]
  have hdiag : (∑ s : Fin (k - 1), ∑ c : γ, ∑ d : γ, f s s c d)
      ≤ ∑ s : Fin (k - 1), ∑ t : Fin (k - 1), ∑ c : γ, ∑ d : γ, f s t c d := by
    apply Finset.sum_le_sum
    intro s _
    exact Finset.single_le_sum
      (fun t _ => Finset.sum_nonneg (fun c _ => Finset.sum_nonneg
        (fun d _ => hfnonneg s t c d)))
      (Finset.mem_univ s)
  have hdecomp := partInternalMass_eq_sum_layers (k := k)
    (AuxArc hk R) ν p
  have hsum : (∑ s : Fin (k - 1),
      layerArcSameMass (AuxArc hk R) μ p s)
        = ∑ s : Fin (k - 1), (mR ^ 2) *
            ∑ c : γ, ∑ d : γ, f s s c d := by
    apply Finset.sum_congr rfl
    intro s _
    exact harc_s s
  rw [hsum]
  calc
    (∑ s : Fin (k - 1), (mR ^ 2) *
        ∑ c : γ, ∑ d : γ, f s s c d)
        = (mR ^ 2) * ∑ s : Fin (k - 1), ∑ c : γ, ∑ d : γ, f s s c d := by
          rw [Finset.mul_sum]
    _ ≤ (mR ^ 2) * partInternalMass (AuxArc hk R) ν p := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hdecomp]
          exact hdiag

theorem sum_layerPartWeight_sq_le {hk2 : 2 ≤ k} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) :
    (∑ s : Fin (k - 1), ∑ a : Fin q, (layerPartWeight μ p s a) ^ 2)
      ≤ layerD0 hk μ R
        + (((k - 1 : ℕ) : ℝ) ^ 2) *
            partInternalMass (AuxArc hk R)
              (layerMeasure μ (uniformLayerWeight k)) p := by
  classical
  have hdec : (∑ s : Fin (k - 1), ∑ a : Fin q, (layerPartWeight μ p s a) ^ 2)
      = (∑ s : Fin (k - 1), layerArcSameMass (AuxArc hk R) μ p s)
        + ∑ s : Fin (k - 1), layerNonArcSameMass (AuxArc hk R) μ p s := by
    calc
      (∑ s : Fin (k - 1), ∑ a : Fin q, (layerPartWeight μ p s a) ^ 2)
          = ∑ s : Fin (k - 1),
              (layerArcSameMass (AuxArc hk R) μ p s
                + layerNonArcSameMass (AuxArc hk R) μ p s) := by
            apply Finset.sum_congr rfl
            intro s _
            exact layer_sq_eq_arc_add_nonarc (AuxArc hk R) μ p s
      _ = (∑ s : Fin (k - 1), layerArcSameMass (AuxArc hk R) μ p s)
            + ∑ s : Fin (k - 1), layerNonArcSameMass (AuxArc hk R) μ p s := by
            rw [Finset.sum_add_distrib]
  have harc := sum_layerArcSameMass_le_partInternalMass (k := k) (q := q)
    (hk2 := hk2) hk hμ R p
  have hnonarc : (∑ s : Fin (k - 1), layerNonArcSameMass (AuxArc hk R) μ p s)
      ≤ layerD0 hk μ R := by
    calc
      (∑ s : Fin (k - 1), layerNonArcSameMass (AuxArc hk R) μ p s)
          ≤ ∑ s : Fin (k - 1), layerNonArcMass (AuxArc hk R) μ s := by
            apply Finset.sum_le_sum
            intro s _
            exact layerNonArcSameMass_le_layerNonArcMass (AuxArc hk R) μ hμ.1 p s
      _ = layerD0 hk μ R := by
            rw [layerD0_eq_sum_nonArc hk hμ R]
            rfl
  rw [hdec]
  linarith

lemma sum_layerPartWeight_eq_one {μ : γ → ℝ} (hμ : IsProbability μ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) :
    (∑ a : Fin q, layerPartWeight μ p s a) = 1 := by
  classical
  change (∑ a : Fin q, partWeight μ (fun c : γ => p (s, c)) a) = 1
  rw [sum_partWeight_eq_sum]
  exact hμ.2

lemma layerPartWeight_sq_ge {μ : γ → ℝ} (hμ : IsProbability μ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (hq : 0 < q) :
    (q : ℝ)⁻¹ ≤ ∑ a : Fin q, (layerPartWeight μ p s a) ^ 2 := by
  classical
  have hcs := sum_partWeight_sq_ge (V := γ) (κ := Fin q) μ (fun c : γ => p (s, c))
    (by simpa using Nat.succ_le_of_lt hq)
  have hsum : (∑ c : γ, μ c) = 1 := hμ.2
  change (q : ℝ)⁻¹ ≤ ∑ a : Fin q, (layerPartWeight μ p s a) ^ 2
  have hcs' : (q : ℝ)⁻¹ ≤ ∑ a : Fin q, (partWeight μ (fun c : γ => p (s, c)) a) ^ 2 := by
    simpa [Fintype.card_fin, hsum] using hcs
  exact hcs'

set_option maxHeartbeats 4000000 in
theorem layerPartWeight_sq_le_inv_four [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k q - C * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R))
    (p : Fin (k - 1) × γ → Fin q)
    (hI : partInternalMass (AuxArc (by omega : 0 < k) R)
      (layerMeasure μ (uniformLayerWeight k)) p
        ≤ (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2)) :
    ∀ s : Fin (k - 1),
      (∑ a : Fin q, (layerPartWeight μ p s a) ^ 2)
        ≤ (q : ℝ)⁻¹ + 8 * C * ((q : ℝ) ^ 4)⁻¹ := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  let mR : ℝ := ((k - 1 : ℕ) : ℝ)
  let h : ℝ := (q : ℝ)⁻¹
  let δ0 : ℝ := (4 * C * ((q : ℝ) ^ 4)⁻¹) / (mR ^ 2)
  have hmpos : 0 < mR := by
    dsimp [mR]
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : mR ≠ 0 := ne_of_gt hmpos
  have hI' : partInternalMass (AuxArc hk0 R)
      (layerMeasure μ (uniformLayerWeight k)) p ≤ δ0 := by
    simpa [δ0, mR] using hI
  have hsum := totalDelta_add_tau_add_omega_le_inv_four hμ hk hq hqQ hM0 hM1
    hMle hhM hMbound hloop hTfree ht hqbig hd
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have htle : totalDelta μ R h ≤ 2 * C * ((q : ℝ) ^ 4)⁻¹ := by
    dsimp [h]
    linarith
  have hlayerT : layerT hk0 μ R h = totalDelta μ R h :=
    layerT_eq_totalDelta hk0 μ R h
  have hA0le : layerA0 hk0 μ R h ≤ 2 * layerT hk0 μ R h :=
    layerA0_le_two_mul_layerT hk0 hk2 hq hμ R hloop hTfree rfl
  have hA0leu : layerA0 hk0 μ R h ≤ 4 * C * ((q : ℝ) ^ 4)⁻¹ := by
    rw [hlayerT] at hA0le
    linarith
  have hm2δ : mR ^ 2 * δ0 = 4 * C * ((q : ℝ) ^ 4)⁻¹ := by
    dsimp [δ0]
    field_simp [hmne]
  have hD0 : layerD0 hk0 μ R = layerA0 hk0 μ R h + mR * h := by
    dsimp [layerA0, h, mR]
    ring
  have htotal : (∑ s : Fin (k - 1), ∑ a : Fin q, (layerPartWeight μ p s a) ^ 2)
      ≤ mR * h + 8 * C * ((q : ℝ) ^ 4)⁻¹ := by
    have hb := sum_layerPartWeight_sq_le (hk2 := hk2) hk0 hμ R p
    have hmulI : mR ^ 2 * partInternalMass (AuxArc hk0 R)
        (layerMeasure μ (uniformLayerWeight k)) p
          ≤ mR ^ 2 * δ0 := by
      apply mul_le_mul_of_nonneg_left hI'
      positivity
    rw [hD0] at hb
    nlinarith [hb, hmulI, hm2δ, hA0leu]
  intro s
  let F : Fin (k - 1) → ℝ := fun t =>
    ∑ a : Fin q, (layerPartWeight μ p t a) ^ 2
  have hFge : ∀ t : Fin (k - 1), h ≤ F t := by
    intro t
    dsimp [F, h]
    exact layerPartWeight_sq_ge hμ p t hq
  have hFsum : (∑ t : Fin (k - 1), F t) ≤ mR * h + 8 * C * ((q : ℝ) ^ 4)⁻¹ := htotal
  have hdcomp : (∑ t : Fin (k - 1), F t) = F s +
      ∑ t ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, F t := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have herase : (mR - 1) * h ≤
      ∑ t ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, F t := by
    calc
      (mR - 1) * h = ∑ t ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, h := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcard : ((k - 1 - 1 : ℕ) : ℝ) = mR - 1 := by
          dsimp [mR]
          have hk1 : 1 ≤ k - 1 := by omega
          rw [Nat.cast_sub hk1]
          norm_num
        rw [hcard]
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin (k - 1))).erase s, F t :=
        Finset.sum_le_sum (fun t _ => hFge t)
  have hs : F s ≤ h + 8 * C * ((q : ℝ) ^ 4)⁻¹ := by
    nlinarith [hFsum, hdcomp, herase]
  simpa [F] using hs

lemma sum_layerPartWeight_deviation_sq {μ : γ → ℝ} (hμ : IsProbability μ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (hq : 0 < q) :
    (∑ a : Fin q, (layerPartWeight μ p s a - (q : ℝ)⁻¹) ^ 2)
      = (∑ a : Fin q, (layerPartWeight μ p s a) ^ 2) - (q : ℝ)⁻¹ := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hsum := sum_layerPartWeight_eq_one hμ p s
  have hmul : (∑ a : Fin q, (2 * (q : ℝ)⁻¹ * layerPartWeight μ p s a))
      = 2 * (q : ℝ)⁻¹ := by
    rw [← Finset.mul_sum, hsum]
    ring
  have hconst : (∑ a : Fin q, ((q : ℝ)⁻¹) ^ 2) = (q : ℝ)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hqne]
  calc
    (∑ a : Fin q, (layerPartWeight μ p s a - (q : ℝ)⁻¹) ^ 2)
        = ∑ a : Fin q,
            (layerPartWeight μ p s a ^ 2
              - 2 * (q : ℝ)⁻¹ * layerPartWeight μ p s a
              + ((q : ℝ)⁻¹) ^ 2) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = (∑ a : Fin q, (layerPartWeight μ p s a) ^ 2)
          - ∑ a : Fin q, (2 * (q : ℝ)⁻¹ * layerPartWeight μ p s a)
          + ∑ a : Fin q, ((q : ℝ)⁻¹) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ a : Fin q, (layerPartWeight μ p s a) ^ 2) - (q : ℝ)⁻¹ := by
          rw [hmul, hconst]
          ring

lemma layerPartWeight_deviation_sq_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (hq : 0 < q) {E : ℝ}
    (hW : (∑ a : Fin q, (layerPartWeight μ p s a) ^ 2) ≤ (q : ℝ)⁻¹ + E) :
    (∑ a : Fin q, (layerPartWeight μ p s a - (q : ℝ)⁻¹) ^ 2) ≤ E := by
  rw [sum_layerPartWeight_deviation_sq hμ p s hq]
  linarith

lemma layerPartWeight_abs_sub_le_of_deviation_le {μ : γ → ℝ}
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (a : Fin q) {E : ℝ}
    (hE : (∑ b : Fin q, (layerPartWeight μ p s b - (q : ℝ)⁻¹) ^ 2) ≤ E) :
    |layerPartWeight μ p s a - (q : ℝ)⁻¹| ≤ Real.sqrt E := by
  classical
  have hsingle : (layerPartWeight μ p s a - (q : ℝ)⁻¹) ^ 2
      ≤ ∑ b : Fin q, (layerPartWeight μ p s b - (q : ℝ)⁻¹) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (layerPartWeight μ p s b - (q : ℝ)⁻¹))
      (Finset.mem_univ a)
  have hle : (layerPartWeight μ p s a - (q : ℝ)⁻¹) ^ 2 ≤ E := hsingle.trans hE
  have hsqrt := Real.sqrt_le_sqrt hle
  simpa [Real.sqrt_sq_eq_abs] using hsqrt

theorem layerPartWeight_abs_sub_le_inv_four [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k q - C * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R))
    (p : Fin (k - 1) × γ → Fin q)
    (hI : partInternalMass (AuxArc (by omega : 0 < k) R)
      (layerMeasure μ (uniformLayerWeight k)) p
        ≤ (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2)) :
    ∀ s : Fin (k - 1), ∀ a : Fin q,
      |layerPartWeight μ p s a - (q : ℝ)⁻¹|
        ≤ Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹) := by
  classical
  intro s a
  have hW := layerPartWeight_sq_le_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd p hI s
  have hdev := layerPartWeight_deviation_sq_le hμ p s hq hW
  exact layerPartWeight_abs_sub_le_of_deviation_le p s a hdev

theorem aux_partition_with_layerWeight_bounds [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k q - C * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R)) :
    ∃ p : Fin (k - 1) × γ → Fin q,
      let δ0 : ℝ := (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2)
      let t0 : ℝ := 2 * Real.sqrt δ0
      partInternalMass (AuxArc (by omega : 0 < k) R)
          (layerMeasure μ (uniformLayerWeight k)) p ≤ δ0 ∧
      missingCrossMass (AuxArc (by omega : 0 < k) R)
          (layerMeasure μ (uniformLayerWeight k)) p ≤ 2 * δ0 ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ bidirNbr (AuxArc (by omega : 0 < k) R) p Finset.univ v a,
          layerMeasure μ (uniformLayerWeight k) x) < t0) ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ outPartNbr (AuxArc (by omega : 0 < k) R) p Finset.univ v a,
          layerMeasure μ (uniformLayerWeight k) x) < t0) ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ inPartNbr (AuxArc (by omega : 0 < k) R) p Finset.univ v a,
          layerMeasure μ (uniformLayerWeight k) x) < t0) ∧
      (∀ s : Fin (k - 1), ∀ a : Fin q,
        |layerPartWeight μ p s a - (q : ℝ)⁻¹|
          ≤ Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)) := by
  classical
  obtain ⟨p, hI, hmiss, hbi, hout, hin⟩ :=
    aux_partition_small_partNbr_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
      hMbound hloop hTfree ht hqbig hC hd
  refine ⟨p, hI, hmiss, hbi, hout, hin, ?_⟩
  exact layerPartWeight_abs_sub_le_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd p hI

noncomputable def layerOutNbrMass {hk : 0 < k} (μ : γ → ℝ) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) (a : Fin q) : ℝ := by
  classical
  exact ∑ d : γ,
    if p (s, d) = a ∧ AuxArc hk R (s, c) (s, d) then μ d else 0

noncomputable def layerOutNbrSet {hk : 0 < k} (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) (a : Fin q) : Finset (Fin (k - 1) × γ) := by
  classical
  exact (Finset.univ.filter
    (fun d : γ => p (s, d) = a ∧ AuxArc hk R (s, c) (s, d))).image (fun d : γ => (s, d))

lemma sum_layerOutNbrSet_eq {hk : 0 < k} {μ : γ → ℝ} (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) (a : Fin q) :
    (∑ x ∈ layerOutNbrSet (hk := hk) R p s c a,
      layerMeasure μ (uniformLayerWeight k) x)
      = ((k - 1 : ℕ) : ℝ)⁻¹ * layerOutNbrMass (hk := hk) μ R p s c a := by
  classical
  unfold layerOutNbrSet
  rw [Finset.sum_image]
  · rw [layerOutNbrMass, Finset.mul_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : p (s, d) = a ∧ AuxArc hk R (s, c) (s, d)
    · simp [h, layerMeasure, uniformLayerWeight, mul_assoc]
    · simp [h]
  · intro x _ y _ hxy
    simpa using congrArg Prod.snd hxy

set_option maxHeartbeats 4000000 in
lemma exists_small_layerOutNbrMass {hk : 0 < k} (hk2 : 2 ≤ k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ} (hq : 0 < q)
    (p : Fin (k - 1) × γ → Fin q)
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass (AuxArc hk R)
      (layerMeasure μ (uniformLayerWeight k)) p < t ^ 2)
    (s : Fin (k - 1)) (c : γ) :
    ∃ a : Fin q,
      layerOutNbrMass (hk := hk) μ R p s c a
        < ((k - 1 : ℕ) : ℝ) * t := by
  classical
  by_contra hno
  push_neg at hno
  have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hmpos
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  let U : Fin q → Finset (Fin (k - 1) × γ) := layerOutNbrSet (hk := hk) R p s c
  have hν : ∀ x, 0 ≤ ν x :=
    layerMeasure_nonneg (k := k) hμ.1 (uniformLayerWeight_isProbability hk2).1
  have hUS : ∀ a, U a ⊆ Finset.univ := by intro a; exact Finset.subset_univ _
  have hUsub : ∀ a, U a ⊆ partCell p a := by
    intro a x hx
    simp [U, layerOutNbrSet] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rcases hx with ⟨d, hd, rfl⟩
    exact hd.1
  have hUout : ∀ a, ∀ x ∈ U a, AuxArc hk R (s, c) x := by
    intro a x hx
    simp [U, layerOutNbrSet] at hx
    rcases hx with ⟨d, hd, rfl⟩
    exact hd.2
  have hbt : ∀ a : Fin q, t ≤ ∑ x ∈ U a, ν x := by
    intro a
    have h := hno a
    rw [sum_layerOutNbrSet_eq (hk := hk) R p s c a]
    have hmul : t ≤ ((k - 1 : ℕ) : ℝ)⁻¹ *
        (((k - 1 : ℕ) : ℝ) * t) := by
      rw [← mul_assoc, inv_mul_cancel₀ hmne, one_mul]
    exact hmul.trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hmpos.le))
  have hB : (∑ a : Fin q, ∑ b : Fin q,
      if a ≠ b then selectionBadMass (AuxArc hk R) ν U a b else 0) < t ^ 2 := by
    exact (selectionBadMass_sum_le_missingCrossMass (AuxArc hk R) ν hν p U hUsub).trans_lt hmiss
  have hTuniv := (auxTFreeOn_univ_iff (k := k) (R := R) (r := q + 1)).2 hT
  have hloopuniv : ∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ¬ AuxArc hk R x x := by
    intro x _; exact hloop x
  exact not_all_large_outSet_q hq (AuxArc hk R) ν hν Finset.univ p (s, c)
    (Finset.mem_univ _) hloopuniv hTuniv U hUS hUsub hUout ht hbt hB

lemma sum_layerOutNbrMass_eq_layerOut {hk : 0 < k} {μ : γ → ℝ}
    (R : PairRelations k γ) (p : Fin (k - 1) × γ → Fin q)
    (s : Fin (k - 1)) (c : γ) :
    (∑ a : Fin q, layerOutNbrMass (hk := hk) μ R p s c a)
      = layerOut hk μ R s c := by
  classical
  unfold layerOutNbrMass layerOut
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : AuxArc hk R (s, c) (s, d)
  · simp [h]
  · simp [h]

lemma layerOutNbrMass_le_layerPartWeight {hk : 0 < k} {μ : γ → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) (a : Fin q) :
    layerOutNbrMass (hk := hk) μ R p s c a ≤ layerPartWeight μ p s a := by
  classical
  unfold layerOutNbrMass layerPartWeight
  apply Finset.sum_le_sum
  intro d _
  by_cases hp : p (s, d) = a
  · by_cases ha : AuxArc hk R (s, c) (s, d) <;> simp [hp, ha, hμ d]
  · simp [hp]

lemma layerGOut_eq_sum_sub {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) :
    layerGOut hk μ R s c
      = ∑ a : Fin q,
          (layerPartWeight μ p s a
            - layerOutNbrMass (hk := hk) μ R p s c a) := by
  classical
  have hW := sum_layerPartWeight_eq_one hμ p s
  have hN := sum_layerOutNbrMass_eq_layerOut (hk := hk) (μ := μ) R p s c
  unfold layerGOut
  rw [← hW, ← hN, Finset.sum_sub_distrib]

theorem layerGOut_ge_of_small_layerOutNbrMass {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ} (hq : 0 < q)
    (p : Fin (k - 1) × γ → Fin q)
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (q + 1))
    {t ε : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass (AuxArc hk R)
      (layerMeasure μ (uniformLayerWeight k)) p < t ^ 2)
    (s : Fin (k - 1)) (c : γ)
    (hWlow : ∀ a : Fin q, (q : ℝ)⁻¹ - ε ≤ layerPartWeight μ p s a) :
    (q : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t ≤ layerGOut hk μ R s c := by
  classical
  obtain ⟨a, ha⟩ := exists_small_layerOutNbrMass hk2 hμ R hq p hloop hT
    ht hmiss s c
  have hdiag : 0 ≤ ∑ b : Fin q, (layerPartWeight μ p s b
      - layerOutNbrMass (hk := hk) μ R p s c b) := by
    apply Finset.sum_nonneg
    intro b _
    exact sub_nonneg.mpr (layerOutNbrMass_le_layerPartWeight hμ.1 R p s c b)
  have ha_mem : a ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ a
  have hle_sum : layerPartWeight μ p s a
      - layerOutNbrMass (hk := hk) μ R p s c a
      ≤ ∑ b : Fin q, (layerPartWeight μ p s b
        - layerOutNbrMass (hk := hk) μ R p s c b) := by
    refine Finset.single_le_sum (s := Finset.univ)
      (f := fun b : Fin q => layerPartWeight μ p s b
        - layerOutNbrMass (hk := hk) μ R p s c b) ?_ ha_mem
    intro b _
    exact sub_nonneg.mpr (layerOutNbrMass_le_layerPartWeight hμ.1 R p s c b)
  rw [layerGOut_eq_sum_sub hμ R p s c]
  nlinarith [hle_sum, hWlow a, ha]

noncomputable def layerInNbrMass {hk : 0 < k} (μ : γ → ℝ) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) (a : Fin q) : ℝ := by
  classical
  exact ∑ d : γ,
    if p (s, d) = a ∧ AuxArc hk R (s, d) (s, c) then μ d else 0

noncomputable def layerInNbrSet {hk : 0 < k} (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) (a : Fin q) : Finset (Fin (k - 1) × γ) := by
  classical
  exact (Finset.univ.filter
    (fun d : γ => p (s, d) = a ∧ AuxArc hk R (s, d) (s, c))).image (fun d : γ => (s, d))

lemma sum_layerInNbrSet_eq {hk : 0 < k} {μ : γ → ℝ} (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) (a : Fin q) :
    (∑ x ∈ layerInNbrSet (hk := hk) R p s c a,
      layerMeasure μ (uniformLayerWeight k) x)
      = ((k - 1 : ℕ) : ℝ)⁻¹ * layerInNbrMass (hk := hk) μ R p s c a := by
  classical
  unfold layerInNbrSet
  rw [Finset.sum_image]
  · rw [layerInNbrMass, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : p (s, d) = a ∧ AuxArc hk R (s, d) (s, c)
    · simp [h, layerMeasure, uniformLayerWeight, mul_assoc]
    · simp [h]
  · intro x _ y _ hxy
    simpa using congrArg Prod.snd hxy

set_option maxHeartbeats 4000000 in
lemma exists_small_layerInNbrMass {hk : 0 < k} (hk2 : 2 ≤ k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ} (hq : 0 < q)
    (p : Fin (k - 1) × γ → Fin q)
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass (AuxArc hk R)
      (layerMeasure μ (uniformLayerWeight k)) p < t ^ 2)
    (s : Fin (k - 1)) (c : γ) :
    ∃ a : Fin q,
      layerInNbrMass (hk := hk) μ R p s c a
        < ((k - 1 : ℕ) : ℝ) * t := by
  classical
  by_contra hno
  push_neg at hno
  have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hmpos
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  let U : Fin q → Finset (Fin (k - 1) × γ) := layerInNbrSet (hk := hk) R p s c
  have hν : ∀ x, 0 ≤ ν x :=
    layerMeasure_nonneg (k := k) hμ.1 (uniformLayerWeight_isProbability hk2).1
  have hUS : ∀ a, U a ⊆ Finset.univ := by intro a; exact Finset.subset_univ _
  have hUsub : ∀ a, U a ⊆ partCell p a := by
    intro a x hx
    simp [U, layerInNbrSet] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rcases hx with ⟨d, hd, rfl⟩
    exact hd.1
  have hUin : ∀ a, ∀ x ∈ U a, AuxArc hk R x (s, c) := by
    intro a x hx
    simp [U, layerInNbrSet] at hx
    rcases hx with ⟨d, hd, rfl⟩
    exact hd.2
  have hbt : ∀ a : Fin q, t ≤ ∑ x ∈ U a, ν x := by
    intro a
    have h := hno a
    rw [sum_layerInNbrSet_eq (hk := hk) R p s c a]
    have hmul : t ≤ ((k - 1 : ℕ) : ℝ)⁻¹ *
        (((k - 1 : ℕ) : ℝ) * t) := by
      rw [← mul_assoc, inv_mul_cancel₀ hmne, one_mul]
    exact hmul.trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hmpos.le))
  have hB : (∑ a : Fin q, ∑ b : Fin q,
      if a ≠ b then selectionBadMass (AuxArc hk R) ν U a b else 0) < t ^ 2 := by
    exact (selectionBadMass_sum_le_missingCrossMass (AuxArc hk R) ν hν p U hUsub).trans_lt hmiss
  have hTuniv := (auxTFreeOn_univ_iff (k := k) (R := R) (r := q + 1)).2 hT
  have hloopuniv : ∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ¬ AuxArc hk R x x := by
    intro x _; exact hloop x
  exact not_all_large_inSet (AuxArc hk R) ν hν Finset.univ p (s, c)
    (Finset.mem_univ _) hloopuniv hTuniv U hUS hUsub hUin ht hbt hB

lemma sum_layerInNbrMass_eq_layerIn {hk : 0 < k} {μ : γ → ℝ}
    (R : PairRelations k γ) (p : Fin (k - 1) × γ → Fin q)
    (s : Fin (k - 1)) (c : γ) :
    (∑ a : Fin q, layerInNbrMass (hk := hk) μ R p s c a)
      = layerIn hk μ R s c := by
  classical
  unfold layerInNbrMass layerIn
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : AuxArc hk R (s, d) (s, c)
  · simp [h]
  · simp [h]

lemma layerInNbrMass_le_layerPartWeight {hk : 0 < k} {μ : γ → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) (a : Fin q) :
    layerInNbrMass (hk := hk) μ R p s c a ≤ layerPartWeight μ p s a := by
  classical
  unfold layerInNbrMass layerPartWeight
  apply Finset.sum_le_sum
  intro d _
  by_cases hp : p (s, d) = a
  · by_cases ha : AuxArc hk R (s, d) (s, c) <;> simp [hp, ha, hμ d]
  · simp [hp]

lemma layerGIn_eq_sum_sub {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q) (s : Fin (k - 1)) (c : γ) :
    layerGIn hk μ R s c
      = ∑ a : Fin q,
          (layerPartWeight μ p s a
            - layerInNbrMass (hk := hk) μ R p s c a) := by
  classical
  have hW := sum_layerPartWeight_eq_one hμ p s
  have hN := sum_layerInNbrMass_eq_layerIn (hk := hk) (μ := μ) R p s c
  unfold layerGIn
  rw [← hW, ← hN, Finset.sum_sub_distrib]

theorem layerGIn_ge_of_small_layerInNbrMass {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ} (hq : 0 < q)
    (p : Fin (k - 1) × γ → Fin q)
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (q + 1))
    {t ε : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass (AuxArc hk R)
      (layerMeasure μ (uniformLayerWeight k)) p < t ^ 2)
    (s : Fin (k - 1)) (c : γ)
    (hWlow : ∀ a : Fin q, (q : ℝ)⁻¹ - ε ≤ layerPartWeight μ p s a) :
    (q : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t ≤ layerGIn hk μ R s c := by
  classical
  obtain ⟨a, ha⟩ := exists_small_layerInNbrMass hk2 hμ R hq p hloop hT
    ht hmiss s c
  have hle_sum : layerPartWeight μ p s a
      - layerInNbrMass (hk := hk) μ R p s c a
      ≤ ∑ b : Fin q, (layerPartWeight μ p s b
        - layerInNbrMass (hk := hk) μ R p s c b) := by
    refine Finset.single_le_sum (s := Finset.univ)
      (f := fun b : Fin q => layerPartWeight μ p s b
        - layerInNbrMass (hk := hk) μ R p s c b) ?_ (Finset.mem_univ a)
    intro b _
    exact sub_nonneg.mpr (layerInNbrMass_le_layerPartWeight hμ.1 R p s c b)
  rw [layerGIn_eq_sum_sub hμ R p s c]
  nlinarith [hle_sum, hWlow a, ha]

set_option maxHeartbeats 4000000 in
theorem layerGOut_GIn_ge_inv_four [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k q - C * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R))
    (p : Fin (k - 1) × γ → Fin q)
    (hI : partInternalMass (AuxArc (by omega : 0 < k) R)
      (layerMeasure μ (uniformLayerWeight k)) p
        ≤ (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))
    (hmiss : missingCrossMass (AuxArc (by omega : 0 < k) R)
      (layerMeasure μ (uniformLayerWeight k)) p
        ≤ 2 * ((4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))) :
    let ε : ℝ := Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)
    let t0 : ℝ := 2 * Real.sqrt
      ((4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))
    ∀ s : Fin (k - 1), ∀ c : γ,
      (q : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t0 ≤ layerGOut (by omega : 0 < k) μ R s c ∧
      (q : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t0 ≤ layerGIn (by omega : 0 < k) μ R s c := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  let δ0 : ℝ := (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2)
  let ε : ℝ := Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)
  let t0 : ℝ := 2 * Real.sqrt δ0
  have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k - 1)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    positivity
  have ht0pos : 0 < t0 := by
    dsimp [t0]
    positivity
  have hWabs := layerPartWeight_abs_sub_le_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd p hI
  have hWlow : ∀ s : Fin (k - 1), ∀ a : Fin q,
      (q : ℝ)⁻¹ - ε ≤ layerPartWeight μ p s a := by
    intro s a
    have habs : |layerPartWeight μ p s a - (q : ℝ)⁻¹| ≤ ε := by
      simpa [ε] using hWabs s a
    have hle := (abs_le.mp habs).1
    linarith
  have hmisssq : missingCrossMass (AuxArc hk0 R)
      (layerMeasure μ (uniformLayerWeight k)) p < t0 ^ 2 := by
    have hs := Real.sq_sqrt (le_of_lt hδ0pos)
    dsimp [t0]
    nlinarith [hmiss, hs, hδ0pos]
  dsimp only
  intro s c
  constructor
  · exact layerGOut_ge_of_small_layerOutNbrMass hk2 hμ R hq p hloop hTfree
      ht0pos hmisssq s c (hWlow s)
  · exact layerGIn_ge_of_small_layerInNbrMass hk2 hμ R hq p hloop hTfree
      ht0pos hmisssq s c (hWlow s)

lemma partWeight_layerMeasure_uniform (μ : γ → ℝ)
    (p : Fin (k - 1) × γ → Fin q) (a : Fin q) :
    partWeight (layerMeasure μ (uniformLayerWeight k)) p a
      = ((k - 1 : ℕ) : ℝ)⁻¹ *
          ∑ s : Fin (k - 1), layerPartWeight μ p s a := by
  classical
  unfold partWeight layerPartWeight
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : p (s, c) = a
  · simp [h, layerMeasure, uniformLayerWeight, mul_assoc]
  · simp [h]

lemma sum_outPartNbr_mass_eq_weightedOutDeg {arc : V → V → Prop} (ν : V → ℝ)
    (S : Finset V) (part : V → Fin q) (v : V) :
    (∑ a : Fin q, ∑ x ∈ outPartNbr arc part S v a, ν x)
      = ∑ x ∈ S, if arc v x then ν x else 0 := by
  classical
  calc
    (∑ a : Fin q, ∑ x ∈ outPartNbr arc part S v a, ν x)
        = ∑ a : Fin q, ∑ x ∈ S,
            if part x = a ∧ arc v x then ν x else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          unfold outPartNbr
          rw [Finset.sum_filter]
    _ = ∑ x ∈ S, ∑ a : Fin q,
            if part x = a ∧ arc v x then ν x else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, if arc v x then ν x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases ha : arc v x
          · have hsingle : (∑ a : Fin q,
                (if part x = a ∧ True then ν x else 0)) = ν x := by
              rw [Fintype.sum_eq_single (part x)]
              · simp
              · intro b hb
                have hpb : part x ≠ b := fun hh => hb hh.symm
                simp [hpb]
            simpa [ha] using hsingle
          · simp [ha]

lemma outPartNbr_mass_le_partWeight {V : Type*} [Fintype V] [DecidableEq V]
    {arc : V → V → Prop} {ν : V → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (p : V → Fin q) (S : Finset V) (v : V) (a : Fin q) :
    (∑ x ∈ outPartNbr arc p S v a, ν x) ≤ partWeight ν p a := by
  classical
  unfold outPartNbr partWeight
  rw [Finset.sum_filter]
  calc
    (∑ x ∈ S, if p x = a ∧ arc v x then ν x else 0)
        ≤ ∑ x : V, if p x = a ∧ arc v x then ν x else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro x _ _
          by_cases h : p x = a ∧ arc v x <;> simp [h, hν x]
    _ ≤ ∑ x : V, if p x = a then ν x else 0 := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hp : p x = a
          · by_cases ha : arc v x <;> simp [hp, ha, hν x]
          · simp [hp]

lemma gOut_eq_sum_sub_outPartNbr {V : Type*} [Fintype V] [DecidableEq V]
    {arc : V → V → Prop} {ν : V → ℝ}
    (hνprob : IsProbability ν) (p : V → Fin q) (v : V) :
    gOut ν arc v
      = ∑ a : Fin q,
          (partWeight ν p a
            - ∑ x ∈ outPartNbr arc p Finset.univ v a, ν x) := by
  classical
  have hpt : (∑ a : Fin q, partWeight ν p a) = 1 := by
    rw [sum_partWeight_eq_sum, hνprob.2]
  have hN := sum_outPartNbr_mass_eq_weightedOutDeg (arc := arc) ν Finset.univ p v
  have hw : wOut ν arc v = weightedOutDeg arc ν v := by
    unfold wOut weightedOutDeg
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : arc v x <;> simp [h]
  have hN' : (∑ a : Fin q,
      ∑ x ∈ outPartNbr arc p Finset.univ v a, ν x)
      = ∑ x : V, if arc v x then ν x else 0 := by
    simpa using hN
  have hwd : weightedOutDeg arc ν v = ∑ x : V, if arc v x then ν x else 0 := rfl
  unfold gOut
  rw [hw, hwd, ← hpt, ← hN', Finset.sum_sub_distrib]

theorem gOut_layerMeasure_ge_inv_four [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k q - C * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R))
    (p : Fin (k - 1) × γ → Fin q)
    (hI : partInternalMass (AuxArc (by omega : 0 < k) R)
      (layerMeasure μ (uniformLayerWeight k)) p
        ≤ (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))
    (hmiss : missingCrossMass (AuxArc (by omega : 0 < k) R)
      (layerMeasure μ (uniformLayerWeight k)) p
        ≤ 2 * ((4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))) :
    let ε : ℝ := Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)
    let t0 : ℝ := 2 * Real.sqrt
      ((4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))
    ∀ v : Fin (k - 1) × γ,
      (q : ℝ)⁻¹ - ε - t0 ≤ gOut (layerMeasure μ (uniformLayerWeight k))
        (AuxArc (by omega : 0 < k) R) v := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  let δ0 : ℝ := (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2)
  let ε : ℝ := Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)
  let t0 : ℝ := 2 * Real.sqrt δ0
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hνprob : IsProbability ν :=
    layerMeasure_isProbability hμ (uniformLayerWeight_isProbability hk2)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    positivity
  have ht0pos : 0 < t0 := by
    dsimp [t0]; positivity
  have hWabs := layerPartWeight_abs_sub_le_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd p hI
  have hWlow : ∀ s : Fin (k - 1), ∀ a : Fin q,
      (q : ℝ)⁻¹ - ε ≤ layerPartWeight μ p s a := by
    intro s a
    have habs : |layerPartWeight μ p s a - (q : ℝ)⁻¹| ≤ ε := by
      simpa [ε] using hWabs s a
    linarith [(abs_le.mp habs).1]
  have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hmpos
  have hPWlow : ∀ a : Fin q,
      (q : ℝ)⁻¹ - ε ≤ partWeight ν p a := by
    intro a
    rw [show ν = layerMeasure μ (uniformLayerWeight k) from rfl,
      partWeight_layerMeasure_uniform μ p a]
    have hsumlow : ∑ s : Fin (k - 1), ((q : ℝ)⁻¹ - ε)
        ≤ ∑ s : Fin (k - 1), layerPartWeight μ p s a :=
      Finset.sum_le_sum (fun s _ => hWlow s a)
    have hsumconst : ∑ s : Fin (k - 1), ((q : ℝ)⁻¹ - ε)
        = ((k - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ - ε) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left (hsumconst ▸ hsumlow)
      (inv_nonneg.mpr hmpos.le)
    have hid : ((k - 1 : ℕ) : ℝ)⁻¹ *
        (((k - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ - ε)) = (q : ℝ)⁻¹ - ε := by
      rw [← mul_assoc, inv_mul_cancel₀ hmne, one_mul]
    linarith
  have hmisssq : missingCrossMass (AuxArc hk0 R) ν p < t0 ^ 2 := by
    have hs := Real.sq_sqrt (le_of_lt hδ0pos)
    dsimp [t0]
    nlinarith [hmiss, hs, hδ0pos]
  have hνnonneg : ∀ x, 0 ≤ ν x := layerMeasure_nonneg hμ.1
    (uniformLayerWeight_isProbability hk2).1
  have hTuniv := (auxTFreeOn_univ_iff (k := k) (R := R) (r := q + 1)).2 hTfree
  have hloopuniv : ∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)),
      ¬ AuxArc hk0 R x x := by intro x _; exact hloop x
  dsimp only
  intro v
  obtain ⟨a, ha⟩ := exists_small_outPartNbr_of_missingCrossMass_lt (AuxArc hk0 R) ν
    hνnonneg Finset.univ p v (Finset.mem_univ v) hloopuniv hTuniv ht0pos hmisssq
  have hNle := outPartNbr_mass_le_partWeight (arc := AuxArc hk0 R) hνnonneg p
    Finset.univ v a
  have hsingle : partWeight ν p a
      - ∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v a, ν x
      ≤ ∑ b : Fin q, (partWeight ν p b
        - ∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x) := by
    refine Finset.single_le_sum (s := Finset.univ)
      (f := fun b : Fin q => partWeight ν p b
        - ∑ x ∈ outPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x) ?_
      (Finset.mem_univ a)
    intro b _
    exact sub_nonneg.mpr (outPartNbr_mass_le_partWeight hνnonneg p Finset.univ v b)
  rw [gOut_eq_sum_sub_outPartNbr hνprob p v]
  nlinarith [hsingle, hPWlow a, ha]

lemma sum_inPartNbr_mass_eq_weightedInDeg {V : Type*} [Fintype V] [DecidableEq V]
    {arc : V → V → Prop} (ν : V → ℝ) (S : Finset V) (part : V → Fin q) (v : V) :
    (∑ a : Fin q, ∑ x ∈ inPartNbr arc part S v a, ν x)
      = ∑ x ∈ S, if arc x v then ν x else 0 := by
  classical
  calc
    (∑ a : Fin q, ∑ x ∈ inPartNbr arc part S v a, ν x)
        = ∑ a : Fin q, ∑ x ∈ S,
            if part x = a ∧ arc x v then ν x else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          unfold inPartNbr
          rw [Finset.sum_filter]
    _ = ∑ x ∈ S, ∑ a : Fin q,
            if part x = a ∧ arc x v then ν x else 0 := Finset.sum_comm
    _ = ∑ x ∈ S, if arc x v then ν x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases ha : arc x v
          · have hsingle : (∑ a : Fin q,
                (if part x = a ∧ True then ν x else 0)) = ν x := by
              rw [Fintype.sum_eq_single (part x)]
              · simp
              · intro b hb
                have hpb : part x ≠ b := fun hh => hb hh.symm
                simp [hpb]
            simpa [ha] using hsingle
          · simp [ha]

lemma inPartNbr_mass_le_partWeight {V : Type*} [Fintype V] [DecidableEq V]
    {arc : V → V → Prop} {ν : V → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (p : V → Fin q) (S : Finset V) (v : V) (a : Fin q) :
    (∑ x ∈ inPartNbr arc p S v a, ν x) ≤ partWeight ν p a := by
  classical
  unfold inPartNbr partWeight
  rw [Finset.sum_filter]
  calc
    (∑ x ∈ S, if p x = a ∧ arc x v then ν x else 0)
        ≤ ∑ x : V, if p x = a ∧ arc x v then ν x else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          intro x _ _
          by_cases h : p x = a ∧ arc x v <;> simp [h, hν x]
    _ ≤ ∑ x : V, if p x = a then ν x else 0 := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hp : p x = a
          · by_cases ha : arc x v <;> simp [hp, ha, hν x]
          · simp [hp]

lemma gIn_eq_sum_sub_inPartNbr {V : Type*} [Fintype V] [DecidableEq V]
    {arc : V → V → Prop} {ν : V → ℝ} (hνprob : IsProbability ν)
    (p : V → Fin q) (v : V) :
    gIn ν arc v
      = ∑ a : Fin q,
          (partWeight ν p a
            - ∑ x ∈ inPartNbr arc p Finset.univ v a, ν x) := by
  classical
  have hpt : (∑ a : Fin q, partWeight ν p a) = 1 := by
    rw [sum_partWeight_eq_sum, hνprob.2]
  have hN := sum_inPartNbr_mass_eq_weightedInDeg (arc := arc) ν Finset.univ p v
  have hN' : (∑ a : Fin q,
      ∑ x ∈ inPartNbr arc p Finset.univ v a, ν x)
      = ∑ x : V, if arc x v then ν x else 0 := by simpa using hN
  have hw : wIn ν arc v = weightedInDeg arc ν v := by
    unfold wIn weightedInDeg
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : arc x v <;> simp [h]
  have hwd : weightedInDeg arc ν v = ∑ x : V, if arc x v then ν x else 0 := rfl
  unfold gIn
  rw [hw, hwd, ← hpt, ← hN', Finset.sum_sub_distrib]

theorem gIn_layerMeasure_ge_inv_four [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k q - C * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R))
    (p : Fin (k - 1) × γ → Fin q)
    (hI : partInternalMass (AuxArc (by omega : 0 < k) R)
      (layerMeasure μ (uniformLayerWeight k)) p
        ≤ (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))
    (hmiss : missingCrossMass (AuxArc (by omega : 0 < k) R)
      (layerMeasure μ (uniformLayerWeight k)) p
        ≤ 2 * ((4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))) :
    let ε : ℝ := Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)
    let t0 : ℝ := 2 * Real.sqrt
      ((4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2))
    ∀ v : Fin (k - 1) × γ,
      (q : ℝ)⁻¹ - ε - t0 ≤ gIn (layerMeasure μ (uniformLayerWeight k))
        (AuxArc (by omega : 0 < k) R) v := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  let δ0 : ℝ := (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2)
  let ε : ℝ := Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)
  let t0 : ℝ := 2 * Real.sqrt δ0
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hνprob : IsProbability ν :=
    layerMeasure_isProbability hμ (uniformLayerWeight_isProbability hk2)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    positivity
  have ht0pos : 0 < t0 := by
    dsimp [t0]; positivity
  have hWabs := layerPartWeight_abs_sub_le_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd p hI
  have hWlow : ∀ s : Fin (k - 1), ∀ a : Fin q,
      (q : ℝ)⁻¹ - ε ≤ layerPartWeight μ p s a := by
    intro s a
    have habs : |layerPartWeight μ p s a - (q : ℝ)⁻¹| ≤ ε := by
      simpa [ε] using hWabs s a
    linarith [(abs_le.mp habs).1]
  have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hmpos
  have hPWlow : ∀ a : Fin q,
      (q : ℝ)⁻¹ - ε ≤ partWeight ν p a := by
    intro a
    rw [show ν = layerMeasure μ (uniformLayerWeight k) from rfl,
      partWeight_layerMeasure_uniform μ p a]
    have hsumlow : ∑ s : Fin (k - 1), ((q : ℝ)⁻¹ - ε)
        ≤ ∑ s : Fin (k - 1), layerPartWeight μ p s a :=
      Finset.sum_le_sum (fun s _ => hWlow s a)
    have hsumconst : ∑ s : Fin (k - 1), ((q : ℝ)⁻¹ - ε)
        = ((k - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ - ε) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left (hsumconst ▸ hsumlow)
      (inv_nonneg.mpr hmpos.le)
    have hid : ((k - 1 : ℕ) : ℝ)⁻¹ *
        (((k - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ - ε)) = (q : ℝ)⁻¹ - ε := by
      rw [← mul_assoc, inv_mul_cancel₀ hmne, one_mul]
    linarith
  have hmisssq : missingCrossMass (AuxArc hk0 R) ν p < t0 ^ 2 := by
    have hs := Real.sq_sqrt (le_of_lt hδ0pos)
    dsimp [t0]
    nlinarith [hmiss, hs, hδ0pos]
  have hνnonneg : ∀ x, 0 ≤ ν x := layerMeasure_nonneg hμ.1
    (uniformLayerWeight_isProbability hk2).1
  have hTuniv := (auxTFreeOn_univ_iff (k := k) (R := R) (r := q + 1)).2 hTfree
  have hloopuniv : ∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)),
      ¬ AuxArc hk0 R x x := by intro x _; exact hloop x
  dsimp only
  intro v
  obtain ⟨a, ha⟩ := exists_small_inPartNbr_of_missingCrossMass_lt (AuxArc hk0 R) ν
    hνnonneg Finset.univ p v (Finset.mem_univ v) hloopuniv hTuniv ht0pos hmisssq
  have hNle := inPartNbr_mass_le_partWeight (arc := AuxArc hk0 R) hνnonneg p
    Finset.univ v a
  have hsingle : partWeight ν p a
      - ∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v a, ν x
      ≤ ∑ b : Fin q, (partWeight ν p b
        - ∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x) := by
    refine Finset.single_le_sum (s := Finset.univ)
      (f := fun b : Fin q => partWeight ν p b
        - ∑ x ∈ inPartNbr (AuxArc hk0 R) p Finset.univ v b, ν x) ?_
      (Finset.mem_univ a)
    intro b _
    exact sub_nonneg.mpr (inPartNbr_mass_le_partWeight hνnonneg p Finset.univ v b)
  rw [gIn_eq_sum_sub_inPartNbr hνprob p v]
  nlinarith [hsingle, hPWlow a, ha]

set_option maxHeartbeats 4000000 in
theorem aux_partition_defect_lower_bounds [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) {R : PairRelations k γ} {M : ℝ} {q : ℕ}
    (hk : 4 ≤ k) (hq : 0 < q) (hqQ : Qk k ≤ q) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hMle : M ≤ Lk k * (q : ℝ)⁻¹)
    (hhM : (q : ℝ)⁻¹ ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    (ht : 0 ≤ totalDelta μ R ((q : ℝ)⁻¹))
    (hqbig : 16 * Nk k * Lk k ≤ (q : ℝ)) {C : ℝ} (hC : 0 < C)
    (hd : Bk k q - C * ((q : ℝ) ^ 4)⁻¹ ≤ eventProb μ (GoodWord R)) :
    ∃ p : Fin (k - 1) × γ → Fin q,
      let δ0 : ℝ := (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2)
      let t0 : ℝ := 2 * Real.sqrt δ0
      let ε : ℝ := Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)
      partInternalMass (AuxArc (by omega : 0 < k) R)
          (layerMeasure μ (uniformLayerWeight k)) p ≤ δ0 ∧
      missingCrossMass (AuxArc (by omega : 0 < k) R)
          (layerMeasure μ (uniformLayerWeight k)) p ≤ 2 * δ0 ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ bidirNbr (AuxArc (by omega : 0 < k) R) p Finset.univ v a,
          layerMeasure μ (uniformLayerWeight k) x) < t0) ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ outPartNbr (AuxArc (by omega : 0 < k) R) p Finset.univ v a,
          layerMeasure μ (uniformLayerWeight k) x) < t0) ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ inPartNbr (AuxArc (by omega : 0 < k) R) p Finset.univ v a,
          layerMeasure μ (uniformLayerWeight k) x) < t0) ∧
      (∀ s : Fin (k - 1), ∀ a : Fin q,
        |layerPartWeight μ p s a - (q : ℝ)⁻¹| ≤ ε) ∧
      (∀ s : Fin (k - 1), ∀ c : γ,
        (q : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t0
            ≤ layerGOut (by omega : 0 < k) μ R s c ∧
        (q : ℝ)⁻¹ - ε - ((k - 1 : ℕ) : ℝ) * t0
            ≤ layerGIn (by omega : 0 < k) μ R s c) ∧
      (∀ v : Fin (k - 1) × γ,
        (q : ℝ)⁻¹ - ε - t0
            ≤ gOut (layerMeasure μ (uniformLayerWeight k))
                (AuxArc (by omega : 0 < k) R) v ∧
        (q : ℝ)⁻¹ - ε - t0
            ≤ gIn (layerMeasure μ (uniformLayerWeight k))
                (AuxArc (by omega : 0 < k) R) v) := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  let δ0 : ℝ := (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2)
  let t0 : ℝ := 2 * Real.sqrt δ0
  let ε : ℝ := Real.sqrt (8 * C * ((q : ℝ) ^ 4)⁻¹)
  obtain ⟨p, hI, hmiss, hbi, hout, hin, hwabs⟩ :=
    aux_partition_with_layerWeight_bounds hμ hk hq hqQ hM0 hM1 hMle hhM
      hMbound hloop hTfree ht hqbig hC hd
  have hlayer := layerGOut_GIn_ge_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd p hI hmiss
  have hgout := gOut_layerMeasure_ge_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd p hI hmiss
  have hgin := gIn_layerMeasure_ge_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hC hd p hI hmiss
  refine ⟨p, hI, hmiss, hbi, hout, hin, ?_, ?_, ?_⟩
  · simpa [ε] using hwabs
  · simpa [ε, t0, δ0] using hlayer
  · intro v
    have h1 := hgout v
    have h2 := hgin v
    exact And.intro (by simpa [ε, t0, δ0] using h1)
      (by simpa [ε, t0, δ0] using h2)

theorem exists_small_outPart_and_restDefect_le {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ} (hq : 0 < q)
    (p : Fin (k - 1) × γ → Fin q)
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (q + 1))
    {t ε η : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass (AuxArc hk R)
      (layerMeasure μ (uniformLayerWeight k)) p < t ^ 2)
    (hWlow : ∀ a : Fin q, (q : ℝ)⁻¹ - ε ≤ partWeight
      (layerMeasure μ (uniformLayerWeight k)) p a)
    (v : Fin (k - 1) × γ)
    (hgupper : gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) v
      ≤ (q : ℝ)⁻¹ + η) :
    ∃ a : Fin q,
      (∑ x ∈ outPartNbr (AuxArc hk R) p Finset.univ v a,
          layerMeasure μ (uniformLayerWeight k) x) < t ∧
      ∑ b ∈ (Finset.univ : Finset (Fin q)).erase a,
          (partWeight (layerMeasure μ (uniformLayerWeight k)) p b
            - ∑ x ∈ outPartNbr (AuxArc hk R) p Finset.univ v b,
                layerMeasure μ (uniformLayerWeight k) x) ≤ η + ε + t := by
  classical
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hνnonneg : ∀ x, 0 ≤ ν x :=
    layerMeasure_nonneg (k := k) hμ.1 (uniformLayerWeight_isProbability hk2).1
  have hνprob : IsProbability ν :=
    layerMeasure_isProbability hμ (uniformLayerWeight_isProbability hk2)
  have hTuniv := (auxTFreeOn_univ_iff (k := k) (R := R) (r := q + 1)).2 hT
  have hloopuniv : ∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)),
      ¬ AuxArc hk R x x := by intro x _; exact hloop x
  obtain ⟨a, ha⟩ := exists_small_outPartNbr_of_missingCrossMass_lt (AuxArc hk R) ν
    hνnonneg Finset.univ p v (Finset.mem_univ v) hloopuniv hTuniv ht hmiss
  refine ⟨a, ha, ?_⟩
  have hident := gOut_eq_sum_sub_outPartNbr (arc := AuxArc hk R) hνprob p v
  change gOut ν (AuxArc hk R) v ≤ (q : ℝ)⁻¹ + η at hgupper
  let f : Fin q → ℝ := fun b => partWeight ν p b
      - ∑ x ∈ outPartNbr (AuxArc hk R) p Finset.univ v b, ν x
  have hsplit : (∑ b : Fin q, (partWeight ν p b
        - ∑ x ∈ outPartNbr (AuxArc hk R) p Finset.univ v b, ν x))
      = (partWeight ν p a
        - ∑ x ∈ outPartNbr (AuxArc hk R) p Finset.univ v a, ν x)
        + ∑ b ∈ (Finset.univ : Finset (Fin q)).erase a,
            (partWeight ν p b
              - ∑ x ∈ outPartNbr (AuxArc hk R) p Finset.univ v b, ν x) := by
    simpa [f] using
      (Finset.add_sum_erase (Finset.univ : Finset (Fin q)) f
        (Finset.mem_univ a)).symm
  have hdefa : (q : ℝ)⁻¹ - ε - t ≤ partWeight ν p a
      - ∑ x ∈ outPartNbr (AuxArc hk R) p Finset.univ v a, ν x := by
    linarith [hWlow a, ha]
  rw [hident] at hgupper
  linarith

theorem exists_small_inPart_and_restDefect_le {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ} (hq : 0 < q)
    (p : Fin (k - 1) × γ → Fin q)
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (q + 1))
    {t ε η : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass (AuxArc hk R)
      (layerMeasure μ (uniformLayerWeight k)) p < t ^ 2)
    (hWlow : ∀ a : Fin q, (q : ℝ)⁻¹ - ε ≤ partWeight
      (layerMeasure μ (uniformLayerWeight k)) p a)
    (v : Fin (k - 1) × γ)
    (hgupper : gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) v
      ≤ (q : ℝ)⁻¹ + η) :
    ∃ a : Fin q,
      (∑ x ∈ inPartNbr (AuxArc hk R) p Finset.univ v a,
          layerMeasure μ (uniformLayerWeight k) x) < t ∧
      ∑ b ∈ (Finset.univ : Finset (Fin q)).erase a,
          (partWeight (layerMeasure μ (uniformLayerWeight k)) p b
            - ∑ x ∈ inPartNbr (AuxArc hk R) p Finset.univ v b,
                layerMeasure μ (uniformLayerWeight k) x) ≤ η + ε + t := by
  classical
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hνnonneg : ∀ x, 0 ≤ ν x :=
    layerMeasure_nonneg (k := k) hμ.1 (uniformLayerWeight_isProbability hk2).1
  have hνprob : IsProbability ν :=
    layerMeasure_isProbability hμ (uniformLayerWeight_isProbability hk2)
  have hTuniv := (auxTFreeOn_univ_iff (k := k) (R := R) (r := q + 1)).2 hT
  have hloopuniv : ∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)),
      ¬ AuxArc hk R x x := by intro x _; exact hloop x
  obtain ⟨a, ha⟩ := exists_small_inPartNbr_of_missingCrossMass_lt (AuxArc hk R) ν
    hνnonneg Finset.univ p v (Finset.mem_univ v) hloopuniv hTuniv ht hmiss
  refine ⟨a, ha, ?_⟩
  have hident := gIn_eq_sum_sub_inPartNbr (arc := AuxArc hk R) hνprob p v
  change gIn ν (AuxArc hk R) v ≤ (q : ℝ)⁻¹ + η at hgupper
  let f : Fin q → ℝ := fun b => partWeight ν p b
      - ∑ x ∈ inPartNbr (AuxArc hk R) p Finset.univ v b, ν x
  have hsplit : (∑ b : Fin q, (partWeight ν p b
        - ∑ x ∈ inPartNbr (AuxArc hk R) p Finset.univ v b, ν x))
      = (partWeight ν p a
        - ∑ x ∈ inPartNbr (AuxArc hk R) p Finset.univ v a, ν x)
        + ∑ b ∈ (Finset.univ : Finset (Fin q)).erase a,
            (partWeight ν p b
              - ∑ x ∈ inPartNbr (AuxArc hk R) p Finset.univ v b, ν x) := by
    simpa [f] using
      (Finset.add_sum_erase (Finset.univ : Finset (Fin q)) f
        (Finset.mem_univ a)).symm
  have hdefa : (q : ℝ)⁻¹ - ε - t ≤ partWeight ν p a
      - ∑ x ∈ inPartNbr (AuxArc hk R) p Finset.univ v a, ν x := by
    linarith [hWlow a, ha]
  rw [hident] at hgupper
  linarith

lemma partWeight_eq_sum_partCell {V : Type*} [Fintype V] [DecidableEq V]
    (ν : V → ℝ) (p : V → Fin q) (b : Fin q) :
    partWeight ν p b = ∑ z ∈ partCell p b, ν z := by
  classical
  unfold partWeight partCell
  rw [Finset.sum_filter]

lemma four_indicator_ge (w : ℝ) (hw : 0 ≤ w) (a b c d : Prop) :
    w ≤ (if a ∧ b ∧ c ∧ d then w else 0)
      + (if ¬ a then w else 0) + (if ¬ b then w else 0)
      + (if ¬ c then w else 0) + (if ¬ d then w else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all <;> linarith [hw]

set_option maxHeartbeats 6000000 in
lemma commonBidir_mass_ge_of_four_defects {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {q : ℕ}
    (p : Fin (k - 1) × γ → Fin q) (x y : Fin (k - 1) × γ) (b : Fin q)
    {D : ℝ}
    (houtx : partWeight (layerMeasure μ (uniformLayerWeight k)) p b
      - ∑ z ∈ outPartNbr (AuxArc hk R) p Finset.univ x b,
          layerMeasure μ (uniformLayerWeight k) z ≤ D)
    (hinx : partWeight (layerMeasure μ (uniformLayerWeight k)) p b
      - ∑ z ∈ inPartNbr (AuxArc hk R) p Finset.univ x b,
          layerMeasure μ (uniformLayerWeight k) z ≤ D)
    (houty : partWeight (layerMeasure μ (uniformLayerWeight k)) p b
      - ∑ z ∈ outPartNbr (AuxArc hk R) p Finset.univ y b,
          layerMeasure μ (uniformLayerWeight k) z ≤ D)
    (hiny : partWeight (layerMeasure μ (uniformLayerWeight k)) p b
      - ∑ z ∈ inPartNbr (AuxArc hk R) p Finset.univ y b,
          layerMeasure μ (uniformLayerWeight k) z ≤ D) :
    partWeight (layerMeasure μ (uniformLayerWeight k)) p b - 4 * D
      ≤ ∑ z ∈ commonBidir (AuxArc hk R) p Finset.univ x y b,
          layerMeasure μ (uniformLayerWeight k) z := by
  classical
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hν : ∀ z, 0 ≤ ν z :=
    layerMeasure_nonneg hμ.1 (uniformLayerWeight_isProbability hk2).1
  let C := partCell p b
  let B := commonBidir (AuxArc hk R) p Finset.univ x y b
  let Ox := outPartNbr (AuxArc hk R) p Finset.univ x b
  let Ix := inPartNbr (AuxArc hk R) p Finset.univ x b
  let Oy := outPartNbr (AuxArc hk R) p Finset.univ y b
  let Iy := inPartNbr (AuxArc hk R) p Finset.univ y b
  have hBsub : B ⊆ C := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
    exact (Finset.mem_filter.mp hz).2.1
  have hOxsub : Ox ⊆ C := outPartNbr_subset_cell (AuxArc hk R) p Finset.univ x b
  have hIxsub : Ix ⊆ C := inPartNbr_subset_cell (AuxArc hk R) p Finset.univ x b
  have hOysub : Oy ⊆ C := outPartNbr_subset_cell (AuxArc hk R) p Finset.univ y b
  have hIysub : Iy ⊆ C := inPartNbr_subset_cell (AuxArc hk R) p Finset.univ y b
  have hpoint : ∀ z ∈ C, ν z ≤ (if z ∈ B then ν z else 0)
      + (if z ∉ Ox then ν z else 0) + (if z ∉ Ix then ν z else 0)
      + (if z ∉ Oy then ν z else 0) + (if z ∉ Iy then ν z else 0) := by
    intro z hz
    have hp : p z = b := (Finset.mem_filter.mp hz).2
    have hbB : z ∈ B ↔ (AuxArc hk R x z ∧ AuxArc hk R z x
        ∧ AuxArc hk R y z ∧ AuxArc hk R z y) := by
      simp [B, commonBidir, hp]
    have hbOx : z ∈ Ox ↔ AuxArc hk R x z := by simp [Ox, outPartNbr, hp]
    have hbIx : z ∈ Ix ↔ AuxArc hk R z x := by simp [Ix, inPartNbr, hp]
    have hbOy : z ∈ Oy ↔ AuxArc hk R y z := by simp [Oy, outPartNbr, hp]
    have hbIy : z ∈ Iy ↔ AuxArc hk R z y := by simp [Iy, inPartNbr, hp]
    have hfour := four_indicator_ge (ν z) (hν z)
      (AuxArc hk R x z) (AuxArc hk R z x) (AuxArc hk R y z) (AuxArc hk R z y)
    simpa [hbB, hbOx, hbIx, hbOy, hbIy] using hfour
  have hsum := Finset.sum_le_sum hpoint
  have hfilterB : (∑ z ∈ C, if z ∈ B then ν z else 0) = ∑ z ∈ B, ν z := by
    rw [← Finset.sum_filter]
    have hf : C.filter (fun z => z ∈ B) = B := by
      ext z
      simp only [Finset.mem_filter]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨hBsub h, h⟩
    rw [hf]
  have hcomp : ∀ U : Finset (Fin (k - 1) × γ), U ⊆ C →
      (∑ z ∈ C, if z ∉ U then ν z else 0)
        = partWeight ν p b - ∑ z ∈ U, ν z := by
    intro U hU
    have hsf : (∑ z ∈ C, if z ∉ U then ν z else 0)
        = ∑ z ∈ C \ U, ν z := by
      rw [← Finset.sum_filter]
      congr 1
      ext z
      simp [Finset.mem_sdiff]
    rw [hsf]
    have hC := partWeight_eq_sum_partCell ν p b
    have hsp := Finset.sum_sdiff (s₁ := U) (s₂ := C) hU (f := ν)
    have hsplit : (∑ z ∈ C, ν z) = (∑ z ∈ U, ν z) + ∑ z ∈ C \ U, ν z := by
      rw [← hsp, add_comm]
    linarith
  have hOxcomp := hcomp Ox hOxsub
  have hIxcomp := hcomp Ix hIxsub
  have hOycomp := hcomp Oy hOysub
  have hIycomp := hcomp Iy hIysub
  simp only [Finset.sum_add_distrib] at hsum
  rw [hfilterB, hOxcomp, hIxcomp, hOycomp, hIycomp] at hsum
  have hC := partWeight_eq_sum_partCell ν p b
  rw [← hC] at hsum
  linarith [hsum, houtx, hinx, houty, hiny]

lemma expectColor_gOut_layerMeasure_eq {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) :
    expectColor (layerMeasure μ (uniformLayerWeight k))
        (fun v => gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) v)
      = 1 - arcMass (AuxArc hk R) (layerMeasure μ (uniformLayerWeight k)) := by
  classical
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hνprob : IsProbability ν :=
    layerMeasure_isProbability hμ (uniformLayerWeight_isProbability hk2)
  have hw : ∀ x, wOut ν (AuxArc hk R) x = weightedOutDeg (AuxArc hk R) ν x := by
    intro x
    unfold wOut weightedOutDeg
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : AuxArc hk R x y <;> simp [h]
  have ha := arcMass_eq_sum_mul_outDeg (AuxArc hk R) ν
  unfold expectColor
  calc
    (∑ x, ν x * gOut ν (AuxArc hk R) x)
        = ∑ x, ν x * (1 - wOut ν (AuxArc hk R) x) := by
          apply Finset.sum_congr rfl
          intro x _
          unfold gOut
          ring
    _ = (∑ x, ν x) - ∑ x, ν x * wOut ν (AuxArc hk R) x := by
          simp_rw [mul_sub, mul_one]
          rw [Finset.sum_sub_distrib]
    _ = 1 - arcMass (AuxArc hk R) ν := by
          have h1 : (∑ x, ν x) = 1 := hνprob.2
          have h2 : (∑ x, ν x * wOut ν (AuxArc hk R) x)
              = arcMass (AuxArc hk R) ν := by
            rw [ha]
            apply Finset.sum_congr rfl
            intro x _
            rw [hw x]
          rw [h1, h2]

lemma expectColor_gIn_layerMeasure_eq {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) :
    expectColor (layerMeasure μ (uniformLayerWeight k))
        (fun v => gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) v)
      = 1 - arcMass (AuxArc hk R) (layerMeasure μ (uniformLayerWeight k)) := by
  classical
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hνprob : IsProbability ν :=
    layerMeasure_isProbability hμ (uniformLayerWeight_isProbability hk2)
  have hw : ∀ x, wIn ν (AuxArc hk R) x = weightedInDeg (AuxArc hk R) ν x := by
    intro x
    unfold wIn weightedInDeg
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : AuxArc hk R y x <;> simp [h]
  have ha := arcMass_eq_sum_mul_inDeg (AuxArc hk R) ν
  unfold expectColor
  calc
    (∑ x, ν x * gIn ν (AuxArc hk R) x)
        = ∑ x, ν x * (1 - wIn ν (AuxArc hk R) x) := by
          apply Finset.sum_congr rfl
          intro x _
          unfold gIn
          ring
    _ = (∑ x, ν x) - ∑ x, ν x * wIn ν (AuxArc hk R) x := by
          simp_rw [mul_sub, mul_one]
          rw [Finset.sum_sub_distrib]
    _ = 1 - arcMass (AuxArc hk R) ν := by
          have h1 : (∑ x, ν x) = 1 := hνprob.2
          have h2 : (∑ x, ν x * wIn ν (AuxArc hk R) x)
              = arcMass (AuxArc hk R) ν := by
            rw [ha]
            apply Finset.sum_congr rfl
            intro x _
            rw [hw x]
          rw [h1, h2]

lemma expectColor_gOut_sub_h_eq_deficit {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ} :
    expectColor (layerMeasure μ (uniformLayerWeight k))
        (fun v => gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) v)
      - (q : ℝ)⁻¹
      = 1 - (q : ℝ)⁻¹ - arcMass (AuxArc hk R)
          (layerMeasure μ (uniformLayerWeight k)) := by
  rw [expectColor_gOut_layerMeasure_eq hk2 hμ R]
  ring

lemma expectColor_gIn_sub_h_eq_deficit {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {q : ℕ} :
    expectColor (layerMeasure μ (uniformLayerWeight k))
        (fun v => gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) v)
      - (q : ℝ)⁻¹
      = 1 - (q : ℝ)⁻¹ - arcMass (AuxArc hk R)
          (layerMeasure μ (uniformLayerWeight k)) := by
  rw [expectColor_gIn_layerMeasure_eq hk2 hμ R]
  ring

end LayerPartWeights

end UniformTuran
