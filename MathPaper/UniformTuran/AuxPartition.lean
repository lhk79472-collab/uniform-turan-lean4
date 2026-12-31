import MathPaper.UniformTuran.WeightedSelection
import MathPaper.UniformTuran.MixedLayers
import MathPaper.UniformTuran.LayerTuran
import MathPaper.UniformTuran.VarianceBound
import MathPaper.UniformTuran.Section5DefectBound

/-!
# Towards the partition lemma for the auxiliary digraph (Section 5)

This file bridges the abstract weighted-digraph selection machinery with
the concrete auxiliary digraph `AuxArc hk R` and layer weights.
-/

namespace UniformTuran

open Finset

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma auxTFreeOn_univ_iff {hk : 0 < k} {R : PairRelations k γ} {r : ℕ} :
    TFreeOn (AuxArc hk R) (Finset.univ : Finset (Fin (k - 1) × γ)) r
      ↔ AuxTFree hk R r := by
  constructor
  · intro h
    rintro ⟨f, hinj, htrans⟩
    exact h f hinj (fun _ => Finset.mem_univ _) htrans
  · intro h f hinj _ htrans
    exact h ⟨f, hinj, htrans⟩

lemma auxLoopless_on_univ_iff {hk : 0 < k} {R : PairRelations k γ} :
    (∀ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ¬ AuxArc hk R x x)
      ↔ AuxLoopless hk R := by
  constructor
  · intro h x
    exact h x (Finset.mem_univ x)
  · intro h x _
    exact h x

/-- Arc-free on the positive colour support (taken to be the support of `μ`). -/
def AuxArcFreeSupport {hk : 0 < k} (R : PairRelations k γ) (μ : γ → ℝ)
    (q : ℕ) (p : Fin (k - 1) × γ → Fin q) : Prop :=
  ∀ x y : Fin (k - 1) × γ, μ x.2 ≠ 0 → μ y.2 ≠ 0 → p x = p y →
    ¬ AuxArc hk R x y

/-- Instantiation of `exists_partition_with_small_partNbr` to the concrete
auxiliary digraph of Section 5, with arbitrary layer weights `w` of total
mass one. -/
theorem aux_exists_partition_small_partNbr {hk : 0 < k} {R : PairRelations k γ}
    {μ : γ → ℝ} (hμ : IsProbability μ) {w : Fin (k - 1) → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hw : (∑ s, w s) = 1) {q : ℕ} (hq : 1 ≤ q)
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (q + 1))
    {δ t : ℝ} (ht : 0 < t)
    (hδ : 1 - (1 : ℝ) / (q : ℝ) - δ
      ≤ arcMass (AuxArc hk R) (layerMeasure μ w))
    (h2δ : 2 * δ < t ^ 2) :
    ∃ p : Fin (k - 1) × γ → Fin q,
      partInternalMass (AuxArc hk R) (layerMeasure μ w) p ≤ δ ∧
      missingCrossMass (AuxArc hk R) (layerMeasure μ w) p ≤ 2 * δ ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ bidirNbr (AuxArc hk R) p Finset.univ v a,
          layerMeasure μ w x) < t) ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ outPartNbr (AuxArc hk R) p Finset.univ v a,
          layerMeasure μ w x) < t) ∧
      (∀ v ∈ (Finset.univ : Finset (Fin (k - 1) × γ)), ∃ a : Fin q,
        (∑ x ∈ inPartNbr (AuxArc hk R) p Finset.univ v a,
          layerMeasure μ w x) < t) := by
  classical
  have hν : ∀ x, 0 ≤ layerMeasure μ w x :=
    layerMeasure_nonneg (k := k) hμ.1 hw0
  have hsum : (∑ x ∈ (Finset.univ : Finset (Fin (k - 1) × γ)),
      layerMeasure μ w x) = 1 := by
    simpa using layerMeasure_sum (k := k) hμ.2 hw
  have hloop' := (auxLoopless_on_univ_iff (k := k) (R := R)).2 hloop
  have hT' := (auxTFreeOn_univ_iff (k := k) (R := R) (r := q + 1)).2 hT
  simpa using exists_partition_with_small_partNbr (V := Fin (k - 1) × γ)
    hq (AuxArc hk R) (layerMeasure μ w) hν Finset.univ
    (by intro x hx; simp at hx) hloop' hT' (by simpa using hsum) ht hδ h2δ

lemma TFreeOn.mono {V : Type*} {arc : V → V → Prop} {S T : Finset V} {r : ℕ}
    (hST : S ⊆ T) (h : TFreeOn arc T r) : TFreeOn arc S r := by
  intro f hinj hf htrans
  exact h f hinj (fun i => hST (hf i)) htrans

/-- The positive colour support used in Section 5. -/
noncomputable def positiveSupport (μ : γ → ℝ) :
    Finset (Fin (k - 1) × γ) := by
  classical
  exact Finset.univ.filter (fun x => μ x.2 ≠ 0)

theorem aux_arcFree_of_commonBidir {hk : 0 < k} {R : PairRelations k γ}
    {μ : γ → ℝ} (hμ : IsProbability μ) {w : Fin (k - 1) → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) {r : ℕ} (part : Fin (k - 1) × γ → Fin (r + 1))
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (r + 2))
    {t : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass (AuxArc hk R) (layerMeasure μ w) part < t ^ 2)
    (hcommon : ∀ x ∈ positiveSupport (k := k) μ,
      ∀ y ∈ positiveSupport (k := k) μ, part x = part y →
        AuxArc hk R x y → ∀ i : Fin r,
          t ≤ ∑ z ∈ commonBidir (AuxArc hk R) part
              (positiveSupport (k := k) μ) x y
              ((part x).succAbove i), layerMeasure μ w z) :
    AuxArcFreeSupport (hk := hk) R μ (r + 1) part := by
  classical
  have hν : ∀ x, 0 ≤ layerMeasure μ w x :=
    layerMeasure_nonneg (k := k) hμ.1 hw0
  have hloopS : ∀ x ∈ positiveSupport (k := k) μ, ¬ AuxArc hk R x x := by
    intro x _; exact hloop x
  have hTuniv := (auxTFreeOn_univ_iff (k := k) (R := R) (r := r + 2)).2 hT
  have hTS : TFreeOn (AuxArc hk R) (positiveSupport (k := k) μ) (r + 2) :=
    TFreeOn.mono (by intro x _; exact Finset.mem_univ x) hTuniv
  have hfree := arcFree_of_commonBidir (AuxArc hk R) (layerMeasure μ w) hν
    (positiveSupport (k := k) μ) part hloopS hTS ht hmiss hcommon
  intro x y hx hy hxy harc
  have hxS : x ∈ positiveSupport (k := k) μ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  have hyS : y ∈ positiveSupport (k := k) μ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
  exact hfree x hxS y hyS hxy harc

lemma arcMass_aux_uniform {hk2 : 2 ≤ k} {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) :
    arcMass (AuxArc (by omega : 0 < k) R)
        (layerMeasure μ (uniformLayerWeight k))
      = 1 - (layerD0 (by omega : 0 < k) μ R
          + 2 * layerD1 (by omega : 0 < k) μ R) /
          (((k - 1 : ℕ) : ℝ) ^ 2) := by
  classical
  have hk : 0 < k := by omega
  let w : Fin (k - 1) → ℝ := uniformLayerWeight k
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ w
  have hνprob : IsProbability ν := layerMeasure_isProbability hμ
    (uniformLayerWeight_isProbability hk2)
  have hout : ∀ x : Fin (k - 1) × γ,
      weightedOutDeg (AuxArc hk R) ν x = wOut ν (AuxArc hk R) x := by
    intro x
    unfold weightedOutDeg wOut
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : AuxArc hk R x y <;> simp [h]
  have hA := arcMass_eq_sum_mul_outDeg (AuxArc hk R) ν
  rw [hA]
  calc
    (∑ x, ν x * weightedOutDeg (AuxArc hk R) ν x)
        = ∑ x, ν x * (1 - gOut ν (AuxArc hk R) x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hout x]
          unfold gOut
          ring
    _ = (∑ x, ν x) - ∑ x, ν x * gOut ν (AuxArc hk R) x := by
          simp_rw [mul_sub, mul_one]
          rw [Finset.sum_sub_distrib]
    _ = 1 - (layerD0 hk μ R + 2 * layerD1 hk μ R) / (((k - 1 : ℕ) : ℝ) ^ 2) := by
          have h1 : (∑ x, ν x) = 1 := hνprob.2
          have h2 : (∑ x, ν x * gOut ν (AuxArc hk R) x)
              = expectColor ν (fun x => gOut ν (AuxArc hk R) x) := rfl
          rw [h1, h2]
          have hE : expectColor ν (fun x => gOut ν (AuxArc hk R) x)
              = (layerD0 hk μ R + 2 * layerD1 hk μ R) /
                  (((k - 1 : ℕ) : ℝ) ^ 2) := by
            simpa [ν, w] using expect_uniformLayer_gOut (k := k) hk2 hk hμ R
          rw [hE]

lemma aux_arc_deficit_eq_layerT {hk2 : 2 ≤ k} {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {q : ℕ} :
    let hk : 0 < k := by omega
    let h : ℝ := (q : ℝ)⁻¹
    1 - h - arcMass (AuxArc hk R) (layerMeasure μ (uniformLayerWeight k))
      = (2 * layerT hk μ R h - layerA0 hk μ R h) /
          (((k - 1 : ℕ) : ℝ) ^ 2) := by
  classical
  have hk : 0 < k := by omega
  let h : ℝ := (q : ℝ)⁻¹
  have hm : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    exact ne_of_gt hpos
  have hA : (Acoef k : ℝ)
      = ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) + 1) / 2 := by
    have hk1 : 1 ≤ k := by omega
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]
      norm_num
    rw [Acoef_cast hk1, hcast]
    ring
  dsimp only
  rw [arcMass_aux_uniform (k := k) (hk2 := hk2) hμ R]
  dsimp [h, layerT, layerS, layerA0]
  field_simp [hm]
  rw [hA]
  ring

set_option maxHeartbeats 4000000 in
theorem aux_arc_deficit_le_inv_four [Nonempty γ] {μ : γ → ℝ}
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
    let hk0 : 0 < k := by omega
    1 - (q : ℝ)⁻¹ - arcMass (AuxArc hk0 R)
        (layerMeasure μ (uniformLayerWeight k))
      ≤ (4 * C * ((q : ℝ) ^ 4)⁻¹) / (((k - 1 : ℕ) : ℝ) ^ 2) := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hsum := totalDelta_add_tau_add_omega_le_inv_four hμ hk hq hqQ hM0 hM1
    hMle hhM hMbound hloop hTfree ht hqbig hd
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have homega0 : 0 ≤ omega μ R := omega_nonneg hμ.1 R
  have htle : totalDelta μ R ((q : ℝ)⁻¹) ≤ 2 * C * ((q : ℝ) ^ 4)⁻¹ := by linarith
  have hlayerT : layerT hk0 μ R ((q : ℝ)⁻¹) = totalDelta μ R ((q : ℝ)⁻¹) :=
    layerT_eq_totalDelta hk0 μ R ((q : ℝ)⁻¹)
  have hA0le : layerA0 hk0 μ R ((q : ℝ)⁻¹) ≤ 2 * layerT hk0 μ R ((q : ℝ)⁻¹) :=
    layerA0_le_two_mul_layerT hk0 hk2 hq hμ R hloop hTfree rfl
  have hA0nonneg : 0 ≤ layerA0 hk0 μ R ((q : ℝ)⁻¹) :=
    layerA0_nonneg hk0 hk2 hq hμ R hloop hTfree hM0 hMbound rfl
  have hdeficit := aux_arc_deficit_eq_layerT (k := k) (hk2 := hk2) hμ R (q := q)
  dsimp only at hdeficit
  dsimp only
  rw [hdeficit]
  have hnum : 2 * layerT hk0 μ R ((q : ℝ)⁻¹) - layerA0 hk0 μ R ((q : ℝ)⁻¹)
      ≤ 4 * C * ((q : ℝ) ^ 4)⁻¹ := by
    rw [hlayerT]
    nlinarith [hA0nonneg, htle]
  have hm2nonneg : 0 ≤ (((k - 1 : ℕ) : ℝ) ^ 2) := by positivity
  exact div_le_div_of_nonneg_right hnum hm2nonneg

set_option maxHeartbeats 4000000 in
theorem aux_partition_small_partNbr_inv_four [Nonempty γ] {μ : γ → ℝ}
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
          layerMeasure μ (uniformLayerWeight k) x) < t0) := by
  classical
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  let m : ℕ := k - 1
  let δ0 : ℝ := (4 * C * ((q : ℝ) ^ 4)⁻¹) / ((m : ℝ) ^ 2)
  let t0 : ℝ := 2 * Real.sqrt δ0
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    dsimp [m]
    exact_mod_cast (by omega : 0 < k - 1)
  have hδ0pos : 0 < δ0 := by
    dsimp [δ0]
    positivity
  have ht0pos : 0 < t0 := by
    dsimp [t0]
    positivity
  have hdeficit := aux_arc_deficit_le_inv_four hμ hk hq hqQ hM0 hM1 hMle hhM
    hMbound hloop hTfree ht hqbig hd
  dsimp only at hdeficit
  have hδ : 1 - (1 : ℝ) / (q : ℝ) - δ0
      ≤ arcMass (AuxArc hk0 R) (layerMeasure μ (uniformLayerWeight k)) := by
    have h1 : (1 : ℝ) / (q : ℝ) = (q : ℝ)⁻¹ := by rw [one_div]
    rw [h1]
    linarith
  have h2δ : 2 * δ0 < t0 ^ 2 := by
    have hs : (Real.sqrt δ0) ^ 2 = δ0 := Real.sq_sqrt (le_of_lt hδ0pos)
    dsimp [t0]
    nlinarith
  have hwprob := uniformLayerWeight_isProbability (k := k) hk2
  have hres := aux_exists_partition_small_partNbr hμ hwprob.1 hwprob.2
    (by omega : 1 ≤ q) hloop hTfree ht0pos hδ h2δ
  simpa [m, δ0, t0] using hres

theorem aux_arcFree_of_commonBidir_rpart {hk : 0 < k} {R : PairRelations k γ}
    {μ : γ → ℝ} (hμ : IsProbability μ) {w : Fin (k - 1) → ℝ}
    (hw0 : ∀ s, 0 ≤ w s) {r : ℕ}
    (part rpart : Fin (k - 1) × γ → Fin (r + 1))
    (hloop : AuxLoopless hk R) (hT : AuxTFree hk R (r + 2))
    {t : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass (AuxArc hk R) (layerMeasure μ w) part < t ^ 2)
    (hcommon : ∀ x ∈ positiveSupport (k := k) μ,
      ∀ y ∈ positiveSupport (k := k) μ, rpart x = rpart y →
        AuxArc hk R x y → ∀ i : Fin r,
          t ≤ ∑ z ∈ commonBidir (AuxArc hk R) part
              (positiveSupport (k := k) μ) x y
              ((rpart x).succAbove i), layerMeasure μ w z) :
    AuxArcFreeSupport (hk := hk) R μ (r + 1) rpart := by
  classical
  have hν : ∀ x, 0 ≤ layerMeasure μ w x :=
    layerMeasure_nonneg (k := k) hμ.1 hw0
  have hloopS : ∀ x ∈ positiveSupport (k := k) μ, ¬ AuxArc hk R x x := by
    intro x _; exact hloop x
  have hTuniv := (auxTFreeOn_univ_iff (k := k) (R := R) (r := r + 2)).2 hT
  have hTS : TFreeOn (AuxArc hk R) (positiveSupport (k := k) μ) (r + 2) :=
    TFreeOn.mono (by intro x _; exact Finset.mem_univ x) hTuniv
  have hfree := arcFree_of_commonBidir_rpart (AuxArc hk R) (layerMeasure μ w) hν
    (positiveSupport (k := k) μ) part rpart hloopS hTS ht hmiss hcommon
  intro x y hx hy hxy harc
  have hxS : x ∈ positiveSupport (k := k) μ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  have hyS : y ∈ positiveSupport (k := k) μ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
  exact hfree x hxS y hyS hxy harc

end UniformTuran
