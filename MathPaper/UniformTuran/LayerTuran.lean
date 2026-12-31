import MathPaper.UniformTuran.OneLayerVariance

/-!
# Layer Turán inequalities

This file proves the two aggregate inequalities `(eq:layer-turan)` of
Section 3 of the paper, by applying the weighted directed Turán inequality
to the uniform mixture of all layers.
-/

namespace UniformTuran

open Finset

section PairDelta

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def layerD0 (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) : ℝ :=
  ∑ s : Fin (k - 1), delta μ R (layerPos hk s) (layerSuccPos hk s)

noncomputable def layerD1 (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) : ℝ :=
  ∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
    if s < r then delta μ R (layerPos hk s) (layerSuccPos hk r) else 0

noncomputable def pairDelta (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s t : Fin (k - 1)) : ℝ := by
  classical
  exact if s ≤ t then
    delta μ R (layerPos hk s) (layerSuccPos hk t)
  else
    delta μ R (layerPos hk t) (layerSuccPos hk s)

lemma pairDelta_comm (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s t : Fin (k - 1)) : pairDelta hk μ R s t = pairDelta hk μ R t s := by
  unfold pairDelta
  by_cases hst : s ≤ t
  · by_cases heq : s = t
    · subst t
      simp
    · have hts : ¬ t ≤ s := fun h => heq (le_antisymm hst h)
      simp [hst, hts]
  · have hts : t ≤ s := le_of_not_ge hst
    simp [hst, hts]

lemma pairDelta_eq_succ (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) :
    pairDelta hk μ R s s = delta μ R (layerPos hk s) (layerSuccPos hk s) := by
  unfold pairDelta
  simp

lemma pairDelta_of_lt (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    {s r : Fin (k - 1)} (hsr : s < r) :
    pairDelta hk μ R s r = delta μ R (layerPos hk s) (layerSuccPos hk r) := by
  unfold pairDelta
  simp [le_of_lt hsr]

lemma expectColor_one_sub (μ : γ → ℝ) (hμ : ∑ a, μ a = 1) (f : γ → ℝ) :
    expectColor μ (fun a => 1 - f a) = 1 - expectColor μ f := by
  rw [expectColor_sub, expectColor_const 1 hμ]

lemma expect_crossOut_eq_one_sub_pairDelta (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) (s t : Fin (k - 1)) :
    expectColor μ (fun a => crossOut hk μ R s t a)
      = 1 - pairDelta hk μ R s t := by
  unfold pairDelta
  by_cases hst : s ≤ t
  · rw [if_pos hst]
    by_cases heq : s = t
    · subst t
      simp_rw [crossOut_self]
      have hδ := delta_succ_eq_expect_layerGOut hk hμ R s
      unfold layerGOut at hδ
      rw [expectColor_one_sub μ hμ.2] at hδ
      linarith
    · have hlt : s < t := lt_of_le_of_ne hst heq
      have hδ := delta_eq_expect_fcond μ R (layerPos hk s) (layerSuccPos hk t)
        (layerSuccPos hk t)
      rw [hδ, ← expectColor_one_sub μ hμ.2 (fun a => fcond μ R
        (layerPos hk s) (layerSuccPos hk t) (layerSuccPos hk t) a)]
      apply expectColor_congr_on_support
      intro a ha
      rw [fcond_right_eq_one_sub_crossOut hk hμ R hlt ha]
      ring
  · have hts : t < s := lt_of_not_ge hst
    rw [if_neg hst]
    have hδ := delta_eq_expect_fcond μ R (layerPos hk t) (layerSuccPos hk s)
      (layerPos hk t)
    rw [hδ, ← expectColor_one_sub μ hμ.2 (fun a => fcond μ R
      (layerPos hk t) (layerSuccPos hk s) (layerPos hk t) a)]
    apply expectColor_congr_on_support
    intro a ha
    rw [fcond_left_eq_one_sub_crossOut hk hμ R hts ha]
    ring

lemma sum_pairDelta_eq (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) :
    (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), pairDelta hk μ R s t)
      = layerD0 hk μ R + 2 * layerD1 hk μ R := by
  classical
  let f : Fin (k - 1) → Fin (k - 1) → ℝ := pairDelta hk μ R
  have hpoint : ∀ s t : Fin (k - 1), f s t
      = (if s = t then f s t else 0)
        + (if s < t then f s t else 0)
        + (if t < s then f s t else 0) := by
    intro s t
    rcases lt_trichotomy s t with h | h | h
    · have hne : s ≠ t := ne_of_lt h
      have hnot : ¬ t < s := not_lt_of_gt h
      simp [hne, h, hnot]
    · subst t
      simp
    · have hne : s ≠ t := ne_of_gt h
      have hnot : ¬ s < t := not_lt_of_gt h
      simp [hne, h, hnot]
  have hsum_split :
      (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), f s t)
        = (∑ s : Fin (k - 1), f s s)
          + (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), if s < t then f s t else 0)
          + (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), if t < s then f s t else 0) := by
    calc
      (∑ s, ∑ t, f s t)
          = ∑ s, ∑ t, ((if s = t then f s t else 0)
              + (if s < t then f s t else 0)
              + (if t < s then f s t else 0)) := by
                apply Finset.sum_congr rfl
                intro s _
                apply Finset.sum_congr rfl
                intro t _
                exact hpoint s t
      _ = ∑ s, ((∑ t, if s = t then f s t else 0)
              + (∑ t, if s < t then f s t else 0)
              + (∑ t, if t < s then f s t else 0)) := by
                apply Finset.sum_congr rfl
                intro s _
                simp_rw [Finset.sum_add_distrib]
      _ = (∑ s, ∑ t, if s = t then f s t else 0)
              + (∑ s, ∑ t, if s < t then f s t else 0)
              + (∑ s, ∑ t, if t < s then f s t else 0) := by
                simp_rw [Finset.sum_add_distrib]
      _ = (∑ s, f s s)
              + (∑ s, ∑ t, if s < t then f s t else 0)
              + (∑ s, ∑ t, if t < s then f s t else 0) := by
                have hd : (∑ s, ∑ t, if s = t then f s t else 0)
                    = ∑ s, f s s := by
                  apply Finset.sum_congr rfl
                  intro s _
                  rw [Finset.sum_ite_eq]
                  simp
                rw [hd]
  have hdiag : (∑ s : Fin (k - 1), f s s) = layerD0 hk μ R := by
    dsimp [f, layerD0]
    apply Finset.sum_congr rfl
    intro s _
    exact pairDelta_eq_succ hk μ R s
  have hlt : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), if s < t then f s t else 0)
      = layerD1 hk μ R := by
    dsimp [f, layerD1, pairDelta]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : s < t
    · have hle : s ≤ t := le_of_lt h
      simp [h, hle]
    · simp [h]
  have hgt : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), if t < s then f s t else 0)
      = layerD1 hk μ R := by
    calc
      (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), if t < s then f s t else 0)
          = (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), if t < s then f t s else 0) := by
                apply Finset.sum_congr rfl
                intro s _
                apply Finset.sum_congr rfl
                intro t _
                have hcomm : f s t = f t s := by
                  dsimp [f]
                  exact pairDelta_comm hk μ R s t
                by_cases h : t < s
                · simp [h, hcomm]
                · simp [h]
      _ = (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), if s < t then f s t else 0) := by
                rw [Finset.sum_comm]
      _ = layerD1 hk μ R := hlt
  rw [hsum_split, hdiag, hlt, hgt]
  ring

end PairDelta

section DirectedTuranExpectations

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma min_defect_pos {ν : V → ℝ} (hν : IsProbability ν) {arc : V → V → Prop}
    (hloop : ∀ v, ¬ arc v v) {x : V} (hx : ν x ≠ 0) :
    0 < min (gOut ν arc x) (gIn ν arc x) := by
  have hνx_pos : 0 < ν x := by
    rcases (hν.1 x).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd heq.symm hx
  have hout := wOut_le_one_sub_of_loopless hν hloop x
  have hin := wIn_le_one_sub_of_loopless hν hloop x
  dsimp [gOut, gIn]
  apply lt_min
  · linarith [hout, hνx_pos]
  · linarith [hin, hνx_pos]

lemma directed_turan_hInv {ν : V → ℝ} (hν : IsProbability ν)
    {arc : V → V → Prop} {q : ℕ} (hq : 0 < q)
    (hloop : ∀ v, ¬ arc v v)
    (hT : ¬ ∃ f : Fin (q + 1) → V, Function.Injective f ∧
      ∀ i j : Fin (q + 1), i < j → arc (f i) (f j)) :
    expectColor ν (fun x => (min (gOut ν arc x) (gIn ν arc x))⁻¹) * ((q : ℝ)⁻¹) ≤ 1 := by
  have hturan := directed_turan_weighted hν hq hloop hT
  have hmin_per : ∀ x, min (gOut ν arc x) (gIn ν arc x)
      = 1 - max (wOut ν arc x) (wIn ν arc x) := by
    intro x
    dsimp [gOut, gIn]
    exact min_one_sub_one_sub_eq_one_sub_max _ _
  have hEinv_le : expectColor ν
      (fun x => (min (gOut ν arc x) (gIn ν arc x))⁻¹) ≤ (q : ℝ) := by
    calc
      expectColor ν (fun x => (min (gOut ν arc x) (gIn ν arc x))⁻¹)
          = ∑ x, ν x * (1 - max (wOut ν arc x) (wIn ν arc x))⁻¹ := by
            unfold expectColor
            apply Finset.sum_congr rfl
            intro x _
            congr 1
            simpa using hmin_per x
      _ ≤ (q : ℝ) := hturan
  have hh : 0 ≤ ((q : ℝ)⁻¹) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hEinv_le hh
  have hqh : (q : ℝ) * ((q : ℝ)⁻¹) = 1 := by
    field_simp
  linarith

lemma directed_turan_hEx {ν : V → ℝ} (hν : IsProbability ν)
    {arc : V → V → Prop} {q : ℕ} (hq : 0 < q)
    (hloop : ∀ v, ¬ arc v v)
    (hT : ¬ ∃ f : Fin (q + 1) → V, Function.Injective f ∧
      ∀ i j : Fin (q + 1), i < j → arc (f i) (f j)) :
    ((q : ℝ)⁻¹) ≤ expectColor ν (fun x => min (gOut ν arc x) (gIn ν arc x)) := by
  have hh : 0 ≤ ((q : ℝ)⁻¹) := by positivity
  have hInv := directed_turan_hInv hν hq hloop hT
  have hxpos : ∀ x, ν x ≠ 0 → 0 < min (gOut ν arc x) (gIn ν arc x) :=
    fun x hx => min_defect_pos hν hloop hx
  have hprod := one_le_expectColor_mul_expectColor_inv hν hxpos
  have hEx_nonneg : 0 ≤ expectColor ν (fun x => min (gOut ν arc x) (gIn ν arc x)) :=
    expectColor_nonneg_of_support hν.1 (fun x hx => (hxpos x hx).le)
  calc
    ((q : ℝ)⁻¹) = 1 * ((q : ℝ)⁻¹) := by ring
    _ ≤ (expectColor ν (fun x => min (gOut ν arc x) (gIn ν arc x))
          * expectColor ν (fun x => (min (gOut ν arc x) (gIn ν arc x))⁻¹))
          * ((q : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hprod hh
    _ = expectColor ν (fun x => min (gOut ν arc x) (gIn ν arc x))
          * (expectColor ν (fun x => (min (gOut ν arc x) (gIn ν arc x))⁻¹)
            * ((q : ℝ)⁻¹)) := by ring
    _ ≤ expectColor ν (fun x => min (gOut ν arc x) (gIn ν arc x)) * 1 :=
      mul_le_mul_of_nonneg_left hInv hEx_nonneg
    _ = expectColor ν (fun x => min (gOut ν arc x) (gIn ν arc x)) := by ring

end DirectedTuranExpectations

section AllLayers

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma expectColor_finset_sum {ι : Type*} (μ : γ → ℝ) (S : Finset ι)
    (f : ι → γ → ℝ) :
    expectColor μ (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, expectColor μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [expectColor]
  | insert i S hi ih =>
      have hsum : (fun a => ∑ x ∈ insert i S, f x a)
          = fun a => f i a + ∑ x ∈ S, f x a := by
        funext a
        rw [Finset.sum_insert hi]
      rw [hsum, expectColor_add, ih, Finset.sum_insert hi]

noncomputable def uniformLayerWeight (k : ℕ) : Fin (k - 1) → ℝ :=
  fun _ => ((k - 1 : ℕ) : ℝ)⁻¹

lemma uniformLayerWeight_isProbability (hk : 2 ≤ k) :
    IsProbability (uniformLayerWeight k) := by
  constructor
  · intro t
    unfold uniformLayerWeight
    positivity
  · unfold uniformLayerWeight
    have hmpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    have hsum : (∑ t : Fin (k - 1), (((k - 1 : ℕ) : ℝ)⁻¹))
        = ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    rw [hsum]
    field_simp [hmpos.ne']

lemma expect_uniformLayer_gOut {k : ℕ} (hk2 : 2 ≤ k) (hk : 0 < k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) :
    let w := uniformLayerWeight k
    let ν := layerMeasure μ w
    expectColor ν (fun x => gOut ν (AuxArc hk R) x)
      = (layerD0 hk μ R + 2 * layerD1 hk μ R) / (((k - 1 : ℕ) : ℝ) ^ 2) := by
  classical
  dsimp only
  let mR : ℝ := ((k - 1 : ℕ) : ℝ)
  let w : Fin (k - 1) → ℝ := uniformLayerWeight k
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ w
  have hmpos : 0 < mR := by
    dsimp [mR]
    exact_mod_cast (by omega : 0 < k - 1)
  have hwprob : IsProbability w := uniformLayerWeight_isProbability hk2
  have hνprob : IsProbability ν := layerMeasure_isProbability hμ hwprob
  have hw : ∀ t : Fin (k - 1), w t = mR⁻¹ := by
    intro t
    dsimp [w, mR, uniformLayerWeight]
  have hwOut : expectColor ν (fun x => wOut ν (AuxArc hk R) x)
      = (mR ^ 2)⁻¹ * ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
          expectColor μ (fun a => crossOut hk μ R s t a) := by
    dsimp [ν]
    rw [expectColor_layerMeasure]
    have hstep : ∀ s : Fin (k - 1),
        w s * expectColor μ (fun a =>
          wOut (layerMeasure μ w) (AuxArc hk R) (s, a))
        = mR⁻¹ * (mR⁻¹ * ∑ t : Fin (k - 1),
            expectColor μ (fun a => crossOut hk μ R s t a)) := by
      intro s
      rw [hw s]
      congr 1
      simp_rw [wOut_layerMeasure_eq hk]
      rw [expectColor_finset_sum]
      simp_rw [expectColor_smul]
      simp_rw [hw]
      rw [Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    field_simp [hmpos.ne']
  have hcross : ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
      expectColor μ (fun a => crossOut hk μ R s t a)
        = mR ^ 2 - (layerD0 hk μ R + 2 * layerD1 hk μ R) := by
    simp_rw [expect_crossOut_eq_one_sub_pairDelta hk hμ R]
    have htot : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), (1 : ℝ)) = mR ^ 2 := by
      dsimp [mR]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    calc
      (∑ s, ∑ t, ((1 : ℝ) - pairDelta hk μ R s t))
          = (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), (1 : ℝ))
              - (∑ s : Fin (k - 1), ∑ t : Fin (k - 1), pairDelta hk μ R s t) := by
                simp_rw [← Finset.sum_sub_distrib]
      _ = mR ^ 2 - (layerD0 hk μ R + 2 * layerD1 hk μ R) := by
                rw [htot, sum_pairDelta_eq]
  have hgone : expectColor ν (fun x => gOut ν (AuxArc hk R) x)
      = 1 - expectColor ν (fun x => wOut ν (AuxArc hk R) x) := by
    dsimp [gOut]
    rw [expectColor_one_sub ν hνprob.2]
  have hcalc : expectColor ν (fun x => gOut ν (AuxArc hk R) x)
      = 1 - (mR ^ 2)⁻¹ * (mR ^ 2 - (layerD0 hk μ R + 2 * layerD1 hk μ R)) := by
    rw [hgone, hwOut, hcross]
  rw [hcalc]
  have hmne : mR ≠ 0 := hmpos.ne'
  dsimp [mR] at hmne ⊢
  field_simp [hmne]
  ring

end AllLayers

section LayerTuranInequalities

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma layerD0_ge_of_bound (hk2 : 2 ≤ k) {q : ℕ} (hq : 0 < q)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (i j : Fin k) (v : Fin k), i < j → (v = i ∨ v = j) → ∀ a,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    ((k - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹)
      ≤ layerD0 (by omega : 0 < k) μ R := by
  have hk : 0 < k := by omega
  have hsum_nonneg : ∀ s : Fin (k - 1),
      0 ≤ delta μ R (layerPos hk s) (layerSuccPos hk s) - ((q : ℝ)⁻¹) := by
    intro s
    exact (oneLayer_variance hk hq hμ R s hloop hTfree hM hbound).1
  have hs := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (k - 1))))
    (fun s _ => hsum_nonneg s)
  rw [Finset.sum_sub_distrib] at hs
  have hconst : (∑ s : Fin (k - 1), ((q : ℝ)⁻¹))
      = ((k - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [hconst] at hs
  dsimp [layerD0]
  linarith

theorem layerD0_twoD1_ge (hk2 : 2 ≤ k) {q : ℕ} (hq : 0 < q)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1)) :
    let hk : 0 < k := by omega
    (((k - 1 : ℕ) : ℝ) ^ 2) * ((q : ℝ)⁻¹)
      ≤ layerD0 hk μ R + 2 * layerD1 hk μ R := by
  have hk : 0 < k := by omega
  let w : Fin (k - 1) → ℝ := uniformLayerWeight k
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ w
  have hwprob : IsProbability w := uniformLayerWeight_isProbability hk2
  have hνprob : IsProbability ν := layerMeasure_isProbability hμ hwprob
  have hT : ¬ ∃ f : Fin (q + 1) → Fin (k - 1) × γ, Function.Injective f ∧
      ∀ i j : Fin (q + 1), i < j → AuxArc hk R (f i) (f j) := by
    simpa [AuxTFree, HasTransitiveTournament] using hTfree
  have hmin := directed_turan_hEx hνprob hq hloop hT
  have hle : expectColor ν (fun x => min (gOut ν (AuxArc hk R) x)
        (gIn ν (AuxArc hk R) x))
      ≤ expectColor ν (fun x => gOut ν (AuxArc hk R) x) := by
    apply expectColor_mono hνprob.1
    intro x
    exact min_le_left _ _
  have hgo := expect_uniformLayer_gOut hk2 hk hμ R
  dsimp only at hgo
  have h1 : ((q : ℝ)⁻¹)
      ≤ (layerD0 hk μ R + 2 * layerD1 hk μ R) / (((k - 1 : ℕ) : ℝ) ^ 2) := by
    rw [hgo] at hle
    exact le_trans hmin hle
  have hmpos : (0 : ℝ) < (((k - 1 : ℕ) : ℝ) ^ 2) := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < k - 1)
    positivity
  have := (le_div_iff₀ hmpos).mp h1
  simpa [mul_comm] using this

end LayerTuranInequalities

end UniformTuran
