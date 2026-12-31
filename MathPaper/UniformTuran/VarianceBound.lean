import MathPaper.UniformTuran.LayerTuran
import MathPaper.UniformTuran.Polynomials
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.LinearCombination

/-!
# Assembling the variance estimate

This file defines the one-layer, two-layer and total variance quantities
from Section 3 and proves the cross-layer pointwise inequality which turns
`Z_{sr}` into `U_{sr}`.
-/

namespace UniformTuran

open Finset

section VarianceDefinitions

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def layerW (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (h : ℝ) : ℝ :=
  expectColor μ (fun a => (layerGOut hk μ R s a - h) ^ 2)
    + expectColor μ (fun a => (layerGIn hk μ R s a - h) ^ 2)

noncomputable def layerFright (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) (s r : Fin (k - 1)) (a : γ) : ℝ :=
  fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerSuccPos hk r) a

noncomputable def layerFleft (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) (s r : Fin (k - 1)) (a : γ) : ℝ :=
  fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerPos hk s) a

noncomputable def layerU (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s r : Fin (k - 1)) (h : ℝ) : ℝ :=
  expectColor μ (fun a => (layerFright hk μ R s r a - h) ^ 2)
    + expectColor μ (fun a => (layerFleft hk μ R s r a - h) ^ 2)

noncomputable def layerZ (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s r : Fin (k - 1)) (h : ℝ) : ℝ :=
  expectColor (layerMeasure μ (twoLayerWeight s r))
      (fun x => (gOut (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) x - h) ^ 2)
    + expectColor (layerMeasure μ (twoLayerWeight s r))
      (fun x => (gIn (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) x - h) ^ 2)

lemma expectColor_le_of_support {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    {f g : γ → ℝ} (hfg : ∀ a, μ a ≠ 0 → f a ≤ g a) :
    expectColor μ f ≤ expectColor μ g := by
  unfold expectColor
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (hfg a ha) (hμ a)

end VarianceDefinitions

section CrossLayerInequality

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma layerU_le (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s < r) (h : ℝ) :
    layerU hk μ R s r h
      ≤ 8 * layerZ hk μ R s r h + layerW hk μ R s h + layerW hk μ R r h := by
  classical
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (twoLayerWeight s r)
  let arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop := AuxArc hk R
  have hpoint_left : ∀ a : γ, μ a ≠ 0 →
      (layerFright hk μ R s r a - h) ^ 2
        ≤ 4 * (((gOut ν arc (s, a) - h) ^ 2) + ((gIn ν arc (s, a) - h) ^ 2))
          + (((layerGOut hk μ R s a - h) ^ 2)
            + ((layerGIn hk μ R s a - h) ^ 2)) := by
    intro a ha
    have hgo := gOut_twoLayer_left hk hμ R hsr ha
    have hgi := gIn_twoLayer_left hk hμ R hsr ha
    have hrel1 : layerFright hk μ R s r a - h
        = 2 * (gOut ν arc (s, a) - h) - (layerGOut hk μ R s a - h) := by
      dsimp [layerFright, ν, arc]
      rw [hgo]
      ring
    have hrel2 : layerFright hk μ R s r a - h
        = 2 * (gIn ν arc (s, a) - h) - (layerGIn hk μ R s a - h) := by
      dsimp [layerFright, ν, arc]
      rw [hgi]
      ring
    have hineq1 : (layerFright hk μ R s r a - h) ^ 2
        ≤ 8 * (gOut ν arc (s, a) - h) ^ 2
          + 2 * (layerGOut hk μ R s a - h) ^ 2 := by
      rw [hrel1]
      nlinarith [sq_nonneg (2 * (gOut ν arc (s, a) - h)
        + (layerGOut hk μ R s a - h))]
    have hineq2 : (layerFright hk μ R s r a - h) ^ 2
        ≤ 8 * (gIn ν arc (s, a) - h) ^ 2
          + 2 * (layerGIn hk μ R s a - h) ^ 2 := by
      rw [hrel2]
      nlinarith [sq_nonneg (2 * (gIn ν arc (s, a) - h)
        + (layerGIn hk μ R s a - h))]
    nlinarith [hineq1, hineq2]
  have hpoint_right : ∀ a : γ, μ a ≠ 0 →
      (layerFleft hk μ R s r a - h) ^ 2
        ≤ 4 * (((gOut ν arc (r, a) - h) ^ 2) + ((gIn ν arc (r, a) - h) ^ 2))
          + (((layerGOut hk μ R r a - h) ^ 2)
            + ((layerGIn hk μ R r a - h) ^ 2)) := by
    intro a ha
    have hgo := gOut_twoLayer_right hk hμ R hsr ha
    have hgi := gIn_twoLayer_right hk hμ R hsr ha
    have hrel1 : layerFleft hk μ R s r a - h
        = 2 * (gOut ν arc (r, a) - h) - (layerGOut hk μ R r a - h) := by
      dsimp [layerFleft, ν, arc]
      rw [hgo]
      ring
    have hrel2 : layerFleft hk μ R s r a - h
        = 2 * (gIn ν arc (r, a) - h) - (layerGIn hk μ R r a - h) := by
      dsimp [layerFleft, ν, arc]
      rw [hgi]
      ring
    have hineq1 : (layerFleft hk μ R s r a - h) ^ 2
        ≤ 8 * (gOut ν arc (r, a) - h) ^ 2
          + 2 * (layerGOut hk μ R r a - h) ^ 2 := by
      rw [hrel1]
      nlinarith [sq_nonneg (2 * (gOut ν arc (r, a) - h)
        + (layerGOut hk μ R r a - h))]
    have hineq2 : (layerFleft hk μ R s r a - h) ^ 2
        ≤ 8 * (gIn ν arc (r, a) - h) ^ 2
          + 2 * (layerGIn hk μ R r a - h) ^ 2 := by
      rw [hrel2]
      nlinarith [sq_nonneg (2 * (gIn ν arc (r, a) - h)
        + (layerGIn hk μ R r a - h))]
    nlinarith [hineq1, hineq2]
  let Es : ℝ := expectColor μ (fun a =>
    (gOut ν arc (s, a) - h) ^ 2 + (gIn ν arc (s, a) - h) ^ 2)
  let Er : ℝ := expectColor μ (fun a =>
    (gOut ν arc (r, a) - h) ^ 2 + (gIn ν arc (r, a) - h) ^ 2)
  have hEL : expectColor μ (fun a => (layerFright hk μ R s r a - h) ^ 2)
      ≤ 4 * Es + layerW hk μ R s h := by
    have hle := expectColor_le_of_support hμ.1 hpoint_left
    have hsimp : expectColor μ (fun a =>
        4 * (((gOut ν arc (s, a) - h) ^ 2) + ((gIn ν arc (s, a) - h) ^ 2))
          + (((layerGOut hk μ R s a - h) ^ 2)
            + ((layerGIn hk μ R s a - h) ^ 2)))
        = 4 * Es + layerW hk μ R s h := by
      simp only [layerW, expectColor_add, expectColor_smul]
      dsimp [Es]
      rw [expectColor_add]
    rwa [hsimp] at hle
  have hER : expectColor μ (fun a => (layerFleft hk μ R s r a - h) ^ 2)
      ≤ 4 * Er + layerW hk μ R r h := by
    have hle := expectColor_le_of_support hμ.1 hpoint_right
    have hsimp : expectColor μ (fun a =>
        4 * (((gOut ν arc (r, a) - h) ^ 2) + ((gIn ν arc (r, a) - h) ^ 2))
          + (((layerGOut hk μ R r a - h) ^ 2)
            + ((layerGIn hk μ R r a - h) ^ 2)))
        = 4 * Er + layerW hk μ R r h := by
      simp only [layerW, expectColor_add, expectColor_smul]
      dsimp [Er]
      rw [expectColor_add]
    rwa [hsimp] at hle
  have hZ : layerZ hk μ R s r h = (Es + Er) / 2 := by
    dsimp [layerZ, Es, Er, ν, arc]
    rw [expectColor_twoLayerWeight (ne_of_lt hsr),
        expectColor_twoLayerWeight (ne_of_lt hsr)]
    rw [expectColor_add, expectColor_add]
    ring
  have hU : layerU hk μ R s r h
      = expectColor μ (fun a => (layerFright hk μ R s r a - h) ^ 2)
        + expectColor μ (fun a => (layerFleft hk μ R s r a - h) ^ 2) := rfl
  rw [hU, hZ]
  nlinarith [hEL, hER]

end CrossLayerInequality

section PairSumIdentities

lemma sum_lt_add (m : ℕ) (w : Fin m → ℝ) :
    (∑ s : Fin m, ∑ r : Fin m, if s < r then w s + w r else 0)
      = ((m : ℝ) - 1) * ∑ s : Fin m, w s := by
  classical
  have hsplit : ∀ s r : Fin m,
      (if s < r then w s + w r else (0 : ℝ))
        = (if s < r then w s else 0) + (if s < r then w r else 0) := by
    intro s r
    split_ifs <;> ring
  have hQ : (∑ s : Fin m, ∑ r : Fin m, if s < r then w r else 0)
      = (∑ s : Fin m, ∑ r : Fin m, if r < s then w s else 0) := by
    rw [Finset.sum_comm]
  have hcombine : ∀ s r : Fin m,
      (if s < r then w s else (0 : ℝ)) + (if r < s then w s else 0)
        = if s ≠ r then w s else 0 := by
    intro s r
    by_cases h : s < r
    · have hne : s ≠ r := ne_of_lt h
      have hnot : ¬ r < s := not_lt_of_gt h
      simp [h, hne, hnot]
    · by_cases h2 : r < s
      · have hne : s ≠ r := ne_of_gt h2
        simp [h, h2, hne]
      · have heq : s = r := le_antisymm (le_of_not_gt h2) (le_of_not_gt h)
        subst r
        simp
  have hinner : ∀ s : Fin m,
      (∑ r : Fin m, if s ≠ r then w s else (0 : ℝ))
        = ((m : ℝ) - 1) * w s := by
    intro s
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun r : Fin m => s ≠ r)).card = m - 1 := by
      have hset : Finset.univ.filter (fun r : Fin m => s ≠ r) = Finset.univ.erase s := by
        ext r
        simp [eq_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hm1 : 1 ≤ m := by
      have hs := s.isLt
      omega
    rw [Nat.cast_sub hm1]
    norm_num
  calc
    (∑ s : Fin m, ∑ r : Fin m, if s < r then w s + w r else 0)
        = (∑ s : Fin m, ∑ r : Fin m, if s < r then w s else 0)
          + (∑ s : Fin m, ∑ r : Fin m, if s < r then w r else 0) := by
            simp_rw [hsplit, Finset.sum_add_distrib]
    _ = (∑ s : Fin m, ∑ r : Fin m, if s < r then w s else 0)
          + (∑ s : Fin m, ∑ r : Fin m, if r < s then w s else 0) := by
            rw [hQ]
    _ = ∑ s : Fin m, ∑ r : Fin m, if s ≠ r then w s else 0 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro s _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro r _
            exact hcombine s r
    _ = ∑ s : Fin m, ((m : ℝ) - 1) * w s := by
            apply Finset.sum_congr rfl
            intro s _
            exact hinner s
    _ = ((m : ℝ) - 1) * ∑ s : Fin m, w s := by
            rw [Finset.mul_sum]

end PairSumIdentities

section TotalVariance

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma Acoef_cast {k : ℕ} (hk : 1 ≤ k) :
    (Acoef k : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  unfold Acoef
  have hd : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  rw [Nat.cast_div hd (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
  rw [Nat.cast_mul, Nat.cast_sub hk]
  norm_num

noncomputable def layerS (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) : ℝ :=
  layerD0 hk μ R + layerD1 hk μ R

noncomputable def layerT (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) : ℝ :=
  layerS hk μ R - (Acoef k : ℝ) * h

noncomputable def layerA0 (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) : ℝ :=
  layerD0 hk μ R - ((k - 1 : ℕ) : ℝ) * h

noncomputable def layerV (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) : ℝ :=
  (∑ s : Fin (k - 1), layerW hk μ R s h)
    + ∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
        if s < r then layerU hk μ R s r h else 0

lemma sum_a_eq_layerA0 (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) :
    (∑ s : Fin (k - 1),
        (delta μ R (layerPos hk s) (layerSuccPos hk s) - h))
      = layerA0 hk μ R h := by
  unfold layerA0 layerD0
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul]


end TotalVariance

end UniformTuran
