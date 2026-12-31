import MathPaper.UniformTuran.Statements
import MathPaper.UniformTuran.OddWeightOpt
import MathPaper.UniformTuran.DualDP
import MathPaper.UniformTuran.AlgebraicDegree
import MathPaper.UniformTuran.CountingRecurrence
import MathPaper.UniformTuran.ForestPolynomialExtend
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Corollary 1.2 (`cor:loss`) and DP polynomiality consequences

This file proves:
1. The binomial-type identities `Pj_add` and `Pj_add_weighted` for `Pj k`.
2. `eq_loss`: `G(1) = B_k(q) - D q^{-4} + O_k(q^{-5})`.
3. `deriv_Gk_one_expansion`: `G'(1) = -4 D q^{-4} + O_k(q^{-5})`.
4. `deriv2_Gk_expansion`: `G''(x) = -6 A q^{-2} + O_k(q^{-3})` uniformly on `[1/2, 3/2]`.
5. `eq_xstar`: `x_* = 1 - a_k q^{-2} + O_k(q^{-3})`, where `a_k = (k-2)(k-3)/6`.
6. `eq_gain`: `G(x_*) = G(1) + 3 A a_k^2 q^{-6} + O_k(q^{-7})`.
7. `eq_asymptotic_Bk`: 4-term expansion of `B_k(q)` in `h = 1/q`.
8. `cor_loss`: Corollary 1.2 of the paper.
9. `dualDPColorFunction_not_eventually_polynomial` and
   `odd_density_strictly_gt_dualDP_normalized`.
-/

namespace UniformTuran

open Finset Polynomial

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Definitions and `PjPoly` -/

/-- `a_k = (k - 2) * (k - 3) / 6`. -/
noncomputable def ak (k : ℕ) : ℝ := ((k : ℝ) - 2) * ((k : ℝ) - 3) / 6

/-- The polynomial `P_k(X)` over `ℝ`. -/
noncomputable def PjPoly (k : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (Nat.stirlingSecond k i : ℝ) *
      ∏ s ∈ Finset.range i, (Polynomial.X - Polynomial.C (2 * (s : ℝ)))

lemma eval_PjPoly (k : ℕ) (y : ℝ) : (PjPoly k).eval y = Pj k y := by
  unfold PjPoly Pj
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]

/-! ### Section 2: Binomial-type identities for `Pj` -/

private def flipInv {a : ℕ} : Fin a × Bool → Fin a × Bool :=
  fun z => (z.1, !z.2)

private lemma flipInv_involutive {a : ℕ} : Function.Involutive (@flipInv a) := by
  intro ⟨x, c⟩; simp [flipInv]

private lemma flipInv_fixedPointFree {a : ℕ} : ∀ z : Fin a × Bool, flipInv z ≠ z := by
  intro ⟨x, c⟩ h; cases c <;> simp [flipInv] at h

private def sumInv {a b : ℕ} : (Fin a × Bool) ⊕ (Fin b × Bool) → (Fin a × Bool) ⊕ (Fin b × Bool) :=
  Sum.map flipInv flipInv

private lemma sumInv_involutive {a b : ℕ} : Function.Involutive (@sumInv a b) := by
  intro z; cases z <;> simp [sumInv, flipInv]

private lemma sumInv_fixedPointFree {a b : ℕ} :
    ∀ z : (Fin a × Bool) ⊕ (Fin b × Bool), sumInv z ≠ z := by
  intro z h; cases z with
  | inl y => exact flipInv_fixedPointFree y (Sum.inl.inj h)
  | inr y => exact flipInv_fixedPointFree y (Sum.inr.inj h)

private lemma card_pAvoidWords_flipInv {a k : ℕ} (ha : k ≤ a) :
    ((pAvoidWords (@flipInv a) k).card : ℝ) = Pj k (2 * (a : ℝ)) := by
  have hcard : Fintype.card (Fin a × Bool) = 2 * a := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have h := card_pAvoidWords_eq_Pj (@flipInv_involutive a) (@flipInv_fixedPointFree a)
    (k := k) (by omega)
  rw [hcard] at h
  simpa [Nat.cast_mul, Nat.cast_ofNat] using h

private lemma card_pAvoidWords_sumInv {a b k : ℕ} (hab : k ≤ a + b) :
    ((pAvoidWords (@sumInv a b) k).card : ℝ) = Pj k (2 * (a : ℝ) + 2 * (b : ℝ)) := by
  have hcard : Fintype.card ((Fin a × Bool) ⊕ (Fin b × Bool)) = 2 * a + 2 * b := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have h := card_pAvoidWords_eq_Pj (@sumInv_involutive a b) (@sumInv_fixedPointFree a b)
    (k := k) (by omega)
  rw [hcard] at h
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

private noncomputable def combineSumWord {a b k j : ℕ} (S : Finset (Fin k))
    (hj : S.card = j) (hjc : Sᶜ.card = k - j)
    (u : Fin j → Fin b × Bool) (v : Fin (k - j) → Fin a × Bool) :
    Fin k → (Fin a × Bool) ⊕ (Fin b × Bool) :=
  fun i =>
    if h : i ∈ S then Sum.inr (u ((S.orderIsoOfFin hj).symm ⟨i, h⟩))
    else Sum.inl (v ((Sᶜ.orderIsoOfFin hjc).symm ⟨i, Finset.mem_compl.mpr h⟩))

private def getInr {α β : Type*} : ∀ z : α ⊕ β, z.isRight = true → β
  | Sum.inr y, _ => y
  | Sum.inl _, h => absurd h (by simp)

private def getInl {α β : Type*} : ∀ z : α ⊕ β, z.isLeft = true → α
  | Sum.inl x, _ => x
  | Sum.inr _, h => absurd h (by simp)

private lemma sum_eq_inr_getInr {α β : Type*} :
    ∀ (z : α ⊕ β) (h : z.isRight = true), z = Sum.inr (getInr z h)
  | Sum.inr _, _ => rfl
  | Sum.inl _, h => absurd h (by simp)

private lemma sum_eq_inl_getInl {α β : Type*} :
    ∀ (z : α ⊕ β) (h : z.isLeft = true), z = Sum.inl (getInl z h)
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => absurd h (by simp)

private lemma card_pAvoidWithSet {a b k j : ℕ} (S : Finset (Fin k)) (hj : S.card = j) :
    ((pAvoidWords (@sumInv a b) k).filter
        (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card
      = (pAvoidWords (@flipInv b) j).card * (pAvoidWords (@flipInv a) (k - j)).card := by
  have hjc : Sᶜ.card = k - j := by
    rw [Finset.card_compl, Fintype.card_fin, hj]
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ => combineSumWord S hj hjc p.1 p.2) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    rw [Finset.mem_product, mem_pAvoidWords, mem_pAvoidWords] at hp
    rw [Finset.mem_filter, mem_pAvoidWords]
    refine ⟨?_, ?_⟩
    · intro i1 i2 hlt
      unfold combineSumWord sumInv
      by_cases h1 : i1 ∈ S <;> by_cases h2 : i2 ∈ S
      · simp only [dif_pos h1, dif_pos h2, Sum.map_inr, ne_eq, Sum.inr.injEq]
        have hlt' : (S.orderIsoOfFin hj).symm ⟨i1, h1⟩ < (S.orderIsoOfFin hj).symm ⟨i2, h2⟩ :=
          (S.orderIsoOfFin hj).symm.lt_iff_lt.mpr hlt
        exact hp.1 _ _ hlt'
      · simp [h1, h2]
      · simp [h1, h2]
      · simp only [dif_neg h1, dif_neg h2, Sum.map_inl, ne_eq, Sum.inl.injEq]
        have hlt' : (Sᶜ.orderIsoOfFin hjc).symm ⟨i1, Finset.mem_compl.mpr h1⟩
            < (Sᶜ.orderIsoOfFin hjc).symm ⟨i2, Finset.mem_compl.mpr h2⟩ :=
          (Sᶜ.orderIsoOfFin hjc).symm.lt_iff_lt.mpr hlt
        exact hp.2 _ _ hlt'
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, combineSumWord]
      by_cases hi : i ∈ S <;> simp [hi]
  · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq
    have hu : u1 = u2 := by
      funext r
      have hi : ((S.orderIsoOfFin hj r : Fin k)) ∈ S := (S.orderIsoOfFin hj r).2
      have h := congrFun heq (S.orderIsoOfFin hj r)
      simp only [combineSumWord, dif_pos hi, Sum.inr.injEq] at h
      have hsym : (S.orderIsoOfFin hj).symm ⟨(S.orderIsoOfFin hj r).val, hi⟩ = r :=
        (S.orderIsoOfFin hj).symm_apply_apply r
      change u1 ((S.orderIsoOfFin hj).symm ⟨(S.orderIsoOfFin hj r).val, hi⟩)
          = u2 ((S.orderIsoOfFin hj).symm ⟨(S.orderIsoOfFin hj r).val, hi⟩) at h
      rw [hsym] at h; exact h
    have hv : v1 = v2 := by
      funext r
      have hi : ((Sᶜ.orderIsoOfFin hjc r : Fin k)) ∉ S :=
        Finset.mem_compl.mp (Sᶜ.orderIsoOfFin hjc r).2
      have h := congrFun heq (Sᶜ.orderIsoOfFin hjc r)
      simp only [combineSumWord, dif_neg hi, Sum.inl.injEq] at h
      have hsym : (Sᶜ.orderIsoOfFin hjc).symm ⟨(Sᶜ.orderIsoOfFin hjc r).val,
          Finset.mem_compl.mpr hi⟩ = r :=
        (Sᶜ.orderIsoOfFin hjc).symm_apply_apply r
      change v1 ((Sᶜ.orderIsoOfFin hjc).symm ⟨(Sᶜ.orderIsoOfFin hjc r).val,
          Finset.mem_compl.mpr hi⟩)
          = v2 ((Sᶜ.orderIsoOfFin hjc).symm ⟨(Sᶜ.orderIsoOfFin hjc r).val,
          Finset.mem_compl.mpr hi⟩) at h
      rw [hsym] at h; exact h
    exact Prod.ext hu hv
  · intro w hw
    rw [Finset.mem_filter, mem_pAvoidWords] at hw
    obtain ⟨hwPA, hwS⟩ := hw
    have hmem_isRight : ∀ i : Fin k, (w i).isRight = true ↔ i ∈ S := fun i => by
      have := Finset.ext_iff.mp hwS i
      simpa [Finset.mem_filter] using this
    have hmem_isLeft : ∀ i : Fin k, (w i).isLeft = true ↔ i ∉ S := fun i => by
      rw [← hmem_isRight i]
      cases hwi : w i <;> simp
    let u : Fin j → Fin b × Bool := fun r =>
      getInr (w (S.orderIsoOfFin hj r).val) ((hmem_isRight _).mpr (S.orderIsoOfFin hj r).2)
    let v : Fin (k - j) → Fin a × Bool := fun r =>
      getInl (w (Sᶜ.orderIsoOfFin hjc r).val)
        ((hmem_isLeft _).mpr (Finset.mem_compl.mp (Sᶜ.orderIsoOfFin hjc r).2))
    have hu_eq : ∀ r : Fin j, w (S.orderIsoOfFin hj r).val = Sum.inr (u r) :=
      fun r => sum_eq_inr_getInr _ _
    have hv_eq : ∀ r : Fin (k - j), w (Sᶜ.orderIsoOfFin hjc r).val = Sum.inl (v r) :=
      fun r => sum_eq_inl_getInl _ _
    refine ⟨⟨u, v⟩, ?_, ?_⟩
    · rw [Finset.mem_product, mem_pAvoidWords, mem_pAvoidWords]
      constructor
      · intro r1 r2 hlt heq
        have hlt' : (S.orderIsoOfFin hj r1).val < (S.orderIsoOfFin hj r2).val :=
          (S.orderIsoOfFin hj).lt_iff_lt.mpr hlt
        have hbad := hwPA _ _ hlt'
        rw [hu_eq r1, hu_eq r2] at hbad
        exact hbad (congrArg Sum.inr heq)
      · intro r1 r2 hlt heq
        have hlt' : (Sᶜ.orderIsoOfFin hjc r1).val < (Sᶜ.orderIsoOfFin hjc r2).val :=
          (Sᶜ.orderIsoOfFin hjc).lt_iff_lt.mpr hlt
        have hbad := hwPA _ _ hlt'
        rw [hv_eq r1, hv_eq r2] at hbad
        exact hbad (congrArg Sum.inl heq)
    · funext i
      unfold combineSumWord
      by_cases hi : i ∈ S
      · simp only [dif_pos hi]
        have := hu_eq ((S.orderIsoOfFin hj).symm ⟨i, hi⟩)
        simpa using this.symm
      · simp only [dif_neg hi]
        have := hv_eq ((Sᶜ.orderIsoOfFin hjc).symm ⟨i, Finset.mem_compl.mpr hi⟩)
        simpa using this.symm

private lemma Pj_add_nat {a b k : ℕ} (ha : k ≤ a) (hb : k ≤ b) :
    Pj k (2 * (a : ℝ) + 2 * (b : ℝ))
      = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * Pj j (2 * (b : ℝ)) * Pj (k - j) (2 * (a : ℝ)) := by
  have hpart : (pAvoidWords (@sumInv a b) k).card
      = ∑ S : Finset (Fin k),
          ((pAvoidWords (@sumInv a b) k).filter
            (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card := by
    symm
    rw [← Finset.card_biUnion]
    · congr 1; ext w; simp
    · intro S1 _ S2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro w h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hgroup : (pAvoidWords (@sumInv a b) k).card
      = ∑ j ∈ Finset.range (k + 1),
          Nat.choose k j * (pAvoidWords (@flipInv b) j).card * (pAvoidWords (@flipInv a) (k - j)).card := by
    rw [hpart]
    have hby : ∑ S : Finset (Fin k),
          ((pAvoidWords (@sumInv a b) k).filter
            (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card
        = ∑ j ∈ Finset.range (k + 1),
            ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card = j),
              ((pAvoidWords (@sumInv a b) k).filter
                (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext S
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          Finset.mem_powerset, Finset.subset_univ, true_and, true_iff]
        exact ⟨S.card, by
          have := Finset.card_le_univ S; simp [Fintype.card_fin] at this; omega, rfl⟩
      · intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro S h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hby]
    apply Finset.sum_congr rfl; intro j _
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card = j),
        ((pAvoidWords (@sumInv a b) k).filter
          (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card
          = (pAvoidWords (@flipInv b) j).card * (pAvoidWords (@flipInv a) (k - j)).card :=
      fun S hS => card_pAvoidWithSet S (Finset.mem_filter.mp hS).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcard_pc : ((Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card = j)).card
        = Nat.choose k j := by
      have : (Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card = j)
          = (Finset.univ : Finset (Fin k)).powersetCard j := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_pc]; ring
  have hR := congrArg (fun n : ℕ => (n : ℝ)) hgroup
  rw [card_pAvoidWords_sumInv (by omega : k ≤ a + b)] at hR
  rw [hR, Nat.cast_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.cast_mul, Nat.cast_mul, card_pAvoidWords_flipInv (by omega : j ≤ b),
      card_pAvoidWords_flipInv (by omega : k - j ≤ a)]

private def sumFlipEquiv (a b : ℕ) :
    (Fin a × Bool) ⊕ (Fin b × Bool) ≃ Fin (a + b) × Bool :=
  (Equiv.sumProdDistrib (Fin a) (Fin b) Bool).symm.trans
    (finSumFinEquiv.prodCongr (Equiv.refl Bool))

private lemma sumFlipEquiv_conj {a b : ℕ} (z : (Fin a × Bool) ⊕ (Fin b × Bool)) :
    sumFlipEquiv a b (sumInv z) = flipInv (sumFlipEquiv a b z) := by
  cases z <;> rfl

private def colorAut {m : ℕ} (z1 z2 : Fin m × Bool) : (Fin m × Bool) ≃ (Fin m × Bool) where
  toFun z := (Equiv.swap z1.1 z2.1 z.1, xor z.2 (xor z1.2 z2.2))
  invFun z := (Equiv.swap z1.1 z2.1 z.1, xor z.2 (xor z1.2 z2.2))
  left_inv := fun ⟨x, c⟩ => by
    simp only [Equiv.swap_apply_self]
    refine Prod.ext rfl ?_
    cases c <;> cases z1.2 <;> cases z2.2 <;> rfl
  right_inv := fun ⟨x, c⟩ => by
    simp only [Equiv.swap_apply_self]
    refine Prod.ext rfl ?_
    cases c <;> cases z1.2 <;> cases z2.2 <;> rfl

private lemma colorAut_apply {m : ℕ} (z1 z2 : Fin m × Bool) :
    colorAut z1 z2 z1 = z2 := by
  refine Prod.ext (Equiv.swap_apply_left z1.1 z2.1) ?_
  dsimp [colorAut]
  cases z1.2 <;> cases z2.2 <;> rfl

private lemma colorAut_conj {m : ℕ} (z1 z2 z : Fin m × Bool) :
    colorAut z1 z2 (flipInv z) = flipInv (colorAut z1 z2 z) := by
  refine Prod.ext rfl ?_
  dsimp [colorAut, flipInv]
  cases z.2 <;> cases z1.2 <;> cases z2.2 <;> rfl

private lemma card_fix_sumInv_indep {a b k : ℕ} (i : Fin k)
    (z1 z2 : (Fin a × Bool) ⊕ (Fin b × Bool)) :
    ((pAvoidWords (@sumInv a b) k).filter (fun w => w i = z1)).card
      = ((pAvoidWords (@sumInv a b) k).filter (fun w => w i = z2)).card := by
  let e := sumFlipEquiv a b
  let φ : ((Fin a × Bool) ⊕ (Fin b × Bool)) ≃ ((Fin a × Bool) ⊕ (Fin b × Bool)) :=
    (e.trans (colorAut (e z1) (e z2))).trans e.symm
  have hφ_z : φ z1 = z2 := by
    simp [φ, colorAut_apply]
  have hφ_conj : ∀ z, φ (sumInv z) = sumInv (φ z) := fun z => by
    dsimp [φ]
    rw [sumFlipEquiv_conj, colorAut_conj]
    have hinv : ∀ y, e.symm (flipInv y) = sumInv (e.symm y) := fun y =>
      e.injective (by rw [e.apply_symm_apply, sumFlipEquiv_conj, e.apply_symm_apply])
    exact hinv _
  refine Finset.card_bij (fun w _ j => φ (w j)) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter, mem_pAvoidWords] at hw ⊢
    refine ⟨?_, by dsimp only; rw [hw.2, hφ_z]⟩
    intro i1 i2 hlt heq
    rw [← hφ_conj] at heq
    exact hw.1 i1 i2 hlt (φ.injective heq)
  · intro w1 _ w2 _ heq
    funext j; exact φ.injective (congrFun heq j)
  · intro w hw
    rw [Finset.mem_filter, mem_pAvoidWords] at hw
    refine ⟨fun j => φ.symm (w j), ?_, funext fun j => φ.apply_symm_apply _⟩
    rw [Finset.mem_filter, mem_pAvoidWords]
    refine ⟨?_, by dsimp only; rw [hw.2]; exact φ.symm_apply_eq.mpr hφ_z.symm⟩
    intro i1 i2 hlt heq
    have h1 := congrArg φ heq
    rw [φ.apply_symm_apply, hφ_conj, φ.apply_symm_apply] at h1
    exact hw.1 i1 i2 hlt h1

private lemma Pj_add_weighted_nat {a b k : ℕ} (ha : k ≤ a) (hb : k ≤ b) :
    (2 * (a : ℝ) + 2 * (b : ℝ))
      * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (j : ℝ) * Pj j (2 * (b : ℝ)) * Pj (k - j) (2 * (a : ℝ))
      = (k : ℝ) * (2 * (b : ℝ)) * Pj k (2 * (a : ℝ) + 2 * (b : ℝ)) := by
  let γ := (Fin a × Bool) ⊕ (Fin b × Bool)
  have hcardγ : Fintype.card γ = 2 * a + 2 * b := by
    simp [γ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hcardR : (Finset.univ.filter (fun z : γ => z.isRight)).card = 2 * b := by
    have : (Finset.univ.filter (fun z : γ => z.isRight))
        = (Finset.univ : Finset (Fin b × Bool)).image Sum.inr := by
      ext z; cases z <;> simp
    rw [this, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  -- Left-hand side: group the double count by support `S`
  have hlhs_nat : ∑ w ∈ pAvoidWords (@sumInv a b) k,
        (Finset.univ.filter (fun i : Fin k => (w i).isRight)).card
      = ∑ j ∈ Finset.range (k + 1),
          Nat.choose k j * j * (pAvoidWords (@flipInv b) j).card
            * (pAvoidWords (@flipInv a) (k - j)).card := by
    have hby : ∑ w ∈ pAvoidWords (@sumInv a b) k,
          (Finset.univ.filter (fun i : Fin k => (w i).isRight)).card
        = ∑ S : Finset (Fin k),
            S.card * ((pAvoidWords (@sumInv a b) k).filter
              (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card := by
      symm
      trans ∑ S : Finset (Fin k),
          ∑ w ∈ (pAvoidWords (@sumInv a b) k).filter
            (fun w => Finset.univ.filter (fun i => (w i).isRight) = S),
            (Finset.univ.filter (fun i : Fin k => (w i).isRight)).card
      · apply Finset.sum_congr rfl; intro S _
        rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]),
            Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [← Finset.sum_biUnion]
        · congr 1; ext w; simp
        · intro S1 _ S2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro w h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hby]
    have hbyj : ∑ S : Finset (Fin k),
          S.card * ((pAvoidWords (@sumInv a b) k).filter
            (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card
        = ∑ j ∈ Finset.range (k + 1),
            ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card = j),
              S.card * ((pAvoidWords (@sumInv a b) k).filter
                (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext S
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          Finset.mem_powerset, Finset.subset_univ, true_and, true_iff]
        exact ⟨S.card, by
          have := Finset.card_le_univ S; simp [Fintype.card_fin] at this; omega, rfl⟩
      · intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro S h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hbyj]
    apply Finset.sum_congr rfl; intro j _
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card = j),
        S.card * ((pAvoidWords (@sumInv a b) k).filter
          (fun w => Finset.univ.filter (fun i => (w i).isRight) = S)).card
          = j * ((pAvoidWords (@flipInv b) j).card * (pAvoidWords (@flipInv a) (k - j)).card) :=
      fun S hS => by
        have hSc := (Finset.mem_filter.mp hS).2
        rw [hSc, card_pAvoidWithSet S hSc]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcard_pc : ((Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card = j)).card
        = Nat.choose k j := by
      have : (Finset.univ : Finset (Fin k)).powerset.filter (fun S => S.card = j)
          = (Finset.univ : Finset (Fin k)).powersetCard j := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_pc]; ring
  -- Right-hand side: swap sums and use color transitivity
  have hrhs_nat : (2 * a + 2 * b)
      * ∑ w ∈ pAvoidWords (@sumInv a b) k,
          (Finset.univ.filter (fun i : Fin k => (w i).isRight)).card
      = k * (2 * b) * (pAvoidWords (@sumInv a b) k).card := by
    by_cases hγ : IsEmpty γ
    · have : Fintype.card γ = 0 := Fintype.card_eq_zero
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; simp
    · rw [not_isEmpty_iff] at hγ
      obtain ⟨z0⟩ := hγ
      have hswap : ∑ w ∈ pAvoidWords (@sumInv a b) k,
            (Finset.univ.filter (fun i : Fin k => (w i).isRight)).card
          = ∑ i : Fin k, ∑ z ∈ Finset.univ.filter (fun z : γ => z.isRight),
              ((pAvoidWords (@sumInv a b) k).filter (fun w => w i = z)).card := by
        trans ∑ w ∈ pAvoidWords (@sumInv a b) k,
            ∑ i : Fin k, if (w i).isRight then 1 else 0
        · apply Finset.sum_congr rfl; intro w _; rw [Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        calc ∑ w ∈ pAvoidWords (@sumInv a b) k, (if (w i).isRight = true then 1 else 0)
            = ∑ w ∈ pAvoidWords (@sumInv a b) k,
                ∑ z ∈ Finset.univ.filter (fun z : γ => z.isRight),
                  (if w i = z then 1 else 0) := by
              apply Finset.sum_congr rfl; intro w _
              rw [Finset.sum_ite_eq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          _ = ∑ z ∈ Finset.univ.filter (fun z : γ => z.isRight),
                ∑ w ∈ pAvoidWords (@sumInv a b) k, (if w i = z then 1 else 0) :=
              Finset.sum_comm
          _ = ∑ z ∈ Finset.univ.filter (fun z : γ => z.isRight),
                ((pAvoidWords (@sumInv a b) k).filter (fun w => w i = z)).card := by
              apply Finset.sum_congr rfl; intro z _; rw [← Finset.card_filter]
      have htot : ∀ i : Fin k,
          (2 * a + 2 * b) * ((pAvoidWords (@sumInv a b) k).filter (fun w => w i = z0)).card
            = (pAvoidWords (@sumInv a b) k).card := fun i => by
        rw [← hcardγ, ← Finset.card_univ]
        trans ∑ z : γ, ((pAvoidWords (@sumInv a b) k).filter (fun w => w i = z)).card
        · rw [Finset.sum_congr rfl (fun z _ => card_fix_sumInv_indep i z z0),
              Finset.sum_const, smul_eq_mul]
        · rw [← Finset.card_biUnion]
          · congr 1; ext w; simp
          · intro z1 _ z2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro w h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hswap, Finset.mul_sum]
      calc ∑ i : Fin k, (2 * a + 2 * b) * ∑ z ∈ Finset.univ.filter (fun z : γ => z.isRight),
              ((pAvoidWords (@sumInv a b) k).filter (fun w => w i = z)).card
          = ∑ i : Fin k, (2 * b) * ((2 * a + 2 * b)
              * ((pAvoidWords (@sumInv a b) k).filter (fun w => w i = z0)).card) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_congr rfl (fun z _ => card_fix_sumInv_indep i z z0),
                Finset.sum_const, smul_eq_mul, hcardR]; ring
        _ = ∑ _i : Fin k, (2 * b) * (pAvoidWords (@sumInv a b) k).card := by
            apply Finset.sum_congr rfl; intro i _; rw [htot i]
        _ = k * (2 * b) * (pAvoidWords (@sumInv a b) k).card := by
            simp [Finset.sum_const, mul_assoc]
  rw [hlhs_nat] at hrhs_nat
  have hR := congrArg (fun n : ℕ => (n : ℝ)) hrhs_nat
  push_cast at hR
  rw [card_pAvoidWords_sumInv (by omega : k ≤ a + b)] at hR
  rw [← hR]
  congr 1
  apply Finset.sum_congr rfl; intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [card_pAvoidWords_flipInv (by omega : j ≤ b),
      card_pAvoidWords_flipInv (by omega : k - j ≤ a)]

private lemma poly_eq_of_even_ge {P Q : Polynomial ℝ} (k : ℕ)
    (h : ∀ n : ℕ, P.eval (2 * ((n + k : ℕ) : ℝ)) = Q.eval (2 * ((n + k : ℕ) : ℝ))) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f : ℕ → ℝ := fun n => 2 * ((n + k : ℕ) : ℝ)
  have hinj : Function.Injective f := fun n m heq => by
    have : ((n + k : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) := by dsimp [f] at heq; linarith
    have : n + k = m + k := by exact_mod_cast this
    omega
  exact Set.infinite_of_injective_forall_mem hinj fun n => h n

/-- Binomial-type addition formula for `Pj`:
`P_k(x + y) = ∑_{j=0}^k C(k, j) P_j(y) P_{k-j}(x)`. -/
theorem Pj_add (k : ℕ) (x y : ℝ) :
    Pj k (x + y) = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * Pj j y * Pj (k - j) x := by
  -- Step 1: fix `y = 2 * (m + k)` and extend over `x : ℝ`.
  have hstep1 : ∀ m : ℕ, ∀ x' : ℝ,
      Pj k (x' + 2 * ((m + k : ℕ) : ℝ))
        = ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * Pj j (2 * ((m + k : ℕ) : ℝ)) * Pj (k - j) x' := by
    intro m
    let y0 : ℝ := 2 * ((m + k : ℕ) : ℝ)
    let P : Polynomial ℝ := (PjPoly k).comp (Polynomial.X + Polynomial.C y0)
    let Q : Polynomial ℝ := ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((Nat.choose k j : ℝ) * Pj j y0) * PjPoly (k - j)
    have hPQ : P = Q := poly_eq_of_even_ge k fun n => by
      simp only [P, Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_PjPoly]
      exact Pj_add_nat (by omega : k ≤ n + k) (by omega : k ≤ m + k)
    intro x'
    have hval := congrArg (Polynomial.eval x') hPQ
    dsimp only [P, Q, y0] at hval
    simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_PjPoly] using hval
  -- Step 2: fix `x` and extend over `y : ℝ`.
  let P2 : Polynomial ℝ := (PjPoly k).comp (Polynomial.C x + Polynomial.X)
  let Q2 : Polynomial ℝ := ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((Nat.choose k j : ℝ) * Pj (k - j) x) * PjPoly j
  have hPQ2 : P2 = Q2 := poly_eq_of_even_ge k fun m => by
    simp only [P2, Q2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_PjPoly]
    rw [hstep1 m x]
    apply Finset.sum_congr rfl; intro j _; ring
  have := congrArg (Polynomial.eval y) hPQ2
  simp only [P2, Q2, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_PjPoly] at this
  rw [this]
  apply Finset.sum_congr rfl; intro j _; ring

/-- Weighted binomial-type identity for `Pj`:
`(x + y) ∑_{j=0}^k C(k, j) j P_j(y) P_{k-j}(x) = k y P_k(x + y)`. -/
theorem Pj_add_weighted (k : ℕ) (x y : ℝ) :
    (x + y) * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (j : ℝ) * Pj j y * Pj (k - j) x
      = (k : ℝ) * y * Pj k (x + y) := by
  have hstep1 : ∀ m : ℕ, ∀ x' : ℝ,
      (x' + 2 * ((m + k : ℕ) : ℝ)) * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (j : ℝ) * Pj j (2 * ((m + k : ℕ) : ℝ)) * Pj (k - j) x'
        = (k : ℝ) * (2 * ((m + k : ℕ) : ℝ)) * Pj k (x' + 2 * ((m + k : ℕ) : ℝ)) := by
    intro m
    let y0 : ℝ := 2 * ((m + k : ℕ) : ℝ)
    let P : Polynomial ℝ := (Polynomial.X + Polynomial.C y0) *
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k j : ℝ) * (j : ℝ) * Pj j y0) * PjPoly (k - j)
    let Q : Polynomial ℝ := Polynomial.C ((k : ℝ) * y0) *
      (PjPoly k).comp (Polynomial.X + Polynomial.C y0)
    have hPQ : P = Q := poly_eq_of_even_ge k fun n => by
      simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_comp, eval_PjPoly]
      exact Pj_add_weighted_nat (by omega : k ≤ n + k) (by omega : k ≤ m + k)
    intro x'
    have hval := congrArg (Polynomial.eval x') hPQ
    dsimp only [P, Q, y0] at hval
    simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_comp, eval_PjPoly] using hval
  let P2 : Polynomial ℝ := (Polynomial.C x + Polynomial.X) *
    ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((Nat.choose k j : ℝ) * (j : ℝ) * Pj (k - j) x) * PjPoly j
  let Q2 : Polynomial ℝ := Polynomial.C (k : ℝ) * Polynomial.X *
    (PjPoly k).comp (Polynomial.C x + Polynomial.X)
  have hPQ2 : P2 = Q2 := poly_eq_of_even_ge k fun m => by
    simp only [P2, Q2, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_comp, eval_PjPoly]
    rw [show ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (j : ℝ) * Pj (k - j) x * Pj j (2 * ((m + k : ℕ) : ℝ))
      = ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (j : ℝ) * Pj j (2 * ((m + k : ℕ) : ℝ)) * Pj (k - j) x
      from Finset.sum_congr rfl fun j _ => by ring]
    exact hstep1 m x
  have := congrArg (Polynomial.eval y) hPQ2
  simp only [P2, Q2, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_comp, eval_PjPoly] at this
  rw [← this]; congr 1
  apply Finset.sum_congr rfl; intro j _; ring

/-! ### Section 3: Exact comparison at `x = 1` (`eq:loss` and `G'(1)`) -/

private lemma exWeight_sub_Pj3_eq_zero {j : ℕ} (hj : j ≤ 3) : exWeight j - Pj j 3 = 0 := by
  interval_cases j
  · rw [Pj_eq_0]; norm_num [exWeight]
  · rw [Pj_eq_1]; norm_num [exWeight]
  · rw [Pj_eq_2]; norm_num [exWeight]
  · rw [Pj_eq_3]; norm_num [exWeight]

private lemma exWeight_sub_Pj3_four : exWeight 4 - Pj 4 3 = -3 := by
  rw [Pj_eq_4]; norm_num [exWeight]

private lemma Bk_eq_Pj_div (k q : ℕ) : Bk k q = Pj k (q : ℝ) / (q : ℝ) ^ k := by
  unfold Bk bk
  rw [inv_inv, div_eq_mul_inv, inv_pow, mul_comm]

private lemma Gk_one_eq_Wk_div (k q : ℕ) : Gk k q 1 = Wk k q 1 / (q : ℝ) ^ k := by
  unfold Gk; norm_num

private lemma abs_Bk_le_M (m n : ℕ) (hn : 1 ≤ n) :
    |Bk m n| ≤ 1 + (Acoef m : ℝ) + (2 : ℝ) ^ Acoef m := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 := abs_Bk_sub_one_sub_Acoef_le m n hn
  have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
  have hsq : ((n : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith only [hinv_nn, hinv_le1]
  have htri := abs_sub_abs_le_abs_sub (Bk m n) (1 - (Acoef m : ℝ) * (n : ℝ)⁻¹)
  have h2 : |1 - (Acoef m : ℝ) * (n : ℝ)⁻¹| ≤ 1 + (Acoef m : ℝ) := by
    have := abs_sub (1 : ℝ) ((Acoef m : ℝ) * (n : ℝ)⁻¹)
    rw [abs_one, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hinv_nn)] at this
    nlinarith only [this, hinv_le1, (Nat.cast_nonneg (Acoef m) : (0 : ℝ) ≤ Acoef m)]
  have h3 : (2 : ℝ) ^ Acoef m * ((n : ℝ)⁻¹) ^ 2 ≤ (2 : ℝ) ^ Acoef m :=
    mul_le_of_le_one_right (by positivity) hsq
  linarith only [htri, h1, h2, h3]

private lemma abs_one_sub_pow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    |(1 - t) ^ m - 1| ≤ (m : ℝ) * t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow0 : 0 ≤ (1 - t) ^ m := pow_nonneg (by linarith) m
    have hpow1 : (1 - t) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [show (1 - t) ^ (m + 1) - 1 = ((1 - t) ^ m - 1) - t * (1 - t) ^ m by rw [pow_succ]; ring]
    have h1 := abs_sub ((1 - t) ^ m - 1) (t * (1 - t) ^ m)
    rw [abs_of_nonneg (mul_nonneg ht0 hpow0)] at h1
    have h2 : t * (1 - t) ^ m ≤ t := mul_le_of_le_one_right ht0 hpow1
    push_cast; linarith only [h1, ih, h2]

private lemma abs_ratio_Bk_sub_one_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 4 ≤ q →
      |(((q : ℝ) - 3) / (q : ℝ)) ^ m * Bk m (q - 3) - 1| ≤ C * (q : ℝ)⁻¹ := by
  let CB : ℝ := 4 * ((Acoef m : ℝ) + (2 : ℝ) ^ Acoef m)
  refine ⟨3 * (m : ℝ) + CB, by unfold CB; positivity, fun q hq => ?_⟩
  have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq3_pos : (0 : ℝ) < ((q - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 3)
  have hcast : (q : ℝ) - 3 = ((q - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ q)]; norm_num
  have ht_eq : ((q : ℝ) - 3) / (q : ℝ) = 1 - 3 * (q : ℝ)⁻¹ := by
    field_simp [hqpos.ne']
  have h3h_nn : 0 ≤ 3 * (q : ℝ)⁻¹ := by positivity
  have h3h_le1 : 3 * (q : ℝ)⁻¹ ≤ 1 := by
    rw [show 3 * (q : ℝ)⁻¹ = 3 / (q : ℝ) by ring, div_le_one hqpos]; linarith
  have hpow_err : |(((q : ℝ) - 3) / (q : ℝ)) ^ m - 1| ≤ 3 * (m : ℝ) * (q : ℝ)⁻¹ := by
    rw [ht_eq]
    simpa [mul_assoc, mul_left_comm, mul_comm] using abs_one_sub_pow_le h3h_nn h3h_le1 m
  have hpow_le1 : 0 ≤ (((q : ℝ) - 3) / (q : ℝ)) ^ m ∧ (((q : ℝ) - 3) / (q : ℝ)) ^ m ≤ 1 := by
    rw [ht_eq]; exact ⟨pow_nonneg (by linarith) m, pow_le_one₀ (by linarith) (by linarith)⟩
  have hinv_le : (((q - 3 : ℕ) : ℝ))⁻¹ ≤ 4 * (q : ℝ)⁻¹ := by
    have : (q : ℝ) ≤ 4 * ((q - 3 : ℕ) : ℝ) := by rw [← hcast]; linarith
    rw [inv_le_iff_one_le_mul₀ hq3_pos]
    calc (1 : ℝ) = (q : ℝ) * (q : ℝ)⁻¹ := (mul_inv_cancel₀ hqpos.ne').symm
      _ ≤ (4 * ((q - 3 : ℕ) : ℝ)) * (q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hqpos.le)
      _ = 4 * (q : ℝ)⁻¹ * ((q - 3 : ℕ) : ℝ) := by ring
  have hBk_err : |Bk m (q - 3) - 1| ≤ CB * (q : ℝ)⁻¹ := by
    have h1 := abs_Bk_sub_one_sub_Acoef_le m (q - 3) (by omega)
    have hinv_le1 : (((q - 3 : ℕ) : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q - 3))
    have hinv_nn : 0 ≤ (((q - 3 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hq3_pos.le
    have hsq : (((q - 3 : ℕ) : ℝ))⁻¹ ^ 2 ≤ (((q - 3 : ℕ) : ℝ))⁻¹ := by
      nlinarith only [hinv_nn, hinv_le1]
    have htri := abs_sub (Bk m (q - 3) - (1 - (Acoef m : ℝ) * (((q - 3 : ℕ) : ℝ))⁻¹))
      ((Acoef m : ℝ) * (((q - 3 : ℕ) : ℝ))⁻¹)
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hinv_nn)] at htri
    have hA0 : 0 ≤ (Acoef m : ℝ) := Nat.cast_nonneg _
    have hM0 : 0 ≤ (2 : ℝ) ^ Acoef m := by positivity
    have hsub : Bk m (q - 3) - 1
        = (Bk m (q - 3) - (1 - (Acoef m : ℝ) * (((q - 3 : ℕ) : ℝ))⁻¹))
          - (Acoef m : ℝ) * (((q - 3 : ℕ) : ℝ))⁻¹ := by ring
    rw [hsub]
    calc |Bk m (q - 3) - (1 - (Acoef m : ℝ) * (((q - 3 : ℕ) : ℝ))⁻¹)
            - (Acoef m : ℝ) * (((q - 3 : ℕ) : ℝ))⁻¹|
        ≤ ((Acoef m : ℝ) + (2 : ℝ) ^ Acoef m) * (((q - 3 : ℕ) : ℝ))⁻¹ := by
          nlinarith only [htri, h1, hsq, hM0]
      _ ≤ ((Acoef m : ℝ) + (2 : ℝ) ^ Acoef m) * (4 * (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (add_nonneg hA0 hM0)
      _ = CB * (q : ℝ)⁻¹ := by unfold CB; ring
  rw [show (((q : ℝ) - 3) / (q : ℝ)) ^ m * Bk m (q - 3) - 1
      = (((q : ℝ) - 3) / (q : ℝ)) ^ m * (Bk m (q - 3) - 1)
        + ((((q : ℝ) - 3) / (q : ℝ)) ^ m - 1) by ring]
  have ht := abs_add_le ((((q : ℝ) - 3) / (q : ℝ)) ^ m * (Bk m (q - 3) - 1))
    ((((q : ℝ) - 3) / (q : ℝ)) ^ m - 1)
  rw [abs_mul, abs_of_nonneg hpow_le1.1] at ht
  have hb1 : (((q : ℝ) - 3) / (q : ℝ)) ^ m * |Bk m (q - 3) - 1| ≤ CB * (q : ℝ)⁻¹ :=
    (mul_le_of_le_one_left (abs_nonneg _) hpow_le1.2).trans hBk_err
  linarith only [ht, hb1, hpow_err]

private lemma Pj_div_pow_eq {k j q : ℕ} (hjk : j ≤ k) (hq : 4 ≤ q) :
    Pj (k - j) ((q : ℝ) - 3) / (q : ℝ) ^ k
      = (((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq3_pos : (0 : ℝ) < ((q - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 3)
  have hcast : (q : ℝ) - 3 = ((q - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ q)]; norm_num
  rw [Bk_eq_Pj_div, hcast, div_pow, inv_pow]
  have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (k - j) * (q : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  rw [hpow]
  field_simp [hqpos.ne', hq3_pos.ne']

private lemma split_range_01234 (k : ℕ) (hk : 4 ≤ k) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), F j
      = F 0 + F 1 + F 2 + F 3 + F 4
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j), F j := by
  let S := (Finset.range (k + 1)).filter (fun j => 5 ≤ j)
  have hsub : ({0, 1, 2, 3, 4} : Finset ℕ) ∪ S = Finset.range (k + 1) := by
    ext j; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ((rfl | rfl | rfl | rfl | rfl) | ⟨hj, _⟩) <;> omega
    · intro hj; by_cases h5 : 5 ≤ j
      · exact Or.inr ⟨hj, h5⟩
      · exact Or.inl (by omega)
  have hdisj : Disjoint ({0, 1, 2, 3, 4} : Finset ℕ) S := by
    rw [Finset.disjoint_left]; intro j hj hS
    have h5 : 5 ≤ j := (Finset.mem_filter.mp hS).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
  change ∑ j ∈ Finset.range (k + 1), F j = F 0 + F 1 + F 2 + F 3 + F 4 + ∑ j ∈ S, F j
  rw [← hsub, Finset.sum_union hdisj,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton]
  ring

/-- Equation `eq:loss` of Corollary 1.2: `G(1) = B_k(q) - D q^{-4} + O_k(q^{-5})`. -/
theorem eq_loss (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, ∀ q : ℕ, 4 ≤ q →
      |Gk k q 1 - (Bk k q - (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)| ≤ C * (q : ℝ)⁻¹ ^ 5 := by
  obtain ⟨C4, hC4_nn, hC4⟩ := abs_ratio_Bk_sub_one_le (k - 4)
  let CT : ℝ := ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
    (Nat.choose k j : ℝ) * |exWeight j - Pj j 3|
      * (1 + (Acoef (k - j) : ℝ) + (2 : ℝ) ^ Acoef (k - j))
  refine ⟨(Dcoef k : ℝ) * C4 + CT, fun q hq => ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hqpos.le
  have hh1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hdiff : Gk k q 1 - Bk k q
      = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (exWeight j - Pj j 3)
            * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j) := by
    rw [Gk_one_eq_Wk_div, Bk_eq_Pj_div]
    rw [show (q : ℝ) = ((q : ℝ) - 3) + 3 by ring, Pj_add k ((q : ℝ) - 3) 3]
    unfold Wk
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [one_pow, mul_one]
    rw [show (Nat.choose k j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3)
          - (Nat.choose k j : ℝ) * Pj j 3 * Pj (k - j) ((q : ℝ) - 3)
        = (Nat.choose k j : ℝ) * (exWeight j - Pj j 3) * Pj (k - j) ((q : ℝ) - 3) by ring]
    rw [show (q : ℝ) - 3 + 3 = (q : ℝ) by ring, mul_div_assoc, Pj_div_pow_eq hjk hq]
  rw [show Gk k q 1 - (Bk k q - (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)
      = (Gk k q 1 - Bk k q) + (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 by ring, hdiff]
  rw [split_range_01234 k hk]
  simp only [exWeight_sub_Pj3_eq_zero (by omega : 0 ≤ 3),
    exWeight_sub_Pj3_eq_zero (by omega : 1 ≤ 3),
    exWeight_sub_Pj3_eq_zero (by omega : 2 ≤ 3),
    exWeight_sub_Pj3_eq_zero (by omega : 3 ≤ 3),
    exWeight_sub_Pj3_four, mul_zero, zero_mul, zero_add]
  have hD : (Nat.choose k 4 : ℝ) * (-3) = -(Dcoef k : ℝ) := by
    unfold Dcoef; push_cast; ring
  rw [show (Nat.choose k 4 : ℝ) * (-3)
        * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - 4) * Bk (k - 4) (q - 3) * (q : ℝ)⁻¹ ^ 4)
      = -(Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4
        * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - 4) * Bk (k - 4) (q - 3)) by rw [← hD]; ring]
  rw [show -(Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4
        * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - 4) * Bk (k - 4) (q - 3))
        + (∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
          (Nat.choose k j : ℝ) * (exWeight j - Pj j 3)
            * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j))
        + (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4
      = -(Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4
          * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - 4) * Bk (k - 4) (q - 3) - 1)
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
          (Nat.choose k j : ℝ) * (exWeight j - Pj j 3)
            * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j) by ring]
  have h1 : |-(Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4
        * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - 4) * Bk (k - 4) (q - 3) - 1)|
      ≤ (Dcoef k : ℝ) * C4 * (q : ℝ)⁻¹ ^ 5 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg hh0 4)]
    calc (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4
            * |(((q : ℝ) - 3) / (q : ℝ)) ^ (k - 4) * Bk (k - 4) (q - 3) - 1|
        ≤ (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 * (C4 * (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (hC4 q hq) (by positivity)
      _ = (Dcoef k : ℝ) * C4 * (q : ℝ)⁻¹ ^ 5 := by ring
  have h2 : |∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
        (Nat.choose k j : ℝ) * (exWeight j - Pj j 3)
          * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j)|
      ≤ CT * (q : ℝ)⁻¹ ^ 5 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold CT; rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro j hj
    have hj5 : 5 ≤ j := (Finset.mem_filter.mp hj).2
    have hpow_le1 : 0 ≤ (((q : ℝ) - 3) / (q : ℝ)) ^ (k - j)
        ∧ (((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) ≤ 1 := by
      have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact ⟨pow_nonneg (div_nonneg (by linarith) hqpos.le) _,
             pow_le_one₀ (div_nonneg (by linarith) hqpos.le) ((div_le_one hqpos).mpr (by linarith))⟩
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hpow_le1.1,
        abs_of_nonneg (pow_nonneg hh0 j)]
    have hBk := abs_Bk_le_M (k - j) (q - 3) (by omega)
    have hhj := pow_le_pow_of_le_one hh0 hh1 hj5
    calc (Nat.choose k j : ℝ) * |exWeight j - Pj j 3|
          * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * |Bk (k - j) (q - 3)| * (q : ℝ)⁻¹ ^ j)
        ≤ (Nat.choose k j : ℝ) * |exWeight j - Pj j 3|
            * (1 * (1 + (Acoef (k - j) : ℝ) + (2 : ℝ) ^ Acoef (k - j)) * (q : ℝ)⁻¹ ^ 5) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul hpow_le1.2 hBk (abs_nonneg _) zero_le_one)
            hhj (pow_nonneg hh0 j) (by positivity)
      _ = (Nat.choose k j : ℝ) * |exWeight j - Pj j 3|
            * (1 + (Acoef (k - j) : ℝ) + (2 : ℝ) ^ Acoef (k - j)) * (q : ℝ)⁻¹ ^ 5 := by ring
  have ht := abs_add_le
    (-(Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4
      * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - 4) * Bk (k - 4) (q - 3) - 1))
    (∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
      (Nat.choose k j : ℝ) * (exWeight j - Pj j 3)
        * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j))
  linarith only [ht, h1, h2]

private lemma deriv_Gk_one_eq (k q : ℕ) (hk : 1 ≤ k) (hq : 4 ≤ q) :
    deriv (Gk k q) 1
      = ((q : ℝ) * (∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * (j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3))
          - 3 * (k : ℝ) * Wk k q 1) / (q : ℝ) ^ (k + 1) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hWd : HasDerivAt (Wk k q)
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3)) 1 := by
    unfold Wk
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp : HasDerivAt (fun x : ℝ => x ^ j) (j : ℝ) 1 := by
      simpa using hasDerivAt_pow j (1 : ℝ)
    exact ((hp.const_mul ((Nat.choose k j : ℝ) * exWeight j)).mul_const _).congr_deriv (by ring)
  have hlin : HasDerivAt (fun x : ℝ => (q : ℝ) - 3 + 3 * x) 3 1 :=
    (((hasDerivAt_id (1 : ℝ)).const_mul (3 : ℝ)).congr_deriv (mul_one _)).const_add ((q : ℝ) - 3)
  have hden : HasDerivAt (fun x : ℝ => ((q : ℝ) - 3 + 3 * x) ^ k)
      (3 * (k : ℝ) * (q : ℝ) ^ (k - 1)) 1 :=
    (hlin.fun_pow k).congr_deriv (by ring)
  have hq1 : (q : ℝ) - 3 + 3 * (1 : ℝ) = (q : ℝ) := by ring
  have hGd := (hWd.fun_div hden (by rw [hq1]; exact pow_ne_zero k hqpos.ne')).deriv
  change deriv (Gk k q) 1 = _ at hGd
  rw [hGd, hq1]
  have hkpow : (q : ℝ) ^ k = (q : ℝ) * (q : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hk1pow : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ k * (q : ℝ) := pow_succ (q : ℝ) k
  rw [hk1pow]
  field_simp [hqpos.ne']
  rw [hkpow]; ring

/-- First derivative expansion at `x = 1`: `G'(1) = -4 D q^{-4} + O_k(q^{-5})`. -/
theorem deriv_Gk_one_expansion (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, ∀ q : ℕ, 4 ≤ q →
      |deriv (Gk k q) 1 - (-4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)| ≤ C * (q : ℝ)⁻¹ ^ 5 := by
  obtain ⟨C4, hC4_nn, hC4⟩ := abs_ratio_Bk_sub_one_le (k - 4)
  let CT : ℝ := ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
    (Nat.choose k j : ℝ) * ((j : ℝ) + 3 * (k : ℝ)) * |exWeight j - Pj j 3|
      * (1 + (Acoef (k - j) : ℝ) + (2 : ℝ) ^ Acoef (k - j))
  refine ⟨4 * (Dcoef k : ℝ) * C4 + 3 * (k : ℝ) * (Dcoef k : ℝ)
      + 3 * (k : ℝ) * (Dcoef k : ℝ) * C4 + CT, fun q hq => ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hqpos.le
  have hh1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  -- Exact cancellation using `Pj_add_weighted` and `Pj_add`
  have hzero : (q : ℝ) * (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (j : ℝ) * Pj j 3 * Pj (k - j) ((q : ℝ) - 3))
        - 3 * (k : ℝ) * (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * Pj j 3 * Pj (k - j) ((q : ℝ) - 3)) = 0 := by
    have hw := Pj_add_weighted k ((q : ℝ) - 3) 3
    have ha := Pj_add k ((q : ℝ) - 3) 3
    rw [show (q : ℝ) - 3 + 3 = (q : ℝ) by ring] at hw ha
    rw [← ha, hw]; ring
  have hmain : deriv (Gk k q) 1
      = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹)
            * (exWeight j - Pj j 3)
            * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j) := by
    rw [deriv_Gk_one_eq k q (by omega) hq]
    rw [show (q : ℝ) * (∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * (j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3))
          - 3 * (k : ℝ) * Wk k q 1
        = ((q : ℝ) * (∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * (j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3))
          - 3 * (k : ℝ) * Wk k q 1)
          - ((q : ℝ) * (∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * (j : ℝ) * Pj j 3 * Pj (k - j) ((q : ℝ) - 3))
          - 3 * (k : ℝ) * (∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * Pj j 3 * Pj (k - j) ((q : ℝ) - 3))) by rw [hzero, sub_zero]]
    unfold Wk
    simp only [one_pow, mul_one, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdiv := Pj_div_pow_eq hjk hq
    rw [show (q : ℝ) ^ (k + 1) = (q : ℝ) * (q : ℝ) ^ k by rw [pow_succ']]
    rw [show ((q : ℝ) * ((Nat.choose k j : ℝ) * (j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3))
          - 3 * (k : ℝ) * ((Nat.choose k j : ℝ) * exWeight j * Pj (k - j) ((q : ℝ) - 3))
          - ((q : ℝ) * ((Nat.choose k j : ℝ) * (j : ℝ) * Pj j 3 * Pj (k - j) ((q : ℝ) - 3))
            - 3 * (k : ℝ) * ((Nat.choose k j : ℝ) * Pj j 3 * Pj (k - j) ((q : ℝ) - 3))))
        = (q : ℝ) * ((Nat.choose k j : ℝ) * ((j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹)
            * (exWeight j - Pj j 3) * Pj (k - j) ((q : ℝ) - 3)) by field_simp [hqpos.ne']]
    rw [mul_div_mul_left _ _ hqpos.ne', mul_div_assoc, hdiv]
  rw [hmain, split_range_01234 k hk]
  simp only [exWeight_sub_Pj3_eq_zero (by omega : 0 ≤ 3),
    exWeight_sub_Pj3_eq_zero (by omega : 1 ≤ 3),
    exWeight_sub_Pj3_eq_zero (by omega : 2 ≤ 3),
    exWeight_sub_Pj3_eq_zero (by omega : 3 ≤ 3),
    exWeight_sub_Pj3_four, mul_zero, zero_mul, zero_add]
  have hD : (Nat.choose k 4 : ℝ) * (-3) = -(Dcoef k : ℝ) := by
    unfold Dcoef; push_cast; ring
  set r4 : ℝ := (((q : ℝ) - 3) / (q : ℝ)) ^ (k - 4) * Bk (k - 4) (q - 3)
  rw [show (Nat.choose k 4 : ℝ) * (((4 : ℕ) : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹) * (-3)
        * (r4 * (q : ℝ)⁻¹ ^ 4)
        + (∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
          (Nat.choose k j : ℝ) * ((j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹)
            * (exWeight j - Pj j 3)
            * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j))
        - (-4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)
      = -4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 * (r4 - 1)
        + 3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5
        + 3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 * (r4 - 1)
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
          (Nat.choose k j : ℝ) * ((j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹)
            * (exWeight j - Pj j 3)
            * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j) by
        rw [show (Nat.choose k 4 : ℝ) * (((4 : ℕ) : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹) * (-3)
            = ((Nat.choose k 4 : ℝ) * (-3)) * (4 - 3 * (k : ℝ) * (q : ℝ)⁻¹) by push_cast; ring, hD]
        ring]
  have h1 : |-4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 * (r4 - 1)|
      ≤ 4 * (Dcoef k : ℝ) * C4 * (q : ℝ)⁻¹ ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hh0 4)]
    calc 4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 * |r4 - 1|
        ≤ 4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 * (C4 * (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (hC4 q hq) (by positivity)
      _ = 4 * (Dcoef k : ℝ) * C4 * (q : ℝ)⁻¹ ^ 5 := by ring
  have h2 : |3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5|
      = 3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 := abs_of_nonneg (by positivity)
  have h3 : |3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 * (r4 - 1)|
      ≤ 3 * (k : ℝ) * (Dcoef k : ℝ) * C4 * (q : ℝ)⁻¹ ^ 5 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 * |r4 - 1|
        ≤ 3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 * (C4 * (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (hC4 q hq) (by positivity)
      _ ≤ 3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 * C4 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_of_le_one_right hC4_nn hh1
      _ = 3 * (k : ℝ) * (Dcoef k : ℝ) * C4 * (q : ℝ)⁻¹ ^ 5 := by ring
  have h4 : |∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
        (Nat.choose k j : ℝ) * ((j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹)
          * (exWeight j - Pj j 3)
          * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j)|
      ≤ CT * (q : ℝ)⁻¹ ^ 5 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold CT; rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro j hj
    have hj5 : 5 ≤ j := (Finset.mem_filter.mp hj).2
    have hpow_le1 : 0 ≤ (((q : ℝ) - 3) / (q : ℝ)) ^ (k - j)
        ∧ (((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) ≤ 1 := by
      have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact ⟨pow_nonneg (div_nonneg (by linarith) hqpos.le) _,
             pow_le_one₀ (div_nonneg (by linarith) hqpos.le) ((div_le_one hqpos).mpr (by linarith))⟩
    have hjk_bd : |(j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹| ≤ (j : ℝ) + 3 * (k : ℝ) := by
      have hts := abs_sub (j : ℝ) (3 * (k : ℝ) * (q : ℝ)⁻¹)
      have hj_nn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      have h3k_nn : 0 ≤ 3 * (k : ℝ) * (q : ℝ)⁻¹ := by positivity
      rw [abs_of_nonneg hj_nn, abs_of_nonneg h3k_nn] at hts
      have hle : 3 * (k : ℝ) * (q : ℝ)⁻¹ ≤ 3 * (k : ℝ) := mul_le_of_le_one_right (by positivity) hh1
      linarith
    have hBk := abs_Bk_le_M (k - j) (q - 3) (by omega)
    have hhj := pow_le_pow_of_le_one hh0 hh1 hj5
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (Nat.choose k j)), abs_of_nonneg hpow_le1.1,
        abs_of_nonneg (pow_nonneg hh0 j)]
    calc (Nat.choose k j : ℝ) * |(j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹|
          * |exWeight j - Pj j 3|
          * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * |Bk (k - j) (q - 3)| * (q : ℝ)⁻¹ ^ j)
        ≤ (Nat.choose k j : ℝ) * ((j : ℝ) + 3 * (k : ℝ)) * |exWeight j - Pj j 3|
            * (1 * (1 + (Acoef (k - j) : ℝ) + (2 : ℝ) ^ Acoef (k - j)) * (q : ℝ)⁻¹ ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hjk_bd (Nat.cast_nonneg _)) (abs_nonneg _))
            (mul_le_mul (mul_le_mul hpow_le1.2 hBk (abs_nonneg _) zero_le_one)
              hhj (pow_nonneg hh0 j) (by positivity))
            (mul_nonneg (mul_nonneg hpow_le1.1 (abs_nonneg _)) (pow_nonneg hh0 j))
            (by positivity)
      _ = (Nat.choose k j : ℝ) * ((j : ℝ) + 3 * (k : ℝ)) * |exWeight j - Pj j 3|
            * (1 + (Acoef (k - j) : ℝ) + (2 : ℝ) ^ Acoef (k - j)) * (q : ℝ)⁻¹ ^ 5 := by ring
  have hsum_tri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    have t1 := abs_add_le (a + b + c) d
    have t2 := abs_add_le (a + b) c
    have t3 := abs_add_le a b
    linarith
  rw [show -4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 * (r4 - 1)
        + 3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5
        + 3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 * (r4 - 1)
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
          (Nat.choose k j : ℝ) * ((j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹)
            * (exWeight j - Pj j 3)
            * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j)
      = (-4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 * (r4 - 1))
        + (3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5)
        + (3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 * (r4 - 1))
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
          (Nat.choose k j : ℝ) * ((j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹)
            * (exWeight j - Pj j 3)
            * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j) by ring]
  linarith [hsum_tri
    (-4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 * (r4 - 1))
    (3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5)
    (3 * (k : ℝ) * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 5 * (r4 - 1))
    (∑ j ∈ (Finset.range (k + 1)).filter (fun j => 5 ≤ j),
      (Nat.choose k j : ℝ) * ((j : ℝ) - 3 * (k : ℝ) * (q : ℝ)⁻¹)
        * (exWeight j - Pj j 3)
        * ((((q : ℝ) - 3) / (q : ℝ)) ^ (k - j) * Bk (k - j) (q - 3) * (q : ℝ)⁻¹ ^ j)),
    h1, h2, h3, h4]

/-! ### Section 4: Second derivative of `Gk`, `eq:xstar`, and `eq:gain` -/

/-- Uniform second derivative bound on `[1/2, 3/2]`:
`G''(x) = -6 A q^{-2} + O_k(q^{-3})`. -/
theorem deriv2_Gk_expansion (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 10 ≤ q → ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      |deriv (deriv (Gk k q)) x - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2)|
        ≤ C * (q : ℝ)⁻¹ ^ 3 := by
  let K : ℝ := (k : ℝ) * ((k : ℝ) - 1)
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK_eq : K = 2 * (Acoef k : ℝ) := by
    rw [Acoef_eq_choose_two, Nat.choose_two_right]
    have hev : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    have hc : ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_div hev (by norm_num)]; norm_num
    rw [hc, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]; dsimp [K]; push_cast; ring
  have hK0 : 0 ≤ K := by dsimp [K]; nlinarith
  have hU1_nn : 0 ≤ optU1 k := optU1_nonneg hk
  have hU2_nn : 0 ≤ optU2 k := optU2_nonneg k
  let C1 : ℝ := 12 * (K * ((k : ℝ) - 2) + 2 * optU2 k)
  let C3 : ℝ := 144 * (5 * K + 100 * optU1 k)
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; nlinarith
  have hC3_nn : 0 ≤ C3 := by dsimp [C3]; nlinarith
  refine ⟨C1 * 144 + 420 * K + C3, by positivity, fun q hq x hx => ?_⟩
  have hqR : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hh0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hqpos.le
  set n : ℕ := q - 3
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 7 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcast_n : (n : ℝ) = (q : ℝ) - 3 := by rw [Nat.cast_sub (by omega : 3 ≤ q)]; norm_num
  set D : ℝ := (n : ℝ) + 3 * x
  have hD_lo : (q : ℝ) - 3 / 2 ≤ D := by dsimp [D]; linarith [hx.1, hcast_n]
  have hD_hi : D ≤ (q : ℝ) + 3 / 2 := by dsimp [D]; linarith [hx.2, hcast_n]
  have hD_pos : 0 < D := by linarith
  have hD_half : (q : ℝ) / 2 ≤ D := by linarith
  have hn_half : (q : ℝ) / 2 ≤ (n : ℝ) := by linarith
  have hn_inv : (n : ℝ)⁻¹ ≤ 2 * (q : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hn_pos]
    calc (1 : ℝ) = (q : ℝ) * (q : ℝ)⁻¹ := (mul_inv_cancel₀ hqpos.ne').symm
      _ ≤ (2 * (n : ℝ)) * (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hh0
      _ = 2 * (q : ℝ)⁻¹ * (n : ℝ) := by ring
  have hD_inv : D⁻¹ ≤ 2 * (q : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hD_pos]
    calc (1 : ℝ) = (q : ℝ) * (q : ℝ)⁻¹ := (mul_inv_cancel₀ hqpos.ne').symm
      _ ≤ (2 * D) * (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hh0
      _ = 2 * (q : ℝ)⁻¹ * D := by ring
  set t : ℝ := 3 * x / D
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) hD_pos.le
  have ht_le : t ≤ 9 * (q : ℝ)⁻¹ := by
    calc t = 3 * x * D⁻¹ := div_eq_mul_inv _ _
      _ ≤ (9 / 2) * (2 * (q : ℝ)⁻¹) :=
          mul_le_mul (by linarith [hx.2]) hD_inv (inv_nonneg.mpr hD_pos.le) (by norm_num)
      _ = 9 * (q : ℝ)⁻¹ := by ring
  have ht1 : t ≤ 1 := by
    have : 9 * (q : ℝ)⁻¹ ≤ 1 := by
      rw [show 9 * (q : ℝ)⁻¹ = 9 / (q : ℝ) by ring, div_le_one hqpos]; linarith
    linarith
  have hd2_eq := (hasDerivAt_deriv_Gk_via_oddPsi (k := k) (q := q) (x := x) (by omega) (by linarith [hx.1])).deriv
  change deriv (deriv (Gk k q)) x = oddPsiDeriv2 k n t * (3 * (n : ℝ) / D ^ 2) ^ 2
      + oddPsiDeriv k n t * (-18 * (n : ℝ) / D ^ 3) at hd2_eq
  rw [hd2_eq]
  have hpsi2_err : |oddPsiDeriv2 k n t - (-(K / 3))| ≤ C1 * (q : ℝ)⁻¹ := by
    have he1 := oddPsiDeriv2_expansion k n hk (by omega) t ht0 ht1
    have hpow := abs_one_sub_pow_le ht0 ht1 (k - 2)
    have hcast_k2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    rw [hcast_k2] at hpow
    have hsplit : oddPsiDeriv2 k n t - (-(K / 3))
        = (oddPsiDeriv2 k n t - (-(K / 3) * (1 - t) ^ (k - 2)))
          - (K / 3) * ((1 - t) ^ (k - 2) - 1) := by dsimp [K]; ring
    rw [hsplit]
    have htr := abs_sub (oddPsiDeriv2 k n t - (-(K / 3) * (1 - t) ^ (k - 2)))
      ((K / 3) * ((1 - t) ^ (k - 2) - 1))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ K / 3)] at htr
    have ht_plus : t + (n : ℝ)⁻¹ ≤ 11 * (q : ℝ)⁻¹ := by linarith
    have hb1 : optU2 k * (t + (n : ℝ)⁻¹) ≤ 11 * optU2 k * (q : ℝ)⁻¹ := by nlinarith
    have hb2 : K / 3 * |(1 - t) ^ (k - 2) - 1| ≤ 3 * K * ((k : ℝ) - 2) * (q : ℝ)⁻¹ := by
      have h1 : |(1 - t) ^ (k - 2) - 1| ≤ 9 * ((k : ℝ) - 2) * (q : ℝ)⁻¹ := by
        have := mul_le_mul_of_nonneg_left ht_le (by linarith [hkR] : (0 : ℝ) ≤ (k : ℝ) - 2)
        linarith only [hpow, this]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hK0] : 0 ≤ K / 3)
      linarith only [h2]
    change |oddPsiDeriv2 k n t - (-(K / 3) * (1 - t) ^ (k - 2))| ≤ optU2 k * (t + (n : ℝ)⁻¹) at he1
    have hC1_eq : C1 * (q : ℝ)⁻¹ = 12 * K * ((k : ℝ) - 2) * (q : ℝ)⁻¹ + 24 * optU2 k * (q : ℝ)⁻¹ := by
      dsimp only [C1]; ring
    have hK_term : 0 ≤ K * ((k : ℝ) - 2) * (q : ℝ)⁻¹ :=
      mul_nonneg (mul_nonneg hK0 (by linarith only [hkR])) hh0
    have hU2_term : 0 ≤ optU2 k * (q : ℝ)⁻¹ := mul_nonneg hU2_nn hh0
    linarith only [htr, he1, hb1, hb2, hC1_eq, hK_term, hU2_term]
  set s : ℝ := 3 * (n : ℝ) / D ^ 2
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (sq_nonneg _)
  have hs_le : s ≤ 12 * (q : ℝ)⁻¹ := by
    calc s = 3 * (n : ℝ) * D⁻¹ ^ 2 := by dsimp only [s]; rw [div_eq_mul_inv, inv_pow]
      _ ≤ 3 * (q : ℝ) * (2 * (q : ℝ)⁻¹) ^ 2 :=
          mul_le_mul (by linarith [hcast_n]) (pow_le_pow_left₀ (inv_nonneg.mpr hD_pos.le) hD_inv 2)
            (sq_nonneg _) (by linarith)
      _ = 12 * (q : ℝ)⁻¹ := by field_simp [hqpos.ne']; ring
  have hs_err : |s - 3 * (q : ℝ)⁻¹| ≤ 84 * (q : ℝ)⁻¹ ^ 2 := by
    have hnum : |(n : ℝ) * (q : ℝ) - D ^ 2| ≤ 7 * (q : ℝ) := by
      have hdiff : (n : ℝ) * (q : ℝ) - D ^ 2 = (q : ℝ) * (-3 - 2 * (D - (q : ℝ))) - (D - (q : ℝ)) ^ 2 := by
        rw [hcast_n]; ring
      rw [hdiff, abs_le]
      have hd_abs : -(3 / 2 : ℝ) ≤ D - (q : ℝ) ∧ D - (q : ℝ) ≤ 3 / 2 :=
        ⟨by linarith only [hD_lo], by linarith only [hD_hi]⟩
      have hd_sq_lo : 0 ≤ (D - (q : ℝ)) ^ 2 := sq_nonneg _
      have hd_sq_hi : (D - (q : ℝ)) ^ 2 ≤ 9 / 4 := by
        nlinarith only [hd_abs.1, hd_abs.2]
      have hm_lo : -6 * (q : ℝ) ≤ (q : ℝ) * (-3 - 2 * (D - (q : ℝ))) := by
        nlinarith only [hd_abs.2, hqpos]
      have hm_hi : (q : ℝ) * (-3 - 2 * (D - (q : ℝ))) ≤ 0 := by
        nlinarith only [hd_abs.1, hqpos]
      constructor <;> linarith only [hd_sq_lo, hd_sq_hi, hm_lo, hm_hi, hqR]
    have hsd : s - 3 * (q : ℝ)⁻¹ = 3 * ((n : ℝ) * (q : ℝ) - D ^ 2) / (D ^ 2 * (q : ℝ)) := by
      dsimp only [s]; field_simp [hD_pos.ne', hqpos.ne']
    rw [hsd, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_pos (mul_pos (sq_pos_of_pos hD_pos) hqpos)]
    have hden_lo : (q : ℝ) ^ 3 / 4 ≤ D ^ 2 * (q : ℝ) := by
      have h1 : (q : ℝ) ^ 2 / 4 ≤ D ^ 2 := by nlinarith only [hD_half, hqpos]
      have h2 := mul_le_mul_of_nonneg_right h1 hqpos.le
      linarith only [h2]
    calc 3 * |(n : ℝ) * (q : ℝ) - D ^ 2| / (D ^ 2 * (q : ℝ))
        ≤ 3 * (7 * (q : ℝ)) / ((q : ℝ) ^ 3 / 4) :=
          div_le_div₀ (by positivity) (by linarith only [hnum]) (by positivity) hden_lo
      _ = 84 * (q : ℝ)⁻¹ ^ 2 := by field_simp [hqpos.ne']; ring
  have hs2_err : |s ^ 2 - 9 * (q : ℝ)⁻¹ ^ 2| ≤ 1260 * (q : ℝ)⁻¹ ^ 3 := by
    rw [show s ^ 2 - 9 * (q : ℝ)⁻¹ ^ 2 = (s - 3 * (q : ℝ)⁻¹) * (s + 3 * (q : ℝ)⁻¹) by ring,
        abs_mul, abs_of_nonneg (by linarith only [hs0, hh0] : 0 ≤ s + 3 * (q : ℝ)⁻¹)]
    calc |s - 3 * (q : ℝ)⁻¹| * (s + 3 * (q : ℝ)⁻¹)
        ≤ (84 * (q : ℝ)⁻¹ ^ 2) * (15 * (q : ℝ)⁻¹) :=
          mul_le_mul hs_err (by linarith only [hs_le]) (by linarith only [hs0, hh0]) (by positivity)
      _ = 1260 * (q : ℝ)⁻¹ ^ 3 := by ring
  have hpsi1_bd : |oddPsiDeriv k n t| ≤ (5 * K + 100 * optU1 k) * (q : ℝ)⁻¹ := by
    have he1 := oddPsiDeriv_expansion k n hk (by omega) t ht0 ht1
    have htr := abs_sub_abs_le_abs_sub (oddPsiDeriv k n t)
      (K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3))
    have h1p : 0 ≤ (1 - t) ^ (k - 2) ∧ (1 - t) ^ (k - 2) ≤ 1 :=
      ⟨pow_nonneg (by linarith only [ht1]) _, pow_le_one₀ (by linarith only [ht1]) (by linarith only [ht0])⟩
    have hmain1 : |K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3)| ≤ 5 * K * (q : ℝ)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hK0, abs_of_nonneg h1p.1]
      have hnt : |(n : ℝ)⁻¹ - t / 3| ≤ 5 * (q : ℝ)⁻¹ := by
        rw [abs_le]; constructor <;> linarith only [inv_nonneg.mpr hn_pos.le, hn_inv, ht0, ht_le, hh0]
      calc K * (1 - t) ^ (k - 2) * |(n : ℝ)⁻¹ - t / 3|
          ≤ K * 1 * (5 * (q : ℝ)⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1p.2 hK0) hnt (abs_nonneg _) (by positivity)
        _ = 5 * K * (q : ℝ)⁻¹ := by ring
    have hQ_le : t ^ 2 + t * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2 ≤ 103 * (q : ℝ)⁻¹ ^ 2 := by
      have h1 : t ^ 2 ≤ 81 * (q : ℝ)⁻¹ ^ 2 := by
        have := pow_le_pow_left₀ ht0 ht_le 2; linarith only [this]
      have h2 : t * (n : ℝ)⁻¹ ≤ 18 * (q : ℝ)⁻¹ ^ 2 := by
        have := mul_le_mul ht_le hn_inv (inv_nonneg.mpr hn_pos.le) (by positivity)
        linarith only [this]
      have h3 : (n : ℝ)⁻¹ ^ 2 ≤ 4 * (q : ℝ)⁻¹ ^ 2 := by
        have := pow_le_pow_left₀ (inv_nonneg.mpr hn_pos.le) hn_inv 2; linarith only [this]
      linarith only [h1, h2, h3]
    have hh_le10 : (q : ℝ)⁻¹ ≤ 1 / 10 := by
      rw [show (1 : ℝ) / 10 = (10 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hqR
    have herr1 : optU1 k * (t ^ 2 + t * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2)
        ≤ 100 * optU1 k * (q : ℝ)⁻¹ := by
      have hq10 : 103 * (q : ℝ)⁻¹ ^ 2 ≤ 100 * (q : ℝ)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hh_le10 hh0
        nlinarith only [this, hh0]
      have := mul_le_mul_of_nonneg_left (hQ_le.trans hq10) hU1_nn
      linarith only [this]
    change |oddPsiDeriv k n t - K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3)|
        ≤ optU1 k * (t ^ 2 + t * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2) at he1
    linarith only [htr, he1, hmain1, herr1]
  have hfac2 : |-18 * (n : ℝ) / D ^ 3| ≤ 144 * (q : ℝ)⁻¹ ^ 2 := by
    rw [show -18 * (n : ℝ) / D ^ 3 = -(18 * (n : ℝ) / D ^ 3) by ring, abs_neg,
        abs_of_nonneg (div_nonneg (by linarith only [hn_pos]) (pow_nonneg hD_pos.le 3))]
    calc 18 * (n : ℝ) / D ^ 3 = 18 * (n : ℝ) * D⁻¹ ^ 3 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ 18 * (q : ℝ) * (2 * (q : ℝ)⁻¹) ^ 3 :=
          mul_le_mul (by linarith only [hcast_n]) (pow_le_pow_left₀ (inv_nonneg.mpr hD_pos.le) hD_inv 3)
            (pow_nonneg (inv_nonneg.mpr hD_pos.le) 3) (by linarith only [hqpos])
      _ = 144 * (q : ℝ)⁻¹ ^ 2 := by field_simp [hqpos.ne']; ring
  have htarget : -6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2 = (-(K / 3)) * (9 * (q : ℝ)⁻¹ ^ 2) := by
    rw [hK_eq]; ring
  rw [htarget]
  rw [show oddPsiDeriv2 k n t * s ^ 2 + oddPsiDeriv k n t * (-18 * (n : ℝ) / D ^ 3)
        - (-(K / 3)) * (9 * (q : ℝ)⁻¹ ^ 2)
      = (oddPsiDeriv2 k n t - (-(K / 3))) * s ^ 2
        + (-(K / 3)) * (s ^ 2 - 9 * (q : ℝ)⁻¹ ^ 2)
        + oddPsiDeriv k n t * (-18 * (n : ℝ) / D ^ 3) by ring]
  have hs2_le : s ^ 2 ≤ 144 * (q : ℝ)⁻¹ ^ 2 := by
    have := pow_le_pow_left₀ hs0 hs_le 2; linarith only [this]
  have p1 : |(oddPsiDeriv2 k n t - (-(K / 3))) * s ^ 2| ≤ C1 * 144 * (q : ℝ)⁻¹ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    calc |oddPsiDeriv2 k n t - (-(K / 3))| * s ^ 2
        ≤ (C1 * (q : ℝ)⁻¹) * (144 * (q : ℝ)⁻¹ ^ 2) :=
          mul_le_mul hpsi2_err hs2_le (sq_nonneg s) (by positivity)
      _ = C1 * 144 * (q : ℝ)⁻¹ ^ 3 := by ring
  have p2 : |(-(K / 3)) * (s ^ 2 - 9 * (q : ℝ)⁻¹ ^ 2)| ≤ 420 * K * (q : ℝ)⁻¹ ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ K / 3)]
    have := mul_le_mul_of_nonneg_left hs2_err (by linarith only [hK0] : 0 ≤ K / 3)
    linarith only [this]
  have p3 : |oddPsiDeriv k n t * (-18 * (n : ℝ) / D ^ 3)| ≤ C3 * (q : ℝ)⁻¹ ^ 3 := by
    rw [abs_mul]; dsimp only [C3]
    calc |oddPsiDeriv k n t| * |-18 * (n : ℝ) / D ^ 3|
        ≤ ((5 * K + 100 * optU1 k) * (q : ℝ)⁻¹) * (144 * (q : ℝ)⁻¹ ^ 2) :=
          mul_le_mul hpsi1_bd hfac2 (abs_nonneg _) (by positivity)
      _ = 144 * (5 * K + 100 * optU1 k) * (q : ℝ)⁻¹ ^ 3 := by ring
  have htri1 := abs_add_le
    ((oddPsiDeriv2 k n t - (-(K / 3))) * s ^ 2 + (-(K / 3)) * (s ^ 2 - 9 * (q : ℝ)⁻¹ ^ 2))
    (oddPsiDeriv k n t * (-18 * (n : ℝ) / D ^ 3))
  have htri2 := abs_add_le
    ((oddPsiDeriv2 k n t - (-(K / 3))) * s ^ 2)
    ((-(K / 3)) * (s ^ 2 - 9 * (q : ℝ)⁻¹ ^ 2))
  have hdist : (C1 * 144 + 420 * K + C3) * (q : ℝ)⁻¹ ^ 3
      = C1 * 144 * (q : ℝ)⁻¹ ^ 3 + 420 * K * (q : ℝ)⁻¹ ^ 3 + C3 * (q : ℝ)⁻¹ ^ 3 := by ring
  linarith only [htri1, htri2, p1, p2, p3, hdist]

private lemma four_Dcoef_eq_six_Acoef_mul_ak (k : ℕ) (hk : 4 ≤ k) :
    4 * (Dcoef k : ℝ) = 6 * (Acoef k : ℝ) * ak k := by
  have h1 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq k 3)
  have h2 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq k 2)
  have h3 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq k 1)
  have h4 : (Nat.choose k 1 : ℝ) = (k : ℝ) := by exact_mod_cast Nat.choose_one_right k
  push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
    Nat.cast_sub (by omega : 3 ≤ k)] at h1 h2 h3
  have hmulR : 24 * (Nat.choose k 4 : ℝ)
      = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    have hc2 : (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by rw [h4] at h3; linarith
    have hc3 : (Nat.choose k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
      rw [hc2] at h2; linarith
    rw [hc3] at h1; linarith
  have hD : (Dcoef k : ℝ) = 3 * (Nat.choose k 4 : ℝ) := by unfold Dcoef; push_cast; ring
  have hA : (Acoef k : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Acoef_eq_choose_two, Nat.choose_two_right]
    have hev : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    have hc : ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_div hev (by norm_num)]; norm_num
    rw [hc, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  rw [hD, hA]; unfold ak; linarith [hmulR]

private lemma mvt_deriv_Gk {k q : ℕ} (hq : 4 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b,
      deriv (Gk k q) b - deriv (Gk k q) a = deriv (deriv (Gk k q)) c * (b - a) := by
  have hdiff : ∀ x ∈ Set.Icc a b,
      HasDerivAt (deriv (Gk k q)) (deriv (deriv (Gk k q)) x) x := fun x hx => by
    have hd := hasDerivAt_deriv_Gk_via_oddPsi (k := k) (q := q) (x := x) (by omega) (by linarith [hx.1])
    rw [← hd.deriv] at hd; exact hd
  have hcont : ContinuousOn (deriv (Gk k q)) (Set.Icc a b) := fun x hx =>
    (hdiff x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv (Gk k q))
    (deriv (deriv (Gk k q))) hab hcont (fun x hx => hdiff x (Set.Ioo_subset_Icc_self hx))
  refine ⟨c, hc, ?_⟩
  exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope).symm

/-- Equation `eq:xstar` of Corollary 1.2:
`x_* = 1 - a_k q^{-2} + O_k(q^{-3})`. -/
theorem eq_xstar (k : ℕ) (hk : 4 ≤ k) :
    ∃ (C : ℝ) (q0 : ℕ), ∀ q : ℕ, q0 ≤ q →
      ∀ xstar ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), stationaryEquation k q xstar →
        |xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2)| ≤ C * (q : ℝ)⁻¹ ^ 3 := by
  obtain ⟨C1, hC1⟩ := deriv_Gk_one_expansion k hk
  obtain ⟨C2, hC2_nn, hC2⟩ := deriv2_Gk_expansion k hk
  have hA_pos : (0 : ℝ) < (Acoef k : ℝ) := by
    rw [Acoef_eq_choose_two]; exact_mod_cast Nat.choose_pos (by omega : 2 ≤ k)
  let C1' : ℝ := max C1 0
  let q0 : ℕ := max 10 (Nat.ceil (C2 / (3 * (Acoef k : ℝ))) + 1)
  let C : ℝ := (C1' + C2 * ak k) / (3 * (Acoef k : ℝ))
  have hak_pos : 0 < ak k := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold ak; nlinarith
  refine ⟨C, q0, fun q hq xstar hxstar hstat => ?_⟩
  have hq10 : 10 ≤ q := le_trans (le_max_left _ _) hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hqpos.le
  have hC2_small : C2 * (q : ℝ)⁻¹ ≤ 3 * (Acoef k : ℝ) := by
    have hq_ge : C2 / (3 * (Acoef k : ℝ)) ≤ (q : ℝ) := by
      have h1 : Nat.ceil (C2 / (3 * (Acoef k : ℝ))) ≤ q :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hq)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [show C2 * (q : ℝ)⁻¹ = C2 / (q : ℝ) by ring, div_le_iff₀ hqpos]
    have := (div_le_iff₀ (by positivity : 0 < 3 * (Acoef k : ℝ))).mp hq_ge
    linarith
  have hd_zero : deriv (Gk k q) xstar = 0 :=
    (deriv_Gk_eq_zero_iff_stationaryEquation (by omega) (by omega) (by linarith [hxstar.1])).mpr hstat
  have hmvt : ∃ c ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      -deriv (Gk k q) 1 = deriv (deriv (Gk k q)) c * (xstar - 1) := by
    rcases lt_trichotomy xstar 1 with hlt | rfl | hgt
    · obtain ⟨c, hc, heq⟩ := mvt_deriv_Gk (k := k) (q := q) (by omega) (by linarith [hxstar.1]) hlt
      exact ⟨c, ⟨by linarith [hxstar.1, hc.1], by linarith [hc.2]⟩, by
        rw [hd_zero] at heq; linarith⟩
    · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hd_zero]; ring
    · obtain ⟨c, hc, heq⟩ := mvt_deriv_Gk (k := k) (q := q) (by omega) (by norm_num : (0 : ℝ) ≤ 1) hgt
      exact ⟨c, ⟨by linarith [hc.1], by linarith [hxstar.2, hc.2]⟩, by
        rw [hd_zero] at heq; linarith⟩
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hD2_bd := hC2 q hq10 c hc
  have hD1_bd : |deriv (Gk k q) 1 - (-4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)| ≤ C1' * (q : ℝ)⁻¹ ^ 5 :=
    (hC1 q (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hD2_neg : deriv (deriv (Gk k q)) c ≤ -3 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2 := by
    have h1 := (abs_le.mp hD2_bd).2
    have h2 : C2 * (q : ℝ)⁻¹ ^ 3 ≤ 3 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2 := by
      rw [show C2 * (q : ℝ)⁻¹ ^ 3 = (C2 * (q : ℝ)⁻¹) * (q : ℝ)⁻¹ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hC2_small (sq_nonneg _)
    linarith
  have hD2_abs : 3 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2 ≤ |deriv (deriv (Gk k q)) c| := by
    have hneg : deriv (deriv (Gk k q)) c < 0 := by
      have : 0 < 3 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2 := by positivity
      linarith
    rw [abs_of_neg hneg]; linarith
  have hprod : deriv (deriv (Gk k q)) c * (xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2))
      = (-deriv (Gk k q) 1 - 4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)
        + (deriv (deriv (Gk k q)) c - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2))
          * (ak k * (q : ℝ)⁻¹ ^ 2) := by
    have h46 := four_Dcoef_eq_six_Acoef_mul_ak k hk
    rw [show deriv (deriv (Gk k q)) c * (xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2))
        = deriv (deriv (Gk k q)) c * (xstar - 1)
          + deriv (deriv (Gk k q)) c * (ak k * (q : ℝ)⁻¹ ^ 2) by ring, ← hslope]
    calc -deriv (Gk k q) 1 + deriv (deriv (Gk k q)) c * (ak k * (q : ℝ)⁻¹ ^ 2)
        = (-deriv (Gk k q) 1 - 6 * (Acoef k : ℝ) * ak k * (q : ℝ)⁻¹ ^ 4)
          + (deriv (deriv (Gk k q)) c - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2))
            * (ak k * (q : ℝ)⁻¹ ^ 2) := by ring
      _ = _ := by rw [h46]
  have hnum_bd : |deriv (deriv (Gk k q)) c * (xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2))|
      ≤ (C1' + C2 * ak k) * (q : ℝ)⁻¹ ^ 5 := by
    rw [hprod]
    have t := abs_add_le
      (-deriv (Gk k q) 1 - 4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)
      ((deriv (deriv (Gk k q)) c - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2))
        * (ak k * (q : ℝ)⁻¹ ^ 2))
    have b1 : |-deriv (Gk k q) 1 - 4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4| ≤ C1' * (q : ℝ)⁻¹ ^ 5 := by
      rw [show -deriv (Gk k q) 1 - 4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4
          = -(deriv (Gk k q) 1 - (-4 * (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)) by ring, abs_neg]
      exact hD1_bd
    have b2 : |(deriv (deriv (Gk k q)) c - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2))
          * (ak k * (q : ℝ)⁻¹ ^ 2)| ≤ C2 * ak k * (q : ℝ)⁻¹ ^ 5 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hak_pos.le (sq_nonneg _))]
      calc _ ≤ (C2 * (q : ℝ)⁻¹ ^ 3) * (ak k * (q : ℝ)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_right hD2_bd (by positivity)
        _ = C2 * ak k * (q : ℝ)⁻¹ ^ 5 := by ring
    linarith
  rw [abs_mul] at hnum_bd
  have hpos_d : 0 < 3 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2 := by positivity
  have hineq : 3 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2 * |xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2)|
      ≤ (C1' + C2 * ak k) * (q : ℝ)⁻¹ ^ 5 :=
    (mul_le_mul_of_nonneg_right hD2_abs (abs_nonneg _)).trans hnum_bd
  calc |xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2)|
      ≤ ((C1' + C2 * ak k) * (q : ℝ)⁻¹ ^ 5) / (3 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2) :=
        (le_div_iff₀' hpos_d).mpr hineq
    _ = C * (q : ℝ)⁻¹ ^ 3 := by dsimp [C]; field_simp [hA_pos.ne', hqpos.ne']

/-- Exact second-order Taylor representation at a stationary point `x_*`. -/
private lemma taylor_Gk_at_stationary {k q : ℕ} (hk : 1 ≤ k) (hq : 4 ≤ q) {xstar : ℝ}
    (hxstar : xstar ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) (hstat : stationaryEquation k q xstar) :
    ∃ η ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      Gk k q xstar - Gk k q 1 = -(1 / 2 : ℝ) * deriv (deriv (Gk k q)) η * (xstar - 1) ^ 2 := by
  have hd_zero : deriv (Gk k q) xstar = 0 :=
    (deriv_Gk_eq_zero_iff_stationaryEquation hk (by omega) (by linarith [hxstar.1])).mpr hstat
  have hG_diff : ∀ x : ℝ, 0 ≤ x → HasDerivAt (Gk k q) (deriv (Gk k q) x) x := fun x hx => by
    have hd := hasDerivAt_Gk_via_oddPsi (k := k) (q := q) (x := x) (by omega) hx
    exact (hd.deriv).symm ▸ hd
  have hg_diff : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t - xstar) ^ 2) (2 * (x - xstar)) x := fun x =>
    (((hasDerivAt_id x).sub_const xstar).pow 2).congr_deriv (by simp)
  rcases lt_trichotomy xstar 1 with hlt | rfl | hgt
  · have hcontG : ContinuousOn (Gk k q) (Set.Icc xstar 1) := fun x hx =>
      (hG_diff x (by linarith [hxstar.1, hx.1])).continuousAt.continuousWithinAt
    have hcontg : ContinuousOn (fun t : ℝ => (t - xstar) ^ 2) (Set.Icc xstar 1) := fun x _ =>
      (hg_diff x).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (Gk k q) (deriv (Gk k q))
      hlt hcontG (fun x hx => hG_diff x (by linarith [hxstar.1, hx.1]))
      (fun t : ℝ => (t - xstar) ^ 2) (fun x => 2 * (x - xstar))
      hcontg (fun x _ => hg_diff x)
    obtain ⟨η, hη, hmvt⟩ := mvt_deriv_Gk (k := k) (q := q) hq (by linarith [hxstar.1]) hξ.1
    rw [hd_zero, sub_zero] at hmvt
    have hξne : ξ - xstar ≠ 0 := sub_ne_zero.mpr hξ.1.ne'
    refine ⟨η, ⟨by linarith [hxstar.1, hη.1], by linarith [hξ.2, hη.2]⟩, ?_⟩
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hratio
    rw [hmvt] at hratio
    have hcancel : (2 * (ξ - xstar)) * (Gk k q 1 - Gk k q xstar)
        = (2 * (ξ - xstar)) * ((1 / 2 : ℝ) * deriv (deriv (Gk k q)) η * (xstar - 1) ^ 2) := by
      linarith
    have hGeq := mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hξne) hcancel
    linarith
  · exact ⟨1, ⟨by norm_num, by norm_num⟩, by ring⟩
  · have hcontG : ContinuousOn (Gk k q) (Set.Icc 1 xstar) := fun x hx =>
      (hG_diff x (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hcontg : ContinuousOn (fun t : ℝ => (t - xstar) ^ 2) (Set.Icc 1 xstar) := fun x _ =>
      (hg_diff x).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (Gk k q) (deriv (Gk k q))
      hgt hcontG (fun x hx => hG_diff x (by linarith [hx.1]))
      (fun t : ℝ => (t - xstar) ^ 2) (fun x => 2 * (x - xstar))
      hcontg (fun x _ => hg_diff x)
    obtain ⟨η, hη, hmvt⟩ := mvt_deriv_Gk (k := k) (q := q) hq (by linarith [hξ.1]) hξ.2
    rw [hd_zero, zero_sub] at hmvt
    have hξne : ξ - xstar ≠ 0 := sub_ne_zero.mpr hξ.2.ne
    refine ⟨η, ⟨by linarith [hξ.1, hη.1], by linarith [hxstar.2, hη.2]⟩, ?_⟩
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_sub] at hratio
    rw [show deriv (Gk k q) ξ = deriv (deriv (Gk k q)) η * (ξ - xstar) by linarith] at hratio
    have hcancel : (2 * (ξ - xstar)) * (Gk k q xstar - Gk k q 1)
        = (2 * (ξ - xstar)) * (-(1 / 2 : ℝ) * deriv (deriv (Gk k q)) η * (xstar - 1) ^ 2) := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hξne) hcancel

/-- Equation `eq:gain` of Corollary 1.2:
`G(x_*) = G(1) + 3 A a_k^2 q^{-6} + O_k(q^{-7})`. -/
theorem eq_gain (k : ℕ) (hk : 4 ≤ k) :
    ∃ (C : ℝ) (q0 : ℕ), ∀ q : ℕ, q0 ≤ q →
      ∀ xstar ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), stationaryEquation k q xstar →
        |Gk k q xstar - (Gk k q 1 + 3 * (Acoef k : ℝ) * (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 6)|
          ≤ C * (q : ℝ)⁻¹ ^ 7 := by
  obtain ⟨Cx, q0x, hCx⟩ := eq_xstar k hk
  obtain ⟨C2, hC2_nn, hC2⟩ := deriv2_Gk_expansion k hk
  have hak_pos : 0 < ak k := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold ak; nlinarith
  let Cx' : ℝ := max Cx 0
  let q0 : ℕ := max 10 q0x
  let C : ℝ := (1 / 2 : ℝ) * C2 * (ak k) ^ 2
    + (3 * (Acoef k : ℝ) + C2 / 2) * (2 * ak k * Cx' + Cx' ^ 2)
  refine ⟨C, q0, fun q hq xstar hxstar hstat => ?_⟩
  have hq10 : 10 ≤ q := le_trans (le_max_left _ _) hq
  have hqx : q0x ≤ q := le_trans (le_max_right _ _) hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hqpos.le
  have hh1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  obtain ⟨η, hη, htaylor⟩ :=
    taylor_Gk_at_stationary (k := k) (q := q) (by omega) (by omega) hxstar hstat
  have hx_bd : |xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2)| ≤ Cx' * (q : ℝ)⁻¹ ^ 3 :=
    (hCx q hqx xstar hxstar hstat).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsq_bd : |(xstar - 1) ^ 2 - (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4|
      ≤ (2 * ak k * Cx' + Cx' ^ 2) * (q : ℝ)⁻¹ ^ 5 := by
    set δ := xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2)
    rw [show (xstar - 1) ^ 2 - (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4
        = -(2 * ak k * (q : ℝ)⁻¹ ^ 2 * δ) + δ ^ 2 by dsimp [δ]; ring]
    have t := abs_add_le (-(2 * ak k * (q : ℝ)⁻¹ ^ 2 * δ)) (δ ^ 2)
    have h2ak_nn : 0 ≤ 2 * ak k := by positivity
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg h2ak_nn,
        abs_of_nonneg (sq_nonneg ((q : ℝ)⁻¹)), abs_of_nonneg (sq_nonneg δ)] at t
    have b1 : 2 * ak k * (q : ℝ)⁻¹ ^ 2 * |δ| ≤ 2 * ak k * Cx' * (q : ℝ)⁻¹ ^ 5 := by
      calc _ ≤ 2 * ak k * (q : ℝ)⁻¹ ^ 2 * (Cx' * (q : ℝ)⁻¹ ^ 3) :=
            mul_le_mul_of_nonneg_left hx_bd (by positivity)
        _ = _ := by ring
    have b2 : δ ^ 2 ≤ Cx' ^ 2 * (q : ℝ)⁻¹ ^ 5 := by
      have hds : δ ^ 2 ≤ (Cx' * (q : ℝ)⁻¹ ^ 3) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg δ) hx_bd 2
      calc δ ^ 2 ≤ Cx' ^ 2 * (q : ℝ)⁻¹ ^ 6 := by linarith
        _ ≤ Cx' ^ 2 * (q : ℝ)⁻¹ ^ 5 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 (by omega)) (sq_nonneg _)
    linarith
  have hD2_bd := hC2 q hq10 η hη
  have hD2_abs : |deriv (deriv (Gk k q)) η| ≤ (6 * (Acoef k : ℝ) + C2) * (q : ℝ)⁻¹ ^ 2 := by
    have t := abs_sub_abs_le_abs_sub (deriv (deriv (Gk k q)) η)
      (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2)
    have hD2_bd' : |deriv (deriv (Gk k q)) η - -(6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2)|
        ≤ C2 * (q : ℝ)⁻¹ ^ 3 := by
      have : deriv (deriv (Gk k q)) η - -(6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2)
          = deriv (deriv (Gk k q)) η - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2) := by ring
      rw [this]; exact hD2_bd
    rw [show -6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2 = -(6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2) by ring,
        abs_neg, abs_of_nonneg (by positivity : 0 ≤ 6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2)] at t
    have hC2_le : C2 * (q : ℝ)⁻¹ ^ 3 ≤ C2 * (q : ℝ)⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 (by omega)) hC2_nn
    rw [add_mul]; linarith only [t, hD2_bd', hC2_le]
  rw [show Gk k q xstar - (Gk k q 1 + 3 * (Acoef k : ℝ) * (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 6)
      = (Gk k q xstar - Gk k q 1) - 3 * (Acoef k : ℝ) * (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 6 by ring,
      htaylor]
  rw [show -(1 / 2 : ℝ) * deriv (deriv (Gk k q)) η * (xstar - 1) ^ 2
        - 3 * (Acoef k : ℝ) * (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 6
      = -((1 / 2 : ℝ) * (deriv (deriv (Gk k q)) η - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2))
          * ((ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4))
        - (1 / 2 : ℝ) * deriv (deriv (Gk k q)) η
          * ((xstar - 1) ^ 2 - (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4) by ring]
  have t := abs_sub
    (-((1 / 2 : ℝ) * (deriv (deriv (Gk k q)) η - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2))
      * ((ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4)))
    ((1 / 2 : ℝ) * deriv (deriv (Gk k q)) η
      * ((xstar - 1) ^ 2 - (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4))
  have b1 : |-((1 / 2 : ℝ) * (deriv (deriv (Gk k q)) η - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2))
        * ((ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4))|
      ≤ (1 / 2 : ℝ) * C2 * (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 7 := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (by positivity : 0 ≤ (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4)]
    calc (1 / 2 : ℝ) * |deriv (deriv (Gk k q)) η - (-6 * (Acoef k : ℝ) * (q : ℝ)⁻¹ ^ 2)|
            * ((ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4)
        ≤ (1 / 2 : ℝ) * (C2 * (q : ℝ)⁻¹ ^ 3) * ((ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2_bd (by norm_num)) (by positivity)
      _ = _ := by ring
  have b2 : |(1 / 2 : ℝ) * deriv (deriv (Gk k q)) η
        * ((xstar - 1) ^ 2 - (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 4)|
      ≤ (3 * (Acoef k : ℝ) + C2 / 2) * (2 * ak k * Cx' + Cx' ^ 2) * (q : ℝ)⁻¹ ^ 7 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc _ ≤ (1 / 2 : ℝ) * ((6 * (Acoef k : ℝ) + C2) * (q : ℝ)⁻¹ ^ 2)
            * ((2 * ak k * Cx' + Cx' ^ 2) * (q : ℝ)⁻¹ ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD2_abs (by norm_num)) hsq_bd
            (abs_nonneg _) (by positivity)
      _ = _ := by ring
  dsimp [C]; linarith

/-! ### Section 5: 4-term asymptotic expansion of `Bk` (`eq:asymptotic`) -/

private lemma stirling_sub_one (k : ℕ) (hk : 1 ≤ k) :
    (Nat.stirlingSecond k (k - 1) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num [Nat.stirlingSecond]
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hS := Nat.stirlingSecond_succ_succ (k' + 1) k'
      rw [show k' + 1 + 1 - 1 = k' + 1 by omega]
      rw [hS, Nat.cast_add, Nat.cast_mul, Nat.stirlingSecond_self, Nat.cast_one, mul_one]
      have ih' := ih hk1
      rw [show k' + 1 - 1 = k' by omega] at ih'
      rw [ih']; push_cast; ring

private lemma stirling_sub_two (k : ℕ) (hk : 2 ≤ k) :
    (Nat.stirlingSecond k (k - 2) : ℝ)
      = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (3 * (k : ℝ) - 5) / 24 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => norm_num [Nat.stirlingSecond]
      | succ k'' =>
        have hS := Nat.stirlingSecond_succ_succ (k'' + 2) k''
        rw [show k'' + 2 + 1 - 2 = k'' + 1 by omega]
        rw [hS, Nat.cast_add, Nat.cast_mul]
        have h1 := stirling_sub_one (k'' + 2) (by omega)
        rw [show k'' + 2 - 1 = k'' + 1 by omega] at h1
        have ih' := ih (by omega)
        rw [show k'' + 2 - 2 = k'' by omega] at ih'
        rw [h1, ih']; push_cast; ring

private lemma stirling_sub_three (k : ℕ) (hk : 3 ≤ k) :
    (Nat.stirlingSecond k (k - 3) : ℝ)
      = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) ^ 2 * ((k : ℝ) - 3) ^ 2 / 48 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k2 =>
        cases k2 with
        | zero => norm_num [Nat.stirlingSecond]
        | succ k3 =>
          have hS := Nat.stirlingSecond_succ_succ (k3 + 3) k3
          rw [show k3 + 3 + 1 - 3 = k3 + 1 by omega]
          rw [hS, Nat.cast_add, Nat.cast_mul]
          have h2 := stirling_sub_two (k3 + 3) (by omega)
          rw [show k3 + 3 - 2 = k3 + 1 by omega] at h2
          have ih' := ih (by omega)
          rw [show k3 + 3 - 3 = k3 by omega] at ih'
          rw [h2, ih']; push_cast; ring

private noncomputable def prodPoly (i : ℕ) : Polynomial ℝ :=
  ∏ s ∈ Finset.range i, (1 - Polynomial.C (2 * (s : ℝ)) * Polynomial.X)

private lemma coeff_prodPoly_succ (i n : ℕ) :
    (prodPoly (i + 1)).coeff (n + 1)
      = (prodPoly i).coeff (n + 1) - 2 * (i : ℝ) * (prodPoly i).coeff n := by
  unfold prodPoly
  rw [Finset.prod_range_succ, mul_sub, mul_one, Polynomial.coeff_sub,
      show (∏ s ∈ Finset.range i, (1 - Polynomial.C (2 * (s : ℝ)) * Polynomial.X))
          * (Polynomial.C (2 * (i : ℝ)) * Polynomial.X)
        = Polynomial.C (2 * (i : ℝ)) *
          ((∏ s ∈ Finset.range i, (1 - Polynomial.C (2 * (s : ℝ)) * Polynomial.X))
            * Polynomial.X) by ring,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]

private lemma coeff_prodPoly_0 (i : ℕ) : (prodPoly i).coeff 0 = 1 := by
  induction i with
  | zero => simp [prodPoly]
  | succ i ih =>
    unfold prodPoly at ih ⊢
    rw [Finset.prod_range_succ, mul_sub, mul_one, Polynomial.coeff_sub, ih,
        show (∏ s ∈ Finset.range i, (1 - Polynomial.C (2 * (s : ℝ)) * Polynomial.X))
            * (Polynomial.C (2 * (i : ℝ)) * Polynomial.X)
          = Polynomial.C (2 * (i : ℝ)) *
            ((∏ s ∈ Finset.range i, (1 - Polynomial.C (2 * (s : ℝ)) * Polynomial.X))
              * Polynomial.X) by ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_zero, mul_zero, sub_zero]

private lemma coeff_prodPoly_1 (i : ℕ) :
    (prodPoly i).coeff 1 = -(i : ℝ) * ((i : ℝ) - 1) := by
  induction i with
  | zero => simp [prodPoly, Polynomial.coeff_one]
  | succ i ih =>
    rw [coeff_prodPoly_succ i 0, ih, coeff_prodPoly_0]; push_cast; ring

private lemma coeff_prodPoly_2 (i : ℕ) :
    (prodPoly i).coeff 2
      = (i : ℝ) * ((i : ℝ) - 1) * ((i : ℝ) - 2) * (3 * (i : ℝ) - 1) / 6 := by
  induction i with
  | zero => simp [prodPoly, Polynomial.coeff_one]
  | succ i ih =>
    rw [coeff_prodPoly_succ i 1, ih, coeff_prodPoly_1]; push_cast; ring

private lemma coeff_prodPoly_3 (i : ℕ) :
    (prodPoly i).coeff 3
      = -(i : ℝ) ^ 2 * ((i : ℝ) - 1) ^ 2 * ((i : ℝ) - 2) * ((i : ℝ) - 3) / 6 := by
  induction i with
  | zero => simp [prodPoly, Polynomial.coeff_one]
  | succ i ih =>
    rw [coeff_prodPoly_succ i 2, ih, coeff_prodPoly_2]; push_cast; ring

private lemma coeff_bkPoly_eq_sum (k d : ℕ) (hd : d ≤ k) :
    (bkPoly k).coeff d
      = ∑ i ∈ Finset.range (d + 1),
          (Nat.stirlingSecond k (k - i) : ℝ) * (prodPoly (k - i)).coeff (d - i) := by
  have hsum_c : (bkPoly k).coeff d
      = ∑ i ∈ Finset.range (k + 1), (Nat.stirlingSecond k i : ℝ) *
          (Polynomial.X ^ (k - i) * prodPoly i).coeff d := by
    unfold bkPoly
    rw [← Polynomial.lcoeff_apply, map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.lcoeff_apply, mul_assoc, Polynomial.coeff_C_mul]; rfl
  rw [hsum_c]
  trans ∑ i ∈ Finset.range (k + 1), (Nat.stirlingSecond k (k - i) : ℝ) *
      (Polynomial.X ^ i * prodPoly (k - i)).coeff d
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + 1 - 1 - i = k - i by omega, show k - (k - i) = i by omega]
  · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))]
    · apply Finset.sum_congr rfl; intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_comm (Polynomial.X ^ i), Polynomial.coeff_mul_X_pow', if_pos hid]
    · intro i _ hi
      have hgt : d < i := by
        have : ¬ i < d + 1 := Finset.mem_range.not.mp hi; omega
      rw [mul_comm (Polynomial.X ^ i), Polynomial.coeff_mul_X_pow', if_neg (by omega), mul_zero]

private lemma cast_choose_three (n : ℕ) :
    (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  by_cases hn : 3 ≤ n
  · have h1 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n 2)
    have h2 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n 1)
    have h3 : (Nat.choose n 1 : ℝ) = (n : ℝ) := by exact_mod_cast Nat.choose_one_right n
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at h1 h2
    have hc2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by rw [h3] at h2; linarith
    rw [hc2] at h1; linarith
  · interval_cases n <;> norm_num [Nat.choose]

private lemma cast_choose_four (n : ℕ) :
    (Nat.choose n 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 := by
  by_cases hn : 4 ≤ n
  · have h1 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n 3)
    have h2 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n 2)
    have h3 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n 1)
    have h4 : (Nat.choose n 1 : ℝ) = (n : ℝ) := by exact_mod_cast Nat.choose_one_right n
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)] at h1 h2 h3
    have hc2 : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by rw [h4] at h3; linarith
    have hc3 : (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
      rw [hc2] at h2; linarith
    rw [hc3] at h1; linarith
  · interval_cases n <;> norm_num [Nat.choose]

private lemma cast_choose_two_all (n : ℕ) :
    (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  by_cases hn : 1 ≤ n
  · rw [Nat.choose_two_right]
    have hev : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have hc : ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_div hev (by norm_num)]; norm_num
    rw [hc, Nat.cast_mul, Nat.cast_sub hn]; push_cast; ring
  · have : n = 0 := by omega
    subst this; norm_num [Nat.choose]

/-- 4-term asymptotic expansion of `B_k(q)` in `h = 1/q`. -/
theorem eq_asymptotic_Bk (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q →
      let h := (q : ℝ)⁻¹
      |Bk k q - (1 - (Acoef k : ℝ) * h + (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2
        - ((Nat.choose (Acoef k) 3 : ℝ) - (Nat.choose k 3 : ℝ)
            - 3 * (Nat.choose k 4 : ℝ)) * h ^ 3)| ≤ C * h ^ 4 := by
  let P := bkPoly k
  have hc0 : P.coeff 0 = 1 := by
    rw [coeff_bkPoly_eq_sum k 0 (by omega)]
    simp [Nat.stirlingSecond_self, coeff_prodPoly_0]
  have hc1 : P.coeff 1 = -(Acoef k : ℝ) := by
    rw [coeff_bkPoly_eq_sum k 1 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, Nat.stirlingSecond_self, Nat.cast_one, one_mul, coeff_prodPoly_1,
      coeff_prodPoly_0, mul_one, stirling_sub_one k (by omega)]
    rw [Acoef_eq_choose_two, cast_choose_two_all]; ring
  have hc2 : P.coeff 2 = (Nat.choose (Acoef k) 2 : ℝ) := by
    rw [coeff_bkPoly_eq_sum k 2 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, Nat.stirlingSecond_self, Nat.cast_one, one_mul,
      coeff_prodPoly_2, coeff_prodPoly_1, coeff_prodPoly_0, mul_one,
      stirling_sub_one k (by omega), stirling_sub_two k (by omega)]
    rw [cast_choose_two_all (Acoef k), Acoef_eq_choose_two, cast_choose_two_all k,
        Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  have hc3 : P.coeff 3
      = -((Nat.choose (Acoef k) 3 : ℝ) - (Nat.choose k 3 : ℝ) - 3 * (Nat.choose k 4 : ℝ)) := by
    rw [coeff_bkPoly_eq_sum k 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl,
      Nat.stirlingSecond_self, Nat.cast_one, one_mul, coeff_prodPoly_3, coeff_prodPoly_2,
      coeff_prodPoly_1, coeff_prodPoly_0, mul_one, stirling_sub_one k (by omega),
      stirling_sub_two k (by omega), stirling_sub_three k (by omega)]
    rw [cast_choose_three (Acoef k), Acoef_eq_choose_two, cast_choose_two_all k,
        cast_choose_three k, cast_choose_four k,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast; ring
  let C : ℝ := ∑ d ∈ (Finset.range (P.natDegree + 1)).filter (fun d => 4 ≤ d), |P.coeff d|
  refine ⟨C, fun q hq => ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set h : ℝ := (q : ℝ)⁻¹
  have hh0 : 0 ≤ h := inv_nonneg.mpr hqpos.le
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have hBk_eval : Bk k q = P.eval h := (eval_bkPoly k (inv_ne_zero hqpos.ne')).symm
  rw [hBk_eval, Polynomial.eval_eq_sum_range]
  have hdeg_ge : 3 ≤ P.natDegree ∨ P.natDegree < 3 := le_or_gt 3 P.natDegree
  have hsplit : ∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d * h ^ d
      = P.coeff 0 + P.coeff 1 * h + P.coeff 2 * h ^ 2 + P.coeff 3 * h ^ 3
        + ∑ d ∈ (Finset.range (P.natDegree + 1)).filter (fun d => 4 ≤ d), P.coeff d * h ^ d := by
    let m := max 4 (P.natDegree + 1)
    have h1 : ∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d * h ^ d
        = ∑ d ∈ Finset.range m, P.coeff d * h ^ d := by
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro d _ hd
      have hgt : P.natDegree < d := by
        have := Finset.mem_range.not.mp hd; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    rw [h1, show ∑ d ∈ Finset.range m, P.coeff d * h ^ d
        = (∑ d ∈ Finset.range 4, P.coeff d * h ^ d)
          + ∑ d ∈ (Finset.range m).filter (fun d => 4 ≤ d), P.coeff d * h ^ d by
          have hunion : Finset.range 4 ∪ (Finset.range m).filter (fun d => 4 ≤ d)
              = Finset.range m := by
            ext d; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
            constructor
            · rintro (hd | ⟨hd, _⟩) <;> omega
            · intro hd; by_cases h4 : 4 ≤ d
              · exact Or.inr ⟨hd, h4⟩
              · exact Or.inl (by omega)
          have hdisj : Disjoint (Finset.range 4) ((Finset.range m).filter (fun d => 4 ≤ d)) := by
            rw [Finset.disjoint_left]; intro d h1 h2
            have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2; omega
          conv_lhs => rw [← hunion, Finset.sum_union hdisj]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    have htail : ∑ d ∈ (Finset.range m).filter (fun d => 4 ≤ d), P.coeff d * h ^ d
        = ∑ d ∈ (Finset.range (P.natDegree + 1)).filter (fun d => 4 ≤ d), P.coeff d * h ^ d := by
      symm
      apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono (le_max_right _ _)))
      intro d hd hnot
      have h4 : 4 ≤ d := (Finset.mem_filter.mp hd).2
      have hgt : P.natDegree < d := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h4⟩)
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    rw [htail]
  dsimp only
  rw [hsplit, hc0, hc1, hc2, hc3]
  rw [show 1 + -(Acoef k : ℝ) * h + (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2
        + -((Nat.choose (Acoef k) 3 : ℝ) - (Nat.choose k 3 : ℝ)
            - 3 * (Nat.choose k 4 : ℝ)) * h ^ 3
        + (∑ d ∈ (Finset.range (P.natDegree + 1)).filter (fun d => 4 ≤ d), P.coeff d * h ^ d)
        - (1 - (Acoef k : ℝ) * h + (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2
          - ((Nat.choose (Acoef k) 3 : ℝ) - (Nat.choose k 3 : ℝ)
              - 3 * (Nat.choose k 4 : ℝ)) * h ^ 3)
      = ∑ d ∈ (Finset.range (P.natDegree + 1)).filter (fun d => 4 ≤ d), P.coeff d * h ^ d by ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  dsimp [C]; rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro d hd
  have hd4 : 4 ≤ d := (Finset.mem_filter.mp hd).2
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh0 d)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 hd4) (abs_nonneg _)

/-! ### Section 6: Corollary 1.2 (`cor:loss`) and DP consequences -/

/-- **Corollary 1.2 (`cor:loss` of the paper)**. -/
theorem cor_loss (k : ℕ) (hk : 4 ≤ k) :
    ∃ (C : ℝ) (q0 : ℕ),
      (∀ q : ℕ, Odd q → q0 ≤ q →
        |Gk k q 1 - (Bk k q - (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)| ≤ C * (q : ℝ)⁻¹ ^ 5) ∧
      (∀ q : ℕ, Odd q → q0 ≤ q →
        ∀ xstar ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), stationaryEquation k q xstar →
          |xstar - (1 - ak k * (q : ℝ)⁻¹ ^ 2)| ≤ C * (q : ℝ)⁻¹ ^ 3) ∧
      (∀ q : ℕ, Odd q → q0 ≤ q →
        ∀ xstar ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), stationaryEquation k q xstar →
          |Gk k q xstar - (Gk k q 1 + 3 * (Acoef k : ℝ) * (ak k) ^ 2 * (q : ℝ)⁻¹ ^ 6)|
            ≤ C * (q : ℝ)⁻¹ ^ 7) ∧
      (∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
        (∃ u v : β, F.Adj u v) → q0 ≤ qOf F →
          let h := (qOf F : ℝ)⁻¹
          |uniformTuránDensity k (suspension F k)
            - (1 - (Acoef k : ℝ) * h + (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2
              - ((Nat.choose (Acoef k) 3 : ℝ) - (Nat.choose k 3 : ℝ)
                  - 3 * (Nat.choose k 4 : ℝ)) * h ^ 3)| ≤ C * h ^ 4) := by
  obtain ⟨C_loss, hloss⟩ := eq_loss k hk
  obtain ⟨C_x, q0_x, hx⟩ := eq_xstar k hk
  obtain ⟨C_g, q0_g, hg⟩ := eq_gain k hk
  obtain ⟨C_B, hB⟩ := eq_asymptotic_Bk k hk
  obtain ⟨q0_m, hm⟩ := thm_main k hk
  let C_x' := max C_x 0
  let C_g' := max C_g 0
  let C_loss' := max C_loss 0
  let C_B' := max C_B 0
  let C : ℝ := max (max C_loss' C_x') (max C_g' (C_B' + (Dcoef k : ℝ) + C_loss'
    + (3 * (Acoef k : ℝ) * (ak k) ^ 2 + C_g')))
  let q0 : ℕ := max (max 4 q0_m) (max q0_x q0_g)
  refine ⟨C, q0, ?_, ?_, ?_, ?_⟩
  · intro q _ hq
    have hq4 : 4 ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hq)
    have hC1 : C_loss ≤ C :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact (hloss q hq4).trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
  · intro q _ hq xstar hIcc hstat
    have hqx : q0_x ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq)
    have hC2 : C_x ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact (hx q hqx xstar hIcc hstat).trans (mul_le_mul_of_nonneg_right hC2 (by positivity))
  · intro q _ hq xstar hIcc hstat
    have hqg : q0_g ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq)
    have hC3 : C_g ≤ C :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (hg q hqg xstar hIcc hstat).trans (mul_le_mul_of_nonneg_right hC3 (by positivity))
  · intro β _ _ F hedge hq
    have hq4 : 4 ≤ qOf F := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hq)
    have hqm : q0_m ≤ qOf F := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hq)
    have hqg : q0_g ≤ qOf F := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq)
    set h : ℝ := (qOf F : ℝ)⁻¹
    have hh0 : 0 ≤ h := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ qOf F))
    set T3 : ℝ := 1 - (Acoef k : ℝ) * h + (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2
      - ((Nat.choose (Acoef k) 3 : ℝ) - (Nat.choose k 3 : ℝ) - 3 * (Nat.choose k 4 : ℝ)) * h ^ 3
    have hBk_bd : |Bk k (qOf F) - T3| ≤ C_B' * h ^ 4 :=
      (hB (qOf F) (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hC_ge : C_B' + (Dcoef k : ℝ) + C_loss'
        + (3 * (Acoef k : ℝ) * (ak k) ^ 2 + C_g') ≤ C :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨heven, hodd⟩ := hm F hedge hqm
    rcases Nat.even_or_odd (qOf F) with hE | hO
    · rw [heven hE]
      have hpos : 0 ≤ (Dcoef k : ℝ) + C_loss' + (3 * (Acoef k : ℝ) * (ak k) ^ 2 + C_g') := by
        positivity
      exact hBk_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh0 4))
    · obtain ⟨xstar, _, hIcc, hstat, hdens, _, _⟩ := hodd hO
      rw [hdens]
      have hL : |Gk k (qOf F) 1 - Bk k (qOf F)| ≤ ((Dcoef k : ℝ) + C_loss') * h ^ 4 := by
        have hl := (hloss (qOf F) hq4).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity) :
            C_loss * h ^ 5 ≤ C_loss' * h ^ 5)
        have h1 : C_loss' * h ^ 5 ≤ C_loss' * h ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 (by omega)) (le_max_right _ _)
        rw [show Gk k (qOf F) 1 - Bk k (qOf F)
            = (Gk k (qOf F) 1 - (Bk k (qOf F) - (Dcoef k : ℝ) * h ^ 4))
              - (Dcoef k : ℝ) * h ^ 4 by ring]
        have t := abs_sub (Gk k (qOf F) 1 - (Bk k (qOf F) - (Dcoef k : ℝ) * h ^ 4))
          ((Dcoef k : ℝ) * h ^ 4)
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh0 4))] at t
        linarith
      have hG : |Gk k (qOf F) xstar - Gk k (qOf F) 1|
          ≤ (3 * (Acoef k : ℝ) * (ak k) ^ 2 + C_g') * h ^ 4 := by
        have hgg := (hg (qOf F) hqg xstar hIcc hstat).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity) :
            C_g * h ^ 7 ≤ C_g' * h ^ 7)
        have h1 : C_g' * h ^ 7 ≤ C_g' * h ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 (by omega)) (le_max_right _ _)
        have h2 : 3 * (Acoef k : ℝ) * (ak k) ^ 2 * h ^ 6
            ≤ 3 * (Acoef k : ℝ) * (ak k) ^ 2 * h ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 (by omega)) (by positivity)
        rw [show Gk k (qOf F) xstar - Gk k (qOf F) 1
            = (Gk k (qOf F) xstar - (Gk k (qOf F) 1 + 3 * (Acoef k : ℝ) * (ak k) ^ 2 * h ^ 6))
              + 3 * (Acoef k : ℝ) * (ak k) ^ 2 * h ^ 6 by ring]
        have t := abs_add_le
          (Gk k (qOf F) xstar - (Gk k (qOf F) 1 + 3 * (Acoef k : ℝ) * (ak k) ^ 2 * h ^ 6))
          (3 * (Acoef k : ℝ) * (ak k) ^ 2 * h ^ 6)
        have hpos6 : 0 ≤ 3 * (Acoef k : ℝ) * (ak k) ^ 2 * h ^ 6 := by positivity
        rw [abs_of_nonneg hpos6] at t
        linarith
      dsimp only
      change |Gk k (qOf F) xstar - T3| ≤ C * h ^ 4
      rw [show Gk k (qOf F) xstar - T3
          = (Gk k (qOf F) xstar - Gk k (qOf F) 1)
            + (Gk k (qOf F) 1 - Bk k (qOf F)) + (Bk k (qOf F) - T3) by ring]
      have t1 := abs_add_le
        ((Gk k (qOf F) xstar - Gk k (qOf F) 1) + (Gk k (qOf F) 1 - Bk k (qOf F)))
        (Bk k (qOf F) - T3)
      have t2 := abs_add_le (Gk k (qOf F) xstar - Gk k (qOf F) 1) (Gk k (qOf F) 1 - Bk k (qOf F))
      have hmul := mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hh0 4)
      linarith

/-- For every `k ≥ 4`, the dual DP colour function `P^*_DP(K_k, q)` is not eventually
equal to a single polynomial in `q` (resolving Question 5 of Mudrock–Sharbel). -/
theorem dualDPColorFunction_not_eventually_polynomial (k : ℕ) (hk : 4 ≤ k) :
    ¬ ∃ (Q : Polynomial ℝ) (q0 : ℕ),
      ∀ q : ℕ, q0 ≤ q → (dualDPColorFunction k q : ℝ) = Q.eval (q : ℝ) := by
  rintro ⟨Q, q0, hQ⟩
  obtain ⟨heven, _, ⟨q0_o, _, hodd⟩⟩ := thm_DP k hk
  obtain ⟨C, hloss⟩ := eq_loss k hk
  have hQ_eq : Q = PjPoly k := by
    apply Polynomial.eq_of_infinite_eval_eq
    let f : ℕ → ℝ := fun n => ((2 * (n + max q0 (8 * 2 ^ Nat.choose k 2)) : ℕ) : ℝ)
    have hinj : Function.Injective f := fun n m heq => by
      have h' : ((2 * (n + max q0 (8 * 2 ^ Nat.choose k 2)) : ℕ) : ℝ)
          = ((2 * (m + max q0 (8 * 2 ^ Nat.choose k 2)) : ℕ) : ℝ) := heq
      have : 2 * (n + max q0 (8 * 2 ^ Nat.choose k 2))
          = 2 * (m + max q0 (8 * 2 ^ Nat.choose k 2)) := by exact_mod_cast h'
      omega
    exact Set.infinite_of_injective_forall_mem hinj fun n => by
      set q := 2 * (n + max q0 (8 * 2 ^ Nat.choose k 2))
      change Q.eval (q : ℝ) = (PjPoly k).eval (q : ℝ)
      rw [← hQ q (by omega), heven q ⟨n + max q0 (8 * 2 ^ Nat.choose k 2), by omega⟩ (by omega),
          eval_PjPoly]
  have hD_pos : (0 : ℝ) < (Dcoef k : ℝ) := by
    unfold Dcoef; exact_mod_cast Nat.mul_pos (by norm_num) (Nat.choose_pos hk)
  let M : ℕ := max (max q0 q0_o) (max 4 (Nat.ceil (max C 0 / (Dcoef k : ℝ)) + 1))
  let q : ℕ := 2 * M + 1
  have hq_odd : Odd q := ⟨M, rfl⟩
  have hq_ge : M ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hEq : Wk k q 1 = Pj k (q : ℝ) := by
    rw [← hodd q hq_odd (by omega), hQ q (by omega), hQ_eq, eval_PjPoly]
  have hGB : Gk k q 1 = Bk k q := by
    rw [Gk_one_eq_Wk_div, Bk_eq_Pj_div, hEq]
  have hl := hloss q (by omega)
  rw [hGB, show Bk k q - (Bk k q - (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4)
      = (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 by ring,
      abs_of_nonneg (by positivity)] at hl
  have hC_lt : max C 0 < (Dcoef k : ℝ) * (q : ℝ) := by
    have h1 : max C 0 / (Dcoef k : ℝ) < (q : ℝ) := by
      have : Nat.ceil (max C 0 / (Dcoef k : ℝ)) + 1 ≤ q := by omega
      have hceil : max C 0 / (Dcoef k : ℝ) ≤ (Nat.ceil (max C 0 / (Dcoef k : ℝ)) : ℝ) :=
        Nat.le_ceil _
      have hcast : (Nat.ceil (max C 0 / (Dcoef k : ℝ)) : ℝ) + 1 ≤ (q : ℝ) := by
        exact_mod_cast this
      linarith
    have := (div_lt_iff₀ hD_pos).mp h1
    linarith
  have hbad : C * (q : ℝ)⁻¹ ^ 5 < (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 := by
    have h1 : C * (q : ℝ)⁻¹ < (Dcoef k : ℝ) := by
      calc C * (q : ℝ)⁻¹ ≤ max C 0 * (q : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hq_pos.le)
        _ < (Dcoef k : ℝ) * (q : ℝ) * (q : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_right hC_lt (inv_pos.mpr hq_pos)
        _ = (Dcoef k : ℝ) := by field_simp [hq_pos.ne']
    calc C * (q : ℝ)⁻¹ ^ 5 = (C * (q : ℝ)⁻¹) * (q : ℝ)⁻¹ ^ 4 := by ring
      _ < (Dcoef k : ℝ) * (q : ℝ)⁻¹ ^ 4 :=
          mul_lt_mul_of_pos_right h1 (pow_pos (inv_pos.mpr hq_pos) 4)
  linarith

/-- For every `k ≥ 4` and all sufficiently large odd `q = χ(F) - 1`,
the uniform Turán density of the suspension strictly exceeds `P^*_DP(K_k, q) / q^k`. -/
theorem odd_density_strictly_gt_dualDP_normalized (k : ℕ) (hk : 4 ≤ k) :
    ∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → Odd (qOf F) → q0 ≤ qOf F →
        (dualDPColorFunction k (qOf F) : ℝ) / (qOf F : ℝ) ^ k
          < uniformTuránDensity k (suspension F k) := by
  obtain ⟨q0_m, hm⟩ := thm_main k hk
  obtain ⟨_, _, ⟨q0_o, _, hodd⟩⟩ := thm_DP k hk
  obtain ⟨C, q0_g, hg⟩ := eq_gain k hk
  have hA_pos : (0 : ℝ) < (Acoef k : ℝ) := by
    rw [Acoef_eq_choose_two]; exact_mod_cast Nat.choose_pos (by omega : 2 ≤ k)
  have hak_pos : 0 < ak k := by
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold ak; nlinarith
  let lead : ℝ := 3 * (Acoef k : ℝ) * (ak k) ^ 2
  have hlead_pos : 0 < lead := by positivity
  refine ⟨max (max q0_m q0_o) (max q0_g (Nat.ceil (max C 0 / lead) + 1)),
    fun F hedge hO hq => ?_⟩
  have hqm : q0_m ≤ qOf F := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hq)
  have hqo : q0_o ≤ qOf F := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hq)
  have hqg : q0_g ≤ qOf F := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq)
  have hqC : Nat.ceil (max C 0 / lead) + 1 ≤ qOf F :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq)
  have hq_pos : (0 : ℝ) < (qOf F : ℝ) := by exact_mod_cast (by omega : 0 < qOf F)
  obtain ⟨_, hodd_m⟩ := hm F hedge hqm
  obtain ⟨xstar, _, hIcc, hstat, hdens, _, _⟩ := hodd_m hO
  rw [hdens, hodd (qOf F) hO hqo, ← Gk_one_eq_Wk_div]
  have hgain := (abs_le.mp (hg (qOf F) hqg xstar hIcc hstat)).1
  have hC_lt : C * (qOf F : ℝ)⁻¹ < lead := by
    have h1 : max C 0 / lead < (qOf F : ℝ) := by
      have hceil : max C 0 / lead ≤ (Nat.ceil (max C 0 / lead) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (max C 0 / lead) : ℝ) + 1 ≤ (qOf F : ℝ) := by exact_mod_cast hqC
      linarith
    have h2 : max C 0 < lead * (qOf F : ℝ) := by
      have := (div_lt_iff₀ hlead_pos).mp h1; linarith
    calc C * (qOf F : ℝ)⁻¹ ≤ max C 0 * (qOf F : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hq_pos.le)
      _ < lead * (qOf F : ℝ) * (qOf F : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_right h2 (inv_pos.mpr hq_pos)
      _ = lead := by field_simp [hq_pos.ne']
  have hdiff_pos : 0 < lead * (qOf F : ℝ)⁻¹ ^ 6 - C * (qOf F : ℝ)⁻¹ ^ 7 := by
    rw [show lead * (qOf F : ℝ)⁻¹ ^ 6 - C * (qOf F : ℝ)⁻¹ ^ 7
        = (lead - C * (qOf F : ℝ)⁻¹) * (qOf F : ℝ)⁻¹ ^ 6 by ring]
    exact mul_pos (by linarith) (pow_pos (inv_pos.mpr hq_pos) 6)
  change -(C * (qOf F : ℝ)⁻¹ ^ 7) ≤
    Gk k (qOf F) xstar - (Gk k (qOf F) 1 + lead * (qOf F : ℝ)⁻¹ ^ 6) at hgain
  linarith

end UniformTuran
