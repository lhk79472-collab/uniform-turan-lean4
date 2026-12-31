import MathPaper.UniformTuran.Section6Rigidity
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Near equality for a three-cycle

This file formalizes the near-equality analysis for a permutation moving
exactly three labels.  Near equality forces all mass outside the fixed
diagonals and the three cycle patterns to be small; the marginal equations
then make each of the three patterns constant around the cycle, yielding
a matching.  Hence an irreducible coupling cannot be close to charge three
in this case.
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

abbrev ThreeCycleGood (σ : Equiv.Perm (Fin q)) (x y z : Fin q) : Prop :=
  (σ x = x ∧ y = x ∧ z = x) ∨
    (σ x ≠ x ∧ ((y = x ∧ z = x) ∨ (y = x ∧ z = σ x) ∨ (y = σ x ∧ z = σ x)))

noncomputable def threeCycleBadWeight (σ : Equiv.Perm (Fin q))
    (x y z : Fin q) : ℝ :=
  if ThreeCycleGood σ x y z then 0 else 1

lemma threeCycleBadWeight_nonneg (σ : Equiv.Perm (Fin q)) (x y z : Fin q) :
    0 ≤ threeCycleBadWeight σ x y z := by
  unfold threeCycleBadWeight
  split_ifs <;> norm_num

lemma violation_eq_one_iff_of_moved {σ : Equiv.Perm (Fin q)} {x : Fin q}
    (hx : σ x ≠ x) {y z : Fin q} :
    violation σ x y z = 1 ↔
      (y = x ∧ z = x) ∨ (y = x ∧ z = σ x) ∨ (y = σ x ∧ z = σ x) := by
  classical
  unfold violation
  constructor
  · intro hv
    by_cases hxy : x = y
    · by_cases hyz : y = z
      · have hzx : ¬ z = σ x := by
          intro h
          rw [if_pos hxy, if_pos hyz, if_pos h] at hv
          norm_num at hv
        refine Or.inl ⟨hxy.symm, hyz.symm.trans hxy.symm⟩
      · have hzx : z = σ x := by
          by_contra h
          rw [if_pos hxy, if_neg hyz, if_neg h] at hv
          norm_num at hv
        exact Or.inr (Or.inl ⟨hxy.symm, hzx⟩)
    · by_cases hyz : y = z
      · have hzx : z = σ x := by
          by_contra h
          rw [if_neg hxy, if_pos hyz, if_neg h] at hv
          norm_num at hv
        exact Or.inr (Or.inr ⟨hyz.trans hzx, hzx⟩)
      · exfalso
        rw [if_neg hxy, if_neg hyz] at hv
        split_ifs at hv <;> omega
  · rintro (⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩)
    · subst y
      subst z
      have hne : x ≠ σ x := fun h => hx h.symm
      simp [violation, hne]
    · subst y
      subst z
      have hne : x ≠ σ x := fun h => hx h.symm
      simp [violation, hne]
    · subst y
      subst z
      have hne : x ≠ σ x := fun h => hx h.symm
      simp [violation, hne]

lemma threeCycle_pointwise_charge {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) (x y z : Fin q) :
    L x y z * ((if σ x = x then (0 : ℝ) else 1)
        + threeCycleBadWeight σ x y z)
      ≤ L x y z * (violation σ x y z : ℝ) := by
  classical
  by_cases hfix : σ x = x
  · by_cases hgood : ThreeCycleGood σ x y z
    · have hyx : y = x := by
        rcases hgood with ⟨_, rfl, rfl⟩ | ⟨hne, _⟩
        · rfl
        · exact (hne hfix).elim
      have hzx : z = x := by
        rcases hgood with ⟨_, _, rfl⟩ | ⟨hne, _⟩
        · rfl
        · exact (hne hfix).elim
      have hv : violation σ x y z = 0 := by
        rw [violation_eq_zero_iff]
        exact ⟨hyx.symm, hyx.trans hzx.symm, by rw [hzx, hfix]⟩
      have hbad : threeCycleBadWeight σ x y z = 0 := by
        simp [threeCycleBadWeight, hgood]
      rw [hfix, hbad, hv]
      norm_num
    · have hbad : threeCycleBadWeight σ x y z = 1 := by
        simp [threeCycleBadWeight, hgood]
      have hv : 1 ≤ violation σ x y z := by
        by_contra hnt
        have hv0 : violation σ x y z = 0 := by omega
        rcases (violation_eq_zero_iff σ x y z).mp hv0 with ⟨hxy, hyz, hzx⟩
        apply hgood
        left
        refine ⟨hfix, hxy.symm, ?_⟩
        exact (hxy.trans hyz).symm
      rw [hfix]
      simp [hbad]
      have hvR : (1 : ℝ) ≤ (violation σ x y z : ℝ) := by exact_mod_cast hv
      simpa using mul_le_mul_of_nonneg_left hvR (hL.1 x y z)
  · by_cases hgood : ThreeCycleGood σ x y z
    · have hpat : (y = x ∧ z = x) ∨ (y = x ∧ z = σ x) ∨
          (y = σ x ∧ z = σ x) := by
        rcases hgood with ⟨hf, _⟩ | ⟨_, hpat⟩
        · exact (hfix hf).elim
        · exact hpat
      have hv : violation σ x y z = 1 :=
        (violation_eq_one_iff_of_moved hfix).mpr hpat
      have hbad : threeCycleBadWeight σ x y z = 0 := by
        simp [threeCycleBadWeight, hgood]
      simp [hfix, hbad, hv]
    · have hbad : threeCycleBadWeight σ x y z = 1 := by
        simp [threeCycleBadWeight, hgood]
      have hvge : 1 ≤ violation σ x y z := violation_ge_one_of_moved σ hfix y z
      have hvne : violation σ x y z ≠ 1 := by
        intro hv
        apply hgood
        right
        refine ⟨hfix, ?_⟩
        exact (violation_eq_one_iff_of_moved hfix).mp hv
      have hv2 : 2 ≤ violation σ x y z := by omega
      have hv2R : (2 : ℝ) ≤ (violation σ x y z : ℝ) := by exact_mod_cast hv2
      simp [hfix, hbad]
      norm_num
      exact mul_le_mul_of_nonneg_left hv2R (hL.1 x y z)

lemma threeCycle_bad_mass_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) {ε : ℝ}
    (hmoved : ((Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)).card = 3)
    (hC : charge L σ ≤ 3 + ε) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * threeCycleBadWeight σ x y z) ≤ ε := by
  classical
  let moved : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)
  have hpoint := threeCycle_pointwise_charge hL σ
  have hsumle : 3 + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) ≤ charge L σ := by
    have hsum : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if σ x = x then (0 : ℝ) else 1)
          + threeCycleBadWeight σ x y z)) ≤ charge L σ := by
      unfold charge
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      exact hpoint x y z
    have hbase : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if σ x = x then (0 : ℝ) else 1)) = 3 := by
      calc
        (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * (if σ x = x then (0 : ℝ) else 1))
            = ∑ x : Fin q, (if σ x = x then (0 : ℝ) else 1) := by
              apply Finset.sum_congr rfl
              intro x _
              by_cases hx : σ x = x
              · simp [hx]
              · simp [hx, hL.2.1 x]
        _ = ∑ x ∈ moved, (1 : ℝ) := by
              have hfun : (fun x : Fin q => (if σ x = x then (0 : ℝ) else 1))
                  = fun x : Fin q => if σ x ≠ x then (1 : ℝ) else 0 := by
                funext x
                by_cases hx : σ x = x <;> simp [hx]
              rw [hfun, ← Finset.sum_filter]
        _ = (moved.card : ℝ) := by simp
        _ = 3 := by rw [show moved.card = 3 from hmoved]; norm_num
    calc
      3 + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * threeCycleBadWeight σ x y z)
          = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (if σ x = x then (0 : ℝ) else 1))
            + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * threeCycleBadWeight σ x y z) := by rw [hbase]
      _ = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          (L x y z * (if σ x = x then (0 : ℝ) else 1)
            + L x y z * threeCycleBadWeight σ x y z)) := by
              simp_rw [Finset.sum_add_distrib]
      _ ≤ charge L σ := by simpa [mul_add] using hsum
  linarith

lemma sum_first_pair {L : Fin q → Fin q → Fin q → ℝ} (x a b : Fin q) :
    (∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if y = a ∧ z = b then (1 : ℝ) else 0)) = L x a b := by
  classical
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro z _ hz
      simp [hz]
    · intro h
      exact (h (Finset.mem_univ b)).elim
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro z _
    simp [hy]
  · intro h
    exact (h (Finset.mem_univ a)).elim

lemma sum_second_pair {L : Fin q → Fin q → Fin q → ℝ} (y0 a b : Fin q) :
    (∑ x : Fin q, ∑ z : Fin q,
      L x y0 z * (if x = a ∧ z = b then (1 : ℝ) else 0)) = L a y0 b := by
  classical
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro z _ hz
      simp [hz]
    · intro h
      exact (h (Finset.mem_univ b)).elim
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro z _
    simp [hx]
  · intro h
    exact (h (Finset.mem_univ a)).elim

lemma sum_third_pair {L : Fin q → Fin q → Fin q → ℝ} (z0 a b : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q,
      L x y z0 * (if x = a ∧ y = b then (1 : ℝ) else 0)) = L a b z0 := by
  classical
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact (h (Finset.mem_univ b)).elim
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    simp [hx]
  · intro h
    exact (h (Finset.mem_univ a)).elim

lemma threeCycleGood_second {σ : Equiv.Perm (Fin q)} {x : Fin q}
    (hx : σ x ≠ x) (u z : Fin q) :
    ThreeCycleGood σ u x z ↔
      (u = x ∧ z = x) ∨ (u = x ∧ z = σ x) ∨ (u = σ.symm x ∧ z = x) := by
  classical
  constructor
  · intro h
    rcases h with ⟨hu, hxu, hzu⟩ | ⟨hune, hpat⟩
    · exfalso
      have hσx : σ x = x := by
        rw [hxu]
        exact hu
      exact hx hσx
    · rcases hpat with ⟨hxu, hzu⟩ | ⟨hxu, hzu⟩ | ⟨hxu, hzu⟩
      · left
        exact ⟨hxu.symm, hzu.trans hxu.symm⟩
      · right; left
        have hσx : σ x = σ u := congrArg σ hxu
        exact ⟨hxu.symm, hzu.trans hσx.symm⟩
      · right; right
        have hsymm : σ.symm x = u := by simpa using congrArg σ.symm hxu
        refine ⟨hsymm.symm, ?_⟩
        exact hzu.trans hxu.symm
  · rintro (⟨hux, hzx⟩ | ⟨hux, hzx⟩ | ⟨hux, hzx⟩)
    · subst u
      subst z
      right
      exact ⟨hx, Or.inl ⟨rfl, rfl⟩⟩
    · subst u
      subst z
      right
      exact ⟨hx, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · subst z
      have hσu : σ u = x := by rw [hux]; simp
      have hune : σ u ≠ u := by
        rw [hσu]
        intro h_xu
        apply hx
        rw [h_xu]
        exact hσu.trans h_xu
      right
      exact ⟨hune, Or.inr (Or.inr ⟨hσu.symm, hσu.symm⟩)⟩

lemma threeCycleGood_third {σ : Equiv.Perm (Fin q)} {x : Fin q}
    (hx : σ x ≠ x) (u y : Fin q) :
    ThreeCycleGood σ u y x ↔
      (u = x ∧ y = x) ∨ (u = σ.symm x ∧ y = σ.symm x)
        ∨ (u = σ.symm x ∧ y = x) := by
  classical
  constructor
  · intro h
    rcases h with ⟨hu, hyu, hxu⟩ | ⟨hune, hpat⟩
    · exfalso
      have hσx : σ x = x := by rw [hxu]; exact hu
      exact hx hσx
    · rcases hpat with ⟨hyu, hxu⟩ | ⟨hyu, hxu⟩ | ⟨hyu, hxu⟩
      · left
        refine ⟨?_, ?_⟩
        · exact hxu.symm
        · exact hyu.trans hxu.symm
      · right; left
        have hsymm : σ.symm x = u := by simpa using congrArg σ.symm hxu
        exact ⟨hsymm.symm, hyu.trans hsymm.symm⟩
      · right; right
        have hsymm : σ.symm x = u := by simpa using congrArg σ.symm hxu
        exact ⟨hsymm.symm, hyu.trans hxu.symm⟩
  · rintro (⟨hux, hyx⟩ | ⟨hux, hyx⟩ | ⟨hux, hyx⟩)
    · subst u
      subst y
      right
      exact ⟨hx, Or.inl ⟨rfl, rfl⟩⟩
    · have hyu : y = u := hyx.trans hux.symm
      rw [hyu]
      have hσu : σ u = x := by rw [hux]; simp
      have hune : σ u ≠ u := by
        rw [hσu]
        intro h_xu
        apply hx
        rw [h_xu]
        exact hσu.trans h_xu
      right
      exact ⟨hune, Or.inr (Or.inl ⟨rfl, hσu.symm⟩)⟩
    · subst y
      have hσu : σ u = x := by rw [hux]; simp
      have hune : σ u ≠ u := by
        rw [hσu]
        intro h_xu
        apply hx
        rw [h_xu]
        exact hσu.trans h_xu
      right
      exact ⟨hune, Or.inr (Or.inr ⟨hσu.symm, hσu.symm⟩)⟩

lemma threeCycle_first_good_sum {L : Fin q → Fin q → Fin q → ℝ}
    {σ : Equiv.Perm (Fin q)} {x : Fin q} (hx : σ x ≠ x) :
    (∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if ThreeCycleGood σ x y z then (1 : ℝ) else 0))
      = L x x x + L x x (σ x) + L x (σ x) (σ x) := by
  classical
  have hcond : ∀ y z : Fin q,
      (if ThreeCycleGood σ x y z then (1 : ℝ) else 0)
        = (if y = x ∧ z = x then (1 : ℝ) else 0)
          + (if y = x ∧ z = σ x then (1 : ℝ) else 0)
          + (if y = σ x ∧ z = σ x then (1 : ℝ) else 0) := by
    intro y z
    by_cases hyx : y = x <;> by_cases hzx : z = x <;>
      by_cases hys : y = σ x <;> by_cases hzs : z = σ x <;>
      simp_all [ThreeCycleGood, hx]
  calc
    (∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if ThreeCycleGood σ x y z then (1 : ℝ) else 0))
        = (∑ y : Fin q, ∑ z : Fin q,
          L x y z * ((if y = x ∧ z = x then (1 : ℝ) else 0)
            + (if y = x ∧ z = σ x then (1 : ℝ) else 0)
            + (if y = σ x ∧ z = σ x then (1 : ℝ) else 0))) := by
              apply Finset.sum_congr rfl
              intro y _
              apply Finset.sum_congr rfl
              intro z _
              rw [hcond y z]
    _ = (∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if y = x ∧ z = x then (1 : ℝ) else 0))
        + (∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if y = x ∧ z = σ x then (1 : ℝ) else 0))
        + (∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if y = σ x ∧ z = σ x then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
    _ = L x x x + L x x (σ x) + L x (σ x) (σ x) := by
          rw [sum_first_pair (L := L) x x x,
            sum_first_pair (L := L) x x (σ x),
            sum_first_pair (L := L) x (σ x) (σ x)]

lemma symm_apply_ne_of_apply_ne {σ : Equiv.Perm (Fin q)} {x : Fin q}
    (hx : σ x ≠ x) : σ.symm x ≠ x := by
  intro h
  apply hx
  simpa using (congrArg σ h).symm

lemma threeCycle_second_good_sum {L : Fin q → Fin q → Fin q → ℝ}
    {σ : Equiv.Perm (Fin q)} {x : Fin q} (hx : σ x ≠ x) :
    (∑ u : Fin q, ∑ z : Fin q,
      L u x z * (if ThreeCycleGood σ u x z then (1 : ℝ) else 0))
      = L x x x + L x x (σ x)
        + L (σ.symm x) (σ (σ.symm x)) (σ (σ.symm x)) := by
  classical
  have hpne : σ.symm x ≠ x := symm_apply_ne_of_apply_ne hx
  have hcond : ∀ u z : Fin q,
      (if ThreeCycleGood σ u x z then (1 : ℝ) else 0)
        = (if u = x ∧ z = x then (1 : ℝ) else 0)
          + (if u = x ∧ z = σ x then (1 : ℝ) else 0)
          + (if u = σ.symm x ∧ z = x then (1 : ℝ) else 0) := by
    intro u z
    by_cases hux : u = x <;> by_cases hzx : z = x <;>
      by_cases hup : u = σ.symm x <;> by_cases hzs : z = σ x <;>
      simp_all [threeCycleGood_second hx, hpne, hx]
  calc
    (∑ u : Fin q, ∑ z : Fin q,
      L u x z * (if ThreeCycleGood σ u x z then (1 : ℝ) else 0))
        = (∑ u : Fin q, ∑ z : Fin q,
          L u x z * ((if u = x ∧ z = x then (1 : ℝ) else 0)
            + (if u = x ∧ z = σ x then (1 : ℝ) else 0)
            + (if u = σ.symm x ∧ z = x then (1 : ℝ) else 0))) := by
              apply Finset.sum_congr rfl
              intro u _
              apply Finset.sum_congr rfl
              intro z _
              rw [hcond u z]
    _ = (∑ u : Fin q, ∑ z : Fin q,
          L u x z * (if u = x ∧ z = x then (1 : ℝ) else 0))
        + (∑ u : Fin q, ∑ z : Fin q,
          L u x z * (if u = x ∧ z = σ x then (1 : ℝ) else 0))
        + (∑ u : Fin q, ∑ z : Fin q,
          L u x z * (if u = σ.symm x ∧ z = x then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
    _ = L x x x + L x x (σ x)
          + L (σ.symm x) (σ (σ.symm x)) (σ (σ.symm x)) := by
            rw [sum_second_pair (L := L) x x x,
              sum_second_pair (L := L) x x (σ x),
              sum_second_pair (L := L) x (σ.symm x) x]
            simp

lemma threeCycle_third_good_sum {L : Fin q → Fin q → Fin q → ℝ}
    {σ : Equiv.Perm (Fin q)} {x : Fin q} (hx : σ x ≠ x) :
    (∑ u : Fin q, ∑ y : Fin q,
      L u y x * (if ThreeCycleGood σ u y x then (1 : ℝ) else 0))
      = L x x x + L (σ.symm x) (σ.symm x) x
        + L (σ.symm x) x x := by
  classical
  have hpne : σ.symm x ≠ x := symm_apply_ne_of_apply_ne hx
  have hcond : ∀ u y : Fin q,
      (if ThreeCycleGood σ u y x then (1 : ℝ) else 0)
        = (if u = x ∧ y = x then (1 : ℝ) else 0)
          + (if u = σ.symm x ∧ y = σ.symm x then (1 : ℝ) else 0)
          + (if u = σ.symm x ∧ y = x then (1 : ℝ) else 0) := by
    intro u y
    by_cases hux : u = x <;> by_cases hyx : y = x <;>
      by_cases hup : u = σ.symm x <;> by_cases hyp : y = σ.symm x <;>
      simp_all [threeCycleGood_third hx, hpne, hx]
  calc
    (∑ u : Fin q, ∑ y : Fin q,
      L u y x * (if ThreeCycleGood σ u y x then (1 : ℝ) else 0))
        = (∑ u : Fin q, ∑ y : Fin q,
          L u y x * ((if u = x ∧ y = x then (1 : ℝ) else 0)
            + (if u = σ.symm x ∧ y = σ.symm x then (1 : ℝ) else 0)
            + (if u = σ.symm x ∧ y = x then (1 : ℝ) else 0))) := by
              apply Finset.sum_congr rfl
              intro u _
              apply Finset.sum_congr rfl
              intro y _
              rw [hcond u y]
    _ = (∑ u : Fin q, ∑ y : Fin q,
          L u y x * (if u = x ∧ y = x then (1 : ℝ) else 0))
        + (∑ u : Fin q, ∑ y : Fin q,
          L u y x * (if u = σ.symm x ∧ y = σ.symm x then (1 : ℝ) else 0))
        + (∑ u : Fin q, ∑ y : Fin q,
          L u y x * (if u = σ.symm x ∧ y = x then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
    _ = L x x x + L (σ.symm x) (σ.symm x) x
          + L (σ.symm x) x x := by
            rw [sum_third_pair (L := L) x x x,
              sum_third_pair (L := L) x (σ.symm x) (σ.symm x),
              sum_third_pair (L := L) x (σ.symm x) x]

lemma threeCycle_fixed_diagonal_pos {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q))
    (hmoved : ((Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)).card = 3)
    {ε : ℝ} (hε : ε < 1) (hC : charge L σ ≤ 3 + ε)
    {c : Fin q} (hc : σ c = c) : 0 < L c c c := by
  classical
  by_contra hpos
  have hzero : L c c c = 0 := by
    exact le_antisymm (le_of_not_gt hpos) (hL.1 c c c)
  let moved : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)
  let row : Fin q → ℝ := fun x =>
    ∑ y : Fin q, ∑ z : Fin q, L x y z * (violation σ x y z : ℝ)
  have hrowc : 1 ≤ row c := by
    apply row_charge_ge_one hL
    intro y z hLc
    by_contra hviol
    have hv0 : violation σ c y z = 0 := by omega
    rcases (violation_eq_zero_iff σ c y z).mp hv0 with ⟨hcy, hyz, hzc⟩
    have hyc : y = c := hcy.symm
    have hzc' : z = c := by rw [hzc, hc]
    rw [hyc, hzc'] at hLc
    exact hLc hzero
  have hmovedrow : (moved.card : ℝ) ≤ ∑ x ∈ moved, row x := by
    rw [show moved.card = 3 from hmoved]
    calc
      (3 : ℝ) = ∑ _x ∈ moved, (1 : ℝ) := by simp [moved, hmoved]
      _ ≤ ∑ x ∈ moved, row x := by
        apply Finset.sum_le_sum
        intro x hx
        apply row_charge_ge_one hL
        intro y z _
        exact violation_ge_one_of_moved σ (Finset.mem_filter.mp hx).2 y z
  let S : Finset (Fin q) := insert c moved
  have hcnot : c ∉ moved := by
    simp [moved, hc]
  have hScard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hcnot, hmoved]
  have hSrow : (4 : ℝ) ≤ ∑ x ∈ S, row x := by
    calc
      (4 : ℝ) = 1 + (moved.card : ℝ) := by rw [hmoved]; norm_num
      _ ≤ row c + ∑ x ∈ moved, row x := add_le_add hrowc hmovedrow
      _ = ∑ x ∈ S, row x := by
        dsimp [S]
        rw [Finset.sum_insert hcnot]
  have hSle : (∑ x ∈ S, row x) ≤ charge L σ := by
    unfold charge row
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro x _ _
    apply Finset.sum_nonneg
    intro y _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)
  linarith

lemma threeCycle_good_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) {ε : ℝ}
    (hbad : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) ≤ ε)
    {x : Fin q} (hx : σ x ≠ x) :
    (1 - ε ≤ L x x x + L x x (σ x) + L x (σ x) (σ x)
      ∧ L x x x + L x x (σ x) + L x (σ x) (σ x) ≤ 1)
    ∧ (1 - ε ≤ L x x x + L x x (σ x) + L (σ.symm x) x x
      ∧ L x x x + L x x (σ x) + L (σ.symm x) x x ≤ 1)
    ∧ (1 - ε ≤ L x x x + L (σ.symm x) (σ.symm x) x
          + L (σ.symm x) x x
      ∧ L x x x + L (σ.symm x) (σ.symm x) x
          + L (σ.symm x) x x ≤ 1) := by
  classical
  have hsplit1 : (∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if ThreeCycleGood σ x y z then (1 : ℝ) else 0))
      + (∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) = 1 := by
    calc
      (∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if ThreeCycleGood σ x y z then (1 : ℝ) else 0))
        + (∑ y : Fin q, ∑ z : Fin q, L x y z * threeCycleBadWeight σ x y z)
          = (∑ y : Fin q, ∑ z : Fin q,
              (L x y z * (if ThreeCycleGood σ x y z then (1 : ℝ) else 0)
                + L x y z * threeCycleBadWeight σ x y z)) := by
                simp_rw [Finset.sum_add_distrib]
      _ = (∑ y : Fin q, ∑ z : Fin q, L x y z) := by
              apply Finset.sum_congr rfl
              intro y _
              apply Finset.sum_congr rfl
              intro z _
              by_cases hg : ThreeCycleGood σ x y z
              · simp [threeCycleBadWeight, hg]
              · simp [threeCycleBadWeight, hg]
      _ = 1 := hL.2.1 x
  have hrow1le : (∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z)
      ≤ (∑ u : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L u y z * threeCycleBadWeight σ u y z) := by
    apply Finset.single_le_sum
      (f := fun u : Fin q => ∑ y : Fin q, ∑ z : Fin q,
        L u y z * threeCycleBadWeight σ u y z)
    · intro u _
      apply Finset.sum_nonneg
      intro y _
      apply Finset.sum_nonneg
      intro z _
      exact mul_nonneg (hL.1 u y z) (threeCycleBadWeight_nonneg σ u y z)
    · exact Finset.mem_univ x
  have hrow1nonneg : 0 ≤ (∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) := by
    apply Finset.sum_nonneg
    intro y _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 x y z) (threeCycleBadWeight_nonneg σ x y z)
  have hsum1 := threeCycle_first_good_sum (L := L) hx
  have hfirst : 1 - ε ≤ L x x x + L x x (σ x) + L x (σ x) (σ x)
      ∧ L x x x + L x x (σ x) + L x (σ x) (σ x) ≤ 1 := by
    rw [hsum1] at hsplit1
    constructor <;> linarith

  let qx : Fin q := σ.symm x
  have hqx_apply : σ qx = x := by simp [qx]
  have hsplit2 : (∑ u : Fin q, ∑ z : Fin q,
        L u x z * (if ThreeCycleGood σ u x z then (1 : ℝ) else 0))
      + (∑ u : Fin q, ∑ z : Fin q,
        L u x z * threeCycleBadWeight σ u x z) = 1 := by
    calc
      (∑ u : Fin q, ∑ z : Fin q,
          L u x z * (if ThreeCycleGood σ u x z then (1 : ℝ) else 0))
        + (∑ u : Fin q, ∑ z : Fin q, L u x z * threeCycleBadWeight σ u x z)
          = (∑ u : Fin q, ∑ z : Fin q,
              (L u x z * (if ThreeCycleGood σ u x z then (1 : ℝ) else 0)
                + L u x z * threeCycleBadWeight σ u x z)) := by
                simp_rw [Finset.sum_add_distrib]
      _ = (∑ u : Fin q, ∑ z : Fin q, L u x z) := by
              apply Finset.sum_congr rfl
              intro u _
              apply Finset.sum_congr rfl
              intro z _
              by_cases hg : ThreeCycleGood σ u x z
              · simp [threeCycleBadWeight, hg]
              · simp [threeCycleBadWeight, hg]
      _ = 1 := hL.2.2.1 x
  have hrow2le : (∑ u : Fin q, ∑ z : Fin q,
        L u x z * threeCycleBadWeight σ u x z)
      ≤ (∑ u : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L u y z * threeCycleBadWeight σ u y z) := by
    apply Finset.sum_le_sum
    intro u _
    exact Finset.single_le_sum
      (f := fun y : Fin q => ∑ z : Fin q,
        L u y z * threeCycleBadWeight σ u y z)
      (by
        intro y _
        apply Finset.sum_nonneg
        intro z _
        exact mul_nonneg (hL.1 u y z) (threeCycleBadWeight_nonneg σ u y z))
      (Finset.mem_univ x)
  have hrow2nonneg : 0 ≤ (∑ u : Fin q, ∑ z : Fin q,
        L u x z * threeCycleBadWeight σ u x z) := by
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 u x z) (threeCycleBadWeight_nonneg σ u x z)
  have hsum2 := threeCycle_second_good_sum (L := L) (σ := σ) hx
  have hsecond : 1 - ε ≤ L x x x + L x x (σ x) + L (σ.symm x) x x
      ∧ L x x x + L x x (σ x) + L (σ.symm x) x x ≤ 1 := by
    have hsum2' : (∑ u : Fin q, ∑ z : Fin q,
        L u x z * (if ThreeCycleGood σ u x z then (1 : ℝ) else 0))
          = L x x x + L x x (σ x) + L (σ.symm x) x x := by
      simpa [hqx_apply] using hsum2
    rw [hsum2'] at hsplit2
    constructor <;> linarith

  have hsplit3 : (∑ u : Fin q, ∑ y : Fin q,
        L u y x * (if ThreeCycleGood σ u y x then (1 : ℝ) else 0))
      + (∑ u : Fin q, ∑ y : Fin q,
        L u y x * threeCycleBadWeight σ u y x) = 1 := by
    calc
      (∑ u : Fin q, ∑ y : Fin q,
          L u y x * (if ThreeCycleGood σ u y x then (1 : ℝ) else 0))
        + (∑ u : Fin q, ∑ y : Fin q, L u y x * threeCycleBadWeight σ u y x)
          = (∑ u : Fin q, ∑ y : Fin q,
              (L u y x * (if ThreeCycleGood σ u y x then (1 : ℝ) else 0)
                + L u y x * threeCycleBadWeight σ u y x)) := by
                simp_rw [Finset.sum_add_distrib]
      _ = (∑ u : Fin q, ∑ y : Fin q, L u y x) := by
              apply Finset.sum_congr rfl
              intro u _
              apply Finset.sum_congr rfl
              intro y _
              by_cases hg : ThreeCycleGood σ u y x
              · simp [threeCycleBadWeight, hg]
              · simp [threeCycleBadWeight, hg]
      _ = 1 := hL.2.2.2 x
  have hrow3le : (∑ u : Fin q, ∑ y : Fin q,
        L u y x * threeCycleBadWeight σ u y x)
      ≤ (∑ u : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L u y z * threeCycleBadWeight σ u y z) := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro y _
    exact Finset.single_le_sum
      (f := fun z : Fin q => L u y z * threeCycleBadWeight σ u y z)
      (by
        intro z _
        exact mul_nonneg (hL.1 u y z) (threeCycleBadWeight_nonneg σ u y z))
      (Finset.mem_univ x)
  have hrow3nonneg : 0 ≤ (∑ u : Fin q, ∑ y : Fin q,
        L u y x * threeCycleBadWeight σ u y x) := by
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (hL.1 u y x) (threeCycleBadWeight_nonneg σ u y x)
  have hsum3 := threeCycle_third_good_sum (L := L) (σ := σ) hx
  have hthird : 1 - ε ≤ L x x x + L (σ.symm x) (σ.symm x) x
          + L (σ.symm x) x x
      ∧ L x x x + L (σ.symm x) (σ.symm x) x + L (σ.symm x) x x ≤ 1 := by
    rw [hsum3] at hsplit3
    constructor <;> linarith
  exact ⟨hfirst, hsecond, hthird⟩

lemma threeCycle_B_diff_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) {ε : ℝ}
    (hbad : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) ≤ ε)
    {x : Fin q} (hx : σ x ≠ x) :
    |L x x (σ x) - L (σ.symm x) (σ.symm x) x| ≤ ε := by
  have h := threeCycle_good_bounds hL σ hbad hx
  have h2 := h.2.1
  have h3 := h.2.2
  rw [abs_le]
  constructor <;> linarith

lemma threeCycle_C_diff_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) {ε : ℝ}
    (hbad : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) ≤ ε)
    {x : Fin q} (hx : σ x ≠ x) :
    |L x (σ x) (σ x) - L (σ.symm x) x x| ≤ ε := by
  have h := threeCycle_good_bounds hL σ hbad hx
  have h1 := h.1
  have h2 := h.2.1
  rw [abs_le]
  constructor <;> linarith

lemma threeCycle_isThreeCycle_of_moved_card {σ : Equiv.Perm (Fin q)}
    (hmoved : ((Finset.univ : Finset (Fin q)).filter
      (fun x => σ x ≠ x)).card = 3) :
    σ.IsThreeCycle := by
  apply card_supportFinset_eq_three_iff.mp
  have hsupp : σ.supportFinset =
      (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x) := by
    ext x
    simp [Equiv.Perm.mem_supportFinset_iff]
  rw [hsupp]
  exact hmoved

lemma threeCycle_support_eq_orbit {σ : Equiv.Perm (Fin q)}
    (hmoved : ((Finset.univ : Finset (Fin q)).filter
      (fun x => σ x ≠ x)).card = 3)
    {x : Fin q} (hx : σ x ≠ x) :
    (Finset.univ : Finset (Fin q)).filter (fun y => σ y ≠ y)
      = {x, σ x, σ (σ x)} := by
  have h3 := threeCycle_isThreeCycle_of_moved_card hmoved
  have hmem : x ∈ σ.supportFinset := by
    simpa [Equiv.Perm.mem_supportFinset_iff] using hx
  have horbit := h3.supportFinset_eq_iff_mem_supportFinset.mpr hmem
  have hsupp : σ.supportFinset =
      (Finset.univ : Finset (Fin q)).filter (fun y => σ y ≠ y) := by
    ext y
    simp [Equiv.Perm.mem_supportFinset_iff]
  rw [← hsupp]
  exact horbit

lemma threeCycle_B_orbit_diff_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q))
    (hmoved : ((Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)).card = 3)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) ≤ ε)
    {x : Fin q} (hx : σ x ≠ x) {y : Fin q} (hy : σ y ≠ y) :
    |L y y (σ y) - L x x (σ x)| ≤ 2 * ε := by
  classical
  have horbit := threeCycle_support_eq_orbit hmoved hx
  have hyo : y ∈ ({x, σ x, σ (σ x)} : Finset (Fin q)) := by
    have hym : y ∈ (Finset.univ : Finset (Fin q)).filter (fun z => σ z ≠ z) := by
      simp [hy]
    rwa [horbit] at hym
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyo
  rcases hyo with rfl | rfl | rfl
  · simp [hε]
  · have hx2 : σ (σ x) ≠ σ x := by
      intro h
      exact hx (σ.injective h)
    have h := threeCycle_B_diff_le hL σ hbad (x := σ x) hx2
    have h' : |L (σ x) (σ x) (σ (σ x)) - L x x (σ x)| ≤ ε := by simpa using h
    linarith
  · have hx2 : σ (σ x) ≠ σ x := by
      intro h
      exact hx (σ.injective h)
    have h1 := threeCycle_B_diff_le hL σ hbad (x := σ x) hx2
    have h2 := threeCycle_B_diff_le hL σ hbad hy
    have h1' : |L (σ x) (σ x) (σ (σ x)) - L x x (σ x)| ≤ ε := by
      simpa using h1
    have ho := (threeCycle_isThreeCycle_of_moved_card hmoved).orderOf
    have hpow : σ ^ 3 = 1 := by
      rw [← ho]
      exact pow_orderOf_eq_one σ
    have hx3 : σ (σ (σ x)) = x := by
      have h0 : (σ ^ 3) x = x := by rw [hpow]; rfl
      simpa [pow_succ] using h0
    have h2' : |L (σ (σ x)) (σ (σ x)) x - L (σ x) (σ x) (σ (σ x))| ≤ ε := by
      simpa [hx3] using h2
    rw [hx3]
    calc
      |L (σ (σ x)) (σ (σ x)) x - L x x (σ x)|
          ≤ |L (σ (σ x)) (σ (σ x)) x
                - L (σ x) (σ x) (σ (σ x))|
              + |L (σ x) (σ x) (σ (σ x)) - L x x (σ x)| := abs_sub_le _ _ _
      _ ≤ ε + ε := add_le_add h2' h1'
      _ = 2 * ε := by ring

lemma threeCycle_C_orbit_diff_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q))
    (hmoved : ((Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)).card = 3)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) ≤ ε)
    {x : Fin q} (hx : σ x ≠ x) {y : Fin q} (hy : σ y ≠ y) :
    |L y (σ y) (σ y) - L x (σ x) (σ x)| ≤ 2 * ε := by
  classical
  have horbit := threeCycle_support_eq_orbit hmoved hx
  have hyo : y ∈ ({x, σ x, σ (σ x)} : Finset (Fin q)) := by
    have hym : y ∈ (Finset.univ : Finset (Fin q)).filter (fun z => σ z ≠ z) := by
      simp [hy]
    rwa [horbit] at hym
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyo
  rcases hyo with rfl | rfl | rfl
  · simp [hε]
  · have hx2 : σ (σ x) ≠ σ x := by
      intro h
      exact hx (σ.injective h)
    have h := threeCycle_C_diff_le hL σ hbad (x := σ x) hx2
    have h' : |L (σ x) (σ (σ x)) (σ (σ x)) - L x (σ x) (σ x)| ≤ ε := by simpa using h
    linarith
  · have hx2 : σ (σ x) ≠ σ x := by
      intro h
      exact hx (σ.injective h)
    have h1 := threeCycle_C_diff_le hL σ hbad (x := σ x) hx2
    have h2 := threeCycle_C_diff_le hL σ hbad hy
    have h1' : |L (σ x) (σ (σ x)) (σ (σ x)) - L x (σ x) (σ x)| ≤ ε := by
      simpa using h1
    have ho := (threeCycle_isThreeCycle_of_moved_card hmoved).orderOf
    have hpow : σ ^ 3 = 1 := by
      rw [← ho]
      exact pow_orderOf_eq_one σ
    have hx3 : σ (σ (σ x)) = x := by
      have h0 : (σ ^ 3) x = x := by rw [hpow]; rfl
      simpa [pow_succ] using h0
    have h2' : |L (σ (σ x)) (σ (σ (σ x))) (σ (σ (σ x)))
          - L (σ x) (σ (σ x)) (σ (σ x))| ≤ ε := by
      simpa using h2
    rw [hx3] at h2'
    rw [hx3]
    calc
      |L (σ (σ x)) x x - L x (σ x) (σ x)|
          ≤ |L (σ (σ x)) x x
                - L (σ x) (σ (σ x)) (σ (σ x))|
              + |L (σ x) (σ (σ x)) (σ (σ x)) - L x (σ x) (σ x)| := abs_sub_le _ _ _
      _ ≤ ε + ε := add_le_add h2' h1'
      _ = 2 * ε := by ring

lemma threeCycle_A_orbit_diff_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q))
    (hmoved : ((Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)).card = 3)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * threeCycleBadWeight σ x y z) ≤ ε)
    {x : Fin q} (hx : σ x ≠ x) {y : Fin q} (hy : σ y ≠ y) :
    |L y y y - L x x x| ≤ 5 * ε := by
  have hx1 := (threeCycle_good_bounds hL σ hbad hx).1
  have hy1 := (threeCycle_good_bounds hL σ hbad hy).1
  have hB := threeCycle_B_orbit_diff_le hL σ hmoved hε hbad hx hy
  have hC := threeCycle_C_orbit_diff_le hL σ hmoved hε hbad hx hy
  rw [abs_le] at hB hC
  rw [abs_le]
  constructor <;> linarith

theorem threeCycle_near_charge_false {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (hI : Irreducible L) (σ : Equiv.Perm (Fin q))
    (hmoved : ((Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)).card = 3)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hC : charge L σ ≤ 3 + ε) : False := by
  classical
  let AA : Fin q → ℝ := fun x => L x x x
  let BB : Fin q → ℝ := fun x => L x x (σ x)
  let CC : Fin q → ℝ := fun x => L x (σ x) (σ x)
  have hbad := threeCycle_bad_mass_le hL σ hmoved hC
  have hεlt : ε < 1 := by linarith
  have hmne : ((Finset.univ : Finset (Fin q)).filter
      (fun x => σ x ≠ x)).Nonempty := by
    apply Finset.card_pos.mp
    rw [hmoved]
    norm_num
  rcases hmne with ⟨x, hxmem⟩
  have hx : σ x ≠ x := (Finset.mem_filter.mp hxmem).2
  have hfirstx := (threeCycle_good_bounds hL σ hbad hx).1
  let c0 : ℝ := (1 - ε) / 3
  have hmax : c0 ≤ AA x ∨ c0 ≤ BB x ∨ c0 ≤ CC x := by
    by_contra h
    push_neg at h
    have hs := hfirstx.1
    dsimp [AA, BB, CC] at h
    dsimp [c0] at h
    linarith
  rcases hmax with hA | hB | hB
  · have hApos : ∀ y : Fin q, σ y ≠ y → 0 < AA y := by
      intro y hy
      have hAd := threeCycle_A_orbit_diff_le hL σ hmoved hε0 hbad hx hy
      have hd := abs_le.mp hAd
      dsimp [AA] at hd ⊢
      dsimp [c0] at hA
      nlinarith
    have hAfix : ∀ y : Fin q, σ y = y → 0 < AA y := by
      intro y hy
      dsimp [AA]
      exact threeCycle_fixed_diagonal_pos hL σ hmoved hεlt hC hy
    have hmatch : HasMatching L := by
      refine ⟨id, id, Function.bijective_id, Function.bijective_id, ?_⟩
      intro y
      by_cases hy : σ y ≠ y
      · simpa [AA] using hApos y hy
      · have hyfix : σ y = y := by simpa using hy
        simpa using hAfix y hyfix
    exact hI hmatch
  · have hBpos : ∀ y : Fin q, σ y ≠ y → 0 < BB y := by
      intro y hy
      have hBd := threeCycle_B_orbit_diff_le hL σ hmoved hε0 hbad hx hy
      have hd := abs_le.mp hBd
      dsimp [BB] at hd ⊢
      dsimp [c0] at hB
      nlinarith
    have hBfix : ∀ y : Fin q, σ y = y → 0 < AA y := by
      intro y hy
      dsimp [AA]
      exact threeCycle_fixed_diagonal_pos hL σ hmoved hεlt hC hy
    have hmatch : HasMatching L := by
      refine ⟨id, σ, Function.bijective_id, σ.bijective, ?_⟩
      intro y
      by_cases hy : σ y ≠ y
      · simpa [BB] using hBpos y hy
      · have hyfix : σ y = y := by simpa using hy
        have := hBfix y hyfix
        simpa [AA, hyfix] using this
    exact hI hmatch
  · have hCpos : ∀ y : Fin q, σ y ≠ y → 0 < CC y := by
      intro y hy
      have hCd := threeCycle_C_orbit_diff_le hL σ hmoved hε0 hbad hx hy
      have hd := abs_le.mp hCd
      dsimp [CC] at hd ⊢
      dsimp [c0] at hB
      nlinarith
    have hCfix : ∀ y : Fin q, σ y = y → 0 < AA y := by
      intro y hy
      dsimp [AA]
      exact threeCycle_fixed_diagonal_pos hL σ hmoved hεlt hC hy
    have hmatch : HasMatching L := by
      refine ⟨σ, σ, σ.bijective, σ.bijective, ?_⟩
      intro y
      by_cases hy : σ y ≠ y
      · simpa [CC] using hCpos y hy
      · have hyfix : σ y = y := by simpa using hy
        have := hCfix y hyfix
        simpa [AA, hyfix] using this
    exact hI hmatch

end UniformTuran
