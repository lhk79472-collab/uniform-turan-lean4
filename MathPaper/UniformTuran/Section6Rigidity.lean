import MathPaper.UniformTuran.Section6Irreducible

/-!
# Near-equality structure for the obstruction

This file starts the quantitative form of the second assertion of
Lemma `lem:irreducible`.
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

/-- Number of coordinates of `(x,y,z)` equal to `a`. -/
def zeroCount (a x y z : Fin q) : ℕ :=
  (if x = a then 1 else 0) + (if y = a then 1 else 0) + (if z = a then 1 else 0)

lemma violation_id_eq_zeroCount_iff (a x y z : Fin q)
    (hnot : ¬ (x = a ∧ y = a ∧ z = a)) :
    violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z ↔
      (x = y ∧ y = z)
        ∨ (x = a ∧ y = a ∧ z ≠ a)
        ∨ (x = a ∧ z = a ∧ y ≠ a)
        ∨ (y = a ∧ z = a ∧ x ≠ a) := by
  unfold violation zeroCount
  simp only [Equiv.refl_apply]
  by_cases hxy : x = y <;> by_cases hyz : y = z <;>
    by_cases hx : x = a <;> by_cases hy : y = a <;> by_cases hz : z = a <;>
    simp_all [eq_comm] <;> omega

lemma sum_weighted_zeroCount_eq_three {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (a : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (zeroCount a x y z : ℝ)) = 3 := by
  classical
  have hx : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if x = a then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single a]
    · simpa using hL.2.1 a
    · intro x _ hx'
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro z _
      simp [hx']
    · intro ha
      exact (ha (Finset.mem_univ a)).elim
  have hy : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if y = a then (1 : ℝ) else 0)) = 1 := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if y = a then (1 : ℝ) else 0))
          = ∑ x : Fin q, ∑ z : Fin q, L x a z := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_eq_single a]
            · simp
            · intro y _ hy'
              apply Finset.sum_eq_zero
              intro z _
              simp [hy']
            · intro ha
              exact (ha (Finset.mem_univ a)).elim
      _ = 1 := hL.2.2.1 a
  have hz : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if z = a then (1 : ℝ) else 0)) = 1 := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if z = a then (1 : ℝ) else 0))
          = ∑ x : Fin q, ∑ y : Fin q, L x y a := by
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.sum_eq_single a]
            · simp
            · intro z _ hz'; simp [hz']
            · intro ha
              exact (ha (Finset.mem_univ a)).elim
      _ = 1 := hL.2.2.2 a
  have hsplit : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (zeroCount a x y z : ℝ))
      = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if x = a then (1 : ℝ) else 0))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if y = a then (1 : ℝ) else 0))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if z = a then (1 : ℝ) else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    unfold zeroCount
    push_cast
    ring
  rw [hsplit, hx, hy, hz]
  norm_num

lemma pointwise_zeroCount_le_violation_of_missing {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} (hmiss : L a a a = 0) (x y z : Fin q) :
    L x y z * (zeroCount a x y z : ℝ)
      ≤ L x y z * (violation (Equiv.refl (Fin q)) x y z : ℝ) := by
  by_cases hzero : L x y z = 0
  · simp [hzero]
  · have hnot : ¬ (x = a ∧ y = a ∧ z = a) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact hzero hmiss
    have hv : zeroCount a x y z ≤ violation (Equiv.refl (Fin q)) x y z :=
      violation_id_ge_zeroCount a x y z hnot
    have hvR : (zeroCount a x y z : ℝ)
        ≤ (violation (Equiv.refl (Fin q)) x y z : ℝ) := by exact_mod_cast hv
    exact mul_le_mul_of_nonneg_left hvR (hL.1 x y z)

lemma charge_id_eq_three_add_slack {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} (hmiss : L a a a = 0) :
    charge L (Equiv.refl (Fin q))
      = 3 + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * ((violation (Equiv.refl (Fin q)) x y z
            - zeroCount a x y z : ℕ) : ℝ)) := by
  classical
  have hpw : ∀ x y z : Fin q,
      L x y z * (violation (Equiv.refl (Fin q)) x y z : ℝ)
        = L x y z * (zeroCount a x y z : ℝ)
          + L x y z * ((violation (Equiv.refl (Fin q)) x y z
            - zeroCount a x y z : ℕ) : ℝ) := by
    intro x y z
    by_cases hz : L x y z = 0
    · simp [hz]
    · have hnot : ¬ (x = a ∧ y = a ∧ z = a) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hz hmiss
      have hle : zeroCount a x y z ≤ violation (Equiv.refl (Fin q)) x y z :=
        violation_id_ge_zeroCount a x y z hnot
      have hadd : (zeroCount a x y z : ℝ)
          + ((violation (Equiv.refl (Fin q)) x y z - zeroCount a x y z : ℕ) : ℝ)
          = (violation (Equiv.refl (Fin q)) x y z : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hle)
      calc
        L x y z * (violation (Equiv.refl (Fin q)) x y z : ℝ)
            = L x y z * ((zeroCount a x y z : ℝ)
                + ((violation (Equiv.refl (Fin q)) x y z
                  - zeroCount a x y z : ℕ) : ℝ)) := by rw [hadd]
        _ = _ := by ring
  have hcharge : charge L (Equiv.refl (Fin q))
      = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (zeroCount a x y z : ℝ))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * ((violation (Equiv.refl (Fin q)) x y z
            - zeroCount a x y z : ℕ) : ℝ)) := by
    unfold charge
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (violation (Equiv.refl (Fin q)) x y z : ℝ))
          = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              (L x y z * (zeroCount a x y z : ℝ)
                + L x y z * ((violation (Equiv.refl (Fin q)) x y z
                  - zeroCount a x y z : ℕ) : ℝ))) := by
                apply Finset.sum_congr rfl
                intro x _
                apply Finset.sum_congr rfl
                intro y _
                apply Finset.sum_congr rfl
                intro z _
                exact hpw x y z
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  rw [hcharge, sum_weighted_zeroCount_eq_three hL a]

lemma identity_bad_mass_le_slack {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} (hmiss : L a a a = 0) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
        then (0 : ℝ) else 1))
      ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((violation (Equiv.refl (Fin q)) x y z
          - zeroCount a x y z : ℕ) : ℝ)) := by
  classical
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro z _
  by_cases hzero : L x y z = 0
  · simp [hzero]
  · have hpos : 0 < L x y z := lt_of_le_of_ne (hL.1 x y z) (Ne.symm hzero)
    by_cases hbad : violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
    · simp [hbad]
    · have hle : zeroCount a x y z ≤ violation (Equiv.refl (Fin q)) x y z := by
        have hnot : ¬ (x = a ∧ y = a ∧ z = a) := by
          rintro ⟨rfl, rfl, rfl⟩
          exact hzero hmiss
        exact violation_id_ge_zeroCount a x y z hnot
      have hge1 : 1 ≤ violation (Equiv.refl (Fin q)) x y z - zeroCount a x y z := by
        omega
      have hge1R : (1 : ℝ) ≤ ((violation (Equiv.refl (Fin q)) x y z
          - zeroCount a x y z : ℕ) : ℝ) := by exact_mod_cast hge1
      simp [hbad]
      simpa using mul_le_mul_of_nonneg_left hge1R hpos.le

noncomputable def idBadWeight (a x y z : Fin q) : ℝ :=
  if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z then 0 else 1

noncomputable def identityBadMass (L : Fin q → Fin q → Fin q → ℝ) (a : Fin q) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, L x y z * idBadWeight a x y z

lemma identityBadMass_le_slack {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} (hmiss : L a a a = 0) :
    identityBadMass L a
      ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((violation (Equiv.refl (Fin q)) x y z
          - zeroCount a x y z : ℕ) : ℝ)) := by
  unfold identityBadMass idBadWeight
  exact identity_bad_mass_le_slack hL hmiss

lemma identityBadMass_le_of_charge_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} (hmiss : L a a a = 0) {ε : ℝ}
    (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    identityBadMass L a ≤ ε := by
  have h1 := charge_id_eq_three_add_slack hL hmiss
  have h2 := identityBadMass_le_slack hL hmiss
  linarith

lemma sum_row_good_eq_diag_add_b {L : Fin q → Fin q → Fin q → ℝ}
    {a i : Fin q} (hi : i ≠ a) :
    (∑ y : Fin q, ∑ z : Fin q,
      L i y z * (if violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z
        then (1 : ℝ) else 0))
      = L i i i + L i a a := by
  classical
  have hgood : ∀ y z : Fin q,
      (violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z)
        ↔ ((y = i ∧ z = i) ∨ (y = a ∧ z = a)) := by
    intro y z
    have hnot : ¬ (i = a ∧ y = a ∧ z = a) := by
      rintro ⟨h, _, _⟩
      exact hi h
    rw [violation_id_eq_zeroCount_iff a i y z hnot]
    constructor
    · rintro (⟨hy, hz⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨hy, hz, _⟩)
      · subst y
        exact Or.inl ⟨rfl, hz.symm⟩
      · exact (hi h1).elim
      · exact (hi h1).elim
      · exact Or.inr ⟨hy, hz⟩
    · rintro (⟨hy, hz⟩ | ⟨hy, hz⟩)
      · subst y
        exact Or.inl ⟨rfl, hz.symm⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hy, hz, hi⟩))
  have hind : ∀ y z : Fin q,
      (if violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z
        then (1 : ℝ) else 0)
        = (if (y = i ∧ z = i) then (1 : ℝ) else 0)
          + (if (y = a ∧ z = a) then (1 : ℝ) else 0) := by
    intro y z
    have hnotboth : ¬ ((y = i ∧ z = i) ∧ (y = a ∧ z = a)) := by
      rintro ⟨⟨hy, _⟩, ⟨hya, _⟩⟩
      exact hi (hy.symm.trans hya)
    by_cases h1 : y = i ∧ z = i
    · have hg : violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z :=
        (hgood y z).mpr (Or.inl h1)
      have h2 : ¬ (y = a ∧ z = a) := fun h2 => hnotboth ⟨h1, h2⟩
      rw [if_pos hg]
      simp [h1, h2, hi, hi.symm]
    · by_cases h2 : y = a ∧ z = a
      · have hg : violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z :=
          (hgood y z).mpr (Or.inr h2)
        rw [if_pos hg]
        simp [h1, h2, hi, hi.symm]
      · have hng : ¬ (violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z) := by
          intro hg
          rcases (hgood y z).mp hg with h | h
          · exact h1 h
          · exact h2 h
        rw [if_neg hng]
        simp [h1, h2, hi, hi.symm]
  have h1 : (∑ y : Fin q, ∑ z : Fin q,
      L i y z * (if (y = i ∧ z = i) then (1 : ℝ) else 0)) = L i i i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro z _
      simp [hy]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have h2 : (∑ y : Fin q, ∑ z : Fin q,
      L i y z * (if (y = a ∧ z = a) then (1 : ℝ) else 0)) = L i a a := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro z _
      simp [hy]
    · intro h; exact (h (Finset.mem_univ a)).elim
  calc
    (∑ y : Fin q, ∑ z : Fin q,
      L i y z * (if violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z
        then (1 : ℝ) else 0))
        = (∑ y : Fin q, ∑ z : Fin q,
          L i y z * ((if (y = i ∧ z = i) then (1 : ℝ) else 0)
            + (if (y = a ∧ z = a) then (1 : ℝ) else 0))) := by
              apply Finset.sum_congr rfl
              intro y _
              apply Finset.sum_congr rfl
              intro z _
              rw [hind y z]
        _ = L i i i + L i a a := by
              simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]

lemma identity_row_x_decomp {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) :
    L i i i + L i a a
        + (∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z) = 1 := by
  classical
  have hgood := sum_row_good_eq_diag_add_b (L := L) (a := a) (i := i) hi
  have hsplit : (∑ y : Fin q, ∑ z : Fin q,
      L i y z * (if violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z
        then (1 : ℝ) else 0))
      + (∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z)
      = (∑ y : Fin q, ∑ z : Fin q, L i y z) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : violation (Equiv.refl (Fin q)) i y z = zeroCount a i y z
    · simp [idBadWeight, hg]
    · simp [idBadWeight, hg]
  rw [hgood] at hsplit
  rw [hsplit, hL.2.1 i]

lemma violation_id_swap12 (x y z : Fin q) :
    violation (Equiv.refl (Fin q)) y x z = violation (Equiv.refl (Fin q)) x y z := by
  unfold violation
  simp only [Equiv.refl_apply]
  by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hzx : z = x <;>
    simp_all [eq_comm]

lemma violation_id_swap13 (x y z : Fin q) :
    violation (Equiv.refl (Fin q)) z y x = violation (Equiv.refl (Fin q)) x y z := by
  unfold violation
  simp only [Equiv.refl_apply]
  by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hzx : z = x <;>
    simp_all [eq_comm]

lemma zeroCount_swap12 (a x y z : Fin q) :
    zeroCount a y x z = zeroCount a x y z := by
  unfold zeroCount
  omega

lemma zeroCount_swap13 (a x y z : Fin q) :
    zeroCount a z y x = zeroCount a x y z := by
  unfold zeroCount
  omega

lemma identity_sum_y_good {L : Fin q → Fin q → Fin q → ℝ} {a i : Fin q} (hi : i ≠ a) :
    (∑ x : Fin q, ∑ z : Fin q,
      L x i z * (if violation (Equiv.refl (Fin q)) x i z = zeroCount a x i z
        then (1 : ℝ) else 0))
      = L i i i + L a i a := by
  have h := sum_row_good_eq_diag_add_b
    (L := fun x y z => L y x z) (a := a) (i := i) hi
  simpa [violation_id_swap12, zeroCount_swap12] using h

lemma identity_sum_z_good {L : Fin q → Fin q → Fin q → ℝ} {a i : Fin q} (hi : i ≠ a) :
    (∑ x : Fin q, ∑ y : Fin q,
      L x y i * (if violation (Equiv.refl (Fin q)) x y i = zeroCount a x y i
        then (1 : ℝ) else 0))
      = L i i i + L a a i := by
  have h := sum_row_good_eq_diag_add_b
    (L := fun x y z => L z y x) (a := a) (i := i) hi
  rw [Finset.sum_comm]
  simpa [violation_id_swap13, zeroCount_swap13] using h

lemma identity_row_y_decomp {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) :
    L i i i + L a i a
        + (∑ x : Fin q, ∑ z : Fin q, L x i z * idBadWeight a x i z) = 1 := by
  classical
  have hgood := identity_sum_y_good (L := L) (a := a) (i := i) hi
  have hsplit : (∑ x : Fin q, ∑ z : Fin q,
      L x i z * (if violation (Equiv.refl (Fin q)) x i z = zeroCount a x i z
        then (1 : ℝ) else 0))
      + (∑ x : Fin q, ∑ z : Fin q, L x i z * idBadWeight a x i z)
      = (∑ x : Fin q, ∑ z : Fin q, L x i z) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : violation (Equiv.refl (Fin q)) x i z = zeroCount a x i z
    · simp [idBadWeight, hg]
    · simp [idBadWeight, hg]
  rw [hgood] at hsplit
  rw [hsplit, hL.2.2.1 i]

lemma identity_row_z_decomp {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) :
    L i i i + L a a i
        + (∑ x : Fin q, ∑ y : Fin q, L x y i * idBadWeight a x y i) = 1 := by
  classical
  have hgood := identity_sum_z_good (L := L) (a := a) (i := i) hi
  have hsplit : (∑ x : Fin q, ∑ y : Fin q,
      L x y i * (if violation (Equiv.refl (Fin q)) x y i = zeroCount a x y i
        then (1 : ℝ) else 0))
      + (∑ x : Fin q, ∑ y : Fin q, L x y i * idBadWeight a x y i)
      = (∑ x : Fin q, ∑ y : Fin q, L x y i) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hg : violation (Equiv.refl (Fin q)) x y i = zeroCount a x y i
    · simp [idBadWeight, hg]
    · simp [idBadWeight, hg]
  rw [hgood] at hsplit
  rw [hsplit, hL.2.2.2 i]

lemma idBadWeight_nonneg (a x y z : Fin q) : 0 ≤ idBadWeight a x y z := by
  unfold idBadWeight
  split_ifs <;> norm_num

lemma identity_row_x_bad_le {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (a i : Fin q) :
    (∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z)
      ≤ identityBadMass L a := by
  unfold identityBadMass
  apply Finset.single_le_sum
    (f := fun x : Fin q => ∑ y : Fin q, ∑ z : Fin q, L x y z * idBadWeight a x y z)
  · intro x _
    apply Finset.sum_nonneg
    intro y _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 x y z) (idBadWeight_nonneg a x y z)
  · exact Finset.mem_univ i

lemma identity_row_y_bad_le {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (a i : Fin q) :
    (∑ x : Fin q, ∑ z : Fin q, L x i z * idBadWeight a x i z)
      ≤ identityBadMass L a := by
  unfold identityBadMass
  calc
    (∑ x : Fin q, ∑ z : Fin q, L x i z * idBadWeight a x i z)
        ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * idBadWeight a x y z := by
          apply Finset.sum_le_sum
          intro x _
          exact Finset.single_le_sum
            (f := fun y : Fin q => ∑ z : Fin q, L x y z * idBadWeight a x y z)
            (by
              intro y _
              apply Finset.sum_nonneg
              intro z _
              exact mul_nonneg (hL.1 x y z) (idBadWeight_nonneg a x y z))
            (Finset.mem_univ i)

lemma identity_row_z_bad_le {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (a i : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, L x y i * idBadWeight a x y i)
      ≤ identityBadMass L a := by
  unfold identityBadMass
  calc
    (∑ x : Fin q, ∑ y : Fin q, L x y i * idBadWeight a x y i)
        ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * idBadWeight a x y z := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          exact Finset.single_le_sum
            (f := fun z : Fin q => L x y z * idBadWeight a x y z)
            (by
              intro z _
              exact mul_nonneg (hL.1 x y z) (idBadWeight_nonneg a x y z))
            (Finset.mem_univ i)

lemma identity_row_x_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) {ε : ℝ}
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    1 - ε ≤ L i i i + L i a a ∧ L i i i + L i a a ≤ 1 := by
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hrow := identity_row_x_decomp hL hi
  have hle := identity_row_x_bad_le hL a i
  have hnonneg : 0 ≤ (∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z) := by
    apply Finset.sum_nonneg
    intro y _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z)
  constructor <;> linarith

lemma identity_row_y_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) {ε : ℝ}
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    1 - ε ≤ L i i i + L a i a ∧ L i i i + L a i a ≤ 1 := by
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hrow := identity_row_y_decomp hL hi
  have hle := identity_row_y_bad_le hL a i
  have hnonneg : 0 ≤ (∑ x : Fin q, ∑ z : Fin q, L x i z * idBadWeight a x i z) := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 x i z) (idBadWeight_nonneg a x i z)
  constructor <;> linarith

lemma identity_row_z_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) {ε : ℝ}
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    1 - ε ≤ L i i i + L a a i ∧ L i i i + L a a i ≤ 1 := by
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hrow := identity_row_z_decomp hL hi
  have hle := identity_row_z_bad_le hL a i
  have hnonneg : 0 ≤ (∑ x : Fin q, ∑ y : Fin q, L x y i * idBadWeight a x y i) := by
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (hL.1 x y i) (idBadWeight_nonneg a x y i)
  constructor <;> linarith

lemma identity_sum_xa_good {L : Fin q → Fin q → Fin q → ℝ} {a : Fin q} :
    (∑ y : Fin q, ∑ z : Fin q,
      L a y z * (if violation (Equiv.refl (Fin q)) a y z = zeroCount a a y z
        then (1 : ℝ) else 0))
      = (∑ i : Fin q, (if i = a then (0 : ℝ) else L a i a))
        + (∑ i : Fin q, (if i = a then (0 : ℝ) else L a a i)) := by
  classical
  have hind : ∀ y z : Fin q,
      (if violation (Equiv.refl (Fin q)) a y z = zeroCount a a y z
        then (1 : ℝ) else 0)
        = (if y = a ∧ z ≠ a then (1 : ℝ) else 0)
          + (if z = a ∧ y ≠ a then (1 : ℝ) else 0) := by
    intro y z
    by_cases hy : y = a
    · subst y
      by_cases hz : z = a
      · subst z
        simp [violation, zeroCount]
      · have hnot : ¬ (a = a ∧ a = a ∧ z = a) := by
          rintro ⟨_, _, h⟩
          exact hz h
        have hg : violation (Equiv.refl (Fin q)) a a z = zeroCount a a a z := by
          apply (violation_id_eq_zeroCount_iff a a a z hnot).mpr
          exact Or.inr (Or.inl ⟨rfl, rfl, hz⟩)
        simp [hg, hz]
    · by_cases hz : z = a
      · subst z
        have hnot : ¬ (a = a ∧ y = a ∧ a = a) := by
          rintro ⟨_, h, _⟩
          exact hy h
        have hg : violation (Equiv.refl (Fin q)) a y a = zeroCount a a y a := by
          apply (violation_id_eq_zeroCount_iff a a y a hnot).mpr
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hy⟩))
        simp [hg, hy]
      · have hnot : ¬ (a = a ∧ y = a ∧ z = a) := by
          rintro ⟨_, h, _⟩
          exact hy h
        have hbad : violation (Equiv.refl (Fin q)) a y z ≠ zeroCount a a y z := by
          intro heq
          have hc := (violation_id_eq_zeroCount_iff a a y z hnot).mp heq
          simp [hy, hz] at hc
          exact hy hc.1.symm
        simp [hbad, hy, hz]
  have hD : (∑ y : Fin q, ∑ z : Fin q,
      L a y z * (if y = a ∧ z ≠ a then (1 : ℝ) else 0))
      = (∑ i : Fin q, (if i = a then (0 : ℝ) else L a a i)) := by
    calc
      (∑ y : Fin q, ∑ z : Fin q,
          L a y z * (if y = a ∧ z ≠ a then (1 : ℝ) else 0))
          = (∑ z : Fin q, L a a z * (if a = a ∧ z ≠ a then (1 : ℝ) else 0)) := by
            apply Finset.sum_eq_single a
            · intro y _ hy
              apply Finset.sum_eq_zero
              intro z _
              simp [hy]
            · intro h
              exact (h (Finset.mem_univ a)).elim
      _ = (∑ z : Fin q, (if z = a then (0 : ℝ) else L a a z)) := by
            apply Finset.sum_congr rfl
            intro z _
            by_cases hz : z = a <;> simp [hz]
  have hC : (∑ y : Fin q, ∑ z : Fin q,
      L a y z * (if z = a ∧ y ≠ a then (1 : ℝ) else 0))
      = (∑ i : Fin q, (if i = a then (0 : ℝ) else L a i a)) := by
    calc
      (∑ y : Fin q, ∑ z : Fin q,
          L a y z * (if z = a ∧ y ≠ a then (1 : ℝ) else 0))
          = ∑ y : Fin q, L a y a * (if a = a ∧ y ≠ a then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro y _
            apply Finset.sum_eq_single a
            · intro z _ hz
              simp [hz]
            · intro h
              exact (h (Finset.mem_univ a)).elim
      _ = (∑ y : Fin q, (if y = a then (0 : ℝ) else L a y a)) := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hy : y = a <;> simp [hy]
  calc
    (∑ y : Fin q, ∑ z : Fin q,
      L a y z * (if violation (Equiv.refl (Fin q)) a y z = zeroCount a a y z
        then (1 : ℝ) else 0))
        = (∑ y : Fin q, ∑ z : Fin q,
          L a y z * ((if y = a ∧ z ≠ a then (1 : ℝ) else 0)
            + (if z = a ∧ y ≠ a then (1 : ℝ) else 0))) := by
              apply Finset.sum_congr rfl
              intro y _
              apply Finset.sum_congr rfl
              intro z _
              rw [hind y z]
    _ = (∑ y : Fin q, ∑ z : Fin q,
          L a y z * (if y = a ∧ z ≠ a then (1 : ℝ) else 0))
        + (∑ y : Fin q, ∑ z : Fin q,
          L a y z * (if z = a ∧ y ≠ a then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [hD, hC, add_comm]

lemma identity_row_a_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ}
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    1 - ε ≤ (∑ i : Fin q, (if i = a then (0 : ℝ) else L a i a))
        + (∑ i : Fin q, (if i = a then (0 : ℝ) else L a a i))
      ∧ (∑ i : Fin q, (if i = a then (0 : ℝ) else L a i a))
        + (∑ i : Fin q, (if i = a then (0 : ℝ) else L a a i)) ≤ 1 := by
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hgood := identity_sum_xa_good (L := L) (a := a)
  have hsplit : (∑ y : Fin q, ∑ z : Fin q,
      L a y z * (if violation (Equiv.refl (Fin q)) a y z = zeroCount a a y z
        then (1 : ℝ) else 0))
      + (∑ y : Fin q, ∑ z : Fin q, L a y z * idBadWeight a a y z)
      = (∑ y : Fin q, ∑ z : Fin q, L a y z) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : violation (Equiv.refl (Fin q)) a y z = zeroCount a a y z
    · simp [idBadWeight, hg]
    · simp [idBadWeight, hg]
  rw [hgood] at hsplit
  have hSbad : (∑ i : Fin q, (if i = a then (0 : ℝ) else L a i a))
        + (∑ i : Fin q, (if i = a then (0 : ℝ) else L a a i))
        + (∑ y : Fin q, ∑ z : Fin q, L a y z * idBadWeight a a y z) = 1 := by
    simpa [hL.2.1 a] using hsplit
  have hle := identity_row_x_bad_le hL a a
  have hnonneg : 0 ≤ (∑ y : Fin q, ∑ z : Fin q, L a y z * idBadWeight a a y z) := by
    apply Finset.sum_nonneg
    intro y _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 a y z) (idBadWeight_nonneg a a y z)
  constructor <;> linarith [hSbad, hbad, hle, hnonneg]

noncomputable def massB (L : Fin q → Fin q → Fin q → ℝ) (a : Fin q) : ℝ :=
  ∑ i : Fin q, if i = a then (0 : ℝ) else L i a a

noncomputable def massC (L : Fin q → Fin q → Fin q → ℝ) (a : Fin q) : ℝ :=
  ∑ i : Fin q, if i = a then (0 : ℝ) else L a i a

noncomputable def massD (L : Fin q → Fin q → Fin q → ℝ) (a : Fin q) : ℝ :=
  ∑ i : Fin q, if i = a then (0 : ℝ) else L a a i

lemma identity_massB_sub_massC_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    massB L a - massC L a ≤ (q : ℝ) * ε := by
  unfold massB massC
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i : Fin q, ((if i = a then (0 : ℝ) else L i a a)
        - (if i = a then (0 : ℝ) else L a i a)))
        ≤ ∑ _i : Fin q, ε := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · subst i
            simpa using hε
          · have hx := identity_row_x_bounds hL hi hmiss hC
            have hy := identity_row_y_bounds hL hi hmiss hC
            simp [hi]
            linarith
    _ = (q : ℝ) * ε := by simp

lemma identity_massC_sub_massB_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    massC L a - massB L a ≤ (q : ℝ) * ε := by
  unfold massB massC
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i : Fin q, ((if i = a then (0 : ℝ) else L a i a)
        - (if i = a then (0 : ℝ) else L i a a)))
        ≤ ∑ _i : Fin q, ε := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · subst i
            simpa using hε
          · have hx := identity_row_x_bounds hL hi hmiss hC
            have hy := identity_row_y_bounds hL hi hmiss hC
            simp [hi]
            linarith
    _ = (q : ℝ) * ε := by simp

lemma identity_massB_sub_massD_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    massB L a - massD L a ≤ (q : ℝ) * ε := by
  unfold massB massD
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i : Fin q, ((if i = a then (0 : ℝ) else L i a a)
        - (if i = a then (0 : ℝ) else L a a i)))
        ≤ ∑ _i : Fin q, ε := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · subst i
            simpa using hε
          · have hx := identity_row_x_bounds hL hi hmiss hC
            have hz := identity_row_z_bounds hL hi hmiss hC
            simp [hi]
            linarith
    _ = (q : ℝ) * ε := by simp

lemma identity_massD_sub_massB_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    massD L a - massB L a ≤ (q : ℝ) * ε := by
  unfold massB massD
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i : Fin q, ((if i = a then (0 : ℝ) else L a a i)
        - (if i = a then (0 : ℝ) else L i a a)))
        ≤ ∑ _i : Fin q, ε := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · subst i
            simpa using hε
          · have hx := identity_row_x_bounds hL hi hmiss hC
            have hz := identity_row_z_bounds hL hi hmiss hC
            simp [hi]
            linarith
    _ = (q : ℝ) * ε := by simp

lemma identity_massB_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    1 / 2 - ((q : ℝ) + 1) * ε ≤ massB L a ∧
      massB L a ≤ 1 / 2 + ((q : ℝ) + 1) * ε := by
  have hbc := identity_massB_sub_massC_le hL hε hmiss hC
  have hcb := identity_massC_sub_massB_le hL hε hmiss hC
  have hbd := identity_massB_sub_massD_le hL hε hmiss hC
  have hdb := identity_massD_sub_massB_le hL hε hmiss hC
  have hcd := identity_row_a_bounds hL hmiss hC
  have hcd' : 1 - ε ≤ massC L a + massD L a ∧ massC L a + massD L a ≤ 1 := by
    simpa [massC, massD] using hcd
  constructor <;> nlinarith [hcd']

lemma identity_massC_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    1 / 2 - ((q : ℝ) + 1) * ε ≤ massC L a ∧
      massC L a ≤ 1 / 2 + ((q : ℝ) + 1) * ε := by
  have hbc := identity_massB_sub_massC_le hL hε hmiss hC
  have hcb := identity_massC_sub_massB_le hL hε hmiss hC
  have hbd := identity_massB_sub_massD_le hL hε hmiss hC
  have hdb := identity_massD_sub_massB_le hL hε hmiss hC
  have hcd := identity_row_a_bounds hL hmiss hC
  have hcd' : 1 - ε ≤ massC L a + massD L a ∧ massC L a + massD L a ≤ 1 := by
    simpa [massC, massD] using hcd
  constructor <;> nlinarith [hcd']

lemma identity_massD_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    1 / 2 - ((q : ℝ) + 1) * ε ≤ massD L a ∧
      massD L a ≤ 1 / 2 + ((q : ℝ) + 1) * ε := by
  have hbc := identity_massB_sub_massC_le hL hε hmiss hC
  have hcb := identity_massC_sub_massB_le hL hε hmiss hC
  have hbd := identity_massB_sub_massD_le hL hε hmiss hC
  have hdb := identity_massD_sub_massB_le hL hε hmiss hC
  have hcd := identity_row_a_bounds hL hmiss hC
  have hcd' : 1 - ε ≤ massC L a + massD L a ∧ massC L a + massD L a ≤ 1 := by
    simpa [massC, massD] using hcd
  constructor <;> nlinarith [hcd']

noncomputable def identityLambda (L : Fin q → Fin q → Fin q → ℝ) (a i : Fin q) : ℝ :=
  if i = a then 0 else L i a a / massB L a

lemma identityLambda_apply_ne {L : Fin q → Fin q → Fin q → ℝ} {a i : Fin q} (hi : i ≠ a) :
    identityLambda L a i = L i a a / massB L a := by
  simp [identityLambda, hi]

lemma identityLambda_nonneg {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    {a : Fin q} (hS : 0 < massB L a) (i : Fin q) : 0 ≤ identityLambda L a i := by
  unfold identityLambda
  by_cases hi : i = a
  · simp [hi]
  · simp [hi]
    exact div_nonneg (hL.1 i a a) (le_of_lt hS)

lemma sum_identityLambda_eq_one {L : Fin q → Fin q → Fin q → ℝ}
    {a : Fin q} (hS : massB L a ≠ 0) :
    (∑ i : Fin q, identityLambda L a i) = 1 := by
  classical
  unfold identityLambda
  have hdiv : (∑ i : Fin q, (if i = a then (0 : ℝ) else L i a a / massB L a))
      = (∑ i : Fin q, if i = a then (0 : ℝ) else L i a a) / massB L a := by
    have hterm : ∀ i : Fin q,
        (if i = a then (0 : ℝ) else L i a a / massB L a)
          = (if i = a then (0 : ℝ) else L i a a) * (massB L a)⁻¹ := by
      intro i
      by_cases hi : i = a <;> simp [hi, div_eq_mul_inv]
    calc
      (∑ i : Fin q, (if i = a then (0 : ℝ) else L i a a / massB L a))
          = ∑ i : Fin q, (if i = a then (0 : ℝ) else L i a a) * (massB L a)⁻¹ := by
              apply Finset.sum_congr rfl
              intro i _
              exact hterm i
      _ = (∑ i : Fin q, if i = a then (0 : ℝ) else L i a a) * (massB L a)⁻¹ :=
              (Finset.sum_mul ..).symm
      _ = (∑ i : Fin q, if i = a then (0 : ℝ) else L i a a) / massB L a := by
              rw [div_eq_mul_inv]
  rw [hdiv]
  unfold massB
  exact div_self hS

lemma identityLambda_le_one {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    {a : Fin q} (hS : 0 < massB L a) (i : Fin q) : identityLambda L a i ≤ 1 := by
  calc
    identityLambda L a i ≤ ∑ j : Fin q, identityLambda L a j :=
      Finset.single_le_sum
        (f := fun j : Fin q => identityLambda L a j)
        (fun j _ => identityLambda_nonneg hL hS j)
        (Finset.mem_univ i)
    _ = 1 := sum_identityLambda_eq_one hS.ne'

lemma abs_div_two_sub_le {B S δ : ℝ} (hB0 : 0 ≤ B) (hBS : B ≤ S)
    (hSlo : 1 / 2 - δ ≤ S) (hShi : S ≤ 1 / 2 + δ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) :
    |B / (2 * S) - B| ≤ δ := by
  have hSpos : 0 < S := by linarith
  have hS2pos : 0 < 2 * S := by linarith
  have hnum : |1 - 2 * S| ≤ 2 * δ := by
    rw [abs_le]
    constructor <;> linarith
  have heq : B / (2 * S) - B = B * (1 - 2 * S) / (2 * S) := by
    field_simp [hSpos.ne']
  rw [heq, abs_div, abs_mul, abs_of_nonneg hB0, abs_of_pos hS2pos]
  have hup : B * |1 - 2 * S| ≤ B * (2 * δ) :=
    mul_le_mul_of_nonneg_left hnum hB0
  have hdiv := div_le_div_of_nonneg_right hup (le_of_lt hS2pos)
  calc
    B * |1 - 2 * S| / (2 * S) ≤ B * (2 * δ) / (2 * S) := hdiv
    _ = δ * (B / S) := by
      field_simp [hSpos.ne']
    _ ≤ δ := by
      have hBSdiv : B / S ≤ 1 := (div_le_one hSpos).mpr hBS
      nlinarith [mul_le_mul_of_nonneg_left hBSdiv hδ0]

lemma identity_lambda_half_close {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hδsmall : ((q : ℝ) + 1) * ε ≤ 1 / 4) :
    |L i a a - identityLambda L a i / 2| ≤ ((q : ℝ) + 1) * ε := by
  let δ : ℝ := ((q : ℝ) + 1) * ε
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    have hq : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    nlinarith
  have hB := identity_massB_bounds hL hε hmiss hC
  have hB0 : 0 ≤ L i a a := hL.1 i a a
  have hBS : L i a a ≤ massB L a := by
    unfold massB
    have hterm : (if i = a then (0 : ℝ) else L i a a) = L i a a := by simp [hi]
    rw [← hterm]
    exact Finset.single_le_sum
      (f := fun j : Fin q => if j = a then (0 : ℝ) else L j a a)
      (by
        intro j _
        by_cases hj : j = a <;> simp [hj, hL.1])
      (Finset.mem_univ i)
  have hdiv := abs_div_two_sub_le (B := L i a a) (S := massB L a) (δ := δ)
    hB0 hBS (by simpa [δ] using hB.1) (by simpa [δ] using hB.2) hδ0 hδsmall
  have hSpos : 0 < massB L a := by linarith [hB.1, hB.2, hδsmall]
  have hEq : identityLambda L a i / 2 - L i a a
      = L i a a / (2 * massB L a) - L i a a := by
    rw [identityLambda_apply_ne hi]
    field_simp [hSpos.ne']
  rw [abs_sub_comm (L i a a), hEq]
  exact hdiv

lemma identity_good_three_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hδsmall : ((q : ℝ) + 1) * ε ≤ 1 / 4) :
    |L i i i - (1 - identityLambda L a i / 2)| ≤ ε + ((q : ℝ) + 1) * ε
      ∧ |L i a a - identityLambda L a i / 2| ≤ ((q : ℝ) + 1) * ε
      ∧ |L a i a - identityLambda L a i / 2| ≤ ε + ((q : ℝ) + 1) * ε
      ∧ |L a a i - identityLambda L a i / 2| ≤ ε + ((q : ℝ) + 1) * ε := by
  let δ : ℝ := ((q : ℝ) + 1) * ε
  have hx := identity_row_x_bounds hL hi hmiss hC
  have hy := identity_row_y_bounds hL hi hmiss hC
  have hz := identity_row_z_bounds hL hi hmiss hC
  have hBclose := identity_lambda_half_close hL hi hε hmiss hC hδsmall
  have hx_abs : |1 - (L i i i + L i a a)| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have hy_abs : |1 - (L i i i + L a i a)| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have hz_abs : |1 - (L i i i + L a a i)| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have hBC : |L i a a - L a i a| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have hBD : |L i a a - L a a i| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have hx_abs' : |L i i i - (1 - L i a a)| ≤ ε := by
    have hEq : L i i i - (1 - L i a a)
        = -(1 - (L i i i + L i a a)) := by ring
    rw [hEq, abs_neg]
    exact hx_abs
  have hdiag : |L i i i - (1 - identityLambda L a i / 2)| ≤ ε + δ := by
    have hEq : L i i i - (1 - identityLambda L a i / 2)
        = (L i i i - (1 - L i a a))
          + (-(L i a a - identityLambda L a i / 2)) := by ring
    rw [hEq]
    calc
      |(L i i i - (1 - L i a a))
          + (-(L i a a - identityLambda L a i / 2))|
          ≤ |L i i i - (1 - L i a a)|
              + |-(L i a a - identityLambda L a i / 2)| := abs_add_le _ _
      _ = |L i i i - (1 - L i a a)|
              + |L i a a - identityLambda L a i / 2| := by rw [abs_neg]
      _ ≤ ε + δ := by linarith
  have hCclose : |L a i a - identityLambda L a i / 2| ≤ ε + δ := by
    have hBC' : |L a i a - L i a a| ≤ ε := by
      rwa [abs_sub_comm] at hBC
    calc
      |L a i a - identityLambda L a i / 2|
          = |(L a i a - L i a a) + (L i a a - identityLambda L a i / 2)| := by
            congr 1
            ring
      _ ≤ |L a i a - L i a a| + |L i a a - identityLambda L a i / 2| := abs_add_le _ _
      _ ≤ ε + δ := by linarith [hBC']
  have hDclose : |L a a i - identityLambda L a i / 2| ≤ ε + δ := by
    have hBD' : |L a a i - L i a a| ≤ ε := by
      rwa [abs_sub_comm] at hBD
    calc
      |L a a i - identityLambda L a i / 2|
          = |(L a a i - L i a a) + (L i a a - identityLambda L a i / 2)| := by
            congr 1
            ring
      _ ≤ |L a a i - L i a a| + |L i a a - identityLambda L a i / 2| := abs_add_le _ _
      _ ≤ ε + δ := by linarith [hBD']
  exact ⟨by simpa [δ] using hdiag, by simpa [δ] using hBclose,
    by simpa [δ] using hCclose, by simpa [δ] using hDclose⟩

noncomputable def identityMixture (a : Fin q) (lam : Fin q → ℝ) (x y z : Fin q) : ℝ :=
  if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z then
    if x = y ∧ y = z then
      if x = a then 0 else 1 - lam x / 2
    else if x = a ∧ y = a ∧ z ≠ a then lam z / 2
    else if x = a ∧ z = a ∧ y ≠ a then lam y / 2
    else if y = a ∧ z = a ∧ x ≠ a then lam x / 2
    else 0
  else 0

noncomputable def l1Dist (L M : Fin q → Fin q → Fin q → ℝ) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, |L x y z - M x y z|

lemma identity_pointwise_mixture_close {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hδsmall : ((q : ℝ) + 1) * ε ≤ 1 / 4) (x y z : Fin q) :
    |L x y z - identityMixture a (identityLambda L a) x y z|
      ≤ if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
        then ε + ((q : ℝ) + 1) * ε else L x y z := by
  classical
  by_cases hgood : violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
  · rw [if_pos hgood]
    have hnot : ¬ (x = a ∧ y = a ∧ z = a) := by
      rintro ⟨rfl, rfl, rfl⟩
      norm_num [violation, zeroCount] at hgood
    rcases (violation_id_eq_zeroCount_iff a x y z hnot).mp hgood with
      hdiag | hB | hC' | hD
    · rcases hdiag with ⟨hxy, hyz⟩
      subst y
      subst z
      have hxa : x ≠ a := by
        intro hx
        subst x
        exact hnot ⟨rfl, rfl, rfl⟩
      have hgb := identity_good_three_bounds hL hxa hε hmiss hC hδsmall
      have hM : identityMixture a (identityLambda L a) x x x
          = 1 - identityLambda L a x / 2 := by
        simp [identityMixture, hgood, hxa]
      rw [hM]
      exact hgb.1
    · rcases hB with ⟨hx, hy, hz⟩
      subst x
      subst y
      have hgb := identity_good_three_bounds (L := L) (a := a) (i := z)
        hL hz hε hmiss hC hδsmall
      have hM : identityMixture a (identityLambda L a) a a z
          = identityLambda L a z / 2 := by
        simp [identityMixture, hgood, hz, hz.symm]
      rw [hM]
      have hbound := hgb.2.2.2
      nlinarith
    · rcases hC' with ⟨hx, hz, hy⟩
      subst x
      subst z
      have hgb := identity_good_three_bounds (L := L) (a := a) (i := y)
        hL hy hε hmiss hC hδsmall
      have hM : identityMixture a (identityLambda L a) a y a
          = identityLambda L a y / 2 := by
        simp [identityMixture, hgood, hy, hy.symm]
      rw [hM]
      have hbound := hgb.2.2.1
      nlinarith
    · rcases hD with ⟨hy, hz, hx⟩
      subst y
      subst z
      have hgb := identity_good_three_bounds (L := L) (a := a) (i := x)
        hL hx hε hmiss hC hδsmall
      have hM : identityMixture a (identityLambda L a) x a a
          = identityLambda L a x / 2 := by
        simp [identityMixture, hgood, hx]
      rw [hM]
      have hbound := hgb.2.1
      nlinarith
  · rw [if_neg hgood]
    have hM : identityMixture a (identityLambda L a) x y z = 0 := by
      simp [identityMixture, hgood]
    rw [hM, sub_zero, abs_of_nonneg (hL.1 x y z)]

lemma identity_l1_dist_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hδsmall : ((q : ℝ) + 1) * ε ≤ 1 / 4) :
    l1Dist L (identityMixture a (identityLambda L a))
      ≤ identityBadMass L a + (q : ℝ) ^ 3 * (ε + ((q : ℝ) + 1) * ε) := by
  classical
  let C : ℝ := ε + ((q : ℝ) + 1) * ε
  have hqnonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hC0 : 0 ≤ C := by
    dsimp [C]
    nlinarith
  have hpoint : ∀ x y z : Fin q,
      |L x y z - identityMixture a (identityLambda L a) x y z|
        ≤ (if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
            then (0 : ℝ) else L x y z) + C := by
    intro x y z
    have hp := identity_pointwise_mixture_close hL hε hmiss hC hδsmall x y z
    by_cases hgood : violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
    · rw [if_pos hgood] at hp
      rw [if_pos hgood]
      simpa [C] using hp.trans (by linarith [hC0])
    · rw [if_neg hgood] at hp
      rw [if_neg hgood]
      linarith [hC0]
  have hsum : l1Dist L (identityMixture a (identityLambda L a))
      ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          (if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
            then (0 : ℝ) else L x y z))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, C) := by
    unfold l1Dist
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          |L x y z - identityMixture a (identityLambda L a) x y z|)
          ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              ((if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
                  then (0 : ℝ) else L x y z) + C)) := by
                    apply Finset.sum_le_sum
                    intro x _
                    apply Finset.sum_le_sum
                    intro y _
                    apply Finset.sum_le_sum
                    intro z _
                    exact hpoint x y z
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hbad : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      (if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
        then (0 : ℝ) else L x y z)) = identityBadMass L a := by
    unfold identityBadMass idBadWeight
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z <;>
      simp [hg]
  have hconst : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, C)
      = (q : ℝ) ^ 3 * C := by
    simp [Finset.sum_const, pow_succ]
    ring
  calc
    l1Dist L (identityMixture a (identityLambda L a))
        ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            (if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
              then (0 : ℝ) else L x y z))
          + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, C) := hsum
    _ = identityBadMass L a + (q : ℝ) ^ 3 * C := by rw [hbad, hconst]
    _ = _ := by rfl

lemma exists_missing_diagonal_of_irreducible {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (hI : Irreducible L) :
    ∃ a : Fin q, L a a a = 0 := by
  by_contra h
  push_neg at h
  have hpos : ∀ a : Fin q, 0 < L a a a := by
    intro a
    exact lt_of_le_of_ne (hL.1 a a a) (Ne.symm (h a))
  exact hI ⟨id, id, Function.bijective_id, Function.bijective_id,
    by simpa using hpos⟩

theorem identity_near_mixture_of_charge_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (hI : Irreducible L) {ε : ℝ} (hε : 0 ≤ ε)
    (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hδsmall : ((q : ℝ) + 1) * ε ≤ 1 / 4) :
    ∃ a : Fin q, L a a a = 0 ∧
      (∀ i : Fin q, 0 ≤ identityLambda L a i)
      ∧ (∑ i : Fin q, identityLambda L a i) = 1
      ∧ identityLambda L a a = 0
      ∧ l1Dist L (identityMixture a (identityLambda L a))
          ≤ ε + (q : ℝ) ^ 3 * (ε + ((q : ℝ) + 1) * ε) := by
  rcases exists_missing_diagonal_of_irreducible hL hI with ⟨a, hmiss⟩
  have hB := identity_massB_bounds hL hε hmiss hC
  let δ : ℝ := ((q : ℝ) + 1) * ε
  have hS : 0 < massB L a := by
    linarith [hB.1, hδsmall]
  have hnonneg : ∀ i : Fin q, 0 ≤ identityLambda L a i :=
    fun i => identityLambda_nonneg hL hS i
  have hsum : (∑ i : Fin q, identityLambda L a i) = 1 :=
    sum_identityLambda_eq_one hS.ne'
  have ha : identityLambda L a a = 0 := by simp [identityLambda]
  have hl1 := identity_l1_dist_le hL hε hmiss hC hδsmall
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  refine ⟨a, hmiss, hnonneg, hsum, ha, ?_⟩
  linarith

noncomputable def margXY (L : Fin q → Fin q → Fin q → ℝ) (x y : Fin q) : ℝ :=
  ∑ z : Fin q, L x y z

noncomputable def margXZ (L : Fin q → Fin q → Fin q → ℝ) (x z : Fin q) : ℝ :=
  ∑ y : Fin q, L x y z

noncomputable def margYZ (L : Fin q → Fin q → Fin q → ℝ) (y z : Fin q) : ℝ :=
  ∑ x : Fin q, L x y z

noncomputable def frobSq (U : Fin q → Fin q → ℝ) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, (U x y) ^ 2

noncomputable def frobDefect (U : Fin q → Fin q → ℝ) : ℝ :=
  (q : ℝ) - frobSq U

noncomputable def identityMarginal (a : Fin q) (lam : Fin q → ℝ)
    (x y : Fin q) : ℝ :=
  if x = a ∧ y = a then 1 / 2
  else if x = a then lam y / 2
  else if y = a then lam x / 2
  else if x = y then 1 - lam x / 2
  else 0


lemma margXY_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) (x y : Fin q) :
    margXY (identityMixture a lam) x y = identityMarginal a lam x y := by
  classical
  unfold margXY
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y
      have hterm : ∀ z : Fin q,
          identityMixture a lam a a z = if z = a then (0 : ℝ) else lam z / 2 := by
        intro z
        by_cases hz : z = a
        · subst z
          norm_num [identityMixture, violation, zeroCount]
        · have hg : violation (Equiv.refl (Fin q)) a a z = zeroCount a a a z := by
            apply (violation_id_eq_zeroCount_iff a a a z ?_).mpr
            · exact Or.inr (Or.inl ⟨rfl, rfl, hz⟩)
            · rintro ⟨_, _, h⟩
              exact hz h
          simp [identityMixture, hg, hz, Ne.symm hz]
      calc
        (∑ z : Fin q, identityMixture a lam a a z)
            = ∑ z : Fin q, (if z = a then (0 : ℝ) else lam z / 2) := by
              apply Finset.sum_congr rfl
              intro z _
              exact hterm z
        _ = (∑ z : Fin q, lam z) / 2 := by
              have hdiv : (∑ z : Fin q, (if z = a then (0 : ℝ) else lam z / 2))
                  = (∑ z : Fin q, (if z = a then (0 : ℝ) else lam z)) / 2 := by
                simp_rw [div_eq_mul_inv]
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro z _
                by_cases hz : z = a <;> simp [hz]
              have hmask : (∑ z : Fin q, (if z = a then (0 : ℝ) else lam z))
                  = (∑ z : Fin q, lam z) := by
                calc
                  (∑ z : Fin q, (if z = a then (0 : ℝ) else lam z))
                      = ∑ z : Fin q, (if z = a then lam a else lam z) := by
                        apply Finset.sum_congr rfl
                        intro z _
                        by_cases hz : z = a
                        · subst z
                          simp [hlam0]
                        · simp [hz]
                  _ = ∑ z : Fin q, lam z := by
                        apply Finset.sum_congr rfl
                        intro z _
                        by_cases hz : z = a <;> simp [hz]
              rw [hdiv, hmask]
        _ = 1 / 2 := by rw [hsum]
        _ = identityMarginal a lam a a := by simp [identityMarginal]
    · have hnotgood : ∀ z : Fin q, z ≠ a →
          violation (Equiv.refl (Fin q)) a y z ≠ zeroCount a a y z := by
        intro z hz hEq
        have hnot : ¬ (a = a ∧ y = a ∧ z = a) := by
          rintro ⟨_, h, _⟩
          exact hy h
        have hc := (violation_id_eq_zeroCount_iff a a y z hnot).mp hEq
        rcases hc with h | h | h | h
        · exact hy h.1.symm
        · exact hy h.2.1
        · exact hz h.2.1
        · exact hy h.1
      have hterm : ∀ z : Fin q,
          identityMixture a lam a y z = if z = a then lam y / 2 else 0 := by
        intro z
        by_cases hz : z = a
        · subst z
          have hg : violation (Equiv.refl (Fin q)) a y a = zeroCount a a y a := by
            apply (violation_id_eq_zeroCount_iff a a y a ?_).mpr
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hy⟩))
            · rintro ⟨_, h, _⟩
              exact hy h
          simp [identityMixture, hg, hy]
        · have hng := hnotgood z hz
          simp [identityMixture, hng, hz]
      calc
        (∑ z : Fin q, identityMixture a lam a y z)
            = ∑ z : Fin q, (if z = a then lam y / 2 else 0) := by
              apply Finset.sum_congr rfl
              intro z _
              exact hterm z
        _ = lam y / 2 := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro z _ hz
                simp [hz]
              · intro h
                exact (h (Finset.mem_univ a)).elim
        _ = identityMarginal a lam a y := by simp [identityMarginal, hy]
  · by_cases hy : y = a
    · subst y
      have hnotgood : ∀ z : Fin q, z ≠ a →
          violation (Equiv.refl (Fin q)) x a z ≠ zeroCount a x a z := by
        intro z hz hEq
        have hnot : ¬ (x = a ∧ a = a ∧ z = a) := by
          rintro ⟨h, _, _⟩
          exact hx h
        have hc := (violation_id_eq_zeroCount_iff a x a z hnot).mp hEq
        rcases hc with h | h | h | h
        · exact hx h.1
        · exact hx h.1
        · exact hx h.1
        · exact hz h.2.1
      have hterm : ∀ z : Fin q,
          identityMixture a lam x a z = if z = a then lam x / 2 else 0 := by
        intro z
        by_cases hz : z = a
        · subst z
          have hg : violation (Equiv.refl (Fin q)) x a a = zeroCount a x a a := by
            apply (violation_id_eq_zeroCount_iff a x a a ?_).mpr
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hx⟩))
            · rintro ⟨h, _, _⟩
              exact hx h
          simp [identityMixture, hg, hx]
        · have hng := hnotgood z hz
          simp [identityMixture, hng, hz]
      calc
        (∑ z : Fin q, identityMixture a lam x a z)
            = ∑ z : Fin q, (if z = a then lam x / 2 else 0) := by
              apply Finset.sum_congr rfl
              intro z _
              exact hterm z
        _ = lam x / 2 := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro z _ hz
                simp [hz]
              · intro h
                exact (h (Finset.mem_univ a)).elim
        _ = identityMarginal a lam x a := by simp [identityMarginal, hx]
    · by_cases hxy : x = y
      · subst y
        have hnotgood : ∀ z : Fin q, z ≠ x →
            violation (Equiv.refl (Fin q)) x x z ≠ zeroCount a x x z := by
          intro z hz hEq
          have hnot : ¬ (x = a ∧ x = a ∧ z = a) := by
            rintro ⟨h, _, _⟩
            exact hx h
          have hc := (violation_id_eq_zeroCount_iff a x x z hnot).mp hEq
          rcases hc with h | h | h | h
          · exact hz h.2.symm
          · exact hx h.1
          · exact hx h.1
          · exact hx h.1
        have hterm : ∀ z : Fin q,
            identityMixture a lam x x z
              = if z = x then (1 - lam x / 2) else 0 := by
          intro z
          by_cases hz : z = x
          · subst z
            have hg : violation (Equiv.refl (Fin q)) x x x = zeroCount a x x x := by
              apply (violation_id_eq_zeroCount_iff a x x x ?_).mpr
              · exact Or.inl ⟨rfl, rfl⟩
              · rintro ⟨h, _, _⟩
                exact hx h
            simp [identityMixture, hg, hx]
          · have hng := hnotgood z hz
            simp [identityMixture, hng, hz]
        calc
          (∑ z : Fin q, identityMixture a lam x x z)
              = ∑ z : Fin q, (if z = x then (1 - lam x / 2) else 0) := by
                apply Finset.sum_congr rfl
                intro z _
                exact hterm z
          _ = 1 - lam x / 2 := by
                rw [Finset.sum_eq_single x]
                · simp
                · intro z _ hz
                  simp [hz]
                · intro h
                  exact (h (Finset.mem_univ x)).elim
          _ = identityMarginal a lam x x := by simp [identityMarginal, hx]
      · have hterm : ∀ z : Fin q, identityMixture a lam x y z = 0 := by
          intro z
          have hnot : ¬ (x = a ∧ y = a ∧ z = a) := by
            rintro ⟨h, _, _⟩
            exact hx h
          have hng : violation (Equiv.refl (Fin q)) x y z ≠ zeroCount a x y z := by
            intro hEq
            have hc := (violation_id_eq_zeroCount_iff a x y z hnot).mp hEq
            rcases hc with h | h | h | h
            · exact hxy h.1
            · exact hx h.1
            · exact hx h.1
            · exact hy h.1
          simp [identityMixture, hng]
        calc
          (∑ z : Fin q, identityMixture a lam x y z) = 0 := by
                apply Finset.sum_eq_zero
                intro z _
                exact hterm z
          _ = identityMarginal a lam x y := by simp [identityMarginal, hx, hy, hxy]

lemma identityMixture_swap12 (a : Fin q) (lam : Fin q → ℝ) (x y z : Fin q) :
    identityMixture a lam y x z = identityMixture a lam x y z := by
  classical
  unfold identityMixture
  rw [violation_id_swap12, zeroCount_swap12]
  by_cases hg : violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
  · simp only [if_pos hg]
    by_cases hxy : x = y
    · subst y
      rfl
    · have hdiag1 : ¬ (y = x ∧ x = z) := by
        intro h
        exact hxy h.1.symm
      have hdiag2 : ¬ (x = y ∧ y = z) := by
        intro h
        exact hxy h.1
      simp only [hdiag1, hdiag2, if_false]
      by_cases hxa : x = a <;> by_cases hya : y = a <;>
        by_cases hza : z = a <;> simp [hxa, hya, hza]
  · simp [hg]

lemma identityMixture_swap13 (a : Fin q) (lam : Fin q → ℝ) (x y z : Fin q) :
    identityMixture a lam z y x = identityMixture a lam x y z := by
  classical
  unfold identityMixture
  rw [violation_id_swap13, zeroCount_swap13]
  by_cases hg : violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
  · simp only [if_pos hg]
    by_cases hxz : x = z
    · subst z
      rfl
    · have hdiag1 : ¬ (z = y ∧ y = x) := by
        intro h
        exact hxz (h.2.symm.trans h.1.symm)
      have hdiag2 : ¬ (x = y ∧ y = z) := by
        intro h
        exact hxz (h.1.trans h.2)
      simp only [hdiag1, hdiag2, if_false]
      by_cases hxa : x = a <;> by_cases hya : y = a <;>
        by_cases hza : z = a <;> simp [hxa, hya, hza]
  · simp [hg]

lemma identityMixture_swap23 (a : Fin q) (lam : Fin q → ℝ) (x y z : Fin q) :
    identityMixture a lam x z y = identityMixture a lam x y z := by
  calc
    identityMixture a lam x z y = identityMixture a lam z x y :=
      (identityMixture_swap12 a lam x z y).symm
    _ = identityMixture a lam y x z :=
      (identityMixture_swap13 a lam z x y).symm
    _ = identityMixture a lam x y z :=
      (identityMixture_swap12 a lam y x z).symm

lemma margXZ_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) (x z : Fin q) :
    margXZ (identityMixture a lam) x z = identityMarginal a lam x z := by
  unfold margXZ
  have h := margXY_identityMixture (a := a) (lam := lam) hlam0 hsum x z
  rw [← h]
  unfold margXY
  apply Finset.sum_congr rfl
  intro y _
  exact (identityMixture_swap23 a lam x y z).symm

lemma margYZ_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) (y z : Fin q) :
    margYZ (identityMixture a lam) y z = identityMarginal a lam y z := by
  unfold margYZ
  have h := margXZ_identityMixture (a := a) (lam := lam) hlam0 hsum y z
  rw [← h]
  unfold margXZ
  apply Finset.sum_congr rfl
  intro x _
  exact (identityMixture_swap12 a lam x y z).symm

lemma sum_div_const' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]

lemma frobSq_identityMarginal {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) :
    frobSq (identityMarginal a lam)
      = (q : ℝ) - 7 / 4 + (3 / 4) * (∑ i : Fin q, lam i ^ 2) := by
  classical
  let S2 : ℝ := ∑ i : Fin q, lam i ^ 2
  have hS2erase : (∑ y ∈ (Finset.univ : Finset (Fin q)).erase a, lam y ^ 2) = S2 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
      (fun y : Fin q => lam y ^ 2) (Finset.mem_univ a)
    simpa [hlam0, S2] using h
  have hrow_a : (∑ y : Fin q, (identityMarginal a lam a y) ^ 2)
      = 1 / 4 + S2 / 4 := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin q))
      (fun y : Fin q => (identityMarginal a lam a y) ^ 2) (Finset.mem_univ a)]
    have hterm : ∀ y ∈ (Finset.univ : Finset (Fin q)).erase a,
        (identityMarginal a lam a y) ^ 2 = lam y ^ 2 / 4 := by
      intro y hy
      have hya : y ≠ a := (Finset.mem_erase.mp hy).1
      simp [identityMarginal, hya]
      ring
    rw [Finset.sum_congr rfl hterm, sum_div_const' _ _ 4, hS2erase]
    simp [identityMarginal]
    norm_num
  have hrow_other : ∀ x ∈ (Finset.univ : Finset (Fin q)).erase a,
      (∑ y : Fin q, (identityMarginal a lam x y) ^ 2)
        = lam x ^ 2 / 4 + (1 - lam x / 2) ^ 2 := by
    intro x hx
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin q))
      (fun y : Fin q => (identityMarginal a lam x y) ^ 2) (Finset.mem_univ a)]
    have hay : (identityMarginal a lam x a) ^ 2 = lam x ^ 2 / 4 := by
      simp [identityMarginal, hxa]
      ring
    rw [hay]
    have hrest : (∑ y ∈ (Finset.univ : Finset (Fin q)).erase a,
        (identityMarginal a lam x y) ^ 2) = (1 - lam x / 2) ^ 2 := by
      rw [Finset.sum_eq_single x]
      · have hxx : identityMarginal a lam x x = 1 - lam x / 2 := by
          simp [identityMarginal, hxa]
        rw [hxx]
      · intro y hy hyx
        have hya : y ≠ a := (Finset.mem_erase.mp hy).1
        have hterm : identityMarginal a lam x y = 0 := by
          have hxy : x ≠ y := fun h => hyx h.symm
          simp [identityMarginal, hxa, hya, hxy]
        simp [hterm]
      · intro h
        exact (h (by simp [hxa])).elim
    rw [hrest]
  unfold frobSq
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin q))
    (fun x : Fin q => ∑ y : Fin q, (identityMarginal a lam x y) ^ 2)
    (Finset.mem_univ a)]
  rw [hrow_a]
  rw [Finset.sum_congr rfl hrow_other]
  have hsum_other : (∑ x ∈ (Finset.univ : Finset (Fin q)).erase a,
      (lam x ^ 2 / 4 + (1 - lam x / 2) ^ 2))
      = ((q : ℝ) - 1) - 1 + S2 / 2 := by
    have hpt : ∀ x : Fin q,
        lam x ^ 2 / 4 + (1 - lam x / 2) ^ 2
          = 1 - lam x + lam x ^ 2 / 2 := by
      intro x
      ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    have hcard : (((Finset.univ : Finset (Fin q)).erase a).card : ℝ) = (q : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
      have hq1 : 1 ≤ q := by
        have := Fin.pos a
        omega
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_sub hq1]
      norm_num
    have hlam_erase : (∑ x ∈ (Finset.univ : Finset (Fin q)).erase a, lam x) = 1 := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) lam (Finset.mem_univ a)
      simpa [hlam0, hsum] using h
    have hS2erase' : (∑ x ∈ (Finset.univ : Finset (Fin q)).erase a, lam x ^ 2) = S2 := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
        (fun x : Fin q => lam x ^ 2) (Finset.mem_univ a)
      simpa [hlam0, S2] using h
    calc
      (∑ x ∈ (Finset.univ : Finset (Fin q)).erase a,
          (1 - lam x + lam x ^ 2 / 2))
          = (∑ _x ∈ (Finset.univ : Finset (Fin q)).erase a, (1 : ℝ))
            - (∑ x ∈ (Finset.univ : Finset (Fin q)).erase a, lam x)
            + (∑ x ∈ (Finset.univ : Finset (Fin q)).erase a, lam x ^ 2 / 2) := by
                simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ((q : ℝ) - 1) - 1 + S2 / 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one, hlam_erase,
              sum_div_const' _ _ 2, hS2erase']
  rw [hsum_other]
  field_simp
  ring

lemma frobSq_margXY_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) :
    frobSq (margXY (identityMixture a lam))
      = (q : ℝ) - 7 / 4 + (3 / 4) * (∑ i : Fin q, lam i ^ 2) := by
  classical
  have hfun : margXY (identityMixture a lam) = identityMarginal a lam := by
    funext x y
    exact margXY_identityMixture hlam0 hsum x y
  rw [hfun]
  exact frobSq_identityMarginal hlam0 hsum

lemma frobSq_margXZ_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) :
    frobSq (margXZ (identityMixture a lam))
      = (q : ℝ) - 7 / 4 + (3 / 4) * (∑ i : Fin q, lam i ^ 2) := by
  classical
  have hfun : margXZ (identityMixture a lam) = identityMarginal a lam := by
    funext x z
    exact margXZ_identityMixture hlam0 hsum x z
  rw [hfun]
  exact frobSq_identityMarginal hlam0 hsum

lemma frobSq_margYZ_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) :
    frobSq (margYZ (identityMixture a lam))
      = (q : ℝ) - 7 / 4 + (3 / 4) * (∑ i : Fin q, lam i ^ 2) := by
  classical
  have hfun : margYZ (identityMixture a lam) = identityMarginal a lam := by
    funext y z
    exact margYZ_identityMixture hlam0 hsum y z
  rw [hfun]
  exact frobSq_identityMarginal hlam0 hsum

lemma frobDefect_margXY_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) :
    frobDefect (margXY (identityMixture a lam))
      = 7 / 4 - (3 / 4) * (∑ i : Fin q, lam i ^ 2) := by
  unfold frobDefect
  rw [frobSq_margXY_identityMixture hlam0 hsum]
  ring

lemma frobDefect_margXZ_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) :
    frobDefect (margXZ (identityMixture a lam))
      = 7 / 4 - (3 / 4) * (∑ i : Fin q, lam i ^ 2) := by
  unfold frobDefect
  rw [frobSq_margXZ_identityMixture hlam0 hsum]
  ring

lemma frobDefect_margYZ_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (hlam0 : lam a = 0) (hsum : (∑ i : Fin q, lam i) = 1) :
    frobDefect (margYZ (identityMixture a lam))
      = 7 / 4 - (3 / 4) * (∑ i : Fin q, lam i ^ 2) := by
  unfold frobDefect
  rw [frobSq_margYZ_identityMixture hlam0 hsum]
  ring

noncomputable def matrixL1 (U V : Fin q → Fin q → ℝ) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, |U x y - V x y|

lemma abs_frobSq_sub_le_two_matrixL1 {U V : Fin q → Fin q → ℝ}
    (hU0 : ∀ x y, 0 ≤ U x y) (hU1 : ∀ x y, U x y ≤ 1)
    (hV0 : ∀ x y, 0 ≤ V x y) (hV1 : ∀ x y, V x y ≤ 1) :
    |frobSq U - frobSq V| ≤ 2 * matrixL1 U V := by
  classical
  have hpoint : ∀ x y : Fin q,
      |(U x y) ^ 2 - (V x y) ^ 2| ≤ 2 * |U x y - V x y| := by
    intro x y
    have heq : (U x y) ^ 2 - (V x y) ^ 2
        = (U x y - V x y) * (U x y + V x y) := by ring
    rw [heq, abs_mul]
    have hsumle : |U x y + V x y| ≤ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [hU0 x y, hU1 x y, hV0 x y, hV1 x y]
    nlinarith [abs_nonneg (U x y - V x y)]
  unfold frobSq matrixL1
  calc
    |(∑ x : Fin q, ∑ y : Fin q, (U x y) ^ 2)
        - (∑ x : Fin q, ∑ y : Fin q, (V x y) ^ 2)|
        = |∑ x : Fin q, ∑ y : Fin q, ((U x y) ^ 2 - (V x y) ^ 2)| := by
          congr 1
          simp_rw [Finset.sum_sub_distrib]
    _ ≤ ∑ x : Fin q, ∑ y : Fin q, |(U x y) ^ 2 - (V x y) ^ 2| := by
          calc
            |∑ x : Fin q, ∑ y : Fin q, ((U x y) ^ 2 - (V x y) ^ 2)|
                ≤ ∑ x : Fin q, |∑ y : Fin q, ((U x y) ^ 2 - (V x y) ^ 2)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x : Fin q, ∑ y : Fin q, |(U x y) ^ 2 - (V x y) ^ 2| := by
                  apply Finset.sum_le_sum
                  intro x _
                  exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin q, ∑ y : Fin q, 2 * |U x y - V x y| := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          exact hpoint x y
    _ = 2 * ∑ x : Fin q, ∑ y : Fin q, |U x y - V x y| := by
          simp_rw [← Finset.mul_sum]

lemma matrixL1_margXY_le_l1Dist (L M : Fin q → Fin q → Fin q → ℝ) :
    matrixL1 (margXY L) (margXY M) ≤ l1Dist L M := by
  classical
  unfold matrixL1 margXY l1Dist
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  calc
    |(∑ z : Fin q, L x y z) - (∑ z : Fin q, M x y z)|
        = |∑ z : Fin q, (L x y z - M x y z)| := by
          congr 1
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ z : Fin q, |L x y z - M x y z| := Finset.abs_sum_le_sum_abs _ _

lemma matrixL1_margXZ_le_l1Dist (L M : Fin q → Fin q → Fin q → ℝ) :
    matrixL1 (margXZ L) (margXZ M) ≤ l1Dist L M := by
  classical
  unfold matrixL1 margXZ l1Dist
  calc
    (∑ x : Fin q, ∑ z : Fin q,
        |(∑ y : Fin q, L x y z) - (∑ y : Fin q, M x y z)|)
        ≤ ∑ x : Fin q, ∑ z : Fin q, ∑ y : Fin q, |L x y z - M x y z| := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro z _
          calc
            |(∑ y : Fin q, L x y z) - (∑ y : Fin q, M x y z)|
                = |∑ y : Fin q, (L x y z - M x y z)| := by
                  congr 1
                  rw [Finset.sum_sub_distrib]
            _ ≤ ∑ y : Fin q, |L x y z - M x y z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, |L x y z - M x y z| := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]

lemma matrixL1_margYZ_le_l1Dist (L M : Fin q → Fin q → Fin q → ℝ) :
    matrixL1 (margYZ L) (margYZ M) ≤ l1Dist L M := by
  classical
  unfold matrixL1 margYZ l1Dist
  calc
    (∑ y : Fin q, ∑ z : Fin q,
        |(∑ x : Fin q, L x y z) - (∑ x : Fin q, M x y z)|)
        ≤ ∑ y : Fin q, ∑ z : Fin q, ∑ x : Fin q, |L x y z - M x y z| := by
          apply Finset.sum_le_sum
          intro y _
          apply Finset.sum_le_sum
          intro z _
          calc
            |(∑ x : Fin q, L x y z) - (∑ x : Fin q, M x y z)|
                = |∑ x : Fin q, (L x y z - M x y z)| := by
                  congr 1
                  rw [Finset.sum_sub_distrib]
            _ ≤ ∑ x : Fin q, |L x y z - M x y z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, |L x y z - M x y z| := by
          calc
            (∑ y : Fin q, ∑ z : Fin q, ∑ x : Fin q, |L x y z - M x y z|)
                = ∑ z : Fin q, ∑ y : Fin q, ∑ x : Fin q, |L x y z - M x y z| :=
                  Finset.sum_comm
            _ = ∑ z : Fin q, ∑ x : Fin q, ∑ y : Fin q, |L x y z - M x y z| := by
                  apply Finset.sum_congr rfl
                  intro z _
                  exact Finset.sum_comm
            _ = ∑ x : Fin q, ∑ z : Fin q, ∑ y : Fin q, |L x y z - M x y z| :=
                  Finset.sum_comm
            _ = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, |L x y z - M x y z| := by
                  apply Finset.sum_congr rfl
                  intro x _
                  exact Finset.sum_comm

lemma lam_le_one_of_nonneg_sum {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1) (i : Fin q) :
    lam i ≤ 1 := by
  calc
    lam i ≤ ∑ j : Fin q, lam j :=
      Finset.single_le_sum (f := lam) (fun j _ => h0 j) (Finset.mem_univ i)
    _ = 1 := hsum

lemma identityMarginal_nonneg {a : Fin q} {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (x y : Fin q) : 0 ≤ identityMarginal a lam x y := by
  classical
  have hle := lam_le_one_of_nonneg_sum h0 hsum
  unfold identityMarginal
  split_ifs with h1 h2 h3 h4
  · norm_num
  · exact div_nonneg (h0 _) (by norm_num)
  · exact div_nonneg (h0 _) (by norm_num)
  · nlinarith [h0 x, hle x]
  · norm_num

lemma identityMarginal_le_one {a : Fin q} {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (x y : Fin q) : identityMarginal a lam x y ≤ 1 := by
  classical
  have hle := lam_le_one_of_nonneg_sum h0 hsum
  unfold identityMarginal
  split_ifs with h1 h2 h3 h4
  · norm_num
  · nlinarith [hle y]
  · nlinarith [hle x]
  · nlinarith [h0 x]
  · norm_num

lemma margXY_nonneg_le_one {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (x y : Fin q) : 0 ≤ margXY L x y ∧ margXY L x y ≤ 1 := by
  constructor
  · unfold margXY
    exact Finset.sum_nonneg (fun z _ => hL.1 x y z)
  · calc
      margXY L x y = ∑ z : Fin q, L x y z := rfl
      _ ≤ ∑ y' : Fin q, ∑ z : Fin q, L x y' z :=
        Finset.single_le_sum
          (f := fun y' : Fin q => ∑ z : Fin q, L x y' z)
          (by
            intro y' _
            exact Finset.sum_nonneg (fun z _ => hL.1 x y' z))
          (Finset.mem_univ y)
      _ = 1 := hL.2.1 x

lemma margXZ_nonneg_le_one {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (x z : Fin q) : 0 ≤ margXZ L x z ∧ margXZ L x z ≤ 1 := by
  constructor
  · unfold margXZ
    exact Finset.sum_nonneg (fun y _ => hL.1 x y z)
  · calc
      margXZ L x z = ∑ y : Fin q, L x y z := rfl
      _ ≤ ∑ x' : Fin q, ∑ y : Fin q, L x' y z :=
        Finset.single_le_sum
          (f := fun x' : Fin q => ∑ y : Fin q, L x' y z)
          (by
            intro x' _
            exact Finset.sum_nonneg (fun y _ => hL.1 x' y z))
          (Finset.mem_univ x)
      _ = 1 := hL.2.2.2 z

lemma margYZ_nonneg_le_one {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (y z : Fin q) : 0 ≤ margYZ L y z ∧ margYZ L y z ≤ 1 := by
  constructor
  · unfold margYZ
    exact Finset.sum_nonneg (fun x _ => hL.1 x y z)
  · calc
      margYZ L y z = ∑ x : Fin q, L x y z := rfl
      _ ≤ ∑ x : Fin q, ∑ z' : Fin q, L x y z' := by
        apply Finset.sum_le_sum
        intro x _
        exact Finset.single_le_sum
          (f := fun z' : Fin q => L x y z')
          (by
            intro z' _
            exact hL.1 x y z')
          (Finset.mem_univ z)
      _ = 1 := hL.2.2.1 y

lemma abs_frobDefect_sub_le_two_matrixL1 {U V : Fin q → Fin q → ℝ}
    (hU0 : ∀ x y, 0 ≤ U x y) (hU1 : ∀ x y, U x y ≤ 1)
    (hV0 : ∀ x y, 0 ≤ V x y) (hV1 : ∀ x y, V x y ≤ 1) :
    |frobDefect U - frobDefect V| ≤ 2 * matrixL1 U V := by
  unfold frobDefect
  have h := abs_frobSq_sub_le_two_matrixL1 hU0 hU1 hV0 hV1
  rw [show (q : ℝ) - frobSq U - ((q : ℝ) - frobSq V)
      = -(frobSq U - frobSq V) by ring, abs_neg]
  exact h

lemma abs_frobDefect_margXY_identityMixture_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {lam : Fin q → ℝ} {η : ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (hlam0 : lam a = 0)
    (hl1 : l1Dist L (identityMixture a lam) ≤ η) :
    |frobDefect (margXY L) - frobDefect (margXY (identityMixture a lam))| ≤ 2 * η := by
  classical
  have hVeq : margXY (identityMixture a lam) = identityMarginal a lam := by
    funext x y
    exact margXY_identityMixture hlam0 hsum x y
  have hU0 : ∀ x y, 0 ≤ margXY L x y := fun x y => (margXY_nonneg_le_one hL x y).1
  have hU1 : ∀ x y, margXY L x y ≤ 1 := fun x y => (margXY_nonneg_le_one hL x y).2
  have hV0 : ∀ x y, 0 ≤ margXY (identityMixture a lam) x y := by
    intro x y
    rw [hVeq]
    exact identityMarginal_nonneg h0 hsum x y
  have hV1 : ∀ x y, margXY (identityMixture a lam) x y ≤ 1 := by
    intro x y
    rw [hVeq]
    exact identityMarginal_le_one h0 hsum x y
  have h := abs_frobDefect_sub_le_two_matrixL1 hU0 hU1 hV0 hV1
  have hm := matrixL1_margXY_le_l1Dist L (identityMixture a lam)
  linarith

lemma abs_frobDefect_margXZ_identityMixture_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {lam : Fin q → ℝ} {η : ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (hlam0 : lam a = 0)
    (hl1 : l1Dist L (identityMixture a lam) ≤ η) :
    |frobDefect (margXZ L) - frobDefect (margXZ (identityMixture a lam))| ≤ 2 * η := by
  classical
  have hVeq : margXZ (identityMixture a lam) = identityMarginal a lam := by
    funext x z
    exact margXZ_identityMixture hlam0 hsum x z
  have hU0 : ∀ x z, 0 ≤ margXZ L x z := fun x z => (margXZ_nonneg_le_one hL x z).1
  have hU1 : ∀ x z, margXZ L x z ≤ 1 := fun x z => (margXZ_nonneg_le_one hL x z).2
  have hV0 : ∀ x z, 0 ≤ margXZ (identityMixture a lam) x z := by
    intro x z
    rw [hVeq]
    exact identityMarginal_nonneg h0 hsum x z
  have hV1 : ∀ x z, margXZ (identityMixture a lam) x z ≤ 1 := by
    intro x z
    rw [hVeq]
    exact identityMarginal_le_one h0 hsum x z
  have h := abs_frobDefect_sub_le_two_matrixL1 hU0 hU1 hV0 hV1
  have hm := matrixL1_margXZ_le_l1Dist L (identityMixture a lam)
  linarith

lemma abs_frobDefect_margYZ_identityMixture_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {lam : Fin q → ℝ} {η : ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (hlam0 : lam a = 0)
    (hl1 : l1Dist L (identityMixture a lam) ≤ η) :
    |frobDefect (margYZ L) - frobDefect (margYZ (identityMixture a lam))| ≤ 2 * η := by
  classical
  have hVeq : margYZ (identityMixture a lam) = identityMarginal a lam := by
    funext y z
    exact margYZ_identityMixture hlam0 hsum y z
  have hU0 : ∀ y z, 0 ≤ margYZ L y z := fun y z => (margYZ_nonneg_le_one hL y z).1
  have hU1 : ∀ y z, margYZ L y z ≤ 1 := fun y z => (margYZ_nonneg_le_one hL y z).2
  have hV0 : ∀ y z, 0 ≤ margYZ (identityMixture a lam) y z := by
    intro y z
    rw [hVeq]
    exact identityMarginal_nonneg h0 hsum y z
  have hV1 : ∀ y z, margYZ (identityMixture a lam) y z ≤ 1 := by
    intro y z
    rw [hVeq]
    exact identityMarginal_le_one h0 hsum y z
  have h := abs_frobDefect_sub_le_two_matrixL1 hU0 hU1 hV0 hV1
  have hm := matrixL1_margYZ_le_l1Dist L (identityMixture a lam)
  linarith

lemma sum_sq_le_one_of_nonneg_sum {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1) :
    (∑ i : Fin q, lam i ^ 2) ≤ 1 := by
  have hle := lam_le_one_of_nonneg_sum h0 hsum
  calc
    (∑ i : Fin q, lam i ^ 2) ≤ ∑ i : Fin q, lam i := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [h0 i, hle i]
    _ = 1 := hsum

lemma one_le_frobDefect_margXY_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (hlam0 : lam a = 0) :
    1 ≤ frobDefect (margXY (identityMixture a lam)) := by
  rw [frobDefect_margXY_identityMixture hlam0 hsum]
  have hS := sum_sq_le_one_of_nonneg_sum h0 hsum
  linarith

lemma one_le_frobDefect_margXZ_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (hlam0 : lam a = 0) :
    1 ≤ frobDefect (margXZ (identityMixture a lam)) := by
  rw [frobDefect_margXZ_identityMixture hlam0 hsum]
  have hS := sum_sq_le_one_of_nonneg_sum h0 hsum
  linarith

lemma one_le_frobDefect_margYZ_identityMixture {a : Fin q} {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (hlam0 : lam a = 0) :
    1 ≤ frobDefect (margYZ (identityMixture a lam)) := by
  rw [frobDefect_margYZ_identityMixture hlam0 hsum]
  have hS := sum_sq_le_one_of_nonneg_sum h0 hsum
  linarith

lemma identity_badSliceY_sum_eq {L : Fin q → Fin q → Fin q → ℝ} (a : Fin q) :
    (∑ i : Fin q, ∑ x : Fin q, ∑ z : Fin q,
      L x i z * idBadWeight a x i z) = identityBadMass L a := by
  unfold identityBadMass
  rw [Finset.sum_comm]

lemma identity_badSliceZ_sum_eq {L : Fin q → Fin q → Fin q → ℝ} (a : Fin q) :
    (∑ i : Fin q, ∑ x : Fin q, ∑ y : Fin q,
      L x y i * idBadWeight a x y i) = identityBadMass L a := by
  unfold identityBadMass
  calc
    (∑ i : Fin q, ∑ x : Fin q, ∑ y : Fin q,
        L x y i * idBadWeight a x y i)
        = ∑ x : Fin q, ∑ i : Fin q, ∑ y : Fin q,
            L x y i * idBadWeight a x y i := Finset.sum_comm
    _ = ∑ x : Fin q, ∑ y : Fin q, ∑ i : Fin q,
            L x y i * idBadWeight a x y i := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm

lemma identity_massB_sub_massC_le_const {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    massB L a - massC L a ≤ ε := by
  classical
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hsumY := identity_badSliceY_sum_eq (L := L) a
  have hterm : ∀ i : Fin q,
      (if i = a then (0 : ℝ) else L i a a)
        - (if i = a then (0 : ℝ) else L a i a)
      ≤ if i = a then 0 else
          ∑ x : Fin q, ∑ z : Fin q, L x i z * idBadWeight a x i z := by
    intro i
    by_cases hi : i = a
    · simp [hi]
    · simp only [hi, if_false]
      have hx := identity_row_x_decomp hL hi
      have hy := identity_row_y_decomp hL hi
      have hnn : 0 ≤ ∑ x : Fin q, ∑ z : Fin q,
          L x i z * idBadWeight a x i z := by
        apply Finset.sum_nonneg
        intro x _
        apply Finset.sum_nonneg
        intro z _
        exact mul_nonneg (hL.1 x i z) (idBadWeight_nonneg a x i z)
      have hnx : 0 ≤ ∑ y : Fin q, ∑ z : Fin q,
          L i y z * idBadWeight a i y z := by
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z)
      linarith
  calc
    massB L a - massC L a
        = ∑ i : Fin q, ((if i = a then (0 : ℝ) else L i a a)
            - (if i = a then (0 : ℝ) else L a i a)) := by
          unfold massB massC
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin q, if i = a then 0 else
          ∑ x : Fin q, ∑ z : Fin q, L x i z * idBadWeight a x i z :=
          Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ ∑ i : Fin q, ∑ x : Fin q, ∑ z : Fin q,
          L x i z * idBadWeight a x i z := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · rw [if_pos hi]
            apply Finset.sum_nonneg
            intro x _
            apply Finset.sum_nonneg
            intro z _
            exact mul_nonneg (hL.1 x i z) (idBadWeight_nonneg a x i z)
          · simp [hi]
    _ = identityBadMass L a := hsumY
    _ ≤ ε := hbad

lemma identity_massC_sub_massB_le_const {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    massC L a - massB L a ≤ ε := by
  classical
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hterm : ∀ i : Fin q,
      (if i = a then (0 : ℝ) else L a i a)
        - (if i = a then (0 : ℝ) else L i a a)
      ≤ if i = a then 0 else
          ∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z := by
    intro i
    by_cases hi : i = a
    · simp [hi]
    · simp only [hi, if_false]
      have hx := identity_row_x_decomp hL hi
      have hy := identity_row_y_decomp hL hi
      have hnn : 0 ≤ ∑ y : Fin q, ∑ z : Fin q,
          L i y z * idBadWeight a i y z := by
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z)
      have hny : 0 ≤ ∑ x : Fin q, ∑ z : Fin q,
          L x i z * idBadWeight a x i z := by
        apply Finset.sum_nonneg
        intro x _
        apply Finset.sum_nonneg
        intro z _
        exact mul_nonneg (hL.1 x i z) (idBadWeight_nonneg a x i z)
      linarith
  calc
    massC L a - massB L a
        = ∑ i : Fin q, ((if i = a then (0 : ℝ) else L a i a)
            - (if i = a then (0 : ℝ) else L i a a)) := by
          unfold massB massC
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin q, if i = a then 0 else
          ∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z :=
          Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ ∑ i : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L i y z * idBadWeight a i y z := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · rw [if_pos hi]
            apply Finset.sum_nonneg
            intro y _
            apply Finset.sum_nonneg
            intro z _
            exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z)
          · simp [hi]
    _ = identityBadMass L a := rfl
    _ ≤ ε := hbad

lemma identity_massB_sub_massD_le_const {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    massB L a - massD L a ≤ ε := by
  classical
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hsumZ := identity_badSliceZ_sum_eq (L := L) a
  have hterm : ∀ i : Fin q,
      (if i = a then (0 : ℝ) else L i a a)
        - (if i = a then (0 : ℝ) else L a a i)
      ≤ if i = a then 0 else
          ∑ x : Fin q, ∑ y : Fin q, L x y i * idBadWeight a x y i := by
    intro i
    by_cases hi : i = a
    · simp [hi]
    · simp only [hi, if_false]
      have hx := identity_row_x_decomp hL hi
      have hz := identity_row_z_decomp hL hi
      have hnn : 0 ≤ ∑ x : Fin q, ∑ y : Fin q,
          L x y i * idBadWeight a x y i := by
        apply Finset.sum_nonneg
        intro x _
        apply Finset.sum_nonneg
        intro y _
        exact mul_nonneg (hL.1 x y i) (idBadWeight_nonneg a x y i)
      have hnx : 0 ≤ ∑ y : Fin q, ∑ z : Fin q,
          L i y z * idBadWeight a i y z := by
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z)
      linarith
  calc
    massB L a - massD L a
        = ∑ i : Fin q, ((if i = a then (0 : ℝ) else L i a a)
            - (if i = a then (0 : ℝ) else L a a i)) := by
          unfold massB massD
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin q, if i = a then 0 else
          ∑ x : Fin q, ∑ y : Fin q, L x y i * idBadWeight a x y i :=
          Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ ∑ i : Fin q, ∑ x : Fin q, ∑ y : Fin q,
          L x y i * idBadWeight a x y i := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · rw [if_pos hi]
            apply Finset.sum_nonneg
            intro x _
            apply Finset.sum_nonneg
            intro y _
            exact mul_nonneg (hL.1 x y i) (idBadWeight_nonneg a x y i)
          · simp [hi]
    _ = identityBadMass L a := hsumZ
    _ ≤ ε := hbad

lemma identity_massD_sub_massB_le_const {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    massD L a - massB L a ≤ ε := by
  classical
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hterm : ∀ i : Fin q,
      (if i = a then (0 : ℝ) else L a a i)
        - (if i = a then (0 : ℝ) else L i a a)
      ≤ if i = a then 0 else
          ∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z := by
    intro i
    by_cases hi : i = a
    · simp [hi]
    · simp only [hi, if_false]
      have hx := identity_row_x_decomp hL hi
      have hz := identity_row_z_decomp hL hi
      have hnn : 0 ≤ ∑ y : Fin q, ∑ z : Fin q,
          L i y z * idBadWeight a i y z := by
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z)
      have hnz : 0 ≤ ∑ x : Fin q, ∑ y : Fin q,
          L x y i * idBadWeight a x y i := by
        apply Finset.sum_nonneg
        intro x _
        apply Finset.sum_nonneg
        intro y _
        exact mul_nonneg (hL.1 x y i) (idBadWeight_nonneg a x y i)
      linarith
  calc
    massD L a - massB L a
        = ∑ i : Fin q, ((if i = a then (0 : ℝ) else L a a i)
            - (if i = a then (0 : ℝ) else L i a a)) := by
          unfold massB massD
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin q, if i = a then 0 else
          ∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z :=
          Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ ∑ i : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L i y z * idBadWeight a i y z := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a
          · rw [if_pos hi]
            apply Finset.sum_nonneg
            intro y _
            apply Finset.sum_nonneg
            intro z _
            exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z)
          · simp [hi]
    _ = identityBadMass L a := rfl
    _ ≤ ε := hbad
lemma identity_massB_bounds_const {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε) :
    1 / 2 - 2 * ε ≤ massB L a ∧ massB L a ≤ 1 / 2 + 2 * ε := by
  have hbc := identity_massB_sub_massC_le_const hL hε hmiss hC
  have hcb := identity_massC_sub_massB_le_const hL hε hmiss hC
  have hbd := identity_massB_sub_massD_le_const hL hε hmiss hC
  have hdb := identity_massD_sub_massB_le_const hL hε hmiss hC
  have hcd := identity_row_a_bounds hL hmiss hC
  have hcd' : 1 - ε ≤ massC L a + massD L a ∧ massC L a + massD L a ≤ 1 := by
    simpa [massC, massD] using hcd
  constructor <;> nlinarith [hcd']
lemma identity_lambda_half_close_const {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hεsmall : 2 * ε ≤ 1 / 4) :
    |L i a a - identityLambda L a i / 2| ≤ 2 * ε := by
  let δ : ℝ := 2 * ε
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hB := identity_massB_bounds_const hL hε hmiss hC
  have hB0 : 0 ≤ L i a a := hL.1 i a a
  have hBS : L i a a ≤ massB L a := by
    unfold massB
    have hterm : (if i = a then (0 : ℝ) else L i a a) = L i a a := by simp [hi]
    rw [← hterm]
    exact Finset.single_le_sum
      (f := fun j : Fin q => if j = a then (0 : ℝ) else L j a a)
      (by
        intro j _
        by_cases hj : j = a <;> simp [hj, hL.1])
      (Finset.mem_univ i)
  have hdiv := abs_div_two_sub_le (B := L i a a) (S := massB L a) (δ := δ)
    hB0 hBS (by simpa [δ] using hB.1) (by simpa [δ] using hB.2) hδ0 (by simpa [δ] using hεsmall)
  have hSpos : 0 < massB L a := by
    have : (0 : ℝ) ≤ δ := hδ0
    linarith [hB.1, hεsmall]
  have hEq : identityLambda L a i / 2 - L i a a
      = L i a a / (2 * massB L a) - L i a a := by
    rw [identityLambda_apply_ne hi]
    field_simp [hSpos.ne']
  rw [abs_sub_comm (L i a a), hEq]
  exact hdiv
lemma identity_good_three_bounds_const {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hεsmall : 2 * ε ≤ 1 / 4) :
    |L i i i - (1 - identityLambda L a i / 2)| ≤ 3 * ε
      ∧ |L i a a - identityLambda L a i / 2| ≤ 2 * ε
      ∧ |L a i a - identityLambda L a i / 2| ≤ 4 * ε
      ∧ |L a a i - identityLambda L a i / 2| ≤ 4 * ε := by
  have hclose := identity_lambda_half_close_const hL hi hε hmiss hC hεsmall
  have hx := identity_row_x_bounds hL hi hmiss hC
  have hy := identity_row_y_bounds hL hi hmiss hC
  have hz := identity_row_z_bounds hL hi hmiss hC
  have hx_abs : |L i i i - (1 - L i a a)| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have hy_abs : |L i i i - (1 - L a i a)| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have hz_abs : |L i i i - (1 - L a a i)| ≤ ε := by
    rw [abs_le]
    constructor <;> linarith
  have hdiag : |L i i i - (1 - identityLambda L a i / 2)| ≤ 3 * ε := by
    calc
      |L i i i - (1 - identityLambda L a i / 2)|
          = |(L i i i - (1 - L i a a))
              + (-(L i a a - identityLambda L a i / 2))| := by
                congr 1
                ring
      _ ≤ |L i i i - (1 - L i a a)|
            + |L i a a - identityLambda L a i / 2| := by
                have htmp := abs_add_le
                  (L i i i - (1 - L i a a))
                  (-(L i a a - identityLambda L a i / 2))
                have hneg : |-(L i a a - identityLambda L a i / 2)|
                    = |L i a a - identityLambda L a i / 2| := abs_neg _
                rwa [hneg] at htmp
      _ ≤ ε + 2 * ε := add_le_add hx_abs hclose
      _ = 3 * ε := by ring
  constructor
  · exact hdiag
  constructor
  · exact hclose
  constructor
  · calc
      |L a i a - identityLambda L a i / 2|
          = |-(L i i i - (1 - identityLambda L a i / 2))
              + (L i i i + L a i a - 1)| := by
                congr 1
                ring
      _ ≤ |L i i i - (1 - identityLambda L a i / 2)|
            + |L i i i + L a i a - 1| :=
              by
                have htmp := abs_add_le
                  (-(L i i i - (1 - identityLambda L a i / 2)))
                  (L i i i + L a i a - 1)
                have hneg : |-(L i i i - (1 - identityLambda L a i / 2))|
                    = |L i i i - (1 - identityLambda L a i / 2)| := abs_neg _
                rwa [hneg] at htmp
      _ ≤ 3 * ε + ε := add_le_add hdiag (by
            have hEq : L i i i + L a i a - 1 = L i i i - (1 - L a i a) := by ring
            rw [hEq]
            exact hy_abs)
      _ = 4 * ε := by ring
  · calc
      |L a a i - identityLambda L a i / 2|
          = |-(L i i i - (1 - identityLambda L a i / 2))
              + (L i i i + L a a i - 1)| := by
                congr 1
                ring
      _ ≤ |L i i i - (1 - identityLambda L a i / 2)|
            + |L i i i + L a a i - 1| :=
              by
                have htmp := abs_add_le
                  (-(L i i i - (1 - identityLambda L a i / 2)))
                  (L i i i + L a a i - 1)
                have hneg : |-(L i i i - (1 - identityLambda L a i / 2))|
                    = |L i i i - (1 - identityLambda L a i / 2)| := abs_neg _
                rwa [hneg] at htmp
      _ ≤ 3 * ε + ε := add_le_add hdiag (by
            have hEq : L i i i + L a a i - 1 = L i i i - (1 - L a a i) := by ring
            rw [hEq]
            exact hz_abs)
      _ = 4 * ε := by ring
lemma identity_lambda_half_close_local {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a i : Fin q} (hi : i ≠ a) {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hεsmall : 2 * ε ≤ 1 / 4) :
    |L i a a - identityLambda L a i / 2| ≤ 8 * ε * L i a a := by
  let S : ℝ := massB L a
  let B : ℝ := L i a a
  have hS := identity_massB_bounds_const hL hε hmiss hC
  have hB0 : 0 ≤ B := hL.1 i a a
  have hSlo : 1 / 2 - 2 * ε ≤ S := by simpa [S] using hS.1
  have hShi : S ≤ 1 / 2 + 2 * ε := by simpa [S] using hS.2
  have hSpos : 0 < S := by linarith
  have hSden : (1 : ℝ) / 2 ≤ 2 * S := by linarith
  have hB_S : B ≤ S := by
    dsimp [B, S]
    unfold massB
    have hterm : (if i = a then (0 : ℝ) else L i a a) = L i a a := by simp [hi]
    rw [← hterm]
    exact Finset.single_le_sum
      (f := fun j : Fin q => if j = a then (0 : ℝ) else L j a a)
      (by
        intro j _
        by_cases hj : j = a <;> simp [hj, hL.1])
      (Finset.mem_univ i)
  have hnum : |1 - 2 * S| ≤ 4 * ε := by
    rw [abs_le]
    constructor <;> linarith
  have hSpos' : 0 < massB L a := by simpa [S] using hSpos
  have hEq : identityLambda L a i / 2 - B = B * (1 - 2 * S) / (2 * S) := by
    rw [identityLambda_apply_ne hi]
    dsimp [S, B]
    field_simp [hSpos'.ne']
  have hEq' : B - identityLambda L a i / 2 = -(B * (1 - 2 * S) / (2 * S)) := by
    linarith [hEq]
  rw [abs_sub_comm (L i a a), hEq]
  rw [abs_div, abs_mul, abs_of_nonneg hB0, abs_of_pos (by linarith : 0 < 2 * S)]
  have hup : B * |1 - 2 * S| ≤ B * (4 * ε) :=
    mul_le_mul_of_nonneg_left hnum hB0
  have hdiv := div_le_div_of_nonneg_right hup (by linarith : 0 ≤ 2 * S)
  calc
    B * |1 - 2 * S| / (2 * S) ≤ B * (4 * ε) / (2 * S) := hdiv
    _ ≤ B * (4 * ε) / (1 / 2) := by
          gcongr
    _ = 8 * ε * B := by ring
lemma sum_identity_lambda_half_close_local {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hεsmall : 2 * ε ≤ 1 / 4) :
    (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
      |L i a a - identityLambda L a i / 2|) ≤ 8 * ε := by
  classical
  have hS := identity_massB_bounds_const hL hε hmiss hC
  have hSle1 : massB L a ≤ 1 := by
    have := hS.2
    linarith
  have hpt : ∀ i ∈ (Finset.univ.erase a : Finset (Fin q)),
      |L i a a - identityLambda L a i / 2| ≤ 8 * ε * L i a a := by
    intro i hi
    have hia : i ≠ a := (Finset.mem_erase.mp hi).1
    exact identity_lambda_half_close_local hL hia hε hmiss hC hεsmall
  have hsumB : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), L i a a)
      = massB L a := by
    unfold massB
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin q))
      (fun j : Fin q => if j = a then (0 : ℝ) else L j a a) (Finset.mem_univ a)
    have hza : (if a = a then (0 : ℝ) else L a a a) = 0 := by simp
    have herase : (∑ i ∈ (Finset.univ.erase a), L i a a)
        = ∑ i ∈ (Finset.univ.erase a), (if i = a then (0 : ℝ) else L i a a) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      simp [hia]
    rw [herase]
    linarith
  calc
    (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
        |L i a a - identityLambda L a i / 2|)
        ≤ ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
            8 * ε * L i a a := Finset.sum_le_sum hpt
    _ = 8 * ε * (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), L i a a) := by
          rw [Finset.mul_sum]
    _ = 8 * ε * massB L a := by rw [hsumB]
    _ ≤ 8 * ε * 1 := by
          exact mul_le_mul_of_nonneg_left hSle1 (by positivity)
    _ = 8 * ε := by ring
lemma sum_identity_good_deviation_le_local {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hεsmall : 2 * ε ≤ 1 / 4) :
    (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
      (|L i i i - (1 - identityLambda L a i / 2)|
        + |L i a a - identityLambda L a i / 2|
        + |L a i a - identityLambda L a i / 2|
        + |L a a i - identityLambda L a i / 2|))
      ≤ 37 * ε := by
  classical
  let badx : Fin q → ℝ := fun i =>
    ∑ y : Fin q, ∑ z : Fin q, L i y z * idBadWeight a i y z
  let bady : Fin q → ℝ := fun i =>
    ∑ x : Fin q, ∑ z : Fin q, L x i z * idBadWeight a x i z
  let badz : Fin q → ℝ := fun i =>
    ∑ x : Fin q, ∑ y : Fin q, L x y i * idBadWeight a x y i
  have hbad := identityBadMass_le_of_charge_le hL hmiss hC
  have hS := identity_massB_bounds_const hL hε hmiss hC
  have hSle1 : massB L a ≤ 1 := by linarith [hS.2]
  have hterm : ∀ i ∈ (Finset.univ.erase a : Finset (Fin q)),
      (|L i i i - (1 - identityLambda L a i / 2)|
        + |L i a a - identityLambda L a i / 2|
        + |L a i a - identityLambda L a i / 2|
        + |L a a i - identityLambda L a i / 2|)
      ≤ 3 * badx i + bady i + badz i + 32 * ε * L i a a := by
    intro i hi
    have hia : i ≠ a := (Finset.mem_erase.mp hi).1
    let B : ℝ := L i a a
    let d : ℝ := L i i i - (1 - identityLambda L a i / 2)
    have hx := identity_row_x_decomp hL hia
    have hy := identity_row_y_decomp hL hia
    have hz := identity_row_z_decomp hL hia
    have hclose := identity_lambda_half_close_local hL hia hε hmiss hC hεsmall
    have hclose' : |B - identityLambda L a i / 2| ≤ 8 * ε * B := by
      simpa [B] using hclose
    have hdx : |d| ≤ badx i + 8 * ε * B := by
      have hdxeq : d = -(B - identityLambda L a i / 2) - badx i := by
        dsimp [d, B]
        dsimp [badx]
        linarith
      rw [hdxeq]
      calc
        |-(B - identityLambda L a i / 2) - badx i|
            = |(-(B - identityLambda L a i / 2)) + (-badx i)| := by ring_nf
        _ ≤ |B - identityLambda L a i / 2| + |badx i| := by
              have htmp := abs_add_le (-(B - identityLambda L a i / 2)) (-badx i)
              rw [abs_neg, abs_neg] at htmp
              exact htmp
        _ ≤ 8 * ε * B + badx i := by
              have hbx0 : 0 ≤ badx i := by
                dsimp [badx]
                apply Finset.sum_nonneg
                intro y _
                apply Finset.sum_nonneg
                intro z _
                exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z)
              rw [abs_of_nonneg hbx0]
              exact add_le_add hclose' le_rfl
        _ = badx i + 8 * ε * B := by ring
    have hdy : |L a i a - identityLambda L a i / 2| ≤ |d| + bady i := by
      have hdeq : L a i a - identityLambda L a i / 2 = -d - bady i := by
        dsimp [d]
        dsimp [bady]
        linarith
      rw [hdeq]
      calc
        |-d - bady i| = |(-d) + (-bady i)| := by ring_nf
        _ ≤ |d| + |bady i| := by
              have htmp := abs_add_le (-d) (-bady i)
              rw [abs_neg, abs_neg] at htmp
              exact htmp
        _ = |d| + bady i := by
              have hby0 : 0 ≤ bady i := by
                dsimp [bady]
                apply Finset.sum_nonneg
                intro x _
                apply Finset.sum_nonneg
                intro z _
                exact mul_nonneg (hL.1 x i z) (idBadWeight_nonneg a x i z)
              rw [abs_of_nonneg hby0]
    have hdz : |L a a i - identityLambda L a i / 2| ≤ |d| + badz i := by
      have hdeq : L a a i - identityLambda L a i / 2 = -d - badz i := by
        dsimp [d]
        dsimp [badz]
        linarith
      rw [hdeq]
      calc
        |-d - badz i| = |(-d) + (-badz i)| := by ring_nf
        _ ≤ |d| + |badz i| := by
              have htmp := abs_add_le (-d) (-badz i)
              rw [abs_neg, abs_neg] at htmp
              exact htmp
        _ = |d| + badz i := by
              have hbz0 : 0 ≤ badz i := by
                dsimp [badz]
                apply Finset.sum_nonneg
                intro x _
                apply Finset.sum_nonneg
                intro y _
                exact mul_nonneg (hL.1 x y i) (idBadWeight_nonneg a x y i)
              rw [abs_of_nonneg hbz0]
    nlinarith [hdx, hdy, hdz, hclose']
  have hX : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), badx i)
      ≤ identityBadMass L a := by
    unfold badx identityBadMass
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by
        intro i _ _
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        exact mul_nonneg (hL.1 i y z) (idBadWeight_nonneg a i y z))
  have hY : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), bady i)
      ≤ identityBadMass L a := by
    calc
      (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), bady i)
          ≤ ∑ i : Fin q, bady i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro i _ _
            dsimp [bady]
            apply Finset.sum_nonneg
            intro x _
            apply Finset.sum_nonneg
            intro z _
            exact mul_nonneg (hL.1 x i z) (idBadWeight_nonneg a x i z)
      _ = identityBadMass L a := identity_badSliceY_sum_eq a
  have hZ : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), badz i)
      ≤ identityBadMass L a := by
    calc
      (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), badz i)
          ≤ ∑ i : Fin q, badz i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro i _ _
            dsimp [badz]
            apply Finset.sum_nonneg
            intro x _
            apply Finset.sum_nonneg
            intro y _
            exact mul_nonneg (hL.1 x y i) (idBadWeight_nonneg a x y i)
      _ = identityBadMass L a := identity_badSliceZ_sum_eq a
  have hBsum : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), L i a a)
      = massB L a := by
    unfold massB
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin q))
      (fun j : Fin q => if j = a then (0 : ℝ) else L j a a) (Finset.mem_univ a)
    have hza : (if a = a then (0 : ℝ) else L a a a) = 0 := by simp
    have herase : (∑ i ∈ (Finset.univ.erase a), L i a a)
        = ∑ i ∈ (Finset.univ.erase a), (if i = a then (0 : ℝ) else L i a a) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := (Finset.mem_erase.mp hi).1
      simp [hia]
    rw [herase]
    linarith
  calc
    (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
      (|L i i i - (1 - identityLambda L a i / 2)|
        + |L i a a - identityLambda L a i / 2|
        + |L a i a - identityLambda L a i / 2|
        + |L a a i - identityLambda L a i / 2|))
        ≤ ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
            (3 * badx i + bady i + badz i + 32 * ε * L i a a) :=
          Finset.sum_le_sum hterm
    _ = 3 * (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), badx i)
          + (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), bady i)
          + (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), badz i)
          + 32 * ε * (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), L i a a) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 3 * identityBadMass L a + identityBadMass L a + identityBadMass L a
          + 32 * ε * massB L a := by
          rw [hBsum]
          gcongr <;> assumption
    _ ≤ 3 * ε + ε + ε + 32 * ε * 1 := by
          gcongr <;> assumption
    _ = 37 * ε := by ring
lemma identityMixture_iii {q : ℕ} {a i : Fin q} (hi : i ≠ a) (lam : Fin q → ℝ) :
    identityMixture a lam i i i = 1 - lam i / 2 := by
  simp [identityMixture, violation, zeroCount, hi]

lemma identityMixture_iaa {q : ℕ} {a i : Fin q} (hi : i ≠ a) (lam : Fin q → ℝ) :
    identityMixture a lam i a a = lam i / 2 := by
  simp [identityMixture, violation, zeroCount, hi, hi.symm]

lemma identityMixture_aia {q : ℕ} {a i : Fin q} (hi : i ≠ a) (lam : Fin q → ℝ) :
    identityMixture a lam a i a = lam i / 2 := by
  simp [identityMixture, violation, zeroCount, hi, hi.symm]

lemma identityMixture_aai {q : ℕ} {a i : Fin q} (hi : i ≠ a) (lam : Fin q → ℝ) :
    identityMixture a lam a a i = lam i / 2 := by
  simp [identityMixture, violation, zeroCount, hi, hi.symm]

lemma sum_sum_indicator_diag {q : ℕ} (x : Fin q) (C : ℝ) :
    (∑ y : Fin q, ∑ z : Fin q, (if y = x ∧ z = x then C else 0)) = C := by
  calc
    (∑ y : Fin q, ∑ z : Fin q, (if y = x ∧ z = x then C else 0))
        = ∑ y : Fin q, (if y = x then C else 0) := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : y = x
          · subst y; simp
          · simp [hy]
    _ = C := by simp

lemma identity_good_sum_eq_four {q : ℕ} {L : Fin q → Fin q → Fin q → ℝ} {a : Fin q} :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
      then |L x y z - identityMixture a (identityLambda L a) x y z| else 0)
      = ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
        (|L i i i - (1 - identityLambda L a i / 2)|
          + |L i a a - identityLambda L a i / 2|
          + |L a i a - identityLambda L a i / 2|
          + |L a a i - identityLambda L a i / 2|) := by
  classical
  let A : Fin q → Fin q → Fin q → ℝ := fun x y z =>
    if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
    then |L x y z - identityMixture a (identityLambda L a) x y z| else 0
  have hgoodrow : ∀ (x y z : Fin q), x ≠ a →
      ((violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z)
        ↔ ((y = x ∧ z = x) ∨ (y = a ∧ z = a))) := by
    intro x y z hx
    have hnot : ¬ (x = a ∧ y = a ∧ z = a) := by
      rintro ⟨h, _, _⟩
      exact hx h
    rw [violation_id_eq_zeroCount_iff a x y z hnot]
    constructor
    · rintro (⟨hy, hz⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨hy, hz, _⟩)
      · subst y; exact Or.inl ⟨rfl, hz.symm⟩
      · exact (hx h1).elim
      · exact (hx h1).elim
      · exact Or.inr ⟨hy, hz⟩
    · rintro (⟨hy, hz⟩ | ⟨hy, hz⟩)
      · subst y; exact Or.inl ⟨rfl, hz.symm⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hy, hz, hx⟩))
  have hrow : ∀ x ∈ (Finset.univ.erase a : Finset (Fin q)),
      (∑ y : Fin q, ∑ z : Fin q, A x y z) = A x x x + A x a a := by
    intro x hx
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    have hax : a ≠ x := fun h => hxa h.symm
    have hA : ∀ y z : Fin q, A x y z
        = (if y = x ∧ z = x then A x x x else 0)
          + (if y = a ∧ z = a then A x a a else 0) := by
      intro y z
      dsimp [A]
      by_cases hg : violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
      · have hcl := (hgoodrow x y z hxa).mp hg
        rcases hcl with ⟨hyx, hzx⟩ | ⟨hya, hza⟩
        · subst y; subst z; simp [hg, hxa, hax]
        · subst y; subst z; simp [hg, hxa, hax]
      · have hncl : ¬ ((y = x ∧ z = x) ∨ (y = a ∧ z = a)) :=
          fun h => hg ((hgoodrow x y z hxa).mpr h)
        have h1 : ¬ (y = x ∧ z = x) := fun h => hncl (Or.inl h)
        have h2 : ¬ (y = a ∧ z = a) := fun h => hncl (Or.inr h)
        simp [hg, h1, h2]
    calc
      (∑ y : Fin q, ∑ z : Fin q, A x y z)
          = ∑ y : Fin q, ∑ z : Fin q,
              ((if y = x ∧ z = x then A x x x else 0)
                + (if y = a ∧ z = a then A x a a else 0)) := by
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro z _
              exact hA y z
      _ = (∑ y : Fin q, ∑ z : Fin q, if y = x ∧ z = x then A x x x else 0)
            + (∑ y : Fin q, ∑ z : Fin q, if y = a ∧ z = a then A x a a else 0) := by
              simp_rw [Finset.sum_add_distrib]
      _ = A x x x + A x a a := by
              rw [sum_sum_indicator_diag x (A x x x),
                sum_sum_indicator_diag a (A x a a)]
  have hgooda : ∀ y z : Fin q,
      (violation (Equiv.refl (Fin q)) a y z = zeroCount a a y z)
        ↔ ((y = a ∧ z ≠ a) ∨ (z = a ∧ y ≠ a)) := by
    intro y z
    by_cases hy : y = a
    · subst y
      by_cases hz : z = a
      · subst z; simp [violation, zeroCount]
      · have haz : a ≠ z := fun h => hz h.symm
        simp [violation, zeroCount, hz, haz]
    · by_cases hz : z = a
      · subst z
        have hay : a ≠ y := fun h => hy h.symm
        simp [violation, zeroCount, hy, hay]
      · have hnot : ¬ (a = a ∧ y = a ∧ z = a) := by
          rintro ⟨_, h, _⟩; exact hy h
        have hbad : violation (Equiv.refl (Fin q)) a y z ≠ zeroCount a a y z := by
          intro heq
          have hc := (violation_id_eq_zeroCount_iff a a y z hnot).mp heq
          simp [hy, hz] at hc
          exact hy hc.1.symm
        simp [hbad, hy, hz]
  have hrowa : (∑ y : Fin q, ∑ z : Fin q, A a y z)
      = (∑ z ∈ (Finset.univ.erase a : Finset (Fin q)), A a a z)
        + (∑ y ∈ (Finset.univ.erase a : Finset (Fin q)), A a y a) := by
    have hA : ∀ y z : Fin q, A a y z
        = (if y = a ∧ z ≠ a then A a a z else 0)
          + (if z = a ∧ y ≠ a then A a y a else 0) := by
      intro y z
      dsimp [A]
      by_cases hg : violation (Equiv.refl (Fin q)) a y z = zeroCount a a y z
      · have hcl := (hgooda y z).mp hg
        rcases hcl with ⟨hy_eq, hz_ne⟩ | ⟨hz_eq, hy_ne⟩
        · subst y
          simp [hg, hz_ne]
        · subst z
          have hne : ¬ (a = a ∧ a ≠ a) := by simp
          simp [hg, hy_ne, hne]
      · have hncl : ¬ ((y = a ∧ z ≠ a) ∨ (z = a ∧ y ≠ a)) :=
          fun h => hg ((hgooda y z).mpr h)
        have h1 : ¬ (y = a ∧ z ≠ a) := fun h => hncl (Or.inl h)
        have h2 : ¬ (z = a ∧ y ≠ a) := fun h => hncl (Or.inr h)
        simp [hg, h1, h2]
    have hzsum : (∑ y : Fin q, ∑ z : Fin q, if y = a ∧ z ≠ a then A a a z else 0)
        = ∑ z ∈ (Finset.univ.erase a : Finset (Fin q)), A a a z := by
      rw [Finset.sum_comm]
      calc
        (∑ z : Fin q, ∑ y : Fin q, if y = a ∧ z ≠ a then A a a z else 0)
            = ∑ z : Fin q, if z ≠ a then A a a z else 0 := by
              apply Finset.sum_congr rfl; intro z _
              by_cases hz : z ≠ a <;> simp [hz]
        _ = ∑ z ∈ (Finset.univ.erase a : Finset (Fin q)), A a a z := by
              rw [← Finset.sum_filter]
              congr 1
              ext z; simp
    have hysum : (∑ y : Fin q, ∑ z : Fin q, if z = a ∧ y ≠ a then A a y a else 0)
        = ∑ y ∈ (Finset.univ.erase a : Finset (Fin q)), A a y a := by
      calc
        (∑ y : Fin q, ∑ z : Fin q, if z = a ∧ y ≠ a then A a y a else 0)
            = ∑ y : Fin q, if y ≠ a then A a y a else 0 := by
              apply Finset.sum_congr rfl; intro y _
              by_cases hy : y ≠ a <;> simp [hy]
        _ = ∑ y ∈ (Finset.univ.erase a : Finset (Fin q)), A a y a := by
              rw [← Finset.sum_filter]
              congr 1
              ext y; simp
    calc
      (∑ y : Fin q, ∑ z : Fin q, A a y z)
          = ∑ y : Fin q, ∑ z : Fin q,
              ((if y = a ∧ z ≠ a then A a a z else 0)
                + (if z = a ∧ y ≠ a then A a y a else 0)) := by
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro z _
              exact hA y z
      _ = (∑ y : Fin q, ∑ z : Fin q, if y = a ∧ z ≠ a then A a a z else 0)
            + (∑ y : Fin q, ∑ z : Fin q, if z = a ∧ y ≠ a then A a y a else 0) := by
              simp_rw [Finset.sum_add_distrib]
      _ = _ := by rw [hzsum, hysum]
  have hsplit : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, A x y z)
      = (∑ x ∈ (Finset.univ.erase a : Finset (Fin q)), ∑ y : Fin q, ∑ z : Fin q, A x y z)
        + (∑ y : Fin q, ∑ z : Fin q, A a y z) := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin q))
      (fun x => ∑ y : Fin q, ∑ z : Fin q, A x y z) (Finset.mem_univ a)]
  rw [hsplit]
  have herase : (∑ x ∈ (Finset.univ.erase a : Finset (Fin q)), ∑ y : Fin q, ∑ z : Fin q, A x y z)
      = ∑ x ∈ (Finset.univ.erase a : Finset (Fin q)), (A x x x + A x a a) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hrow x hx
  rw [herase, hrowa]
  let Tiii : Fin q → ℝ := fun i => |L i i i - (1 - identityLambda L a i / 2)|
  let Tiaa : Fin q → ℝ := fun i => |L i a a - identityLambda L a i / 2|
  let Taia : Fin q → ℝ := fun i => |L a i a - identityLambda L a i / 2|
  let Taai : Fin q → ℝ := fun i => |L a a i - identityLambda L a i / 2|
  have hAfam : ∀ i ∈ (Finset.univ.erase a : Finset (Fin q)),
      A i i i = Tiii i ∧ A i a a = Tiaa i ∧ A a i a = Taia i ∧ A a a i = Taai i := by
    intro i hi
    have hia : i ≠ a := (Finset.mem_erase.mp hi).1
    have hia_symm : a ≠ i := fun h => hia h.symm
    constructor
    · dsimp [A, Tiii]
      have hg := (hgoodrow i i i hia).mpr (Or.inl ⟨rfl, rfl⟩)
      rw [if_pos hg, identityMixture_iii hia]
    constructor
    · dsimp [A, Tiaa]
      have hg := (hgoodrow i a a hia).mpr (Or.inr ⟨rfl, rfl⟩)
      rw [if_pos hg, identityMixture_iaa hia]
    constructor
    · dsimp [A, Taia]
      have hg := (hgooda i a).mpr (Or.inr ⟨rfl, hia⟩)
      rw [if_pos hg, identityMixture_aia hia]
    · dsimp [A, Taai]
      have hg := (hgooda a i).mpr (Or.inl ⟨rfl, hia⟩)
      rw [if_pos hg, identityMixture_aai hia]
  have hTiii : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), A i i i)
      = ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), Tiii i := by
        apply Finset.sum_congr rfl; intro i hi; exact (hAfam i hi).1
  have hTiaa : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), A i a a)
      = ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), Tiaa i := by
        apply Finset.sum_congr rfl; intro i hi; exact (hAfam i hi).2.1
  have hTaia : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), A a i a)
      = ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), Taia i := by
        apply Finset.sum_congr rfl; intro i hi; exact (hAfam i hi).2.2.1
  have hTaai : (∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), A a a i)
      = ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)), Taai i := by
        apply Finset.sum_congr rfl; intro i hi; exact (hAfam i hi).2.2.2
  simp_rw [Finset.sum_add_distrib]
  rw [hTiii, hTiaa, hTaia, hTaai]
  rw [← hTiii, ← hTiaa, ← hTaia, ← hTaai]
  ring

lemma identity_l1_dist_le_const {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a : Fin q} {ε : ℝ} (hε : 0 ≤ ε)
    (hmiss : L a a a = 0) (hC : charge L (Equiv.refl (Fin q)) ≤ 3 + ε)
    (hεsmall : 2 * ε ≤ 1 / 4) :
    l1Dist L (identityMixture a (identityLambda L a)) ≤ 38 * ε := by
  classical
  let M : Fin q → Fin q → Fin q → ℝ := fun x y z =>
    identityMixture a (identityLambda L a) x y z
  let good : Fin q → Fin q → Fin q → Prop := fun x y z =>
    violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
  have hpoint : ∀ x y z : Fin q,
      |L x y z - M x y z|
        = (if good x y z then |L x y z - M x y z| else 0)
          + L x y z * idBadWeight a x y z := by
    intro x y z
    by_cases hg : good x y z
    · dsimp [good] at hg
      dsimp [good]
      simp [M, identityMixture, hg, idBadWeight]
    · dsimp [good] at hg
      dsimp [good]
      have hM0 : M x y z = 0 := by
        dsimp [M, identityMixture]
        rw [if_neg hg]
      have hL0 : 0 ≤ L x y z := hL.1 x y z
      simp [hg, idBadWeight, hM0, abs_of_nonneg hL0]
  have hsum : l1Dist L (identityMixture a (identityLambda L a))
      = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          if good x y z then |L x y z - M x y z| else 0)
        + identityBadMass L a := by
    dsimp [l1Dist]
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, |L x y z - M x y z|)
          = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              ((if good x y z then |L x y z - M x y z| else 0)
                + L x y z * idBadWeight a x y z) := by
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro z _
              exact hpoint x y z
      _ = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            if good x y z then |L x y z - M x y z| else 0)
            + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
                L x y z * idBadWeight a x y z) := by
              simp_rw [Finset.sum_add_distrib]
      _ = _ := rfl
  have hgood := identity_good_sum_eq_four (L := L) (a := a)
  -- rewrite good sum via M back to identityMixture
  have hgood' : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        if violation (Equiv.refl (Fin q)) x y z = zeroCount a x y z
        then |L x y z - identityMixture a (identityLambda L a) x y z| else 0)
      = ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
          (|L i i i - (1 - identityLambda L a i / 2)|
            + |L i a a - identityLambda L a i / 2|
            + |L a i a - identityLambda L a i / 2|
            + |L a a i - identityLambda L a i / 2|) := hgood
  have hdev := sum_identity_good_deviation_le_local hL hε hmiss hC hεsmall
  have hb := identityBadMass_le_of_charge_le hL hmiss hC
  rw [hsum]
  have hgoodM : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        if good x y z then |L x y z - M x y z| else 0)
      = ∑ i ∈ (Finset.univ.erase a : Finset (Fin q)),
          (|L i i i - (1 - identityLambda L a i / 2)|
            + |L i a a - identityLambda L a i / 2|
            + |L a i a - identityLambda L a i / 2|
            + |L a a i - identityLambda L a i / 2|) := by
    simpa [good, M] using hgood'
  rw [hgoodM]
  linarith
end UniformTuran
