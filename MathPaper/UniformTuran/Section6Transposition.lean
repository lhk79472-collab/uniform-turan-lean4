import MathPaper.UniformTuran.Section6ThreeCycle

/-!
# Near equality for a transposition

This file proves the quantitative transposition step in the near-equality
part of Lemma `lem:irreducible`: for small `ε`, an irreducible coupling with
transposition charge at most `3 + ε` must be supported on a parity cube,
and is close to a single half-block mixture.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {q : ℕ}

instance (a b x y z : Fin q) : Decidable (IsMixed a b x y z) := by
  unfold IsMixed inCube
  infer_instance

instance (a b x y z : Fin q) : Decidable (IsOutsideNonconstant a b x y z) := by
  unfold IsOutsideNonconstant inCube
  infer_instance

instance (T : Finset Cube3) : Decidable (IsParity T) := by
  unfold IsParity
  infer_instance

lemma false_of_face_of_charge_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) (hface : IsFace T)
    {ε : ℝ} (hε : ε < 1 / 3) (hC : charge L (Equiv.swap a b) ≤ 3 + ε) : False := by
  rcases isFace_exists_absent_coord T hface with ⟨i, val, habs⟩
  have h1 : 1 ≤ mixedMass L a b := by
    fin_cases i
    · exact one_le_mixedMass_of_absent_first L hL hab hsub habs
    · exact one_le_mixedMass_of_absent_second L hL hab hsub habs
    · exact one_le_mixedMass_of_absent_third L hL hab hsub habs
  have hEq := three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six hL hab
  have hU := cubeCoordMultiplicity_le_two_mul_mixedMass L hL.1 a b
  have hQ := charge_swap_ge_cube_terms hL hab
  have hs' := outsideNonconstantMass_nonneg L hL.1 a b
  nlinarith

lemma transposition_fixed_diagonal_pos_near {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    {ε : ℝ} (hε : ε < 1 / 3)
    (hC : charge L (Equiv.swap a b) ≤ 3 + ε)
    {c : Fin q} (hc : ¬ inCube a b c) : 0 < L c c c := by
  classical
  by_contra hpos
  have hzero : L c c c = 0 := le_antisymm (le_of_not_gt hpos) (hL.1 c c c)
  have hpoint : ∀ y z : Fin q,
      L c y z ≤ L c y z * ((if ((inCube a b c ∨ inCube a b y ∨ inCube a b z)
          ∧ ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z))
        then (1 : ℝ) else 0)
        + (if (¬ inCube a b c ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (c = y ∧ y = z)) then (1 : ℝ) else 0)) := by
    intro y z
    by_cases hL0 : L c y z = 0
    · simp [hL0]
    · have hposL : 0 < L c y z := lt_of_le_of_ne (hL.1 c y z) (Ne.symm hL0)
      by_cases hsome : inCube a b c ∨ inCube a b y ∨ inCube a b z
      · have hmix : (inCube a b c ∨ inCube a b y ∨ inCube a b z)
            ∧ ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z) := by
          refine ⟨hsome, ?_⟩
          rintro ⟨hcc, _, _⟩
          exact hc hcc
        have hnotout : ¬ (¬ inCube a b c ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (c = y ∧ y = z)) := by
          intro hout
          rcases hsome with hcc | hyy | hzz
          · exact hout.1 hcc
          · exact hout.2.1 hyy
          · exact hout.2.2.1 hzz
        rw [if_pos hmix, if_neg hnotout]
        nlinarith [hL.1 c y z]
      · have hny : ¬ inCube a b y := fun h => hsome (Or.inr (Or.inl h))
        have hnz : ¬ inCube a b z := fun h => hsome (Or.inr (Or.inr h))
        have hnc : ¬ (c = y ∧ y = z) := by
          rintro ⟨hy, hz⟩
          have hzc : z = c := hz.symm.trans hy.symm
          have hzy : y = c := hy.symm
          have hle : 0 ≤ L c y z := le_of_lt hposL
          have heq : L c y z = 0 := by
            rw [hzy, hzc, hzero]
          exact (ne_of_gt hposL) heq
        have hout : ¬ inCube a b c ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (c = y ∧ y = z) := ⟨hc, hny, hnz, hnc⟩
        simp [hout]
  have hlow : (∑ y : Fin q, ∑ z : Fin q, L c y z)
      ≤ (∑ y : Fin q, ∑ z : Fin q,
          L c y z * (if ((inCube a b c ∨ inCube a b y ∨ inCube a b z)
            ∧ ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z))
            then (1 : ℝ) else 0))
        + (∑ y : Fin q, ∑ z : Fin q,
          L c y z * (if (¬ inCube a b c ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (c = y ∧ y = z)) then (1 : ℝ) else 0)) := by
    calc
      (∑ y : Fin q, ∑ z : Fin q, L c y z)
          ≤ ∑ y : Fin q, ∑ z : Fin q,
              (L c y z * (if ((inCube a b c ∨ inCube a b y ∨ inCube a b z)
                ∧ ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z))
                then (1 : ℝ) else 0)
              + L c y z * (if (¬ inCube a b c ∧ ¬ inCube a b y ∧ ¬ inCube a b z
                  ∧ ¬ (c = y ∧ y = z)) then (1 : ℝ) else 0)) := by
                apply Finset.sum_le_sum
                intro y _
                apply Finset.sum_le_sum
                intro z _
                simpa [mul_add] using hpoint y z
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hrow : (∑ y : Fin q, ∑ z : Fin q, L c y z) = 1 := hL.2.1 c
  have hmixrow_le : (∑ y : Fin q, ∑ z : Fin q,
      L c y z * (if ((inCube a b c ∨ inCube a b y ∨ inCube a b z)
        ∧ ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z))
        then (1 : ℝ) else 0)) ≤ mixedMass L a b := by
    unfold mixedMass
    exact Finset.single_le_sum
      (f := fun x : Fin q => ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
          ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
          then (1 : ℝ) else 0))
      (by
        intro x _
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        split_ifs <;> simp [hL.1 x y z])
      (Finset.mem_univ c)
  have houtrow_le : (∑ y : Fin q, ∑ z : Fin q,
      L c y z * (if (¬ inCube a b c ∧ ¬ inCube a b y ∧ ¬ inCube a b z
        ∧ ¬ (c = y ∧ y = z)) then (1 : ℝ) else 0))
      ≤ outsideNonconstantMass L a b := by
    unfold outsideNonconstantMass
    exact Finset.single_le_sum
      (f := fun x : Fin q => ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
          ∧ ¬ (x = y ∧ y = z)) then (1 : ℝ) else 0))
      (by
        intro x _
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        split_ifs <;> simp [hL.1 x y z])
      (Finset.mem_univ c)
  have hss : 1 ≤ mixedMass L a b + outsideNonconstantMass L a b := by
    linarith
  have hEq := three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six hL hab
  have hU := cubeCoordMultiplicity_le_two_mul_mixedMass L hL.1 a b
  have hQ := charge_swap_ge_cube_terms hL hab
  have hs := mixedMass_nonneg L hL.1 a b
  have hs' := outsideNonconstantMass_nonneg L hL.1 a b
  nlinarith

lemma cubeSupport_no_antipode_of_charge_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (hI : Irreducible L) {a b : Fin q} (hab : a ≠ b)
    {ε : ℝ} (hε : ε < 1 / 3)
    (hC : charge L (Equiv.swap a b) ≤ 3 + ε) :
    ∀ v ∈ cubeSupport L a b, antipode v ∉ cubeSupport L a b := by
  intro v hv hva
  have hdiag : ∀ c : Fin q, ¬ inCube a b c → 0 < L c c c :=
    fun c hc => transposition_fixed_diagonal_pos_near hL hab hε hC hc
  have hp : 0 < L (cubePoint a b v).1 (cubePoint a b v).2.1 (cubePoint a b v).2.2 :=
    mem_cubeSupport.mp hv
  have hq : 0 < L (cubePoint a b (antipode v)).1 (cubePoint a b (antipode v)).2.1
      (cubePoint a b (antipode v)).2.2 :=
    mem_cubeSupport.mp hva
  rw [cubePoint_antipode] at hq
  have hPcube : inCube a b (cubePoint a b v).1
      ∧ inCube a b (cubePoint a b v).2.1
      ∧ inCube a b (cubePoint a b v).2.2 :=
    ⟨bitLabel_inCube a b _, bitLabel_inCube a b _, bitLabel_inCube a b _⟩
  exact hI (hasMatching_of_antipodal_cube_pair hL hPcube rfl rfl rfl hp hq hdiag)

lemma cubeSupport_classification_of_charge_le
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    (hI : Irreducible L) {ε : ℝ} (hε : ε < 1 / 3)
    (hC : charge L (Equiv.swap a b) ≤ 3 + ε) :
    ∃ T : Finset Cube3, cubeSupport L a b ⊆ T
      ∧ (IsFace T ∨ IsStar T ∨ IsParity T) := by
  have hno : ∀ v ∈ cubeSupport L a b, antipode v ∉ cubeSupport L a b :=
    cubeSupport_no_antipode_of_charge_le hL hI hab hε hC
  rcases exists_transversal_superset hno with ⟨T, hsub, hT⟩
  exact ⟨T, hsub, transversal_classification T hT⟩

lemma starAt_iff_eq_or_hdist (c w : Cube3) :
    StarAt c w ↔ w = c ∨ hdist c w = 1 := by
  constructor
  · intro h
    by_cases hwc : w = c
    · exact Or.inl hwc
    · exact Or.inr (hdist_eq_one_of_starAt_ne h hwc)
  · rintro (rfl | hd)
    · left
      rfl
    · right
      have hd' : hdist w c = 1 := by rwa [hdist_comm]
      exact (hdist_eq_one_iff w c).mp hd'

lemma star_neighbor_charge_three_exists :
    ∀ c : Cube3, bitCharge c = 1 →
      ∃ w : Cube3, ∃ j : Fin 3, hdist c w = 1 ∧ bitCharge w = 3 ∧
        ∀ u : Cube3, (u = c ∨ hdist c u = 1) →
          (coordBit j u = coordBit j w ↔ u = w) := by
  rintro ⟨a, b, c⟩ hc
  fin_cases a <;> fin_cases b <;> fin_cases c
  · refine ⟨(0, 1, 0), 1, by simp [hdist], by simp [bitCharge, bitFlip], fun ⟨x, y, z⟩ => ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [hdist, coordBit]
  · refine ⟨(1, 0, 1), 0, by simp [hdist], by simp [bitCharge, bitFlip], fun ⟨x, y, z⟩ => ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [hdist, coordBit]
  · simp [bitCharge, bitFlip] at hc
  · refine ⟨(0, 1, 0), 2, by simp [hdist], by simp [bitCharge, bitFlip], fun ⟨x, y, z⟩ => ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [hdist, coordBit]
  · refine ⟨(1, 0, 1), 2, by simp [hdist], by simp [bitCharge, bitFlip], fun ⟨x, y, z⟩ => ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [hdist, coordBit]
  · simp [bitCharge, bitFlip] at hc
  · refine ⟨(0, 1, 0), 0, by simp [hdist], by simp [bitCharge, bitFlip], fun ⟨x, y, z⟩ => ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [hdist, coordBit]
  · refine ⟨(1, 0, 1), 1, by simp [hdist], by simp [bitCharge, bitFlip], fun ⟨x, y, z⟩ => ?_⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [hdist, coordBit]

lemma false_of_charge_three_star_of_charge_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) {c : Cube3} (hvc : bitCharge c = 3)
    (hc : ∀ w, w ∈ T ↔ StarAt c w)
    {ε : ℝ} (hε : ε < 1 / 3)
    (hC : charge L (Equiv.swap a b) ≤ 3 + ε) : False := by
  have hallow : ∀ w ∈ T, w = c ∨ hdist c w = 1 ∨ w = antipode c :=
    star_allowed_of_charge_three hc hvc
  have hQ := charge_swap_ge_three_add_mixed_add_two_outside_of_allowed
    hL hab hvc hsub hallow
  have hInc := charge_one_star_incidence_ge_three hL hab hsub hc
  have hEq := three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six hL hab
  have hU := cubeCoordMultiplicity_le_two_mul_mixedMass L hL.1 a b
  have hs' := outsideNonconstantMass_nonneg L hL.1 a b
  nlinarith

def tripleCoord (j : Fin 3) (x y z : Fin q) : Fin q :=
  if j = 0 then x else if j = 1 then y else z

lemma tripleCoord_cubePoint (a b : Fin q) (j : Fin 3) (u : Cube3) :
    tripleCoord j (cubePoint a b u).1 (cubePoint a b u).2.1 (cubePoint a b u).2.2
      = bitLabel a b (coordBit j u) := by
  fin_cases j <;> simp [tripleCoord, cubePoint, coordBit]

lemma inCube_or_of_tripleCoord_eq {a b x y z : Fin q} {j : Fin 3} {w : Cube3}
    (h : tripleCoord j x y z = bitLabel a b (coordBit j w)) :
    inCube a b x ∨ inCube a b y ∨ inCube a b z := by
  fin_cases j <;> simp [tripleCoord] at h ⊢
  · left
    rw [h]
    exact bitLabel_inCube a b _
  · right; left
    rw [h]
    exact bitLabel_inCube a b _
  · right; right
    rw [h]
    exact bitLabel_inCube a b _

lemma sum_coord_indicator_eq_one {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (j : Fin 3) (val : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0)) = 1 := by
  classical
  fin_cases j
  · simp only [tripleCoord, if_true, Fin.isValue]
    rw [Finset.sum_eq_single val]
    · simpa using hL.2.1 val
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro z _
      simp [hx]
    · intro h
      exact (h (Finset.mem_univ val)).elim
  · change (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if tripleCoord (1 : Fin 3) x y z = val then (1 : ℝ) else 0)) = 1
    have hcoord2 : ∀ x y z : Fin q, tripleCoord (1 : Fin 3) x y z = y := by
      intro x y z
      simp only [tripleCoord]
      norm_num
    simp_rw [hcoord2]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single val]
    · simpa using hL.2.2.1 val
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro z _
      simp [hy]
    · intro h
      exact (h (Finset.mem_univ val)).elim
  · change (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if tripleCoord (2 : Fin 3) x y z = val then (1 : ℝ) else 0)) = 1
    have hcoord2 : ∀ x y z : Fin q, tripleCoord (2 : Fin 3) x y z = z := by
      intro x y z
      simp only [tripleCoord]
      norm_num
    simp_rw [hcoord2]
    have hinner : ∀ x : Fin q,
        (∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if z = val then (1 : ℝ) else 0)) = ∑ y : Fin q, L x y val := by
      intro x
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single val]
      · simp
      · intro z _ hz
        simp [hz]
      · intro h
        exact (h (Finset.mem_univ val)).elim
    simp_rw [hinner]
    exact hL.2.2.2 val

lemma sum_single_triple {L : Fin q → Fin q → Fin q → ℝ} (x0 y0 z0 : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if x = x0 ∧ y = y0 ∧ z = z0 then (1 : ℝ) else 0))
      = L x0 y0 z0 := by
  classical
  rw [Finset.sum_eq_single x0]
  · rw [Finset.sum_eq_single y0]
    · rw [Finset.sum_eq_single z0]
      · simp
      · intro z _ hz
        simp [hz]
      · intro h
        exact (h (Finset.mem_univ z0)).elim
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro z _
      simp [hy]
    · intro h
      exact (h (Finset.mem_univ y0)).elim
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro z _
    simp [hx]
  · intro h
    exact (h (Finset.mem_univ x0)).elim

lemma coordinate_mass_lower_of_star_charge_one {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) {c w : Cube3} (hvc : bitCharge c = 1)
    (hwc : bitCharge w = 3) (hdw : hdist c w = 1)
    (hc : ∀ u, u ∈ T ↔ StarAt c u) {j : Fin 3}
    (huniq : ∀ u : Cube3, (u = c ∨ hdist c u = 1) →
      (coordBit j u = coordBit j w ↔ u = w)) :
    1 ≤ mixedMass L a b
      + L (cubePoint a b w).1 (cubePoint a b w).2.1 (cubePoint a b w).2.2 := by
  classical
  let val : Fin q := bitLabel a b (coordBit j w)
  have hmem : ∀ u, u ∈ T ↔ u = c ∨ hdist c u = 1 :=
    fun u => (hc u).trans (starAt_iff_eq_or_hdist c u)
  have hcoord : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0)) = 1 :=
    sum_coord_indicator_eq_one hL j val
  have hpointwise : ∀ x y z : Fin q,
      L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0)
        ≤ L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
          + L x y z * (if x = (cubePoint a b w).1
              ∧ y = (cubePoint a b w).2.1
              ∧ z = (cubePoint a b w).2.2 then (1 : ℝ) else 0) := by
    intro x y z
    by_cases hL0 : L x y z = 0
    · simp [hL0]
    have hLpos : 0 < L x y z := lt_of_le_of_ne (hL.1 x y z) (Ne.symm hL0)
    by_cases hP : tripleCoord j x y z = val
    · by_cases hmix : IsMixed a b x y z
      · simp [hmix, hP]
        have hnn : 0 ≤ (if x = (cubePoint a b w).1
            ∧ y = (cubePoint a b w).2.1
            ∧ z = (cubePoint a b w).2.2 then L x y z else 0) := by
          split_ifs <;> simp [hL.1 x y z]
        linarith
      · have hsome : inCube a b x ∨ inCube a b y ∨ inCube a b z :=
          inCube_or_of_tripleCoord_eq (a := a) (b := b) (j := j) (w := w) hP
        have hall : inCube a b x ∧ inCube a b y ∧ inCube a b z := by
          by_contra hn
          exact hmix ⟨hsome, hn⟩
        let u : Cube3 := (bitOfLabel a b x, bitOfLabel a b y, bitOfLabel a b z)
        have hxbit : bitLabel a b (bitOfLabel a b x) = x :=
          bitLabel_bitOfLabel hab hall.1
        have hybit : bitLabel a b (bitOfLabel a b y) = y :=
          bitLabel_bitOfLabel hab hall.2.1
        have hzbit : bitLabel a b (bitOfLabel a b z) = z :=
          bitLabel_bitOfLabel hab hall.2.2
        have hpoint : cubePoint a b u = (x, y, z) := by
          dsimp [u, cubePoint]
          rw [hxbit, hybit, hzbit]
        have hPsupp : u ∈ cubeSupport L a b := by
          rw [mem_cubeSupport, hpoint]
          exact hLpos
        have huT : u ∈ T := hsub hPsupp
        have huord : u = c ∨ hdist c u = 1 := (hmem u).mp huT
        have hP' : tripleCoord j (cubePoint a b u).1 (cubePoint a b u).2.1
            (cubePoint a b u).2.2 = val := by
          have hp : tripleCoord j x y z = bitLabel a b (coordBit j w) := by
            simpa [val] using hP
          simpa [u, cubePoint, hxbit, hybit, hzbit, val] using hp
        rw [tripleCoord_cubePoint] at hP'
        have hbit : coordBit j u = coordBit j w :=
          (bitLabel_eq_bitLabel_iff hab _ _).mp (by simpa [val] using hP')
        have huw : u = w := (huniq u huord).mp hbit
        have htuple : (x, y, z) = cubePoint a b w := by
          rw [← hpoint, huw]
        have hxw : x = (cubePoint a b w).1 := by
          have := congrArg (fun p : Fin q × Fin q × Fin q => p.1) htuple
          simpa using this
        have hyw : y = (cubePoint a b w).2.1 := by
          have := congrArg (fun p : Fin q × Fin q × Fin q => p.2.1) htuple
          simpa using this
        have hzw : z = (cubePoint a b w).2.2 := by
          have := congrArg (fun p : Fin q × Fin q × Fin q => p.2.2) htuple
          simpa using this
        rw [if_pos hP, if_neg hmix]
        simp [hxw, hyw, hzw]
    · rw [if_neg hP]
      have hnn1 : 0 ≤ L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0) := by
        split_ifs <;> simp [hL.1 x y z]
      have hnn2 : 0 ≤ L x y z * (if x = (cubePoint a b w).1
          ∧ y = (cubePoint a b w).2.1
          ∧ z = (cubePoint a b w).2.2 then (1 : ℝ) else 0) := by
        split_ifs <;> simp [hL.1 x y z]
      linarith
  have hsum_bound : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0))
      ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if x = (cubePoint a b w).1
              ∧ y = (cubePoint a b w).2.1
              ∧ z = (cubePoint a b w).2.2 then (1 : ℝ) else 0)) := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0))
          ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              (L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
                + L x y z * (if x = (cubePoint a b w).1
                    ∧ y = (cubePoint a b w).2.1
                    ∧ z = (cubePoint a b w).2.2 then (1 : ℝ) else 0)) := by
                apply Finset.sum_le_sum
                intro x _
                apply Finset.sum_le_sum
                intro y _
                apply Finset.sum_le_sum
                intro z _
                exact hpointwise x y z
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hmixsum : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0))
      = mixedMass L a b := by
    unfold mixedMass
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hm : IsMixed a b x y z <;> simp [hm, IsMixed]
  have hexact : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if x = (cubePoint a b w).1
          ∧ y = (cubePoint a b w).2.1
          ∧ z = (cubePoint a b w).2.2 then (1 : ℝ) else 0))
      = L (cubePoint a b w).1 (cubePoint a b w).2.1 (cubePoint a b w).2.2 :=
    sum_single_triple (L := L) (cubePoint a b w).1 (cubePoint a b w).2.1 (cubePoint a b w).2.2
  linarith

lemma charge_swap_ge_cube_terms_add_vertex {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {w : Cube3}
    (hwc : bitCharge w = 3) :
    cubeMass L a b + 2 * mixedMass L a b + 2 * outsideNonconstantMass L a b
        + 2 * L (cubePoint a b w).1 (cubePoint a b w).2.1 (cubePoint a b w).2.2
      ≤ charge L (Equiv.swap a b) := by
  classical
  let W1 : Fin q := (cubePoint a b w).1
  let W2 : Fin q := (cubePoint a b w).2.1
  let W3 : Fin q := (cubePoint a b w).2.2
  have hpoint : ∀ x y z : Fin q,
      ((if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℕ) else 0)
        + 2 * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
              ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
            then (1 : ℕ) else 0)
        + 2 * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
              ∧ ¬ (x = y ∧ y = z)) then (1 : ℕ) else 0)
        + 2 * (if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℕ) else 0))
        ≤ violation (Equiv.swap a b) x y z := by
    intro x y z
    by_cases hex : x = W1 ∧ y = W2 ∧ z = W3
    · rcases hex with ⟨rfl, rfl, rfl⟩
      dsimp [W1, W2, W3]
      have hv : violation (Equiv.swap a b) (cubePoint a b w).1 (cubePoint a b w).2.1
          (cubePoint a b w).2.2 = 3 := by
        rw [violation_swap_cubePoint_eq_bitCharge hab w, hwc]
      rw [hv]
      have h1 : inCube a b (cubePoint a b w).1 := bitLabel_inCube a b _
      have h2 : inCube a b (cubePoint a b w).2.1 := bitLabel_inCube a b _
      have h3 : inCube a b (cubePoint a b w).2.2 := bitLabel_inCube a b _
      simp [h1, h2, h3]
    · have hbase := violation_swap_ge_cube_terms (a := a) (b := b) hab (x := x) (y := y) (z := z)
      have hzero : (if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℕ) else 0) = 0 := by
        simp [hex]
      rw [hzero]
      omega
  have hsumle : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (((if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℕ) else 0)
        + 2 * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
              ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
            then (1 : ℕ) else 0)
        + 2 * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
              ∧ ¬ (x = y ∧ y = z)) then (1 : ℕ) else 0)
        + 2 * (if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℕ) else 0)) : ℝ))
      ≤ charge L (Equiv.swap a b) := by
    unfold charge
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro z _
    have hvR : ((if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℝ) else 0)
        + 2 * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
              ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
            then (1 : ℝ) else 0)
        + 2 * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
              ∧ ¬ (x = y ∧ y = z)) then (1 : ℝ) else 0)
        + 2 * (if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℝ) else 0))
        ≤ (violation (Equiv.swap a b) x y z : ℝ) := by
      exact_mod_cast hpoint x y z
    push_cast at hvR ⊢
    exact mul_le_mul_of_nonneg_left hvR (hL.1 x y z)
  have hsum_eq : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (((if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℕ) else 0)
        + 2 * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
              ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
            then (1 : ℕ) else 0)
        + 2 * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
              ∧ ¬ (x = y ∧ y = z)) then (1 : ℕ) else 0)
        + 2 * (if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℕ) else 0)) : ℝ))
      = cubeMass L a b + 2 * mixedMass L a b + 2 * outsideNonconstantMass L a b
          + 2 * L (cubePoint a b w).1 (cubePoint a b w).2.1 (cubePoint a b w).2.2 := by
    have hsplit : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (((if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℕ) else 0)
          + 2 * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
                ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
              then (1 : ℕ) else 0)
          + 2 * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
                ∧ ¬ (x = y ∧ y = z)) then (1 : ℕ) else 0)
          + 2 * (if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℕ) else 0)) : ℝ))
        = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * ((if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
              then (1 : ℕ) else 0) : ℝ))
          + 2 * (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * ((if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
                ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
              then (1 : ℕ) else 0) : ℝ))
          + 2 * (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * ((if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
                ∧ ¬ (x = y ∧ y = z)) then (1 : ℕ) else 0) : ℝ))
          + 2 * (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * ((if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℕ) else 0) : ℝ)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      simp_rw [show ∀ a b : ℝ, a * (2 * b) = 2 * (a * b) by intro a b; ring]
      simp_rw [← Finset.mul_sum]
      push_cast
      ring
    rw [hsplit]
    have h1 : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
          then (1 : ℕ) else 0) : ℝ)) = cubeMass L a b := by
      unfold cubeMass
      rfl
    have h2 : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
            ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
          then (1 : ℕ) else 0) : ℝ)) = mixedMass L a b := by
      unfold mixedMass
      rfl
    have h3 : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (x = y ∧ y = z)) then (1 : ℕ) else 0) : ℝ))
        = outsideNonconstantMass L a b := by
      unfold outsideNonconstantMass
      rfl
    have h4 : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℕ) else 0) : ℝ))
        = L W1 W2 W3 := by
      simpa using sum_single_triple (L := L) W1 W2 W3
    rw [h1, h2, h3, h4]
  calc
    cubeMass L a b + 2 * mixedMass L a b + 2 * outsideNonconstantMass L a b
        + 2 * L (cubePoint a b w).1 (cubePoint a b w).2.1 (cubePoint a b w).2.2
        = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * (((if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℕ) else 0)
              + 2 * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
                    ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
                  then (1 : ℕ) else 0)
              + 2 * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
                    ∧ ¬ (x = y ∧ y = z)) then (1 : ℕ) else 0)
              + 2 * (if x = W1 ∧ y = W2 ∧ z = W3 then (1 : ℕ) else 0)) : ℝ)) :=
                hsum_eq.symm
    _ ≤ charge L (Equiv.swap a b) := hsumle

lemma false_of_charge_one_star_of_charge_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (hI : Irreducible L) {a b : Fin q} (hab : a ≠ b)
    {T : Finset Cube3} (hsub : cubeSupport L a b ⊆ T)
    {c : Cube3} (hvc : bitCharge c = 1)
    (hc : ∀ w, w ∈ T ↔ StarAt c w)
    {ε : ℝ} (hε : ε < 1 / 3)
    (hC : charge L (Equiv.swap a b) ≤ 3 + ε) : False := by
  classical
  rcases star_neighbor_charge_three_exists c hvc with ⟨w, j, hdw, hwc, huniq⟩
  have hcoord := coordinate_mass_lower_of_star_charge_one hL hab hsub hvc hwc hdw hc huniq
  have hQ := charge_swap_ge_cube_terms_add_vertex hL hab hwc
  have hEq := three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six hL hab
  have hU := cubeCoordMultiplicity_le_two_mul_mixedMass L hL.1 a b
  have hs := mixedMass_nonneg L hL.1 a b
  have hs' := outsideNonconstantMass_nonneg L hL.1 a b
  have hlw := hL.1 (cubePoint a b w).1 (cubePoint a b w).2.1 (cubePoint a b w).2.2
  nlinarith

theorem cubeSupport_parity_of_charge_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (hI : Irreducible L) {a b : Fin q} (hab : a ≠ b)
    {ε : ℝ} (hε : ε < 1 / 3)
    (hC : charge L (Equiv.swap a b) ≤ 3 + ε) :
    ∃ T : Finset Cube3, cubeSupport L a b ⊆ T ∧ IsParity T := by
  rcases cubeSupport_classification_of_charge_le hL hab hI hε hC with
    ⟨T, hsub, hclass⟩
  rcases hclass with hface | hstar | hpar
  · exact (false_of_face_of_charge_le hL hab hsub hface hε hC).elim
  · rcases hstar with ⟨c, hc⟩
    rcases bitCharge_eq_one_or_three c with h1 | h3
    · exact (false_of_charge_one_star_of_charge_le hL hI hab hsub h1 hc hε hC).elim
    · exact (false_of_charge_three_star_of_charge_le hL hab hsub h3 hc hε hC).elim
  · exact ⟨T, hsub, hpar⟩

lemma sum_triple_finset_exact (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q)
    (F : Finset Cube3) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, ∑ u ∈ F,
      L x y z * (if x = (cubePoint a b u).1
          ∧ y = (cubePoint a b u).2.1
          ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0))
      = ∑ u ∈ F, L (cubePoint a b u).1 (cubePoint a b u).2.1 (cubePoint a b u).2.2 := by
  classical
  calc
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, ∑ u ∈ F,
      L x y z * (if x = (cubePoint a b u).1
          ∧ y = (cubePoint a b u).2.1
          ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0))
        = (∑ y : Fin q, ∑ x : Fin q, ∑ z : Fin q, ∑ u ∈ F,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := Finset.sum_comm
    _ = (∑ y : Fin q, ∑ z : Fin q, ∑ x : Fin q, ∑ u ∈ F,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro y _
          exact Finset.sum_comm
    _ = (∑ z : Fin q, ∑ y : Fin q, ∑ x : Fin q, ∑ u ∈ F,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := Finset.sum_comm
    _ = (∑ z : Fin q, ∑ x : Fin q, ∑ y : Fin q, ∑ u ∈ F,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro z _
          exact Finset.sum_comm
    _ = (∑ z : Fin q, ∑ x : Fin q, ∑ u ∈ F, ∑ y : Fin q,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro z _
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm
    _ = (∑ z : Fin q, ∑ u ∈ F, ∑ x : Fin q, ∑ y : Fin q,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro z _
          exact Finset.sum_comm
    _ = (∑ u ∈ F, ∑ z : Fin q, ∑ x : Fin q, ∑ y : Fin q,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := Finset.sum_comm
    _ = (∑ u ∈ F, ∑ x : Fin q, ∑ z : Fin q, ∑ y : Fin q,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_comm
    _ = (∑ u ∈ F, ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm
    _ = _ := by
          apply Finset.sum_congr rfl
          intro u _
          exact sum_single_triple (L := L) (cubePoint a b u).1 (cubePoint a b u).2.1
            (cubePoint a b u).2.2

noncomputable def cubeMassAt (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) (u : Cube3) : ℝ :=
  L (cubePoint a b u).1 (cubePoint a b u).2.1 (cubePoint a b u).2.2

lemma sum_mul_isMixed_eq_mixedMass (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)) = mixedMass L a b := by
  classical
  unfold mixedMass
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hm : IsMixed a b x y z <;> simp [hm, IsMixed]

lemma sum_mul_isOutsideNonconstant_eq_outsideNonconstantMass
    (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0))
      = outsideNonconstantMass L a b := by
  classical
  unfold outsideNonconstantMass
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hm : IsOutsideNonconstant a b x y z <;> simp [hm, IsOutsideNonconstant]

lemma cubePoint_injective {a b : Fin q} (hab : a ≠ b) :
    Function.Injective (cubePoint a b) := by
  intro u v h
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  simp [cubePoint] at h
  rcases h with ⟨h1, h2, h3⟩
  have h1' : u1 = v1 := (bitLabel_eq_bitLabel_iff hab _ _).mp h1
  have h2' : u2 = v2 := (bitLabel_eq_bitLabel_iff hab _ _).mp h2
  have h3' : u3 = v3 := (bitLabel_eq_bitLabel_iff hab _ _).mp h3
  simp [h1', h2', h3']

lemma parity_coordinate_sum_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) (hpar : IsParity T) {ε : ℝ}
    (hs : mixedMass L a b ≤ ε) (j : Fin 3) (qval : Fin 2) :
    1 - ε ≤ (∑ u ∈ T.filter (fun u => coordBit j u = qval), cubeMassAt L a b u)
      ∧ (∑ u ∈ T.filter (fun u => coordBit j u = qval), cubeMassAt L a b u) ≤ 1 := by
  classical
  let F : Finset Cube3 := T.filter (fun u => coordBit j u = qval)
  change 1 - ε ≤ (∑ u ∈ F, cubeMassAt L a b u)
    ∧ (∑ u ∈ F, cubeMassAt L a b u) ≤ 1
  let val : Fin q := bitLabel a b qval
  have hcoord := sum_coord_indicator_eq_one hL j val
  have hmixsum := sum_mul_isMixed_eq_mixedMass L a b
  have hsum_exact := sum_triple_finset_exact L a b F
  have hpoint_le : ∀ x y z : Fin q,
      L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0)
        ≤ L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
          + ∑ u ∈ F, L x y z * (if x = (cubePoint a b u).1
              ∧ y = (cubePoint a b u).2.1
              ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0) := by
    intro x y z
    by_cases hL0 : L x y z = 0
    · simp [hL0]
    have hLpos : 0 < L x y z := lt_of_le_of_ne (hL.1 x y z) (Ne.symm hL0)
    by_cases hP : tripleCoord j x y z = val
    · by_cases hmix : IsMixed a b x y z
      · rw [if_pos hP, if_pos hmix]
        have hsum_nonneg : 0 ≤ ∑ u ∈ F, L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0) := by
          apply Finset.sum_nonneg
          intro u _
          split_ifs <;> simp [hL.1 x y z]
        linarith
      · have hsome : inCube a b x ∨ inCube a b y ∨ inCube a b z := by
          let w0 : Cube3 := (qval, qval, qval)
          have hw0 : coordBit j w0 = qval := by
            fin_cases j <;> simp [w0, coordBit]
          apply inCube_or_of_tripleCoord_eq (a := a) (b := b) (j := j) (w := w0)
          simpa [val, hw0] using hP
        have hall : inCube a b x ∧ inCube a b y ∧ inCube a b z := by
          by_contra hn
          exact hmix ⟨hsome, hn⟩
        let u : Cube3 := (bitOfLabel a b x, bitOfLabel a b y, bitOfLabel a b z)
        have hxbit : bitLabel a b (bitOfLabel a b x) = x :=
          bitLabel_bitOfLabel hab hall.1
        have hybit : bitLabel a b (bitOfLabel a b y) = y :=
          bitLabel_bitOfLabel hab hall.2.1
        have hzbit : bitLabel a b (bitOfLabel a b z) = z :=
          bitLabel_bitOfLabel hab hall.2.2
        have hpoint : cubePoint a b u = (x, y, z) := by
          dsimp [u, cubePoint]
          rw [hxbit, hybit, hzbit]
        have hPsupp : u ∈ cubeSupport L a b := by
          rw [mem_cubeSupport, hpoint]
          exact hLpos
        have huT : u ∈ T := hsub hPsupp
        have hp : tripleCoord j x y z = bitLabel a b qval := by
          simpa [val] using hP
        have hP' : tripleCoord j (cubePoint a b u).1 (cubePoint a b u).2.1
            (cubePoint a b u).2.2 = val := by
          simpa [u, cubePoint, hxbit, hybit, hzbit, val] using hp
        rw [tripleCoord_cubePoint] at hP'
        have hcoordbit : coordBit j u = qval :=
          (bitLabel_eq_bitLabel_iff hab _ qval).mp (by simpa [val] using hP')
        have huF : u ∈ F := Finset.mem_filter.mpr ⟨huT, hcoordbit⟩
        have hxw : x = (cubePoint a b u).1 := by
          have := congrArg (fun p : Fin q × Fin q × Fin q => p.1) hpoint
          simpa using this.symm
        have hyw : y = (cubePoint a b u).2.1 := by
          have := congrArg (fun p : Fin q × Fin q × Fin q => p.2.1) hpoint
          simpa using this.symm
        have hzw : z = (cubePoint a b u).2.2 := by
          have := congrArg (fun p : Fin q × Fin q × Fin q => p.2.2) hpoint
          simpa using this.symm
        have hterm_nonneg : ∀ v ∈ F, 0 ≤ L x y z * (if x = (cubePoint a b v).1
            ∧ y = (cubePoint a b v).2.1
            ∧ z = (cubePoint a b v).2.2 then (1 : ℝ) else 0) := by
          intro v _
          split_ifs <;> simp [hL.1 x y z]
        have hsingle := Finset.single_le_sum (f := fun v : Cube3 =>
            L x y z * (if x = (cubePoint a b v).1
              ∧ y = (cubePoint a b v).2.1
              ∧ z = (cubePoint a b v).2.2 then (1 : ℝ) else 0))
            hterm_nonneg huF
        have hexone : (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0) = 1 := by
          simp [hxw, hyw, hzw]
        rw [if_pos hP, if_neg hmix]
        simp only [mul_zero, zero_add]
        have hsingle' : L x y z ≤ ∑ v ∈ F, L x y z * (if x = (cubePoint a b v).1
            ∧ y = (cubePoint a b v).2.1
            ∧ z = (cubePoint a b v).2.2 then (1 : ℝ) else 0) := by
          simpa [hexone] using hsingle
        simpa using hsingle'
    · rw [if_neg hP]
      have h1 : 0 ≤ L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0) := by
        split_ifs <;> simp [hL.1 x y z]
      have h2 : 0 ≤ ∑ u ∈ F, L x y z * (if x = (cubePoint a b u).1
          ∧ y = (cubePoint a b u).2.1
          ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0) := by
        apply Finset.sum_nonneg
        intro u _
        split_ifs <;> simp [hL.1 x y z]
      linarith
  have hlower_sum : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0))
      ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, ∑ u ∈ F,
          L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0))
          ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              (L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
                + ∑ u ∈ F, L x y z * (if x = (cubePoint a b u).1
                  ∧ y = (cubePoint a b u).2.1
                  ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) := by
                apply Finset.sum_le_sum
                intro x _
                apply Finset.sum_le_sum
                intro y _
                apply Finset.sum_le_sum
                intro z _
                exact hpoint_le x y z
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  rw [hcoord, hmixsum, hsum_exact] at hlower_sum
  simp only [cubeMassAt] at hlower_sum ⊢
  constructor
  · linarith
  · have hpoint_upper : ∀ x y z : Fin q,
        (∑ u ∈ F, L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0))
          ≤ L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0) := by
      intro x y z
      by_cases hex : ∃ u ∈ F, x = (cubePoint a b u).1
          ∧ y = (cubePoint a b u).2.1 ∧ z = (cubePoint a b u).2.2
      · rcases hex with ⟨u0, hu0F, hx0, hy0, hz0⟩
        have hu0coord : coordBit j u0 = qval := (Finset.mem_filter.mp hu0F).2
        have hP0 : tripleCoord j x y z = val := by
          rw [hx0, hy0, hz0, tripleCoord_cubePoint, hu0coord]
        rw [Finset.sum_eq_single u0]
        · have hP0w : tripleCoord j (cubePoint a b u0).1 (cubePoint a b u0).2.1
              (cubePoint a b u0).2.2 = val := by
            simpa [hx0, hy0, hz0] using hP0
          simp [hP0w, hx0, hy0, hz0]
        · intro u huF hne
          have hn : ¬ (x = (cubePoint a b u).1 ∧ y = (cubePoint a b u).2.1
              ∧ z = (cubePoint a b u).2.2) := by
            rintro ⟨hx, hy, hz⟩
            have hcu : cubePoint a b u = cubePoint a b u0 := by
              ext <;> simp_all
            exact hne (cubePoint_injective hab hcu)
          simp [hn]
        · intro h
          exact (h hu0F).elim
      · have hsum0 : (∑ u ∈ F, L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro u huF
          have hnu : ¬ (x = (cubePoint a b u).1 ∧ y = (cubePoint a b u).2.1
              ∧ z = (cubePoint a b u).2.2) := by
            intro hc
            exact hex ⟨u, huF, hc⟩
          simp [hnu]
        rw [hsum0]
        exact mul_nonneg (hL.1 x y z) (by split_ifs <;> norm_num)
    have hupper : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        ∑ u ∈ F, L x y z * (if x = (cubePoint a b u).1
            ∧ y = (cubePoint a b u).2.1
            ∧ z = (cubePoint a b u).2.2 then (1 : ℝ) else 0))
        ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if tripleCoord j x y z = val then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      exact hpoint_upper x y z
    rw [hsum_exact, hcoord] at hupper
    simpa [cubeMassAt] using hupper

lemma parity_even_set_eq (T : Finset Cube3)
    (h : ∀ v : Cube3, v ∈ T ↔ bitSum v % 2 = 0) :
    T = ({((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)),
      ((0 : Fin 2), (1 : Fin 2), (1 : Fin 2)),
      ((1 : Fin 2), (0 : Fin 2), (1 : Fin 2)),
      ((1 : Fin 2), (1 : Fin 2), (0 : Fin 2))} : Finset Cube3) := by
  ext v
  rw [h v]
  rcases v with ⟨a1, a2, a3⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp [bitSum]

lemma parity_odd_set_eq (T : Finset Cube3)
    (h : ∀ v : Cube3, v ∈ T ↔ bitSum v % 2 = 1) :
    T = ({((0 : Fin 2), (0 : Fin 2), (1 : Fin 2)),
      ((0 : Fin 2), (1 : Fin 2), (0 : Fin 2)),
      ((1 : Fin 2), (0 : Fin 2), (0 : Fin 2)),
      ((1 : Fin 2), (1 : Fin 2), (1 : Fin 2))} : Finset Cube3) := by
  ext v
  rw [h v]
  rcases v with ⟨a1, a2, a3⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> simp [bitSum]

lemma isParity_card {T : Finset Cube3} (h : IsParity T) : T.card = 4 := by
  rcases h with h0 | h1
  · rw [parity_even_set_eq T h0]
    decide
  · rw [parity_odd_set_eq T h1]
    decide

lemma parity_pair_coord_exists :
    ∀ (T : Finset Cube3), IsParity T → ∀ u v : Cube3,
      u ∈ T → v ∈ T → u ≠ v →
      ∃ j : Fin 3, ∃ q : Fin 2,
        T.filter (fun z => coordBit j z = q) = {u, v} := by
  intro T hT u v hu hv huv
  have hcheck : ∀ (S : Finset Cube3),
      (S = {((0 : Fin 2), 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)} ∨
       S = {((0 : Fin 2), 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1)}) →
      u ∈ S → v ∈ S → u ≠ v →
      ∃ j : Fin 3, ∃ q : Fin 2, S.filter (fun z => coordBit j z = q) = {u, v} := by
    intro S hS hu' hv' hne
    have hpair : ∃ j : Fin 3, coordBit j u = coordBit j v := by
      rcases hS with rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv' <;>
        rcases hu' with rfl | rfl | rfl | rfl <;>
        rcases hv' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
    obtain ⟨j, hj⟩ := hpair
    refine ⟨j, coordBit j u, ?_⟩
    ext ⟨x, y, z⟩
    rcases hS with rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv' <;>
      rcases hu' with rfl | rfl | rfl | rfl <;>
      rcases hv' with rfl | rfl | rfl | rfl <;>
      fin_cases j <;> fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [coordBit] at hj hne ⊢
  rcases hT with h0 | h1
  · rw [parity_even_set_eq T h0] at hu hv ⊢
    exact hcheck _ (Or.inl rfl) hu hv huv
  · rw [parity_odd_set_eq T h1] at hu hv ⊢
    exact hcheck _ (Or.inr rfl) hu hv huv

lemma parity_pair_sum_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) (hpar : IsParity T) {ε : ℝ}
    (hs : mixedMass L a b ≤ ε) {u v : Cube3} (hu : u ∈ T) (hv : v ∈ T)
    (huv : u ≠ v) :
    1 - ε ≤ cubeMassAt L a b u + cubeMassAt L a b v
      ∧ cubeMassAt L a b u + cubeMassAt L a b v ≤ 1 := by
  rcases parity_pair_coord_exists T hpar u v hu hv huv with ⟨j, q, hfilter⟩
  have h := parity_coordinate_sum_bounds hL hab hsub hpar hs j q
  rw [hfilter] at h
  have hsum : (∑ z ∈ ({u, v} : Finset Cube3), cubeMassAt L a b z)
      = cubeMassAt L a b u + cubeMassAt L a b v := by
    rw [Finset.sum_insert (by simpa using huv), Finset.sum_singleton]
  rw [hsum] at h
  exact h

lemma parity_vertex_sum_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) (hpar : IsParity T) {ε : ℝ}
    (hs : mixedMass L a b ≤ ε) {u : Cube3} (hu : u ∈ T) :
    3 * (1 - ε)
        ≤ 2 * cubeMassAt L a b u + ∑ v ∈ T, cubeMassAt L a b v
      ∧ 2 * cubeMassAt L a b u + ∑ v ∈ T, cubeMassAt L a b v ≤ 3 := by
  classical
  have hcard := isParity_card hpar
  have hpair : ∀ v ∈ T.erase u,
      1 - ε ≤ cubeMassAt L a b u + cubeMassAt L a b v
        ∧ cubeMassAt L a b u + cubeMassAt L a b v ≤ 1 := by
    intro v hv
    have hvu : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    have hvT : v ∈ T := (Finset.mem_erase.mp hv).2
    exact parity_pair_sum_bounds hL hab hsub hpar hs hu hvT hvu
  have hconst : (∑ v ∈ T.erase u, cubeMassAt L a b u)
      = 3 * cubeMassAt L a b u := by
    have hc : (T.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem hu, hcard]
    rw [Finset.sum_const, hc]
    norm_num
  have herase : (∑ v ∈ T.erase u, cubeMassAt L a b v)
      = (∑ v ∈ T, cubeMassAt L a b v) - cubeMassAt L a b u := by
    have h := Finset.add_sum_erase T (fun v => cubeMassAt L a b v) hu
    linarith
  have hsum_eq : (∑ v ∈ T.erase u,
      (cubeMassAt L a b u + cubeMassAt L a b v))
      = 2 * cubeMassAt L a b u + ∑ v ∈ T, cubeMassAt L a b v := by
    rw [Finset.sum_add_distrib, hconst, herase]
    ring
  have hsumle := Finset.sum_le_sum (s := T.erase u) (fun v hv => (hpair v hv).1)
  have hsumge := Finset.sum_le_sum (s := T.erase u) (fun v hv => (hpair v hv).2)
  rw [hsum_eq] at hsumle hsumge
  have hcountlow : (∑ _v ∈ T.erase u, (1 - ε : ℝ)) = 3 * (1 - ε) := by
    rw [Finset.sum_const]
    have hc : (T.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem hu, hcard]
    rw [hc]
    norm_num
  have hcountup : (∑ _v ∈ T.erase u, (1 : ℝ)) = 3 := by
    rw [Finset.sum_const]
    have hc : (T.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem hu, hcard]
    rw [hc]
    norm_num
  rw [hcountlow] at hsumle
  rw [hcountup] at hsumge
  exact ⟨hsumle, hsumge⟩

lemma parity_vertex_mass_bounds {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    (hsub : cubeSupport L a b ⊆ T) (hpar : IsParity T) {ε : ℝ}
    (hs : mixedMass L a b ≤ ε) {u : Cube3} (hu : u ∈ T) :
    1 / 2 - 2 * ε ≤ cubeMassAt L a b u
      ∧ cubeMassAt L a b u ≤ 1 / 2 + ε := by
  classical
  have hcard := isParity_card hpar
  have hper : ∀ u ∈ T, 3 * (1 - ε)
      ≤ 2 * cubeMassAt L a b u + ∑ v ∈ T, cubeMassAt L a b v
      ∧ 2 * cubeMassAt L a b u + ∑ v ∈ T, cubeMassAt L a b v ≤ 3 :=
    fun u hu => parity_vertex_sum_bounds hL hab hsub hpar hs hu
  let S : ℝ := ∑ v ∈ T, cubeMassAt L a b v
  have hsumlow := Finset.sum_le_sum (s := T) (fun u hu => (hper u hu).1)
  have hsumup := Finset.sum_le_sum (s := T) (fun u hu => (hper u hu).2)
  have hsum_eval : (∑ u ∈ T, (2 * cubeMassAt L a b u + S)) = 6 * S := by
    have hsum2 : (∑ u ∈ T, cubeMassAt L a b u) = S := rfl
    have hconstS : (∑ _u ∈ T, S) = 4 * S := by
      rw [Finset.sum_const, hcard]
      norm_num
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hconstS]
    change 2 * S + 4 * S = 6 * S
    ring
  have hleft_low : (∑ u ∈ T, 3 * (1 - ε)) = 12 * (1 - ε) := by
    rw [Finset.sum_const, hcard]
    ring
  have hleft_up : (∑ _u ∈ T, (3 : ℝ)) = 12 := by
    rw [Finset.sum_const, hcard]
    norm_num
  rw [hsum_eval] at hsumlow hsumup
  rw [hleft_low] at hsumlow
  rw [hleft_up] at hsumup
  have hSlo : 2 - 2 * ε ≤ S := by nlinarith
  have hSup : S ≤ 2 := by nlinarith
  have hper_u := hper u hu
  constructor <;> linarith

noncomputable def oneHot (b : Fin q) : Fin q → ℝ :=
  fun i => if i = b then 1 else 0

lemma identityMixture_oneHot_apply {a0 b0 : Fin q} (hab : a0 ≠ b0) (x y z : Fin q) :
    identityMixture a0 (oneHot b0) x y z
      = if x = y ∧ y = z then
          if x = a0 then 0 else if x = b0 then 1 / 2 else 1
        else if (x = a0 ∧ y = a0 ∧ z = b0)
            ∨ (x = a0 ∧ z = a0 ∧ y = b0)
            ∨ (y = a0 ∧ z = a0 ∧ x = b0) then 1 / 2 else 0 := by
  classical
  by_cases hg : violation (Equiv.refl (Fin q)) x y z = zeroCount a0 x y z
  · have hnot : ¬ (x = a0 ∧ y = a0 ∧ z = a0) := by
      rintro ⟨rfl, rfl, rfl⟩
      norm_num [violation, zeroCount] at hg
    have hcases := (violation_id_eq_zeroCount_iff a0 x y z hnot).mp hg
    rcases hcases with hdiag | hB | hC | hD
    · rcases hdiag with ⟨hxy, hyz⟩
      subst y
      subst z
      by_cases hxa : x = a0
      · subst x
        simp [identityMixture, hg, hnot]
      · by_cases hxb : x = b0
        · subst x
          simp [identityMixture, hg, oneHot, Ne.symm hab]
          norm_num
        · have hxb0 : (oneHot b0) x = 0 := by simp [oneHot, hxb]
          simp [identityMixture, hg, hxa, hxb, hxb0]
    · rcases hB with ⟨hx, hy, hz⟩
      subst x
      subst y
      by_cases hzb : z = b0
      · subst z
        simp [identityMixture, hg, hnot, oneHot, Ne.symm hab]
      · have hlam : (oneHot b0) z = 0 := by simp [oneHot, hzb]
        simp [identityMixture, hg, hnot, hz, hzb, hlam, Ne.symm hab]
    · rcases hC with ⟨hx, hz, hy⟩
      subst x
      subst z
      by_cases hyb : y = b0
      · subst y
        simp [identityMixture, hg, hnot, oneHot, Ne.symm hab]
      · have hlam : (oneHot b0) y = 0 := by simp [oneHot, hyb]
        simp [identityMixture, hg, hnot, hy, hyb, hlam, Ne.symm hab]
    · rcases hD with ⟨hy, hz, hx⟩
      subst y
      subst z
      by_cases hxb : x = b0
      · subst x
        simp [identityMixture, hg, hnot, oneHot, Ne.symm hab]
      · have hlam : (oneHot b0) x = 0 := by simp [oneHot, hxb]
        simp [identityMixture, hg, hnot, hx, hxb, hlam, Ne.symm hab]
  · rw [show identityMixture a0 (oneHot b0) x y z = 0 by simp [identityMixture, hg]]
    by_cases hdiag : x = y ∧ y = z
    · rcases hdiag with ⟨hxy, hyz⟩
      subst y
      subst z
      by_cases hxa : x = a0
      · simpa [hxa] using (show (0 : ℝ) = 0 by rfl)
      · have hgood : violation (Equiv.refl (Fin q)) x x x
            = zeroCount a0 x x x := by
          apply (violation_id_eq_zeroCount_iff a0 x x x ?_).mpr
          · exact Or.inl ⟨rfl, rfl⟩
          · rintro ⟨h, _, _⟩
            exact hxa h
        exact (hg hgood).elim
    · have hpatfalse : ¬ ((x = a0 ∧ y = a0 ∧ z = b0)
          ∨ (x = a0 ∧ z = a0 ∧ y = b0)
          ∨ (y = a0 ∧ z = a0 ∧ x = b0)) := by
        rintro (h | h | h)
        · rcases h with ⟨hx, hy, hzb⟩
          rw [hx, hy, hzb] at hg
          have hgood : violation (Equiv.refl (Fin q)) a0 a0 b0
              = zeroCount a0 a0 a0 b0 := by
            apply (violation_id_eq_zeroCount_iff a0 a0 a0 b0 ?_).mpr
            · exact Or.inr (Or.inl ⟨rfl, rfl, Ne.symm hab⟩)
            · rintro ⟨_, _, h⟩
              exact hab h.symm
          exact hg hgood
        · rcases h with ⟨hx, hz, hyb⟩
          rw [hx, hz, hyb] at hg
          have hgood : violation (Equiv.refl (Fin q)) a0 b0 a0
              = zeroCount a0 a0 b0 a0 := by
            apply (violation_id_eq_zeroCount_iff a0 a0 b0 a0 ?_).mpr
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hab.symm⟩))
            · rintro ⟨_, h, _⟩
              exact hab.symm h
          exact hg hgood
        · rcases h with ⟨hy, hz, hxb⟩
          rw [hy, hz, hxb] at hg
          have hgood : violation (Equiv.refl (Fin q)) b0 a0 a0
              = zeroCount a0 b0 a0 a0 := by
            apply (violation_id_eq_zeroCount_iff a0 b0 a0 a0 ?_).mpr
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hab.symm⟩))
            · rintro ⟨h, _, _⟩
              exact hab.symm h
          exact hg hgood
      simp [hdiag, hpatfalse]

lemma outside_diagonal_lower {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b c : Fin q} (hc : ¬ inCube a b c) :
    1 - (mixedMass L a b + outsideNonconstantMass L a b) ≤ L c c c := by
  classical
  have hpoint : ∀ y z : Fin q,
      L c y z ≤ L c y z * (if IsMixed a b c y z then (1 : ℝ) else 0)
        + L c y z * (if IsOutsideNonconstant a b c y z then (1 : ℝ) else 0)
        + L c y z * (if y = c ∧ z = c then (1 : ℝ) else 0) := by
    intro y z
    by_cases hL0 : L c y z = 0
    · simp [hL0]
    have hpos : 0 < L c y z := lt_of_le_of_ne (hL.1 c y z) (Ne.symm hL0)
    by_cases hexact : y = c ∧ z = c
    · rcases hexact with ⟨hyc, hzc⟩
      rw [hyc, hzc]
      simp [IsMixed, IsOutsideNonconstant, hc]
    · have hnot : ¬ (c = y ∧ y = z) := by
        rintro ⟨hcy, hyz⟩
        exact hexact ⟨hcy.symm, hyz.symm.trans hcy.symm⟩
      by_cases hmix : IsMixed a b c y z
      · rw [if_pos hmix]
        have h2 : 0 ≤ L c y z * (if IsOutsideNonconstant a b c y z then (1 : ℝ) else 0) := by
          split_ifs <;> simp [hL.1 c y z]
        have h3 : 0 ≤ L c y z * (if y = c ∧ z = c then (1 : ℝ) else 0) := by
          split_ifs <;> simp [hL.1 c y z]
        linarith
      · have hsome : ¬ (inCube a b c ∨ inCube a b y ∨ inCube a b z) := by
          intro hs
          apply hmix
          have hall : ¬ (inCube a b c ∧ inCube a b y ∧ inCube a b z) := by
            rintro ⟨hcc, _, _⟩
            exact hc hcc
          exact ⟨hs, hall⟩
        have hny : ¬ inCube a b y := fun h => hsome (Or.inr (Or.inl h))
        have hnz : ¬ inCube a b z := fun h => hsome (Or.inr (Or.inr h))
        have hout : IsOutsideNonconstant a b c y z := ⟨hc, hny, hnz, hnot⟩
        rw [if_neg hmix, if_pos hout]
        have h3 : 0 ≤ L c y z * (if y = c ∧ z = c then (1 : ℝ) else 0) := by
          split_ifs <;> simp [hL.1 c y z]
        simp only [mul_zero, zero_add]
        linarith
  have hrowmix : (∑ y : Fin q, ∑ z : Fin q,
      L c y z * (if IsMixed a b c y z then (1 : ℝ) else 0)) ≤ mixedMass L a b := by
    rw [← sum_mul_isMixed_eq_mixedMass L a b]
    exact Finset.single_le_sum
      (f := fun x : Fin q => ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0))
      (by
        intro x _
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        split_ifs <;> simp [hL.1 x y z])
      (Finset.mem_univ c)
  have hrowout : (∑ y : Fin q, ∑ z : Fin q,
      L c y z * (if IsOutsideNonconstant a b c y z then (1 : ℝ) else 0))
      ≤ outsideNonconstantMass L a b := by
    rw [← sum_mul_isOutsideNonconstant_eq_outsideNonconstantMass L a b]
    exact Finset.single_le_sum
      (f := fun x : Fin q => ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0))
      (by
        intro x _
        apply Finset.sum_nonneg
        intro y _
        apply Finset.sum_nonneg
        intro z _
        split_ifs <;> simp [hL.1 x y z])
      (Finset.mem_univ c)
  have hdiag : (∑ y : Fin q, ∑ z : Fin q,
      L c y z * (if y = c ∧ z = c then (1 : ℝ) else 0)) = L c c c := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro z _ hz
        simp [hz]
      · intro h
        exact (h (Finset.mem_univ c)).elim
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro z _
      simp [hy]
    · intro h
      exact (h (Finset.mem_univ c)).elim
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
    (fun y _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
      (fun z _ => hpoint y z))
  simp_rw [Finset.sum_add_distrib] at hsum
  have hrow := hL.2.1 c
  rw [hdiag] at hsum
  linarith

lemma cubePoint_swap_eq_antipode (a b : Fin q) (u : Cube3) :
    cubePoint b a u = cubePoint a b (antipode u) := by
  rcases u with ⟨u1, u2, u3⟩
  fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;>
    simp [cubePoint, antipode, bitFlip, bitLabel]

lemma parity_odd_antipode_iff {T : Finset Cube3} (hpar : IsParity T) :
    (∀ u : Cube3, bitSum u % 2 = 1 ↔ u ∈ T)
      ∨ (∀ u : Cube3, bitSum u % 2 = 1 ↔ antipode u ∈ T) := by
  rcases hpar with h0 | h1
  · right
    have h0b : ∀ v : Cube3, v ∈ T ↔ bitSum v % 2 = 0 :=
      fun v => by simpa [bitSum] using h0 v
    intro u
    rcases u with ⟨u1, u2, u3⟩
    fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;>
      simp [h0b, bitSum, antipode, bitFlip]
  · left
    intro u
    simpa [bitSum] using (h1 u).symm

lemma identityMixture_oneHot_eq_one_iff {a0 b0 : Fin q} (hab : a0 ≠ b0)
    (x y z : Fin q) :
    identityMixture a0 (oneHot b0) x y z = 1
      ↔ x = y ∧ y = z ∧ ¬ inCube a0 b0 x := by
  classical
  rw [identityMixture_oneHot_apply hab]
  by_cases hdiag : x = y ∧ y = z
  · rw [if_pos hdiag]
    by_cases hxa : x = a0
    · rw [if_pos hxa]
      simp [inCube, hxa]
    · by_cases hxb : x = b0
      · rw [if_neg hxa, if_pos hxb]
        simp [inCube, hxa, hxb]
      · have hnotin : ¬ inCube a0 b0 x := by simp [inCube, hxa, hxb]
        have hza : ¬ z = a0 := by rw [← hdiag.2, ← hdiag.1]; exact hxa
        have hzb : ¬ z = b0 := by rw [← hdiag.2, ← hdiag.1]; exact hxb
        rw [if_neg hxa, if_neg hxb]
        simp [inCube, hxa, hxb, hnotin, hdiag, hza, hzb]
  · rw [if_neg hdiag]
    have hr : ¬ (x = y ∧ y = z ∧ ¬ inCube a0 b0 x) := by tauto
    simp only [hr, iff_false]
    by_cases hpat : (x = a0 ∧ y = a0 ∧ z = b0)
        ∨ (x = a0 ∧ z = a0 ∧ y = b0)
        ∨ (y = a0 ∧ z = a0 ∧ x = b0)
    · rw [if_pos hpat]
      norm_num
    · rw [if_neg hpat]
      norm_num

lemma identityMixture_oneHot_eq_half_iff {a0 b0 : Fin q} (hab : a0 ≠ b0)
    (x y z : Fin q) :
    identityMixture a0 (oneHot b0) x y z = 1 / 2
      ↔ ∃ u : Cube3, bitSum u % 2 = 1
          ∧ (x, y, z) = cubePoint a0 b0 u := by
  classical
  rw [identityMixture_oneHot_apply hab]
  constructor
  · intro h
    by_cases hdiag : x = y ∧ y = z
    · rw [if_pos hdiag] at h
      by_cases hxa : x = a0
      · rw [if_pos hxa] at h
        norm_num at h
      · rw [if_neg hxa] at h
        by_cases hxb : x = b0
        · rw [if_pos hxb] at h
          refine ⟨(1, 1, 1), by norm_num [bitSum], ?_⟩
          rcases hdiag with ⟨hxy, hyz⟩
          subst y
          subst z
          subst x
          simp [cubePoint, bitLabel]
        · rw [if_neg hxb] at h
          norm_num at h
    · rw [if_neg hdiag] at h
      by_cases hB : x = a0 ∧ y = a0 ∧ z = b0
      · rw [if_pos (Or.inl hB)] at h
        refine ⟨(0, 0, 1), by norm_num [bitSum], ?_⟩
        rcases hB with ⟨hx, hy, hz⟩
        subst x
        subst y
        subst z
        simp [cubePoint, bitLabel]
      · by_cases hC : x = a0 ∧ z = a0 ∧ y = b0
        · rw [if_pos (Or.inr (Or.inl hC))] at h
          refine ⟨(0, 1, 0), by norm_num [bitSum], ?_⟩
          rcases hC with ⟨hx, hz, hy⟩
          subst x
          subst z
          subst y
          simp [cubePoint, bitLabel]
        · by_cases hD : y = a0 ∧ z = a0 ∧ x = b0
          · rw [if_pos (Or.inr (Or.inr hD))] at h
            refine ⟨(1, 0, 0), by norm_num [bitSum], ?_⟩
            rcases hD with ⟨hy, hz, hx⟩
            subst y
            subst z
            subst x
            simp [cubePoint, bitLabel]
          · rw [if_neg (by tauto : ¬ ((x = a0 ∧ y = a0 ∧ z = b0)
                ∨ (x = a0 ∧ z = a0 ∧ y = b0)
                ∨ (y = a0 ∧ z = a0 ∧ x = b0)))] at h
            norm_num at h
  · rintro ⟨u, hu, htup⟩
    rcases u with ⟨u1, u2, u3⟩
    have hx : x = (cubePoint a0 b0 (u1, u2, u3)).1 := by
      have := congrArg (fun p : Fin q × Fin q × Fin q => p.1) htup
      simpa using this
    have hy : y = (cubePoint a0 b0 (u1, u2, u3)).2.1 := by
      have := congrArg (fun p : Fin q × Fin q × Fin q => p.2.1) htup
      simpa using this
    have hz : z = (cubePoint a0 b0 (u1, u2, u3)).2.2 := by
      have := congrArg (fun p : Fin q × Fin q × Fin q => p.2.2) htup
      simpa using this
    rw [hx, hy, hz]
    fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;>
      simp [bitSum, cubePoint, bitLabel, hab, Ne.symm hab] at hu ⊢

lemma identityMixture_oneHot_val_cases {a0 b0 : Fin q} (hab : a0 ≠ b0)
    (x y z : Fin q) :
    identityMixture a0 (oneHot b0) x y z = 0
      ∨ identityMixture a0 (oneHot b0) x y z = 1 / 2
      ∨ identityMixture a0 (oneHot b0) x y z = 1 := by
  rw [identityMixture_oneHot_apply hab]
  split_ifs <;> norm_num

lemma diagonal_le_one {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (c : Fin q) : L c c c ≤ 1 := by
  have hrow := hL.2.1 c
  have h1 : L c c c ≤ ∑ z : Fin q, L c c z :=
    Finset.single_le_sum (f := fun z : Fin q => L c c z)
      (fun z _ => hL.1 c c z) (Finset.mem_univ c)
  have h2 : (∑ z : Fin q, L c c z)
      ≤ ∑ y : Fin q, ∑ z : Fin q, L c y z :=
    Finset.single_le_sum
      (f := fun y : Fin q => ∑ z : Fin q, L c y z)
      (by
        intro y _
        exact Finset.sum_nonneg (fun z _ => hL.1 c y z))
      (Finset.mem_univ c)
  linarith

lemma sum_outside_diagonal_defect_le {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (a b : Fin q) :
    (∑ x : Fin q, if ¬ inCube a b x then (1 - L x x x) else 0)
      ≤ mixedMass L a b + outsideNonconstantMass L a b := by
  classical
  have hmixed_or_outside : ∀ x y z : Fin q,
      ¬ inCube a b x → ¬ (y = x ∧ z = x) →
      IsMixed a b x y z ∨ IsOutsideNonconstant a b x y z := by
    intro x y z hx hne
    by_cases hy : inCube a b y
    · left
      refine ⟨Or.inr (Or.inl hy), ?_⟩
      rintro ⟨hxx, _, _⟩
      exact hx hxx
    · by_cases hz : inCube a b z
      · left
        refine ⟨Or.inr (Or.inr hz), ?_⟩
        rintro ⟨hxx, _, _⟩
        exact hx hxx
      · by_cases heq : x = y ∧ y = z
        · exfalso
          apply hne
          exact ⟨heq.1.symm, heq.2.symm.trans heq.1.symm⟩
        · right
          exact ⟨hx, hy, hz, heq⟩
  have hdiag : ∀ x : Fin q,
      (∑ y : Fin q, ∑ z : Fin q,
        if y = x ∧ z = x then L x y z else 0) = L x x x := by
    intro x
    calc
      (∑ y : Fin q, ∑ z : Fin q,
          if y = x ∧ z = x then L x y z else 0)
          = ∑ y : Fin q, if y = x then L x x x else 0 := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hy : y = x
            · subst y; simp
            · simp [hy]
      _ = L x x x := by simp
  have hrow : ∀ x : Fin q,
      (∑ y : Fin q, ∑ z : Fin q,
        if y = x ∧ z = x then (0 : ℝ) else L x y z) = 1 - L x x x := by
    intro x
    have hsplit : (∑ y : Fin q, ∑ z : Fin q,
        (if y = x ∧ z = x then (0 : ℝ) else L x y z))
        = (∑ y : Fin q, ∑ z : Fin q, L x y z)
          - (∑ y : Fin q, ∑ z : Fin q,
              if y = x ∧ z = x then L x y z else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro z _
      by_cases hg : y = x ∧ z = x <;> simp [hg]
    rw [hsplit, hdiag x, hL.2.1 x]
  have hpt : ∀ x y z : Fin q,
      (if ¬ inCube a b x then
        (if y = x ∧ z = x then (0 : ℝ) else L x y z) else 0)
        ≤ L x y z * ((if IsMixed a b x y z then (1 : ℝ) else 0)
          + (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)) := by
    intro x y z
    by_cases hx : ¬ inCube a b x
    · rw [if_pos hx]
      by_cases hg : y = x ∧ z = x
      · rw [if_pos hg]
        apply mul_nonneg (hL.1 x y z)
        split_ifs <;> norm_num
      · rw [if_neg hg]
        have hcl := hmixed_or_outside x y z hx hg
        rcases hcl with hm | ho
        · have hpos : (1 : ℝ) ≤ (if IsMixed a b x y z then (1 : ℝ) else 0)
              + (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0) := by
            rw [if_pos hm]
            have hb0 : 0 ≤ (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
          calc
            L x y z = L x y z * 1 := by ring
            _ ≤ L x y z * ((if IsMixed a b x y z then (1 : ℝ) else 0)
                + (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)) :=
                  mul_le_mul_of_nonneg_left hpos (hL.1 x y z)
        · have hpos : (1 : ℝ) ≤ (if IsMixed a b x y z then (1 : ℝ) else 0)
              + (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0) := by
            rw [if_pos ho]
            have hm0 : 0 ≤ (if IsMixed a b x y z then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
          calc
            L x y z = L x y z * 1 := by ring
            _ ≤ L x y z * ((if IsMixed a b x y z then (1 : ℝ) else 0)
                + (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)) :=
                  mul_le_mul_of_nonneg_left hpos (hL.1 x y z)
    · rw [if_neg hx]
      apply mul_nonneg (hL.1 x y z)
      split_ifs <;> norm_num
  have hsum_le : (∑ x : Fin q, if ¬ inCube a b x then (1 - L x x x) else 0)
      ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * ((if IsMixed a b x y z then (1 : ℝ) else 0)
            + (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)) := by
    calc
      (∑ x : Fin q, if ¬ inCube a b x then (1 - L x x x) else 0)
          = ∑ x : Fin q, if ¬ inCube a b x then
              (∑ y : Fin q, ∑ z : Fin q,
                if y = x ∧ z = x then (0 : ℝ) else L x y z) else 0 := by
              apply Finset.sum_congr rfl; intro x _
              by_cases hx : ¬ inCube a b x <;> simp [hx, hrow x]
      _ = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            (if ¬ inCube a b x then
              (if y = x ∧ z = x then (0 : ℝ) else L x y z) else 0) := by
              apply Finset.sum_congr rfl; intro x _
              by_cases hx : ¬ inCube a b x <;> simp [hx]
      _ ≤ _ := by
              apply Finset.sum_le_sum; intro x _
              apply Finset.sum_le_sum; intro y _
              apply Finset.sum_le_sum; intro z _
              exact hpt x y z
  have htotal : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if IsMixed a b x y z then (1 : ℝ) else 0)
          + (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)))
      = mixedMass L a b + outsideNonconstantMass L a b := by
    unfold mixedMass outsideNonconstantMass IsMixed IsOutsideNonconstant
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp
  rw [← htotal]
  exact hsum_le

lemma parity_l1_bound {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b a0 b0 : Fin q} (hab : a ≠ b) (hne : a0 ≠ b0)
    {T : Finset Cube3} (hsub : cubeSupport L a b ⊆ T) (hpar : IsParity T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : mixedMass L a b + outsideNonconstantMass L a b ≤ ε)
    (hHalf : ∀ x y z : Fin q,
      identityMixture a0 (oneHot b0) x y z = 1 / 2
        ↔ ∃ u ∈ T, (x, y, z) = cubePoint a b u)
    (hOne : ∀ x y z : Fin q,
      identityMixture a0 (oneHot b0) x y z = 1
        ↔ x = y ∧ y = z ∧ ¬ inCube a b x) :
    l1Dist L (identityMixture a0 (oneHot b0))
      ≤ 10 * ε := by
  classical
  let M : Fin q → Fin q → Fin q → ℝ := identityMixture a0 (oneHot b0)
  have hs : mixedMass L a b ≤ ε := by
    have hs' := outsideNonconstantMass_nonneg L hL.1 a b
    linarith
  have hpoint : ∀ x y z : Fin q,
      |L x y z - M x y z|
        ≤ (if M x y z = 1 / 2 then 2 * ε
            else if M x y z = 1 then 1 - L x x x
            else L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
              + L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)) := by
    intro x y z
    by_cases hhalf : M x y z = 1 / 2
    · rw [if_pos hhalf, hhalf]
      rcases (hHalf x y z).mp hhalf with ⟨u, huT, htup⟩
      have hx : x = (cubePoint a b u).1 := by
        have := congrArg (fun p : Fin q × Fin q × Fin q => p.1) htup
        simpa using this
      have hy : y = (cubePoint a b u).2.1 := by
        have := congrArg (fun p : Fin q × Fin q × Fin q => p.2.1) htup
        simpa using this
      have hz : z = (cubePoint a b u).2.2 := by
        have := congrArg (fun p : Fin q × Fin q × Fin q => p.2.2) htup
        simpa using this
      have hmass := parity_vertex_mass_bounds hL hab hsub hpar hs huT
      have hm_eq : L x y z = cubeMassAt L a b u := by
        rw [hx, hy, hz]
        rfl
      simp only [cubeMassAt] at hmass
      rw [hm_eq, abs_le]
      constructor
      · dsimp [cubeMassAt]
        linarith
      · dsimp [cubeMassAt]
        linarith
    · rw [if_neg hhalf]
      by_cases hone : M x y z = 1
      · rw [if_pos hone]
        rcases (hOne x y z).mp hone with ⟨hxy, hyz, hnc⟩
        subst y
        subst z
        have hdiag_le := diagonal_le_one hL x
        rw [hone, abs_of_nonpos (by linarith)]
        linarith
      · rw [if_neg hone]
        have hval := identityMixture_oneHot_val_cases hne x y z
        have hzero : M x y z = 0 := by
          rcases hval with h0 | h1 | h2
          · exact h0
          · exact (hhalf h1).elim
          · exact (hone h2).elim
        have hrest : L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
            + L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)
            = L x y z := by
          by_cases hL0 : L x y z = 0
          · simp [hL0]
          · have hpos : 0 < L x y z := lt_of_le_of_ne (hL.1 x y z) (Ne.symm hL0)
            by_cases hmix : IsMixed a b x y z
            · rw [if_pos hmix]
              have houtfalse : ¬ IsOutsideNonconstant a b x y z := by
                rintro ⟨hx, hy, hz, hdg⟩
                rcases hmix.1 with hx' | hy' | hz'
                · exact hx hx'
                · exact hy hy'
                · exact hz hz'
              rw [if_neg houtfalse, mul_one, mul_zero, add_zero]
            · rw [if_neg hmix]
              by_cases hout : IsOutsideNonconstant a b x y z
              · rw [if_pos hout]; ring
              · rw [if_neg hout]
                exfalso
                have hsome : inCube a b x ∨ inCube a b y ∨ inCube a b z := by
                  by_contra hn
                  apply hout
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro hx; exact hn (Or.inl hx)
                  · intro hy; exact hn (Or.inr (Or.inl hy))
                  · intro hz; exact hn (Or.inr (Or.inr hz))
                  · intro hdg
                    have hM1 : M x y z = 1 := by
                      rw [hOne]
                      exact ⟨hdg.1, hdg.2, fun hx => hn (Or.inl hx)⟩
                    exact hone hM1
                have hallcube : inCube a b x ∧ inCube a b y ∧ inCube a b z := by
                  by_contra hn
                  exact hmix ⟨hsome, hn⟩
                let u : Cube3 :=
                  (bitOfLabel a b x, bitOfLabel a b y, bitOfLabel a b z)
                have hxbit : bitLabel a b (bitOfLabel a b x) = x :=
                  bitLabel_bitOfLabel hab hallcube.1
                have hybit : bitLabel a b (bitOfLabel a b y) = y :=
                  bitLabel_bitOfLabel hab hallcube.2.1
                have hzbit : bitLabel a b (bitOfLabel a b z) = z :=
                  bitLabel_bitOfLabel hab hallcube.2.2
                have hpointu : cubePoint a b u = (x, y, z) := by
                  dsimp [u, cubePoint]
                  rw [hxbit, hybit, hzbit]
                have huT : u ∈ T := by
                  apply hsub
                  rw [mem_cubeSupport, hpointu]
                  exact hpos
                have hHalfM : M x y z = 1 / 2 := by
                  apply (hHalf x y z).mpr
                  exact ⟨u, huT, hpointu.symm⟩
                exact hhalf hHalfM
        rw [hzero, sub_zero, abs_of_nonneg (hL.1 x y z)]
        exact le_of_eq hrest.symm
  have hsum_point := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
    (fun x _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
      (fun y _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
        (fun z _ => hpoint x y z)))
  have hR : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      (if M x y z = 1 / 2 then 2 * ε
        else if M x y z = 1 then 1 - L x x x
        else L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
          + L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)))
      ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          ((if M x y z = 1 / 2 then 2 * ε else 0)
            + (if M x y z = 1 then 1 - L x x x else 0)
            + (L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
              + L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)))) := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro z _
    split_ifs <;> first | linarith [hL.1 x y z] | linarith
  have hP : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      (if M x y z = 1 / 2 then 2 * ε else 0))
      ≤ 8 * ε := by
    let S : Finset (Fin q × Fin q × Fin q) :=
      T.image (fun u : Cube3 => cubePoint a b u)
    have hcardS : S.card = 4 := by
      dsimp [S]
      rw [Finset.card_image_of_injective _ (cubePoint_injective hab)]
      exact isParity_card hpar
    have hmeasure : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        (if M x y z = 1 / 2 then 2 * ε else 0))
        ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            (if (x, y, z) ∈ S then 2 * ε else 0) := by
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro y _
      apply Finset.sum_le_sum; intro z _
      by_cases hh : M x y z = 1 / 2
      · rw [if_pos hh]
        rcases (hHalf x y z).mp hh with ⟨u, huT, hpoint⟩
        have hs : (x, y, z) ∈ S := Finset.mem_image.mpr ⟨u, huT, hpoint.symm⟩
        rw [if_pos hs]
      · rw [if_neg hh]
        split_ifs <;> simp [hε]
    have hPcard : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        (if (x, y, z) ∈ S then 2 * ε else 0))
        = (S.card : ℝ) * (2 * ε) := by
      have hflat : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          (if (x, y, z) ∈ S then 2 * ε else 0))
          = ∑ p : Fin q × Fin q × Fin q, (if p ∈ S then 2 * ε else 0) := by
        symm
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x _
        rw [Fintype.sum_prod_type]
      rw [hflat]
      calc
        (∑ p : Fin q × Fin q × Fin q, (if p ∈ S then 2 * ε else 0))
            = ∑ p ∈ S, 2 * ε := by
              simpa using (Finset.sum_ite_mem
                (Finset.univ : Finset (Fin q × Fin q × Fin q)) S
                (fun _ : Fin q × Fin q × Fin q => 2 * ε))
        _ = (S.card : ℝ) * (2 * ε) := by simp
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          (if M x y z = 1 / 2 then 2 * ε else 0))
          ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              (if (x, y, z) ∈ S then 2 * ε else 0) := hmeasure
      _ = (S.card : ℝ) * (2 * ε) := hPcard
      _ = 8 * ε := by rw [hcardS]; ring
  have hQ : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      (if M x y z = 1 then 1 - L x x x else 0))
      ≤ mixedMass L a b + outsideNonconstantMass L a b := by
    have hQeq : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        (if M x y z = 1 then 1 - L x x x else 0))
        = ∑ x : Fin q, if ¬ inCube a b x then (1 - L x x x) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : ¬ inCube a b x
      · rw [if_pos hx]
        have hinner : ∀ y z : Fin q,
            (if M x y z = 1 then 1 - L x x x else 0)
              = (if y = x ∧ z = x then 1 - L x x x else 0) := by
          intro y z
          by_cases hg : y = x ∧ z = x
          · rcases hg with ⟨hyx, hzx⟩
            subst y
            subst z
            have hM1 : M x x x = 1 := (hOne x x x).mpr ⟨rfl, rfl, hx⟩
            rw [if_pos hM1, if_pos ⟨rfl, rfl⟩]
          · have hMn : M x y z ≠ 1 := by
              intro hm
              rcases (hOne x y z).mp hm with ⟨hyx, hzy, _⟩
              exact hg ⟨hyx.symm, hzy.symm.trans hyx.symm⟩
            rw [if_neg hMn, if_neg hg]
        calc
          (∑ y : Fin q, ∑ z : Fin q,
              (if M x y z = 1 then 1 - L x x x else 0))
              = ∑ y : Fin q, ∑ z : Fin q,
                  (if y = x ∧ z = x then 1 - L x x x else 0) := by
                    apply Finset.sum_congr rfl; intro y _
                    apply Finset.sum_congr rfl; intro z _
                    exact hinner y z
          _ = 1 - L x x x := by
                calc
                  (∑ y : Fin q, ∑ z : Fin q,
                      (if y = x ∧ z = x then 1 - L x x x else 0))
                      = ∑ y : Fin q, if y = x then 1 - L x x x else 0 := by
                        apply Finset.sum_congr rfl; intro y _
                        by_cases hy : y = x
                        · subst y; simp
                        · simp [hy]
                  _ = 1 - L x x x := by simp
      · rw [if_neg hx]
        apply Finset.sum_eq_zero; intro y _
        apply Finset.sum_eq_zero; intro z _
        have hMn : M x y z ≠ 1 := by
          intro hm
          exact hx ((hOne x y z).mp hm).2.2
        rw [if_neg hMn]
    rw [hQeq]
    exact sum_outside_diagonal_defect_le hL a b
  have hlast : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      (L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
        + L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)))
      = mixedMass L a b + outsideNonconstantMass L a b := by
    simp_rw [Finset.sum_add_distrib]
    rw [sum_mul_isMixed_eq_mixedMass, sum_mul_isOutsideNonconstant_eq_outsideNonconstantMass]
  have htotal := hsum_point
  have hdecomp : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      ((if M x y z = 1 / 2 then 2 * ε else 0)
        + (if M x y z = 1 then 1 - L x x x else 0)
        + (L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0)
          + L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0))))
      = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          (if M x y z = 1 / 2 then 2 * ε else 0))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          (if M x y z = 1 then 1 - L x x x else 0))
        + (mixedMass L a b + outsideNonconstantMass L a b) := by
    simp_rw [Finset.sum_add_distrib]
    rw [sum_mul_isMixed_eq_mixedMass,
      sum_mul_isOutsideNonconstant_eq_outsideNonconstantMass]
  have hl1 : l1Dist L M = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      |L x y z - M x y z| := rfl
  rw [hl1]
  nlinarith [hsum_point, hR, hP, hQ, hsmall, hdecomp, htotal]

theorem transposition_near_identityMixture_of_charge_le
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) (hI : Irreducible L)
    {a b : Fin q} (hab : a ≠ b) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 3)
    (hC : charge L (Equiv.swap a b) ≤ 3 + ε) :
    ∃ a0 b0 : Fin q, ((a0 = a ∧ b0 = b) ∨ (a0 = b ∧ b0 = a))
      ∧ l1Dist L (identityMixture a0 (oneHot b0))
          ≤ 10 * ε := by
  classical
  rcases cubeSupport_parity_of_charge_le hL hI hab hε hC with ⟨T, hsub, hpar⟩
  rcases parity_charge_three_center T hpar with ⟨v, hv, hallow⟩
  have hQ := charge_swap_ge_three_add_mixed_add_two_outside_of_allowed
    hL hab hv hsub hallow
  have hsp := outsideNonconstantMass_nonneg L hL.1 a b
  have hsmall : mixedMass L a b + outsideNonconstantMass L a b ≤ ε := by
    linarith
  rcases parity_odd_antipode_iff hpar with hodd | heven
  · refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, ?_⟩
    have hHalf : ∀ x y z : Fin q,
        identityMixture a (oneHot b) x y z = 1 / 2
          ↔ ∃ u ∈ T, (x, y, z) = cubePoint a b u := by
      intro x y z
      rw [identityMixture_oneHot_eq_half_iff hab]
      constructor
      · rintro ⟨u, hu, ht⟩
        exact ⟨u, (hodd u).mp hu, ht⟩
      · rintro ⟨u, huT, ht⟩
        exact ⟨u, (hodd u).mpr huT, ht⟩
    have hOne : ∀ x y z : Fin q,
        identityMixture a (oneHot b) x y z = 1
          ↔ x = y ∧ y = z ∧ ¬ inCube a b x := by
      intro x y z
      exact identityMixture_oneHot_eq_one_iff hab x y z
    exact parity_l1_bound hL hab hab hsub hpar hε0 hsmall hHalf hOne
  · refine ⟨b, a, Or.inr ⟨rfl, rfl⟩, ?_⟩
    have hne : b ≠ a := Ne.symm hab
    have hHalf : ∀ x y z : Fin q,
        identityMixture b (oneHot a) x y z = 1 / 2
          ↔ ∃ u ∈ T, (x, y, z) = cubePoint a b u := by
      intro x y z
      rw [identityMixture_oneHot_eq_half_iff hne]
      constructor
      · rintro ⟨u, hu, ht⟩
        refine ⟨antipode u, (heven u).mp hu, ?_⟩
        rw [cubePoint_swap_eq_antipode] at ht
        exact ht
      · rintro ⟨u, huT, ht⟩
        refine ⟨antipode u, (heven (antipode u)).mpr ?_, ?_⟩
        · simpa [antipode_involutive] using huT
        · rw [cubePoint_swap_eq_antipode, antipode_involutive]
          exact ht
    have hOne : ∀ x y z : Fin q,
        identityMixture b (oneHot a) x y z = 1
          ↔ x = y ∧ y = z ∧ ¬ inCube a b x := by
      intro x y z
      rw [identityMixture_oneHot_eq_one_iff hne]
      have hcin : inCube b a x ↔ inCube a b x := by simp [inCube, or_comm]
      constructor
      · rintro ⟨hxy, hyz, hn⟩
        exact ⟨hxy, hyz, fun h => hn (hcin.mpr h)⟩
      · rintro ⟨hxy, hyz, hn⟩
        exact ⟨hxy, hyz, fun h => hn (hcin.mp h)⟩
    exact parity_l1_bound hL hab hne hsub hpar hε0 hsmall hHalf hOne

end UniformTuran
