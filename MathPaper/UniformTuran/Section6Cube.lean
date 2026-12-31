import MathPaper.UniformTuran.Section6Coupling

/-!
# The cube analysis for a transposition

For `σ = Equiv.swap a b` (with `a ≠ b`), this file introduces the mass
quantities used in the proof of Lemma `lem:irreducible` for the transposition
case: the cube mass `K`, the mixed mass `s`, the non-constant outside mass
`s'`, and the cube-coordinate multiplicity `u` on mixed triples.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {q : ℕ}

/-- Whether a label belongs to the two-point cube `{a,b}`. -/
def inCube (a b x : Fin q) : Prop := x = a ∨ x = b

/-- Mass of the cube `{a,b}³`. -/
noncomputable def cubeMass (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℝ) else 0)

/-- Mass of mixed triples (at least one cube coordinate and not all cube). -/
noncomputable def mixedMass (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
        ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)) then (1 : ℝ) else 0)

/-- Multiplicity of cube coordinates on mixed triples. -/
noncomputable def cubeCoordMultiplicity (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
        ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
      then (((if inCube a b x then (1 : ℕ) else 0)
        + (if inCube a b y then (1 : ℕ) else 0)
        + (if inCube a b z then (1 : ℕ) else 0) : ℕ) : ℝ)
      else 0)

/-- Mass of triples lying entirely outside the cube which are not constant. -/
noncomputable def outsideNonconstantMass
    (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
        ∧ ¬ (x = y ∧ y = z)) then (1 : ℝ) else 0)

lemma cubeCoordMultiplicity_le_two_mul_mixedMass
    (L : Fin q → Fin q → Fin q → ℝ) (hL : ∀ x y z, 0 ≤ L x y z)
    (a b : Fin q) :
    cubeCoordMultiplicity L a b ≤ 2 * mixedMass L a b := by
  classical
  unfold cubeCoordMultiplicity mixedMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hm : (inCube a b x ∨ inCube a b y ∨ inCube a b z)
      ∧ (inCube a b x → inCube a b y → ¬ inCube a b z)
  · have hnot : ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z) := by
      rintro ⟨hx, hy, hz⟩
      exact hm.2 hx hy hz
    have hcond : (inCube a b x ∨ inCube a b y ∨ inCube a b z)
        ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z) := ⟨hm.1, hnot⟩
    have hcnt : ((if inCube a b x then (1 : ℕ) else 0)
        + (if inCube a b y then (1 : ℕ) else 0)
        + (if inCube a b z then (1 : ℕ) else 0)) ≤ 2 := by
      by_cases hx : inCube a b x <;> by_cases hy : inCube a b y <;>
        by_cases hz : inCube a b z <;> simp_all
    have hcntR : (((if inCube a b x then (1 : ℕ) else 0)
        + (if inCube a b y then (1 : ℕ) else 0)
        + (if inCube a b z then (1 : ℕ) else 0) : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast hcnt
    simp only [hcond, if_true]
    calc
      L x y z * (((if inCube a b x then (1 : ℕ) else 0)
          + (if inCube a b y then (1 : ℕ) else 0)
          + (if inCube a b z then (1 : ℕ) else 0) : ℕ) : ℝ)
          ≤ L x y z * 2 := mul_le_mul_of_nonneg_left hcntR (hL x y z)
      _ = 2 * (L x y z * 1) := by ring
  · simp [hm]

lemma pointwise_three_mul_cube_indicator (a b x y z : Fin q) :
    3 * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℝ) else 0)
      + (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
            ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
          then (((if inCube a b x then (1 : ℕ) else 0)
            + (if inCube a b y then (1 : ℕ) else 0)
            + (if inCube a b z then (1 : ℕ) else 0) : ℕ) : ℝ)
          else 0)
      = (if inCube a b x then (1 : ℝ) else 0)
        + (if inCube a b y then (1 : ℝ) else 0)
        + (if inCube a b z then (1 : ℝ) else 0) := by
  classical
  by_cases hx : inCube a b x <;> by_cases hy : inCube a b y <;>
    by_cases hz : inCube a b z <;> simp [hx, hy, hz] <;> norm_num

lemma three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) :
    3 * cubeMass L a b + cubeCoordMultiplicity L a b = 6 := by
  classical
  have hba : b ≠ a := fun h => hab h.symm
  have h3 : 3 * cubeMass L a b
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          3 * (L x y z * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
            then (1 : ℝ) else 0)) := by
    unfold cubeMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
  have hcomb : 3 * cubeMass L a b + cubeCoordMultiplicity L a b
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * ((if inCube a b x then (1 : ℝ) else 0)
            + (if inCube a b y then (1 : ℝ) else 0)
            + (if inCube a b z then (1 : ℝ) else 0)) := by
    rw [h3]
    unfold cubeCoordMultiplicity
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    have hp := pointwise_three_mul_cube_indicator a b x y z
    calc
      3 * (L x y z * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
          then (1 : ℝ) else 0))
          + L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
              ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
            then (((if inCube a b x then (1 : ℕ) else 0)
              + (if inCube a b y then (1 : ℕ) else 0)
              + (if inCube a b z then (1 : ℕ) else 0) : ℕ) : ℝ)
            else 0)
          = L x y z * (3 * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
              then (1 : ℝ) else 0)
            + (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
              ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
              then (((if inCube a b x then (1 : ℕ) else 0)
                + (if inCube a b y then (1 : ℕ) else 0)
                + (if inCube a b z then (1 : ℕ) else 0) : ℕ) : ℝ)
              else 0)) := by ring
      _ = L x y z * ((if inCube a b x then (1 : ℝ) else 0)
            + (if inCube a b y then (1 : ℝ) else 0)
            + (if inCube a b z then (1 : ℝ) else 0)) := by rw [hp]
  have hSx : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if inCube a b x then (1 : ℝ) else 0)) = 2 := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if inCube a b x then (1 : ℝ) else 0))
          = ∑ x : Fin q, (if inCube a b x then (1 : ℝ) else 0)
              * (∑ y : Fin q, ∑ z : Fin q, L x y z) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z _
            ring
      _ = ∑ x : Fin q, (if inCube a b x then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hL.2.1 x, mul_one]
      _ = 2 := by
            have hsum : (∑ x : Fin q, (if inCube a b x then (1 : ℝ) else 0))
                = (∑ x : Fin q, (if x = a then (1 : ℝ) else 0))
                  + (∑ x : Fin q, (if x = b then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro x _
              unfold inCube
              by_cases hxa : x = a <;> by_cases hxb : x = b <;>
                simp [hxa, hxb, hab, hba]
            rw [hsum]
            simp [hab]
            norm_num
  have hSy : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if inCube a b y then (1 : ℝ) else 0)) = 2 := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if inCube a b y then (1 : ℝ) else 0))
          = ∑ y : Fin q, (if inCube a b y then (1 : ℝ) else 0)
              * (∑ x : Fin q, ∑ z : Fin q, L x y z) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro z _
            ring
      _ = ∑ y : Fin q, (if inCube a b y then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [hL.2.2.1 y, mul_one]
      _ = 2 := by
            have hsum : (∑ y : Fin q, (if inCube a b y then (1 : ℝ) else 0))
                = (∑ y : Fin q, (if y = a then (1 : ℝ) else 0))
                  + (∑ y : Fin q, (if y = b then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro y _
              unfold inCube
              by_cases hya : y = a <;> by_cases hyb : y = b <;>
                simp [hya, hyb, hab, hba]
            rw [hsum]
            simp [hab]
            norm_num
  have hSz : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if inCube a b z then (1 : ℝ) else 0)) = 2 := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if inCube a b z then (1 : ℝ) else 0))
          = ∑ z : Fin q, (if inCube a b z then (1 : ℝ) else 0)
              * (∑ x : Fin q, ∑ y : Fin q, L x y z) := by
            calc
              (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
                  L x y z * (if inCube a b z then (1 : ℝ) else 0))
                  = ∑ x : Fin q, ∑ z : Fin q, ∑ y : Fin q,
                      L x y z * (if inCube a b z then (1 : ℝ) else 0) := by
                    apply Finset.sum_congr rfl
                    intro x _
                    rw [Finset.sum_comm]
              _ = ∑ z : Fin q, ∑ x : Fin q, ∑ y : Fin q,
                      L x y z * (if inCube a b z then (1 : ℝ) else 0) := by
                    rw [Finset.sum_comm]
              _ = ∑ z : Fin q, (if inCube a b z then (1 : ℝ) else 0)
                      * (∑ x : Fin q, ∑ y : Fin q, L x y z) := by
                    apply Finset.sum_congr rfl
                    intro z _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro x _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro y _
                    ring
      _ = ∑ z : Fin q, (if inCube a b z then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro z _
            rw [hL.2.2.2 z, mul_one]
      _ = 2 := by
            have hsum : (∑ z : Fin q, (if inCube a b z then (1 : ℝ) else 0))
                = (∑ z : Fin q, (if z = a then (1 : ℝ) else 0))
                  + (∑ z : Fin q, (if z = b then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro z _
              unfold inCube
              by_cases hza : z = a <;> by_cases hzb : z = b <;>
                simp [hza, hzb, hab, hba]
            rw [hsum]
            simp [hab]
            norm_num
  rw [hcomb]
  calc
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if inCube a b x then (1 : ℝ) else 0)
          + (if inCube a b y then (1 : ℝ) else 0)
          + (if inCube a b z then (1 : ℝ) else 0)))
        = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (if inCube a b x then (1 : ℝ) else 0))
            + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (if inCube a b y then (1 : ℝ) else 0))
            + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (if inCube a b z then (1 : ℝ) else 0)) := by
          simp only [mul_add, Finset.sum_add_distrib]
    _ = 6 := by rw [hSx, hSy, hSz]; norm_num

lemma swap_ne_self_of_inCube {a b x : Fin q} (hab : a ≠ b) (hx : inCube a b x) :
    Equiv.swap a b x ≠ x := by
  rcases hx with rfl | rfl
  · rw [Equiv.swap_apply_left]
    exact hab.symm
  · rw [Equiv.swap_apply_right]
    exact hab

lemma swap_eq_self_of_not_inCube {a b x : Fin q} (hx : ¬ inCube a b x) :
    Equiv.swap a b x = x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; exact hx (Or.inl h)
  · intro h; exact hx (Or.inr h)

lemma violation_swap_ge_one_of_cube {a b x y z : Fin q} (hab : a ≠ b)
    (hx : inCube a b x) (hy : inCube a b y) (hz : inCube a b z) :
    1 ≤ violation (Equiv.swap a b) x y z := by
  by_contra h
  have h0 : violation (Equiv.swap a b) x y z = 0 := by omega
  rcases (violation_eq_zero_iff (Equiv.swap a b) x y z).mp h0 with ⟨hxy, hyz, hzx⟩
  have hxeq : x = Equiv.swap a b x := hxy.trans (hyz.trans hzx)
  exact swap_ne_self_of_inCube hab hx hxeq.symm

lemma violation_swap_ge_two_of_outside_nonconstant {a b x y z : Fin q}
    (hx : ¬ inCube a b x) (hy : ¬ inCube a b y) (hz : ¬ inCube a b z)
    (hnc : ¬ (x = y ∧ y = z)) :
    2 ≤ violation (Equiv.swap a b) x y z := by
  have hσx := swap_eq_self_of_not_inCube hx
  have hσy := swap_eq_self_of_not_inCube hy
  have hσz := swap_eq_self_of_not_inCube hz
  by_contra h
  have hle : violation (Equiv.swap a b) x y z ≤ 1 := by omega
  unfold violation at hle
  rw [hσx] at hle
  by_cases hxy : x = y
  · by_cases hyz : y = z
    · exact hnc ⟨hxy, hyz⟩
    · rw [if_pos hxy, if_neg hyz] at hle
      split_ifs at hle <;> omega
  · rw [if_neg hxy] at hle
    split_ifs at hle <;> omega

lemma inCube_swap_of_inCube {a b x : Fin q} (hx : inCube a b x) :
    inCube a b (Equiv.swap a b x) := by
  rcases hx with rfl | rfl
  · rw [Equiv.swap_apply_left]
    exact Or.inr rfl
  · rw [Equiv.swap_apply_right]
    exact Or.inl rfl

lemma violation_swap_le_one_cases {a b x y z : Fin q}
    (hle : violation (Equiv.swap a b) x y z ≤ 1) :
    (inCube a b x ∧ inCube a b y ∧ inCube a b z)
      ∨ (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
          ∧ x = y ∧ y = z) := by
  classical
  have key : ∀ {u v w : Fin q}, violation (Equiv.swap a b) u v w ≤ 1 →
      u = v → v = w → ((inCube a b u ∧ inCube a b v ∧ inCube a b w)
        ∨ (¬ inCube a b u ∧ ¬ inCube a b v ∧ ¬ inCube a b w ∧ u = v ∧ v = w)) := by
    intro u v w hle huv hvw
    by_cases hu : inCube a b u
    · left
      refine ⟨hu, ?_, ?_⟩
      · simpa [huv] using hu
      · simpa [huv, hvw] using hu
    · right
      have hv : ¬ inCube a b v := by simpa [huv] using hu
      have hw : ¬ inCube a b w := by simpa [hvw] using hv
      exact ⟨hu, hv, hw, huv, hvw⟩
  by_cases hxy : x = y
  · by_cases hyz : y = z
    · exact key hle hxy hyz
    · have hzx : z = Equiv.swap a b x := by
        by_contra hzx
        have hbad := hle
        unfold violation at hbad
        rw [if_pos hxy, if_neg hyz, if_neg hzx] at hbad
        norm_num at hbad
      by_cases hx : inCube a b x
      · left
        have hy : inCube a b y := by simpa [hxy] using hx
        have hz : inCube a b z := by
          rw [hzx]
          exact inCube_swap_of_inCube hx
        exact ⟨hx, hy, hz⟩
      · right
        have hy : ¬ inCube a b y := by simpa [hxy] using hx
        have hz : ¬ inCube a b z := by
          rw [hzx, swap_eq_self_of_not_inCube hx]
          exact hx
        have hzx_eq : z = x := by
          simpa [swap_eq_self_of_not_inCube hx] using hzx
        exact (hyz (hxy.symm.trans hzx_eq.symm)).elim
  · have hyz : y = z := by
      by_contra hyz
      have hbad := hle
      unfold violation at hbad
      rw [if_neg hxy, if_neg hyz] at hbad
      have hzxlt : violation (Equiv.swap a b) x y z = 2 := by
        unfold violation
        rw [if_neg hxy, if_neg hyz]
        omega
      omega
    have hzx : z = Equiv.swap a b x := by
      by_contra hzx
      have hbad := hle
      unfold violation at hbad
      rw [if_neg hxy, if_pos hyz, if_neg hzx] at hbad
      norm_num at hbad
    by_cases hz : inCube a b z
    · left
      have hy : inCube a b y := by simpa [← hyz] using hz
      have hx : inCube a b x := by
        have hz' : inCube a b (Equiv.swap a b z) := inCube_swap_of_inCube hz
        have hσz : Equiv.swap a b z = x := by
          have hσ2 : Equiv.swap a b (Equiv.swap a b x) = x := by
            by_cases hx1 : x = a
            · subst x
              rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
            · by_cases hx2 : x = b
              · subst x
                rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
              · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                    Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          rw [hzx, hσ2]
        rwa [hσz] at hz'
      exact ⟨hx, hy, hz⟩
    · have hσz : Equiv.swap a b z = x := by
        have hσ2 : Equiv.swap a b (Equiv.swap a b x) = x := by
          by_cases hx1 : x = a
          · subst x
            rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
          · by_cases hx2 : x = b
            · subst x
              rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                  Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        rw [hzx, hσ2]
      have hzx_eq : z = x := by
        simpa [swap_eq_self_of_not_inCube hz] using hσz
      exact (hxy (hyz.trans hzx_eq).symm).elim
lemma violation_swap_ge_two_of_mixed {a b x y z : Fin q} (hab : a ≠ b)
    (hmix : (inCube a b x ∨ inCube a b y ∨ inCube a b z)
      ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)) :
    2 ≤ violation (Equiv.swap a b) x y z := by
  by_contra h
  have hle : violation (Equiv.swap a b) x y z ≤ 1 := by omega
  rcases violation_swap_le_one_cases hle with hall | hout
  · exact hmix.2 hall
  · rcases hmix.1 with hx | hy | hz
    · exact hout.1 hx
    · exact hout.2.1 hy
    · exact hout.2.2.1 hz

lemma violation_swap_ge_cube_terms {a b x y z : Fin q} (hab : a ≠ b) :
    (if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then (1 : ℕ) else 0)
      + 2 * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
            ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)) then (1 : ℕ) else 0)
      + 2 * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (x = y ∧ y = z)) then (1 : ℕ) else 0)
      ≤ violation (Equiv.swap a b) x y z := by
  classical
  by_cases hcube : inCube a b x ∧ inCube a b y ∧ inCube a b z
  · have hnotmix : ¬ ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
        ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)) := by
      intro h; exact h.2 hcube
    have hnotout : ¬ (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
        ∧ ¬ (x = y ∧ y = z)) := by
      intro h; exact h.1 hcube.1
    rw [if_pos hcube, if_neg hnotmix, if_neg hnotout]
    simpa using violation_swap_ge_one_of_cube hab hcube.1 hcube.2.1 hcube.2.2
  · by_cases hsome : inCube a b x ∨ inCube a b y ∨ inCube a b z
    · have hmix : (inCube a b x ∨ inCube a b y ∨ inCube a b z)
          ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z) := ⟨hsome, hcube⟩
      have hnotout : ¬ (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
          ∧ ¬ (x = y ∧ y = z)) := by
        intro h
        rcases hsome with hx | hy | hz
        · exact h.1 hx
        · exact h.2.1 hy
        · exact h.2.2.1 hz
      rw [if_neg hcube, if_pos hmix, if_neg hnotout]
      have hv := violation_swap_ge_two_of_mixed hab hmix
      simpa using hv
    · have hnx : ¬ inCube a b x := fun hx => hsome (Or.inl hx)
      have hny : ¬ inCube a b y := fun hy => hsome (Or.inr (Or.inl hy))
      have hnz : ¬ inCube a b z := fun hz => hsome (Or.inr (Or.inr hz))
      have hnotmix : ¬ ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
          ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)) := by
        intro h; exact hsome h.1
      by_cases hconst : x = y ∧ y = z
      · have hnotout : ¬ (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (x = y ∧ y = z)) := by
          intro h; exact h.2.2.2 hconst
        rw [if_neg hcube, if_neg hnotmix, if_neg hnotout]
        omega
      · have hout : ¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (x = y ∧ y = z) := ⟨hnx, hny, hnz, hconst⟩
        rw [if_neg hcube, if_neg hnotmix, if_pos hout]
        have hv := violation_swap_ge_two_of_outside_nonconstant hnx hny hnz hconst
        simpa using hv

theorem charge_swap_ge_cube_terms {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) :
    cubeMass L a b + 2 * mixedMass L a b
      + 2 * outsideNonconstantMass L a b
      ≤ charge L (Equiv.swap a b) := by
  classical
  have h2mixed : 2 * mixedMass L a b
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          2 * (L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
            ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
            then (1 : ℝ) else 0)) := by
    unfold mixedMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
  have h2outside : 2 * outsideNonconstantMass L a b
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          2 * (L x y z * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (x = y ∧ y = z)) then (1 : ℝ) else 0)) := by
    unfold outsideNonconstantMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
  rw [h2mixed, h2outside]
  unfold cubeMass charge
  have hcombine : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
          then (1 : ℝ) else 0))
      + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          2 * (L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
            ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
            then (1 : ℝ) else 0)))
      + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          2 * (L x y z * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (x = y ∧ y = z)) then (1 : ℝ) else 0)))
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          (L x y z * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
            then (1 : ℝ) else 0)
          + 2 * (L x y z * (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
            ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
            then (1 : ℝ) else 0))
          + 2 * (L x y z * (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
            ∧ ¬ (x = y ∧ y = z)) then (1 : ℝ) else 0))) := by
    simp_rw [← Finset.sum_add_distrib]
  rw [hcombine]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro z _
  let I1 : ℕ := if (inCube a b x ∧ inCube a b y ∧ inCube a b z) then 1 else 0
  let I2 : ℕ := if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
    ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)) then 1 else 0
  let I3 : ℕ := if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
    ∧ ¬ (x = y ∧ y = z)) then 1 else 0
  have hvI : I1 + 2 * I2 + 2 * I3 ≤ violation (Equiv.swap a b) x y z := by
    simpa [I1, I2, I3] using violation_swap_ge_cube_terms hab (x := x) (y := y) (z := z)
  have hvR : (I1 : ℝ) + 2 * (I2 : ℝ) + 2 * (I3 : ℝ)
      ≤ (violation (Equiv.swap a b) x y z : ℝ) := by exact_mod_cast hvI
  have hI1 : (I1 : ℝ) = (if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
      then (1 : ℝ) else 0) := by dsimp [I1]; split_ifs <;> norm_num
  have hI2 : (I2 : ℝ) = (if ((inCube a b x ∨ inCube a b y ∨ inCube a b z)
    ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z))
      then (1 : ℝ) else 0) := by dsimp [I2]; split_ifs <;> norm_num
  have hI3 : (I3 : ℝ) = (if (¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
    ∧ ¬ (x = y ∧ y = z)) then (1 : ℝ) else 0) := by dsimp [I3]; split_ifs <;> norm_num
  rw [← hI1, ← hI2, ← hI3]
  calc
    L x y z * (I1 : ℝ) + 2 * (L x y z * (I2 : ℝ))
        + 2 * (L x y z * (I3 : ℝ))
        = L x y z * ((I1 : ℝ) + 2 * (I2 : ℝ) + 2 * (I3 : ℝ)) := by ring
    _ ≤ L x y z * (violation (Equiv.swap a b) x y z : ℝ) :=
        mul_le_mul_of_nonneg_left hvR (hL.1 x y z)

lemma row_charge_ge_one {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    {σ : Equiv.Perm (Fin q)} {x : Fin q}
    (hrow : ∀ y z : Fin q, L x y z ≠ 0 → 1 ≤ violation σ x y z) :
    1 ≤ ∑ y : Fin q, ∑ z : Fin q, L x y z * (violation σ x y z : ℝ) := by
  calc
    1 = ∑ y : Fin q, ∑ z : Fin q, L x y z := (hL.2.1 x).symm
    _ ≤ ∑ y : Fin q, ∑ z : Fin q, L x y z * (violation σ x y z : ℝ) := by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      by_cases hzero : L x y z = 0
      · simp [hzero]
      · have hv : (1 : ℝ) ≤ (violation σ x y z : ℝ) := by
          exact_mod_cast hrow y z hzero
        calc
          L x y z = L x y z * 1 := by ring
          _ ≤ L x y z * (violation σ x y z : ℝ) :=
            mul_le_mul_of_nonneg_left hv (hL.1 x y z)

lemma charge_ge_three_of_missing_fixed_diagonal {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b c : Fin q} (hab : a ≠ b)
    (hc : ¬ inCube a b c) (hmiss : L c c c = 0) :
    3 ≤ charge L (Equiv.swap a b) := by
  classical
  have hca : c ≠ a := fun h => hc (Or.inl h)
  have hcb : c ≠ b := fun h => hc (Or.inr h)
  have hrow_a : 1 ≤ ∑ y : Fin q, ∑ z : Fin q,
      L a y z * (violation (Equiv.swap a b) a y z : ℝ) := by
    apply row_charge_ge_one hL
    intro y z _
    exact violation_ge_one_of_moved (Equiv.swap a b)
      (swap_ne_self_of_inCube hab (Or.inl rfl)) y z
  have hrow_b : 1 ≤ ∑ y : Fin q, ∑ z : Fin q,
      L b y z * (violation (Equiv.swap a b) b y z : ℝ) := by
    apply row_charge_ge_one hL
    intro y z _
    exact violation_ge_one_of_moved (Equiv.swap a b)
      (swap_ne_self_of_inCube hab (Or.inr rfl)) y z
  have hrow_c : 1 ≤ ∑ y : Fin q, ∑ z : Fin q,
      L c y z * (violation (Equiv.swap a b) c y z : ℝ) := by
    apply row_charge_ge_one hL
    intro y z hLc
    by_contra hlt
    have hvzero : violation (Equiv.swap a b) c y z = 0 := by omega
    rcases (violation_eq_zero_iff (Equiv.swap a b) c y z).mp hvzero with ⟨hcy, hyz, hzc⟩
    apply hLc
    have hsc : Equiv.swap a b c = c := swap_eq_self_of_not_inCube hc
    rw [hsc] at hzc
    have hyc : y = c := hcy.symm
    subst y
    subst z
    exact hmiss
  let S : Finset (Fin q) := {a, b, c}
  have hScard : S.card = 3 := by
    dsimp [S]
    have h1 : a ∉ ({b, c} : Finset (Fin q)) := by simp [hab, hca.symm]
    have h2 : b ∉ ({c} : Finset (Fin q)) := by simp [hcb.symm]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_singleton]
  have hsubset : S ⊆ (Finset.univ : Finset (Fin q)) := Finset.subset_univ _
  have hmono : (∑ x ∈ S, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (violation (Equiv.swap a b) x y z : ℝ))
      ≤ charge (L) (Equiv.swap a b) := by
    unfold charge
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro x _ hxnot
    apply Finset.sum_nonneg
    intro y _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 x y z) (violation_nonneg _ x y z)
  have hSge : (∑ x ∈ S, 1 : ℝ) ≤ ∑ x ∈ S, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (violation (Equiv.swap a b) x y z : ℝ) := by
    apply Finset.sum_le_sum
    intro x hx
    dsimp [S] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrow_a
    · exact hrow_b
    · exact hrow_c
  have h3 : (∑ x ∈ S, (1 : ℝ)) = 3 := by
    rw [Finset.sum_const, hScard]
    norm_num
  linarith [hSge, hmono, h3]

lemma fixed_diagonal_pos_of_charge_lt_three
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b c : Fin q}
    (hab : a ≠ b) (hc : ¬ inCube a b c)
    (hC : charge L (Equiv.swap a b) < 3) : 0 < L c c c := by
  by_contra hpos
  have hzero : L c c c = 0 := by
    have hle : L c c c ≤ 0 := le_of_not_gt hpos
    linarith [hL.1 c c c]
  have h3 := charge_ge_three_of_missing_fixed_diagonal hL hab hc hzero
  linarith

noncomputable def cubePerm (a b y : Fin q) : Equiv.Perm (Fin q) :=
  if y = a then Equiv.refl (Fin q) else Equiv.swap a b

lemma swap_swap_apply (a b x : Fin q) :
    Equiv.swap a b (Equiv.swap a b x) = x := by
  by_cases h1 : x = a
  · subst x
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h2 : x = b
    · subst x
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma cubePerm_apply_a {a b y : Fin q} (hy : inCube a b y) :
    cubePerm a b y a = y := by
  unfold cubePerm
  by_cases h : y = a
  · simp [h]
  · have hyb : y = b := by
      rcases hy with h' | h'
      · exact (h h').elim
      · exact h'
    subst y
    simp [h, Equiv.swap_apply_left]

lemma cubePerm_apply_b {a b y : Fin q} (hy : inCube a b y) :
    cubePerm a b y b = Equiv.swap a b y := by
  unfold cubePerm
  by_cases h : y = a
  · simp [h, Equiv.swap_apply_left]
  · have hyb : y = b := by
      rcases hy with h' | h'
      · exact (h h').elim
      · exact h'
    subst y
    simp [h, Equiv.swap_apply_right]

lemma cubePerm_apply_of_not_inCube {a b x y : Fin q}
    (hx : ¬ inCube a b x) :
    cubePerm a b y x = x := by
  unfold cubePerm
  by_cases h : y = a
  · simp [h]
  · rw [if_neg h]
    exact swap_eq_self_of_not_inCube hx

lemma hasMatching_of_antipodal_cube_pair {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b px py pz qx qy qz : Fin q}
    (hPcube : inCube a b px ∧ inCube a b py ∧ inCube a b pz)
    (hqx : qx = Equiv.swap a b px) (hqy : qy = Equiv.swap a b py)
    (hqz : qz = Equiv.swap a b pz)
    (hp : 0 < L px py pz) (hq : 0 < L qx qy qz)
    (hdiag : ∀ c : Fin q, ¬ inCube a b c → 0 < L c c c) :
    HasMatching L := by
  classical
  let Y : Fin q := if px = a then py else qy
  let Z : Fin q := if px = a then pz else qz
  have hYc : inCube a b Y := by
    dsimp [Y]
    split_ifs with h
    · exact hPcube.2.1
    · rw [hqy]
      exact inCube_swap_of_inCube hPcube.2.1
  have hZc : inCube a b Z := by
    dsimp [Z]
    split_ifs with h
    · exact hPcube.2.2
    · rw [hqz]
      exact inCube_swap_of_inCube hPcube.2.2
  let f : Equiv.Perm (Fin q) := cubePerm a b Y
  let g : Equiv.Perm (Fin q) := cubePerm a b Z
  refine ⟨f, g, f.bijective, g.bijective, ?_⟩
  intro x
  by_cases hx : inCube a b x
  · rcases hx with hx | hx
    · subst x
      by_cases hpxa : px = a
      · have hfa : f a = py := by
          dsimp [f, Y]
          rw [if_pos hpxa]
          exact cubePerm_apply_a (by simpa [Y, hpxa] using hYc)
        have hga : g a = pz := by
          dsimp [g, Z]
          rw [if_pos hpxa]
          exact cubePerm_apply_a (by simpa [Z, hpxa] using hZc)
        rw [hfa, hga]
        simpa [hpxa] using hp
      · have hpxb : px = b := by
          rcases hPcube.1 with h | h
          · exact (hpxa h).elim
          · exact h
        have hqx_a : qx = a := by
          rw [hqx, hpxb, Equiv.swap_apply_right]
        have hfa : f a = qy := by
          dsimp [f, Y]
          rw [if_neg hpxa]
          exact cubePerm_apply_a (by simpa [Y, hpxa] using hYc)
        have hga : g a = qz := by
          dsimp [g, Z]
          rw [if_neg hpxa]
          exact cubePerm_apply_a (by simpa [Z, hpxa] using hZc)
        rw [hfa, hga]
        simpa [hqx_a] using hq
    · subst x
      by_cases hpxa : px = a
      · have hqx_b : qx = b := by
          rw [hqx, hpxa, Equiv.swap_apply_left]
        have hfb : f b = Equiv.swap a b py := by
          dsimp [f, Y]
          rw [if_pos hpxa]
          exact cubePerm_apply_b (by simpa [Y, hpxa] using hYc)
        have hgb : g b = Equiv.swap a b pz := by
          dsimp [g, Z]
          rw [if_pos hpxa]
          exact cubePerm_apply_b (by simpa [Z, hpxa] using hZc)
        rw [hfb, hgb]
        rw [← hqy, ← hqz, ← hqx_b]
        exact hq
      · have hpxb : px = b := by
          rcases hPcube.1 with h | h
          · exact (hpxa h).elim
          · exact h
        have hfb : f b = py := by
          dsimp [f, Y]
          rw [if_neg hpxa]
          have hswap : Equiv.swap a b qy = py := by
            rw [hqy, swap_swap_apply]
          have := cubePerm_apply_b (by simpa [Y, hpxa] using hYc)
          rwa [hswap] at this
        have hgb : g b = pz := by
          dsimp [g, Z]
          rw [if_neg hpxa]
          have hswap : Equiv.swap a b qz = pz := by
            rw [hqz, swap_swap_apply]
          have := cubePerm_apply_b (by simpa [Z, hpxa] using hZc)
          rwa [hswap] at this
        rw [hfb, hgb]
        simpa [hpxb] using hp
  · have hfx : f x = x := cubePerm_apply_of_not_inCube hx
    have hgx : g x = x := cubePerm_apply_of_not_inCube hx
    rw [hfx, hgx]
    exact hdiag x hx

theorem antipodal_pair_not_supported_of_charge_lt_three
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q}
    (hab : a ≠ b) (hI : Irreducible L)
    (hC : charge L (Equiv.swap a b) < 3)
    {px py pz : Fin q}
    (hPcube : inCube a b px ∧ inCube a b py ∧ inCube a b pz)
    (hp : 0 < L px py pz) :
    ¬ (0 < L (Equiv.swap a b px) (Equiv.swap a b py) (Equiv.swap a b pz)) := by
  intro hq
  have hdiag : ∀ c : Fin q, ¬ inCube a b c → 0 < L c c c :=
    fun c hc => fixed_diagonal_pos_of_charge_lt_three hL hab hc hC
  have hm : HasMatching L :=
    hasMatching_of_antipodal_cube_pair hL hPcube rfl rfl rfl hp hq hdiag
  exact hI hm

lemma outsideNonconstantMass_nonneg (L : Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ x y z, 0 ≤ L x y z) (a b : Fin q) :
    0 ≤ outsideNonconstantMass L a b := by
  unfold outsideNonconstantMass
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (hL x y z) (by split_ifs <;> norm_num)

lemma mixedMass_lt_three_quarters_of_charge_lt_three
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    (hC : charge L (Equiv.swap a b) < 3) :
    mixedMass L a b < 3 / 4 := by
  have hK := three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six hL hab
  have hU := cubeCoordMultiplicity_le_two_mul_mixedMass L hL.1 a b
  have hQ := charge_swap_ge_cube_terms hL hab
  have hs' := outsideNonconstantMass_nonneg L hL.1 a b
  nlinarith

lemma cubeCoordMultiplicity_lt_three_halves_of_charge_lt_three
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    (hC : charge L (Equiv.swap a b) < 3) :
    cubeCoordMultiplicity L a b < 3 / 2 := by
  have hK := three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six hL hab
  have hU := cubeCoordMultiplicity_le_two_mul_mixedMass L hL.1 a b
  have hQ := charge_swap_ge_cube_terms hL hab
  have hs' := outsideNonconstantMass_nonneg L hL.1 a b
  nlinarith

lemma cubeMass_gt_three_halves_of_charge_lt_three
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    (hC : charge L (Equiv.swap a b) < 3) :
    3 / 2 < cubeMass L a b := by
  have hK := three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six hL hab
  have hU := cubeCoordMultiplicity_lt_three_halves_of_charge_lt_three hL hab hC
  nlinarith

lemma cube_vertex_mass_le_one {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (x y z : Fin q) : L x y z ≤ 1 := by
  calc
    L x y z ≤ ∑ y' : Fin q, ∑ z' : Fin q, L x y' z' := by
      calc
        L x y z ≤ ∑ z' : Fin q, L x y z' := by
          exact Finset.single_le_sum (fun z' _ => hL.1 x y z') (Finset.mem_univ z)
        _ ≤ ∑ y' : Fin q, ∑ z' : Fin q, L x y' z' := by
          exact Finset.single_le_sum
            (fun y' _ => Finset.sum_nonneg (fun z' _ => hL.1 x y' z')) (Finset.mem_univ y)
    _ = 1 := hL.2.1 x

end UniformTuran
