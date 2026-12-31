import MathPaper.UniformTuran.Section6CubeClassify

/-!
# Charge estimates on the transposition cube

This file continues the cube analysis for a transposition `Equiv.swap a b`.
It records the charge of the eight cube vertices in bit coordinates and
the opposite-coordinate incidence count used in the star and parity cases
of the proof of `lem:irreducible`.
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

attribute [local instance] Classical.propDecidable

/-- The violation count of a cube vertex in `{0,1}^3`, for the target
equations `x = y`, `y = z`, `z = x + 1` (with bits in `Fin 2`). -/
def bitCharge (w : Cube3) : ℕ :=
  (if w.1 = w.2.1 then 0 else 1) + (if w.2.1 = w.2.2 then 0 else 1)
    + (if w.2.2 = bitFlip w.1 then 0 else 1)

lemma bitLabel_eq_bitLabel_iff {a b : Fin q} (hab : a ≠ b) (i j : Fin 2) :
    bitLabel a b i = bitLabel a b j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> simp [bitLabel, hab, hab.symm]

lemma violation_swap_cubePoint_eq_bitCharge {a b : Fin q} (hab : a ≠ b) (w : Cube3) :
    violation (Equiv.swap a b) (cubePoint a b w).1 (cubePoint a b w).2.1
        (cubePoint a b w).2.2
      = bitCharge w := by
  classical
  have h12 : (bitLabel a b w.1 = bitLabel a b w.2.1) ↔ (w.1 = w.2.1) :=
    bitLabel_eq_bitLabel_iff hab w.1 w.2.1
  have h23 : (bitLabel a b w.2.1 = bitLabel a b w.2.2) ↔ (w.2.1 = w.2.2) :=
    bitLabel_eq_bitLabel_iff hab w.2.1 w.2.2
  have h31 : (bitLabel a b w.2.2
        = Equiv.swap a b (bitLabel a b w.1)) ↔ (w.2.2 = bitFlip w.1) := by
    rw [← bitLabel_flip a b w.1]
    exact bitLabel_eq_bitLabel_iff hab w.2.2 (bitFlip w.1)
  unfold violation bitCharge cubePoint
  simp only [h12, h23, h31]

lemma bitCharge_eq_three_iff (w : Cube3) :
    bitCharge w = 3 ↔ w.1 = w.2.2 ∧ w.1 ≠ w.2.1 := by
  rcases w with ⟨x, y, z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [bitCharge, bitFlip]

lemma bitCharge_eq_one_or_three (w : Cube3) : bitCharge w = 1 ∨ bitCharge w = 3 := by
  rcases w with ⟨x, y, z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [bitCharge, bitFlip]

lemma bitCharge_antipode (w : Cube3) : bitCharge (antipode w) = bitCharge w := by
  rcases w with ⟨x, y, z⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [bitCharge, antipode, bitFlip]

/-- Number of coordinates of `(x,y,z)` equal to the letter opposite to the
corresponding coordinate of the bit vertex `v` in the `{a,b}` cube. -/
def cubeOppCount (a b : Fin q) (v : Cube3) (x y z : Fin q) : ℕ :=
  (if x = bitLabel a b (bitFlip v.1) then 1 else 0)
    + (if y = bitLabel a b (bitFlip v.2.1) then 1 else 0)
    + (if z = bitLabel a b (bitFlip v.2.2) then 1 else 0)

lemma cubeOppCount_cubePoint {a b : Fin q} (hab : a ≠ b) (v w : Cube3) :
    cubeOppCount a b v (cubePoint a b w).1 (cubePoint a b w).2.1
        (cubePoint a b w).2.2
      = hdist v w := by
  rcases v with ⟨v1, v2, v3⟩
  rcases w with ⟨w1, w2, w3⟩
  fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;>
    fin_cases w1 <;> fin_cases w2 <;> fin_cases w3 <;>
    simp [cubeOppCount, cubePoint, hdist, bitLabel, bitFlip, hab, hab.symm]

noncomputable def cubeCoordCount (a b x y z : Fin q) : ℕ :=
  (if inCube a b x then 1 else 0) + (if inCube a b y then 1 else 0)
    + (if inCube a b z then 1 else 0)

def IsMixed (a b x y z : Fin q) : Prop :=
  (inCube a b x ∨ inCube a b y ∨ inCube a b z)
    ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)

def IsOutsideNonconstant (a b x y z : Fin q) : Prop :=
  ¬ inCube a b x ∧ ¬ inCube a b y ∧ ¬ inCube a b z
    ∧ ¬ (x = y ∧ y = z)

lemma cubeOppCount_le_cubeCoordCount (a b : Fin q) (v : Cube3) (x y z : Fin q) :
    cubeOppCount a b v x y z ≤ cubeCoordCount a b x y z := by
  have hx : (if x = bitLabel a b (bitFlip v.1) then (1 : ℕ) else 0)
      ≤ (if inCube a b x then (1 : ℕ) else 0) := by
    by_cases h : x = bitLabel a b (bitFlip v.1)
    · simp [h, bitLabel_inCube]
    · rw [if_neg h]
      by_cases hi : inCube a b x <;> simp [hi]
  have hy : (if y = bitLabel a b (bitFlip v.2.1) then (1 : ℕ) else 0)
      ≤ (if inCube a b y then (1 : ℕ) else 0) := by
    by_cases h : y = bitLabel a b (bitFlip v.2.1)
    · simp [h, bitLabel_inCube]
    · rw [if_neg h]
      by_cases hi : inCube a b y <;> simp [hi]
  have hz : (if z = bitLabel a b (bitFlip v.2.2) then (1 : ℕ) else 0)
      ≤ (if inCube a b z then (1 : ℕ) else 0) := by
    by_cases h : z = bitLabel a b (bitFlip v.2.2)
    · simp [h, bitLabel_inCube]
    · rw [if_neg h]
      by_cases hi : inCube a b z <;> simp [hi]
  unfold cubeOppCount cubeCoordCount
  omega

lemma cubeOppCount_eq_zero_of_outside {a b x y z : Fin q} {v : Cube3}
    (hx : ¬ inCube a b x) (hy : ¬ inCube a b y) (hz : ¬ inCube a b z) :
    cubeOppCount a b v x y z = 0 := by
  have hxne : x ≠ bitLabel a b (bitFlip v.1) := by
    intro h
    exact hx (by rw [h]; exact bitLabel_inCube a b _)
  have hyne : y ≠ bitLabel a b (bitFlip v.2.1) := by
    intro h
    exact hy (by rw [h]; exact bitLabel_inCube a b _)
  have hzne : z ≠ bitLabel a b (bitFlip v.2.2) := by
    intro h
    exact hz (by rw [h]; exact bitLabel_inCube a b _)
  simp [cubeOppCount, hxne, hyne, hzne]

lemma sum_mul_cubeOppCount_eq_three {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (a b : Fin q) (v : Cube3) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (cubeOppCount a b v x y z : ℝ)) = 3 := by
  classical
  let cx : Fin q := bitLabel a b (bitFlip v.1)
  let cy : Fin q := bitLabel a b (bitFlip v.2.1)
  let cz : Fin q := bitLabel a b (bitFlip v.2.2)
  have hx : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if x = cx then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single cx]
    · simpa [cx] using hL.2.1 cx
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro z _
      simp [hx]
    · intro hx
      exact (hx (Finset.mem_univ cx)).elim
  have hy : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if y = cy then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single cy]
    · simpa [cy] using hL.2.2.1 cy
    · intro y _ hy'
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro z _
      simp [hy']
    · intro hy'
      exact (hy' (Finset.mem_univ cy)).elim
  have hz : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if z = cz then (1 : ℝ) else 0)) = 1 := by
    have hcomm : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if z = cz then (1 : ℝ) else 0))
        = ∑ z : Fin q, ∑ x : Fin q, ∑ y : Fin q,
          L x y z * (if z = cz then (1 : ℝ) else 0) := by
      calc
        (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * (if z = cz then (1 : ℝ) else 0))
            = ∑ y : Fin q, ∑ x : Fin q, ∑ z : Fin q,
                L x y z * (if z = cz then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ y : Fin q, ∑ z : Fin q, ∑ x : Fin q,
                L x y z * (if z = cz then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro y _
              exact Finset.sum_comm
        _ = ∑ z : Fin q, ∑ y : Fin q, ∑ x : Fin q,
                L x y z * (if z = cz then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ z : Fin q, ∑ x : Fin q, ∑ y : Fin q,
                L x y z * (if z = cz then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro z _
              exact Finset.sum_comm
    rw [hcomm, Finset.sum_eq_single cz]
    · simpa [cz] using hL.2.2.2 cz
    · intro z _ hz'
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y _
      simp [hz']
    · intro hz'
      exact (hz' (Finset.mem_univ cz)).elim
  have hsplit : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (cubeOppCount a b v x y z : ℝ))
      = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if x = cx then (1 : ℝ) else 0))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if y = cy then (1 : ℝ) else 0))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if z = cz then (1 : ℝ) else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    unfold cubeOppCount
    push_cast
    dsimp [cx, cy, cz]
    ring
  rw [hsplit, hx, hy, hz]
  norm_num

lemma bitFlip_injective : Function.Injective (bitFlip : Fin 2 → Fin 2) := by
  intro x y h
  have := congrArg bitFlip h
  simpa [bitFlip_involutive] using this

lemma bitFlip_ne_self (x : Fin 2) : bitFlip x ≠ x := by
  fin_cases x <;> simp [bitFlip]

lemma bitLabel_ne_of_ne {a b : Fin q} (hab : a ≠ b) {i j : Fin 2} (h : i ≠ j) :
    bitLabel a b i ≠ bitLabel a b j := by
  intro he
  exact h ((bitLabel_eq_bitLabel_iff hab i j).mp he)

lemma violation_swap_ge_three_of_opp_xy {a b : Fin q} (hab : a ≠ b) {v : Cube3}
    (hv : bitCharge v = 3) {x y z : Fin q}
    (hx : x = bitLabel a b (bitFlip v.1))
    (hy : y = bitLabel a b (bitFlip v.2.1))
    (hzout : ¬ inCube a b z) :
    3 ≤ violation (Equiv.swap a b) x y z := by
  have hvbits := (bitCharge_eq_three_iff v).mp hv
  have hxcube : inCube a b x := by
    rw [hx]
    exact bitLabel_inCube a b _
  have hycube : inCube a b y := by
    rw [hy]
    exact bitLabel_inCube a b _
  have hxy : x ≠ y := by
    intro h
    have hbits : bitFlip v.1 = bitFlip v.2.1 := by
      apply (bitLabel_eq_bitLabel_iff hab _ _).mp
      rw [← hx, ← hy]
      exact h
    exact hvbits.2 (bitFlip_injective hbits)
  have hyz : y ≠ z := by
    intro h
    exact hzout (by rw [← h]; exact hycube)
  have hzsx : z ≠ Equiv.swap a b x := by
    intro h
    exact hzout (by rw [h]; exact inCube_swap_of_inCube hxcube)
  unfold violation
  simp [hxy, hyz, hzsx]

lemma violation_swap_ge_three_of_opp_xz {a b : Fin q} (hab : a ≠ b) {v : Cube3}
    (hv : bitCharge v = 3) {x y z : Fin q}
    (hx : x = bitLabel a b (bitFlip v.1))
    (hz : z = bitLabel a b (bitFlip v.2.2))
    (hyout : ¬ inCube a b y) :
    3 ≤ violation (Equiv.swap a b) x y z := by
  have hvbits := (bitCharge_eq_three_iff v).mp hv
  have hxcube : inCube a b x := by
    rw [hx]
    exact bitLabel_inCube a b _
  have hzcube : inCube a b z := by
    rw [hz]
    exact bitLabel_inCube a b _
  have hxy : x ≠ y := by
    intro h
    exact hyout (by rw [← h]; exact hxcube)
  have hyz : y ≠ z := by
    intro h
    exact hyout (by rw [h]; exact hzcube)
  have hσx : Equiv.swap a b x = bitLabel a b v.1 := by
    rw [hx, bitLabel_flip a b v.1, swap_swap_apply]
  have hzsx : z ≠ Equiv.swap a b x := by
    intro h
    have hbit : bitFlip v.2.2 = v.1 := by
      apply (bitLabel_eq_bitLabel_iff hab _ _).mp
      rw [← hz, h]
      exact hσx
    rw [← hvbits.1] at hbit
    exact bitFlip_ne_self v.1 hbit
  unfold violation
  simp [hxy, hyz, hzsx]

lemma violation_swap_ge_three_of_opp_yz {a b : Fin q} (hab : a ≠ b) {v : Cube3}
    (hv : bitCharge v = 3) {x y z : Fin q}
    (hy : y = bitLabel a b (bitFlip v.2.1))
    (hz : z = bitLabel a b (bitFlip v.2.2))
    (hxout : ¬ inCube a b x) :
    3 ≤ violation (Equiv.swap a b) x y z := by
  have hvbits := (bitCharge_eq_three_iff v).mp hv
  have hycube : inCube a b y := by
    rw [hy]
    exact bitLabel_inCube a b _
  have hzcube : inCube a b z := by
    rw [hz]
    exact bitLabel_inCube a b _
  have hxy : x ≠ y := by
    intro h
    exact hxout (by rw [h]; exact hycube)
  have hyz : y ≠ z := by
    intro h
    have hbits : bitFlip v.2.1 = bitFlip v.2.2 := by
      apply (bitLabel_eq_bitLabel_iff hab _ _).mp
      rw [← hy, ← hz]
      exact h
    have h23 : v.2.1 = v.2.2 := bitFlip_injective hbits
    exact hvbits.2 (hvbits.1.trans h23.symm)
  have hσx : Equiv.swap a b x = x := swap_eq_self_of_not_inCube hxout
  have hzsx : z ≠ Equiv.swap a b x := by
    intro h
    apply hxout
    rw [← hσx, ← h]
    exact hzcube
  unfold violation
  simp [hxy, hyz, hzsx]

lemma cubeOppCount_le_two_of_mixed {a b : Fin q} {v : Cube3} {x y z : Fin q}
    (hmix : (inCube a b x ∨ inCube a b y ∨ inCube a b z)
      ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)) :
    cubeOppCount a b v x y z ≤ 2 := by
  have hle3 : cubeOppCount a b v x y z ≤ 3 := by
    unfold cubeOppCount
    split_ifs <;> omega
  by_contra hle
  have h3 : cubeOppCount a b v x y z = 3 := by omega
  unfold cubeOppCount at h3
  by_cases hx : x = bitLabel a b (bitFlip v.1) <;>
    by_cases hy : y = bitLabel a b (bitFlip v.2.1) <;>
    by_cases hz : z = bitLabel a b (bitFlip v.2.2)
  · simp [hx, hy, hz] at h3
    apply hmix.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]; exact bitLabel_inCube a b _
    · rw [hy]; exact bitLabel_inCube a b _
    · rw [hz]; exact bitLabel_inCube a b _
  all_goals simp [hx, hy, hz] at h3

lemma violation_swap_ge_cubeOppCount_add_one_of_mixed {a b : Fin q} (hab : a ≠ b)
    {v : Cube3} (hv : bitCharge v = 3) {x y z : Fin q}
    (hmix : (inCube a b x ∨ inCube a b y ∨ inCube a b z)
      ∧ ¬ (inCube a b x ∧ inCube a b y ∧ inCube a b z)) :
    cubeOppCount a b v x y z + 1 ≤ violation (Equiv.swap a b) x y z := by
  have hbase := violation_swap_ge_two_of_mixed hab hmix
  by_cases hle : cubeOppCount a b v x y z ≤ 1
  · omega
  · have hge : 2 ≤ cubeOppCount a b v x y z := by omega
    have hle2 := cubeOppCount_le_two_of_mixed (a := a) (b := b) (v := v) hmix
    have h2 : cubeOppCount a b v x y z = 2 := by omega
    unfold cubeOppCount at h2 ⊢
    by_cases hx : x = bitLabel a b (bitFlip v.1) <;>
      by_cases hy : y = bitLabel a b (bitFlip v.2.1) <;>
      by_cases hz : z = bitLabel a b (bitFlip v.2.2)
    · simp [hx, hy, hz] at h2
    · simp only [if_pos hx, if_pos hy, if_neg hz] at h2 ⊢
      norm_num at h2 ⊢
      have hzout : ¬ inCube a b z := by
        intro hzi
        apply hmix.2
        refine ⟨?_, ?_, hzi⟩
        · rw [hx]; exact bitLabel_inCube a b _
        · rw [hy]; exact bitLabel_inCube a b _
      have h3 := violation_swap_ge_three_of_opp_xy hab hv hx hy hzout
      exact h3
    · simp only [if_pos hx, if_neg hy, if_pos hz] at h2 ⊢
      norm_num at h2 ⊢
      have hyout : ¬ inCube a b y := by
        intro hyi
        apply hmix.2
        refine ⟨?_, hyi, ?_⟩
        · rw [hx]; exact bitLabel_inCube a b _
        · rw [hz]; exact bitLabel_inCube a b _
      have h3 := violation_swap_ge_three_of_opp_xz hab hv hx hz hyout
      exact h3
    · simp [hx, hy, hz] at h2
    · simp only [if_neg hx, if_pos hy, if_pos hz] at h2 ⊢
      norm_num at h2 ⊢
      have hxout : ¬ inCube a b x := by
        intro hxi
        apply hmix.2
        refine ⟨hxi, ?_, ?_⟩
        · rw [hy]; exact bitLabel_inCube a b _
        · rw [hz]; exact bitLabel_inCube a b _
      have h3 := violation_swap_ge_three_of_opp_yz hab hv hy hz hxout
      exact h3
    · simp [hx, hy, hz] at h2
    · simp [hx, hy, hz] at h2
    · simp [hx, hy, hz] at h2

def StarAt (c w : Cube3) : Prop :=
  w = c ∨ (w.1 = c.1 ∧ w.2.1 = c.2.1 ∧ w.2.2 ≠ c.2.2) ∨
    (w.1 = c.1 ∧ w.2.1 ≠ c.2.1 ∧ w.2.2 = c.2.2) ∨
    (w.1 ≠ c.1 ∧ w.2.1 = c.2.1 ∧ w.2.2 = c.2.2)

lemma hdist_eq_one_of_starAt_ne {c w : Cube3} (h : StarAt c w) (hne : w ≠ c) :
    hdist c w = 1 := by
  rcases h with rfl | h | h | h
  · exact (hne rfl).elim
  · rcases h with ⟨h1, h2, h3⟩
    simp [hdist, h1, h2, Ne.symm h3]
  · rcases h with ⟨h1, h2, h3⟩
    simp [hdist, h1, h3, Ne.symm h2]
  · rcases h with ⟨h1, h2, h3⟩
    simp [hdist, h2, h3, Ne.symm h1]

lemma star_allowed_of_charge_three {T : Finset Cube3} {c : Cube3}
    (hc : ∀ w, w ∈ T ↔ StarAt c w) (hv : bitCharge c = 3) :
    ∀ w ∈ T, w = c ∨ hdist c w = 1 ∨ w = antipode c := by
  intro w hw
  have hw' := (hc w).mp hw
  by_cases hwc : w = c
  · exact Or.inl hwc
  · exact Or.inr (Or.inl (hdist_eq_one_of_starAt_ne hw' hwc))

lemma parity_charge_three_center (T : Finset Cube3) (h : IsParity T) :
    ∃ v : Cube3, bitCharge v = 3 ∧
      ∀ w ∈ T, w = v ∨ hdist v w = 1 ∨ w = antipode v := by
  rcases h with hp | hp
  · refine ⟨(0, 1, 0), by simp [bitCharge, bitFlip], ?_⟩
    intro w hw
    have hwpar := (hp w).mp hw
    rcases w with ⟨x, y, z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [bitSum, hdist, antipode, bitFlip] at hwpar ⊢
  · refine ⟨(1, 0, 1), by simp [bitCharge, bitFlip], ?_⟩
    intro w hw
    have hwpar := (hp w).mp hw
    rcases w with ⟨x, y, z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [bitSum, hdist, antipode, bitFlip] at hwpar ⊢

lemma cubeOppCount_cubePoint_le_violation_of_allowed {a b : Fin q} (hab : a ≠ b)
    {v w : Cube3} (hv : bitCharge v = 3)
    (hallow : w = v ∨ hdist v w = 1 ∨ w = antipode v) :
    cubeOppCount a b v (cubePoint a b w).1 (cubePoint a b w).2.1
        (cubePoint a b w).2.2
      ≤ violation (Equiv.swap a b) (cubePoint a b w).1 (cubePoint a b w).2.1
        (cubePoint a b w).2.2 := by
  have hdistle : hdist v w ≤
      violation (Equiv.swap a b) (cubePoint a b w).1 (cubePoint a b w).2.1
        (cubePoint a b w).2.2 := by
    rcases hallow with hw | hd | hw
    · subst w
      have h0 : hdist v v = 0 := by unfold hdist; simp
      rw [h0]
      exact Nat.zero_le _
    · rw [hd]
      exact violation_swap_ge_one_of_cube hab
        (bitLabel_inCube a b _) (bitLabel_inCube a b _) (bitLabel_inCube a b _)
    · subst w
      rw [hdist_antipode, violation_swap_cubePoint_eq_bitCharge hab]
      have h3 : bitCharge (antipode v) = 3 := by
        rw [bitCharge_antipode, hv]
      rw [h3]
  rw [cubeOppCount_cubePoint hab v w]
  exact hdistle

lemma pointwise_charge_ge_of_allowed {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    {v : Cube3} (hv : bitCharge v = 3) (hsub : cubeSupport L a b ⊆ T)
    (hallow : ∀ w ∈ T, w = v ∨ hdist v w = 1 ∨ w = antipode v)
    (x y z : Fin q) :
    L x y z * ((cubeOppCount a b v x y z : ℝ)
        + (if IsMixed a b x y z then (1 : ℝ) else 0)
        + 2 * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0))
      ≤ L x y z * (violation (Equiv.swap a b) x y z : ℝ) := by
  classical
  by_cases hcube : inCube a b x ∧ inCube a b y ∧ inCube a b z
  · have hnotmix : ¬ IsMixed a b x y z := by
      intro h; exact h.2 hcube
    have hnotout : ¬ IsOutsideNonconstant a b x y z := by
      intro h; exact h.1 hcube.1
    by_cases hzero : L x y z = 0
    · simp [hzero]
    · let w : Cube3 := (bitOfLabel a b x, bitOfLabel a b y, bitOfLabel a b z)
      have hwpoint : cubePoint a b w = (x, y, z) := by
        dsimp [w, cubePoint]
        rw [bitLabel_bitOfLabel hab hcube.1, bitLabel_bitOfLabel hab hcube.2.1,
          bitLabel_bitOfLabel hab hcube.2.2]
      have hvsupp : w ∈ cubeSupport L a b := by
        rw [mem_cubeSupport, hwpoint]
        exact lt_of_le_of_ne (hL.1 x y z) (Ne.symm hzero)
      have hwT : w ∈ T := hsub hvsupp
      have hboundNat := cubeOppCount_cubePoint_le_violation_of_allowed hab hv
        (hallow w hwT)
      have hboundNat' : cubeOppCount a b v x y z
          ≤ violation (Equiv.swap a b) x y z := by
        simpa [hwpoint] using hboundNat
      have hboundR : (cubeOppCount a b v x y z : ℝ)
          ≤ (violation (Equiv.swap a b) x y z : ℝ) := by
        exact_mod_cast hboundNat'
      simpa [hnotmix, hnotout] using
        mul_le_mul_of_nonneg_left hboundR (hL.1 x y z)
  · by_cases hmix : IsMixed a b x y z
    · have hnotout : ¬ IsOutsideNonconstant a b x y z := by
        intro h
        rcases hmix.1 with hx | hy | hz
        · exact h.1 hx
        · exact h.2.1 hy
        · exact h.2.2.1 hz
      have hboundNat := violation_swap_ge_cubeOppCount_add_one_of_mixed hab hv hmix
      have hboundR : (cubeOppCount a b v x y z : ℝ) + 1
          ≤ (violation (Equiv.swap a b) x y z : ℝ) := by
        exact_mod_cast hboundNat
      simpa [hmix, hnotout] using
        mul_le_mul_of_nonneg_left hboundR (hL.1 x y z)
    · have hsome : ¬ (inCube a b x ∨ inCube a b y ∨ inCube a b z) := by
        intro hs
        exact hmix ⟨hs, hcube⟩
      have hnx : ¬ inCube a b x := fun h => hsome (Or.inl h)
      have hny : ¬ inCube a b y := fun h => hsome (Or.inr (Or.inl h))
      have hnz : ¬ inCube a b z := fun h => hsome (Or.inr (Or.inr h))
      have hop0 : cubeOppCount a b v x y z = 0 :=
        cubeOppCount_eq_zero_of_outside (v := v) hnx hny hnz
      by_cases hnc : ¬ (x = y ∧ y = z)
      · have hout : IsOutsideNonconstant a b x y z := ⟨hnx, hny, hnz, hnc⟩
        have hviol := violation_swap_ge_two_of_outside_nonconstant hnx hny hnz hnc
        have hboundR : (cubeOppCount a b v x y z : ℝ) + 0
            + 2 * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)
            ≤ (violation (Equiv.swap a b) x y z : ℝ) := by
          rw [hop0]
          simp [hout]
          exact_mod_cast hviol
        simpa [hmix] using mul_le_mul_of_nonneg_left hboundR (hL.1 x y z)
      · have hnotout : ¬ IsOutsideNonconstant a b x y z := by
          intro h
          exact hnc h.2.2.2
        have hvnonneg := violation_nonneg (Equiv.swap a b) x y z
        rw [hop0]
        simp [hmix, hnotout]
        exact mul_nonneg (hL.1 x y z) hvnonneg

lemma sum_weighted_allowed_terms_eq {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (a b : Fin q) (v : Cube3) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * ((cubeOppCount a b v x y z : ℝ)
        + (if IsMixed a b x y z then (1 : ℝ) else 0)
        + 2 * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)))
      = 3 + mixedMass L a b + 2 * outsideNonconstantMass L a b := by
  have hsplit : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * ((cubeOppCount a b v x y z : ℝ)
        + (if IsMixed a b x y z then (1 : ℝ) else 0)
        + 2 * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)))
      = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (cubeOppCount a b v x y z : ℝ))
        + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0))
        + 2 * (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp_rw [Finset.mul_sum]
    ring
  rw [hsplit, sum_mul_cubeOppCount_eq_three hL a b v]
  have hmixed : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if IsMixed a b x y z then (1 : ℝ) else 0))
        = mixedMass L a b := by
    unfold mixedMass
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : IsMixed a b x y z <;> simp [h, IsMixed]
  have houtside : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0))
        = outsideNonconstantMass L a b := by
    unfold outsideNonconstantMass
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : IsOutsideNonconstant a b x y z <;> simp [h, IsOutsideNonconstant]
  rw [hmixed, houtside]

lemma charge_swap_ge_three_add_mixed_add_two_outside_of_allowed
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    {T : Finset Cube3} {v : Cube3} (hv : bitCharge v = 3)
    (hsub : cubeSupport L a b ⊆ T)
    (hallow : ∀ w ∈ T, w = v ∨ hdist v w = 1 ∨ w = antipode v) :
    3 + mixedMass L a b + 2 * outsideNonconstantMass L a b
      ≤ charge L (Equiv.swap a b) := by
  classical
  have hsumle : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((cubeOppCount a b v x y z : ℝ)
          + (if IsMixed a b x y z then (1 : ℝ) else 0)
          + 2 * (if IsOutsideNonconstant a b x y z then (1 : ℝ) else 0)))
      ≤ charge L (Equiv.swap a b) := by
    unfold charge
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro z _
    exact pointwise_charge_ge_of_allowed hL hab hv hsub hallow x y z
  rw [sum_weighted_allowed_terms_eq hL a b v] at hsumle
  exact hsumle

lemma pointwise_incidence_le_of_charge_one_star {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    {c : Cube3} (hsub : cubeSupport L a b ⊆ T)
    (hc : ∀ w, w ∈ T ↔ StarAt c w) (x y z : Fin q) :
    L x y z * (cubeOppCount a b c x y z : ℝ)
      ≤ L x y z * ((if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
          then (1 : ℝ) else 0)
        + (if IsMixed a b x y z then (cubeCoordCount a b x y z : ℝ) else 0)) := by
  classical
  by_cases hcube : inCube a b x ∧ inCube a b y ∧ inCube a b z
  · have hnotmix : ¬ IsMixed a b x y z := by
      intro h; exact h.2 hcube
    by_cases hzero : L x y z = 0
    · simp [hzero]
    · let w : Cube3 := (bitOfLabel a b x, bitOfLabel a b y, bitOfLabel a b z)
      have hwpoint : cubePoint a b w = (x, y, z) := by
        dsimp [w, cubePoint]
        rw [bitLabel_bitOfLabel hab hcube.1, bitLabel_bitOfLabel hab hcube.2.1,
          bitLabel_bitOfLabel hab hcube.2.2]
      have hvsupp : w ∈ cubeSupport L a b := by
        rw [mem_cubeSupport, hwpoint]
        exact lt_of_le_of_ne (hL.1 x y z) (Ne.symm hzero)
      have hwt : w ∈ T := hsub hvsupp
      have hstar : StarAt c w := (hc w).mp hwt
      have hdistle : hdist c w ≤ 1 := by
        by_cases hwc : w = c
        · rw [hwc]
          simp [hdist]
        · have hd := hdist_eq_one_of_starAt_ne hstar hwc
          omega
      have hcounteq : cubeOppCount a b c x y z = hdist c w := by
        calc
          cubeOppCount a b c x y z
              = cubeOppCount a b c (cubePoint a b w).1 (cubePoint a b w).2.1
                  (cubePoint a b w).2.2 := by simp [hwpoint]
          _ = hdist c w := cubeOppCount_cubePoint hab c w
      have hcountR : (cubeOppCount a b c x y z : ℝ) ≤ 1 := by
        exact_mod_cast (hcounteq.trans_le hdistle)
      have hmul := mul_le_mul_of_nonneg_left hcountR (hL.1 x y z)
      simpa [hcube, hnotmix] using hmul
  · by_cases hmix : IsMixed a b x y z
    · have hcount : cubeOppCount a b c x y z ≤ cubeCoordCount a b x y z :=
        cubeOppCount_le_cubeCoordCount a b c x y z
      have hcountR : (cubeOppCount a b c x y z : ℝ)
          ≤ (cubeCoordCount a b x y z : ℝ) := by exact_mod_cast hcount
      simpa [hcube, hmix] using mul_le_mul_of_nonneg_left hcountR (hL.1 x y z)
    · have hsome : ¬ (inCube a b x ∨ inCube a b y ∨ inCube a b z) := by
        intro hs
        exact hmix ⟨hs, hcube⟩
      have hnx : ¬ inCube a b x := fun h => hsome (Or.inl h)
      have hny : ¬ inCube a b y := fun h => hsome (Or.inr (Or.inl h))
      have hnz : ¬ inCube a b z := fun h => hsome (Or.inr (Or.inr h))
      have hop0 : cubeOppCount a b c x y z = 0 :=
        cubeOppCount_eq_zero_of_outside (v := c) hnx hny hnz
      rw [hop0]
      simp [hcube, hmix]

lemma charge_one_star_incidence_ge_three {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    {c : Cube3} (hsub : cubeSupport L a b ⊆ T)
    (hc : ∀ w, w ∈ T ↔ StarAt c w) :
    3 ≤ cubeMass L a b + cubeCoordMultiplicity L a b := by
  classical
  have hsumle : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (cubeOppCount a b c x y z : ℝ))
      ≤ (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
            then (1 : ℝ) else 0)
          + (if IsMixed a b x y z then (cubeCoordCount a b x y z : ℝ) else 0))) := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro z _
    exact pointwise_incidence_le_of_charge_one_star hL hab hsub hc x y z
  have hright : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
            then (1 : ℝ) else 0)
          + (if IsMixed a b x y z then (cubeCoordCount a b x y z : ℝ) else 0)))
      = cubeMass L a b + cubeCoordMultiplicity L a b := by
    have hsplit : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * ((if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
            then (1 : ℝ) else 0)
          + (if IsMixed a b x y z then (cubeCoordCount a b x y z : ℝ) else 0)))
        = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
              then (1 : ℝ) else 0))
          + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
            L x y z * (if IsMixed a b x y z
              then (cubeCoordCount a b x y z : ℝ) else 0)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hcube : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if (inCube a b x ∧ inCube a b y ∧ inCube a b z)
          then (1 : ℝ) else 0)) = cubeMass L a b := by
      unfold cubeMass
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : inCube a b x ∧ inCube a b y ∧ inCube a b z <;> simp [h]
    have hmix : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if IsMixed a b x y z
          then (cubeCoordCount a b x y z : ℝ) else 0))
        = cubeCoordMultiplicity L a b := by
      unfold cubeCoordMultiplicity
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : IsMixed a b x y z <;> simp [h, IsMixed, cubeCoordCount]
    rw [hsplit, hcube, hmix]
  calc
    3 = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (cubeOppCount a b c x y z : ℝ)) :=
      (sum_mul_cubeOppCount_eq_three hL a b c).symm
    _ ≤ _ := hsumle
    _ = cubeMass L a b + cubeCoordMultiplicity L a b := hright

lemma charge_swap_ge_three_of_charge_one_star {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b) {T : Finset Cube3}
    {c : Cube3} (hsub : cubeSupport L a b ⊆ T)
    (hc : ∀ w, w ∈ T ↔ StarAt c w) :
    3 ≤ charge L (Equiv.swap a b) := by
  by_contra hge
  have hC : charge L (Equiv.swap a b) < 3 := lt_of_not_ge hge
  have hKU := charge_one_star_incidence_ge_three hL hab hsub hc
  have hU := cubeCoordMultiplicity_lt_three_halves_of_charge_lt_three hL hab hC
  have hEq := three_mul_cubeMass_add_cubeCoordMultiplicity_eq_six hL hab
  nlinarith

lemma mixedMass_nonneg (L : Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ x y z, 0 ≤ L x y z) (a b : Fin q) :
    0 ≤ mixedMass L a b := by
  unfold mixedMass
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  apply Finset.sum_nonneg
  intro z _
  split_ifs <;> simp [hL x y z]

theorem charge_swap_ge_three_of_irreducible
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) {a b : Fin q} (hab : a ≠ b)
    (hI : Irreducible L) :
    3 ≤ charge L (Equiv.swap a b) := by
  by_contra hge
  have hC : charge L (Equiv.swap a b) < 3 := lt_of_not_ge hge
  rcases cubeSupport_classification_of_charge_lt_three hL hab hI hC with
    ⟨T, hsub, hclass⟩
  rcases hclass with hface | hstar | hpar
  · exact (not_lt_of_ge (charge_swap_ge_three_of_face hL hab hI hsub hface)) hC
  · rcases hstar with ⟨c, hc⟩
    have hc' : ∀ w, w ∈ T ↔ StarAt c w := hc
    exact (not_lt_of_ge (charge_swap_ge_three_of_charge_one_star hL hab hsub hc')) hC
  · rcases parity_charge_three_center T hpar with ⟨v, hv, hallow⟩
    have h3 := charge_swap_ge_three_add_mixed_add_two_outside_of_allowed
      hL hab hv hsub hallow
    have hs : 0 ≤ mixedMass L a b := mixedMass_nonneg L hL.1 a b
    have hs' := outsideNonconstantMass_nonneg L hL.1 a b
    linarith

end UniformTuran
