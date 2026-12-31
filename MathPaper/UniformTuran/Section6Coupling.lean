import MathPaper.UniformTuran.WeightedDigraph

/-!
# Section 6: An obstruction for three labels

This file starts the formalization of Section 6 of
*Uniform Turán densities of graph suspensions*.

A coupling is a nonnegative array on `[q]^3` with each one-dimensional
marginal identically one.  We also define matchings in its support, the
irreducibility condition, and the total charge relative to the normalized
system of target equations `x = y`, `y = z`, `z = σ(x)`.
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

/-- A coupling on `[q]^3`: nonnegative entries whose three one-dimensional
marginals are identically one. -/
def IsCoupling (L : Fin q → Fin q → Fin q → ℝ) : Prop :=
  (∀ x y z : Fin q, 0 ≤ L x y z) ∧
    (∀ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, L x y z = 1) ∧
    (∀ y : Fin q, ∑ x : Fin q, ∑ z : Fin q, L x y z = 1) ∧
    (∀ z : Fin q, ∑ x : Fin q, ∑ y : Fin q, L x y z = 1)

lemma IsCoupling.mass (L : Fin q → Fin q → Fin q → ℝ) (hL : IsCoupling L) :
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, L x y z) = (q : ℝ) := by
  calc
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, L x y z)
        = ∑ x : Fin q, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _
          exact hL.2.1 x
    _ = (q : ℝ) := by simp

/-- The support of `L` contains a matching, i.e. `q` triples using every label
once in each coordinate. -/
def HasMatching (L : Fin q → Fin q → Fin q → ℝ) : Prop :=
  ∃ f g : Fin q → Fin q,
    Function.Bijective f ∧ Function.Bijective g ∧
      ∀ x : Fin q, 0 < L x (f x) (g x)

/-- An array is irreducible if its support contains no matching. -/
def Irreducible (L : Fin q → Fin q → Fin q → ℝ) : Prop := ¬ HasMatching L

/-- The number of target equations violated by the triple `(x,y,z)` for the
normalized system `x = y`, `y = z`, `z = σ(x)`. -/
def violation (σ : Equiv.Perm (Fin q)) (x y z : Fin q) : ℕ :=
  (if x = y then 0 else 1) + (if y = z then 0 else 1)
    + (if z = σ x then 0 else 1)

/-- The total charge of `L` relative to the normalized target system. -/
noncomputable def charge (L : Fin q → Fin q → Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * (violation σ x y z : ℝ)

lemma violation_nonneg (σ : Equiv.Perm (Fin q)) (x y z : Fin q) :
    0 ≤ (violation σ x y z : ℝ) := by positivity

lemma charge_nonneg (L : Fin q → Fin q → Fin q → ℝ) (hL : IsCoupling L)
    (σ : Equiv.Perm (Fin q)) : 0 ≤ charge L σ := by
  unfold charge
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)

lemma violation_eq_zero_iff (σ : Equiv.Perm (Fin q)) (x y z : Fin q) :
    violation σ x y z = 0 ↔ x = y ∧ y = z ∧ z = σ x := by
  unfold violation
  have h1 : (if x = y then (0 : ℕ) else 1) = 0 ↔ x = y := by
    by_cases h : x = y <;> simp [h]
  have h2 : (if y = z then (0 : ℕ) else 1) = 0 ↔ y = z := by
    by_cases h : y = z <;> simp [h]
  have h3 : (if z = σ x then (0 : ℕ) else 1) = 0 ↔ z = σ x := by
    by_cases h : z = σ x <;> simp [h]
  constructor
  · intro h
    have ha : (if x = y then (0 : ℕ) else 1) = 0 := by omega
    have hb : (if y = z then (0 : ℕ) else 1) = 0 := by omega
    have hc : (if z = σ x then (0 : ℕ) else 1) = 0 := by omega
    exact ⟨h1.mp ha, h2.mp hb, h3.mp hc⟩
  · rintro ⟨hxy, hyz, hzx⟩
    rw [if_pos hxy, if_pos hyz, if_pos hzx]

lemma charge_eq_zero_iff (L : Fin q → Fin q → Fin q → ℝ) (hL : IsCoupling L)
    (σ : Equiv.Perm (Fin q)) :
    charge L σ = 0 ↔ ∀ x y z : Fin q, 0 < L x y z → x = y ∧ y = z ∧ z = σ x := by
  classical
  unfold charge
  have hnn1 : ∀ x ∈ (Finset.univ : Finset (Fin q)),
      0 ≤ ∑ y : Fin q, ∑ z : Fin q, L x y z * (violation σ x y z : ℝ) := by
    intro x _
    apply Finset.sum_nonneg
    intro y _
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn1]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h x y z hxyz
    have hnn2 : ∀ y ∈ (Finset.univ : Finset (Fin q)),
        0 ≤ ∑ z : Fin q, L x y z * (violation σ x y z : ℝ) := by
      intro y _
      apply Finset.sum_nonneg
      intro z _
      exact mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp (h x) y (Finset.mem_univ _)
    have hnn3 : ∀ z ∈ (Finset.univ : Finset (Fin q)),
        0 ≤ L x y z * (violation σ x y z : ℝ) := by
      intro z _
      exact mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn3).mp hx z (Finset.mem_univ _)
    have hv : (violation σ x y z : ℝ) = 0 := by
      have hnonneg : 0 ≤ L x y z * (violation σ x y z : ℝ) :=
        mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)
      nlinarith
    exact (violation_eq_zero_iff σ x y z).mp (by exact_mod_cast hv)
  · intro h x
    have hnn2 : ∀ y ∈ (Finset.univ : Finset (Fin q)),
        0 ≤ ∑ z : Fin q, L x y z * (violation σ x y z : ℝ) := by
      intro y _
      apply Finset.sum_nonneg
      intro z _
      exact mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn2]
    intro y _
    have hnn3 : ∀ z ∈ (Finset.univ : Finset (Fin q)),
        0 ≤ L x y z * (violation σ x y z : ℝ) := by
      intro z _
      exact mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)
    rw [Finset.sum_eq_zero_iff_of_nonneg hnn3]
    intro z _
    by_cases hxyz : L x y z = 0
    · simp [hxyz]
    · have hpos : 0 < L x y z := lt_of_le_of_ne (hL.1 x y z) (Ne.symm hxyz)
      have hv := (violation_eq_zero_iff σ x y z).mpr (h x y z hpos)
      simp [hv]

lemma violation_id_ge_zeroCount (a x y z : Fin q)
    (hnot : ¬ (x = a ∧ y = a ∧ z = a)) :
    (if x = a then (1 : ℕ) else 0) + (if y = a then (1 : ℕ) else 0)
        + (if z = a then (1 : ℕ) else 0) ≤ violation (Equiv.refl (Fin q)) x y z := by
  unfold violation
  simp only [Equiv.refl_apply]
  by_cases hx : x = a <;> by_cases hy : y = a <;> by_cases hz : z = a
  all_goals simp_all
  all_goals first | omega | (split_ifs <;> omega)

theorem charge_ge_three_of_perm_eq_one (L : Fin q → Fin q → Fin q → ℝ)
    (hL : IsCoupling L) (hI : Irreducible L) :
    3 ≤ charge L (Equiv.refl (Fin q)) := by
  classical
  have hdiag : ∃ a : Fin q, L a a a = 0 := by
    by_contra h
    have hpos : ∀ a : Fin q, 0 < L a a a := by
      intro a
      have hne : L a a a ≠ 0 := fun hh => h ⟨a, hh⟩
      exact lt_of_le_of_ne (hL.1 a a a) (Ne.symm hne)
    exact hI ⟨id, id, Function.bijective_id, Function.bijective_id,
      by simpa using hpos⟩
  rcases hdiag with ⟨a, ha⟩
  have hpt : ∀ x y z : Fin q,
      L x y z * (((if x = a then (1 : ℕ) else 0)
          + (if y = a then (1 : ℕ) else 0)
          + (if z = a then (1 : ℕ) else 0) : ℕ) : ℝ)
        ≤ L x y z * (violation (Equiv.refl (Fin q)) x y z : ℝ) := by
    intro x y z
    by_cases hzero : L x y z = 0
    · simp [hzero]
    · have hpos : 0 < L x y z := lt_of_le_of_ne (hL.1 x y z) (Ne.symm hzero)
      have hnot : ¬ (x = a ∧ y = a ∧ z = a) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hzero ha
      have hv := violation_id_ge_zeroCount a x y z hnot
      have hvR : (((if x = a then (1 : ℕ) else 0)
          + (if y = a then (1 : ℕ) else 0)
          + (if z = a then (1 : ℕ) else 0) : ℕ) : ℝ)
          ≤ (violation (Equiv.refl (Fin q)) x y z : ℝ) := by exact_mod_cast hv
      exact mul_le_mul_of_nonneg_left hvR hpos.le
  have hleft : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if x = a then (1 : ℝ) else 0)) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp [hL.2.1 a]
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro z _
      simp [hx]
    · intro h; simp at h
  have hmid : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if y = a then (1 : ℝ) else 0)) = 1 := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if y = a then (1 : ℝ) else 0))
          = ∑ x : Fin q, ∑ z : Fin q, L x a z := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_eq_single a]
            · simp
            · intro y _ hy
              apply Finset.sum_eq_zero
              intro z _
              simp [hy]
            · intro h; simp at h
      _ = 1 := hL.2.2.1 a
  have hright : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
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
            · intro z _ hz; simp [hz]
            · intro h; simp at h
      _ = 1 := hL.2.2.2 a
  have hcount : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (((if x = a then (1 : ℕ) else 0)
          + (if y = a then (1 : ℕ) else 0)
          + (if z = a then (1 : ℕ) else 0) : ℕ) : ℝ)) = 3 := by
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (((if x = a then (1 : ℕ) else 0)
            + (if y = a then (1 : ℕ) else 0)
            + (if z = a then (1 : ℕ) else 0) : ℕ) : ℝ))
          = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (if x = a then (1 : ℝ) else 0))
            + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (if y = a then (1 : ℝ) else 0))
            + (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (if z = a then (1 : ℝ) else 0)) := by
            simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro y _
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro z _
            ring
      _ = 3 := by rw [hleft, hmid, hright]; norm_num
  calc
    3 = (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (((if x = a then (1 : ℕ) else 0)
          + (if y = a then (1 : ℕ) else 0)
          + (if z = a then (1 : ℕ) else 0) : ℕ) : ℝ)) := hcount.symm
    _ ≤ charge L (Equiv.refl (Fin q)) := by
        unfold charge
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        apply Finset.sum_le_sum
        intro z _
        exact hpt x y z

lemma violation_ge_one_of_moved (σ : Equiv.Perm (Fin q)) {x : Fin q}
    (hx : σ x ≠ x) (y z : Fin q) : 1 ≤ violation σ x y z := by
  by_contra h
  have hzero : violation σ x y z = 0 := by omega
  rcases (violation_eq_zero_iff σ x y z).mp hzero with ⟨hxy, hyz, hzx⟩
  apply hx
  exact hzx.symm.trans (hyz.symm.trans hxy.symm)

theorem charge_ge_three_of_moved_ge_three (L : Fin q → Fin q → Fin q → ℝ)
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q))
    (hmoved : 3 ≤ ((Finset.univ : Finset (Fin q)).filter
      (fun x => σ x ≠ x)).card) :
    3 ≤ charge L σ := by
  classical
  let moved : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)
  have hstep : (∑ x ∈ moved, ∑ y : Fin q, ∑ z : Fin q, L x y z)
      = (moved.card : ℝ) := by
    rw [Finset.sum_congr rfl (fun x _ => hL.2.1 x)]
    simp
  have hpoint : ∀ x ∈ moved, ∀ y z : Fin q,
      L x y z ≤ L x y z * (violation σ x y z : ℝ) := by
    intro x hx y z
    have hm : σ x ≠ x := (Finset.mem_filter.mp hx).2
    have hv : (1 : ℝ) ≤ (violation σ x y z : ℝ) := by
      exact_mod_cast violation_ge_one_of_moved σ hm y z
    calc
      L x y z = L x y z * 1 := by ring
      _ ≤ L x y z * (violation σ x y z : ℝ) :=
        mul_le_mul_of_nonneg_left hv (hL.1 x y z)
  have hmono : (∑ x ∈ moved, ∑ y : Fin q, ∑ z : Fin q, L x y z)
      ≤ charge L σ := by
    unfold charge
    calc
      (∑ x ∈ moved, ∑ y : Fin q, ∑ z : Fin q, L x y z)
          ≤ ∑ x ∈ moved, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (violation σ x y z : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            apply Finset.sum_le_sum
            intro y _
            apply Finset.sum_le_sum
            intro z _
            exact hpoint x hx y z
      _ ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              L x y z * (violation σ x y z : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ moved)
            intro x _ hxnot
            apply Finset.sum_nonneg
            intro y _
            apply Finset.sum_nonneg
            intro z _
            exact mul_nonneg (hL.1 x y z) (violation_nonneg σ x y z)
  have hmoved' : (3 : ℝ) ≤ (moved.card : ℝ) := by exact_mod_cast hmoved
  linarith [hstep ▸ hmono]

theorem charge_ge_three_of_moved_ne_two (L : Fin q → Fin q → Fin q → ℝ)
    (hL : IsCoupling L) (hI : Irreducible L) (σ : Equiv.Perm (Fin q))
    (hne_two : ((Finset.univ : Finset (Fin q)).filter
      (fun x => σ x ≠ x)).card ≠ 2) :
    3 ≤ charge L σ := by
  classical
  let moved : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)
  have hne2m : moved.card ≠ 2 := by simpa [moved] using hne_two
  by_cases h0 : moved.card = 0
  · have hσid : σ = Equiv.refl (Fin q) := by
      apply Equiv.ext
      intro x
      change σ x = x
      by_contra hx
      have hxm : x ∈ moved := by simp [moved, hx]
      have hpos : 0 < moved.card := Finset.card_pos.mpr ⟨x, hxm⟩
      omega
    rw [hσid]
    exact charge_ge_three_of_perm_eq_one L hL hI
  · by_cases h1 : moved.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨x, hxeq⟩
      have hxm : x ∈ moved := by rw [hxeq]; simp
      have hxne : σ x ≠ x := (Finset.mem_filter.mp hxm).2
      let y : Fin q := σ x
      have hyx : y ≠ x := hxne
      have hym : y ∈ moved := by
        apply Finset.mem_filter.mpr
        constructor
        · simp
        · intro hsigy
          have h1' : σ y = σ x := by simpa [y] using hsigy
          exact hyx (σ.injective h1')
      have hpair_sub : ({x, y} : Finset (Fin q)) ⊆ moved := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxm
        · exact hym
      have hcard2 : ({x, y} : Finset (Fin q)).card = 2 :=
        Finset.card_pair hyx.symm
      have := Finset.card_le_card hpair_sub
      rw [hcard2] at this
      omega
    · have hge : 3 ≤ moved.card := by omega
      exact charge_ge_three_of_moved_ge_three L hL σ (by simpa [moved] using hge)

end UniformTuran
