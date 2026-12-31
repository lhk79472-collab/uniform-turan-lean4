import MathPaper.UniformTuran.Section6Transposition

/-!
# The near-equality classification for arbitrary permutations

This file combines the identity, transposition, three-cycle and
`moved ≥ 4` branches into the mixture form stated in
Lemma `lem:irreducible`.
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

lemma matrixL1_triangle (U V W : Fin q → Fin q → ℝ) :
    matrixL1 U W ≤ matrixL1 U V + matrixL1 V W := by
  classical
  unfold matrixL1
  calc
    (∑ x : Fin q, ∑ y : Fin q, |U x y - W x y|)
        ≤ ∑ x : Fin q, ∑ y : Fin q,
            (|U x y - V x y| + |V x y - W x y|) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          exact abs_sub_le _ _ _
    _ = (∑ x : Fin q, ∑ y : Fin q, |U x y - V x y|)
          + (∑ x : Fin q, ∑ y : Fin q, |V x y - W x y|) := by
        simp_rw [Finset.sum_add_distrib]

lemma abs_identityMarginal_sub_oneHot_le (a i x y : Fin q) (lam : Fin q → ℝ) :
    |identityMarginal a lam x y - identityMarginal a (oneHot i) x y|
      ≤ |lam x - oneHot i x| + |lam y - oneHot i y| := by
  classical
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y
      simp [identityMarginal]
    · unfold identityMarginal oneHot
      simp [hy]
      have hrewrite : lam y / 2 - (if y = i then (1 : ℝ) else 0) / 2
          = (lam y - (if y = i then (1 : ℝ) else 0)) / 2 := by ring
      rw [hrewrite, abs_div]
      norm_num
      have h := abs_nonneg (lam a - if a = i then (1 : ℝ) else 0)
      have h' := abs_nonneg (lam y - if y = i then (1 : ℝ) else 0)
      linarith
  · by_cases hy : y = a
    · subst y
      unfold identityMarginal oneHot
      simp [hx]
      have hrewrite : lam x / 2 - (if x = i then (1 : ℝ) else 0) / 2
          = (lam x - (if x = i then (1 : ℝ) else 0)) / 2 := by ring
      rw [hrewrite, abs_div]
      norm_num
      have h := abs_nonneg (lam x - if x = i then (1 : ℝ) else 0)
      have h' := abs_nonneg (lam a - if a = i then (1 : ℝ) else 0)
      linarith
    · by_cases hxy : x = y
      · subst y
        unfold identityMarginal oneHot
        simp [hx]
        have hrewrite : (if x = i then (1 : ℝ) else 0) / 2 - lam x / 2
            = -((lam x - (if x = i then (1 : ℝ) else 0)) / 2) := by ring
        rw [hrewrite, abs_neg, abs_div]
        norm_num
        have h := abs_nonneg (lam x - if x = i then (1 : ℝ) else 0)
        linarith
      · unfold identityMarginal oneHot
        simp [hx, hy, hxy]
        positivity

lemma sum_abs_sub_oneHot_le {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1)
    (i : Fin q) :
    (∑ x : Fin q, |lam x - oneHot i x|) ≤ 2 * (1 - lam i) := by
  classical
  have hlei := lam_le_one_of_nonneg_sum h0 hsum i
  have hteri : |lam i - oneHot i i| = 1 - lam i := by
    have hone : oneHot i i = 1 := by simp [oneHot]
    rw [hone, abs_of_nonpos (by linarith)]
    ring
  have hterother : ∀ x ∈ (Finset.univ : Finset (Fin q)).erase i,
      |lam x - oneHot i x| = lam x := by
    intro x hx
    have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
    have hone : oneHot i x = 0 := by simp [oneHot, hxi]
    rw [hone, sub_zero, abs_of_nonneg (h0 x)]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
    (fun x => |lam x - oneHot i x|) (Finset.mem_univ i)
  rw [← hsplit]
  rw [hteri]
  have hsum_erase : (∑ x ∈ (Finset.univ : Finset (Fin q)).erase i,
      |lam x - oneHot i x|)
      = ∑ x ∈ (Finset.univ : Finset (Fin q)).erase i, lam x :=
    Finset.sum_congr rfl hterother
  rw [hsum_erase]
  have hlamerase := Finset.add_sum_erase (Finset.univ : Finset (Fin q))
    lam (Finset.mem_univ i)
  linarith

lemma matrixL1_identityMarginal_oneHot_le {a i : Fin q} {lam : Fin q → ℝ}
    (h0 : ∀ j : Fin q, 0 ≤ lam j) (hsum : (∑ j : Fin q, lam j) = 1) :
    matrixL1 (identityMarginal a lam) (identityMarginal a (oneHot i))
      ≤ 4 * (q : ℝ) * (1 - lam i) := by
  classical
  have hp : ∀ x y : Fin q,
      |identityMarginal a lam x y - identityMarginal a (oneHot i) x y|
        ≤ |lam x - oneHot i x| + |lam y - oneHot i y| :=
    fun x y => abs_identityMarginal_sub_oneHot_le a i x y lam
  unfold matrixL1
  calc
    (∑ x : Fin q, ∑ y : Fin q,
        |identityMarginal a lam x y - identityMarginal a (oneHot i) x y|)
        ≤ ∑ x : Fin q, ∑ y : Fin q,
            (|lam x - oneHot i x| + |lam y - oneHot i y|) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          exact hp x y
    _ = 2 * (q : ℝ) * (∑ x : Fin q, |lam x - oneHot i x|) := by
          simp_rw [Finset.sum_add_distrib]
          have hx : (∑ x : Fin q, ∑ y : Fin q, |lam x - oneHot i x|)
              = (q : ℝ) * (∑ x : Fin q, |lam x - oneHot i x|) := by
            simp [Finset.sum_const]
            rw [Finset.mul_sum]
          have hy : (∑ x : Fin q, ∑ y : Fin q, |lam y - oneHot i y|)
              = (q : ℝ) * (∑ x : Fin q, |lam x - oneHot i x|) := by
            simpa [Finset.sum_const] using
              (Finset.sum_comm (s := (Finset.univ : Finset (Fin q)))
                (t := (Finset.univ : Finset (Fin q)))
                (f := fun x y => |lam y - oneHot i y|))
          rw [hx, hy]
          ring
    _ = 2 * (q : ℝ) * (∑ x : Fin q, |lam x - oneHot i x|) := rfl
    _ ≤ 2 * (q : ℝ) * (2 * (1 - lam i)) := by
          gcongr
          exact sum_abs_sub_oneHot_le h0 hsum i
    _ = 4 * (q : ℝ) * (1 - lam i) := by ring

lemma moved_card_le_charge {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) :
    (((Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)).card : ℝ)
      ≤ charge L σ := by
  classical
  let moved : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)
  change (moved.card : ℝ) ≤ charge L σ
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
  rw [hstep] at hmono
  exact hmono

theorem near_identityMixture_of_charge_le
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) (hI : Irreducible L)
    (σ : Equiv.Perm (Fin q)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεbound : 100 * ((q : ℝ) + 1) ^ 2 * ε ≤ 1)
    (hC : charge L σ ≤ 3 + ε) :
    ∃ a : Fin q, ∃ lam : Fin q → ℝ,
      (∀ i : Fin q, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i) = 1 ∧ lam a = 0 ∧
      l1Dist L (identityMixture a lam)
        ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := by
  classical
  let moved : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)
  have hqnonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith
  have hε100 : ε ≤ 1 / 100 := by
    have hsq : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hεthird : ε < 1 / 3 := by linarith
  have hδsmall : ((q : ℝ) + 1) * ε ≤ 1 / 4 := by nlinarith [hq1, hε0]
  have hid_bound : ε + (q : ℝ) ^ 3 * (ε + ((q : ℝ) + 1) * ε)
      ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := by
    have hcoef : (q : ℝ) ^ 4 + 2 * (q : ℝ) ^ 3 + 1
        ≤ 100 * ((q : ℝ) + 1) ^ 4 := by
      nlinarith [hqnonneg, sq_nonneg (q : ℝ), sq_nonneg ((q : ℝ) + 1),
        pow_nonneg hqnonneg 3, pow_nonneg hqnonneg 4]
    calc
      ε + (q : ℝ) ^ 3 * (ε + ((q : ℝ) + 1) * ε)
          = ((q : ℝ) ^ 4 + 2 * (q : ℝ) ^ 3 + 1) * ε := by ring
      _ ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε :=
        mul_le_mul_of_nonneg_right hcoef hε0
  have htrans_bound : (3 * (q : ℝ) ^ 3 + 1) * ε
      ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := by
    have hcoef : 3 * (q : ℝ) ^ 3 + 1 ≤ 100 * ((q : ℝ) + 1) ^ 4 := by
      nlinarith [hqnonneg, sq_nonneg (q : ℝ), sq_nonneg ((q : ℝ) + 1),
        pow_nonneg hqnonneg 3, pow_nonneg hqnonneg 4]
    exact mul_le_mul_of_nonneg_right hcoef hε0
  by_cases h0 : moved.card = 0
  · have hσid : σ = Equiv.refl (Fin q) := by
      apply Equiv.ext
      intro x
      change σ x = x
      by_contra hx
      have hxm : x ∈ moved := by simp [moved, hx]
      have hpos : 0 < moved.card := Finset.card_pos.mpr ⟨x, hxm⟩
      omega
    have hCid : charge L (Equiv.refl (Fin q)) ≤ 3 + ε := by simpa [hσid] using hC
    rcases identity_near_mixture_of_charge_le hL hI hε0 hCid hδsmall with
      ⟨a, hmiss, hlam0, hlamsum, hlam_a, hl1⟩
    exact ⟨a, identityLambda L a, hlam0, hlamsum, hlam_a, le_trans hl1 hid_bound⟩
  · by_cases h1 : moved.card = 1
    · exfalso
      rcases Finset.card_eq_one.mp h1 with ⟨x, hxeq⟩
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
    · by_cases h2 : moved.card = 2
      · have hsupp : σ.supportFinset = moved := by
          ext x
          simp [moved, Equiv.Perm.mem_supportFinset_iff]
        have hcard_supp : σ.supportFinset.card = 2 := by rw [hsupp]; exact h2
        have hswap := (Equiv.Perm.card_supportFinset_eq_two).mp hcard_supp
        rcases hswap with ⟨a, b, hab, hσ⟩
        have hC' : charge L (Equiv.swap a b) ≤ 3 + ε := by simpa [hσ] using hC
        rcases transposition_near_identityMixture_of_charge_le hL hI hab hε0
            hεthird hC' with ⟨a0, b0, hrel, hl1⟩
        have hne : a0 ≠ b0 := by
          rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        refine ⟨a0, oneHot b0, ?_, ?_, ?_, ?_⟩
        · intro i
          simp [oneHot]
          split_ifs <;> norm_num
        · simp [oneHot]
        · simp [oneHot, hne]
        · have hpoly : (10 : ℝ) ≤ 100 * ((q : ℝ) + 1) ^ 4 := by
            have hqnonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
            have hbase : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith
            have hpow : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := one_le_pow₀ hbase
            nlinarith
          nlinarith [hl1, hε0, hpoly]
      · by_cases h3 : moved.card = 3
        · exact (threeCycle_near_charge_false hL hI σ (by simpa [moved] using h3)
            hε0 hε100 hC).elim
        · have hge : 4 ≤ moved.card := by omega
          have hgc : (moved.card : ℝ) ≤ charge L σ := by
            simpa [moved] using moved_card_le_charge hL σ
          have hfour : (4 : ℝ) ≤ (moved.card : ℝ) := by exact_mod_cast hge
          linarith

lemma exists_le_sum_sq_of_nonneg_sum {lam : Fin q → ℝ}
    (h0 : ∀ i : Fin q, 0 ≤ lam i) (hsum : (∑ i : Fin q, lam i) = 1) :
    ∃ i : Fin q, (∑ j : Fin q, lam j ^ 2) ≤ lam i := by
  classical
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hsum
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin q)) lam hne with
    ⟨i, _, hmax⟩
  refine ⟨i, ?_⟩
  calc
    (∑ j : Fin q, lam j ^ 2) ≤ ∑ j : Fin q, lam j * lam i := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [h0 j, hmax j (Finset.mem_univ j)]
    _ = (∑ j : Fin q, lam j) * lam i := by rw [Finset.sum_mul]
    _ = lam i := by rw [hsum, one_mul]

theorem near_identityMixture_frobDefect
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) (hI : Irreducible L)
    (σ : Equiv.Perm (Fin q)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεbound : 100 * ((q : ℝ) + 1) ^ 2 * ε ≤ 1)
    (hC : charge L σ ≤ 3 + ε) :
    ∃ a : Fin q, ∃ lam : Fin q → ℝ,
      (∀ i : Fin q, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i) = 1 ∧ lam a = 0 ∧
      1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margXY L) ∧
      1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margXZ L) ∧
      1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margYZ L) ∧
      frobDefect (margXY L)
        ≤ 7 / 4 - 3 / 4 * (∑ i : Fin q, lam i ^ 2)
            + 1000 * ((q : ℝ) + 1) ^ 4 * ε ∧
      frobDefect (margXZ L)
        ≤ 7 / 4 - 3 / 4 * (∑ i : Fin q, lam i ^ 2)
            + 1000 * ((q : ℝ) + 1) ^ 4 * ε ∧
      frobDefect (margYZ L)
        ≤ 7 / 4 - 3 / 4 * (∑ i : Fin q, lam i ^ 2)
            + 1000 * ((q : ℝ) + 1) ^ 4 * ε := by
  classical
  rcases near_identityMixture_of_charge_le hL hI σ hε0 hεbound hC with
    ⟨a, lam, h0, hsum, hlam_a, hl1⟩
  let R : ℝ := 100 * ((q : ℝ) + 1) ^ 4 * ε
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hXY := abs_frobDefect_margXY_identityMixture_le hL h0 hsum hlam_a hl1
  have hXZ := abs_frobDefect_margXZ_identityMixture_le hL h0 hsum hlam_a hl1
  have hYZ := abs_frobDefect_margYZ_identityMixture_le hL h0 hsum hlam_a hl1
  have hXYm := one_le_frobDefect_margXY_identityMixture h0 hsum hlam_a
  have hXZm := one_le_frobDefect_margXZ_identityMixture h0 hsum hlam_a
  have hYZm := one_le_frobDefect_margYZ_identityMixture h0 hsum hlam_a
  have hXYf := frobDefect_margXY_identityMixture hlam_a hsum
  have hXZf := frobDefect_margXZ_identityMixture hlam_a hsum
  have hYZf := frobDefect_margYZ_identityMixture hlam_a hsum
  have hXYa := abs_le.mp hXY
  have hXZa := abs_le.mp hXZ
  have hYZa := abs_le.mp hYZ
  have h1000 : 2 * R ≤ 1000 * ((q : ℝ) + 1) ^ 4 * ε := by
    dsimp [R]
    nlinarith
  refine ⟨a, lam, h0, hsum, hlam_a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hXYa.1, hXYm, h1000]
  · linarith [hXZa.1, hXZm, h1000]
  · linarith [hYZa.1, hYZm, h1000]
  · rw [← hXYf]; linarith [hXYa.2, h1000]
  · rw [← hXZf]; linarith [hXZa.2, h1000]
  · rw [← hYZf]; linarith [hYZa.2, h1000]

lemma exists_weight_near_one_of_model_defect_le {lam : Fin q → ℝ}
    {T δ : ℝ} (h0 : ∀ i : Fin q, 0 ≤ lam i)
    (hsum : (∑ i : Fin q, lam i) = 1)
    (hbound : 7 / 4 - 3 / 4 * (∑ i : Fin q, lam i ^ 2) ≤ 1 + δ + T) :
    ∃ i : Fin q, 1 - (4 / 3) * (δ + T) ≤ lam i := by
  have hS := exists_le_sum_sq_of_nonneg_sum h0 hsum
  rcases hS with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  linarith

theorem one_weight_of_any_frobDefect_le
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) (hI : Irreducible L)
    (σ : Equiv.Perm (Fin q)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ)
    (hεbound : 100 * ((q : ℝ) + 1) ^ 2 * ε ≤ 1)
    (hC : charge L σ ≤ 3 + ε)
    (hD : frobDefect (margXY L) ≤ 1 + δ
      ∨ frobDefect (margXZ L) ≤ 1 + δ
      ∨ frobDefect (margYZ L) ≤ 1 + δ) :
    ∃ a : Fin q, ∃ lam : Fin q → ℝ,
      (∀ i : Fin q, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i) = 1 ∧ lam a = 0 ∧
      ∃ i : Fin q,
        1 - (4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε) ≤ lam i := by
  classical
  rcases near_identityMixture_of_charge_le hL hI σ hε0 hεbound hC with
    ⟨a, lam, h0, hsum, ha, hl1⟩
  have hXY := abs_frobDefect_margXY_identityMixture_le hL h0 hsum ha hl1
  have hXZ := abs_frobDefect_margXZ_identityMixture_le hL h0 hsum ha hl1
  have hYZ := abs_frobDefect_margYZ_identityMixture_le hL h0 hsum ha hl1
  have hXYf := frobDefect_margXY_identityMixture ha hsum
  have hXZf := frobDefect_margXZ_identityMixture ha hsum
  have hYZf := frobDefect_margYZ_identityMixture ha hsum
  have hbound : 7 / 4 - 3 / 4 * (∑ i : Fin q, lam i ^ 2)
      ≤ 1 + δ + 200 * ((q : ℝ) + 1) ^ 4 * ε := by
    rcases hD with hxy | hxz | hyz
    · have h := (abs_le.mp hXY).1
      have heta : 2 * (100 * ((q : ℝ) + 1) ^ 4 * ε)
          ≤ 200 * ((q : ℝ) + 1) ^ 4 * ε := by nlinarith
      linarith [hxy, h, heta, hXYf]
    · have h := (abs_le.mp hXZ).1
      have heta : 2 * (100 * ((q : ℝ) + 1) ^ 4 * ε)
          ≤ 200 * ((q : ℝ) + 1) ^ 4 * ε := by nlinarith
      linarith [hxz, h, heta, hXZf]
    · have h := (abs_le.mp hYZ).1
      have heta : 2 * (100 * ((q : ℝ) + 1) ^ 4 * ε)
          ≤ 200 * ((q : ℝ) + 1) ^ 4 * ε := by nlinarith
      linarith [hyz, h, heta, hYZf]
  rcases exists_weight_near_one_of_model_defect_le
      h0 hsum hbound with ⟨i, hi⟩
  exact ⟨a, lam, h0, hsum, ha, i, hi⟩

theorem near_halfBlock_of_any_frobDefect_le
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) (hI : Irreducible L)
    (σ : Equiv.Perm (Fin q)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ)
    (hεbound : 100 * ((q : ℝ) + 1) ^ 2 * ε ≤ 1)
    (hC : charge L σ ≤ 3 + ε)
    (hD : frobDefect (margXY L) ≤ 1 + δ
      ∨ frobDefect (margXZ L) ≤ 1 + δ
      ∨ frobDefect (margYZ L) ≤ 1 + δ) :
    ∃ a : Fin q, ∃ lam : Fin q → ℝ,
      (∀ i : Fin q, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i) = 1 ∧ lam a = 0 ∧
      ∃ i : Fin q,
        1 - (4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε) ≤ lam i ∧
        matrixL1 (margXY L) (identityMarginal a (oneHot i))
          ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
            + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε)) ∧
        matrixL1 (margXZ L) (identityMarginal a (oneHot i))
          ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
            + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε)) ∧
        matrixL1 (margYZ L) (identityMarginal a (oneHot i))
          ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
            + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε)) := by
  classical
  rcases near_identityMixture_of_charge_le hL hI σ hε0 hεbound hC with
    ⟨a, lam, h0, hsum, ha, hl1⟩
  have hXY := abs_frobDefect_margXY_identityMixture_le hL h0 hsum ha hl1
  have hXZ := abs_frobDefect_margXZ_identityMixture_le hL h0 hsum ha hl1
  have hYZ := abs_frobDefect_margYZ_identityMixture_le hL h0 hsum ha hl1
  have hXYf := frobDefect_margXY_identityMixture ha hsum
  have hXZf := frobDefect_margXZ_identityMixture ha hsum
  have hYZf := frobDefect_margYZ_identityMixture ha hsum
  have hbound : 7 / 4 - 3 / 4 * (∑ j : Fin q, lam j ^ 2)
      ≤ 1 + δ + 200 * ((q : ℝ) + 1) ^ 4 * ε := by
    rcases hD with hxy | hxz | hyz
    · have h := (abs_le.mp hXY).1
      have heta : 2 * (100 * ((q : ℝ) + 1) ^ 4 * ε)
          ≤ 200 * ((q : ℝ) + 1) ^ 4 * ε := by nlinarith
      linarith [hxy, h, heta, hXYf]
    · have h := (abs_le.mp hXZ).1
      have heta : 2 * (100 * ((q : ℝ) + 1) ^ 4 * ε)
          ≤ 200 * ((q : ℝ) + 1) ^ 4 * ε := by nlinarith
      linarith [hxz, h, heta, hXZf]
    · have h := (abs_le.mp hYZ).1
      have heta : 2 * (100 * ((q : ℝ) + 1) ^ 4 * ε)
          ≤ 200 * ((q : ℝ) + 1) ^ 4 * ε := by nlinarith
      linarith [hyz, h, heta, hYZf]
  rcases exists_weight_near_one_of_model_defect_le h0 hsum hbound with ⟨i, hi⟩
  have hmi : matrixL1 (margXY L) (identityMarginal a lam)
      ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := by
    have hm : margXY (identityMixture a lam) = identityMarginal a lam := by
      funext x y
      exact margXY_identityMixture ha hsum x y
    calc
      matrixL1 (margXY L) (identityMarginal a lam)
          = matrixL1 (margXY L) (margXY (identityMixture a lam)) := by rw [← hm]
      _ ≤ l1Dist L (identityMixture a lam) := matrixL1_margXY_le_l1Dist L _
      _ ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := hl1
  have hmiXZ : matrixL1 (margXZ L) (identityMarginal a lam)
      ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := by
    have hm : margXZ (identityMixture a lam) = identityMarginal a lam := by
      funext x y
      exact margXZ_identityMixture ha hsum x y
    calc
      matrixL1 (margXZ L) (identityMarginal a lam)
          = matrixL1 (margXZ L) (margXZ (identityMixture a lam)) := by rw [← hm]
      _ ≤ l1Dist L (identityMixture a lam) := matrixL1_margXZ_le_l1Dist L _
      _ ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := hl1
  have hmiYZ : matrixL1 (margYZ L) (identityMarginal a lam)
      ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := by
    have hm : margYZ (identityMixture a lam) = identityMarginal a lam := by
      funext x y
      exact margYZ_identityMixture ha hsum x y
    calc
      matrixL1 (margYZ L) (identityMarginal a lam)
          = matrixL1 (margYZ L) (margYZ (identityMixture a lam)) := by rw [← hm]
      _ ≤ l1Dist L (identityMixture a lam) := matrixL1_margYZ_le_l1Dist L _
      _ ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε := hl1
  have hdist := matrixL1_identityMarginal_oneHot_le (a := a) (i := i) h0 hsum
  have h1i : 1 - lam i ≤ (4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε) := by linarith
  have hdXY := matrixL1_triangle (margXY L) (identityMarginal a lam)
    (identityMarginal a (oneHot i))
  have hdXZ := matrixL1_triangle (margXZ L) (identityMarginal a lam)
    (identityMarginal a (oneHot i))
  have hdYZ := matrixL1_triangle (margYZ L) (identityMarginal a lam)
    (identityMarginal a (oneHot i))
  refine ⟨a, lam, h0, hsum, ha, i, hi, ?_, ?_, ?_⟩
  · nlinarith [hmi, hdXY, hdist, h1i]
  · nlinarith [hmiXZ, hdXZ, hdist, h1i]
  · nlinarith [hmiYZ, hdYZ, hdist, h1i]


lemma sum_abs_lam_sub_oneHot {q : ℕ} {lam : Fin q → ℝ}
    (h0 : ∀ j : Fin q, 0 ≤ lam j) (hsum : (∑ j : Fin q, lam j) = 1)
    (i : Fin q) :
    (∑ y : Fin q, |lam y - oneHot i y|) = 2 * (1 - lam i) := by
  classical
  have hile : lam i ≤ 1 := by
    have h := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    simpa [hsum] using h
  have hself : |lam i - oneHot i i| = 1 - lam i := by
    simp [oneHot, abs_of_nonpos (by linarith : lam i - 1 ≤ 0)]
  have hrest : (∑ y ∈ (Finset.univ.erase i), |lam y - oneHot i y|)
      = ∑ y ∈ (Finset.univ.erase i), lam y := by
    apply Finset.sum_congr rfl
    intro y hy
    have hyi : y ≠ i := (Finset.mem_erase.mp hy).1
    simp [oneHot, hyi, abs_of_nonneg (h0 y)]
  have hsumrest : (∑ y ∈ (Finset.univ.erase i), lam y) = 1 - lam i := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin q)) lam (Finset.mem_univ i)
    linarith
  rw [← Finset.sum_erase_add _ (fun y => |lam y - oneHot i y|) (Finset.mem_univ i)]
  rw [hself, hrest, hsumrest]
  ring

lemma matrixL1_identityMarginal_oneHot_le_three {q : ℕ} {a i : Fin q}
    {lam : Fin q → ℝ} (hai : i ≠ a) (hla : lam a = 0)
    (h0 : ∀ j : Fin q, 0 ≤ lam j) (hsum : (∑ j : Fin q, lam j) = 1) :
    matrixL1 (identityMarginal a lam) (identityMarginal a (oneHot i))
      ≤ 3 * (1 - lam i) := by
  classical
  have hile : lam i ≤ 1 := by
    have h := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    simpa [hsum] using h
  have hsumabs := sum_abs_lam_sub_oneHot h0 hsum i
  have hhalf : ∀ u v : ℝ, |u / 2 - v / 2| = |u - v| / 2 := by
    intro u v
    rw [← sub_div, abs_div]
    norm_num
  let dg : Fin q → ℝ := fun x => lam x - oneHot i x
  let t1 : Fin q → Fin q → ℝ := fun x y => if x = a then |dg y| / 2 else 0
  let t2 : Fin q → Fin q → ℝ := fun x y => if y = a then |dg x| / 2 else 0
  let t3 : Fin q → Fin q → ℝ := fun x y =>
    if x ≠ a ∧ y ≠ a ∧ x = y then |dg x| / 2 else 0
  have hpoint : ∀ x y : Fin q,
      |identityMarginal a lam x y - identityMarginal a (oneHot i) x y|
        ≤ t1 x y + t2 x y + t3 x y := by
    intro x y
    dsimp [t1, t2, t3, dg]
    by_cases hx : x = a <;> by_cases hy : y = a <;> by_cases hxy : x = y
    all_goals simp [identityMarginal, oneHot, hx, hy, hxy, hla, hai, hai.symm, hhalf]
    all_goals try rw [abs_sub_comm]
    all_goals try linarith [abs_nonneg (lam y - oneHot i y), abs_nonneg (lam x - oneHot i x)]
  have hsumt1 : (∑ x : Fin q, ∑ y : Fin q, t1 x y) = 1 - lam i := by
    dsimp [t1, dg]
    rw [Finset.sum_eq_single a]
    · simp only [if_true]
      calc
        (∑ y : Fin q, |lam y - oneHot i y| / 2)
            = (∑ y : Fin q, |lam y - oneHot i y|) / 2 := by
              simp_rw [div_eq_mul_inv]
              rw [Finset.sum_mul]
        _ = 1 - lam i := by rw [hsumabs]; ring
    · intro x _ hx
      simp [hx]
    · intro hmem
      exact (hmem (Finset.mem_univ a)).elim
  have hsumt2 : (∑ x : Fin q, ∑ y : Fin q, t2 x y) = 1 - lam i := by
    dsimp [t2, dg]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · simp only [if_true]
      calc
        (∑ x : Fin q, |lam x - oneHot i x| / 2)
            = (∑ x : Fin q, |lam x - oneHot i x|) / 2 := by
              simp_rw [div_eq_mul_inv]
              rw [Finset.sum_mul]
        _ = 1 - lam i := by rw [hsumabs]; ring
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro x _
      simp [hy]
    · intro hmem
      exact (hmem (Finset.mem_univ a)).elim
  have hsumt3 : (∑ x : Fin q, ∑ y : Fin q, t3 x y) = 1 - lam i := by
    dsimp [t3, dg]
    have hinner : ∀ x : Fin q,
        (∑ y : Fin q, if x ≠ a ∧ y ≠ a ∧ x = y then |lam x - oneHot i x| / 2 else 0)
        = if x ≠ a then |lam x - oneHot i x| / 2 else 0 := by
      intro x
      by_cases hx : x = a
      · simp [hx]
      · rw [Finset.sum_eq_single x]
        · simp [hx]
        · intro y _ hyx
          simp [hyx, Ne.symm hyx]
        · intro hmem
          exact (hmem (Finset.mem_univ x)).elim
    simp_rw [hinner]
    have hzeroa : (if a ≠ a then |lam a - oneHot i a| / 2 else (0:ℝ)) = 0 := by simp
    rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin q))
      (fun x => if x ≠ a then |lam x - oneHot i x| / 2 else 0) (Finset.mem_univ a)]
    simp only [hzeroa, zero_add]
    have herase_eq : (∑ x ∈ (Finset.univ.erase a),
        (if x ≠ a then |lam x - oneHot i x| / 2 else 0))
        = ∑ x ∈ (Finset.univ.erase a), |lam x - oneHot i x| / 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      simp [hxa]
    rw [herase_eq]
    have herase : (∑ x ∈ (Finset.univ.erase a), |lam x - oneHot i x| / 2)
        = (∑ x ∈ (Finset.univ.erase a), |lam x - oneHot i x|) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
    rw [herase]
    have hsumerase : (∑ x ∈ (Finset.univ.erase a), |lam x - oneHot i x|)
        = ∑ x : Fin q, |lam x - oneHot i x| := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin q))
        (fun x => |lam x - oneHot i x|) (Finset.mem_univ a)
      have hz : |lam a - oneHot i a| = 0 := by simp [oneHot, hla, hai.symm]
      linarith
    rw [hsumerase, hsumabs]
    ring
  calc
    matrixL1 (identityMarginal a lam) (identityMarginal a (oneHot i))
        = ∑ x : Fin q, ∑ y : Fin q,
            |identityMarginal a lam x y - identityMarginal a (oneHot i) x y| := rfl
    _ ≤ ∑ x : Fin q, ∑ y : Fin q, (t1 x y + t2 x y + t3 x y) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          exact hpoint x y
    _ = (∑ x : Fin q, ∑ y : Fin q, t1 x y)
          + (∑ x : Fin q, ∑ y : Fin q, t2 x y)
          + (∑ x : Fin q, ∑ y : Fin q, t3 x y) := by
          simp_rw [Finset.sum_add_distrib]
    _ = 3 * (1 - lam i) := by rw [hsumt1, hsumt2, hsumt3]; ring

theorem near_identityMixture_of_charge_le_uniform
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) (hI : Irreducible L)
    (σ : Equiv.Perm (Fin q)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεsmall : ε ≤ 1 / 100)
    (hC : charge L σ ≤ 3 + ε) :
    ∃ a : Fin q, ∃ lam : Fin q → ℝ,
      (∀ i : Fin q, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i) = 1 ∧ lam a = 0 ∧
      l1Dist L (identityMixture a lam) ≤ 38 * ε := by
  classical
  let moved : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter (fun x => σ x ≠ x)
  have hε2 : 2 * ε ≤ 1 / 4 := by linarith
  have hε100 : ε ≤ 1 / 100 := hεsmall
  have hεthird : ε < 1 / 3 := by linarith
  by_cases h0 : moved.card = 0
  · have hσid : σ = Equiv.refl (Fin q) := by
      apply Equiv.ext
      intro x
      change σ x = x
      by_contra hx
      have hxm : x ∈ moved := by simp [moved, hx]
      have hpos : 0 < moved.card := Finset.card_pos.mpr ⟨x, hxm⟩
      omega
    have hCid : charge L (Equiv.refl (Fin q)) ≤ 3 + ε := by simpa [hσid] using hC
    rcases exists_missing_diagonal_of_irreducible hL hI with ⟨a, hmiss⟩
    have hB := identity_massB_bounds_const hL hε0 hmiss hCid
    have hSpos : 0 < massB L a := by linarith [hB.1]
    refine ⟨a, identityLambda L a, ?_, ?_, ?_, ?_⟩
    · intro i
      exact identityLambda_nonneg hL hSpos i
    · exact sum_identityLambda_eq_one hSpos.ne'
    · simp [identityLambda]
    · exact identity_l1_dist_le_const hL hε0 hmiss hCid hε2
  · by_cases h1 : moved.card = 1
    · exfalso
      rcases Finset.card_eq_one.mp h1 with ⟨x, hxeq⟩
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
    · by_cases h2 : moved.card = 2
      · have hsupp : σ.supportFinset = moved := by
          ext x
          simp [moved, Equiv.Perm.mem_supportFinset_iff]
        have hcard_supp : σ.supportFinset.card = 2 := by rw [hsupp]; exact h2
        have hswap := (Equiv.Perm.card_supportFinset_eq_two).mp hcard_supp
        rcases hswap with ⟨a, b, hab, hσ⟩
        have hC' : charge L (Equiv.swap a b) ≤ 3 + ε := by simpa [hσ] using hC
        rcases transposition_near_identityMixture_of_charge_le hL hI hab hε0
            hεthird hC' with ⟨a0, b0, hrel, hl1⟩
        have hne : a0 ≠ b0 := by
          rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        refine ⟨a0, oneHot b0, ?_, ?_, ?_, ?_⟩
        · intro i
          simp [oneHot]
          split_ifs <;> norm_num
        · simp [oneHot]
        · simp [oneHot, hne]
        · have hle : l1Dist L (identityMixture a0 (oneHot b0)) ≤ 38 * ε := by
            nlinarith [hl1, hε0]
          exact hle
      · by_cases h3 : moved.card = 3
        · exact (threeCycle_near_charge_false hL hI σ (by simpa [moved] using h3)
            hε0 hε100 hC).elim
        · have hge : 4 ≤ moved.card := by omega
          have hgc : (moved.card : ℝ) ≤ charge L σ := by
            simpa [moved] using moved_card_le_charge hL σ
          have hfour : (4 : ℝ) ≤ (moved.card : ℝ) := by exact_mod_cast hge
          linarith
end UniformTuran
