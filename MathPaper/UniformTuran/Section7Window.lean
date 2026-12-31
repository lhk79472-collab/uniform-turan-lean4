import MathPaper.UniformTuran.Section7Universal
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# Consecutive-window structure

This file starts the formalization of `lem:window`.
`GoodMatchingLaw p r` records the cycle condition from the statement:
`p` is a product of transpositions and one three-cycle, and
`r = p` or `r = p⁻¹`.
-/

namespace UniformTuran

variable {q : ℕ}

/-- A matching array whose two defining permutations have the cycle shape
from `lem:window`. -/
def GoodMatchingLaw (p r : Equiv.Perm (Fin q)) : Prop :=
  ∃ k : ℕ, p.cycleType = Multiset.replicate k 2 + ({3} : Multiset ℕ)
    ∧ 2 * k + 3 = q ∧ (r = p ∨ r = p⁻¹)

lemma GoodMatchingLaw_movedCount_eq {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    movedCount p = q := by
  rcases hp with ⟨k, hcycle, hk, hr⟩
  have hsum : p.cycleType.sum = q := by
    rw [hcycle]
    simp [Multiset.sum_replicate]
    omega
  calc
    movedCount p = p.supportFinset.card := movedCount_eq_supportFinset_card p
    _ = p.cycleType.sum := (Equiv.Perm.sum_cycleType p).symm
    _ = q := hsum

lemma GoodMatchingLaw_fixedCount_eq_zero {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    fixedCount p = 0 := by
  have hm := GoodMatchingLaw_movedCount_eq hp
  have h := fixedCount_add_movedCount p
  omega

lemma GoodMatchingLaw_r_fixedCount_eq_zero {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    fixedCount r = 0 := by
  rcases hp with ⟨k, hcycle, hk, hr⟩
  have hp0 : fixedCount p = 0 := by
    apply GoodMatchingLaw_fixedCount_eq_zero
    exact ⟨k, hcycle, hk, hr⟩
  have hpm : movedCount p = q := by
    apply GoodMatchingLaw_movedCount_eq
    exact ⟨k, hcycle, hk, hr⟩
  have hrm : movedCount r = q := by
    rcases hr with h | h
    · rw [h]; exact hpm
    · rw [h, movedCount_inv]; exact hpm
  have h := fixedCount_add_movedCount r
  omega

/-- The matching array with support `(z, p z, r (p z))`. -/
noncomputable def paperMatchingArray (p r : Equiv.Perm (Fin q)) :
    Fin q → Fin q → Fin q → ℝ :=
  matchingArray p (r * p)

lemma paperMatchingArray_isCoupling (p r : Equiv.Perm (Fin q)) :
    IsCoupling (paperMatchingArray p r) :=
  matchingArray_isCoupling p (r * p)

lemma fixedCount_inv_eq_zero {q : ℕ} {π : Equiv.Perm (Fin q)}
    (h : fixedCount π = 0) : fixedCount π⁻¹ = 0 := by
  have h1 : movedCount π = q := by
    have := fixedCount_add_movedCount π
    omega
  have h2 : movedCount π⁻¹ = q := by
    rw [movedCount_inv]
    exact h1
  have := fixedCount_add_movedCount π⁻¹
  omega

lemma GoodMatchingLaw_windowT_eq_zero
    {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
  windowT (fourTuple (paperMatchingArray p r) (paperMatchingArray p r)
      (paperMatchingArray p r) (paperMatchingArray p r)) = 0 := by
  unfold paperMatchingArray
  rw [windowT_fourTuple_matching]
  simp_rw [show ∀ π : Equiv.Perm (Fin q),
    (π.symm : Equiv.Perm (Fin q)) = π⁻¹ by intro π; rfl]
  have h1 : p⁻¹ * p * p⁻¹ = p⁻¹ := by group
  have h2 : p⁻¹ * (r * p) * (r * p)⁻¹ = p⁻¹ := by group
  have h3 : (r * p)⁻¹ * (r * p) * (p * (r * p)⁻¹) = r⁻¹ := by group
  have h4 : (p * (r * p)⁻¹) * ((r * p) * p⁻¹) * (p * (r * p)⁻¹) = r⁻¹ := by
    group
  rw [h1, h2, h3, h4]
  have hp0 : fixedCount p = 0 := GoodMatchingLaw_fixedCount_eq_zero hp
  have hr0 : fixedCount r = 0 := GoodMatchingLaw_r_fixedCount_eq_zero hp
  have hpinv : fixedCount p⁻¹ = 0 := fixedCount_inv_eq_zero hp0
  have hrinv : fixedCount r⁻¹ = 0 := fixedCount_inv_eq_zero hr0
  rw [hpinv, hrinv]
  norm_num

lemma GoodMatchingLaw_windowL_eq_three_of_sq
    {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) (hsq : movedCount (p ^ 2) = 3) :
    windowL (fourTuple (paperMatchingArray p r) (paperMatchingArray p r)
      (paperMatchingArray p r) (paperMatchingArray p r)) = 3 := by
  unfold paperMatchingArray
  rw [windowL_fourTuple_matching]
  simp_rw [show ∀ π : Equiv.Perm (Fin q),
    (π.symm : Equiv.Perm (Fin q)) = π⁻¹ by intro π; rfl]
  simp_rw [q_sub_fixedCount_eq_movedCount]
  have hpi1 : (r * p)⁻¹ * ((r * p) * p⁻¹) * p * (r * p)⁻¹ = (r * p)⁻¹ := by
    group
  have hpi2 : (r * p)⁻¹ * ((r * p) * p⁻¹) * (r * p) * p⁻¹ = p⁻¹ * r := by
    group
  have hpi3 : p⁻¹ * ((r * p) * p⁻¹) * p * (p * (r * p)⁻¹)
      = p⁻¹ * r * p * r⁻¹ := by
    group
  rw [hpi1, hpi2, hpi3]
  have hsqinv : movedCount (p⁻¹ ^ 2) = 3 := by
    have : p⁻¹ ^ 2 = (p ^ 2)⁻¹ := by group
    rw [this, movedCount_inv, hsq]
  rcases hp with ⟨k, hcycle, hk, hr⟩
  rcases hr with h | h
  · subst r
    have h1 : (p * p)⁻¹ = p⁻¹ ^ 2 := by group
    have h2 : p⁻¹ * p = (1 : Equiv.Perm (Fin q)) := by group
    have h3 : 1 * p * p⁻¹ = (1 : Equiv.Perm (Fin q)) := by group
    rw [h1, h2, h3, hsqinv]
    norm_num [movedCount]

  · subst r
    have h1 : (p⁻¹ * p)⁻¹ = (1 : Equiv.Perm (Fin q)) := by group
    have h2 : p⁻¹ * p⁻¹ = p⁻¹ ^ 2 := by group
    have h3 : p⁻¹ ^ 2 * p * p⁻¹⁻¹ = (1 : Equiv.Perm (Fin q)) := by group
    rw [h1, h2, h3, hsqinv]
    norm_num [movedCount]

lemma GoodMatchingLaw_factor_card_two_or_three {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) {c : Equiv.Perm (Fin q)}
    (hc : c ∈ p.cycleFactorsFinset) :
    c.supportFinset.card = 2 ∨ c.supportFinset.card = 3 := by
  rcases hp with ⟨k, hcycle, hk, hr⟩
  have hmem : c.supportFinset.card ∈ p.cycleType := by
    rw [Equiv.Perm.cycleType_def]
    exact Multiset.mem_map.mpr ⟨c, by simpa using hc, rfl⟩
  rw [hcycle] at hmem
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hmem
  rcases hmem with h2 | h3
  · left
    exact h2.2
  · right
    exact h3

lemma GoodMatchingLaw_count_three {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) : p.cycleType.count 3 = 1 := by
  rcases hp with ⟨k, hcycle, hk, hr⟩
  rw [hcycle]
  simp [Multiset.count_replicate]

lemma cycleFactor_pow_two_apply {q : ℕ} {p c : Equiv.Perm (Fin q)}
    (hc : c ∈ p.cycleFactorsFinset) {x : Fin q} (hx : x ∈ c.supportFinset) :
    (p ^ 2) x = (c ^ 2) x := by
  have hcprop := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc)
  have hcxne : c x ≠ x := by simpa using (Equiv.Perm.mem_supportFinset_iff.mp hx)
  have hcxmem : c x ∈ c.supportFinset := by
    rw [Equiv.Perm.mem_supportFinset_iff]
    intro hccx
    apply hcxne
    apply c.injective
    simpa using hccx
  have hpx : p x = c x := (hcprop.2 x hx).symm
  have hpcx : p (c x) = c (c x) := (hcprop.2 (c x) hcxmem).symm
  calc
    (p ^ 2) x = p (p x) := by rw [pow_two, Equiv.Perm.mul_apply]
    _ = p (c x) := by rw [hpx]
    _ = c (c x) := hpcx
    _ = (c ^ 2) x := by rw [pow_two, Equiv.Perm.mul_apply]

lemma cycleFactor_pow_two_apply_of_card_two {q : ℕ} {p c : Equiv.Perm (Fin q)}
    (hc : c ∈ p.cycleFactorsFinset) (hcard : c.supportFinset.card = 2)
    {x : Fin q} (hx : x ∈ c.supportFinset) :
    (p ^ 2) x = x := by
  have hcprop := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc)
  have hord : orderOf c = c.supportFinset.card := hcprop.1.orderOf
  have hc2 : c ^ 2 = 1 := by
    have hp := pow_orderOf_eq_one c
    rw [hord, hcard] at hp
    exact hp
  rw [cycleFactor_pow_two_apply hc hx, hc2]
  simp

lemma cycleFactor_pow_two_apply_of_card_three {q : ℕ} {p c : Equiv.Perm (Fin q)}
    (hc : c ∈ p.cycleFactorsFinset) (hcard : c.supportFinset.card = 3)
    {x : Fin q} (hx : x ∈ c.supportFinset) :
    (p ^ 2) x ≠ x := by
  have hcprop := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc)
  have hord : orderOf c = c.supportFinset.card := hcprop.1.orderOf
  have hc2supp : (c ^ 2).supportFinset = c.supportFinset := by
    apply hcprop.1.supportFinset_pow_of_pos_of_lt_orderOf (n := 2)
    · norm_num
    · rw [hord, hcard]
      norm_num
  have hx2 : x ∈ (c ^ 2).supportFinset := by simpa [hc2supp] using hx
  have h2x : (c ^ 2) x ≠ x := by
    simpa using (Equiv.Perm.mem_supportFinset_iff.mp hx2)
  rw [cycleFactor_pow_two_apply hc hx]
  exact h2x

lemma GoodMatchingLaw_movedCount_sq_eq_three
    {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    movedCount (p ^ 2) = 3 := by
  classical
  let F := p.cycleFactorsFinset
  let S := F.filter (fun c : Equiv.Perm (Fin q) => c.supportFinset.card = 3)
  have hScard : S.card = 1 := by
    have hc := GoodMatchingLaw_count_three hp
    rw [Equiv.Perm.CycleType.count_def] at hc
    have hc' : (F.attach.filter (fun c : F => (c : Equiv.Perm (Fin q)).supportFinset.card = 3)).card = 1 := by
      simpa [F, Fintype.card_subtype] using hc
    have hfa := Finset.filter_attach
      (p := fun c : Equiv.Perm (Fin q) => c.supportFinset.card = 3) F
    have hcard := congrArg Finset.card hfa
    simp only [Finset.card_map] at hcard
    rw [hcard] at hc'
    simpa [S] using hc'
  have hcard23 : ∀ c ∈ F,
      c.supportFinset.card = 2 ∨ c.supportFinset.card = 3 := by
    intro c hc
    exact GoodMatchingLaw_factor_card_two_or_three hp hc
  have hsupp : (p ^ 2).supportFinset = S.biUnion (fun c => c.supportFinset) := by
    ext x
    rw [Equiv.Perm.mem_supportFinset_iff]
    constructor
    · intro hx
      have hpx : x ∈ p.supportFinset := by
        rw [Equiv.Perm.mem_supportFinset_iff]
        intro hpfix
        apply hx
        rw [pow_two, Equiv.Perm.mul_apply, hpfix]
        exact hpfix
      have hpart := Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hpx
      rcases hpart with ⟨c, hcF, hxc⟩
      rcases hcard23 c hcF with h2 | h3
      · exfalso
        exact hx (cycleFactor_pow_two_apply_of_card_two hcF h2 hxc)
      · exact Finset.mem_biUnion.mpr ⟨c, by simp [S, F, hcF, h3], hxc⟩
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨c, hcS, hxc⟩
      have hcF : c ∈ F := (Finset.mem_filter.mp hcS).1
      have hcard3 : c.supportFinset.card = 3 := (Finset.mem_filter.mp hcS).2
      exact cycleFactor_pow_two_apply_of_card_three hcF hcard3 hxc
  have hdisjS : (S : Set (Equiv.Perm (Fin q))).PairwiseDisjoint
      (fun c => c.supportFinset) := by
    intro a ha b hb hab
    have haF : a ∈ F := (Finset.mem_filter.mp ha).1
    have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
    have hd := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (f := p) haF hbF hab
    exact hd.disjoint_supportFinset
  rw [movedCount_eq_supportFinset_card, hsupp]
  rw [Finset.card_biUnion hdisjS]
  have hsum : (∑ c ∈ S, c.supportFinset.card) = 3 := by
    calc
      (∑ c ∈ S, c.supportFinset.card) = ∑ c ∈ S, 3 := by
        apply Finset.sum_congr rfl
        intro c hc
        exact (Finset.mem_filter.mp hc).2
      _ = S.card * 3 := by simp
      _ = 3 := by rw [hScard]
  exact hsum

lemma GoodMatchingLaw_windowL_eq_three
    {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    windowL (fourTuple (paperMatchingArray p r) (paperMatchingArray p r)
      (paperMatchingArray p r) (paperMatchingArray p r)) = 3 :=
  GoodMatchingLaw_windowL_eq_three_of_sq hp
    (GoodMatchingLaw_movedCount_sq_eq_three hp)

lemma GoodMatchingLaw_window_good
    {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    windowL (fourTuple (paperMatchingArray p r) (paperMatchingArray p r)
      (paperMatchingArray p r) (paperMatchingArray p r)) = 3
    ∧ windowT (fourTuple (paperMatchingArray p r) (paperMatchingArray p r)
      (paperMatchingArray p r) (paperMatchingArray p r)) = 0 :=
  ⟨GoodMatchingLaw_windowL_eq_three hp, GoodMatchingLaw_windowT_eq_zero hp⟩

/-- `lem:window`, in ε–δ form: couplings whose four-copy window
values are close to `(3,0)` are `ℓ¹`-close to a good matching array. -/
def WindowRigidityStatement : Prop :=
  ∀ qseq : ℕ → ℕ, (∀ n, Odd (qseq n)) →
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n) →
    ∀ Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ,
      (∀ n, IsCoupling (Cseq n)) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        |windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∃ p r : Equiv.Perm (Fin (qseq n)),
          GoodMatchingLaw p r
            ∧ l1Dist (Cseq n) (paperMatchingArray p r) < ε

noncomputable def HalfBlockMarginals {q : ℕ}
    (L : Fin q → Fin q → Fin q → ℝ) (ε δ : ℝ) : Prop :=
  ∃ a : Fin q, ∃ lam : Fin q → ℝ, ∃ i : Fin q,
    (∀ j : Fin q, 0 ≤ lam j) ∧ (∑ j : Fin q, lam j) = 1 ∧ lam a = 0 ∧
    1 - (4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε) ≤ lam i ∧
    matrixL1 (margXY L) (identityMarginal a (oneHot i))
      ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
        + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε))
    ∧ matrixL1 (margXZ L) (identityMarginal a (oneHot i))
      ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
        + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε))
    ∧ matrixL1 (margYZ L) (identityMarginal a (oneHot i))
      ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
        + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε))

lemma window_good_of_goodMatchingLaw {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    windowL (fourTuple (paperMatchingArray p r) (paperMatchingArray p r)
      (paperMatchingArray p r) (paperMatchingArray p r)) = 3
  ∧ windowT (fourTuple (paperMatchingArray p r) (paperMatchingArray p r)
      (paperMatchingArray p r) (paperMatchingArray p r)) = 0 :=
  GoodMatchingLaw_window_good hp

lemma GoodMatchingLaw_windowFunctional_eq_three
    {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    windowFunctional (fourTuple (paperMatchingArray p r) (paperMatchingArray p r)
      (paperMatchingArray p r) (paperMatchingArray p r)) = 3 := by
  rw [windowFunctional, GoodMatchingLaw_windowL_eq_three hp,
    GoodMatchingLaw_windowT_eq_zero hp]
  norm_num

lemma irreducible_zero_frobDefect_ge_of_windowL_le
    {q : ℕ} {L : Fin 4 → Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ v : Fin 4, IsCoupling (L v)) (hI0 : Irreducible (L 0))
    (hsmall : windowL L ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2)) :
    1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
        ≤ frobDefect (margXY (L 0))
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
        ≤ frobDefect (margXZ (L 0))
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
        ≤ frobDefect (margYZ (L 0)) := by
  classical
  obtain ⟨σ1, σ2, σ3, hle⟩ :=
    exists_pairFailureCharge_le_windowL_of_irreducible_zero L hL hI0
  let R : Fin q → Fin q → Fin q → ℝ :=
    relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) (L 0)
  let σ' : Equiv.Perm (Fin q) := σ2⁻¹ * σ3⁻¹ * σ1
  have hRc : IsCoupling R :=
    isCoupling_relabel3 (hL 0) (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRi : Irreducible R :=
    irreducible_relabel3 hI0 (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hch : charge R σ' = pairFailureCharge (L 0) σ1 σ2 σ3 := by
    dsimp [R, σ']
    exact charge_relabel_eq_pairFailureCharge (L 0) σ1 σ2 σ3
  have hC : charge R σ' ≤ windowL L := by
    rw [hch]
    exact hle
  have hC2 : charge R σ' ≤ 3 + (windowL L - 3) := by linarith
  have hW3 : 3 ≤ windowL L :=
    windowL_ge_three_of_irreducible_zero L hL hI0
  have hε0 : 0 ≤ windowL L - 3 := by linarith
  have hdenpos : 0 < 100 * ((q : ℝ) + 1) ^ 2 := by positivity
  have hsub : windowL L - 3 ≤ 1 / (100 * ((q : ℝ) + 1) ^ 2) := by linarith
  have hεbound : 100 * ((q : ℝ) + 1) ^ 2 * (windowL L - 3) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hsub (le_of_lt hdenpos)
    have hcancel : 100 * ((q : ℝ) + 1) ^ 2
        * (1 / (100 * ((q : ℝ) + 1) ^ 2)) = 1 := by
      field_simp [hdenpos.ne']
    linarith
  have hnear := near_identityMixture_frobDefect hRc hRi σ' hε0 hεbound hC2
  rcases hnear with ⟨a, lam, hprops⟩
  rcases hprops with ⟨hl0, hl1, hla, hXY, hXZ, hYZ, hrest⟩
  have hdef := frobDefect_relabel3 (L 0) (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  refine ⟨?_, ?_, ?_⟩
  · simpa [R, hdef.1] using hXY
  · simpa [R, hdef.2.1] using hXZ
  · simpa [R, hdef.2.2] using hYZ

lemma common_irreducible_cycle_defects_ge
    {q : ℕ} {C : Fin q → Fin q → Fin q → ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2)) :
    1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL (fourTuple C C C C) - 3)
        ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL (fourTuple C C C C) - 3)
        ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 3 2
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL (fourTuple C C C C) - 3)
        ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 2 1 3 := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let ε : ℝ := windowL L - 3
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v
    fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  have hsmallL : windowL L ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2) := by
    simpa [L] using hsmall
  have hdef := irreducible_zero_frobDefect_ge_of_windowL_le hL hI0 hsmallL
  have hxy : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margXY C) := by
    simpa [L, fourTuple, ε] using hdef.1
  have hxz : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margXZ C) := by
    simpa [L, fourTuple, ε] using hdef.2.1
  have hyz : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margYZ C) := by
    simpa [L, fourTuple, ε] using hdef.2.2
  have hxyt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (fun a b => margXY C b a) := by
    rw [frobDefect_transpose]
    exact hxy
  have hxzt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (fun a b => margXZ C b a) := by
    rw [frobDefect_transpose]
    exact hxz
  have hyzt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (fun a b => margYZ C b a) := by
    rw [frobDefect_transpose]
    exact hyz
  have hA0c : IsCoupling2 (marginAt L 0 3 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hA1c : IsCoupling2 (marginAt L 1 0 2) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 (marginAt L 2 1 3) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 (marginAt L 3 2 0) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  have hA0d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 0 3 1) := by
    rw [show marginAt L 0 3 1 = fun a b => margXZ C b a by
      simpa [L, fourTuple] using marginAt_zero_three_one L]
    exact hxzt
  have hA1d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 1 0 2) := by
    rw [show marginAt L 1 0 2 = margXY C by
      simpa [L, fourTuple] using marginAt_one_zero_two L]
    exact hxy
  have hAd := (trace4_defect_ge_half_all_pairs hA0c hA1c hA2c hA3c).1
  have hAg : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ (q : ℝ) - quadOriented L 0 1 2 3 := by
    dsimp [quadOriented]
    linarith
  have hB0c : IsCoupling2 (marginAt L 0 2 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
  have hB1c : IsCoupling2 (marginAt L 1 0 3) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
  have hB3c : IsCoupling2 (marginAt L 3 1 2) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
  have hB2c : IsCoupling2 (marginAt L 2 3 0) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
  have hB0d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 0 2 1) := by
    rw [show marginAt L 0 2 1 = fun a b => margXY C b a by
      simpa [L, fourTuple] using marginAt_zero_two_one L]
    exact hxyt
  have hB1d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 1 0 3) := by
    rw [show marginAt L 1 0 3 = margXZ C by
      simpa [L, fourTuple] using marginAt_one_zero_three L]
    exact hxz
  have hBd := (trace4_defect_ge_half_all_pairs hB0c hB1c hB3c hB2c).1
  have hBg : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ (q : ℝ) - quadOriented L 0 1 3 2 := by
    dsimp [quadOriented]
    linarith
  have hC0c : IsCoupling2 (marginAt L 0 3 2) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 2)
      (by decide) (by decide) (by decide)
  have hC2c : IsCoupling2 (marginAt L 2 0 1) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 0) (succ := 1)
      (by decide) (by decide) (by decide)
  have hC1c : IsCoupling2 (marginAt L 1 2 3) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 2) (succ := 3)
      (by decide) (by decide) (by decide)
  have hC3c : IsCoupling2 (marginAt L 3 1 0) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 0)
      (by decide) (by decide) (by decide)
  have hC0d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 0 3 2) := by
    rw [show marginAt L 0 3 2 = fun a b => margYZ C b a by
      simpa [L, fourTuple] using marginAt_zero_three_two L]
    exact hyzt
  have hC2d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 2 0 1) := by
    rw [show marginAt L 2 0 1 = margXY C by
      simpa [L, fourTuple] using marginAt_two_zero_one L]
    exact hxy
  have hCd := (trace4_defect_ge_half_all_pairs hC0c hC2c hC1c hC3c).1
  have hCg : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ (q : ℝ) - quadOriented L 0 2 1 3 := by
    dsimp [quadOriented]
    linarith
  dsimp only [L, ε] at hAg hBg hCg ⊢
  exact ⟨hAg, hBg, hCg⟩

lemma common_irreducible_cycle_defects_le
    {q : ℕ} {C : Fin q → Fin q → Fin q → ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2)) :
    (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3
        ≤ 1 + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
            * (windowL (fourTuple C C C C) - 3)
    ∧ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 3 2
        ≤ 1 + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
            * (windowL (fourTuple C C C C) - 3)
    ∧ (q : ℝ) - quadOriented (fourTuple C C C C) 0 2 1 3
        ≤ 1 + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
            * (windowL (fourTuple C C C C) - 3) := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let ε : ℝ := windowL L - 3
  let K : ℝ := 1000 * ((q : ℝ) + 1) ^ 4
  have hge := common_irreducible_cycle_defects_ge hC hI hsmall
  have hsum : ((q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3)
        + ((q : ℝ) - quadOriented (fourTuple C C C C) 0 1 3 2)
        + ((q : ℝ) - quadOriented (fourTuple C C C C) 0 2 1 3)
      = windowL (fourTuple C C C C) := by
    unfold windowL
    ring
  have h1 : (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3
      ≤ 1 + (1 + 2000 * ((q : ℝ) + 1) ^ 4) * ε := by
    nlinarith [hge.1, hge.2.1, hge.2.2, hsum]
  have h2 : (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 3 2
      ≤ 1 + (1 + 2000 * ((q : ℝ) + 1) ^ 4) * ε := by
    nlinarith [hge.1, hge.2.1, hge.2.2, hsum]
  have h3 : (q : ℝ) - quadOriented (fourTuple C C C C) 0 2 1 3
      ≤ 1 + (1 + 2000 * ((q : ℝ) + 1) ^ 4) * ε := by
    nlinarith [hge.1, hge.2.1, hge.2.2, hsum]
  dsimp only [ε] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma common_irreducible_marginals_frobDefect_ge
    {q : ℕ} {C : Fin q → Fin q → Fin q → ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2)) :
    let ε := windowL (fourTuple C C C C) - 3
    1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margXY C)
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margXZ C)
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margYZ C)
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (fun a b => margXY C b a)
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (fun a b => margXZ C b a)
    ∧ 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (fun a b => margYZ C b a) := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v
    fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  have hsmallL : windowL L ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2) := by
    simpa [L] using hsmall
  have hdef := irreducible_zero_frobDefect_ge_of_windowL_le hL hI0 hsmallL
  have hxy : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
      ≤ frobDefect (margXY C) := by simpa [L, fourTuple] using hdef.1
  have hxz : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
      ≤ frobDefect (margXZ C) := by simpa [L, fourTuple] using hdef.2.1
  have hyz : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
      ≤ frobDefect (margYZ C) := by simpa [L, fourTuple] using hdef.2.2
  have hxyt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
      ≤ frobDefect (fun a b => margXY C b a) := by
    rw [frobDefect_transpose]
    exact hxy
  have hxzt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
      ≤ frobDefect (fun a b => margXZ C b a) := by
    rw [frobDefect_transpose]
    exact hxz
  have hyzt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * (windowL L - 3)
      ≤ frobDefect (fun a b => margYZ C b a) := by
    rw [frobDefect_transpose]
    exact hyz
  dsimp only [L] at hxy hxz hyz hxyt hxzt hyzt ⊢
  exact ⟨hxy, hxz, hyz, hxyt, hxzt, hyzt⟩

lemma common_irreducible_marginals_frobDefect_le
    {q : ℕ} {C : Fin q → Fin q → Fin q → ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2)) :
    frobDefect (margXY C)
        ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4)
          * (windowL (fourTuple C C C C) - 3)
    ∧ frobDefect (margXZ C)
        ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4)
          * (windowL (fourTuple C C C C) - 3)
    ∧ frobDefect (margYZ C)
        ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4)
          * (windowL (fourTuple C C C C) - 3)
    ∧ frobDefect (fun a b => margXY C b a)
        ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4)
          * (windowL (fourTuple C C C C) - 3)
    ∧ frobDefect (fun a b => margXZ C b a)
        ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4)
          * (windowL (fourTuple C C C C) - 3)
    ∧ frobDefect (fun a b => margYZ C b a)
        ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4)
          * (windowL (fourTuple C C C C) - 3) := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let ε : ℝ := windowL L - 3
  let Uc : ℝ := 1 + 2000 * ((q : ℝ) + 1) ^ 4
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v
    fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  have hsmallL : windowL L ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2) := by
    simpa [L] using hsmall
  have hdef := irreducible_zero_frobDefect_ge_of_windowL_le hL hI0 hsmallL
  have hxy : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margXY C) := by
    simpa [L, fourTuple, ε] using hdef.1
  have hxz : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margXZ C) := by
    simpa [L, fourTuple, ε] using hdef.2.1
  have hyz : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε ≤ frobDefect (margYZ C) := by
    simpa [L, fourTuple, ε] using hdef.2.2
  have hxyt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (fun a b => margXY C b a) := by
    rw [frobDefect_transpose]; exact hxy
  have hxzt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (fun a b => margXZ C b a) := by
    rw [frobDefect_transpose]; exact hxz
  have hyzt : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (fun a b => margYZ C b a) := by
    rw [frobDefect_transpose]; exact hyz
  have hle := common_irreducible_cycle_defects_le hC hI hsmall
  have hA0c : IsCoupling2 (marginAt L 0 3 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hA1c : IsCoupling2 (marginAt L 1 0 2) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 (marginAt L 2 1 3) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 (marginAt L 3 2 0) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  have hA0d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 0 3 1) := by
    rw [show marginAt L 0 3 1 = fun a b => margXZ C b a by
      simpa [L, fourTuple] using marginAt_zero_three_one L]
    exact hxzt
  have hA1d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 1 0 2) := by
    rw [show marginAt L 1 0 2 = margXY C by
      simpa [L, fourTuple] using marginAt_one_zero_two L]
    exact hxy
  have hA2d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 2 1 3) := by
    rw [show marginAt L 2 1 3 = margYZ C by
      simpa [L, fourTuple] using marginAt_two_one_three L]
    exact hyz
  have hA3d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 3 2 0) := by
    rw [show marginAt L 3 2 0 = fun a b => margXZ C b a by
      simpa [L, fourTuple] using marginAt_three_two_zero L]
    exact hxzt
  have hAall := trace4_defect_ge_half_all_pairs hA0c hA1c hA2c hA3c
  have hA01 := hAall.1
  have hA23 := hAall.2.2.2.2.2
  have hleA : (q : ℝ) - trace4 (marginAt L 0 3 1) (marginAt L 1 0 2)
        (marginAt L 2 1 3) (marginAt L 3 2 0) ≤ 1 + Uc * ε := by
    simpa [quadOriented, Uc, L, ε] using hle.1
  have hXYup : frobDefect (margXY C) ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4) * ε := by
    have h := hA01
    have h' := hA1d
    have h0' := hA0d
    have e1 : frobDefect (marginAt L 1 0 2) = frobDefect (margXY C) := by
      rw [show marginAt L 1 0 2 = margXY C by
        simpa [L, fourTuple] using marginAt_one_zero_two L]
    dsimp [Uc] at hleA
    nlinarith [h, h', h0', hleA, e1]
  have hYZup : frobDefect (margYZ C) ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4) * ε := by
    have h := hA23
    have h2 := hA2d
    have h3 := hA3d
    have e2 : frobDefect (marginAt L 2 1 3) = frobDefect (margYZ C) := by
      rw [show marginAt L 2 1 3 = margYZ C by
        simpa [L, fourTuple] using marginAt_two_one_three L]
    dsimp [Uc] at hleA
    nlinarith [h, h2, h3, hleA, e2]
  have hB0c : IsCoupling2 (marginAt L 0 2 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
  have hB1c : IsCoupling2 (marginAt L 1 0 3) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
  have hB3c : IsCoupling2 (marginAt L 3 1 2) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
  have hB2c : IsCoupling2 (marginAt L 2 3 0) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
  have hB0d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 0 2 1) := by
    rw [show marginAt L 0 2 1 = fun a b => margXY C b a by
      simpa [L, fourTuple] using marginAt_zero_two_one L]
    exact hxyt
  have hB1d : 1 - 1000 * ((q : ℝ) + 1) ^ 4 * ε
      ≤ frobDefect (marginAt L 1 0 3) := by
    rw [show marginAt L 1 0 3 = margXZ C by
      simpa [L, fourTuple] using marginAt_one_zero_three L]
    exact hxz
  have hB01 := (trace4_defect_ge_half_all_pairs hB0c hB1c hB3c hB2c).1
  have hleB : (q : ℝ) - trace4 (marginAt L 0 2 1) (marginAt L 1 0 3)
        (marginAt L 3 1 2) (marginAt L 2 3 0) ≤ 1 + Uc * ε := by
    simpa [quadOriented, Uc, L, ε] using hle.2.1
  have hXZup : frobDefect (margXZ C) ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4) * ε := by
    have h := hB01
    have h1 := hB1d
    have h0 := hB0d
    have e1 : frobDefect (marginAt L 1 0 3) = frobDefect (margXZ C) := by
      rw [show marginAt L 1 0 3 = margXZ C by
        simpa [L, fourTuple] using marginAt_one_zero_three L]
    dsimp [Uc] at hleB
    nlinarith [h, h1, h0, hleB, e1]
  have hXYtup : frobDefect (fun a b => margXY C b a)
      ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4) * ε := by
    rw [frobDefect_transpose]
    exact hXYup
  have hXZtup : frobDefect (fun a b => margXZ C b a)
      ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4) * ε := by
    rw [frobDefect_transpose]
    exact hXZup
  have hYZtup : frobDefect (fun a b => margYZ C b a)
      ≤ 1 + (2 + 5000 * ((q : ℝ) + 1) ^ 4) * ε := by
    rw [frobDefect_transpose]
    exact hYZup
  dsimp only [L, ε] at hXYup hXZup hYZup hXYtup hXZtup hYZtup ⊢
  exact ⟨hXYup, hXZup, hYZup, hXYtup, hXZtup, hYZtup⟩


lemma common_irreducible_halfBlock
    {q : ℕ} {C : Fin q → Fin q → Fin q → ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2)) :
    ∃ σ1 σ2 σ3 : Equiv.Perm (Fin q),
      HalfBlockMarginals
        (relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) C)
        (windowL (fourTuple C C C C) - 3)
        ((2 + 5000 * ((q : ℝ) + 1) ^ 4)
          * (windowL (fourTuple C C C C) - 3)) := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let ε : ℝ := windowL L - 3
  let δ : ℝ := (2 + 5000 * ((q : ℝ) + 1) ^ 4) * ε
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v
    fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  have hsmallL : windowL L ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2) := by
    simpa [L] using hsmall
  obtain ⟨σ1, σ2, σ3, hle⟩ :=
    exists_pairFailureCharge_le_windowL_of_irreducible_zero L hL hI0
  have hleC : pairFailureCharge C σ1 σ2 σ3 ≤ windowL L := by
    simpa [L, fourTuple] using hle
  let R : Fin q → Fin q → Fin q → ℝ :=
    relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) C
  let σ' : Equiv.Perm (Fin q) := σ2⁻¹ * σ3⁻¹ * σ1
  have hRc : IsCoupling R :=
    isCoupling_relabel3 hC (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRi : Irreducible R :=
    irreducible_relabel3 hI (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hch : charge R σ' = pairFailureCharge C σ1 σ2 σ3 := by
    dsimp [R, σ']
    exact charge_relabel_eq_pairFailureCharge C σ1 σ2 σ3
  have hW3 : 3 ≤ windowL L :=
    windowL_ge_three_of_irreducible_zero L hL hI0
  have hε0 : 0 ≤ ε := by dsimp [ε]; linarith
  have hdenpos : 0 < 100 * ((q : ℝ) + 1) ^ 2 := by positivity
  have hsub : windowL L - 3 ≤ 1 / (100 * ((q : ℝ) + 1) ^ 2) := by linarith
  have hεbound : 100 * ((q : ℝ) + 1) ^ 2 * ε ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hsub (le_of_lt hdenpos)
    have hcancel : 100 * ((q : ℝ) + 1) ^ 2
        * (1 / (100 * ((q : ℝ) + 1) ^ 2)) = 1 := by
      field_simp [hdenpos.ne']
    dsimp [ε]
    linarith
  have hcharge : charge R σ' ≤ 3 + ε := by
    rw [hch]
    dsimp [ε]
    linarith [hleC]
  have hcoef : 0 ≤ 2 + 5000 * ((q : ℝ) + 1) ^ 4 := by positivity
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    exact mul_nonneg hcoef hε0
  have hup := common_irreducible_marginals_frobDefect_le hC hI hsmall
  have hdrel := frobDefect_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hDxy : frobDefect (margXY R) ≤ 1 + δ := by
    rw [hdrel.1]
    dsimp [δ, ε, L] at hup ⊢
    exact hup.1
  have hD : frobDefect (margXY R) ≤ 1 + δ
      ∨ frobDefect (margXZ R) ≤ 1 + δ
      ∨ frobDefect (margYZ R) ≤ 1 + δ := Or.inl hDxy
  have hnear := near_halfBlock_of_any_frobDefect_le hRc hRi σ'
    hε0 hδ0 hεbound hcharge hD
  rcases hnear with ⟨a, lam, h0, hsum, ha, i, hi, hXY, hXZ, hYZ⟩
  refine ⟨σ1, σ2, σ3, ?_⟩
  dsimp [HalfBlockMarginals]
  refine ⟨a, lam, i, h0, hsum, ha, ?_, hXY, hXZ, hYZ⟩
  exact hi

noncomputable def halfBlockMatrix (a i : Fin q) : Fin q → Fin q → ℝ :=
  identityMarginal a (oneHot i)

lemma halfBlockMatrix_symm (a i x y : Fin q) :
    halfBlockMatrix a i x y = halfBlockMatrix a i y x := by
  unfold halfBlockMatrix identityMarginal oneHot
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y
      simp
    · simp [hy]
  · by_cases hy : y = a
    · subst y
      simp [hx]
    · by_cases hxy : x = y
      · subst y
        simp [hx]
      · have hyx : y ≠ x := fun h => hxy h.symm
        simp [hx, hy, hxy, hyx]

lemma halfBlockMatrix_row_block {a i : Fin q} (hai : a ≠ i) {x : Fin q}
    (hx : x = a ∨ x = i) (z : Fin q) :
    halfBlockMatrix a i x z = if z = a ∨ z = i then (1 / 2 : ℝ) else 0 := by
  unfold halfBlockMatrix identityMarginal oneHot
  have hia : i ≠ a := Ne.symm hai
  rcases hx with h | h
  · subst x
    by_cases hza : z = a
    · subst z
      simp
    · by_cases hzi : z = i
      · subst z
        simp [hza, hai, hia]
      · have hiz : i ≠ z := fun hh => hzi hh.symm
        simp [hza, hzi, hiz, hai, hia]
  · subst x
    by_cases hza : z = a
    · subst z
      simp [hai, hia]
    · by_cases hzi : z = i
      · subst z
        simp [hai, hia]
        norm_num
      · have hiz : i ≠ z := fun hh => hzi hh.symm
        simp [hza, hzi, hiz, hai, hia]

lemma halfBlockMatrix_row_other {a i x : Fin q} (hxa : x ≠ a) (hxi : x ≠ i)
    (z : Fin q) :
    halfBlockMatrix a i x z = if z = x then (1 : ℝ) else 0 := by
  unfold halfBlockMatrix identityMarginal oneHot
  by_cases hza : z = a
  · subst z
    simp [hxa, hxi, Ne.symm hxa]
  · by_cases hzx : z = x
    · subst z
      simp [hxa, hxi]
    · have hxz : x ≠ z := fun h => hzx h.symm
      simp [hxa, hxi, hza, hzx, hxz]

lemma sum_two_point_indicator (a i : Fin q) (hai : a ≠ i) (X Y : ℝ) :
    (∑ z : Fin q, (if z = a then X else if z = i then Y else 0)) = X + Y := by
  classical
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin q))
    (fun z : Fin q => if z = a then X else if z = i then Y else 0)
    (Finset.mem_univ a)]
  have hi_mem : i ∈ (Finset.univ : Finset (Fin q)).erase a := by
    simp [hai.symm]
  have hsum : (∑ z ∈ (Finset.univ : Finset (Fin q)).erase a,
      (if z = a then X else if z = i then Y else 0)) = Y := by
    rw [Finset.sum_eq_single i]
    · simp [hai.symm]
    · intro z hz hzi
      have hznew : z ≠ i := hzi
      have hza : z ≠ a := (Finset.mem_erase.mp hz).1
      simp [hza, hznew]
    · intro h
      exact (h hi_mem).elim
  rw [hsum]
  simp

lemma halfBlockMatrix_mul_self {a i : Fin q} (hai : a ≠ i) :
    matMul (halfBlockMatrix a i) (halfBlockMatrix a i) = halfBlockMatrix a i := by
  classical
  funext x y
  unfold matMul
  by_cases hx : x = a ∨ x = i
  · have hrow : ∀ z : Fin q,
        halfBlockMatrix a i x z =
          if z = a ∨ z = i then (1 / 2 : ℝ) else 0 :=
      fun z => halfBlockMatrix_row_block hai hx z
    have hsum : (∑ z : Fin q,
          halfBlockMatrix a i x z * halfBlockMatrix a i z y)
        = (1 / 2 : ℝ) * halfBlockMatrix a i a y
          + (1 / 2 : ℝ) * halfBlockMatrix a i i y := by
      have hpoint : ∀ z : Fin q,
          halfBlockMatrix a i x z * halfBlockMatrix a i z y
            = if z = a then (1 / 2 : ℝ) * halfBlockMatrix a i a y
              else if z = i then (1 / 2 : ℝ) * halfBlockMatrix a i i y
              else 0 := by
        intro z
        by_cases hza : z = a
        · subst z
          simp [hrow]
        · by_cases hzi : z = i
          · subst z
            simp [hrow, hza]
          · have hnot : ¬(z = a ∨ z = i) := by
              intro h
              rcases h with h | h
              · exact hza h
              · exact hzi h
            simp [hrow z, hza, hzi, hnot]
      calc
        (∑ z : Fin q, halfBlockMatrix a i x z * halfBlockMatrix a i z y)
            = ∑ z : Fin q,
                (if z = a then (1 / 2 : ℝ) * halfBlockMatrix a i a y
                  else if z = i then (1 / 2 : ℝ) * halfBlockMatrix a i i y
                  else 0) := Finset.sum_congr rfl (fun z _ => hpoint z)
        _ = _ := sum_two_point_indicator a i hai _ _
    rw [hsum]
    have ha_y := halfBlockMatrix_row_block hai (Or.inl rfl) y
    have hi_y := halfBlockMatrix_row_block hai (Or.inr rfl) y
    have hxy := hrow y
    rw [ha_y, hi_y, hxy]
    by_cases hy : y = a ∨ y = i <;> simp [hy] <;> norm_num
  · have hxa : x ≠ a := fun h => hx (Or.inl h)
    have hxi : x ≠ i := fun h => hx (Or.inr h)
    have hrow : ∀ z : Fin q,
        halfBlockMatrix a i x z = if z = x then (1 : ℝ) else 0 :=
      fun z => halfBlockMatrix_row_other hxa hxi z
    calc
      (∑ z : Fin q, halfBlockMatrix a i x z * halfBlockMatrix a i z y)
          = ∑ z : Fin q, (if z = x then (1 : ℝ) else 0)
              * halfBlockMatrix a i z y := by
            apply Finset.sum_congr rfl
            intro z _
            rw [hrow z]
      _ = halfBlockMatrix a i x y := by
            rw [Finset.sum_eq_single x]
            · simp
            · intro z _ hzx
              have hne : z ≠ x := hzx
              simp [hne]
            · intro h
              exact (h (Finset.mem_univ x)).elim

lemma matTranspose_halfBlockMatrix (a i : Fin q) :
    matTranspose (halfBlockMatrix a i) = halfBlockMatrix a i := by
  funext x y
  exact halfBlockMatrix_symm a i y x

lemma halfBlockMatrix_mul_transpose {a i : Fin q} (hai : a ≠ i) :
    matMul (halfBlockMatrix a i) (matTranspose (halfBlockMatrix a i))
      = halfBlockMatrix a i := by
  rw [matTranspose_halfBlockMatrix, halfBlockMatrix_mul_self hai]

lemma matTranspose_mul_halfBlockMatrix {a i : Fin q} (hai : a ≠ i) :
    matMul (matTranspose (halfBlockMatrix a i)) (halfBlockMatrix a i)
      = halfBlockMatrix a i := by
  rw [matTranspose_halfBlockMatrix, halfBlockMatrix_mul_self hai]

lemma halfBlockMatrix_mul_apply {a i : Fin q} (hai : a ≠ i)
    (V : Fin q → Fin q → ℝ) (x z : Fin q) :
    matMul (halfBlockMatrix a i) V x z
      = if x = a ∨ x = i then (V a z + V i z) / 2 else V x z := by
  classical
  unfold matMul
  by_cases hx : x = a ∨ x = i
  · have hrow : ∀ y : Fin q,
        halfBlockMatrix a i x y =
          if y = a ∨ y = i then (1 / 2 : ℝ) else 0 :=
      fun y => halfBlockMatrix_row_block hai hx y
    have hpoint : ∀ y : Fin q,
        halfBlockMatrix a i x y * V y z
          = if y = a then (1 / 2 : ℝ) * V a z
            else if y = i then (1 / 2 : ℝ) * V i z
            else 0 := by
      intro y
      by_cases hya : y = a
      · subst y
        simp [hrow]
      · by_cases hyi : y = i
        · subst y
          simp [hrow, hya]
        · have hnot : ¬(y = a ∨ y = i) := by
            intro h
            rcases h with h | h
            · exact hya h
            · exact hyi h
          simp [hrow y, hya, hyi, hnot]
    calc
      (∑ y : Fin q, halfBlockMatrix a i x y * V y z)
          = ∑ y : Fin q,
              (if y = a then (1 / 2 : ℝ) * V a z
                else if y = i then (1 / 2 : ℝ) * V i z
                else 0) := Finset.sum_congr rfl (fun y _ => hpoint y)
      _ = (1 / 2 : ℝ) * V a z + (1 / 2 : ℝ) * V i z :=
          sum_two_point_indicator a i hai _ _
      _ = (V a z + V i z) / 2 := by ring
      _ = _ := by simp [hx]
  · have hxa : x ≠ a := fun h => hx (Or.inl h)
    have hxi : x ≠ i := fun h => hx (Or.inr h)
    have hrow : ∀ y : Fin q,
        halfBlockMatrix a i x y = if y = x then (1 : ℝ) else 0 :=
      fun y => halfBlockMatrix_row_other hxa hxi y
    calc
      (∑ y : Fin q, halfBlockMatrix a i x y * V y z)
          = V x z := by
            rw [Finset.sum_eq_single x]
            · simp [hrow x]
            · intro y _ hyx
              have hne : y ≠ x := hyx
              simp [hrow y, hne]
            · intro h
              exact (h (Finset.mem_univ x)).elim
      _ = _ := by simp [hx]



lemma halfBlockMatrix_isCoupling2 {a i : Fin q} (hai : a ≠ i) :
    IsCoupling2 (halfBlockMatrix a i) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x = a ∨ x = i
    · rw [halfBlockMatrix_row_block hai hx y]
      split_ifs <;> norm_num
    · have hxa : x ≠ a := fun h => hx (Or.inl h)
      have hxi : x ≠ i := fun h => hx (Or.inr h)
      rw [halfBlockMatrix_row_other hxa hxi y]
      split_ifs <;> norm_num
  · intro x
    by_cases hx : x = a ∨ x = i
    · have hpt : ∀ y : Fin q,
          halfBlockMatrix a i x y
            = (if y = a then (1 / 2 : ℝ) else if y = i then (1 / 2 : ℝ) else 0) := by
        intro y
        rw [halfBlockMatrix_row_block hai hx y]
        by_cases hya : y = a
        · subst y
          simp
        · by_cases hyi : y = i
          · subst y
            simp [hya]
          · simp [hya, hyi]
      rw [Finset.sum_congr rfl (fun y _ => hpt y)]
      rw [sum_two_point_indicator a i hai (1 / 2) (1 / 2)]
      norm_num
    · have hxa : x ≠ a := fun h => hx (Or.inl h)
      have hxi : x ≠ i := fun h => hx (Or.inr h)
      have hpt : ∀ y : Fin q,
          halfBlockMatrix a i x y = if y = x then (1 : ℝ) else 0 :=
        fun y => halfBlockMatrix_row_other hxa hxi y
      rw [Finset.sum_congr rfl (fun y _ => hpt y)]
      simp
  · intro y
    have hrow : (∑ x : Fin q, halfBlockMatrix a i y x) = 1 := by
      by_cases hy : y = a ∨ y = i
      · have hpt : ∀ x : Fin q,
            halfBlockMatrix a i y x
              = (if x = a then (1 / 2 : ℝ) else if x = i then (1 / 2 : ℝ) else 0) := by
          intro x
          rw [halfBlockMatrix_row_block hai hy x]
          by_cases hxa : x = a
          · subst x
            simp
          · by_cases hxi : x = i
            · subst x
              simp [hxa]
            · simp [hxa, hxi]
        rw [Finset.sum_congr rfl (fun x _ => hpt x)]
        rw [sum_two_point_indicator a i hai (1 / 2) (1 / 2)]
        norm_num
      · have hya : y ≠ a := fun h => hy (Or.inl h)
        have hyi : y ≠ i := fun h => hy (Or.inr h)
        have hpt : ∀ x : Fin q,
            halfBlockMatrix a i y x = if x = y then (1 : ℝ) else 0 :=
          fun x => halfBlockMatrix_row_other hya hyi x
        rw [Finset.sum_congr rfl (fun x _ => hpt x)]
        simp
    calc
      (∑ x : Fin q, halfBlockMatrix a i x y)
          = ∑ x : Fin q, halfBlockMatrix a i y x := by
            apply Finset.sum_congr rfl
            intro x _
            exact halfBlockMatrix_symm a i x y
      _ = 1 := hrow

noncomputable def matrixTrace (A : Fin q → Fin q → ℝ) : ℝ :=
  ∑ x : Fin q, A x x

lemma matMul_assoc (A B C : Fin q → Fin q → ℝ) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  classical
  funext x y
  unfold matMul
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

lemma matrixTrace_matMul_comm (A B : Fin q → Fin q → ℝ) :
    matrixTrace (matMul A B) = matrixTrace (matMul B A) := by
  classical
  unfold matrixTrace matMul
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma trace4_eq_matrixTrace_matMul (U V W X : Fin q → Fin q → ℝ) :
    trace4 U V W X
      = matrixTrace (matMul (matMul U V) (matMul W X)) := by
  classical
  unfold trace4 matrixTrace matMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma matrixTrace_matMul_le_sqrt (A B : Fin q → Fin q → ℝ) :
    matrixTrace (matMul A B)
      ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  classical
  let f : Fin q × Fin q → ℝ := fun p => A p.1 p.2
  let g : Fin q × Fin q → ℝ := fun p => B p.2 p.1
  have h := Real.sum_mul_le_sqrt_mul_sqrt
    (Finset.univ : Finset (Fin q × Fin q)) f g
  have hf : (∑ p : Fin q × Fin q, f p ^ 2) = frobSq A := by
    dsimp [f]
    unfold frobSq
    rw [Fintype.sum_prod_type]
  have hg : (∑ p : Fin q × Fin q, g p ^ 2) = frobSq B := by
    dsimp [g]
    unfold frobSq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hlhs : (∑ p : Fin q × Fin q, f p * g p)
      = matrixTrace (matMul A B) := by
    rw [Fintype.sum_prod_type]
    unfold matrixTrace matMul
    apply Finset.sum_congr rfl
    intro x _
    rfl
  rw [hlhs, hf, hg] at h
  exact h

lemma trace4_le_sqrt (U V W X : Fin q → Fin q → ℝ) :
    trace4 U V W X
      ≤ Real.sqrt (frobSq (matMul U V))
        * Real.sqrt (frobSq (matMul W X)) := by
  rw [trace4_eq_matrixTrace_matMul]
  exact matrixTrace_matMul_le_sqrt (matMul U V) (matMul W X)

lemma frobSq_eq_trace_transpose_mul (A : Fin q → Fin q → ℝ) :
    frobSq A = matrixTrace (matMul (matTranspose A) A) := by
  classical
  unfold frobSq matrixTrace matMul matTranspose
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma frobSq_matMul_halfBlockMatrix {a i b j : Fin q}
    (hai : a ≠ i) (hbj : b ≠ j) :
    frobSq (matMul (halfBlockMatrix a i) (halfBlockMatrix b j))
      = matrixTrace (matMul (halfBlockMatrix a i) (halfBlockMatrix b j)) := by
  rw [frobSq_eq_trace_transpose_mul]
  rw [matTranspose_matMul]
  rw [matTranspose_halfBlockMatrix b j, matTranspose_halfBlockMatrix a i]
  have hUU : matMul (halfBlockMatrix a i) (halfBlockMatrix a i)
      = halfBlockMatrix a i := halfBlockMatrix_mul_self hai
  have hVV : matMul (halfBlockMatrix b j) (halfBlockMatrix b j)
      = halfBlockMatrix b j := halfBlockMatrix_mul_self hbj
  calc
    matrixTrace (matMul (matMul (halfBlockMatrix b j) (halfBlockMatrix a i))
        (matMul (halfBlockMatrix a i) (halfBlockMatrix b j)))
        = matrixTrace (matMul (halfBlockMatrix b j)
            (matMul (halfBlockMatrix a i)
              (matMul (halfBlockMatrix a i) (halfBlockMatrix b j)))) := by
              rw [matMul_assoc]
    _ = matrixTrace (matMul (halfBlockMatrix b j)
          (matMul (halfBlockMatrix a i) (halfBlockMatrix b j))) := by
              rw [← matMul_assoc (halfBlockMatrix a i)
                (halfBlockMatrix a i) (halfBlockMatrix b j), hUU]
    _ = matrixTrace (matMul (halfBlockMatrix a i) (halfBlockMatrix b j)) := by
              rw [matrixTrace_matMul_comm (halfBlockMatrix b j)
                (matMul (halfBlockMatrix a i) (halfBlockMatrix b j))]
              rw [matMul_assoc (halfBlockMatrix a i)
                (halfBlockMatrix b j) (halfBlockMatrix b j), hVV]

lemma frobSq_halfBlockMatrix {a i : Fin q} (hai : a ≠ i) :
    frobSq (halfBlockMatrix a i) = (q : ℝ) - 1 := by
  unfold halfBlockMatrix
  have h0 : oneHot i a = 0 := by simp [oneHot, hai]
  have hsum : (∑ x : Fin q, oneHot i x) = 1 := by simp [oneHot]
  rw [frobSq_identityMarginal h0 hsum]
  have hs : (∑ x : Fin q, oneHot i x ^ 2) = 1 := by
    simp [oneHot]
  rw [hs]
  ring

lemma matrixTrace_halfBlockMatrix {a i : Fin q} (hai : a ≠ i) :
    matrixTrace (halfBlockMatrix a i) = (q : ℝ) - 1 := by
  have h := frobSq_matMul_halfBlockMatrix hai hai
  rw [halfBlockMatrix_mul_self hai, frobSq_halfBlockMatrix hai] at h
  exact h.symm

lemma frobDefect_halfBlockMatrix {a i : Fin q} (hai : a ≠ i) :
    frobDefect (halfBlockMatrix a i) = 1 := by
  unfold frobDefect
  rw [frobSq_halfBlockMatrix hai]
  ring

lemma matrixTrace_halfBlockMatrix_mul {a i b j : Fin q}
    (hai : a ≠ i) (hbj : b ≠ j) :
    matrixTrace (matMul (halfBlockMatrix a i) (halfBlockMatrix b j))
      = ((q : ℝ) - 1)
        + (((halfBlockMatrix b j a a + halfBlockMatrix b j i a) / 2)
            - halfBlockMatrix b j a a)
        + (((halfBlockMatrix b j a i + halfBlockMatrix b j i i) / 2)
            - halfBlockMatrix b j i i) := by
  classical
  let V := halfBlockMatrix b j
  let g : Fin q → ℝ := fun x => matMul (halfBlockMatrix a i) V x x
  have htrace : matrixTrace (matMul (halfBlockMatrix a i) V)
      = matrixTrace V + ∑ x : Fin q, (g x - V x x) := by
    unfold matrixTrace
    calc
      (∑ x : Fin q, matMul (halfBlockMatrix a i) V x x)
          = ∑ x : Fin q, (V x x + (g x - V x x)) := by
            apply Finset.sum_congr rfl
            intro x _
            dsimp [g]
            ring
      _ = (∑ x : Fin q, V x x) + ∑ x : Fin q, (g x - V x x) :=
          Finset.sum_add_distrib
  have hdiff : ∀ x : Fin q, g x - V x x
      = if x = a then ((V a a + V i a) / 2 - V a a)
        else if x = i then ((V a i + V i i) / 2 - V i i)
        else 0 := by
    intro x
    dsimp [g]
    rw [halfBlockMatrix_mul_apply hai V x x]
    by_cases hxa : x = a
    · subst x
      simp
    · by_cases hxi : x = i
      · subst x
        simp [hxa]
      · have hnot : ¬(x = a ∨ x = i) := by
          intro h
          rcases h with h | h
          · exact hxa h
          · exact hxi h
        simp [hxa, hxi, hnot]
  have hsumdiff : (∑ x : Fin q, (g x - V x x))
      = ((V a a + V i a) / 2 - V a a)
        + ((V a i + V i i) / 2 - V i i) := by
    calc
      (∑ x : Fin q, (g x - V x x))
          = ∑ x : Fin q,
              (if x = a then ((V a a + V i a) / 2 - V a a)
                else if x = i then ((V a i + V i i) / 2 - V i i)
                else 0) := Finset.sum_congr rfl (fun x _ => hdiff x)
      _ = _ := sum_two_point_indicator a i hai _ _
  have htrV : matrixTrace V = (q : ℝ) - 1 :=
    matrixTrace_halfBlockMatrix hbj
  rw [htrace, hsumdiff, htrV]
  dsimp [V]
  ring

lemma frobSq_matMul_halfBlockMatrix_le_of_not_both {a i b j : Fin q}
    (hai : a ≠ i) (hbj : b ≠ j)
    (hnot : ¬((a = b ∨ a = j) ∧ (i = b ∨ i = j))) :
    frobSq (matMul (halfBlockMatrix a i) (halfBlockMatrix b j)) ≤ (q : ℝ) - 7 / 4 := by
  classical
  rw [frobSq_matMul_halfBlockMatrix hai hbj,
    matrixTrace_halfBlockMatrix_mul hai hbj]
  by_cases haT : a = b ∨ a = j
  · have hiT : ¬(i = b ∨ i = j) := fun h => hnot ⟨haT, h⟩
    have hib : i ≠ b := fun h => hiT (Or.inl h)
    have hij : i ≠ j := fun h => hiT (Or.inr h)
    have hvaa : halfBlockMatrix b j a a = (1 / 2 : ℝ) := by
      rw [halfBlockMatrix_row_block hbj haT]
      simp [haT]
    have hvia : halfBlockMatrix b j i a = 0 := by
      rw [halfBlockMatrix_row_other hib hij a]
      simp [hai]
    have hvai : halfBlockMatrix b j a i = 0 := by
      rw [halfBlockMatrix_row_block hbj haT]
      simp [hiT]
    have hvii : halfBlockMatrix b j i i = 1 := by
      rw [halfBlockMatrix_row_other hib hij i]
      simp
    rw [hvaa, hvia, hvai, hvii]
    norm_num
    linarith
  · have hab : a ≠ b := fun h => haT (Or.inl h)
    have haj : a ≠ j := fun h => haT (Or.inr h)
    by_cases hiT : i = b ∨ i = j
    · have hvaa : halfBlockMatrix b j a a = 1 := by
        rw [halfBlockMatrix_row_other hab haj a]
        simp
      have hvia : halfBlockMatrix b j i a = 0 := by
        rw [halfBlockMatrix_row_block hbj hiT a]
        simp [haT]
      have hvai : halfBlockMatrix b j a i = 0 := by
        rw [halfBlockMatrix_row_other hab haj i]
        simp [hai.symm]
      have hvii : halfBlockMatrix b j i i = (1 / 2 : ℝ) := by
        rw [halfBlockMatrix_row_block hbj hiT]
        simp [hiT]
      rw [hvaa, hvia, hvai, hvii]
      norm_num
      linarith
    · have hib : i ≠ b := fun h => hiT (Or.inl h)
      have hij : i ≠ j := fun h => hiT (Or.inr h)
      have hvaa : halfBlockMatrix b j a a = 1 := by
        rw [halfBlockMatrix_row_other hab haj a]
        simp
      have hvia : halfBlockMatrix b j i a = 0 := by
        rw [halfBlockMatrix_row_other hib hij a]
        simp [hai]
      have hvai : halfBlockMatrix b j a i = 0 := by
        rw [halfBlockMatrix_row_other hab haj i]
        simp [hai.symm]
      have hvii : halfBlockMatrix b j i i = 1 := by
        rw [halfBlockMatrix_row_other hib hij i]
        simp
      rw [hvaa, hvia, hvai, hvii]
      norm_num
      linarith

lemma frobSq_matMul_halfBlockMatrix_le_of_neSet {a i b j : Fin q}
    (hai : a ≠ i) (hbj : b ≠ j)
    (hne : ({a, i} : Finset (Fin q)) ≠ ({b, j} : Finset (Fin q))) :
    frobSq (matMul (halfBlockMatrix a i) (halfBlockMatrix b j)) ≤ (q : ℝ) - 7 / 4 := by
  apply frobSq_matMul_halfBlockMatrix_le_of_not_both hai hbj
  intro hboth
  apply hne
  have hsub : ({a, i} : Finset (Fin q)) ⊆ ({b, j} : Finset (Fin q)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  exact Finset.eq_of_subset_of_card_le hsub (by simp [hai, hbj])

lemma two_le_of_ne {a i : Fin q} (hai : a ≠ i) : 2 ≤ q := by
  have hcard : ({a, i} : Finset (Fin q)).card = 2 :=
    Finset.card_pair_eq_two_iff.mpr hai
  have hle := Finset.card_le_univ ({a, i} : Finset (Fin q))
  rw [hcard] at hle
  simpa using hle

lemma frobSq_matMul_halfBlockMatrix_le_q_minus_one {a i b j : Fin q}
    (hai : a ≠ i) (hbj : b ≠ j) :
    frobSq (matMul (halfBlockMatrix a i) (halfBlockMatrix b j)) ≤ (q : ℝ) - 1 := by
  rw [frobSq_matMul_halfBlockMatrix hai hbj]
  have hq2 := two_le_of_ne hai
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hsqrt : 0 ≤ (q : ℝ) - 1 := by linarith
  calc
    matrixTrace (matMul (halfBlockMatrix a i) (halfBlockMatrix b j))
        ≤ Real.sqrt (frobSq (halfBlockMatrix a i))
          * Real.sqrt (frobSq (halfBlockMatrix b j)) :=
          matrixTrace_matMul_le_sqrt _ _
    _ = Real.sqrt ((q : ℝ) - 1) * Real.sqrt ((q : ℝ) - 1) := by
          rw [frobSq_halfBlockMatrix hai, frobSq_halfBlockMatrix hbj]
    _ = (q : ℝ) - 1 := Real.mul_self_sqrt hsqrt

lemma one_add_three_eighth_le_sub_sqrt_mul {x : ℝ} (hx : 2 ≤ x) :
    (1 : ℝ) + 3 / 8 ≤ x - Real.sqrt (x - 7 / 4) * Real.sqrt (x - 1) := by
  have hnonneg : 0 ≤ x - 11 / 8 := by linarith
  have hsq : (x - 7 / 4) * (x - 1) ≤ (x - 11 / 8) ^ 2 := by nlinarith
  have hsqrtle : Real.sqrt ((x - 7 / 4) * (x - 1)) ≤ x - 11 / 8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨hnonneg, hsq⟩
  have ha : 0 ≤ x - 7 / 4 := by linarith
  calc
    (1 : ℝ) + 3 / 8 = x - (x - 11 / 8) := by ring
    _ ≤ x - Real.sqrt ((x - 7 / 4) * (x - 1)) := by linarith
    _ = x - Real.sqrt (x - 7 / 4) * Real.sqrt (x - 1) := by rw [Real.sqrt_mul ha]

lemma trace4_halfBlockMatrix_defect_ge_of_neSet
    {a i b j c k d l : Fin q}
    (hai : a ≠ i) (hbj : b ≠ j) (hck : c ≠ k) (hdl : d ≠ l)
    (hne : ({a, i} : Finset (Fin q)) ≠ ({b, j} : Finset (Fin q))) :
    (1 : ℝ) + 3 / 8
      ≤ (q : ℝ) - trace4 (halfBlockMatrix a i) (halfBlockMatrix b j)
          (halfBlockMatrix c k) (halfBlockMatrix d l) := by
  classical
  have htr := trace4_le_sqrt (halfBlockMatrix a i) (halfBlockMatrix b j)
    (halfBlockMatrix c k) (halfBlockMatrix d l)
  have hUV : frobSq (matMul (halfBlockMatrix a i) (halfBlockMatrix b j))
      ≤ (q : ℝ) - 7 / 4 :=
    frobSq_matMul_halfBlockMatrix_le_of_neSet hai hbj hne
  have hWX : frobSq (matMul (halfBlockMatrix c k) (halfBlockMatrix d l))
      ≤ (q : ℝ) - 1 :=
    frobSq_matMul_halfBlockMatrix_le_q_minus_one hck hdl
  have hq2 : 2 ≤ (q : ℝ) := by exact_mod_cast two_le_of_ne hai
  have hrad1 : 0 ≤ (q : ℝ) - 7 / 4 := by linarith
  have hrad2 : 0 ≤ (q : ℝ) - 1 := by linarith
  have hs1 : Real.sqrt (frobSq (matMul (halfBlockMatrix a i) (halfBlockMatrix b j)))
      ≤ Real.sqrt ((q : ℝ) - 7 / 4) := Real.sqrt_le_sqrt hUV
  have hs2 : Real.sqrt (frobSq (matMul (halfBlockMatrix c k) (halfBlockMatrix d l)))
      ≤ Real.sqrt ((q : ℝ) - 1) := Real.sqrt_le_sqrt hWX
  have hprod := mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hs1)
  have hlow := one_add_three_eighth_le_sub_sqrt_mul hq2
  linarith

lemma isCoupling2_le_one {U : Fin q → Fin q → ℝ} (hU : IsCoupling2 U)
    (a b : Fin q) : U a b ≤ 1 := by
  have hle : U a b ≤ ∑ b' : Fin q, U a b' :=
    Finset.single_le_sum (f := fun b' : Fin q => U a b')
      (fun b' _ => hU.1 a b') (Finset.mem_univ b)
  rw [hU.2.1 a] at hle
  exact hle

lemma isCoupling2_abs_le_one {U : Fin q → Fin q → ℝ} (hU : IsCoupling2 U)
    (a b : Fin q) : |U a b| ≤ 1 := by
  rw [abs_of_nonneg (hU.1 a b)]
  exact isCoupling2_le_one hU a b


lemma isCoupling2_comp_equiv {U : Fin q → Fin q → ℝ} (hU : IsCoupling2 U)
    (α β : Equiv.Perm (Fin q)) :
    IsCoupling2 (fun x y => U (α x) (β y)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact hU.1 (α x) (β y)
  · intro x
    rw [Equiv.sum_comp β (fun y => U (α x) y)]
    exact hU.2.1 (α x)
  · intro y
    rw [Equiv.sum_comp α (fun x => U x (β y))]
    exact hU.2.2 (β y)

lemma abs_trace4_sub_first_le_matrixL1 {A A' B C D : Fin q → Fin q → ℝ}
    (hB : IsCoupling2 B) (hC : IsCoupling2 C) (hD : IsCoupling2 D) :
    |trace4 A B C D - trace4 A' B C D| ≤ matrixL1 A A' := by
  classical
  let E : Fin q → Fin q → ℝ := fun a b => A a b - A' a b
  have hdiff : trace4 A B C D - trace4 A' B C D = trace4 E B C D := by
    have h := trace4_linear_first (q := q) 1 (-1) A A' B C D
    simpa [E, sub_eq_add_neg] using h.symm
  rw [hdiff]
  have hinner : ∀ a b : Fin q,
      (∑ c : Fin q, ∑ d : Fin q, B b c * C c d * D d a) ≤ 1 := by
    intro a b
    calc
      (∑ c : Fin q, ∑ d : Fin q, B b c * C c d * D d a)
          ≤ ∑ c : Fin q, ∑ d : Fin q, B b c * C c d := by
            apply Finset.sum_le_sum
            intro c _
            apply Finset.sum_le_sum
            intro d _
            have hB0 : 0 ≤ B b c := hB.1 b c
            have hC0 : 0 ≤ C c d := hC.1 c d
            have hD1 : D d a ≤ 1 := isCoupling2_le_one hD d a
            have hBC0 : 0 ≤ B b c * C c d := mul_nonneg hB0 hC0
            simpa using mul_le_mul_of_nonneg_left hD1 hBC0
      _ = ∑ c : Fin q, B b c := by
            apply Finset.sum_congr rfl
            intro c _
            rw [← Finset.mul_sum, hC.2.1 c, mul_one]
      _ = 1 := hB.2.1 b
  have hinner0 : ∀ a b : Fin q,
      0 ≤ ∑ c : Fin q, ∑ d : Fin q, B b c * C c d * D d a := by
    intro a b
    apply Finset.sum_nonneg
    intro c _
    apply Finset.sum_nonneg
    intro d _
    exact mul_nonneg (mul_nonneg (hB.1 b c) (hC.1 c d)) (hD.1 d a)
  have habs : |trace4 E B C D|
      ≤ ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
          |E a b * B b c * C c d * D d a| := by
    unfold trace4
    calc
      |∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
          E a b * B b c * C c d * D d a|
          ≤ ∑ a : Fin q, |∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
              E a b * B b c * C c d * D d a| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin q, ∑ b : Fin q,
          |∑ c : Fin q, ∑ d : Fin q, E a b * B b c * C c d * D d a| := by
            apply Finset.sum_le_sum
            intro a _
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
          |∑ d : Fin q, E a b * B b c * C c d * D d a| := by
            apply Finset.sum_le_sum
            intro a _
            apply Finset.sum_le_sum
            intro b _
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
          |E a b * B b c * C c d * D d a| := by
            apply Finset.sum_le_sum
            intro a _
            apply Finset.sum_le_sum
            intro b _
            apply Finset.sum_le_sum
            intro c _
            exact Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ a b : Fin q,
      (∑ c : Fin q, ∑ d : Fin q, |E a b * B b c * C c d * D d a|)
        ≤ |E a b| := by
    intro a b
    calc
      (∑ c : Fin q, ∑ d : Fin q, |E a b * B b c * C c d * D d a|)
          = ∑ c : Fin q, ∑ d : Fin q,
              |E a b| * (B b c * C c d * D d a) := by
            apply Finset.sum_congr rfl
            intro c _
            apply Finset.sum_congr rfl
            intro d _
            have hB0 : 0 ≤ B b c := hB.1 b c
            have hC0 : 0 ≤ C c d := hC.1 c d
            have hD0 : 0 ≤ D d a := hD.1 d a
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hB0,
              abs_of_nonneg hC0, abs_of_nonneg hD0]
            ring
      _ = |E a b| * (∑ c : Fin q, ∑ d : Fin q, B b c * C c d * D d a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.mul_sum]
      _ ≤ |E a b| * 1 := by
            exact mul_le_mul_of_nonneg_left (hinner a b) (abs_nonneg _)
      _ = |E a b| := by ring
  calc
    |trace4 E B C D|
        ≤ ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
            |E a b * B b c * C c d * D d a| := habs
    _ = ∑ a : Fin q, ∑ b : Fin q,
          (∑ c : Fin q, ∑ d : Fin q, |E a b * B b c * C c d * D d a|) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rfl
    _ ≤ ∑ a : Fin q, ∑ b : Fin q, |E a b| := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          exact hterm a b
    _ = matrixL1 A A' := by
          unfold matrixL1 E
          rfl

lemma abs_trace4_sub_le_sum_matrixL1 {U V W X U' V' W' X' : Fin q → Fin q → ℝ}
    (hU : IsCoupling2 U) (hV : IsCoupling2 V) (hW : IsCoupling2 W)
    (hX : IsCoupling2 X) (hU' : IsCoupling2 U') (hV' : IsCoupling2 V')
    (hW' : IsCoupling2 W') (hX' : IsCoupling2 X') :
    |trace4 U V W X - trace4 U' V' W' X'|
      ≤ matrixL1 U U' + matrixL1 V V' + matrixL1 W W' + matrixL1 X X' := by
  classical
  have h1 := abs_trace4_sub_first_le_matrixL1 (A := U) (A' := U') hV hW hX
  have h2r := abs_trace4_sub_first_le_matrixL1 (A := V) (A' := V') hW hX hU'
  have h2 : |trace4 U' V W X - trace4 U' V' W X| ≤ matrixL1 V V' := by
    rw [trace4_rotate_left U' V W X, trace4_rotate_left U' V' W X]
    exact h2r
  have h3r := abs_trace4_sub_first_le_matrixL1 (A := W) (A' := W') hX hU' hV'
  have h3 : |trace4 U' V' W X - trace4 U' V' W' X| ≤ matrixL1 W W' := by
    rw [trace4_rotate_left U' V' W X, trace4_rotate_left V' W X U',
      trace4_rotate_left U' V' W' X, trace4_rotate_left V' W' X U']
    exact h3r
  have h4r := abs_trace4_sub_first_le_matrixL1 (A := X) (A' := X') hU' hV' hW'
  have h4 : |trace4 U' V' W' X - trace4 U' V' W' X'| ≤ matrixL1 X X' := by
    rw [trace4_rotate_left U' V' W' X, trace4_rotate_left V' W' X U',
      trace4_rotate_left W' X U' V', trace4_rotate_left U' V' W' X',
      trace4_rotate_left V' W' X' U', trace4_rotate_left W' X' U' V']
    exact h4r
  let A0 : ℝ := trace4 U V W X
  let A1 : ℝ := trace4 U' V W X
  let A2 : ℝ := trace4 U' V' W X
  let A3 : ℝ := trace4 U' V' W' X
  let A4 : ℝ := trace4 U' V' W' X'
  have t1 := abs_add_le (A0 - A1) (A1 - A2)
  have t2 := abs_add_le ((A0 - A1) + (A1 - A2)) (A2 - A3)
  have t3 := abs_add_le (((A0 - A1) + (A1 - A2)) + (A2 - A3)) (A3 - A4)
  have htri : |A0 - A4|
      ≤ |A0 - A1| + |A1 - A2| + |A2 - A3| + |A3 - A4| := by
    have hae : A0 - A4
        = ((A0 - A1) + (A1 - A2)) + (A2 - A3) + (A3 - A4) := by ring
    rw [hae]
    linarith [t1, t2, t3]
  have h01 : |A0 - A1| ≤ matrixL1 U U' := by simpa [A0, A1] using h1
  have h12 : |A1 - A2| ≤ matrixL1 V V' := by simpa [A1, A2] using h2
  have h23 : |A2 - A3| ≤ matrixL1 W W' := by simpa [A2, A3] using h3
  have h34 : |A3 - A4| ≤ matrixL1 X X' := by simpa [A3, A4] using h4
  have hgoal : |A0 - A4| ≤
      matrixL1 U U' + matrixL1 V V' + matrixL1 W W' + matrixL1 X X' := by
    linarith
  simpa [A0, A4] using hgoal

lemma trace4_defect_ge_of_halfBlock_model
    {U V W X U' V' W' X' : Fin q → Fin q → ℝ} {δ : ℝ}
    (hU : IsCoupling2 U) (hV : IsCoupling2 V) (hW : IsCoupling2 W)
    (hX : IsCoupling2 X) (hU' : IsCoupling2 U') (hV' : IsCoupling2 V')
    (hW' : IsCoupling2 W') (hX' : IsCoupling2 X')
    (hmodel : (1 : ℝ) + 3 / 8 ≤ (q : ℝ) - trace4 U' V' W' X')
    (hpert : matrixL1 U U' + matrixL1 V V' + matrixL1 W W' + matrixL1 X X' ≤ δ) :
    (1 : ℝ) + 3 / 8 - δ ≤ (q : ℝ) - trace4 U V W X := by
  have h := abs_trace4_sub_le_sum_matrixL1 hU hV hW hX hU' hV' hW' hX'
  have hle := (abs_le.mp h).2
  linarith

lemma matrixL1_comp_equiv (M N : Fin q → Fin q → ℝ)
    (α β : Equiv.Perm (Fin q)) :
    matrixL1 (fun x y => M (α x) (β y)) (fun x y => N (α x) (β y))
      = matrixL1 M N := by
  classical
  unfold matrixL1
  change (∑ x : Fin q, ∑ y : Fin q,
      |M (α x) (β y) - N (α x) (β y)|)
    = ∑ x : Fin q, ∑ y : Fin q, |M x y - N x y|
  rw [Equiv.sum_comp α
    (fun x => ∑ y : Fin q, |M x (β y) - N x (β y)|)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Equiv.sum_comp β (fun y => |M x y - N x y|)]

lemma matrixL1_transpose (M N : Fin q → Fin q → ℝ) :
    matrixL1 (fun x y => M y x) (fun x y => N y x) = matrixL1 M N := by
  classical
  unfold matrixL1
  rw [Finset.sum_comm]

lemma pulled_marginals_of_halfBlockMarginals
    {C : Fin q → Fin q → Fin q → ℝ} {σ2 σ3 : Equiv.Perm (Fin q)} {ε δ : ℝ}
    (hHB : HalfBlockMarginals
      (relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) C) ε δ) :
    ∃ a : Fin q, ∃ lam : Fin q → ℝ, ∃ i : Fin q,
      (∀ j : Fin q, 0 ≤ lam j) ∧ (∑ j : Fin q, lam j) = 1 ∧ lam a = 0 ∧
      1 - (4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε) ≤ lam i ∧
      matrixL1 (margXY C) (fun x y => halfBlockMatrix a i x (σ2.symm y))
        ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
          + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε)) ∧
      matrixL1 (margXZ C)
          (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z))
        ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
          + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε)) ∧
      matrixL1 (margYZ C)
          (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z))
        ≤ 100 * ((q : ℝ) + 1) ^ 4 * ε
          + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε)) := by
  classical
  let E : ℝ := 100 * ((q : ℝ) + 1) ^ 4 * ε
    + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * ((q : ℝ) + 1) ^ 4 * ε))
  rcases hHB with ⟨a, lam, i, h0, hsum, ha, hi, hXY, hXZ, hYZ⟩
  refine ⟨a, lam, i, h0, hsum, ha, hi, ?_, ?_, ?_⟩
  · let M : Fin q → Fin q → ℝ := fun x y => margXY C x (σ2 y)
    have h1 : matrixL1 M (halfBlockMatrix a i) ≤ E := by
      have hm := margXY_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
      simpa [M, hm, halfBlockMatrix] using hXY
    have hcomp := matrixL1_comp_equiv M (halfBlockMatrix a i)
      (Equiv.refl (Fin q)) σ2.symm
    have hgoal : matrixL1 (fun x y => margXY C x y)
        (fun x y => halfBlockMatrix a i x (σ2.symm y))
          = matrixL1 M (halfBlockMatrix a i) := by
      calc
        matrixL1 (fun x y : Fin q => margXY C x y)
            (fun x y : Fin q => halfBlockMatrix a i x (σ2.symm y))
            = matrixL1 (fun x y : Fin q => M (Equiv.refl (Fin q) x) (σ2.symm y))
                (fun x y : Fin q => halfBlockMatrix a i ((Equiv.refl (Fin q)) x)
                  (σ2.symm y)) := by
                  congr 1 <;> funext x y <;> simp [M]
        _ = matrixL1 M (halfBlockMatrix a i) := hcomp
    rw [hgoal]
    simpa [E] using h1
  · let M : Fin q → Fin q → ℝ := fun x z => margXZ C x ((σ3 * σ2) z)
    have h1 : matrixL1 M (halfBlockMatrix a i) ≤ E := by
      have hm := margXZ_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
      simpa [M, hm, halfBlockMatrix] using hXZ
    have hcomp := matrixL1_comp_equiv M (halfBlockMatrix a i)
      (Equiv.refl (Fin q)) (σ3 * σ2).symm
    have hgoal : matrixL1 (fun x z => margXZ C x z)
        (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z))
          = matrixL1 M (halfBlockMatrix a i) := by
      calc
        matrixL1 (fun x z : Fin q => margXZ C x z)
            (fun x z : Fin q => halfBlockMatrix a i x ((σ3 * σ2).symm z))
            = matrixL1 (fun x z : Fin q => M (Equiv.refl (Fin q) x)
                ((σ3 * σ2).symm z))
                (fun x z : Fin q => halfBlockMatrix a i ((Equiv.refl (Fin q)) x)
                  ((σ3 * σ2).symm z)) := by
                  congr 1
                  funext x z
                  dsimp [M]
                  have happ : σ3 (σ2 ((σ3 * σ2).symm z)) = z :=
                    Equiv.apply_symm_apply (σ3 * σ2) z
                  rw [happ]
        _ = matrixL1 M (halfBlockMatrix a i) := hcomp
    rw [hgoal]
    simpa [E] using h1
  · let M : Fin q → Fin q → ℝ := fun y z => margYZ C (σ2 y) ((σ3 * σ2) z)
    have h1 : matrixL1 M (halfBlockMatrix a i) ≤ E := by
      have hm := margYZ_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
      simpa [M, hm, halfBlockMatrix] using hYZ
    have hcomp := matrixL1_comp_equiv M (halfBlockMatrix a i)
      σ2.symm (σ3 * σ2).symm
    have hgoal : matrixL1 (fun y z => margYZ C y z)
        (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z))
          = matrixL1 M (halfBlockMatrix a i) := by
      calc
        matrixL1 (fun y z : Fin q => margYZ C y z)
            (fun y z : Fin q => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z))
            = matrixL1 (fun y z : Fin q => M (σ2.symm y) ((σ3 * σ2).symm z))
                (fun y z : Fin q => halfBlockMatrix a i (σ2.symm y)
                  ((σ3 * σ2).symm z)) := by
                  congr 1
                  funext y z
                  dsimp [M]
                  have happ : σ3 (σ2 ((σ3 * σ2).symm z)) = z :=
                    Equiv.apply_symm_apply (σ3 * σ2) z
                  rw [Equiv.apply_symm_apply σ2 y, happ]
        _ = matrixL1 M (halfBlockMatrix a i) := hcomp
    rw [hgoal]
    simpa [E] using h1

lemma cycleA_factor_matrixL1_bounds
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E) :
    matrixL1 (marginAt (fourTuple C C C C) 0 3 1)
        (fun x y => halfBlockMatrix a i y ((σ3 * σ2).symm x)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 1 0 2)
        (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 2 1 3)
        (fun x y => halfBlockMatrix a i (σ2.symm x)
          ((σ3 * σ2).symm y)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 3 2 0)
        (fun x y => halfBlockMatrix a i y ((σ3 * σ2).symm x)) ≤ E := by
  classical
  have hA0eq : marginAt (fourTuple C C C C) 0 3 1
      = fun x y => margXZ C y x := by
    simpa [fourTuple] using marginAt_zero_three_one (fourTuple C C C C)
  have hA1eq : marginAt (fourTuple C C C C) 1 0 2 = margXY C := by
    simpa [fourTuple] using marginAt_one_zero_two (fourTuple C C C C)
  have hA2eq : marginAt (fourTuple C C C C) 2 1 3 = margYZ C := by
    simpa [fourTuple] using marginAt_two_one_three (fourTuple C C C C)
  have hA3eq : marginAt (fourTuple C C C C) 3 2 0
      = fun x y => margXZ C y x := by
    simpa [fourTuple] using marginAt_three_two_zero (fourTuple C C C C)
  have hXt : matrixL1 (fun x y => margXZ C y x)
      (fun x y => halfBlockMatrix a i y ((σ3 * σ2).symm x)) ≤ E := by
    rw [matrixL1_transpose]
    exact hXZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA0eq]
    exact hXt
  · rw [hA1eq]
    exact hXY
  · rw [hA2eq]
    exact hYZ
  · rw [hA3eq]
    exact hXt

lemma cycleB_factor_matrixL1_bounds
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E) :
    matrixL1 (marginAt (fourTuple C C C C) 0 2 1)
        (fun x y => halfBlockMatrix a i y (σ2.symm x)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 1 0 3)
        (fun x y => halfBlockMatrix a i x ((σ3 * σ2).symm y)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 3 1 2)
        (fun x y => halfBlockMatrix a i (σ2.symm x)
          ((σ3 * σ2).symm y)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 2 3 0)
        (fun x y => halfBlockMatrix a i y ((σ3 * σ2).symm x)) ≤ E := by
  classical
  have hB0eq : marginAt (fourTuple C C C C) 0 2 1
      = fun x y => margXY C y x := by
    simpa [fourTuple] using marginAt_zero_two_one (fourTuple C C C C)
  have hB1eq : marginAt (fourTuple C C C C) 1 0 3 = margXZ C := by
    simpa [fourTuple] using marginAt_one_zero_three (fourTuple C C C C)
  have hB3eq : marginAt (fourTuple C C C C) 3 1 2 = margYZ C := by
    simpa [fourTuple] using marginAt_three_one_two (fourTuple C C C C)
  have hB2eq : marginAt (fourTuple C C C C) 2 3 0
      = fun x y => margXZ C y x := by
    simpa [fourTuple] using marginAt_two_three_zero (fourTuple C C C C)
  have hXYt : matrixL1 (fun x y => margXY C y x)
      (fun x y => halfBlockMatrix a i y (σ2.symm x)) ≤ E := by
    rw [matrixL1_transpose]
    exact hXY
  have hXZt : matrixL1 (fun x y => margXZ C y x)
      (fun x y => halfBlockMatrix a i y ((σ3 * σ2).symm x)) ≤ E := by
    rw [matrixL1_transpose]
    exact hXZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB0eq]
    exact hXYt
  · rw [hB1eq]
    exact hXZ
  · rw [hB3eq]
    exact hYZ
  · rw [hB2eq]
    exact hXZt

lemma cycleC_factor_matrixL1_bounds
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E) :
    matrixL1 (marginAt (fourTuple C C C C) 0 3 2)
        (fun x y => halfBlockMatrix a i (σ2.symm y)
          ((σ3 * σ2).symm x)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 2 0 1)
        (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 1 2 3)
        (fun x y => halfBlockMatrix a i (σ2.symm x)
          ((σ3 * σ2).symm y)) ≤ E
    ∧ matrixL1 (marginAt (fourTuple C C C C) 3 1 0)
        (fun x y => halfBlockMatrix a i y (σ2.symm x)) ≤ E := by
  classical
  have hC0eq : marginAt (fourTuple C C C C) 0 3 2
      = fun x y => margYZ C y x := by
    simpa [fourTuple] using marginAt_zero_three_two (fourTuple C C C C)
  have hC2eq : marginAt (fourTuple C C C C) 2 0 1 = margXY C := by
    simpa [fourTuple] using marginAt_two_zero_one (fourTuple C C C C)
  have hC1eq : marginAt (fourTuple C C C C) 1 2 3 = margYZ C := by
    simpa [fourTuple] using marginAt_one_two_three (fourTuple C C C C)
  have hC3eq : marginAt (fourTuple C C C C) 3 1 0
      = fun x y => margXY C y x := by
    simpa [fourTuple] using marginAt_three_one_zero (fourTuple C C C C)
  have hXYt : matrixL1 (fun x y => margXY C y x)
      (fun x y => halfBlockMatrix a i y (σ2.symm x)) ≤ E := by
    rw [matrixL1_transpose]
    exact hXY
  have hYZt : matrixL1 (fun x y => margYZ C y x)
      (fun x y => halfBlockMatrix a i (σ2.symm y)
        ((σ3 * σ2).symm x)) ≤ E := by
    rw [matrixL1_transpose]
    exact hYZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hC0eq]
    exact hYZt
  · rw [hC2eq]
    exact hXY
  · rw [hC1eq]
    exact hYZ
  · rw [hC3eq]
    exact hXYt

noncomputable def halfBlockVector (a i : Fin q) : Fin q → ℝ :=
  fun x => if x = a then (1 / 2 : ℝ) else if x = i then -1 / 2 else 0

lemma halfBlockVector_sq_sum {a i : Fin q} (hai : a ≠ i) :
    (∑ x : Fin q, halfBlockVector a i x ^ 2) = 1 / 2 := by
  classical
  have hpt : ∀ x : Fin q,
      halfBlockVector a i x ^ 2
        = (if x = a then (1 / 4 : ℝ) else if x = i then (1 / 4 : ℝ) else 0) := by
    intro x
    unfold halfBlockVector
    by_cases hxa : x = a
    · subst x
      simp_all <;> norm_num
    · by_cases hxi : x = i
      · subst x
        simp_all [hxa] <;> norm_num
      · simp_all [hxa, hxi]
  rw [Finset.sum_congr rfl (fun x _ => hpt x)]
  rw [sum_two_point_indicator a i hai (1 / 4) (1 / 4)]
  norm_num

lemma halfBlockMatrix_eq_identity_sub_rankOne {a i : Fin q} (hai : a ≠ i) :
    halfBlockMatrix a i
      = fun x y => (if x = y then (1 : ℝ) else 0)
          - 2 * halfBlockVector a i x * halfBlockVector a i y := by
  classical
  funext x y
  unfold halfBlockMatrix identityMarginal oneHot halfBlockVector
  by_cases hxa : x = a
  · subst x
    by_cases hya : y = a
    · subst y
      simp_all <;> norm_num
    · by_cases hyi : y = i
      · subst y
        simp_all [hai] <;> norm_num
      · have hay : a ≠ y := fun h => hya h.symm
        simp_all [hya, hyi, hay]
  · by_cases hxi : x = i
    · subst x
      by_cases hya : y = a
      · subst y
        simp_all [hai] <;> norm_num
      · by_cases hyi : y = i
        · subst y
          simp_all <;> norm_num
        · have hiy : i ≠ y := fun h => hyi h.symm
          simp_all [hya, hyi, hiy]
    · by_cases hya : y = a
      · subst y
        simp_all [hxa, hxi] <;> norm_num
      · by_cases hyi : y = i
        · subst y
          simp_all [hxa, hxi] <;> norm_num
        · by_cases hxy : x = y
          · subst y
            simp_all [hxa, hxi] <;> norm_num
          · have hyx : y ≠ x := fun h => hxy h.symm
            simp_all [hxa, hxi, hya, hyi, hxy, hyx]

lemma mul_halfBlock_permMatrix_transpose {a i : Fin q}
    (P : Equiv.Perm (Fin q)) :
    matMul (halfBlockMatrix a i) (matTranspose (permMatrix P))
      = fun x y => halfBlockMatrix a i x (P y) := by
  classical
  funext x y
  unfold matMul matTranspose permMatrix
  have hcond : ∀ c : Fin q,
      (if P y = c then (1 : ℝ) else 0) = (if c = P y then (1 : ℝ) else 0) := by
    intro c
    by_cases h : c = P y
    · subst c
      simp
    · have h' : P y ≠ c := fun hh => h hh.symm
      simp [h, h']
  simp_rw [hcond]
  rw [Finset.sum_eq_single (P y)]
  · simp
  · intro c _ hc
    simp [hc]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma trace4_halfBlock_holonomy {a i : Fin q} (hai : a ≠ i)
    (P : Equiv.Perm (Fin q)) :
    trace4 (halfBlockMatrix a i) (halfBlockMatrix a i)
      (halfBlockMatrix a i)
      (fun d y => halfBlockMatrix a i d (P y))
      = ∑ x : Fin q, halfBlockMatrix a i x (P x) := by
  classical
  let H := halfBlockMatrix a i
  let K : Fin q → Fin q → ℝ := fun d y => H d (P y)
  have hK : K = matMul H (matTranspose (permMatrix P)) := by
    funext d y
    exact (congrFun (congrFun (mul_halfBlock_permMatrix_transpose (a := a) (i := i) P) d) y).symm
  have hH2 : matMul H H = H := halfBlockMatrix_mul_self hai
  rw [trace4_eq_matrixTrace_matMul]
  change matrixTrace (matMul (matMul H H) (matMul H K))
      = ∑ x : Fin q, H x (P x)
  have h1 : matMul (matMul H H) (matMul H K) = matMul H K := by
    rw [hH2, ← matMul_assoc H H K, hH2]
  rw [h1, hK]
  rw [← matMul_assoc H H (matTranspose (permMatrix P)), hH2]
  -- now trace(H * P^T)=∑x H x (P x)
  unfold matrixTrace
  apply Finset.sum_congr rfl
  intro x _
  unfold matMul matTranspose permMatrix
  have hcond : ∀ c : Fin q,
      (if P x = c then (1 : ℝ) else 0) = (if c = P x then (1 : ℝ) else 0) := by
    intro c
    by_cases h : c = P x
    · subst c
      simp
    · have h' : P x ≠ c := fun hh => h hh.symm
      simp [h, h']
  simp_rw [hcond]
  rw [Finset.sum_eq_single (P x)]
  · simp
  · intro c _ hc
    simp [hc]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma trace4_halfBlock_holonomy_defect_ge_of_not_maps
    {a i : Fin q} (hai : a ≠ i) (P : Equiv.Perm (Fin q))
    (hnot : ∃ x ∈ ({a, i} : Finset (Fin q)), P x ∉ ({a, i} : Finset (Fin q))) :
    (3 : ℝ) / 2
      ≤ (q : ℝ) - trace4 (halfBlockMatrix a i) (halfBlockMatrix a i)
          (halfBlockMatrix a i) (fun d y => halfBlockMatrix a i d (P y)) := by
  classical
  rw [trace4_halfBlock_holonomy hai P]
  rcases hnot with ⟨x0, hx0S, hx0not⟩
  let S : Finset (Fin q) := {a, i}
  let f : Fin q → ℝ := fun x => halfBlockMatrix a i x (P x)
  let g : Fin q → ℝ := fun x => if x ∈ S then (1 / 2 : ℝ) else 1
  let g0 : Fin q → ℝ := fun x => if x = x0 then 0 else g x
  have hS_card : S.card = 2 := by
    dsimp [S]
    exact Finset.card_pair_eq_two_iff.mpr hai
  have hmemS : ∀ x, x ∈ S ↔ x = a ∨ x = i := by
    intro x
    simp [S]
  have hf_le_g : ∀ x : Fin q, f x ≤ g x := by
    intro x
    by_cases hx : x ∈ S
    · have hrow := halfBlockMatrix_row_block hai (hmemS x |>.mp hx) (P x)
      dsimp [f, g]
      rw [hrow]
      have hxS : x ∈ S := hx
      by_cases hp : P x ∈ S
      · have hp' : P x = a ∨ P x = i := (hmemS (P x)).mp hp
        simp [hxS, hp']
      · have hp' : ¬(P x = a ∨ P x = i) := (hmemS (P x)).not.mp hp
        simp [hxS, hp, hp']
    · have hle := isCoupling2_le_one (halfBlockMatrix_isCoupling2 hai) x (P x)
      dsimp [f, g]
      simp [hx, hle]
  have hx0mem : x0 ∈ S := by simpa [S] using hx0S
  have hx0not' : P x0 ∉ S := by simpa [S] using hx0not
  have hfx0 : f x0 = 0 := by
    dsimp [f]
    have hrow := halfBlockMatrix_row_block hai (hmemS x0 |>.mp hx0mem) (P x0)
    rw [hrow]
    have hp' : ¬(P x0 = a ∨ P x0 = i) := (hmemS (P x0)).not.mp hx0not'
    simp [hp']
  have hg_x0 : g x0 = 1 / 2 := by
    dsimp [g]
    simp [hx0mem]
  have hsum_g : (∑ x : Fin q, g x) = (q : ℝ) - 1 := by
    have hrewrite : ∀ x : Fin q,
        g x = 1 - (if x ∈ S then (1 / 2 : ℝ) else 0) := by
      intro x
      dsimp [g]
      split_ifs <;> norm_num
    simp_rw [hrewrite]
    rw [Finset.sum_sub_distrib]
    have hconst : (∑ x : Fin q, (1 : ℝ)) = (q : ℝ) := by simp
    have hhalf : (∑ x : Fin q, (if x ∈ S then (1 / 2 : ℝ) else 0)) = 1 := by
      have hpt : ∀ x : Fin q,
          (if x ∈ S then (1 / 2 : ℝ) else 0)
            = (if x = a then (1 / 2 : ℝ)
              else if x = i then (1 / 2 : ℝ) else 0) := by
        intro x
        by_cases hxa : x = a
        · subst x
          simp [S]
        · by_cases hxi : x = i
          · subst x
            simp [S, hxa]
          · simp [S, hxa, hxi]
      rw [Finset.sum_congr rfl (fun x _ => hpt x)]
      rw [sum_two_point_indicator a i hai (1 / 2) (1 / 2)]
      norm_num
    rw [hconst, hhalf]
  have hf_le_g0 : ∀ x : Fin q, f x ≤ g0 x := by
    intro x
    by_cases hx : x = x0
    · subst x
      simp [g0, hfx0]
    · have hle := hf_le_g x
      have hg_eq : g0 x = g x := by simp [g0, hx]
      rw [hg_eq]
      exact hle
  have hsum_le : (∑ x : Fin q, f x) ≤ ∑ x : Fin q, g0 x :=
    Finset.sum_le_sum (fun x _ => hf_le_g0 x)
  have hsum_g0 : (∑ x : Fin q, g0 x) = (q : ℝ) - 3 / 2 := by
    have hg0_at : g0 x0 = 0 := by simp [g0]
    have hrest : (∑ x ∈ (Finset.univ : Finset (Fin q)).erase x0, g0 x)
        = (∑ x ∈ (Finset.univ : Finset (Fin q)).erase x0, g x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hne : x ≠ x0 := (Finset.mem_erase.mp hx).1
      dsimp [g0]
      simp [hne]
    calc
      (∑ x : Fin q, g0 x)
          = g0 x0 + ∑ x ∈ (Finset.univ : Finset (Fin q)).erase x0, g0 x :=
              (Finset.add_sum_erase (Finset.univ : Finset (Fin q)) g0
                (Finset.mem_univ x0)).symm
      _ = 0 + ∑ x ∈ (Finset.univ : Finset (Fin q)).erase x0, g x := by
              rw [hg0_at, hrest]
      _ = (∑ x : Fin q, g x) - g x0 := by
              have hs := Finset.add_sum_erase
                (Finset.univ : Finset (Fin q)) g (Finset.mem_univ x0)
              linarith
      _ = (q : ℝ) - 3 / 2 := by
              rw [hsum_g, hg_x0]
              ring
  change (3 : ℝ) / 2 ≤ (q : ℝ) - ∑ x : Fin q, f x
  linarith [hsum_le, hsum_g0]

lemma halfBlockSet_indicator_sum {a i : Fin q} (hai : a ≠ i) :
    (∑ x : Fin q,
      (if x ∈ ({a, i} : Finset (Fin q)) then (1 / 2 : ℝ) else 1))
      = (q : ℝ) - 1 := by
  classical
  have hrewrite : ∀ x : Fin q,
      (if x ∈ ({a, i} : Finset (Fin q)) then (1 / 2 : ℝ) else 1)
        = 1 - (if x ∈ ({a, i} : Finset (Fin q)) then (1 / 2 : ℝ) else 0) := by
    intro x
    split_ifs <;> norm_num
  simp_rw [hrewrite]
  rw [Finset.sum_sub_distrib]
  have hconst : (∑ x : Fin q, (1 : ℝ)) = (q : ℝ) := by simp
  have hhalf :
      (∑ x : Fin q,
        (if x ∈ ({a, i} : Finset (Fin q)) then (1 / 2 : ℝ) else 0)) = 1 := by
    have hpt : ∀ x : Fin q,
        (if x ∈ ({a, i} : Finset (Fin q)) then (1 / 2 : ℝ) else 0)
          = (if x = a then (1 / 2 : ℝ)
            else if x = i then (1 / 2 : ℝ) else 0) := by
      intro x
      by_cases hxa : x = a
      · subst x
        simp
      · by_cases hxi : x = i
        · subst x
          simp [hxa]
        · simp [hxa, hxi]
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    rw [sum_two_point_indicator a i hai (1 / 2) (1 / 2)]
    norm_num
  rw [hconst, hhalf]

lemma trace4_halfBlock_holonomy_defect_ge_two_of_moves_outside
    {a i : Fin q} (hai : a ≠ i) (P : Equiv.Perm (Fin q))
    (hS : ∀ x ∈ ({a, i} : Finset (Fin q)), P x ∈ ({a, i} : Finset (Fin q)))
    (hout : ∃ x, x ∉ ({a, i} : Finset (Fin q)) ∧ P x ≠ x) :
    (2 : ℝ)
      ≤ (q : ℝ) - trace4 (halfBlockMatrix a i) (halfBlockMatrix a i)
          (halfBlockMatrix a i) (fun d y => halfBlockMatrix a i d (P y)) := by
  classical
  rw [trace4_halfBlock_holonomy hai P]
  rcases hout with ⟨x0, hx0not, hx0move⟩
  let S : Finset (Fin q) := {a, i}
  let f : Fin q → ℝ := fun x => halfBlockMatrix a i x (P x)
  let g : Fin q → ℝ := fun x => if x ∈ S then (1 / 2 : ℝ) else 1
  let g0 : Fin q → ℝ := fun x => if x = x0 then 0 else g x
  have hmemS : ∀ x, x ∈ S ↔ x = a ∨ x = i := by
    intro x
    simp [S]
  have hS' : ∀ x ∈ S, P x ∈ S := by simpa [S] using hS
  have hx0not' : x0 ∉ S := by simpa [S] using hx0not
  have hf_le_g : ∀ x : Fin q, f x ≤ g x := by
    intro x
    by_cases hx : x ∈ S
    · have hp := hS' x hx
      have hp' : P x = a ∨ P x = i := (hmemS (P x)).mp hp
      have hrow := halfBlockMatrix_row_block hai ((hmemS x).mp hx) (P x)
      dsimp [f, g]
      rw [hrow]
      simp [hx, hp']
    · have hxa : x ≠ a := fun h => hx ((hmemS x).mpr (Or.inl h))
      have hxi : x ≠ i := fun h => hx ((hmemS x).mpr (Or.inr h))
      have hrow := halfBlockMatrix_row_other hxa hxi (P x)
      dsimp [f, g]
      rw [hrow]
      by_cases hp : P x = x
      · simp [hx, hp]
      · have hpx : P x ≠ x := hp
        simp [hx, hpx]
  have hfx0 : f x0 = 0 := by
    have hxa : x0 ≠ a := fun h => hx0not' ((hmemS x0).mpr (Or.inl h))
    have hxi : x0 ≠ i := fun h => hx0not' ((hmemS x0).mpr (Or.inr h))
    have hrow := halfBlockMatrix_row_other hxa hxi (P x0)
    dsimp [f]
    rw [hrow]
    by_cases hpx : P x0 = x0
    · exact False.elim (hx0move hpx)
    · simp [hpx]
  have hg_x0 : g x0 = 1 := by
    dsimp [g]
    simp [hx0not']
  have hf_le_g0 : ∀ x : Fin q, f x ≤ g0 x := by
    intro x
    by_cases hx : x = x0
    · subst x
      simp [g0, hfx0]
    · have hle := hf_le_g x
      have hg_eq : g0 x = g x := by simp [g0, hx]
      rw [hg_eq]
      exact hle
  have hsum_le : (∑ x : Fin q, f x) ≤ ∑ x : Fin q, g0 x :=
    Finset.sum_le_sum (fun x _ => hf_le_g0 x)
  have hsum_g0 : (∑ x : Fin q, g0 x) = (q : ℝ) - 2 := by
    have hg0_at : g0 x0 = 0 := by simp [g0]
    have hrest : (∑ x ∈ (Finset.univ : Finset (Fin q)).erase x0, g0 x)
        = (∑ x ∈ (Finset.univ : Finset (Fin q)).erase x0, g x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hne : x ≠ x0 := (Finset.mem_erase.mp hx).1
      dsimp [g0]
      simp [hne]
    calc
      (∑ x : Fin q, g0 x)
          = g0 x0 + ∑ x ∈ (Finset.univ : Finset (Fin q)).erase x0, g0 x :=
              (Finset.add_sum_erase (Finset.univ : Finset (Fin q)) g0
                (Finset.mem_univ x0)).symm
      _ = 0 + ∑ x ∈ (Finset.univ : Finset (Fin q)).erase x0, g x := by
              rw [hg0_at, hrest]
      _ = (∑ x : Fin q, g x) - g x0 := by
              have hs := Finset.add_sum_erase
                (Finset.univ : Finset (Fin q)) g (Finset.mem_univ x0)
              linarith
      _ = (q : ℝ) - 2 := by
              have hg_sum : (∑ x : Fin q, g x) = (q : ℝ) - 1 := by
                simpa [S, g] using halfBlockSet_indicator_sum (a := a) (i := i) hai
              rw [hg_sum, hg_x0]
              ring
  change (2 : ℝ) ≤ (q : ℝ) - ∑ x : Fin q, f x
  linarith [hsum_le, hsum_g0]

lemma holonomy_preserves_set_of_defect_lt_three_halves
    {a i : Fin q} (hai : a ≠ i) (P : Equiv.Perm (Fin q))
    (hdef : (q : ℝ) - trace4 (halfBlockMatrix a i) (halfBlockMatrix a i)
        (halfBlockMatrix a i) (fun d y => halfBlockMatrix a i d (P y))
        < (3 : ℝ) / 2) :
    ∀ x ∈ ({a, i} : Finset (Fin q)), P x ∈ ({a, i} : Finset (Fin q)) := by
  classical
  by_contra h
  push_neg at h
  have hlow := trace4_halfBlock_holonomy_defect_ge_of_not_maps hai P h
  linarith

lemma holonomy_fixes_complement_of_defect_lt_two
    {a i : Fin q} (hai : a ≠ i) (P : Equiv.Perm (Fin q))
    (hS : ∀ x ∈ ({a, i} : Finset (Fin q)), P x ∈ ({a, i} : Finset (Fin q)))
    (hdef : (q : ℝ) - trace4 (halfBlockMatrix a i) (halfBlockMatrix a i)
        (halfBlockMatrix a i) (fun d y => halfBlockMatrix a i d (P y)) < 2) :
    ∀ x, x ∉ ({a, i} : Finset (Fin q)) → P x = x := by
  classical
  by_contra h
  push_neg at h
  have hlow := trace4_halfBlock_holonomy_defect_ge_two_of_moves_outside hai P hS h
  linarith

lemma trace4_cycleA_models_eq_holonomy {a0 i0 : Fin q} (hai : a0 ≠ i0)
    (P2 P3 : Equiv.Perm (Fin q)) :
    let H := halfBlockMatrix a0 i0
    trace4
      (fun a b => H b (P3.symm a))
      (fun b c => H b (P2.symm c))
      (fun c d => H (P2.symm c) (P3.symm d))
      (fun d a => H a (P3.symm d))
      = trace4 H H H (fun d y => H d (P3 y)) := by
  classical
  intro H
  unfold trace4
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
        H b (P3.symm a) * H b (P2.symm c)
          * H (P2.symm c) (P3.symm d) * H a (P3.symm d))
        = (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
            H b a * H b c * H c d * H (P3 a) d) := by
          rw [← Equiv.sum_comp P3
            (fun a => ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
              H b (P3.symm a) * H b (P2.symm c)
                * H (P2.symm c) (P3.symm d) * H a (P3.symm d))]
          simp_rw [Equiv.symm_apply_apply]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [← Equiv.sum_comp P2
            (fun c => ∑ d : Fin q,
              H b a * H b (P2.symm c) * H (P2.symm c) (P3.symm d)
                * H (P3 a) (P3.symm d))]
          simp_rw [Equiv.symm_apply_apply]
          apply Finset.sum_congr rfl
          intro c _
          rw [← Equiv.sum_comp P3
            (fun d => H b a * H b c * H c (P3.symm d) * H (P3 a) (P3.symm d))]
          simp_rw [Equiv.symm_apply_apply]
    _ = (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
            H a b * H b c * H c d * H d (P3 a)) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro d _
          have hba : H b a = H a b := halfBlockMatrix_symm a0 i0 b a
          have hpd : H (P3 a) d = H d (P3 a) :=
            halfBlockMatrix_symm a0 i0 (P3 a) d
          rw [hba, hpd]

lemma cycleA_defect_ge_three_halves_sub
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hai : a ≠ i)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hnot : ∃ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∉ ({a, i} : Finset (Fin q))) :
    (3 : ℝ) / 2 - 4 * E
      ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3 := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let H := halfBlockMatrix a i
  let P3 : Equiv.Perm (Fin q) := σ3 * σ2
  let m0 : Fin q → Fin q → ℝ := fun x y => H y (P3.symm x)
  let m1 : Fin q → Fin q → ℝ := fun x y => H x (σ2.symm y)
  let m2 : Fin q → Fin q → ℝ := fun x y => H (σ2.symm x) (P3.symm y)
  let m3 : Fin q → Fin q → ℝ := fun x y => H y (P3.symm x)
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v
    fin_cases v <;> simp [L, fourTuple, hC]
  have hfactor := cycleA_factor_matrixL1_bounds (C := C) (a := a) (i := i)
    (σ2 := σ2) (σ3 := σ3) (E := E) hXY hXZ hYZ
  rcases hfactor with ⟨hA0, hA1, hA2, hA3⟩
  have hA0c : IsCoupling2 (marginAt L 0 3 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hA1c : IsCoupling2 (marginAt L 1 0 2) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 (marginAt L 2 1 3) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 (marginAt L 3 2 0) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  have hHc : IsCoupling2 H := halfBlockMatrix_isCoupling2 hai
  have hm0c : IsCoupling2 m0 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) P3.symm
    have htr := isCoupling2_transpose h
    convert htr using 1
    funext x y
    rfl
  have hm1c : IsCoupling2 m1 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) σ2.symm
    simpa [m1, H] using h
  have hm2c : IsCoupling2 m2 := by
    have h := isCoupling2_comp_equiv hHc σ2.symm P3.symm
    simpa [m2, H] using h
  have hm3c : IsCoupling2 m3 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) P3.symm
    have htr := isCoupling2_transpose h
    convert htr using 1
    funext x y
    rfl
  have hper := abs_trace4_sub_le_sum_matrixL1 hA0c hA1c hA2c hA3c
    hm0c hm1c hm2c hm3c
  have hA0' : matrixL1 (marginAt L 0 3 1) m0 ≤ E := by simpa [m0, H, P3] using hA0
  have hA1' : matrixL1 (marginAt L 1 0 2) m1 ≤ E := by simpa [m1, H] using hA1
  have hA2' : matrixL1 (marginAt L 2 1 3) m2 ≤ E := by simpa [m2, H, P3] using hA2
  have hA3' : matrixL1 (marginAt L 3 2 0) m3 ≤ E := by simpa [m3, H, P3] using hA3
  have hsum : matrixL1 (marginAt L 0 3 1) m0
      + matrixL1 (marginAt L 1 0 2) m1
      + matrixL1 (marginAt L 2 1 3) m2
      + matrixL1 (marginAt L 3 2 0) m3 ≤ 4 * E := by linarith
  have hmodel_eq := trace4_cycleA_models_eq_holonomy (a0 := a) (i0 := i)
    hai σ2 (σ3 * σ2)
  have hmodel_ge := trace4_halfBlock_holonomy_defect_ge_of_not_maps hai (σ3 * σ2) hnot
  have hdiff := (abs_le.mp hper).2
  have hgoal :
      (3 : ℝ) / 2 - 4 * E
        ≤ (q : ℝ) - trace4 (marginAt L 0 3 1) (marginAt L 1 0 2)
          (marginAt L 2 1 3) (marginAt L 3 2 0) := by
    linarith [hmodel_ge, hdiff, hsum, hmodel_eq]
  change (3 : ℝ) / 2 - 4 * E
    ≤ (q : ℝ) - trace4 (marginAt L 0 3 1) (marginAt L 1 0 2)
      (marginAt L 2 1 3) (marginAt L 3 2 0)
  exact hgoal

lemma cycleA_defect_ge_two_sub
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hai : a ≠ i)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hS : ∀ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)))
    (hout : ∃ x, x ∉ ({a, i} : Finset (Fin q)) ∧ (σ3 * σ2) x ≠ x) :
    (2 : ℝ) - 4 * E
      ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3 := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let H := halfBlockMatrix a i
  let P3 : Equiv.Perm (Fin q) := σ3 * σ2
  let m0 : Fin q → Fin q → ℝ := fun x y => H y (P3.symm x)
  let m1 : Fin q → Fin q → ℝ := fun x y => H x (σ2.symm y)
  let m2 : Fin q → Fin q → ℝ := fun x y => H (σ2.symm x) (P3.symm y)
  let m3 : Fin q → Fin q → ℝ := fun x y => H y (P3.symm x)
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v
    fin_cases v <;> simp [L, fourTuple, hC]
  have hfactor := cycleA_factor_matrixL1_bounds (C := C) (a := a) (i := i)
    (σ2 := σ2) (σ3 := σ3) (E := E) hXY hXZ hYZ
  rcases hfactor with ⟨hA0, hA1, hA2, hA3⟩
  have hA0c : IsCoupling2 (marginAt L 0 3 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hA1c : IsCoupling2 (marginAt L 1 0 2) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 (marginAt L 2 1 3) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 (marginAt L 3 2 0) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  have hHc : IsCoupling2 H := halfBlockMatrix_isCoupling2 hai
  have hm0c : IsCoupling2 m0 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) P3.symm
    have htr := isCoupling2_transpose h
    convert htr using 1
    funext x y
    rfl
  have hm1c : IsCoupling2 m1 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) σ2.symm
    simpa [m1, H] using h
  have hm2c : IsCoupling2 m2 := by
    have h := isCoupling2_comp_equiv hHc σ2.symm P3.symm
    simpa [m2, H] using h
  have hm3c : IsCoupling2 m3 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) P3.symm
    have htr := isCoupling2_transpose h
    convert htr using 1
    funext x y
    rfl
  have hper := abs_trace4_sub_le_sum_matrixL1 hA0c hA1c hA2c hA3c
    hm0c hm1c hm2c hm3c
  have hA0' : matrixL1 (marginAt L 0 3 1) m0 ≤ E := by simpa [m0, H, P3] using hA0
  have hA1' : matrixL1 (marginAt L 1 0 2) m1 ≤ E := by simpa [m1, H] using hA1
  have hA2' : matrixL1 (marginAt L 2 1 3) m2 ≤ E := by simpa [m2, H, P3] using hA2
  have hA3' : matrixL1 (marginAt L 3 2 0) m3 ≤ E := by simpa [m3, H, P3] using hA3
  have hsum : matrixL1 (marginAt L 0 3 1) m0
      + matrixL1 (marginAt L 1 0 2) m1
      + matrixL1 (marginAt L 2 1 3) m2
      + matrixL1 (marginAt L 3 2 0) m3 ≤ 4 * E := by linarith
  have hmodel_eq := trace4_cycleA_models_eq_holonomy (a0 := a) (i0 := i)
    hai σ2 (σ3 * σ2)
  have hmodel_ge := trace4_halfBlock_holonomy_defect_ge_two_of_moves_outside hai (σ3 * σ2) hS hout
  have hdiff := (abs_le.mp hper).2
  have hgoal :
      (2 : ℝ) - 4 * E
        ≤ (q : ℝ) - trace4 (marginAt L 0 3 1) (marginAt L 1 0 2)
          (marginAt L 2 1 3) (marginAt L 3 2 0) := by
    linarith [hmodel_ge, hdiff, hsum, hmodel_eq]
  change (2 : ℝ) - 4 * E
    ≤ (q : ℝ) - trace4 (marginAt L 0 3 1) (marginAt L 1 0 2)
      (marginAt L 2 1 3) (marginAt L 3 2 0)
  exact hgoal


lemma common_irreducible_P3_preserves_set
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2))
    (hai : a ≠ i)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hno : 4 * E + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
      * (windowL (fourTuple C C C C) - 3) < (1 / 2 : ℝ)) :
    ∀ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)) := by
  classical
  by_contra h
  push_neg at h
  have hlow := cycleA_defect_ge_three_halves_sub hC hai hXY hXZ hYZ h
  have hup := (common_irreducible_cycle_defects_le hC hI hsmall).1
  linarith

lemma common_irreducible_P3_stabilizer
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2))
    (hai : a ≠ i)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hno : 4 * E + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
      * (windowL (fourTuple C C C C) - 3) < (1 / 2 : ℝ)) :
    (∀ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)))
    ∧ (∀ x, x ∉ ({a, i} : Finset (Fin q)) → (σ3 * σ2) x = x) := by
  classical
  have hS := common_irreducible_P3_preserves_set hC hI hsmall hai
    hXY hXZ hYZ hno
  refine ⟨hS, ?_⟩
  intro x hxnot
  by_contra hmove
  have hlow := cycleA_defect_ge_two_sub hC hai hXY hXZ hYZ hS ⟨x, hxnot, hmove⟩
  have hup := (common_irreducible_cycle_defects_le hC hI hsmall).1
  nlinarith

lemma perm_symm_maps_pair_of_maps_pair {a i : Fin q} {P : Equiv.Perm (Fin q)}
    (hS : ∀ x ∈ ({a, i} : Finset (Fin q)), P x ∈ ({a, i} : Finset (Fin q))) :
    ∀ x ∈ ({a, i} : Finset (Fin q)), P.symm x ∈ ({a, i} : Finset (Fin q)) := by
  classical
  let S : Finset (Fin q) := {a, i}
  have hS' : ∀ x ∈ S, P x ∈ S := by simpa [S] using hS
  have hsub : S.image P ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hS' x hx
  have hcard : (S.image P).card = S.card :=
    Finset.card_image_of_injective S P.injective
  have himage : S.image P = S := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard]
  intro x hx
  have hxS : x ∈ S := by simpa [S] using hx
  have hxmem : x ∈ S.image P := by simpa [himage] using hxS
  rcases Finset.mem_image.mp hxmem with ⟨y, hy, hyx⟩
  have : y = P.symm x := by
    have hh := congrArg P.symm hyx
    simpa using hh
  simpa [S, this] using hy

lemma perm_symm_fixes_complement_of_fixes_complement {a i : Fin q}
    {P : Equiv.Perm (Fin q)}
    (hfix : ∀ x, x ∉ ({a, i} : Finset (Fin q)) → P x = x) :
    ∀ x, x ∉ ({a, i} : Finset (Fin q)) → P.symm x = x := by
  intro x hx
  have h := hfix x hx
  calc
    P.symm x = P.symm (P x) := by rw [h]
    _ = x := by simp

lemma halfBlockMatrix_comp_symm_eq_self {a i : Fin q} (hai : a ≠ i)
    {P : Equiv.Perm (Fin q)}
    (hS : ∀ x ∈ ({a, i} : Finset (Fin q)), P x ∈ ({a, i} : Finset (Fin q)))
    (hfix : ∀ x, x ∉ ({a, i} : Finset (Fin q)) → P x = x) :
    (fun x y => halfBlockMatrix a i x (P.symm y)) = halfBlockMatrix a i := by
  classical
  funext x y
  have hSinv := perm_symm_maps_pair_of_maps_pair (a := a) (i := i) hS
  have hfixinv := perm_symm_fixes_complement_of_fixes_complement (a := a) (i := i) hfix
  have hmem : ∀ z, z ∈ ({a, i} : Finset (Fin q)) ↔ z = a ∨ z = i := by
    intro z
    simp
  by_cases hx : x ∈ ({a, i} : Finset (Fin q))
  · have hx' : x = a ∨ x = i := (hmem x).mp hx
    have hxinv : P.symm y ∈ ({a, i} : Finset (Fin q)) ↔
        y ∈ ({a, i} : Finset (Fin q)) := by
      constructor
      · intro hpy
        have hp := hS (P.symm y) hpy
        simpa using hp
      · intro hy
        exact hSinv y hy
    rw [halfBlockMatrix_row_block hai hx' y,
      halfBlockMatrix_row_block hai hx' (P.symm y)]
    by_cases hy : y ∈ ({a, i} : Finset (Fin q))
    · have hy' : y = a ∨ y = i := (hmem y).mp hy
      have hpy' : P.symm y = a ∨ P.symm y = i :=
        (hmem (P.symm y)).mp (hxinv.mpr hy)
      simp [hy', hpy']
    · have hy' : ¬(y = a ∨ y = i) := (hmem y).not.mp hy
      have hpy' : ¬(P.symm y = a ∨ P.symm y = i) :=
        (hmem (P.symm y)).not.mp (fun h => hy (hxinv.mp h))
      simp [hy', hpy']
  · have hx' : ¬(x = a ∨ x = i) := (hmem x).not.mp hx
    have hxa : x ≠ a := fun h => hx' (Or.inl h)
    have hxi : x ≠ i := fun h => hx' (Or.inr h)
    have hxfix : P x = x := hfix x hx
    have hiff : P.symm y = x ↔ y = x := by
      constructor
      · intro h
        have hh := congrArg P h
        simpa [hxfix] using hh
      · intro h
        subst y
        have hh := congrArg P.symm hxfix
        simpa using hh.symm
    rw [halfBlockMatrix_row_other hxa hxi y,
      halfBlockMatrix_row_other hxa hxi (P.symm y)]
    by_cases hyx : y = x
    · subst y
      have hp : P.symm x = x := by
        have hh := congrArg P.symm hxfix
        simpa using hh.symm
      simp [hp]
    · have hpyx : P.symm y ≠ x := fun h => hyx (hiff.mp h)
      simp [hyx, hpyx]


lemma permMatrix_mul_left (π : Equiv.Perm (Fin q))
    (U : Fin q → Fin q → ℝ) :
    matMul (permMatrix π) U = fun x y => U (π x) y := by
  classical
  funext x y
  unfold matMul permMatrix
  rw [Finset.sum_eq_single (π x)]
  · simp
  · intro z _ hz
    have hne : π x ≠ z := fun h => hz h.symm
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ (π x))).elim

lemma trace4_cycleB_models_eq_trace_sq
    {a i : Fin q} (hai : a ≠ i) {P2 P3 : Equiv.Perm (Fin q)}
    (hS : ∀ x ∈ ({a, i} : Finset (Fin q)),
      P3 x ∈ ({a, i} : Finset (Fin q)))
    (hfix : ∀ x, x ∉ ({a, i} : Finset (Fin q)) → P3 x = x) :
    let H := halfBlockMatrix a i
    let M := matMul (permMatrix P2.symm) H
    trace4
      (fun x y => H y (P2.symm x))
      (fun y z => H y (P3.symm z))
      (fun z w => H (P2.symm z) (P3.symm w))
      (fun w x => H x (P3.symm w))
      = matrixTrace (matMul M M) := by
  classical
  intro H M
  have hHP : (fun x y => H x (P3.symm y)) = H :=
    halfBlockMatrix_comp_symm_eq_self hai hS hfix
  have hm0 : (fun x y : Fin q => H y (P2.symm x)) = M := by
    funext x y
    dsimp [M]
    rw [permMatrix_mul_left]
    exact halfBlockMatrix_symm a i y (P2.symm x)
  have hm1 : (fun y z : Fin q => H y (P3.symm z)) = H := by
    simpa using hHP
  have hm2 : (fun z w : Fin q => H (P2.symm z) (P3.symm w)) = M := by
    funext z w
    have hh := congrFun (congrFun hHP (P2.symm z)) w
    dsimp [M]
    rw [permMatrix_mul_left]
    exact hh
  have hm3 : (fun w x : Fin q => H x (P3.symm w)) = H := by
    funext w x
    have hh := congrFun (congrFun hHP x) w
    rw [hh]
    exact halfBlockMatrix_symm a i x w
  rw [hm0]
  rw [hm1]
  rw [hm2]
  rw [hm3]
  rw [trace4_eq_matrixTrace_matMul]
  have hMH : matMul M H = M := by
    dsimp [M]
    rw [matMul_assoc, halfBlockMatrix_mul_self hai]
  rw [hMH]

lemma matrixTrace_sq_permMatrix_halfBlockMatrix {a i : Fin q} (hai : a ≠ i)
    (π : Equiv.Perm (Fin q)) :
    let H := halfBlockMatrix a i
    let v := halfBlockVector a i
    let M := matMul (permMatrix π) H
    matrixTrace (matMul M M)
      = (∑ x : Fin q, if π (π x) = x then (1 : ℝ) else 0)
        - 4 * (∑ x : Fin q, v x * v (π (π x)))
        + 4 * (∑ x : Fin q, v x * v (π x)) ^ 2 := by
  classical
  intro H v M
  have hM : M = fun x y => H (π x) y := by
    dsimp [M]
    rw [permMatrix_mul_left]
  rw [hM]
  unfold matrixTrace matMul
  have hH : ∀ x y : Fin q,
      H (π x) y = (if π x = y then (1 : ℝ) else 0) - 2 * v (π x) * v y := by
    intro x y
    dsimp [H, v]
    rw [halfBlockMatrix_eq_identity_sub_rankOne hai]
  simp_rw [hH]
  ring_nf
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ x : Fin q, ∑ y : Fin q,
      (if π x = y then (1 : ℝ) else 0) * (if π y = x then 1 else 0))
      = ∑ x : Fin q, if π (π x) = x then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (π x)]
    · simp
    · intro y _ hy
      have hxy : ¬(π x = y) := fun h => hy h.symm
      simp [hxy]
    · intro h
      exact (h (Finset.mem_univ (π x))).elim
  have h2 : (∑ x : Fin q, ∑ y : Fin q,
      (if π x = y then (1 : ℝ) else 0) * v (π y) * v x * 2)
      = 2 * (∑ x : Fin q, v x * v (π (π x))) := by
    have hpt : ∀ x : Fin q,
        (∑ y : Fin q,
          (if π x = y then (1 : ℝ) else 0) * v (π y) * v x * 2)
          = 2 * (v x * v (π (π x))) := by
      intro x
      rw [Finset.sum_eq_single (π x)]
      · simp <;> ring
      · intro y _ hy
        have hxy : ¬(π x = y) := fun h => hy h.symm
        simp [hxy]
      · intro h
        exact (h (Finset.mem_univ (π x))).elim
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    rw [← Finset.mul_sum]
  have h3 : (∑ x : Fin q, ∑ y : Fin q,
      v (π x) * v y * (if π y = x then (1 : ℝ) else 0) * 2)
      = 2 * (∑ x : Fin q, v x * v (π (π x))) := by
    have hpt : ∀ x : Fin q,
        (∑ y : Fin q,
          v (π x) * v y * (if π y = x then (1 : ℝ) else 0) * 2)
          = 2 * (v (π x) * v (π.symm x)) := by
      intro x
      rw [Finset.sum_eq_single (π.symm x)]
      · simp <;> ring
      · intro y _ hy
        have hne : ¬(π y = x) := by
          intro h
          apply hy
          calc
            y = π.symm (π y) := by simp
            _ = π.symm x := by rw [h]
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ (π.symm x))).elim
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp π (fun x => v (π x) * v (π.symm x))]
    apply Finset.sum_congr rfl
    intro x _
    simp
    ring
  have h4 : (∑ x : Fin q, ∑ y : Fin q,
      v (π x) * v y * v (π y) * v x * 4)
      = 4 * (∑ x : Fin q, v x * v (π x)) ^ 2 := by
    have hsq : (∑ x : Fin q, v x * v (π x)) ^ 2
        = ∑ x : Fin q, ∑ y : Fin q,
            (v x * v (π x)) * (v y * v (π y)) := by
      rw [sq, Finset.sum_mul_sum]
    rw [hsq]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [h1, h2, h3, h4]
  ring

lemma cycleB_defect_ge_seven_quarters_sub
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hai : a ≠ i)
    (hP3S : ∀ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)))
    (hP3fix : ∀ x, x ∉ ({a, i} : Finset (Fin q)) → (σ3 * σ2) x = x)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (htrace : matrixTrace
      (matMul
        (matMul (permMatrix σ2.symm) (halfBlockMatrix a i))
        (matMul (permMatrix σ2.symm) (halfBlockMatrix a i)))
      ≤ (q : ℝ) - 7 / 4) :
    (7 : ℝ) / 4 - 4 * E
      ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 3 2 := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let H := halfBlockMatrix a i
  let P3 : Equiv.Perm (Fin q) := σ3 * σ2
  let m0 : Fin q → Fin q → ℝ := fun x y => H y (σ2.symm x)
  let m1 : Fin q → Fin q → ℝ := fun x y => H x (P3.symm y)
  let m2 : Fin q → Fin q → ℝ := fun x y => H (σ2.symm x) (P3.symm y)
  let m3 : Fin q → Fin q → ℝ := fun x y => H y (P3.symm x)
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v
    fin_cases v <;> simp [L, fourTuple, hC]
  have hfactor := cycleB_factor_matrixL1_bounds (C := C) (a := a) (i := i)
    (σ2 := σ2) (σ3 := σ3) (E := E) hXY hXZ hYZ
  rcases hfactor with ⟨hB0, hB1, hB3, hB2⟩
  have hB0c : IsCoupling2 (marginAt L 0 2 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
  have hB1c : IsCoupling2 (marginAt L 1 0 3) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
  have hB3c : IsCoupling2 (marginAt L 3 1 2) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
  have hB2c : IsCoupling2 (marginAt L 2 3 0) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
  have hHc : IsCoupling2 H := halfBlockMatrix_isCoupling2 hai
  have hm0c : IsCoupling2 m0 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) σ2.symm
    have htr := isCoupling2_transpose h
    convert htr using 1
    funext x y
    rfl
  have hm1c : IsCoupling2 m1 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) P3.symm
    simpa [m1, H] using h
  have hm2c : IsCoupling2 m2 := by
    have h := isCoupling2_comp_equiv hHc σ2.symm P3.symm
    simpa [m2, H] using h
  have hm3c : IsCoupling2 m3 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) P3.symm
    have htr := isCoupling2_transpose h
    convert htr using 1
    funext x y
    rfl
  have hper := abs_trace4_sub_le_sum_matrixL1 hB0c hB1c hB3c hB2c
    hm0c hm1c hm2c hm3c
  have hB0' : matrixL1 (marginAt L 0 2 1) m0 ≤ E := by simpa [m0, H] using hB0
  have hB1' : matrixL1 (marginAt L 1 0 3) m1 ≤ E := by simpa [m1, H, P3] using hB1
  have hB3' : matrixL1 (marginAt L 3 1 2) m2 ≤ E := by simpa [m2, H] using hB3
  have hB2' : matrixL1 (marginAt L 2 3 0) m3 ≤ E := by simpa [m3, H, P3] using hB2
  have hsum : matrixL1 (marginAt L 0 2 1) m0
      + matrixL1 (marginAt L 1 0 3) m1
      + matrixL1 (marginAt L 3 1 2) m2
      + matrixL1 (marginAt L 2 3 0) m3 ≤ 4 * E := by linarith
  have hmodel_eq := trace4_cycleB_models_eq_trace_sq (a := a) (i := i)
    hai (P2 := σ2) (P3 := P3) hP3S hP3fix
  have hmodel_eq' : trace4 m0 m1 m2 m3
      = matrixTrace
        (matMul (matMul (permMatrix σ2.symm) (halfBlockMatrix a i))
          (matMul (permMatrix σ2.symm) (halfBlockMatrix a i))) := by
    simpa [m0, m1, m2, m3, H, P3] using hmodel_eq
  have hdiff := (abs_le.mp hper).2
  have hgoal :
      (7 : ℝ) / 4 - 4 * E
        ≤ (q : ℝ) - trace4 (marginAt L 0 2 1) (marginAt L 1 0 3)
          (marginAt L 3 1 2) (marginAt L 2 3 0) := by
    linarith [htrace, hdiff, hsum, hmodel_eq']
  change (7 : ℝ) / 4 - 4 * E
    ≤ (q : ℝ) - trace4 (marginAt L 0 2 1) (marginAt L 1 0 3)
      (marginAt L 3 1 2) (marginAt L 2 3 0)
  exact hgoal

lemma halfBlockVector_abs_le_half (a i x : Fin q) :
    |halfBlockVector a i x| ≤ (1 / 2 : ℝ) := by
  unfold halfBlockVector
  split_ifs <;> norm_num

lemma sum_halfBlockVector_mul_comp {a i : Fin q} (hai : a ≠ i)
    (π : Equiv.Perm (Fin q)) :
    (∑ x : Fin q, halfBlockVector a i x * halfBlockVector a i (π x))
      = halfBlockVector a i a * halfBlockVector a i (π a)
        + halfBlockVector a i i * halfBlockVector a i (π i) := by
  classical
  let f : Fin q → ℝ := fun x =>
    halfBlockVector a i x * halfBlockVector a i (π x)
  have hia : i ≠ a := fun h => hai h.symm
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin q)) f
    (Finset.mem_univ a)]
  have herase : (∑ x ∈ (Finset.univ : Finset (Fin q)).erase a, f x) = f i := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro x hx hxi
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      have hv : halfBlockVector a i x = 0 := by
        unfold halfBlockVector
        simp [hxa, hxi]
      simp [f, hv]
    · intro h
      exact (h (by simp [hia])).elim
  rw [herase]

lemma abs_sum_halfBlockVector_mul_comp_le_quarter {a i : Fin q}
    (hai : a ≠ i) (π : Equiv.Perm (Fin q))
    (hnot : ∃ x ∈ ({a, i} : Finset (Fin q)),
      π x ∉ ({a, i} : Finset (Fin q))) :
    |∑ x : Fin q, halfBlockVector a i x * halfBlockVector a i (π x)|
      ≤ (1 / 4 : ℝ) := by
  classical
  rw [sum_halfBlockVector_mul_comp hai π]
  let va := halfBlockVector a i a
  let vpa := halfBlockVector a i (π a)
  let vi := halfBlockVector a i i
  let vpi := halfBlockVector a i (π i)
  have hva : |va| ≤ (1 / 2 : ℝ) := halfBlockVector_abs_le_half a i a
  have hvpa : |vpa| ≤ (1 / 2 : ℝ) := halfBlockVector_abs_le_half a i (π a)
  have hvi : |vi| ≤ (1 / 2 : ℝ) := halfBlockVector_abs_le_half a i i
  have hvpi : |vpi| ≤ (1 / 2 : ℝ) := halfBlockVector_abs_le_half a i (π i)
  have hterm1 : |va * vpa| ≤ (1 / 4 : ℝ) := by
    rw [abs_mul]
    nlinarith [abs_nonneg va, abs_nonneg vpa]
  have hterm2 : |vi * vpi| ≤ (1 / 4 : ℝ) := by
    rw [abs_mul]
    nlinarith [abs_nonneg vi, abs_nonneg vpi]
  have hzero : va * vpa = 0 ∨ vi * vpi = 0 := by
    by_contra h
    push_neg at h
    have hpa0 : vpa ≠ 0 := fun hz => h.1 (by simp [hz])
    have hpi0 : vpi ≠ 0 := fun hz => h.2 (by simp [hz])
    have hpa_mem : π a ∈ ({a, i} : Finset (Fin q)) := by
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      have hv0 : vpa = 0 := by
        unfold vpa halfBlockVector
        simp [hmem.1, hmem.2]
      exact hpa0 hv0
    have hpi_mem : π i ∈ ({a, i} : Finset (Fin q)) := by
      by_contra hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      have hv0 : vpi = 0 := by
        unfold vpi halfBlockVector
        simp [hmem.1, hmem.2]
      exact hpi0 hv0
    rcases hnot with ⟨x, hx, hpx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hpx hpa_mem hpi_mem
    rcases hx with rfl | rfl
    · exact hpx hpa_mem
    · exact hpx hpi_mem
  rcases hzero with hzero | hzero
  · rw [hzero, zero_add]
    exact hterm2
  · rw [hzero, add_zero]
    exact hterm1

lemma three_le_card_of_exists_sq_ne {π : Equiv.Perm (Fin q)}
    (h : ∃ x : Fin q, π (π x) ≠ x) :
    3 ≤ (Finset.univ.filter (fun x : Fin q => π (π x) ≠ x)).card := by
  classical
  rcases h with ⟨x, hx⟩
  let σ : Fin q → Fin q := fun y => π (π y)
  have hinjσ : Function.Injective σ := by
    intro u v huv
    exact π.injective (π.injective huv)
  have h1 : σ x ≠ x := by simpa [σ] using hx
  have h2 : σ (π x) ≠ π x := by
    intro hh
    have h' := congrArg π.symm hh
    apply hx
    simpa [σ] using h'
  have h3 : σ (σ x) ≠ σ x := by
    intro hh
    exact h1 (hinjσ hh)
  have hx_pix : x ≠ π x := by
    intro hh
    apply h1
    have h' := congrArg π hh
    dsimp [σ]
    exact h'.symm.trans hh.symm
  have hx_sig : x ≠ σ x := fun hh => h1 hh.symm
  have hpix_sig : π x ≠ σ x := by
    intro hh
    apply hx_pix
    have h' := congrArg π.symm hh
    simpa [σ] using h'
  have hcard : ({x, π x, σ x} : Finset (Fin q)).card = 3 := by
    simp [hx_pix, hx_sig, hpix_sig]
  have hsub : ({x, π x, σ x} : Finset (Fin q)) ⊆
      Finset.univ.filter (fun y : Fin q => π (π y) ≠ y) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl | rfl
    · simpa [σ] using h1
    · simpa [σ] using h2
    · simpa [σ] using h3
  have hc := Finset.card_le_card hsub
  omega

lemma abs_sum_halfBlockVector_mul_comp_sq_le_half {a i : Fin q}
    (hai : a ≠ i) (π : Equiv.Perm (Fin q)) :
    |∑ x : Fin q, halfBlockVector a i x * halfBlockVector a i (π (π x))|
      ≤ (1 / 2 : ℝ) := by
  classical
  change |∑ x : Fin q, halfBlockVector a i x
      * halfBlockVector a i ((π.trans π) x)| ≤ (1 / 2 : ℝ)
  rw [sum_halfBlockVector_mul_comp (a := a) (i := i) hai (π.trans π)]
  have hva : |halfBlockVector a i a| ≤ (1 / 2 : ℝ) :=
    halfBlockVector_abs_le_half a i a
  have hvpa : |halfBlockVector a i (π (π a))| ≤ (1 / 2 : ℝ) :=
    halfBlockVector_abs_le_half a i (π (π a))
  have hvi : |halfBlockVector a i i| ≤ (1 / 2 : ℝ) :=
    halfBlockVector_abs_le_half a i i
  have hvpi : |halfBlockVector a i (π (π i))| ≤ (1 / 2 : ℝ) :=
    halfBlockVector_abs_le_half a i (π (π i))
  have hta : |halfBlockVector a i a * halfBlockVector a i (π (π a))|
      ≤ (1 / 4 : ℝ) := by
    rw [abs_mul]
    nlinarith [abs_nonneg (halfBlockVector a i a),
      abs_nonneg (halfBlockVector a i (π (π a)))]
  have hti : |halfBlockVector a i i * halfBlockVector a i (π (π i))|
      ≤ (1 / 4 : ℝ) := by
    rw [abs_mul]
    nlinarith [abs_nonneg (halfBlockVector a i i),
      abs_nonneg (halfBlockVector a i (π (π i)))]
  calc
    |halfBlockVector a i a * halfBlockVector a i (π (π a))
        + halfBlockVector a i i * halfBlockVector a i (π (π i))|
        ≤ |halfBlockVector a i a * halfBlockVector a i (π (π a))|
          + |halfBlockVector a i i * halfBlockVector a i (π (π i))| :=
          abs_add_le _ _
    _ ≤ (1 / 4 : ℝ) + (1 / 4 : ℝ) := add_le_add hta hti
    _ = (1 / 2 : ℝ) := by norm_num

lemma sum_ite_eq_card_filter (p : Fin q → Prop) [DecidablePred p] :
    (∑ x : Fin q, if p x then (1 : ℝ) else 0)
      = ((Finset.univ.filter p).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

lemma abs_halfBlockVector_mul_le_quarter (a i x y : Fin q) :
    |halfBlockVector a i x * halfBlockVector a i y| ≤ (1 / 4 : ℝ) := by
  rw [abs_mul]
  have hx : |halfBlockVector a i x| ≤ (1 / 2 : ℝ) :=
    halfBlockVector_abs_le_half a i x
  have hy : |halfBlockVector a i y| ≤ (1 / 2 : ℝ) :=
    halfBlockVector_abs_le_half a i y
  nlinarith [abs_nonneg (halfBlockVector a i x), abs_nonneg (halfBlockVector a i y)]

lemma s2_ge_neg_quarter_of_card_three {a i : Fin q} (hai : a ≠ i)
    {π : Equiv.Perm (Fin q)}
    (hcard : (Finset.univ.filter (fun x : Fin q => π (π x) ≠ x)).card = 3) :
    (-1 / 4 : ℝ)
      ≤ ∑ x : Fin q, halfBlockVector a i x * halfBlockVector a i (π (π x)) := by
  classical
  let v := halfBlockVector a i
  let σ : Fin q → Fin q := fun x => π (π x)
  let M := Finset.univ.filter (fun x : Fin q => π (π x) ≠ x)
  have hsum : (∑ x : Fin q, v x * v (σ x)) = v a * v (σ a) + v i * v (σ i) := by
    dsimp [v, σ]
    simpa [Equiv.trans] using sum_halfBlockVector_mul_comp (a := a) (i := i) hai
      (π.trans π)
  have hta_low : -(1 / 4 : ℝ) ≤ v a * v (σ a) :=
    (abs_le.mp (abs_halfBlockVector_mul_le_quarter a i a (σ a))).1
  have hti_low : -(1 / 4 : ℝ) ≤ v i * v (σ i) :=
    (abs_le.mp (abs_halfBlockVector_mul_le_quarter a i i (σ i))).1
  change (-1 / 4 : ℝ) ≤ ∑ x : Fin q, v x * v (σ x)
  by_contra hlt
  push_neg at hlt
  rw [hsum] at hlt
  have hva : v a = (1 / 2 : ℝ) := by simp [v, halfBlockVector]
  have hA : σ a = i := by
    by_contra hne
    have hta_nonneg : 0 ≤ v a * v (σ a) := by
      by_cases hmem : σ a ∈ ({a, i} : Finset (Fin q))
      · have hsa : σ a = a := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact h
          · exact absurd h hne
        rw [hsa, hva]
        norm_num
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        have hv0 : v (σ a) = 0 := by
          simp [v, halfBlockVector, hmem.1, hmem.2]
        rw [hv0]
        ring_nf
        norm_num
    linarith
  have hI : σ i = a := by
    by_contra hne
    have hti_nonneg : 0 ≤ v i * v (σ i) := by
      by_cases hmem : σ i ∈ ({a, i} : Finset (Fin q))
      · have hsi : σ i = i := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact absurd h hne
          · exact h
        have hvi : v i = -1 / 2 := by
          simp [v, halfBlockVector, hai.symm]
        rw [hsi, hvi]
        norm_num
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        have hv0 : v (σ i) = 0 := by
          simp [v, halfBlockVector, hmem.1, hmem.2]
        rw [hv0]
        ring_nf
        norm_num
    linarith
  have haM : a ∈ M := by
    simp [M, σ, hA, hai.symm]
  have hiM : i ∈ M := by
    simp [M, σ, hI, hai]
  have hsub2 : ({a, i} : Finset (Fin q)) ⊆ M := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haM
    · exact hiM
  have hnotsubset : ¬ M ⊆ ({a, i} : Finset (Fin q)) := by
    intro hs
    have hc := Finset.card_le_card hs
    have hpair : ({a, i} : Finset (Fin q)).card = 2 :=
      Finset.card_pair_eq_two_iff.mpr hai
    rw [hcard, hpair] at hc
    omega
  rw [Finset.not_subset] at hnotsubset
  rcases hnotsubset with ⟨c, hcM, hcnot⟩
  have hca : c ≠ a := by
    intro h; apply hcnot; simp [h]
  have hci : c ≠ i := by
    intro h; apply hcnot; simp [h]
  have hσcM : σ c ∈ M := by
    have hcinj : π (π (σ c)) ≠ σ c := by
      intro hfix
      have hinjσ : Function.Injective σ := by
        intro u w huw
        exact π.injective (π.injective huw)
      have hσc : σ c = c := hinjσ hfix
      have hcneq : σ c ≠ c := by
        simpa [M] using hcM
      exact hcneq hσc
    simp [M, hcinj]
  have hnot_a : σ c ≠ a := by
    intro h
    apply hci
    have hinj2 : Function.Injective (fun x => π (π x)) := by
      intro u w huw
      exact π.injective (π.injective huw)
    have := hinj2 (h.trans hI.symm)
    exact this
  have hnot_i : σ c ≠ i := by
    intro h
    apply hca
    have hinj2 : Function.Injective (fun x => π (π x)) := by
      intro u w huw
      exact π.injective (π.injective huw)
    have := hinj2 (h.trans hA.symm)
    exact this
  have hsetcard : ({a, i, c} : Finset (Fin q)).card = 3 := by
    simp [hai, hca, hci, hai.symm, hca.symm, hci.symm]
  have hsetsub : ({a, i, c} : Finset (Fin q)) ⊆ M := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact haM
    · exact hiM
    · exact hcM
  have heqM : ({a, i, c} : Finset (Fin q)) = M := by
    apply Finset.eq_of_subset_of_card_le hsetsub
    rw [hcard, hsetcard]
  have hσc_in_set : σ c ∈ ({a, i, c} : Finset (Fin q)) := by
    rw [heqM]
    exact hσcM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσc_in_set
  rcases hσc_in_set with h | h | h
  · exact hnot_a h
  · exact hnot_i h
  · have hcneq : σ c ≠ c := by simpa [M] using hcM
    exact hcneq h

lemma matrixTrace_sq_permMatrix_halfBlockMatrix_le_of_not_maps
    {a i : Fin q} (hai : a ≠ i) (π : Equiv.Perm (Fin q))
    (hnot : ∃ x ∈ ({a, i} : Finset (Fin q)),
      π x ∉ ({a, i} : Finset (Fin q))) :
    matrixTrace
      (matMul
        (matMul (permMatrix π) (halfBlockMatrix a i))
        (matMul (permMatrix π) (halfBlockMatrix a i)))
      ≤ (q : ℝ) - 7 / 4 := by
  classical
  let H := halfBlockMatrix a i
  let v := halfBlockVector a i
  let M := matMul (permMatrix π) H
  let F : ℝ := ∑ x : Fin q, if π (π x) = x then (1 : ℝ) else 0
  let s1 : ℝ := ∑ x : Fin q, v x * v (π x)
  let s2 : ℝ := ∑ x : Fin q, v x * v (π (π x))
  let c : ℕ := (Finset.univ.filter (fun x : Fin q => π (π x) ≠ x)).card
  have hform : matrixTrace (matMul M M) = F - 4 * s2 + 4 * s1 ^ 2 := by
    simpa [H, v, M, F, s1, s2] using
      matrixTrace_sq_permMatrix_halfBlockMatrix (a := a) (i := i) hai π
  have h1abs : |s1| ≤ (1 / 4 : ℝ) := by
    simpa [v, s1] using abs_sum_halfBlockVector_mul_comp_le_quarter hai π hnot
  have h4s1 : 4 * s1 ^ 2 ≤ (1 / 4 : ℝ) := by
    have hb := abs_le.mp h1abs
    have hsq : s1 ^ 2 ≤ (1 / 4) ^ 2 := by
      nlinarith [hb.1, hb.2, sq_nonneg (s1 - 1 / 4), sq_nonneg (s1 + 1 / 4)]
    nlinarith
  have hqF : (q : ℝ) - F = (c : ℝ) := by
    have hq_eq : (q : ℝ) = ∑ x : Fin q, (1 : ℝ) := by simp
    rw [hq_eq]
    dsimp [F]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x : Fin q,
        (1 : ℝ) - (if π (π x) = x then (1 : ℝ) else 0)
          = if π (π x) ≠ x then (1 : ℝ) else 0 := by
      intro x
      by_cases h : π (π x) = x <;> simp [h]
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    exact sum_ite_eq_card_filter (fun x : Fin q => π (π x) ≠ x)
  by_cases hmove : ∃ x : Fin q, π (π x) ≠ x
  · have hcge : 3 ≤ c := three_le_card_of_exists_sq_ne hmove
    by_cases hc3 : c = 3
    · have hs2low : (-1 / 4 : ℝ) ≤ s2 := by
        simpa [v, s2] using s2_ge_neg_quarter_of_card_three hai hc3
      have hc3real : (c : ℝ) = 3 := by exact_mod_cast hc3
      have hq : (7 : ℝ) / 4 ≤ (c : ℝ) + 4 * s2 - 4 * s1 ^ 2 := by nlinarith
      rw [hform]
      linarith
    · have hc4 : 4 ≤ c := by omega
      have hc4real : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc4
      have hs2abs : |s2| ≤ (1 / 2 : ℝ) := by
        simpa [v, s2] using abs_sum_halfBlockVector_mul_comp_sq_le_half hai π
      have hs2low : -(1 / 2 : ℝ) ≤ s2 := (abs_le.mp hs2abs).1
      have hq : (7 : ℝ) / 4 ≤ (c : ℝ) + 4 * s2 - 4 * s1 ^ 2 := by nlinarith
      rw [hform]
      linarith
  · push_neg at hmove
    have hFq : F = (q : ℝ) := by
      dsimp [F]
      have hpt : ∀ x : Fin q,
          (if π (π x) = x then (1 : ℝ) else 0) = 1 := by
        intro x; simp [hmove x]
      rw [Finset.sum_congr rfl (fun x _ => hpt x)]
      simp
    have hs2half : s2 = 1 / 2 := by
      have hs : s2 = ∑ x : Fin q, v x * v x := by
        apply Finset.sum_congr rfl
        intro x _
        simp [hmove x]
      rw [hs]
      simpa [sq, v] using halfBlockVector_sq_sum (a := a) (i := i) hai
    rw [hform, hFq, hs2half]
    nlinarith

lemma common_irreducible_sigma2_preserves_set
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2))
    (hai : a ≠ i)
    (hP3S : ∀ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)))
    (hP3fix : ∀ x, x ∉ ({a, i} : Finset (Fin q)) → (σ3 * σ2) x = x)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hno : 4 * E + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
      * (windowL (fourTuple C C C C) - 3) < (1 / 2 : ℝ)) :
    ∀ x ∈ ({a, i} : Finset (Fin q)), σ2 x ∈ ({a, i} : Finset (Fin q)) := by
  classical
  by_contra hnot2
  push_neg at hnot2
  have hnotpi : ∃ x ∈ ({a, i} : Finset (Fin q)),
      σ2.symm x ∉ ({a, i} : Finset (Fin q)) := by
    by_contra h
    push_neg at h
    have h2 := perm_symm_maps_pair_of_maps_pair
      (a := a) (i := i) (P := σ2.symm) h
    rcases hnot2 with ⟨x, hx, hpx⟩
    exact hpx (by simpa using h2 x hx)
  have htrace := matrixTrace_sq_permMatrix_halfBlockMatrix_le_of_not_maps
    (a := a) (i := i) hai σ2.symm hnotpi
  have hlow := cycleB_defect_ge_seven_quarters_sub hC hai hP3S hP3fix
    hXY hXZ hYZ htrace
  have hup := (common_irreducible_cycle_defects_le hC hI hsmall).2.1
  linarith

lemma abs_trace3_sub_first_le_matrixL1 {A A' B C : Fin q → Fin q → ℝ}
    (hB : IsCoupling2 B) (hC : IsCoupling2 C) :
    |trace3 A B C - trace3 A' B C| ≤ matrixL1 A A' := by
  classical
  let E : Fin q → Fin q → ℝ := fun a b => A a b - A' a b
  have hdiff : trace3 A B C - trace3 A' B C = trace3 E B C := by
    have h := trace3_linear_first (q := q) 1 (-1) A A' B C
    simpa [E, sub_eq_add_neg] using h.symm
  rw [hdiff]
  have hinner : ∀ a b : Fin q, (∑ c : Fin q, B b c * C c a) ≤ 1 := by
    intro a b
    calc
      (∑ c : Fin q, B b c * C c a) ≤ ∑ c : Fin q, B b c := by
        apply Finset.sum_le_sum
        intro c _
        have hB0 : 0 ≤ B b c := hB.1 b c
        have hC1 : C c a ≤ 1 := isCoupling2_le_one hC c a
        have := mul_le_mul_of_nonneg_left hC1 hB0
        simpa using this
      _ = 1 := hB.2.1 b
  have hinner0 : ∀ a b : Fin q, 0 ≤ ∑ c : Fin q, B b c * C c a := by
    intro a b
    exact Finset.sum_nonneg (fun c _ => mul_nonneg (hB.1 b c) (hC.1 c a))
  have habs : |trace3 E B C|
      ≤ ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
        |E a b * B b c * C c a| := by
    unfold trace3
    calc
      |∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, E a b * B b c * C c a|
          ≤ ∑ a : Fin q, |∑ b : Fin q, ∑ c : Fin q,
              E a b * B b c * C c a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin q, ∑ b : Fin q,
          |∑ c : Fin q, E a b * B b c * C c a| := by
            apply Finset.sum_le_sum
            intro a _
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
          |E a b * B b c * C c a| := by
            apply Finset.sum_le_sum
            intro a _
            apply Finset.sum_le_sum
            intro b _
            exact Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ a b : Fin q,
      (∑ c : Fin q, |E a b * B b c * C c a|) ≤ |E a b| := by
    intro a b
    calc
      (∑ c : Fin q, |E a b * B b c * C c a|)
          = ∑ c : Fin q, |E a b| * (B b c * C c a) := by
            apply Finset.sum_congr rfl
            intro c _
            have hB0 : 0 ≤ B b c := hB.1 b c
            have hC0 : 0 ≤ C c a := hC.1 c a
            rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_nonneg hC0]
            ring
      _ = |E a b| * (∑ c : Fin q, B b c * C c a) := by
            rw [Finset.mul_sum]
      _ ≤ |E a b| * 1 :=
            mul_le_mul_of_nonneg_left (hinner a b) (abs_nonneg _)
      _ = |E a b| := by ring
  calc
    |trace3 E B C|
        ≤ ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
            |E a b * B b c * C c a| := habs
    _ ≤ ∑ a : Fin q, ∑ b : Fin q, |E a b| := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          exact hterm a b
    _ = matrixL1 A A' := by
          unfold matrixL1 E
          rfl


lemma abs_trace3_sub_le_sum_matrixL1 {U V W U' V' W' : Fin q → Fin q → ℝ}
    (hU : IsCoupling2 U) (hV : IsCoupling2 V) (hW : IsCoupling2 W)
    (hU' : IsCoupling2 U') (hV' : IsCoupling2 V') (hW' : IsCoupling2 W') :
    |trace3 U V W - trace3 U' V' W'|
      ≤ matrixL1 U U' + matrixL1 V V' + matrixL1 W W' := by
  classical
  have h1 := abs_trace3_sub_first_le_matrixL1 (A := U) (A' := U') hV hW
  have h2r := abs_trace3_sub_first_le_matrixL1 (A := V) (A' := V') hW hU'
  have h2 : |trace3 U' V W - trace3 U' V' W| ≤ matrixL1 V V' := by
    rw [trace3_rotate_left U' V W, trace3_rotate_left U' V' W]
    exact h2r
  have h3r := abs_trace3_sub_first_le_matrixL1 (A := W) (A' := W') hU' hV'
  have h3 : |trace3 U' V' W - trace3 U' V' W'| ≤ matrixL1 W W' := by
    rw [trace3_rotate_left U' V' W, trace3_rotate_left V' W U',
      trace3_rotate_left U' V' W', trace3_rotate_left V' W' U']
    exact h3r
  let A0 : ℝ := trace3 U V W
  let A1 : ℝ := trace3 U' V W
  let A2 : ℝ := trace3 U' V' W
  let A3 : ℝ := trace3 U' V' W'
  have t1 := abs_add_le (A0 - A1) (A1 - A2)
  have t2 := abs_add_le ((A0 - A1) + (A1 - A2)) (A2 - A3)
  have htri : |A0 - A3| ≤ |A0 - A1| + |A1 - A2| + |A2 - A3| := by
    have hae : A0 - A3 = ((A0 - A1) + (A1 - A2)) + (A2 - A3) := by ring
    rw [hae]
    linarith [t1, t2]
  have h01 : |A0 - A1| ≤ matrixL1 U U' := by simpa [A0, A1] using h1
  have h12 : |A1 - A2| ≤ matrixL1 V V' := by simpa [A1, A2] using h2
  have h23 : |A2 - A3| ≤ matrixL1 W W' := by simpa [A2, A3] using h3
  have hgoal : |A0 - A3| ≤ matrixL1 U U' + matrixL1 V V' + matrixL1 W W' := by
    linarith
  simpa [A0, A3] using hgoal

lemma marginAt_two_one_zero (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 2 1 0 = fun a b => margXY (L 2) b a := by
  simp [marginAt, coordIndex, localMarg]

lemma tri012_ge_one_sub_three_mul
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hai : a ≠ i)
    (hσ2S : ∀ x ∈ ({a, i} : Finset (Fin q)),
      σ2 x ∈ ({a, i} : Finset (Fin q)))
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E) :
    (1 : ℝ) - 3 * E
      ≤ triOriented (fourTuple C C C C) 0 1 2 := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let H := halfBlockMatrix a i
  let m0 : Fin q → Fin q → ℝ := fun x y => H y (σ2.symm x)
  let m1 : Fin q → Fin q → ℝ := fun x y => H x (σ2.symm y)
  let m2 : Fin q → Fin q → ℝ := fun x y => H y (σ2.symm x)
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v; fin_cases v <;> simp [L, fourTuple, hC]
  have h0c : IsCoupling2 (marginAt L 0 2 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
  have h1c : IsCoupling2 (marginAt L 1 0 2) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have h2c : IsCoupling2 (marginAt L 2 1 0) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 0)
      (by decide) (by decide) (by decide)
  have hHc : IsCoupling2 H := halfBlockMatrix_isCoupling2 hai
  have hm0c : IsCoupling2 m0 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) σ2.symm
    have htr := isCoupling2_transpose h
    convert htr using 1
    funext x y
    rfl
  have hm1c : IsCoupling2 m1 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) σ2.symm
    simpa [m1, H] using h
  have hm2c : IsCoupling2 m2 := by
    have h := isCoupling2_comp_equiv hHc (Equiv.refl (Fin q)) σ2.symm
    have htr := isCoupling2_transpose h
    convert htr using 1
    funext x y
    rfl
  have hXYt : matrixL1 (fun x y => margXY C y x) m0 ≤ E := by
    rw [matrixL1_transpose]
    simpa [m0, H] using hXY
  have h0eq : marginAt L 0 2 1 = fun x y => margXY C y x := by
    simpa [L, fourTuple] using marginAt_zero_two_one L
  have h1eq : marginAt L 1 0 2 = margXY C := by
    simpa [L, fourTuple] using marginAt_one_zero_two L
  have h2eq : marginAt L 2 1 0 = fun x y => margXY C y x := by
    simpa [L, fourTuple] using marginAt_two_one_zero L
  have h0b : matrixL1 (marginAt L 0 2 1) m0 ≤ E := by
    rw [h0eq]; exact hXYt
  have h1b : matrixL1 (marginAt L 1 0 2) m1 ≤ E := by
    rw [h1eq]; simpa [m1, H] using hXY
  have h2b : matrixL1 (marginAt L 2 1 0) m2 ≤ E := by
    rw [h2eq]; exact hXYt
  have hper := abs_trace3_sub_le_sum_matrixL1 h0c h1c h2c hm0c hm1c hm2c
  have hσ2invS : ∀ x ∈ ({a, i} : Finset (Fin q)),
      σ2.symm x ∈ ({a, i} : Finset (Fin q)) :=
    perm_symm_maps_pair_of_maps_pair hσ2S
  have hmodel : (1 : ℝ) ≤ trace3 m0 m1 m2 := by
    unfold trace3
    let S : Finset (Fin q) := {a, i}
    have hpair : S.card = 2 := Finset.card_pair_eq_two_iff.mpr hai
    have hnonneg : ∀ x : Fin q, ∀ y : Fin q,
        0 ≤ m0 x y * m1 y x * m2 x x := by
      intro x y
      exact mul_nonneg (mul_nonneg (hm0c.1 x y) (hm1c.1 y x)) (hm2c.1 x x)
    have hnonneg2 : ∀ x : Fin q, ∀ y : Fin q, ∀ z : Fin q,
        0 ≤ m0 x y * m1 y z * m2 z x := by
      intro x y z
      exact mul_nonneg (mul_nonneg (hm0c.1 x y) (hm1c.1 y z)) (hm2c.1 z x)
    have houter : (∑ x ∈ S, ∑ y : Fin q, ∑ z : Fin q,
          m0 x y * m1 y z * m2 z x)
        ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          m0 x y * m1 y z * m2 z x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro x _ _
      exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg
        (fun z _ => hnonneg2 x y z))
    have hmid : (∑ x ∈ S, ∑ y ∈ S, ∑ z : Fin q,
          m0 x y * m1 y z * m2 z x)
        ≤ ∑ x ∈ S, ∑ y : Fin q, ∑ z : Fin q,
          m0 x y * m1 y z * m2 z x := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro y _ _
      exact Finset.sum_nonneg (fun z _ => hnonneg2 x y z)
    have hinner : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
          m0 x y * m1 y z * m2 z x)
        ≤ ∑ x ∈ S, ∑ y ∈ S, ∑ z : Fin q,
          m0 x y * m1 y z * m2 z x := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro z _ _
      exact hnonneg2 x y z
    have htriple : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S,
          m0 x y * m1 y z * m2 z x) = 1 := by
      have hterm : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
          m0 x y * m1 y z * m2 z x = (1 / 8 : ℝ) := by
        intro x hx y hy z hz
        have hxd : x = a ∨ x = i := by simpa [S] using hx
        have hyd : y = a ∨ y = i := by simpa [S] using hy
        have hzd : z = a ∨ z = i := by simpa [S] using hz
        have hxinv : σ2.symm x ∈ S := hσ2invS x hx
        have hyinv : σ2.symm y ∈ S := hσ2invS y hy
        have hxinv' : σ2.symm x = a ∨ σ2.symm x = i := by simpa [S] using hxinv
        have hyinv' : σ2.symm y = a ∨ σ2.symm y = i := by simpa [S] using hyinv
        have hm0 : m0 x y = (1 / 2 : ℝ) := by
          dsimp [m0, H]
          rw [halfBlockMatrix_row_block hai hyd (σ2.symm x)]
          simp [hxinv']
        have hm1 : m1 y z = (1 / 2 : ℝ) := by
          dsimp [m1, H]
          rw [halfBlockMatrix_row_block hai hyd (σ2.symm z)]
          have hzinv1 : σ2.symm z ∈ S := hσ2invS z hz
          have hzinv1' : σ2.symm z = a ∨ σ2.symm z = i := by simpa [S] using hzinv1
          simp [hzinv1']
        have hm2 : m2 z x = (1 / 2 : ℝ) := by
          dsimp [m2, H]
          rw [halfBlockMatrix_row_block hai hxd (σ2.symm z)]
          have hzinv : σ2.symm z ∈ S := hσ2invS z hz
          have hzinv' : σ2.symm z = a ∨ σ2.symm z = i := by simpa [S] using hzinv
          simp [hzinv']
        rw [hm0, hm1, hm2]
        norm_num
      calc
        (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, m0 x y * m1 y z * m2 z x)
            = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, (1 / 8 : ℝ) := by
              apply Finset.sum_congr rfl; intro x hx
              apply Finset.sum_congr rfl; intro y hy
              apply Finset.sum_congr rfl; intro z hz
              exact hterm x hx y hy z hz
        _ = 1 := by
              simp [S, hpair]
              norm_num
    calc
      (1 : ℝ)
          = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, m0 x y * m1 y z * m2 z x :=
              htriple.symm
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, ∑ z : Fin q, m0 x y * m1 y z * m2 z x :=
              hinner
      _ ≤ ∑ x ∈ S, ∑ y : Fin q, ∑ z : Fin q,
              m0 x y * m1 y z * m2 z x := hmid
      _ ≤ ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              m0 x y * m1 y z * m2 z x := houter
  have hsum : matrixL1 (marginAt L 0 2 1) m0
      + matrixL1 (marginAt L 1 0 2) m1
      + matrixL1 (marginAt L 2 1 0) m2 ≤ 3 * E := by linarith
  have hdiff := (abs_le.mp hper).1
  have hlow : (1 : ℝ) - 3 * E
      ≤ trace3 (marginAt L 0 2 1) (marginAt L 1 0 2) (marginAt L 2 1 0) := by
    linarith
  simpa [triOriented, L, fourTuple] using hlow

lemma windowT_ge_tri012 {L : Fin 4 → Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ v : Fin 4, IsCoupling (L v)) :
    triOriented L 0 1 2 ≤ windowT L := by
  classical
  unfold windowT triOriented
  have h013 : 0 ≤ trace3 (marginAt L 0 3 1) (marginAt L 1 0 3)
      (marginAt L 3 1 0) := by
    apply trace3_nonneg <;>
      exact (marginAt_isCoupling2 hL (by decide) (by decide) (by decide)).1
  have h023 : 0 ≤ trace3 (marginAt L 0 3 2) (marginAt L 2 0 3)
      (marginAt L 3 2 0) := by
    apply trace3_nonneg <;>
      exact (marginAt_isCoupling2 hL (by decide) (by decide) (by decide)).1
  have h123 : 0 ≤ trace3 (marginAt L 1 3 2) (marginAt L 2 1 3)
      (marginAt L 3 2 1) := by
    apply trace3_nonneg <;>
      exact (marginAt_isCoupling2 hL (by decide) (by decide) (by decide)).1
  linarith

lemma tri012_windowT_conflict
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hai : a ≠ i)
    (hσ2S : ∀ x ∈ ({a, i} : Finset (Fin q)),
      σ2 x ∈ ({a, i} : Finset (Fin q)))
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hT : windowT (fourTuple C C C C) < (1 : ℝ) - 3 * E) : False := by
  classical
  have htri := tri012_ge_one_sub_three_mul hC hai hσ2S hXY
  have hwt := windowT_ge_tri012 (L := fourTuple C C C C) (fun v => by
    fin_cases v <;> simpa [fourTuple] using hC)
  linarith

lemma common_irreducible_exceptional_sets_coincide
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2))
    (hai : a ≠ i)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hno : 4 * E + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
      * (windowL (fourTuple C C C C) - 3) < (1 / 2 : ℝ)) :
    (∀ x ∈ ({a, i} : Finset (Fin q)), σ2 x ∈ ({a, i} : Finset (Fin q)))
    ∧ (∀ x ∈ ({a, i} : Finset (Fin q)), (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)))
    ∧ (∀ x, x ∉ ({a, i} : Finset (Fin q)) → (σ3 * σ2) x = x) := by
  classical
  have hP3 := common_irreducible_P3_stabilizer hC hI hsmall hai
    hXY hXZ hYZ hno
  have hσ2 := common_irreducible_sigma2_preserves_set hC hI hsmall hai
    hP3.1 hP3.2 hXY hXZ hYZ hno
  exact ⟨hσ2, hP3.1, hP3.2⟩

lemma common_irreducible_halfBlock_conflict
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    (hsmall : windowL (fourTuple C C C C) ≤ 3 + 1 / (100 * ((q : ℝ) + 1) ^ 2))
    (hai : a ≠ i)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hno : 4 * E + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
      * (windowL (fourTuple C C C C) - 3) < (1 / 2 : ℝ))
    (hT : windowT (fourTuple C C C C) < (1 : ℝ) - 3 * E) : False := by
  classical
  have hsets := common_irreducible_exceptional_sets_coincide hC hI hsmall hai
    hXY hXZ hYZ hno
  exact tri012_windowT_conflict hC hai hsets.1 hXY hT

lemma fourTuple_update_zero (A B C D X : Fin q → Fin q → Fin q → ℝ) :
    Function.update (fourTuple A B C D) 0 X = fourTuple X B C D := by
  funext v x y z
  fin_cases v <;> simp [fourTuple, Function.update_apply]

lemma fourTuple_update_one (A B C D X : Fin q → Fin q → Fin q → ℝ) :
    Function.update (fourTuple A B C D) 1 X = fourTuple A X C D := by
  funext v x y z
  fin_cases v <;> simp [fourTuple, Function.update_apply]

lemma fourTuple_update_two (A B C D X : Fin q → Fin q → Fin q → ℝ) :
    Function.update (fourTuple A B C D) 2 X = fourTuple A B X D := by
  funext v x y z
  fin_cases v <;> simp [fourTuple, Function.update_apply]

lemma fourTuple_update_three (A B C D X : Fin q → Fin q → Fin q → ℝ) :
    Function.update (fourTuple A B C D) 3 X = fourTuple A B C X := by
  funext v x y z
  fin_cases v <;> simp [fourTuple, Function.update_apply]

lemma windowT_fourTuple_mix_ge
    {A B C : Fin q → Fin q → Fin q → ℝ} {r : ℝ}
    (hA : IsCoupling A) (hB : IsCoupling B) (hCc : IsCoupling C)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hC : C = fun x y z => r * A x y z + (1 - r) * B x y z) :
    r ^ 4 * windowT (fourTuple A A A A) ≤ windowT (fourTuple C C C C) := by
  classical
  let T : (Fin q → Fin q → Fin q → ℝ) → (Fin q → Fin q → Fin q → ℝ) →
      (Fin q → Fin q → Fin q → ℝ) → (Fin q → Fin q → Fin q → ℝ) → ℝ :=
    fun a b c d => windowT (fourTuple a b c d)
  let s : ℝ := 1 - r
  have hts : r + s = 1 := by dsimp [s]; ring
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hmix : (fun x y z => r * A x y z + s * B x y z) = C := by
    funext x y z
    rw [hC]
  have hstep0 : T C C C C = r * T A C C C + s * T B C C C := by
    have h := windowT_update_affine (fourTuple C C C C) 0 r s A B hts
    rw [hmix] at h
    simp_rw [fourTuple_update_zero] at h
    simpa [T] using h
  have hstep1 : T A C C C = r * T A A C C + s * T A B C C := by
    have h := windowT_update_affine (fourTuple A C C C) 1 r s A B hts
    rw [hmix] at h
    simp_rw [fourTuple_update_one] at h
    simpa [T] using h
  have hstep2 : T A A C C = r * T A A A C + s * T A A B C := by
    have h := windowT_update_affine (fourTuple A A C C) 2 r s A B hts
    rw [hmix] at h
    simp_rw [fourTuple_update_two] at h
    simpa [T] using h
  have hstep3 : T A A A C = r * T A A A A + s * T A A A B := by
    have h := windowT_update_affine (fourTuple A A A C) 3 r s A B hts
    rw [hmix] at h
    simp_rw [fourTuple_update_three] at h
    simpa [T] using h
  have hTnonneg : ∀ x y z w : Fin q → Fin q → Fin q → ℝ,
      IsCoupling x → IsCoupling y → IsCoupling z → IsCoupling w →
      0 ≤ T x y z w := by
    intro x y z w hx hy hz hw
    apply windowT_nonneg
    intro v
    fin_cases v <;> simp [fourTuple, hx, hy, hz, hw]
  have hbccc : 0 ≤ T B C C C := hTnonneg B C C C hB hCc hCc hCc
  have habcc : 0 ≤ T A B C C := hTnonneg A B C C hA hB hCc hCc
  have haabc : 0 ≤ T A A B C := hTnonneg A A B C hA hA hB hCc
  have haaab : 0 ≤ T A A A B := hTnonneg A A A B hA hA hA hB
  have h0ge : r * T A C C C ≤ T C C C C := by
    rw [hstep0]
    nlinarith [mul_nonneg hs0 hbccc]
  have h1ge : r * T A A C C ≤ T A C C C := by
    rw [hstep1]
    nlinarith [mul_nonneg hs0 habcc]
  have h2ge : r * T A A A C ≤ T A A C C := by
    rw [hstep2]
    nlinarith [mul_nonneg hs0 haabc]
  have h3ge : r * T A A A A ≤ T A A A C := by
    rw [hstep3]
    nlinarith [mul_nonneg hs0 haaab]
  have q1 : r ^ 2 * T A A C C ≤ T C C C C := by
    calc
      r ^ 2 * T A A C C = r * (r * T A A C C) := by ring
      _ ≤ r * T A C C C := mul_le_mul_of_nonneg_left h1ge hr0
      _ ≤ T C C C C := h0ge
  have q2 : r ^ 3 * T A A A C ≤ T C C C C := by
    calc
      r ^ 3 * T A A A C = r ^ 2 * (r * T A A A C) := by ring
      _ ≤ r ^ 2 * T A A C C :=
        mul_le_mul_of_nonneg_left h2ge (by positivity)
      _ ≤ T C C C C := q1
  have q3 : r ^ 4 * T A A A A ≤ T C C C C := by
    calc
      r ^ 4 * T A A A A = r ^ 3 * (r * T A A A A) := by ring
      _ ≤ r ^ 3 * T A A A C :=
        mul_le_mul_of_nonneg_left h3ge (by positivity)
      _ ≤ T C C C C := q2
  simpa [T] using q3


lemma windowFunctional_fourTuple_mix_ge
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {A B C : Fin q → Fin q → Fin q → ℝ} {r : ℝ}
    (hA : IsCoupling A) (hB : IsCoupling B) (hCc : IsCoupling C)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hC : C = fun x y z => r * A x y z + (1 - r) * B x y z) :
    r ^ 4 * (windowFunctional (fourTuple A A A A) - 3)
      ≤ windowFunctional (fourTuple C C C C) - 3 := by
  classical
  let F : (Fin q → Fin q → Fin q → ℝ) →
      (Fin q → Fin q → Fin q → ℝ) → (Fin q → Fin q → Fin q → ℝ) →
      (Fin q → Fin q → Fin q → ℝ) → ℝ :=
    fun a b c d => windowFunctional (fourTuple a b c d) - 3
  let s : ℝ := 1 - r
  have hts : r + s = 1 := by dsimp [s]; ring
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hmix : (fun x y z => r * A x y z + s * B x y z) = C := by
    funext x y z
    rw [hC]
  have hstep0 : F C C C C = r * F A C C C + s * F B C C C := by
    have h := windowFunctional_update_affine (fourTuple C C C C) 0 r s A B hts
    rw [hmix] at h
    simp_rw [fourTuple_update_zero] at h
    dsimp [F]
    rw [h]
    nlinarith
  have hstep1 : F A C C C = r * F A A C C + s * F A B C C := by
    have h := windowFunctional_update_affine (fourTuple A C C C) 1 r s A B hts
    rw [hmix] at h
    simp_rw [fourTuple_update_one] at h
    dsimp [F]
    rw [h]
    nlinarith
  have hstep2 : F A A C C = r * F A A A C + s * F A A B C := by
    have h := windowFunctional_update_affine (fourTuple A A C C) 2 r s A B hts
    rw [hmix] at h
    simp_rw [fourTuple_update_two] at h
    dsimp [F]
    rw [h]
    nlinarith
  have hstep3 : F A A A C = r * F A A A A + s * F A A A B := by
    have h := windowFunctional_update_affine (fourTuple A A A C) 3 r s A B hts
    rw [hmix] at h
    simp_rw [fourTuple_update_three] at h
    dsimp [F]
    rw [h]
    nlinarith
  have hFnonneg : ∀ x y z w : Fin q → Fin q → Fin q → ℝ,
      IsCoupling x → IsCoupling y → IsCoupling z → IsCoupling w →
      0 ≤ F x y z w := by
    intro x y z w hx hy hz hw
    have h := universal_windowFunctional_ge_three hqodd hq5 (fourTuple x y z w)
      (fun v => by fin_cases v <;> simp [fourTuple, hx, hy, hz, hw])
    dsimp [F]
    linarith
  have hbccc : 0 ≤ F B C C C := hFnonneg B C C C hB hCc hCc hCc
  have habcc : 0 ≤ F A B C C := hFnonneg A B C C hA hB hCc hCc
  have haabc : 0 ≤ F A A B C := hFnonneg A A B C hA hA hB hCc
  have haaab : 0 ≤ F A A A B := hFnonneg A A A B hA hA hA hB
  have h0ge : r * F A C C C ≤ F C C C C := by
    rw [hstep0]
    nlinarith [mul_nonneg hs0 hbccc]
  have h1ge : r * F A A C C ≤ F A C C C := by
    rw [hstep1]
    nlinarith [mul_nonneg hs0 habcc]
  have h2ge : r * F A A A C ≤ F A A C C := by
    rw [hstep2]
    nlinarith [mul_nonneg hs0 haabc]
  have h3ge : r * F A A A A ≤ F A A A C := by
    rw [hstep3]
    nlinarith [mul_nonneg hs0 haaab]
  have q1 : r ^ 2 * F A A C C ≤ F C C C C := by
    calc
      r ^ 2 * F A A C C = r * (r * F A A C C) := by ring
      _ ≤ r * F A C C C := mul_le_mul_of_nonneg_left h1ge hr0
      _ ≤ F C C C C := h0ge
  have q2 : r ^ 3 * F A A A C ≤ F C C C C := by
    calc
      r ^ 3 * F A A A C = r ^ 2 * (r * F A A A C) := by ring
      _ ≤ r ^ 2 * F A A C C :=
        mul_le_mul_of_nonneg_left h2ge (by positivity)
      _ ≤ F C C C C := q1
  have q3 : r ^ 4 * F A A A A ≤ F C C C C := by
    calc
      r ^ 4 * F A A A A = r ^ 3 * (r * F A A A A) := by ring
      _ ≤ r ^ 3 * F A A A C :=
        mul_le_mul_of_nonneg_left h3ge (by positivity)
      _ ≤ F C C C C := q2
  simpa [F] using q3

lemma matching_decomposition_binary
    {C : Fin q → Fin q → Fin q → ℝ}
    {w : (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) → ℝ}
    {r : ℝ} {I : Fin q → Fin q → Fin q → ℝ}
    (hC : IsCoupling C) (hI : IsCoupling I)
    (hw0 : ∀ p, 0 ≤ w p) (hrpos : 0 < r) (hrlt : r < 1)
    (hsum : (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), w p) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
        w p * matchingArray p.1 p.2 x y z) + r * I x y z) :
    ∃ M : Fin q → Fin q → Fin q → ℝ,
      IsCoupling M ∧ ∀ x y z, C x y z = r * I x y z + (1 - r) * M x y z := by
  classical
  let S : Fin q → Fin q → Fin q → ℝ := fun x y z =>
    ∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
      w p * matchingArray p.1 p.2 x y z
  let M : Fin q → Fin q → Fin q → ℝ := fun x y z => S x y z / (1 - r)
  have h1r : 0 < 1 - r := by linarith
  have hS0 : ∀ x y z, 0 ≤ S x y z := by
    intro x y z
    apply Finset.sum_nonneg
    intro p _
    exact mul_nonneg (hw0 p)
      ((isCoupling_iff_isEqualMarginal_one.mp (matchingArray_isCoupling p.1 p.2)).1 x y z)
  have hSrow : ∀ x : Fin q, (∑ y : Fin q, ∑ z : Fin q, S x y z) = 1 - r := by
    intro x
    have hCr := hC.2.1 x
    have hIr := hI.2.1 x
    have hsumC : (∑ y : Fin q, ∑ z : Fin q, C x y z)
        = (∑ y : Fin q, ∑ z : Fin q, S x y z) + r * (∑ y : Fin q, ∑ z : Fin q, I x y z) := by
      calc
        (∑ y : Fin q, ∑ z : Fin q, C x y z)
            = ∑ y : Fin q, ∑ z : Fin q, (S x y z + r * I x y z) := by
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro z _
              exact heq x y z
        _ = (∑ y : Fin q, ∑ z : Fin q, S x y z)
              + r * (∑ y : Fin q, ∑ z : Fin q, I x y z) := by
              simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hCr, hIr] at hsumC
    linarith
  have hScol : ∀ y : Fin q, (∑ x : Fin q, ∑ z : Fin q, S x y z) = 1 - r := by
    intro y
    have hCc := hC.2.2.1 y
    have hIc := hI.2.2.1 y
    have hsumC : (∑ x : Fin q, ∑ z : Fin q, C x y z)
        = (∑ x : Fin q, ∑ z : Fin q, S x y z) + r * (∑ x : Fin q, ∑ z : Fin q, I x y z) := by
      calc
        (∑ x : Fin q, ∑ z : Fin q, C x y z)
            = ∑ x : Fin q, ∑ z : Fin q, (S x y z + r * I x y z) := by
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro z _
              exact heq x y z
        _ = (∑ x : Fin q, ∑ z : Fin q, S x y z)
              + r * (∑ x : Fin q, ∑ z : Fin q, I x y z) := by
              simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hCc, hIc] at hsumC
    linarith
  have hSdepth : ∀ z : Fin q, (∑ x : Fin q, ∑ y : Fin q, S x y z) = 1 - r := by
    intro z
    have hCd := hC.2.2.2 z
    have hId := hI.2.2.2 z
    have hsumC : (∑ x : Fin q, ∑ y : Fin q, C x y z)
        = (∑ x : Fin q, ∑ y : Fin q, S x y z) + r * (∑ x : Fin q, ∑ y : Fin q, I x y z) := by
      calc
        (∑ x : Fin q, ∑ y : Fin q, C x y z)
            = ∑ x : Fin q, ∑ y : Fin q, (S x y z + r * I x y z) := by
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              exact heq x y z
        _ = (∑ x : Fin q, ∑ y : Fin q, S x y z)
              + r * (∑ x : Fin q, ∑ y : Fin q, I x y z) := by
              simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hCd, hId] at hsumC
    linarith
  have hS : IsEqualMarginal S (1 - r) := ⟨hS0, hSrow, hScol, hSdepth⟩
  have hM : IsCoupling M := by
    exact isCoupling_div_of_isEqualMarginal h1r hS
  refine ⟨M, hM, ?_⟩
  intro x y z
  rw [heq x y z]
  dsimp [M, S]
  field_simp [h1r.ne']
  ring

lemma binary_decomposition_window_bounds
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {I M C : Fin q → Fin q → Fin q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hM : IsCoupling M) (hCc : IsCoupling C)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hCmix : C = fun x y z => r * I x y z + (1 - r) * M x y z) :
    r ^ 4 * windowT (fourTuple I I I I) ≤ windowT (fourTuple C C C C)
    ∧ r ^ 4 * (windowFunctional (fourTuple I I I I) - 3)
      ≤ windowFunctional (fourTuple C C C C) - 3 := by
  constructor
  · exact windowT_fourTuple_mix_ge hI hM hCc hr0 hr1 hCmix
  · exact windowFunctional_fourTuple_mix_ge hqodd hq5 hI hM hCc hr0 hr1 hCmix

lemma binary_decomposition_irreducible_bounds
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {I M C : Fin q → Fin q → Fin q → ℝ} {r ρ δT δE : ℝ}
    (hI : IsCoupling I) (hM : IsCoupling M) (hCc : IsCoupling C)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hCmix : C = fun x y z => r * I x y z + (1 - r) * M x y z)
    (hρ0 : 0 < ρ) (hρr : ρ ≤ r)
    (hTC : windowT (fourTuple C C C C) < ρ ^ 4 * δT)
    (hEC : windowFunctional (fourTuple C C C C) - 3 < ρ ^ 4 * δE) :
    windowT (fourTuple I I I I) < δT
    ∧ windowFunctional (fourTuple I I I I) - 3 < δE := by
  have hbounds := binary_decomposition_window_bounds hqodd hq5 hI hM hCc
    hr0 hr1 hCmix
  have hTnonneg : 0 ≤ windowT (fourTuple I I I I) := by
    apply windowT_nonneg
    intro v; fin_cases v <;> simp [fourTuple, hI]
  have hEnonneg : 0 ≤ windowFunctional (fourTuple I I I I) - 3 := by
    have := universal_windowFunctional_ge_three hqodd hq5 (fourTuple I I I I)
      (fun v => by fin_cases v <;> simp [fourTuple, hI])
    linarith
  have hρpowpos : 0 < ρ ^ 4 := pow_pos hρ0 4
  have hrpowle : ρ ^ 4 ≤ r ^ 4 :=
    pow_le_pow_left₀ (le_of_lt hρ0) hρr 4
  have h1 : ρ ^ 4 * windowT (fourTuple I I I I) < ρ ^ 4 * δT := by
    calc
      ρ ^ 4 * windowT (fourTuple I I I I)
          ≤ r ^ 4 * windowT (fourTuple I I I I) :=
            mul_le_mul_of_nonneg_right hrpowle hTnonneg
      _ ≤ windowT (fourTuple C C C C) := hbounds.1
      _ < ρ ^ 4 * δT := hTC
  have h2 : ρ ^ 4 * (windowFunctional (fourTuple I I I I) - 3) < ρ ^ 4 * δE := by
    calc
      ρ ^ 4 * (windowFunctional (fourTuple I I I I) - 3)
          ≤ r ^ 4 * (windowFunctional (fourTuple I I I I) - 3) :=
            mul_le_mul_of_nonneg_right hrpowle hEnonneg
      _ ≤ windowFunctional (fourTuple C C C C) - 3 := hbounds.2
      _ < ρ ^ 4 * δE := hEC
  exact ⟨lt_of_mul_lt_mul_left h1 (le_of_lt hρpowpos),
    lt_of_mul_lt_mul_left h2 (le_of_lt hρpowpos)⟩

set_option maxHeartbeats 2000000 in
lemma common_irreducible_small_conflict
    {q : ℕ} {C : Fin q → Fin q → Fin q → ℝ}
    (hq5 : 5 ≤ q) (hC : IsCoupling C) (hI : Irreducible C)
    (hE : windowFunctional (fourTuple C C C C) - 3
      < 1 / (1000000 * ((q : ℝ) + 1) ^ 10))
    (hT : windowT (fourTuple C C C C)
      < 1 / (1000000 * ((q : ℝ) + 1) ^ 10)) : False := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  let x : ℝ := (q : ℝ) + 1
  let η : ℝ := 1 / (1000000 * x ^ 10)
  have hx6 : 6 ≤ x := by
    have hq1 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
    dsimp [x]; linarith
  have hxpos : 0 < x := by linarith
  have hx4ge1 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ (by linarith)
  have hx2le10 : x ^ 2 ≤ x ^ 10 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx5le10 : x ^ 5 ≤ x ^ 10 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v; fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  have hTnonneg : 0 ≤ windowT L := windowT_nonneg hL
  have hεle : windowL L - 3 ≤ windowFunctional L - 3 := by
    unfold windowFunctional
    linarith
  have hεlt : windowL L - 3 < η := by
    dsimp [η, x]
    exact lt_of_le_of_lt hεle hE
  have hε0 : 0 ≤ windowL L - 3 := by
    have := windowL_ge_three_of_irreducible_zero L hL hI0
    linarith
  have hsmall : windowL L ≤ 3 + 1 / (100 * x ^ 2) := by
    have hden : 0 < 100 * x ^ 2 := by positivity
    have hle : 1 / (1000000 * x ^ 10) ≤ 1 / (100 * x ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hx2le10, pow_pos hxpos 2]
    linarith
  obtain ⟨σ1, σ2, σ3, hHB⟩ :=
    common_irreducible_halfBlock hC hI (by simpa [L, x] using hsmall)
  obtain ⟨a, lam, i, h0, hsum, hla, hi, hXY, hXZ, hYZ⟩ :=
    pulled_marginals_of_halfBlockMarginals hHB
  let δ : ℝ := (2 + 5000 * x ^ 4) * (windowL L - 3)
  let E : ℝ := 100 * x ^ 4 * (windowL L - 3)
    + 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * x ^ 4 * (windowL L - 3)))
  have hδle : δ ≤ 5002 * x ^ 4 * (windowL L - 3) := by
    dsimp [δ]
    have hcoef : 2 + 5000 * x ^ 4 ≤ 5002 * x ^ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoef hε0
  have hEle : E ≤ 30000 * x ^ 5 * (windowL L - 3) := by
    dsimp [E]
    have hqx : (q : ℝ) ≤ x := by dsimp [x]; linarith
    have hY0 : 0 ≤ δ + 200 * x ^ 4 * (windowL L - 3) := by
      have hδ0 : 0 ≤ δ := by
        dsimp [δ]; positivity
      positivity
    have hT1 : δ + 200 * x ^ 4 * (windowL L - 3)
        ≤ 5202 * x ^ 4 * (windowL L - 3) := by
      have := mul_nonneg (show 0 ≤ 200 * x ^ 4 by positivity) hε0
      linarith
    have hE1 : 4 * (q : ℝ) * ((4 / 3) * (δ + 200 * x ^ 4 * (windowL L - 3)))
        ≤ (16 / 3) * x * (5202 * x ^ 4 * (windowL L - 3)) := by
      have hqle : (16 / 3) * (q : ℝ) ≤ (16 / 3) * x := by nlinarith
      calc
        4 * (q : ℝ) * ((4 / 3) * (δ + 200 * x ^ 4 * (windowL L - 3)))
            = (16 / 3) * (q : ℝ)
                * (δ + 200 * x ^ 4 * (windowL L - 3)) := by ring
        _ ≤ (16 / 3) * x
              * (δ + 200 * x ^ 4 * (windowL L - 3)) :=
            mul_le_mul_of_nonneg_right hqle hY0
        _ ≤ (16 / 3) * x * (5202 * x ^ 4 * (windowL L - 3)) :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
    have hx45 : x ^ 4 ≤ x ^ 5 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have h100 : 100 * x ^ 4 * (windowL L - 3)
        ≤ 100 * x ^ 5 * (windowL L - 3) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx45 (by norm_num)) hε0
    have hsecond : (16 / 3) * x * (5202 * x ^ 4 * (windowL L - 3))
        ≤ 27744 * x ^ 5 * (windowL L - 3) := by
      have heq : (16 / 3) * x * (5202 * x ^ 4 * (windowL L - 3))
          = 27744 * x ^ 5 * (windowL L - 3) := by ring
      rw [heq]
    nlinarith [hE1, h100, hsecond]
  have hεltden : (windowL L - 3) * x ^ 10 < 1 / 1000000 := by
    have htmp := (lt_div_iff₀ (by positivity : 0 < (1000000 : ℝ) * x ^ 10)).mp hεlt
    linarith
  have hno : 4 * E + (1 + 2000 * x ^ 4) * (windowL L - 3) < (1 / 2 : ℝ) := by
    have hE4 : 4 * E ≤ 120000 * x ^ 5 * (windowL L - 3) := by linarith [hEle]
    have hC1 : (1 + 2000 * x ^ 4) * (windowL L - 3)
        ≤ 2001 * x ^ 4 * (windowL L - 3) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) + 2000 * x ^ 4 ≤ 2001 * x ^ 4 by
        nlinarith [hx4ge1]) hε0
      simpa [add_mul] using this
    have hxpow : x ^ 5 * (windowL L - 3) ≤ x ^ 10 * (windowL L - 3) := by
      exact mul_le_mul_of_nonneg_right hx5le10 hε0
    nlinarith [hE4, hC1, hxpow, hεltden, pow_pos hxpos 4]
  have hTbound : windowT L < (1 : ℝ) - 3 * E := by
    have hE4 : 4 * E ≤ 120000 * x ^ 5 * (windowL L - 3) := by linarith [hEle]
    have hEpos : 0 ≤ E := by
      have hδ0 : 0 ≤ δ := by
        dsimp [δ]; positivity
      dsimp [E]; positivity
    have hEsmall : E < 1 / 4 := by
      have hxpow : x ^ 5 * (windowL L - 3) ≤ x ^ 10 * (windowL L - 3) := by
        exact mul_le_mul_of_nonneg_right hx5le10 hε0
      nlinarith [hE4, hxpow, hεltden]
    have hηsmall : η < 1 / 4 := by
      have hle : η ≤ 1 / (100 * x ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hx2le10, pow_pos hxpos 2]
      have hx1 : 1 ≤ x ^ 2 := by nlinarith [hx6]
      have hden2 : (0 : ℝ) < 100 := by norm_num
      have hle2 : 1 / (100 * x ^ 2) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) hden2]
        nlinarith [hx1]
      linarith
    have hT' : windowT L < η := by simpa [L, η, x] using hT
    linarith
  have hno' : 4 * E + (1 + 2000 * ((q : ℝ) + 1) ^ 4)
      * (windowL (fourTuple C C C C) - 3) < (1 / 2 : ℝ) := by
    simpa [x, L] using hno
  have hai : a ≠ i := by
    intro h
    have hi_a : 1 - (4 / 3) * (δ + 200 * x ^ 4 * (windowL L - 3))
        ≤ lam a := by simpa [h] using hi
    have hx4le10 : x ^ 4 ≤ x ^ 10 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have he4 : (windowL L - 3) * x ^ 4 < 1 / 1000000 := by
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx4le10 hε0) hεltden
    have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
    have hsumsmall : δ + 200 * x ^ 4 * (windowL L - 3) < 3 / 4 := by
      have hd : δ ≤ 5002 * x ^ 4 * (windowL L - 3) := hδle
      have h200 : 0 ≤ 200 * x ^ 4 * (windowL L - 3) := by positivity
      nlinarith
    have hpos : 0 < 1 - (4 / 3) * (δ + 200 * x ^ 4 * (windowL L - 3)) := by
      nlinarith
    linarith [hi_a, hla, hpos]
  have hEtype : matrixL1 (margXY C) (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E := by
    simpa [E, δ, x, L] using hXY
  have hTtype : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E := by
    simpa [E, δ, x, L] using hXZ
  have hTtype2 : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E := by
    simpa [E, δ, x, L] using hYZ
  exact common_irreducible_halfBlock_conflict hC hI (by simpa [L, x] using hsmall)
    hai hEtype hTtype hTtype2 hno' (by simpa [L] using hTbound)

lemma matching_decomposition_bounded_weight_conflict
    {q : ℕ} {C : Fin q → Fin q → Fin q → ℝ}
    {w : (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) → ℝ}
    {r : ℝ} {I : Fin q → Fin q → Fin q → ℝ}
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    (hC : IsCoupling C)
    (hw0 : ∀ p, 0 ≤ w p) (hr0 : 0 ≤ r)
    (hsum : (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), w p) + r = 1)
    (hI : 0 < r → IsCoupling I ∧ Irreducible I)
    (heq : ∀ x y z, C x y z =
      (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
        w p * matchingArray p.1 p.2 x y z) + r * I x y z)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ ≤ r)
    (hTC : windowT (fourTuple C C C C)
      < ρ ^ 4 / (1000000 * ((q : ℝ) + 1) ^ 10))
    (hEC : windowFunctional (fourTuple C C C C) - 3
      < ρ ^ 4 / (1000000 * ((q : ℝ) + 1) ^ 10)) : False := by
  classical
  have hrpos : 0 < r := lt_of_lt_of_le hρ0 hρr
  obtain ⟨hIc, hIi⟩ := hI hrpos
  have hrle1 : r ≤ 1 := by
    have hwsum0 : 0 ≤ ∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), w p :=
      Finset.sum_nonneg (fun p _ => hw0 p)
    linarith
  by_cases hr1 : r = 1
  · subst r
    have hwsum : (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), w p) = 0 := by
      linarith
    have hwz : ∀ p, w p = 0 := by
      intro p
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hw0 q)).mp hwsum p (Finset.mem_univ p)
    have hCeqI : C = I := by
      funext x y z
      have h := heq x y z
      have hsum0 : (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
          w p * matchingArray p.1 p.2 x y z) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        simp [hwz p]
      rw [hsum0, zero_add, one_mul] at h
      exact h
    subst C
    have hTsmall : windowT (fourTuple I I I I)
        < 1 / (1000000 * ((q : ℝ) + 1) ^ 10) := by
      have hρ4le1 : ρ ^ 4 ≤ 1 := by
        apply pow_le_one₀ (le_of_lt hρ0)
        linarith
      have hpos : 0 < 1 / (1000000 * ((q : ℝ) + 1) ^ 10) := by positivity
      have hρdiv : ρ ^ 4 / (1000000 * ((q : ℝ) + 1) ^ 10)
          ≤ 1 / (1000000 * ((q : ℝ) + 1) ^ 10) := by
        apply div_le_div_of_nonneg_right hρ4le1 (by positivity)
      linarith
    have hEsmall : windowFunctional (fourTuple I I I I) - 3
        < 1 / (1000000 * ((q : ℝ) + 1) ^ 10) := by
      have hρ4le1 : ρ ^ 4 ≤ 1 := by
        apply pow_le_one₀ (le_of_lt hρ0)
        linarith
      have hpos : 0 < 1 / (1000000 * ((q : ℝ) + 1) ^ 10) := by positivity
      have hρdiv : ρ ^ 4 / (1000000 * ((q : ℝ) + 1) ^ 10)
          ≤ 1 / (1000000 * ((q : ℝ) + 1) ^ 10) := by
        apply div_le_div_of_nonneg_right hρ4le1 (by positivity)
      linarith
    exact common_irreducible_small_conflict hq5 hIc hIi hEsmall hTsmall
  · have hrlt : r < 1 := lt_of_le_of_ne hrle1 hr1
    obtain ⟨M, hM, hCmixv⟩ :=
      matching_decomposition_binary hC hIc hw0 hrpos hrlt hsum heq
    have hCmix : C = fun x y z => r * I x y z + (1 - r) * M x y z := by
      funext x y z
      exact hCmixv x y z
    have hTC' : windowT (fourTuple C C C C)
        < ρ ^ 4 * (1 / (1000000 * ((q : ℝ) + 1) ^ 10)) := by
      simpa [div_eq_mul_inv] using hTC
    have hEC' : windowFunctional (fourTuple C C C C) - 3
        < ρ ^ 4 * (1 / (1000000 * ((q : ℝ) + 1) ^ 10)) := by
      simpa [div_eq_mul_inv] using hEC
    have hb := binary_decomposition_irreducible_bounds hqodd hq5 hIc hM hC
      hr0 hrle1 hCmix hρ0 hρr hTC' hEC'
    exact common_irreducible_small_conflict hq5 hIc hIi hb.2 hb.1

lemma matching_decomposition_irreducible_weight_lt
    {q : ℕ} {C : Fin q → Fin q → Fin q → ℝ}
    {w : (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) → ℝ}
    {r : ℝ} {I : Fin q → Fin q → Fin q → ℝ}
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    (hC : IsCoupling C)
    (hw0 : ∀ p, 0 ≤ w p) (hr0 : 0 ≤ r)
    (hsum : (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), w p) + r = 1)
    (hI : 0 < r → IsCoupling I ∧ Irreducible I)
    (heq : ∀ x y z, C x y z =
      (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
        w p * matchingArray p.1 p.2 x y z) + r * I x y z)
    {ρ : ℝ} (hρ0 : 0 < ρ)
    (hTC : windowT (fourTuple C C C C)
      < ρ ^ 4 / (1000000 * ((q : ℝ) + 1) ^ 10))
    (hEC : windowFunctional (fourTuple C C C C) - 3
      < ρ ^ 4 / (1000000 * ((q : ℝ) + 1) ^ 10)) :
    r < ρ := by
  classical
  by_contra h
  push_neg at h
  exact matching_decomposition_bounded_weight_conflict hqodd hq5 hC hw0 hr0
    hsum hI heq hρ0 h hTC hEC

lemma irreducible_weight_tends_zero_of_strong_rate
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n)) (hq5 : ∀ n, 5 ≤ qseq n)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hCseq : ∀ n, IsCoupling (Cseq n))
    (wseq : (n : ℕ) →
      (Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n))) → ℝ)
    (rseq : ℕ → ℝ)
    (Iseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hw0 : ∀ n p, 0 ≤ wseq n p) (hr0 : ∀ n, 0 ≤ rseq n)
    (hsum : ∀ n, (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
      wseq n p) + rseq n = 1)
    (hI : ∀ n, 0 < rseq n → IsCoupling (Iseq n) ∧ Irreducible (Iseq n))
    (heq : ∀ n x y z, Cseq n x y z =
      (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p * matchingArray p.1 p.2 x y z) + rseq n * Iseq n x y z)
    (hT : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N,
      windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
        < ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10))
    (hE : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N,
      windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3
        < ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10)) :
    ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N, rseq n < ρ := by
  classical
  intro ρ hρ0
  obtain ⟨NT, hNT⟩ := hT ρ hρ0
  obtain ⟨NE, hNE⟩ := hE ρ hρ0
  refine ⟨max NT NE, ?_⟩
  intro n hn
  have hnT : NT ≤ n := le_of_max_le_left hn
  have hnE : NE ≤ n := le_of_max_le_right hn
  exact matching_decomposition_irreducible_weight_lt (hqodd n) (hq5 n)
    (hCseq n) (hw0 n) (hr0 n) (hsum n) (hI n) (heq n) hρ0
    (hNT n hnT) (hNE n hnE)

def GoodOutcome (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) : Prop :=
  windowT L = 0 ∧ windowL L = 3

lemma goodOutcome_iff_functional (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    GoodOutcome L ↔ windowT L = 0 ∧ windowFunctional L = 3 := by
  constructor
  · rintro ⟨hT, hL⟩
    refine ⟨hT, ?_⟩
    unfold windowFunctional
    rw [hL, hT]
    norm_num
  · rintro ⟨hT, hF⟩
    refine ⟨hT, ?_⟩
    unfold windowFunctional at hF
    rw [hT] at hF
    linarith

lemma exists_nat_eq_windowT_fourTuple_matching
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    ∃ K : ℕ, windowT (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3)) = (K : ℝ) := by
  refine ⟨fixedCount (p2.symm * p1 * p0.symm)
      + fixedCount (p3.symm * r1 * r0.symm)
      + fixedCount (r3.symm * r2 * (p0 * r0.symm))
      + fixedCount ((p3 * r3.symm) * (r2 * p2.symm) * (p1 * r1.symm)), ?_⟩
  rw [windowT_fourTuple_matching]
  push_cast
  ring

lemma one_le_windowT_fourTuple_matching_of_pos
    {p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)}
    (hpos : 0 < windowT (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3))) :
    1 ≤ windowT (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3)) := by
  rcases exists_nat_eq_windowT_fourTuple_matching p0 r0 p1 r1 p2 r2 p3 r3 with
    ⟨K, hK⟩
  rw [hK] at hpos ⊢
  have hKpos : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro hk
    rw [hk] at hpos
    norm_num at hpos
  exact_mod_cast (by omega : 1 ≤ K)

lemma exists_nat_eq_windowL_fourTuple_matching
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    ∃ K : ℕ, windowL (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3)) = (K : ℝ) := by
  rw [windowL_fourTuple_matching]
  have hcm : ∀ π : Equiv.Perm (Fin q),
      (q : ℝ) - (fixedCount π : ℝ) = (movedCount π : ℝ) := by
    intro π
    have h := congrArg (fun n : ℕ => (n : ℝ)) (fixedCount_add_movedCount π)
    push_cast at h
    linarith
  refine ⟨movedCount (r3.symm * (r2 * p2.symm) * p1 * r0.symm)
      + movedCount (r2.symm * (r3 * p3.symm) * r1 * p0.symm)
      + movedCount (p3.symm * (r1 * p1.symm) * p2 * (p0 * r0.symm)), ?_⟩
  rw [hcm, hcm, hcm]
  push_cast
  ring

lemma exists_nat_eq_windowFunctional_fourTuple_matching
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    ∃ K : ℕ, windowFunctional (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3)) = (K : ℝ) := by
  classical
  rcases exists_nat_eq_windowL_fourTuple_matching p0 r0 p1 r1 p2 r2 p3 r3 with
    ⟨KL, hKL⟩
  rcases exists_nat_eq_windowT_fourTuple_matching p0 r0 p1 r1 p2 r2 p3 r3 with
    ⟨KT, hKT⟩
  refine ⟨KL + 3 * KT, ?_⟩
  unfold windowFunctional
  rw [hKL, hKT]
  push_cast
  ring

lemma one_le_windowFunctional_sub_three_of_pos_matching
    {p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)}
    (hpos : 3 < windowFunctional (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3))) :
    1 ≤ windowFunctional (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3)) - 3 := by
  rcases exists_nat_eq_windowFunctional_fourTuple_matching p0 r0 p1 r1 p2 r2 p3 r3 with
    ⟨K, hK⟩
  rw [hK] at hpos ⊢
  have hK3 : 3 < K := by exact_mod_cast hpos
  have hK4 : 4 ≤ K := by omega
  have : (4 : ℝ) ≤ K := by exact_mod_cast hK4
  linarith

lemma windowT_update_weighted_sum_finset
    {ι : Type*} (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4)
    (s : Finset ι) (w : ι → ℝ) (A : ι → Fin q → Fin q → Fin q → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hws : (∑ i ∈ s, w i) = 1) :
    windowT (Function.update L v (fun x y z => ∑ i ∈ s, w i * A i x y z))
      = ∑ i ∈ s, w i * windowT (Function.update L v (A i)) := by
  classical
  revert L v w A
  refine Finset.strongInductionOn s ?_
  intro s ih L v w A hw0 hws
  by_cases hs : s = ∅
  · subst s
    simp at hws
  · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    rcases hne with ⟨a, ha⟩
    let t : ℝ := w a
    let S : ℝ := ∑ i ∈ s.erase a, w i
    have hts : t + S = 1 := by
      dsimp [t, S]
      rw [← Finset.add_sum_erase s w ha] at hws
      exact hws
    have hS0 : 0 ≤ S := by
      dsimp [S]
      exact Finset.sum_nonneg (fun i hi => hw0 i (Finset.mem_of_mem_erase hi))
    by_cases hS : S = 0
    · have hwzero : ∀ i ∈ s.erase a, w i = 0 := by
        have hnon : ∀ i ∈ s.erase a, 0 ≤ w i :=
          fun i hi => hw0 i (Finset.mem_of_mem_erase hi)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hS
      have ht1 : t = 1 := by linarith
      have hwa1 : w a = 1 := by simpa [t] using ht1
      have hsumA : (fun x y z => ∑ i ∈ s, w i * A i x y z) = A a := by
        funext x y z
        rw [← Finset.add_sum_erase s (fun i => w i * A i x y z) ha]
        have hrest0 : (∑ i ∈ s.erase a, w i * A i x y z) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hwzero i hi]
          ring
        rw [hrest0, add_zero, hwa1]
        ring
      rw [hsumA]
      have hsingle : (∑ i ∈ s, w i * windowT (Function.update L v (A i)))
          = windowT (Function.update L v (A a)) := by
        rw [← Finset.add_sum_erase s (fun i => w i * windowT (Function.update L v (A i))) ha]
        have hrest0 : (∑ i ∈ s.erase a, w i * windowT (Function.update L v (A i))) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hwzero i hi]
          ring
        rw [hrest0, add_zero, hwa1]
        ring
      rw [hsingle]
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
      let w' : ι → ℝ := fun i => w i / S
      let B : Fin q → Fin q → Fin q → ℝ :=
        fun x y z => ∑ i ∈ s.erase a, w' i * A i x y z
      have hw'0 : ∀ i ∈ s.erase a, 0 ≤ w' i := by
        intro i hi
        dsimp [w']
        exact div_nonneg (hw0 i (Finset.mem_of_mem_erase hi)) hSpos.le
      have hw's : (∑ i ∈ s.erase a, w' i) = 1 := by
        dsimp [w']
        rw [← Finset.sum_div]
        change S / S = 1
        field_simp [hSpos.ne']
      have hmix : (fun x y z => ∑ i ∈ s, w i * A i x y z)
          = fun x y z => t * A a x y z + S * B x y z := by
        funext x y z
        dsimp [B]
        have hrest : S * (∑ i ∈ s.erase a, w' i * A i x y z)
            = ∑ i ∈ s.erase a, w i * A i x y z := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [w']
          field_simp [hSpos.ne']
        rw [hrest, ← Finset.add_sum_erase s (fun i => w i * A i x y z) ha]
      have haff := windowT_update_affine L v t S (A a) B hts
      have hsub : s.erase a ⊂ s := Finset.erase_ssubset ha
      have hih := ih (s.erase a) hsub L v w' A hw'0 hw's
      have hBone : windowT (Function.update L v B)
          = ∑ i ∈ s.erase a, w' i * windowT (Function.update L v (A i)) := by
        simpa [B] using hih
      have htarget : (∑ i ∈ s, w i * windowT (Function.update L v (A i)))
          = t * windowT (Function.update L v (A a))
            + S * (∑ i ∈ s.erase a, w' i * windowT (Function.update L v (A i))) := by
        rw [← Finset.add_sum_erase s (fun i => w i * windowT (Function.update L v (A i))) ha]
        rw [Finset.mul_sum]
        apply congrArg₂ (· + ·) (by dsimp [t])
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [w']
        field_simp [hSpos.ne']
      rw [show windowT (Function.update L v (fun x y z => ∑ i ∈ s, w i * A i x y z))
          = windowT (Function.update L v (fun x y z => t * A a x y z + S * B x y z)) by
            rw [hmix]]
      rw [haff, hBone, htarget]

lemma windowFunctional_update_weighted_sum_finset
    {ι : Type*} (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4)
    (s : Finset ι) (w : ι → ℝ) (A : ι → Fin q → Fin q → Fin q → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hws : (∑ i ∈ s, w i) = 1) :
    windowFunctional (Function.update L v (fun x y z => ∑ i ∈ s, w i * A i x y z))
      = ∑ i ∈ s, w i * windowFunctional (Function.update L v (A i)) := by
  classical
  revert L v w A
  refine Finset.strongInductionOn s ?_
  intro s ih L v w A hw0 hws
  by_cases hs : s = ∅
  · subst s
    simp at hws
  · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    rcases hne with ⟨a, ha⟩
    let t : ℝ := w a
    let S : ℝ := ∑ i ∈ s.erase a, w i
    have hts : t + S = 1 := by
      dsimp [t, S]
      rw [← Finset.add_sum_erase s w ha] at hws
      exact hws
    have hS0 : 0 ≤ S := by
      dsimp [S]
      exact Finset.sum_nonneg (fun i hi => hw0 i (Finset.mem_of_mem_erase hi))
    by_cases hS : S = 0
    · have hwzero : ∀ i ∈ s.erase a, w i = 0 := by
        have hnon : ∀ i ∈ s.erase a, 0 ≤ w i :=
          fun i hi => hw0 i (Finset.mem_of_mem_erase hi)
        exact (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hS
      have ht1 : t = 1 := by linarith
      have hwa1 : w a = 1 := by simpa [t] using ht1
      have hsumA : (fun x y z => ∑ i ∈ s, w i * A i x y z) = A a := by
        funext x y z
        rw [← Finset.add_sum_erase s (fun i => w i * A i x y z) ha]
        have hrest0 : (∑ i ∈ s.erase a, w i * A i x y z) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hwzero i hi]
          ring
        rw [hrest0, add_zero, hwa1]
        ring
      rw [hsumA]
      have hsingle : (∑ i ∈ s, w i * windowFunctional (Function.update L v (A i)))
          = windowFunctional (Function.update L v (A a)) := by
        rw [← Finset.add_sum_erase s (fun i => w i * windowFunctional (Function.update L v (A i))) ha]
        have hrest0 : (∑ i ∈ s.erase a, w i * windowFunctional (Function.update L v (A i))) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hwzero i hi]
          ring
        rw [hrest0, add_zero, hwa1]
        ring
      rw [hsingle]
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
      let w' : ι → ℝ := fun i => w i / S
      let B : Fin q → Fin q → Fin q → ℝ :=
        fun x y z => ∑ i ∈ s.erase a, w' i * A i x y z
      have hw'0 : ∀ i ∈ s.erase a, 0 ≤ w' i := by
        intro i hi
        dsimp [w']
        exact div_nonneg (hw0 i (Finset.mem_of_mem_erase hi)) hSpos.le
      have hw's : (∑ i ∈ s.erase a, w' i) = 1 := by
        dsimp [w']
        rw [← Finset.sum_div]
        change S / S = 1
        field_simp [hSpos.ne']
      have hmix : (fun x y z => ∑ i ∈ s, w i * A i x y z)
          = fun x y z => t * A a x y z + S * B x y z := by
        funext x y z
        dsimp [B]
        have hrest : S * (∑ i ∈ s.erase a, w' i * A i x y z)
            = ∑ i ∈ s.erase a, w i * A i x y z := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [w']
          field_simp [hSpos.ne']
        rw [hrest, ← Finset.add_sum_erase s (fun i => w i * A i x y z) ha]
      have haff := windowFunctional_update_affine L v t S (A a) B hts
      have hsub : s.erase a ⊂ s := Finset.erase_ssubset ha
      have hih := ih (s.erase a) hsub L v w' A hw'0 hw's
      have hBone : windowFunctional (Function.update L v B)
          = ∑ i ∈ s.erase a, w' i * windowFunctional (Function.update L v (A i)) := by
        simpa [B] using hih
      have htarget : (∑ i ∈ s, w i * windowFunctional (Function.update L v (A i)))
          = t * windowFunctional (Function.update L v (A a))
            + S * (∑ i ∈ s.erase a, w' i * windowFunctional (Function.update L v (A i))) := by
        rw [← Finset.add_sum_erase s (fun i => w i * windowFunctional (Function.update L v (A i))) ha]
        rw [Finset.mul_sum]
        apply congrArg₂ (· + ·) (by dsimp [t])
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [w']
        field_simp [hSpos.ne']
      rw [show windowFunctional (Function.update L v (fun x y z => ∑ i ∈ s, w i * A i x y z))
          = windowFunctional (Function.update L v (fun x y z => t * A a x y z + S * B x y z)) by
            rw [hmix]]
      rw [haff, hBone, htarget]

lemma windowT_fourTuple_weighted_sum {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hwsum : (∑ i : ι, w i) = 1)
    (A : ι → Fin q → Fin q → Fin q → ℝ) :
    let M := fun x y z => ∑ i : ι, w i * A i x y z
    windowT (fourTuple M M M M)
      = ∑ i0 : ι, ∑ i1 : ι, ∑ i2 : ι, ∑ i3 : ι,
          w i0 * w i1 * w i2 * w i3
            * windowT (fourTuple (A i0) (A i1) (A i2) (A i3)) := by
  classical
  intro M
  have hws : (∑ i ∈ (Finset.univ : Finset ι), w i) = 1 := by simpa using hwsum
  have h0 : windowT (fourTuple M M M M)
      = ∑ i0 : ι, w i0 * windowT (fourTuple (A i0) M M M) := by
    have h := windowT_update_weighted_sum_finset (L := fourTuple M M M M) (v := 0)
      (s := Finset.univ) (w := w) (A := A) (fun i _ => hw0 i) hws
    simpa [M, fourTuple_update_zero] using h
  have h1 : ∀ i0 : ι, windowT (fourTuple (A i0) M M M)
      = ∑ i1 : ι, w i1 * windowT (fourTuple (A i0) (A i1) M M) := by
    intro i0
    have h := windowT_update_weighted_sum_finset
      (L := fourTuple (A i0) M M M) (v := 1)
      (s := Finset.univ) (w := w) (A := A) (fun i _ => hw0 i) hws
    simpa [M, fourTuple_update_one] using h
  have h2 : ∀ i0 i1 : ι, windowT (fourTuple (A i0) (A i1) M M)
      = ∑ i2 : ι, w i2 * windowT (fourTuple (A i0) (A i1) (A i2) M) := by
    intro i0 i1
    have h := windowT_update_weighted_sum_finset
      (L := fourTuple (A i0) (A i1) M M) (v := 2)
      (s := Finset.univ) (w := w) (A := A) (fun i _ => hw0 i) hws
    simpa [M, fourTuple_update_two] using h
  have h3 : ∀ i0 i1 i2 : ι, windowT (fourTuple (A i0) (A i1) (A i2) M)
      = ∑ i3 : ι, w i3 * windowT (fourTuple (A i0) (A i1) (A i2) (A i3)) := by
    intro i0 i1 i2
    have h := windowT_update_weighted_sum_finset
      (L := fourTuple (A i0) (A i1) (A i2) M) (v := 3)
      (s := Finset.univ) (w := w) (A := A) (fun i _ => hw0 i) hws
    simpa [M, fourTuple_update_three] using h
  rw [h0]
  simp_rw [h1, h2, h3]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i0 _
  apply Finset.sum_congr rfl
  intro i1 _
  apply Finset.sum_congr rfl
  intro i2 _
  apply Finset.sum_congr rfl
  intro i3 _
  ring
lemma windowFunctional_fourTuple_weighted_sum {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hwsum : (∑ i : ι, w i) = 1)
    (A : ι → Fin q → Fin q → Fin q → ℝ) :
    let M := fun x y z => ∑ i : ι, w i * A i x y z
    windowFunctional (fourTuple M M M M)
      = ∑ i0 : ι, ∑ i1 : ι, ∑ i2 : ι, ∑ i3 : ι,
          w i0 * w i1 * w i2 * w i3
            * windowFunctional (fourTuple (A i0) (A i1) (A i2) (A i3)) := by
  classical
  intro M
  have hws : (∑ i ∈ (Finset.univ : Finset ι), w i) = 1 := by simpa using hwsum
  have h0 : windowFunctional (fourTuple M M M M)
      = ∑ i0 : ι, w i0 * windowFunctional (fourTuple (A i0) M M M) := by
    have h := windowFunctional_update_weighted_sum_finset (L := fourTuple M M M M) (v := 0)
      (s := Finset.univ) (w := w) (A := A) (fun i _ => hw0 i) hws
    simpa [M, fourTuple_update_zero] using h
  have h1 : ∀ i0 : ι, windowFunctional (fourTuple (A i0) M M M)
      = ∑ i1 : ι, w i1 * windowFunctional (fourTuple (A i0) (A i1) M M) := by
    intro i0
    have h := windowFunctional_update_weighted_sum_finset
      (L := fourTuple (A i0) M M M) (v := 1)
      (s := Finset.univ) (w := w) (A := A) (fun i _ => hw0 i) hws
    simpa [M, fourTuple_update_one] using h
  have h2 : ∀ i0 i1 : ι, windowFunctional (fourTuple (A i0) (A i1) M M)
      = ∑ i2 : ι, w i2 * windowFunctional (fourTuple (A i0) (A i1) (A i2) M) := by
    intro i0 i1
    have h := windowFunctional_update_weighted_sum_finset
      (L := fourTuple (A i0) (A i1) M M) (v := 2)
      (s := Finset.univ) (w := w) (A := A) (fun i _ => hw0 i) hws
    simpa [M, fourTuple_update_two] using h
  have h3 : ∀ i0 i1 i2 : ι, windowFunctional (fourTuple (A i0) (A i1) (A i2) M)
      = ∑ i3 : ι, w i3 * windowFunctional (fourTuple (A i0) (A i1) (A i2) (A i3)) := by
    intro i0 i1 i2
    have h := windowFunctional_update_weighted_sum_finset
      (L := fourTuple (A i0) (A i1) (A i2) M) (v := 3)
      (s := Finset.univ) (w := w) (A := A) (fun i _ => hw0 i) hws
    simpa [M, fourTuple_update_three] using h
  rw [h0]
  simp_rw [h1, h2, h3]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i0 _
  apply Finset.sum_congr rfl
  intro i1 _
  apply Finset.sum_congr rfl
  intro i2 _
  apply Finset.sum_congr rfl
  intro i3 _
  ring

abbrev MatchingIndex (q : ℕ) := Equiv.Perm (Fin q) × Equiv.Perm (Fin q)

def GoodMatchingTuple (p0 p1 p2 p3 : MatchingIndex q) : Prop :=
  GoodOutcome (fourTuple (matchingArray p0.1 p0.2)
    (matchingArray p1.1 p1.2) (matchingArray p2.1 p2.2)
    (matchingArray p3.1 p3.2))

noncomputable def goodMatchingWeight (w : MatchingIndex q → ℝ) : ℝ := by
  classical
  exact ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
    ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
      if GoodMatchingTuple p0 p1 p2 p3 then
        w p0 * w p1 * w p2 * w p3 else 0

set_option maxHeartbeats 10000000 in
lemma matching_good_weight_ge_one_sub_two_mul
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    (w : MatchingIndex q → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hwsum : (∑ i : MatchingIndex q, w i) = 1) {δ : ℝ}
    (hT : windowT (fourTuple
      (fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)
      (fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)
      (fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)
      (fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)) < δ)
    (hE : windowFunctional (fourTuple
      (fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)
      (fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)
      (fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)
      (fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)) - 3 < δ) :
    1 - 2 * δ < goodMatchingWeight w := by
  classical
  let M : Fin q → Fin q → Fin q → ℝ :=
    fun x y z => ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z
  let μ : MatchingIndex q → MatchingIndex q → MatchingIndex q → MatchingIndex q → ℝ :=
    fun p0 p1 p2 p3 => w p0 * w p1 * w p2 * w p3
  let Tt : MatchingIndex q → MatchingIndex q → MatchingIndex q → MatchingIndex q → ℝ :=
    fun p0 p1 p2 p3 => windowT (fourTuple (matchingArray p0.1 p0.2)
      (matchingArray p1.1 p1.2) (matchingArray p2.1 p2.2) (matchingArray p3.1 p3.2))
  let Ee : MatchingIndex q → MatchingIndex q → MatchingIndex q → MatchingIndex q → ℝ :=
    fun p0 p1 p2 p3 => windowFunctional (fourTuple (matchingArray p0.1 p0.2)
      (matchingArray p1.1 p1.2) (matchingArray p2.1 p2.2) (matchingArray p3.1 p3.2)) - 3
  let Sg : ℝ := ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        if GoodMatchingTuple p0 p1 p2 p3 then μ p0 p1 p2 p3 else 0
  let Sb : ℝ := ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        if ¬ GoodMatchingTuple p0 p1 p2 p3 then μ p0 p1 p2 p3 else 0
  have hμsum : (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        μ p0 p1 p2 p3) = 1 := by
    have h3 : ∀ p0 p1 p2 : MatchingIndex q,
        (∑ p3 : MatchingIndex q, w p0 * w p1 * w p2 * w p3)
          = w p0 * w p1 * w p2 := by
      intro p0 p1 p2
      rw [← Finset.mul_sum]
      simp [hwsum]
    have h2 : ∀ p0 p1 : MatchingIndex q,
        (∑ p2 : MatchingIndex q, w p0 * w p1 * w p2)
          = w p0 * w p1 := by
      intro p0 p1
      rw [← Finset.mul_sum]
      simp [hwsum]
    have h1 : ∀ p0 : MatchingIndex q,
        (∑ p1 : MatchingIndex q, w p0 * w p1) = w p0 := by
      intro p0
      rw [← Finset.mul_sum]
      simp [hwsum]
    calc
      (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          μ p0 p1 p2 p3)
          = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
            ∑ p2 : MatchingIndex q, w p0 * w p1 * w p2 := by
              simp_rw [μ, h3]
      _ = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
            w p0 * w p1 := by simp_rw [h2]
      _ = ∑ p0 : MatchingIndex q, w p0 := by simp_rw [h1]
      _ = 1 := hwsum
  have hTsum : (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        μ p0 p1 p2 p3 * Tt p0 p1 p2 p3) = windowT (fourTuple M M M M) := by
    simpa [M, μ, Tt] using (windowT_fourTuple_weighted_sum
      (w := w) (hw0 := hw0) (hwsum := hwsum)
      (A := fun i : MatchingIndex q => matchingArray i.1 i.2)).symm
  have hEsum : (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        μ p0 p1 p2 p3 * Ee p0 p1 p2 p3)
        = windowFunctional (fourTuple M M M M) - 3 := by
    have hW : (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          μ p0 p1 p2 p3 * windowFunctional (fourTuple (matchingArray p0.1 p0.2)
            (matchingArray p1.1 p1.2) (matchingArray p2.1 p2.2)
            (matchingArray p3.1 p3.2))) = windowFunctional (fourTuple M M M M) := by
      simpa [M, μ] using (windowFunctional_fourTuple_weighted_sum
        (w := w) (hw0 := hw0) (hwsum := hwsum)
        (A := fun i : MatchingIndex q => matchingArray i.1 i.2)).symm
    have hsub : (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          μ p0 p1 p2 p3 * Ee p0 p1 p2 p3)
        = (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
          ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
            μ p0 p1 p2 p3 * windowFunctional (fourTuple (matchingArray p0.1 p0.2)
              (matchingArray p1.1 p1.2) (matchingArray p2.1 p2.2)
              (matchingArray p3.1 p3.2)))
          - 3 * (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
            ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
              μ p0 p1 p2 p3) := by
      simp_rw [Ee, mul_sub]
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      rw [hμsum]
      simp_rw [← Finset.sum_mul]
      rw [hμsum]
      ring
    rw [hsub, hW, hμsum]
    ring
  have hpoint : ∀ p0 p1 p2 p3,
      (if ¬ GoodMatchingTuple p0 p1 p2 p3 then μ p0 p1 p2 p3 else 0)
        ≤ μ p0 p1 p2 p3 * Tt p0 p1 p2 p3
          + μ p0 p1 p2 p3 * Ee p0 p1 p2 p3 := by
    intro p0 p1 p2 p3
    let F := fourTuple (matchingArray p0.1 p0.2)
      (matchingArray p1.1 p1.2) (matchingArray p2.1 p2.2)
      (matchingArray p3.1 p3.2)
    have hcouple : ∀ v : Fin 4, IsCoupling (F v) := by
      intro v; fin_cases v <;> simp [F, fourTuple,
        matchingArray_isCoupling p0.1 p0.2,
        matchingArray_isCoupling p1.1 p1.2,
        matchingArray_isCoupling p2.1 p2.2,
        matchingArray_isCoupling p3.1 p3.2]
    have hT0 : 0 ≤ Tt p0 p1 p2 p3 := by
      dsimp [Tt, F] at hcouple ⊢
      exact windowT_nonneg hcouple
    have hW3 : 3 ≤ windowFunctional F :=
      windowFunctional_fourTuple_matching_ge_three hqodd hq5
        p0.1 p0.2 p1.1 p1.2 p2.1 p2.2 p3.1 p3.2
    have hμ0 : 0 ≤ μ p0 p1 p2 p3 := by
      dsimp [μ]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hw0 p0) (hw0 p1)) (hw0 p2)) (hw0 p3)
    have hEe0 : 0 ≤ Ee p0 p1 p2 p3 := by
      dsimp [Ee]
      linarith [hW3]
    by_cases hG : GoodMatchingTuple p0 p1 p2 p3
    · simp [hG]
      exact add_nonneg (mul_nonneg hμ0 hT0) (mul_nonneg hμ0 hEe0)
    · have hnot : ¬ GoodOutcome F := by simpa [GoodMatchingTuple, F] using hG
      have hgoodiff := goodOutcome_iff_functional F
      have hsum1 : 1 ≤ Tt p0 p1 p2 p3 + Ee p0 p1 p2 p3 := by
        by_cases hTz : Tt p0 p1 p2 p3 = 0
        · have hWne : windowFunctional F ≠ 3 := by
            intro hW
            apply hnot
            rw [hgoodiff]
            exact ⟨by simpa [Tt, F] using hTz, hW⟩
          have hWpos : 3 < windowFunctional F :=
            lt_of_le_of_ne hW3 (Ne.symm hWne)
          have hgap := one_le_windowFunctional_sub_three_of_pos_matching hWpos
          have : Ee p0 p1 p2 p3 = windowFunctional F - 3 := rfl
          linarith
        · have hTpos : 0 < Tt p0 p1 p2 p3 :=
            lt_of_le_of_ne hT0 (Ne.symm hTz)
          have hgap := one_le_windowT_fourTuple_matching_of_pos hTpos
          linarith
      simp [hG]
      nlinarith [mul_le_mul_of_nonneg_left hsum1 hμ0]
  have hSb_le : Sb ≤
      (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          μ p0 p1 p2 p3 * Tt p0 p1 p2 p3)
      + (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          μ p0 p1 p2 p3 * Ee p0 p1 p2 p3) := by
    dsimp [Sb]
    calc
      (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          if ¬ GoodMatchingTuple p0 p1 p2 p3 then μ p0 p1 p2 p3 else 0)
          ≤ ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
              ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
                (μ p0 p1 p2 p3 * Tt p0 p1 p2 p3
                  + μ p0 p1 p2 p3 * Ee p0 p1 p2 p3) := by
            apply Finset.sum_le_sum; intro p0 _
            apply Finset.sum_le_sum; intro p1 _
            apply Finset.sum_le_sum; intro p2 _
            apply Finset.sum_le_sum; intro p3 _
            exact hpoint p0 p1 p2 p3
      _ = _ := by
            simp_rw [Finset.sum_add_distrib]
  have hpartition : Sg + Sb = 1 := by
    dsimp [Sg, Sb]
    calc
      (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          (if GoodMatchingTuple p0 p1 p2 p3 then μ p0 p1 p2 p3 else 0))
        + (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
          ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
            if ¬ GoodMatchingTuple p0 p1 p2 p3 then μ p0 p1 p2 p3 else 0)
        = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
          ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
            ((if GoodMatchingTuple p0 p1 p2 p3 then μ p0 p1 p2 p3 else 0)
              + (if ¬ GoodMatchingTuple p0 p1 p2 p3 then μ p0 p1 p2 p3 else 0)) := by
          simp_rw [← Finset.sum_add_distrib]
      _ = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
          ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
            μ p0 p1 p2 p3 := by
          apply Finset.sum_congr rfl; intro p0 _
          apply Finset.sum_congr rfl; intro p1 _
          apply Finset.sum_congr rfl; intro p2 _
          apply Finset.sum_congr rfl; intro p3 _
          by_cases hG : GoodMatchingTuple p0 p1 p2 p3 <;> simp [hG]
      _ = 1 := hμsum
  have hSb_lt : Sb < 2 * δ := by
    have h := hSb_le
    rw [hTsum, hEsum] at h
    linarith [h, hT, hE]
  have hfinal : 1 - 2 * δ < Sg := by linarith [hpartition, hSb_lt]
  unfold goodMatchingWeight
  simpa [Sg, μ] using hfinal

lemma binary_decomposition_matching_window_bounds
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {I M C : Fin q → Fin q → Fin q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hM : IsCoupling M) (hCc : IsCoupling C)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hCmix : C = fun x y z => r * I x y z + (1 - r) * M x y z) :
    (1 - r) ^ 4 * windowT (fourTuple M M M M)
        ≤ windowT (fourTuple C C C C)
    ∧ (1 - r) ^ 4 * (windowFunctional (fourTuple M M M M) - 3)
        ≤ windowFunctional (fourTuple C C C C) - 3 := by
  have hs0 : 0 ≤ 1 - r := by linarith
  have hs1 : 1 - r ≤ 1 := by linarith
  have hCmix' : C = fun x y z => (1 - r) * M x y z
      + (1 - (1 - r)) * I x y z := by
    funext x y z
    rw [hCmix]
    ring
  constructor
  · have h := windowT_fourTuple_mix_ge hM hI hCc hs0 hs1 hCmix'
    simpa using h
  · have h := windowFunctional_fourTuple_mix_ge hqodd hq5 hM hI hCc hs0 hs1 hCmix'
    simpa using h

set_option maxHeartbeats 2000000 in
lemma matching_decomposition_good_weight_ge
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ} {I : Fin q → Fin q → Fin q → ℝ} {δ : ℝ}
    (hC : IsCoupling C) (hIc : IsCoupling I) (hw0 : ∀ p, 0 ≤ w p)
    (hrpos : 0 < r) (hrlt : r < 1)
    (hsum : (∑ p : MatchingIndex q, w p) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ p : MatchingIndex q, w p * matchingArray p.1 p.2 x y z) + r * I x y z)
    (hT : windowT (fourTuple C C C C) < (1 - r) ^ 4 * δ)
    (hE : windowFunctional (fourTuple C C C C) - 3 < (1 - r) ^ 4 * δ) :
    1 - 2 * δ < goodMatchingWeight (fun p => w p / (1 - r)) := by
  classical
  obtain ⟨M, hM, hCmixv⟩ :=
    matching_decomposition_binary hC hIc hw0 hrpos hrlt hsum heq
  let w' : MatchingIndex q → ℝ := fun p => w p / (1 - r)
  have h1rpos : 0 < 1 - r := by linarith
  have hsumw' : (∑ p : MatchingIndex q, w' p) = 1 := by
    dsimp [w']
    rw [← Finset.sum_div]
    field_simp [h1rpos.ne']
    linarith
  have hw'0 : ∀ p, 0 ≤ w' p := by
    intro p
    dsimp [w']
    exact div_nonneg (hw0 p) h1rpos.le
  have hCmix : C = fun x y z => r * I x y z + (1 - r) * M x y z := by
    funext x y z
    exact hCmixv x y z
  have hM_eq : M = fun x y z => ∑ p : MatchingIndex q,
      w' p * matchingArray p.1 p.2 x y z := by
    funext x y z
    have hS : (1 - r) * M x y z
        = ∑ p : MatchingIndex q, w p * matchingArray p.1 p.2 x y z := by
      have hcomb := heq x y z
      have hcomb2 := hCmixv x y z
      linarith
    have hR : (∑ p : MatchingIndex q,
          w' p * matchingArray p.1 p.2 x y z)
        = (∑ p : MatchingIndex q,
          w p * matchingArray p.1 p.2 x y z) / (1 - r) := by
      dsimp [w']
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hR, ← hS]
    field_simp [h1rpos.ne']
  have hbounds := binary_decomposition_matching_window_bounds hqodd hq5 hIc hM hC
    hrpos.le hrlt.le hCmix
  have hpowpos : 0 < (1 - r) ^ 4 := by positivity
  have hTM : windowT (fourTuple M M M M) < δ := by
    have hle := hbounds.1
    have hlt := lt_of_le_of_lt hle hT
    exact lt_of_mul_lt_mul_left hlt (le_of_lt hpowpos)
  have hEM : windowFunctional (fourTuple M M M M) - 3 < δ := by
    have hle := hbounds.2
    have hlt := lt_of_le_of_lt hle hE
    exact lt_of_mul_lt_mul_left hlt (le_of_lt hpowpos)
  rw [hM_eq] at hTM hEM
  have hgood := matching_good_weight_ge_one_sub_two_mul hqodd hq5 w' hw'0 hsumw' hTM hEM
  change 1 - 2 * δ < goodMatchingWeight w'
  exact hgood

noncomputable def hammingDist (π σ : Equiv.Perm (Fin q)) : ℕ :=
  movedCount (π.symm * σ)

lemma hammingDist_eq_zero_iff {π σ : Equiv.Perm (Fin q)} :
    hammingDist π σ = 0 ↔ π = σ := by
  classical
  constructor
  · intro h
    dsimp [hammingDist] at h
    have hempty : (Finset.univ.filter (fun x : Fin q =>
        (π.symm * σ) x ≠ x)) = ∅ := by
      simpa [movedCount] using h
    apply Equiv.ext
    intro x
    have hfix : (π.symm * σ) x = x := by
      by_contra hne
      have hxmem : x ∈ Finset.univ.filter (fun x : Fin q =>
          (π.symm * σ) x ≠ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
      rw [hempty] at hxmem
      simp at hxmem
    have h1 := congrArg π hfix
    simpa using h1.symm
  · intro h
    subst h
    simp [hammingDist, movedCount]

lemma hammingDist_ne_one (π σ : Equiv.Perm (Fin q)) :
    hammingDist π σ ≠ 1 := by
  dsimp [hammingDist]
  exact movedCount_ne_one _

lemma hammingDist_eq_movedCount_mul (π σ : Equiv.Perm (Fin q)) :
    hammingDist π σ = movedCount (π⁻¹ * σ) := rfl

lemma hammingDist_eq_q_sub_fixedCount (π σ : Equiv.Perm (Fin q)) :
    (hammingDist π σ : ℝ) = (q : ℝ) - (fixedCount (π.symm * σ) : ℝ) := by
  dsimp [hammingDist]
  exact (q_sub_fixedCount_eq_movedCount (π.symm * σ)).symm

lemma three_nat_eq_zero_or_ge_two (a b c : ℕ)
    (hsum : a + b + c = 3) (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) :
    (a = 3 ∧ b = 0 ∧ c = 0) ∨
      (a = 0 ∧ b = 3 ∧ c = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 3) := by
  omega

lemma three_hammingDist_three_pattern {π0 π1 π2 σ0 σ1 σ2 : Equiv.Perm (Fin q)}
    (hsum : hammingDist π0 σ0 + hammingDist π1 σ1 + hammingDist π2 σ2 = 3) :
    (hammingDist π0 σ0 = 3 ∧ hammingDist π1 σ1 = 0 ∧ hammingDist π2 σ2 = 0)
      ∨ (hammingDist π0 σ0 = 0 ∧ hammingDist π1 σ1 = 3 ∧ hammingDist π2 σ2 = 0)
      ∨ (hammingDist π0 σ0 = 0 ∧ hammingDist π1 σ1 = 0 ∧ hammingDist π2 σ2 = 3) := by
  exact three_nat_eq_zero_or_ge_two _ _ _ hsum
    (hammingDist_ne_one _ _) (hammingDist_ne_one _ _) (hammingDist_ne_one _ _)

lemma movedCount_mul_comm_perm (a b : Equiv.Perm (Fin q)) :
    movedCount (a * b) = movedCount (b * a) := by
  have h := movedCount_conj b (a * b)
  simpa [mul_assoc] using h.symm

lemma good_matching_completion_three_targets
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q))
    (hgood : GoodOutcome (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3))) :
    let A1 : Equiv.Perm (Fin q) := (r2 * p2.symm) * p1 * r0.symm
    let A3 : Equiv.Perm (Fin q) := (r1 * p1.symm) * p2 * (p0 * r0.symm)
    let B : Equiv.Perm (Fin q) := r1 * p0.symm * r2.symm
    (hammingDist r3 A1 = 3 ∧ hammingDist (p3 * r3.symm) B = 0
        ∧ hammingDist p3 A3 = 0)
      ∨ (hammingDist r3 A1 = 0 ∧ hammingDist (p3 * r3.symm) B = 3
        ∧ hammingDist p3 A3 = 0)
      ∨ (hammingDist r3 A1 = 0 ∧ hammingDist (p3 * r3.symm) B = 0
        ∧ hammingDist p3 A3 = 3) := by
  classical
  let A1 : Equiv.Perm (Fin q) := (r2 * p2.symm) * p1 * r0.symm
  let A3 : Equiv.Perm (Fin q) := (r1 * p1.symm) * p2 * (p0 * r0.symm)
  let B : Equiv.Perm (Fin q) := r1 * p0.symm * r2.symm
  have hL3 : windowL (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3)) = 3 := hgood.2
  rw [windowL_fourTuple_matching] at hL3
  have hD1 : (q : ℝ) - (fixedCount
      (r3.symm * (r2 * p2.symm) * p1 * r0.symm) : ℝ)
        = (hammingDist r3 A1 : ℝ) := by
    rw [q_sub_fixedCount_eq_movedCount]
    dsimp [hammingDist, A1]
    congr 1
  have hD2 : (q : ℝ) - (fixedCount
      (r2.symm * (r3 * p3.symm) * r1 * p0.symm) : ℝ)
        = (hammingDist (p3 * r3.symm) B : ℝ) := by
    rw [q_sub_fixedCount_eq_movedCount]
    dsimp [hammingDist, B]
    have hre : r2.symm * (r3 * p3.symm) * r1 * p0.symm
        = r2.symm * ((r3 * p3.symm) * r1 * p0.symm) := by
      simp only [mul_assoc]
    rw [hre]
    rw [movedCount_mul_comm_perm r2.symm
      ((r3 * p3.symm) * r1 * p0.symm)]
    congr 1
  have hD3 : (q : ℝ) - (fixedCount
      (p3.symm * (r1 * p1.symm) * p2 * (p0 * r0.symm)) : ℝ)
        = (hammingDist p3 A3 : ℝ) := by
    rw [q_sub_fixedCount_eq_movedCount]
    dsimp [hammingDist, A3]
    congr 1
  rw [hD1, hD2, hD3] at hL3
  have hsum : hammingDist r3 A1 + hammingDist (p3 * r3.symm) B
      + hammingDist p3 A3 = 3 := by
    exact_mod_cast hL3
  simpa [A1, A3, B] using
    three_hammingDist_three_pattern (π0 := r3) (σ0 := A1)
      (π1 := p3 * r3.symm) (σ1 := B) (π2 := p3) (σ2 := A3) hsum

lemma good_matching_completion_candidates
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q))
    (hgood : GoodOutcome (fourTuple (matchingArray p0 r0)
      (matchingArray p1 r1) (matchingArray p2 r2)
      (matchingArray p3 r3))) :
    let A1 : Equiv.Perm (Fin q) := (r2 * p2.symm) * p1 * r0.symm
    let A3 : Equiv.Perm (Fin q) := (r1 * p1.symm) * p2 * (p0 * r0.symm)
    let B : Equiv.Perm (Fin q) := r1 * p0.symm * r2.symm
    (p3 = A3 ∧ r3 = (A3.symm * B).symm)
      ∨ (p3 = A3 ∧ r3 = A1)
      ∨ (p3 = B * A1 ∧ r3 = A1) := by
  classical
  let A1 : Equiv.Perm (Fin q) := (r2 * p2.symm) * p1 * r0.symm
  let A3 : Equiv.Perm (Fin q) := (r1 * p1.symm) * p2 * (p0 * r0.symm)
  let B : Equiv.Perm (Fin q) := r1 * p0.symm * r2.symm
  have hcases := good_matching_completion_three_targets p0 r0 p1 r1 p2 r2 p3 r3 hgood
  rcases hcases with ⟨hD1, hD2, hD3⟩ | ⟨hD1, hD2, hD3⟩ | ⟨hD1, hD2, hD3⟩
  · left
    have hp : p3 = A3 := hammingDist_eq_zero_iff.mp hD3
    have hc : p3 * r3.symm = B := hammingDist_eq_zero_iff.mp hD2
    refine ⟨hp, ?_⟩
    calc
      r3 = (r3.symm).symm := by simp
      _ = (p3.symm * B).symm := by
        congr 1
        have hpp : p3.symm * p3 = 1 := by ext x; simp
        calc
          r3.symm = (p3.symm * p3) * r3.symm := by rw [hpp]; simp
          _ = p3.symm * (p3 * r3.symm) := by rw [mul_assoc]
          _ = p3.symm * B := by rw [hc]
      _ = (A3.symm * B).symm := by rw [hp]
  · right; left
    exact ⟨hammingDist_eq_zero_iff.mp hD3, hammingDist_eq_zero_iff.mp hD1⟩
  · right; right
    have hr : r3 = A1 := hammingDist_eq_zero_iff.mp hD1
    have hc : p3 * r3.symm = B := hammingDist_eq_zero_iff.mp hD2
    refine ⟨?_, hr⟩
    have hrr : r3.symm * r3 = 1 := by ext x; simp
    calc
      p3 = p3 * (r3.symm * r3) := by rw [hrr, mul_one]
      _ = (p3 * r3.symm) * r3 := by rw [mul_assoc]
      _ = B * r3 := by rw [hc]
      _ = B * A1 := by rw [hr]

noncomputable def completionWeight (w : MatchingIndex q → ℝ)
    (p0 p1 p2 : MatchingIndex q) : ℝ := by
  classical
  exact ∑ p3 : MatchingIndex q,
    if GoodMatchingTuple p0 p1 p2 p3 then w p3 else 0

set_option maxHeartbeats 2000000 in
lemma exists_prefix_good_completion_weight_ge
    {q : ℕ} (w : MatchingIndex q → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hwsum : (∑ i : MatchingIndex q, w i) = 1) {δ : ℝ}
    (hgood : 1 - 2 * δ < goodMatchingWeight w) :
    ∃ p0 p1 p2 : MatchingIndex q,
      1 - 2 * δ < completionWeight w p0 p1 p2 := by
  classical
  have hgroup : goodMatchingWeight w
      = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
          ∑ p2 : MatchingIndex q,
            w p0 * w p1 * w p2 * completionWeight w p0 p1 p2 := by
    unfold goodMatchingWeight completionWeight
    apply Finset.sum_congr rfl; intro p0 _
    apply Finset.sum_congr rfl; intro p1 _
    apply Finset.sum_congr rfl; intro p2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p3 _
    by_cases hG : GoodMatchingTuple p0 p1 p2 p3 <;> simp [hG] <;> ring
  have h2 : ∀ p0 p1 : MatchingIndex q,
      (∑ p2 : MatchingIndex q, w p0 * w p1 * w p2) = w p0 * w p1 := by
    intro p0 p1
    rw [← Finset.mul_sum]
    simp [hwsum]
  have h1 : ∀ p0 : MatchingIndex q,
      (∑ p1 : MatchingIndex q, w p0 * w p1) = w p0 := by
    intro p0
    rw [← Finset.mul_sum]
    simp [hwsum]
  have hprefix1 : (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, w p0 * w p1 * w p2) = 1 := by
    calc
      (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, w p0 * w p1 * w p2)
          = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
              w p0 * w p1 := by simp_rw [h2]
      _ = ∑ p0 : MatchingIndex q, w p0 := by simp_rw [h1]
      _ = 1 := hwsum
  by_contra h
  push_neg at h
  have hle : goodMatchingWeight w ≤ 1 - 2 * δ := by
    rw [hgroup]
    calc
      (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q,
          w p0 * w p1 * w p2 * completionWeight w p0 p1 p2)
          ≤ ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
              ∑ p2 : MatchingIndex q,
                w p0 * w p1 * w p2 * (1 - 2 * δ) := by
            apply Finset.sum_le_sum; intro p0 _
            apply Finset.sum_le_sum; intro p1 _
            apply Finset.sum_le_sum; intro p2 _
            exact mul_le_mul_of_nonneg_left (h p0 p1 p2)
              (mul_nonneg (mul_nonneg (hw0 p0) (hw0 p1)) (hw0 p2))
      _ = 1 - 2 * δ := by
            calc
              (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
                ∑ p2 : MatchingIndex q,
                  w p0 * w p1 * w p2 * (1 - 2 * δ))
                  = (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
                      ∑ p2 : MatchingIndex q, w p0 * w p1 * w p2) * (1 - 2 * δ) := by
                        rw [Finset.sum_mul]
                        apply Finset.sum_congr rfl; intro p0 _
                        rw [Finset.sum_mul]
                        apply Finset.sum_congr rfl; intro p1 _
                        rw [Finset.sum_mul]
              _ = 1 - 2 * δ := by rw [hprefix1, one_mul]
  linarith

noncomputable def completionCandidates (i0 i1 i2 : MatchingIndex q) :
    Finset (MatchingIndex q) := by
  classical
  let A1 : Equiv.Perm (Fin q) := (i2.2 * i2.1.symm) * i1.1 * i0.2.symm
  let A3 : Equiv.Perm (Fin q) := (i1.2 * i1.1.symm) * i2.1 * (i0.1 * i0.2.symm)
  let B : Equiv.Perm (Fin q) := i1.2 * i0.1.symm * i2.2.symm
  exact {(A3, (A3.symm * B).symm), (A3, A1), (B * A1, A1)}

lemma completionCandidates_card_le_three (i0 i1 i2 : MatchingIndex q) :
    (completionCandidates i0 i1 i2).card ≤ 3 := by
  classical
  unfold completionCandidates
  dsimp only
  exact Finset.card_le_three

lemma goodMatchingTuple_mem_completionCandidates
    {i0 i1 i2 i3 : MatchingIndex q}
    (h : GoodMatchingTuple i0 i1 i2 i3) :
    i3 ∈ completionCandidates i0 i1 i2 := by
  classical
  have hc := good_matching_completion_candidates i0.1 i0.2 i1.1 i1.2 i2.1 i2.2 i3.1 i3.2
    (by simpa [GoodMatchingTuple] using h)
  unfold completionCandidates
  dsimp only
  simp only [Finset.mem_insert, Finset.mem_singleton]
  dsimp only at hc
  rcases hc with ⟨hp, hr⟩ | ⟨hp, hr⟩ | ⟨hp, hr⟩
  · exact Or.inl (Prod.ext hp hr)
  · exact Or.inr (Or.inl (Prod.ext hp hr))
  · exact Or.inr (Or.inr (Prod.ext hp hr))

lemma exists_good_completion_weight_ge_third
    {q : ℕ} (w : MatchingIndex q → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    {δ : ℝ} (hδ : 2 * δ < 1)
    {p0 p1 p2 : MatchingIndex q}
    (hG : 1 - 2 * δ < completionWeight w p0 p1 p2) :
    ∃ i3 : MatchingIndex q,
      GoodMatchingTuple p0 p1 p2 i3 ∧
        (1 - 2 * δ) / 3 ≤ w i3 := by
  classical
  let S : Finset (MatchingIndex q) :=
    Finset.univ.filter (fun i3 => GoodMatchingTuple p0 p1 p2 i3)
  have hCW : completionWeight w p0 p1 p2 = ∑ i3 ∈ S, w i3 := by
    unfold completionWeight
    rw [Finset.sum_filter]
  have hCWpos : 0 < ∑ i3 ∈ S, w i3 := by
    have hpos : 0 < 1 - 2 * δ := by linarith
    linarith [hG, hCW]
  have hSne : S.Nonempty := by
    by_contra hne
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : (∑ i3 ∈ S, w i3) = 0 := by simp [hempty]
    linarith
  rcases Finset.exists_max_image S (fun i => w i) hSne with ⟨i, hiS, hmax⟩
  have hiGood : GoodMatchingTuple p0 p1 p2 i := (Finset.mem_filter.mp hiS).2
  refine ⟨i, hiGood, ?_⟩
  have hsub : S ⊆ completionCandidates p0 p1 p2 := by
    intro j hj
    exact goodMatchingTuple_mem_completionCandidates (Finset.mem_filter.mp hj).2
  have hcard : S.card ≤ 3 :=
    le_trans (Finset.card_le_card hsub) (completionCandidates_card_le_three p0 p1 p2)
  have hsumle : (∑ j ∈ S, w j) ≤ S.card • w i :=
    Finset.sum_le_card_nsmul S w (w i) (fun j hj => hmax j hj)
  have hcardmul : S.card • w i ≤ 3 * w i := by
    have hs : (S.card • w i) = (S.card : ℝ) * w i := by simp
    rw [hs]
    have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    nlinarith [hw0 i]
  rw [hCW] at hG
  have hlt : (1 - 2 * δ) / 3 < w i := by linarith
  exact le_of_lt hlt

lemma exists_good_completion_of_good_matching_weight
    {q : ℕ} (w : MatchingIndex q → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hwsum : (∑ i : MatchingIndex q, w i) = 1)
    {δ : ℝ} (hδ : 2 * δ < 1)
    (hgood : 1 - 2 * δ < goodMatchingWeight w) :
    ∃ p0 p1 p2 p3 : MatchingIndex q,
      GoodMatchingTuple p0 p1 p2 p3 ∧ (1 - 2 * δ) / 3 ≤ w p3 := by
  classical
  obtain ⟨p0, p1, p2, hpre⟩ :=
    exists_prefix_good_completion_weight_ge w hw0 hwsum hgood
  obtain ⟨i3, hg, hw⟩ :=
    exists_good_completion_weight_ge_third w hw0 hδ hpre
  exact ⟨p0, p1, p2, i3, hg, hw⟩

lemma matching_weight_four_sum_eq_one {q : ℕ} (w : MatchingIndex q → ℝ)
    (hwsum : (∑ i : MatchingIndex q, w i) = 1) :
    (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        w p0 * w p1 * w p2 * w p3) = 1 := by
  have h3 : ∀ p0 p1 p2 : MatchingIndex q,
      (∑ p3 : MatchingIndex q, w p0 * w p1 * w p2 * w p3)
        = w p0 * w p1 * w p2 := by
    intro p0 p1 p2
    rw [← Finset.mul_sum]
    simp [hwsum]
  have h2 : ∀ p0 p1 : MatchingIndex q,
      (∑ p2 : MatchingIndex q, w p0 * w p1 * w p2) = w p0 * w p1 := by
    intro p0 p1
    rw [← Finset.mul_sum]
    simp [hwsum]
  have h1 : ∀ p0 : MatchingIndex q,
      (∑ p1 : MatchingIndex q, w p0 * w p1) = w p0 := by
    intro p0
    rw [← Finset.mul_sum]
    simp [hwsum]
  calc
    (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        w p0 * w p1 * w p2 * w p3)
        = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
            ∑ p2 : MatchingIndex q, w p0 * w p1 * w p2 := by simp_rw [h3]
    _ = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
          w p0 * w p1 := by simp_rw [h2]
    _ = ∑ p0 : MatchingIndex q, w p0 := by simp_rw [h1]
    _ = 1 := hwsum

noncomputable def badMatchingWeight (w : MatchingIndex q → ℝ) : ℝ := by
  classical
  exact ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
    ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
      if ¬ GoodMatchingTuple p0 p1 p2 p3 then
        w p0 * w p1 * w p2 * w p3 else 0

lemma goodMatchingWeight_add_badMatchingWeight {q : ℕ} (w : MatchingIndex q → ℝ)
    (hwsum : (∑ i : MatchingIndex q, w i) = 1) :
    goodMatchingWeight w + badMatchingWeight w = 1 := by
  classical
  unfold goodMatchingWeight badMatchingWeight
  have htotal := matching_weight_four_sum_eq_one w hwsum
  calc
    (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
      ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        if GoodMatchingTuple p0 p1 p2 p3 then
          w p0 * w p1 * w p2 * w p3 else 0)
      + (∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          if ¬ GoodMatchingTuple p0 p1 p2 p3 then
            w p0 * w p1 * w p2 * w p3 else 0)
      = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          ((if GoodMatchingTuple p0 p1 p2 p3 then
              w p0 * w p1 * w p2 * w p3 else 0)
            + (if ¬ GoodMatchingTuple p0 p1 p2 p3 then
              w p0 * w p1 * w p2 * w p3 else 0)) := by
          simp_rw [← Finset.sum_add_distrib]
    _ = ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          w p0 * w p1 * w p2 * w p3 := by
      apply Finset.sum_congr rfl; intro p0 _
      apply Finset.sum_congr rfl; intro p1 _
      apply Finset.sum_congr rfl; intro p2 _
      apply Finset.sum_congr rfl; intro p3 _
      by_cases hG : GoodMatchingTuple p0 p1 p2 p3 <;> simp [hG]
    _ = 1 := htotal

lemma badMatchingWeight_ge_pow_of_not_good {q : ℕ}
    (w : MatchingIndex q → ℝ) (hw0 : ∀ i, 0 ≤ w i) (i : MatchingIndex q)
    (hnot : ¬ GoodMatchingTuple i i i i) :
    (w i) ^ 4 ≤ badMatchingWeight w := by
  classical
  unfold badMatchingWeight
  have hf0 : ∀ p0 p1 p2 p3 : MatchingIndex q,
      0 ≤ (if ¬ GoodMatchingTuple p0 p1 p2 p3 then
        w p0 * w p1 * w p2 * w p3 else 0) := by
    intro p0 p1 p2 p3
    by_cases hG : GoodMatchingTuple p0 p1 p2 p3
    · simp [hG]
    · simp [hG]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hw0 p0) (hw0 p1)) (hw0 p2)) (hw0 p3)
  have hA : ∀ p0 : MatchingIndex q,
      0 ≤ ∑ p1 : MatchingIndex q, ∑ p2 : MatchingIndex q,
        ∑ p3 : MatchingIndex q,
          (if ¬ GoodMatchingTuple p0 p1 p2 p3 then
            w p0 * w p1 * w p2 * w p3 else 0) := by
    intro p0
    apply Finset.sum_nonneg; intro p1 _
    apply Finset.sum_nonneg; intro p2 _
    apply Finset.sum_nonneg; intro p3 _
    exact hf0 p0 p1 p2 p3
  have hB : ∀ p0 p1 : MatchingIndex q,
      0 ≤ ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          (if ¬ GoodMatchingTuple p0 p1 p2 p3 then
            w p0 * w p1 * w p2 * w p3 else 0) := by
    intro p0 p1
    apply Finset.sum_nonneg; intro p2 _
    apply Finset.sum_nonneg; intro p3 _
    exact hf0 p0 p1 p2 p3
  have hC : ∀ p0 p1 p2 : MatchingIndex q,
      0 ≤ ∑ p3 : MatchingIndex q,
          (if ¬ GoodMatchingTuple p0 p1 p2 p3 then
            w p0 * w p1 * w p2 * w p3 else 0) := by
    intro p0 p1 p2
    apply Finset.sum_nonneg; intro p3 _
    exact hf0 p0 p1 p2 p3
  have hstep0 : (if ¬ GoodMatchingTuple i i i i then
      w i * w i * w i * w i else 0)
      ≤ ∑ p3 : MatchingIndex q,
        (if ¬ GoodMatchingTuple i i i p3 then
          w i * w i * w i * w p3 else 0) := by
    apply Finset.single_le_sum (fun p3 _ => hf0 i i i p3)
      (Finset.mem_univ i)
  have hstep1 : (∑ p3 : MatchingIndex q,
        (if ¬ GoodMatchingTuple i i i p3 then
          w i * w i * w i * w p3 else 0))
      ≤ ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        (if ¬ GoodMatchingTuple i i p2 p3 then
          w i * w i * w p2 * w p3 else 0) := by
    apply Finset.single_le_sum (fun p2 _ => hC i i p2) (Finset.mem_univ i)
  have hstep2 : (∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
        (if ¬ GoodMatchingTuple i i p2 p3 then
          w i * w i * w p2 * w p3 else 0))
      ≤ ∑ p1 : MatchingIndex q, ∑ p2 : MatchingIndex q,
        ∑ p3 : MatchingIndex q,
          (if ¬ GoodMatchingTuple i p1 p2 p3 then
            w i * w p1 * w p2 * w p3 else 0) := by
    apply Finset.single_le_sum (fun p1 _ => hB i p1) (Finset.mem_univ i)
  have hstep3 : (∑ p1 : MatchingIndex q, ∑ p2 : MatchingIndex q,
        ∑ p3 : MatchingIndex q,
          (if ¬ GoodMatchingTuple i p1 p2 p3 then
            w i * w p1 * w p2 * w p3 else 0))
      ≤ ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          (if ¬ GoodMatchingTuple p0 p1 p2 p3 then
            w p0 * w p1 * w p2 * w p3 else 0) := by
    apply Finset.single_le_sum (fun p0 _ => hA p0) (Finset.mem_univ i)
  have hterm : (if ¬ GoodMatchingTuple i i i i then
      w i * w i * w i * w i else 0)
      ≤ ∑ p0 : MatchingIndex q, ∑ p1 : MatchingIndex q,
        ∑ p2 : MatchingIndex q, ∑ p3 : MatchingIndex q,
          (if ¬ GoodMatchingTuple p0 p1 p2 p3 then
            w p0 * w p1 * w p2 * w p3 else 0) :=
    le_trans hstep0 (le_trans hstep1 (le_trans hstep2 hstep3))
  have hleft : (if ¬ GoodMatchingTuple i i i i then
      w i * w i * w i * w i else 0) = (w i) ^ 4 := by
    simp [hnot]
    ring
  rwa [hleft] at hterm

lemma four_copies_good_of_high_weight {q : ℕ}
    (w : MatchingIndex q → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hwsum : (∑ i : MatchingIndex q, w i) = 1) {δ : ℝ} {i : MatchingIndex q}
    (hδ1 : 2 * δ < 1)
    (hδ2 : 2 * δ < ((1 - 2 * δ) / 3) ^ 4)
    (hgood : 1 - 2 * δ < goodMatchingWeight w)
    (hwi : (1 - 2 * δ) / 3 ≤ w i) :
    GoodMatchingTuple i i i i := by
  classical
  by_contra hnot
  have hbadge := badMatchingWeight_ge_pow_of_not_good w hw0 i hnot
  have hpart := goodMatchingWeight_add_badMatchingWeight w hwsum
  have hs0 : 0 ≤ (1 - 2 * δ) / 3 := by linarith
  have hpow : ((1 - 2 * δ) / 3) ^ 4 ≤ (w i) ^ 4 :=
    pow_le_pow_left₀ hs0 hwi 4
  linarith

lemma good_paperMatchingTuple_derangements
    {p R : Equiv.Perm (Fin q)}
    (hgood : GoodOutcome (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R))) :
    movedCount p = q ∧ movedCount R = q ∧
      movedCount (R * p) + movedCount (p⁻¹ * R)
        + movedCount (p⁻¹ * R * p * R⁻¹) = 3 := by
  classical
  have hT0 := hgood.1
  have hL3 := hgood.2
  simp_rw [paperMatchingArray] at hT0 hL3
  rw [windowT_fourTuple_matching] at hT0
  rw [windowL_fourTuple_matching] at hL3
  simp_rw [show ∀ π : Equiv.Perm (Fin q), π.symm = π⁻¹ by intro π; rfl] at hT0 hL3
  have hT1 : p⁻¹ * p * p⁻¹ = p⁻¹ := by group
  have hT2 : p⁻¹ * (R * p) * (R * p)⁻¹ = p⁻¹ := by group
  have hT3 : (R * p)⁻¹ * (R * p) * (p * (R * p)⁻¹) = R⁻¹ := by group
  have hT4 : (p * (R * p)⁻¹) * ((R * p) * p⁻¹) * (p * (R * p)⁻¹)
      = R⁻¹ := by group
  rw [hT1, hT2, hT3, hT4] at hT0
  have hT0nat : fixedCount p⁻¹ + fixedCount p⁻¹
      + fixedCount R⁻¹ + fixedCount R⁻¹ = 0 := by exact_mod_cast hT0
  have hp0 : fixedCount p⁻¹ = 0 := by omega
  have hR0 : fixedCount R⁻¹ = 0 := by omega
  have hpm : movedCount p = q := by
    have hp := fixedCount_add_movedCount p
    have hp' : movedCount p⁻¹ = q := by
      have := fixedCount_add_movedCount p⁻¹
      omega
    simpa [movedCount_inv] using hp'
  have hRm : movedCount R = q := by
    have hR' : movedCount R⁻¹ = q := by
      have := fixedCount_add_movedCount R⁻¹
      omega
    simpa [movedCount_inv] using hR'
  have hL1 : (R * p)⁻¹ * ((R * p) * p⁻¹) * p * (R * p)⁻¹
      = (R * p)⁻¹ := by group
  have hL2 : (R * p)⁻¹ * ((R * p) * p⁻¹) * (R * p) * p⁻¹
      = p⁻¹ * R := by group
  have hL3' : p⁻¹ * ((R * p) * p⁻¹) * p * (p * (R * p)⁻¹)
      = p⁻¹ * R * p * R⁻¹ := by group
  rw [hL1, hL2, hL3'] at hL3
  simp_rw [q_sub_fixedCount_eq_movedCount] at hL3
  have hLnat : movedCount (R * p)⁻¹ + movedCount (p⁻¹ * R)
      + movedCount (p⁻¹ * R * p * R⁻¹) = 3 := by
    have castEq : ((movedCount (R * p)⁻¹ : ℕ) : ℝ)
        + (movedCount (p⁻¹ * R) : ℝ)
        + (movedCount (p⁻¹ * R * p * R⁻¹) : ℝ) = (3 : ℝ) := by
      simpa using hL3
    exact_mod_cast castEq
  have hLinv : movedCount (R * p)⁻¹ = movedCount (R * p) :=
    movedCount_inv (R * p)
  rw [hLinv] at hLnat
  exact ⟨hpm, hRm, hLnat⟩

lemma movedCount_eq_zero_iff {τ : Equiv.Perm (Fin q)} :
    movedCount τ = 0 ↔ τ = 1 := by
  have h := hammingDist_eq_zero_iff (π := (1 : Equiv.Perm (Fin q))) (σ := τ)
  have hsimp : hammingDist (1 : Equiv.Perm (Fin q)) τ = movedCount τ := by
    rw [hammingDist_eq_movedCount_mul]
    simp
  rw [hsimp] at h
  simpa [eq_comm] using h

lemma good_paperMatchingTuple_perm_eq
    {p R : Equiv.Perm (Fin q)}
    (hgood : GoodOutcome (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R))) :
    (R = p ∧ movedCount (p ^ 2) = 3)
      ∨ (R = p⁻¹ ∧ movedCount (p ^ 2) = 3) := by
  classical
  obtain ⟨hpm, hRm, hsum⟩ := good_paperMatchingTuple_derangements hgood
  have hne1 : movedCount (R * p) ≠ 1 := movedCount_ne_one _
  have hne2 : movedCount (p⁻¹ * R) ≠ 1 := movedCount_ne_one _
  have hne3 : movedCount (p⁻¹ * R * p * R⁻¹) ≠ 1 := movedCount_ne_one _
  have hpat := three_nat_eq_zero_or_ge_two
    (movedCount (R * p)) (movedCount (p⁻¹ * R))
    (movedCount (p⁻¹ * R * p * R⁻¹)) hsum hne1 hne2 hne3
  rcases hpat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    have hb0 : p⁻¹ * R = 1 := movedCount_eq_zero_iff.mp h2
    have hR : R = p := by
      calc
        R = p * (p⁻¹ * R) := by group
        _ = p * 1 := by rw [hb0]
        _ = p := by simp
    refine ⟨hR, ?_⟩
    rw [hR] at h1
    simpa [pow_two] using h1
  · right
    have ha0 : R * p = 1 := movedCount_eq_zero_iff.mp h1
    have hR : R = p⁻¹ := by
      calc
        R = (R * p) * p⁻¹ := by group
        _ = 1 * p⁻¹ := by rw [ha0]
        _ = p⁻¹ := by simp
    refine ⟨hR, ?_⟩
    have h2' : movedCount (p⁻¹ * p⁻¹) = 3 := by simpa [hR] using h2
    have hinv : p⁻¹ * p⁻¹ = (p * p)⁻¹ := by group
    rw [hinv, movedCount_inv] at h2'
    simpa [pow_two] using h2'
  · exfalso
    have ha0 : R * p = 1 := movedCount_eq_zero_iff.mp h1
    have hR : R = p⁻¹ := by
      calc
        R = (R * p) * p⁻¹ := by group
        _ = 1 * p⁻¹ := by rw [ha0]
        _ = p⁻¹ := by simp
    have hc0 : p⁻¹ * R * p * R⁻¹ = 1 := by
      rw [hR]
      group
    rw [hc0] at h3
    simp [movedCount] at h3

lemma supportFinset_pow_two_eq_biUnion_non_two (p : Equiv.Perm (Fin q)) :
    (p ^ 2).supportFinset =
      (p.cycleFactorsFinset.filter (fun c => c.supportFinset.card ≠ 2)).biUnion
        (fun c => c.supportFinset) := by
  classical
  ext x
  constructor
  · intro hx
    have hxne : (p ^ 2) x ≠ x := (Equiv.Perm.mem_supportFinset_iff).mp hx
    have hxp : x ∈ p.supportFinset := by
      rw [Equiv.Perm.mem_supportFinset_iff]
      intro hpx
      apply hxne
      simpa [pow_two, Equiv.Perm.mul_apply, hpx]
    have hall := Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hxp
    rcases hall with ⟨c, hcF, hxc⟩
    refine Finset.mem_biUnion.mpr ⟨c, ?_, hxc⟩
    rw [Finset.mem_filter]
    refine ⟨hcF, ?_⟩
    intro hcard2
    apply hxne
    exact cycleFactor_pow_two_apply_of_card_two hcF hcard2 hxc
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨c, hcS, hxc⟩
    have hcF : c ∈ p.cycleFactorsFinset := (Finset.mem_filter.mp hcS).1
    have hcardne2 : c.supportFinset.card ≠ 2 := (Finset.mem_filter.mp hcS).2
    have hcprop := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcF
    have hord : orderOf c = c.supportFinset.card := hcprop.1.orderOf
    have hpos : 0 < c.supportFinset.card := by
      rw [← hord]
      exact orderOf_pos c
    have hcardne1 : c.supportFinset.card ≠ 1 := by
      intro hcard1
      have hm : movedCount c = c.supportFinset.card := movedCount_eq_supportFinset_card c
      have : movedCount c = 1 := by rw [hm, hcard1]
      exact movedCount_ne_one c this
    have hcard3 : 2 < c.supportFinset.card := by omega
    have hc2supp : (c ^ 2).supportFinset = c.supportFinset :=
      hcprop.1.supportFinset_pow_of_pos_of_lt_orderOf (n := 2)
        (by norm_num) (by omega)
    have hx2 : x ∈ (c ^ 2).supportFinset := by simpa [hc2supp] using hxc
    have hc2ne : (c ^ 2) x ≠ x := (Equiv.Perm.mem_supportFinset_iff).mp hx2
    rw [Equiv.Perm.mem_supportFinset_iff]
    intro hpx2
    apply hc2ne
    rw [← cycleFactor_pow_two_apply hcF hxc]
    exact hpx2

lemma movedCount_sq_eq_sum_filter (p : Equiv.Perm (Fin q)) :
    movedCount (p ^ 2) =
      ∑ c ∈ p.cycleFactorsFinset.filter (fun c => c.supportFinset.card ≠ 2),
        c.supportFinset.card := by
  classical
  rw [movedCount_eq_supportFinset_card, supportFinset_pow_two_eq_biUnion_non_two]
  rw [Finset.card_biUnion]
  intro a ha b hb hab
  have haF : a ∈ p.cycleFactorsFinset := (Finset.mem_filter.mp ha).1
  have hbF : b ∈ p.cycleFactorsFinset := (Finset.mem_filter.mp hb).1
  exact ((Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (f := p) haF hbF hab)).disjoint_supportFinset

lemma eq_singleton_of_sum_eq_three_ge_three {α : Type*} [DecidableEq α]
    (S : Finset α) (g : α → ℕ)
    (hge : ∀ c ∈ S, 3 ≤ g c) (hsum : (∑ c ∈ S, g c) = 3) :
    ∃ c0 ∈ S, S = {c0} ∧ g c0 = 3 := by
  classical
  have hne : S.Nonempty := by
    by_contra h
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty] at hsum
    simp at hsum
  rcases hne with ⟨c0, hc0⟩
  have hle : g c0 ≤ ∑ c ∈ S, g c :=
    Finset.single_le_sum (fun c _ => Nat.zero_le (g c)) hc0
  have hc03 : g c0 = 3 := by
    have := hge c0 hc0
    omega
  have herase : (∑ c ∈ S.erase c0, g c) = 0 := by
    have hsplit := Finset.add_sum_erase S g hc0
    rw [hsum, hc03] at hsplit
    omega
  have hempty : S.erase c0 = ∅ := by
    by_contra hne'
    rcases Finset.nonempty_iff_ne_empty.mpr hne' with ⟨c, hc⟩
    have hcS : c ∈ S := Finset.mem_of_mem_erase hc
    have hcle : g c ≤ ∑ x ∈ S.erase c0, g x :=
      Finset.single_le_sum (fun x _ => Nat.zero_le (g x)) hc
    have hc3 := hge c hcS
    omega
  have hS : S = {c0} := by
    ext c
    constructor
    · intro hc
      by_contra hne'
      have hnec : c ≠ c0 := by
        intro h
        apply hne'
        simpa [h]
      have hcin : c ∈ S.erase c0 := Finset.mem_erase.mpr ⟨hnec, hc⟩
      rw [hempty] at hcin
      simp at hcin
    · intro hc
      simp only [Finset.mem_singleton] at hc
      rw [hc]
      exact hc0
  exact ⟨c0, hc0, hS, hc03⟩

lemma cycleType_eq_two_mul_add_three_of_movedCount
    {p : Equiv.Perm (Fin q)} (hpm : movedCount p = q)
    (hsq : movedCount (p ^ 2) = 3) :
    ∃ k : ℕ, p.cycleType = Multiset.replicate k 2 + ({3} : Multiset ℕ)
      ∧ 2 * k + 3 = q := by
  classical
  let F : Finset (Equiv.Perm (Fin q)) := p.cycleFactorsFinset
  let S : Finset (Equiv.Perm (Fin q)) :=
    F.filter (fun c => c.supportFinset.card ≠ 2)
  have hsumS : (∑ c ∈ S, c.supportFinset.card) = 3 := by
    have h := movedCount_sq_eq_sum_filter p
    rw [hsq] at h
    simpa [S, F] using h.symm
  have hge : ∀ c ∈ S, 3 ≤ c.supportFinset.card := by
    intro c hc
    have hcF : c ∈ F := (Finset.mem_filter.mp hc).1
    have hne2 : c.supportFinset.card ≠ 2 := (Finset.mem_filter.mp hc).2
    have hcprop := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcF
    have hord : orderOf c = c.supportFinset.card := hcprop.1.orderOf
    have hpos : 0 < c.supportFinset.card := by
      rw [← hord]
      exact orderOf_pos c
    have hne1 : c.supportFinset.card ≠ 1 := by
      intro h1
      have hm : movedCount c = c.supportFinset.card := movedCount_eq_supportFinset_card c
      have : movedCount c = 1 := by rw [hm, h1]
      exact movedCount_ne_one c this
    omega
  rcases eq_singleton_of_sum_eq_three_ge_three S (fun c => c.supportFinset.card) hge hsumS with
    ⟨c0, hc0S, hS_eq, hc0card⟩
  have hc0F : c0 ∈ F := (Finset.mem_filter.mp hc0S).1
  let T : Finset (Equiv.Perm (Fin q)) :=
    F.filter (fun c => c.supportFinset.card = 2)
  let k : ℕ := F.card - 1
  have hScard : S.card = 1 := by rw [hS_eq]; simp
  have hTcard : T.card = k := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := F) (p := fun c : Equiv.Perm (Fin q) => c.supportFinset.card = 2)
    have hScard' : (F.filter (fun c : Equiv.Perm (Fin q) =>
        ¬ c.supportFinset.card = 2)).card = 1 := by
      simpa [S] using hScard
    dsimp [T, k]
    omega
  have hcount : ∀ n : ℕ, Multiset.count n p.cycleType =
      (F.filter (fun c : Equiv.Perm (Fin q) => c.supportFinset.card = n)).card := by
    intro n
    rw [Equiv.Perm.cycleType_def, Multiset.count_map]
    congr 1
    rw [Finset.filter_val]
    apply Multiset.filter_congr
    intro c _
    exact eq_comm
  have hF3card : (F.filter (fun c : Equiv.Perm (Fin q) =>
      c.supportFinset.card = 3)).card = 1 := by
    have hset : F.filter (fun c : Equiv.Perm (Fin q) =>
        c.supportFinset.card = 3) = {c0} := by
      ext c
      constructor
      · intro hc
        have hcF : c ∈ F := (Finset.mem_filter.mp hc).1
        have hc3 : c.supportFinset.card = 3 := (Finset.mem_filter.mp hc).2
        have hcS : c ∈ S := by
          rw [Finset.mem_filter]
          exact ⟨hcF, by omega⟩
        rw [hS_eq] at hcS
        simpa using hcS
      · intro hc
        simp only [Finset.mem_singleton] at hc
        rw [hc]
        rw [Finset.mem_filter]
        exact ⟨hc0F, hc0card⟩
    rw [hset]
    simp
  have hemptyCount : ∀ n : ℕ, n ≠ 2 → n ≠ 3 →
      (F.filter (fun c : Equiv.Perm (Fin q) => c.supportFinset.card = n)).card = 0 := by
    intro n hn2 hn3
    have hempty : F.filter (fun c : Equiv.Perm (Fin q) =>
        c.supportFinset.card = n) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      have hcF : c ∈ F := (Finset.mem_filter.mp hc).1
      have hcn : c.supportFinset.card = n := (Finset.mem_filter.mp hc).2
      have hcS : c ∈ S := by
        rw [Finset.mem_filter]
        exact ⟨hcF, by omega⟩
      rw [hS_eq] at hcS
      simp only [Finset.mem_singleton] at hcS
      rw [hcS] at hcn
      omega
    rw [hempty]
    simp
  have hcycle : p.cycleType = Multiset.replicate k 2 + ({3} : Multiset ℕ) := by
    apply Multiset.ext.mpr
    intro n
    rw [hcount n]
    by_cases hn2 : n = 2
    · subst n
      rw [hTcard]
      simp
    · by_cases hn3 : n = 3
      · subst n
        rw [hF3card]
        have h3not : (3 : ℕ) ∉ Multiset.replicate k 2 := by
          simp [Multiset.mem_replicate]
        simp [h3not]
      · rw [hemptyCount n hn2 hn3]
        have hn2' : (2 : ℕ) ≠ n := fun h => hn2 h.symm
        simp [Multiset.count_replicate, hn2, hn3, hn2']
  have hsupp : p.supportFinset.card = q := by
    rw [← movedCount_eq_supportFinset_card p]
    exact hpm
  have hsumq : 2 * k + 3 = q := by
    have hsum := Equiv.Perm.sum_cycleType p
    rw [hcycle, hsupp] at hsum
    simpa [Multiset.sum_replicate, mul_comm] using hsum
  exact ⟨k, hcycle, hsumq⟩

lemma goodMatchingLaw_of_good_paperMatchingTuple
    {p R : Equiv.Perm (Fin q)}
    (hgood : GoodOutcome (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R))) :
    GoodMatchingLaw p R := by
  classical
  obtain ⟨hpm, hRm, hsum⟩ := good_paperMatchingTuple_derangements hgood
  rcases good_paperMatchingTuple_perm_eq hgood with ⟨hR, hsq⟩ | ⟨hR, hsq⟩
  · rcases cycleType_eq_two_mul_add_three_of_movedCount hpm hsq with
      ⟨k, hcycle, hq⟩
    exact ⟨k, hcycle, hq, Or.inl hR⟩
  · rcases cycleType_eq_two_mul_add_three_of_movedCount hpm hsq with
      ⟨k, hcycle, hq⟩
    exact ⟨k, hcycle, hq, Or.inr hR⟩

lemma goodMatchingLaw_of_good_four_copies (i : MatchingIndex q)
    (hgood : GoodMatchingTuple i i i i) :
    GoodMatchingLaw i.1 (i.2 * i.1⁻¹) := by
  classical
  let R : Equiv.Perm (Fin q) := i.2 * i.1⁻¹
  have hRp : R * i.1 = i.2 := by
    dsimp [R]
    group
  have hg : GoodOutcome (fourTuple (paperMatchingArray i.1 R)
      (paperMatchingArray i.1 R) (paperMatchingArray i.1 R)
      (paperMatchingArray i.1 R)) := by
    simpa [GoodMatchingTuple, paperMatchingArray, hRp] using hgood
  exact goodMatchingLaw_of_good_paperMatchingTuple hg

lemma goodMatchingTuple_four_of_goodMatchingLaw {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) :
    GoodMatchingTuple (p, R * p) (p, R * p) (p, R * p) (p, R * p) := by
  have hg := GoodMatchingLaw_window_good h
  exact ⟨hg.2, hg.1⟩

lemma goodMatchingTuple_four_of_goodMatchingLaw' {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) :
    GoodMatchingTuple (p, R * p) (p, R * p) (p, R * p) (p, R * p) :=
  goodMatchingTuple_four_of_goodMatchingLaw h

lemma exists_goodMatchingLaw_of_goodMatchingWeight {q : ℕ}
    (w : MatchingIndex q → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hwsum : (∑ i : MatchingIndex q, w i) = 1) {δ : ℝ}
    (hδ1 : 2 * δ < 1)
    (hδ2 : 2 * δ < ((1 - 2 * δ) / 3) ^ 4)
    (hgood : 1 - 2 * δ < goodMatchingWeight w) :
    ∃ i : MatchingIndex q,
      GoodMatchingLaw i.1 (i.2 * i.1⁻¹) ∧ (1 - 2 * δ) / 3 ≤ w i := by
  classical
  obtain ⟨p0, p1, p2, p3, hg, hw⟩ :=
    exists_good_completion_of_good_matching_weight w hw0 hwsum hδ1 hgood
  have hfour := four_copies_good_of_high_weight w hw0 hwsum hδ1 hδ2 hgood hw
  exact ⟨p3, goodMatchingLaw_of_good_four_copies p3 hfour, hw⟩

set_option maxHeartbeats 2000000 in
lemma windowT_insertion_ge_of_matching_decomposition
    {A0 A1 A2 C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hA0 : IsCoupling A0) (hA1 : IsCoupling A1) (hA2 : IsCoupling A2)
    (hw0 : ∀ i, 0 ≤ w i) (hr0 : 0 ≤ r)
    (hI : 0 < r → IsCoupling I)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j * windowT (fourTuple A0 A1 A2 (matchingArray j.1 j.2))
      ≤ windowT (fourTuple A0 A1 A2 C) := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hmix := windowT_update_weighted_sum_finset (L := fourTuple A0 A1 A2 C) (v := 3)
    (s := Finset.univ) (w := W) (A := A) (fun o _ => hW0 o) hWsum
  have hmix' : windowT (fourTuple A0 A1 A2 C)
      = ∑ o : Option (MatchingIndex q), W o *
          windowT (fourTuple A0 A1 A2 (A o)) := by
    have hmix0 : windowT (Function.update (fourTuple A0 A1 A2 C) 3 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
            windowT (Function.update (fourTuple A0 A1 A2 C) 3 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hmix
    rw [hCmix] at hmix0
    simp_rw [fourTuple_update_three] at hmix0
    exact hmix0
  rw [hmix', Fintype.sum_option]
  have hnone0 : 0 ≤ W none * windowT (fourTuple A0 A1 A2 (A none)) := by
    by_cases hr : 0 < r
    · dsimp [W, A]
      apply mul_nonneg hr0
      apply windowT_nonneg
      intro v; fin_cases v <;> simp [fourTuple, hA0, hA1, hA2, hI hr]
    · have hr_eq : r = 0 := le_antisymm (le_of_not_gt hr) hr0
      simp [W, hr_eq]
  have htermnonneg : ∀ i : MatchingIndex q,
      0 ≤ W (some i) * windowT (fourTuple A0 A1 A2 (A (some i))) := by
    intro i
    dsimp [W, A]
    apply mul_nonneg (hw0 i)
    apply windowT_nonneg
    intro v; fin_cases v <;> simp [fourTuple, hA0, hA1, hA2,
      matchingArray_isCoupling i.1 i.2]
  have hsingle : W (some j) * windowT (fourTuple A0 A1 A2 (A (some j)))
      ≤ ∑ i : MatchingIndex q, W (some i) * windowT (fourTuple A0 A1 A2 (A (some i))) :=
    Finset.single_le_sum (fun i _ => htermnonneg i) (Finset.mem_univ j)
  dsimp [W, A] at hsingle
  linarith
set_option maxHeartbeats 2000000 in
lemma windowFunctional_insertion_excess_ge_of_matching_decomposition
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {A0 A1 A2 C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hA0 : IsCoupling A0) (hA1 : IsCoupling A1) (hA2 : IsCoupling A2)
    (hw0 : ∀ i, 0 ≤ w i) (hr0 : 0 ≤ r)
    (hI : 0 < r → IsCoupling I)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j * (windowFunctional (fourTuple A0 A1 A2 (matchingArray j.1 j.2)) - 3)
      ≤ windowFunctional (fourTuple A0 A1 A2 C) - 3 := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hmix := windowFunctional_update_weighted_sum_finset (L := fourTuple A0 A1 A2 C) (v := 3)
    (s := Finset.univ) (w := W) (A := A) (fun o _ => hW0 o) hWsum
  have hmix' : windowFunctional (fourTuple A0 A1 A2 C)
      = ∑ o : Option (MatchingIndex q), W o *
          windowFunctional (fourTuple A0 A1 A2 (A o)) := by
    have hmix0 : windowFunctional (Function.update (fourTuple A0 A1 A2 C) 3 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
            windowFunctional (Function.update (fourTuple A0 A1 A2 C) 3 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hmix
    rw [hCmix] at hmix0
    simp_rw [fourTuple_update_three] at hmix0
    exact hmix0
  have hmixEx : windowFunctional (fourTuple A0 A1 A2 C) - 3
      = ∑ o : Option (MatchingIndex q), W o *
          (windowFunctional (fourTuple A0 A1 A2 (A o)) - 3) := by
    rw [hmix']
    have hthree : (3 : ℝ) = ∑ o : Option (MatchingIndex q), W o * 3 := by
      rw [← Finset.sum_mul, hWsum]
      ring
    calc
      (∑ o : Option (MatchingIndex q), W o *
          windowFunctional (fourTuple A0 A1 A2 (A o))) - 3
          = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple A0 A1 A2 (A o)))
            - (∑ o : Option (MatchingIndex q), W o * 3) := by linarith [hthree]
      _ = ∑ o : Option (MatchingIndex q),
            (W o * windowFunctional (fourTuple A0 A1 A2 (A o)) - W o * 3) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ o : Option (MatchingIndex q), W o *
            (windowFunctional (fourTuple A0 A1 A2 (A o)) - 3) := by
            apply Finset.sum_congr rfl
            intro o _
            ring
  rw [hmixEx, Fintype.sum_option]
  have hnone0 : 0 ≤ W none * (windowFunctional (fourTuple A0 A1 A2 (A none)) - 3) := by
    by_cases hr : 0 < r
    · dsimp [W, A]
      apply mul_nonneg hr0
      have hcouple : ∀ v : Fin 4, IsCoupling (fourTuple A0 A1 A2 I v) := by
        intro v; fin_cases v <;> simp [fourTuple, hA0, hA1, hA2, hI hr]
      have := universal_windowFunctional_ge_three hqodd hq5
        (fourTuple A0 A1 A2 I) hcouple
      linarith
    · have hr_eq : r = 0 := le_antisymm (le_of_not_gt hr) hr0
      simp [W, hr_eq]
  have htermnonneg : ∀ i : MatchingIndex q,
      0 ≤ W (some i) * (windowFunctional (fourTuple A0 A1 A2 (A (some i))) - 3) := by
    intro i
    dsimp [W, A]
    apply mul_nonneg (hw0 i)
    have hcouple : ∀ v : Fin 4, IsCoupling
        (fourTuple A0 A1 A2 (matchingArray i.1 i.2) v) := by
      intro v; fin_cases v <;> simp [fourTuple, hA0, hA1, hA2,
        matchingArray_isCoupling i.1 i.2]
    have := universal_windowFunctional_ge_three hqodd hq5
      (fourTuple A0 A1 A2 (matchingArray i.1 i.2)) hcouple
    linarith
  have hsingle : W (some j) *
      (windowFunctional (fourTuple A0 A1 A2 (A (some j))) - 3)
      ≤ ∑ i : MatchingIndex q, W (some i) *
          (windowFunctional (fourTuple A0 A1 A2 (A (some i))) - 3) :=
    Finset.single_le_sum (fun i _ => htermnonneg i) (Finset.mem_univ j)
  dsimp [W, A] at hsingle
  linarith

lemma weighted_sum_ge_three_prefix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (g : ι → ι → ι → ι → ℝ) (hg : ∀ a b c d, 0 ≤ g a b c d) (j : ι) :
    w j ^ 3 * (∑ o : ι, w o * g j j j o)
      ≤ ∑ o0 : ι, w o0 * (∑ o1 : ι, w o1 *
          (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))) := by
  classical
  have h0 : w j * (∑ o1 : ι, w o1 * (∑ o2 : ι, w o2 *
      (∑ o3 : ι, w o3 * g j o1 o2 o3)))
      ≤ ∑ o0 : ι, w o0 * (∑ o1 : ι, w o1 *
          (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))) := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun o0 : ι => w o0 * (∑ o1 : ι, w o1 *
          (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))))
      (fun o0 _ => mul_nonneg (hw0 o0) (Finset.sum_nonneg (fun o1 _ =>
        mul_nonneg (hw0 o1) (Finset.sum_nonneg (fun o2 _ =>
          mul_nonneg (hw0 o2) (Finset.sum_nonneg (fun o3 _ =>
            mul_nonneg (hw0 o3) (hg o0 o1 o2 o3))))))))
      (Finset.mem_univ j)
  have h1 : w j * (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g j j o2 o3))
      ≤ ∑ o1 : ι, w o1 * (∑ o2 : ι, w o2 *
          (∑ o3 : ι, w o3 * g j o1 o2 o3)) := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun o1 : ι => w o1 * (∑ o2 : ι, w o2 *
          (∑ o3 : ι, w o3 * g j o1 o2 o3)))
      (fun o1 _ => mul_nonneg (hw0 o1) (Finset.sum_nonneg (fun o2 _ =>
        mul_nonneg (hw0 o2) (Finset.sum_nonneg (fun o3 _ =>
          mul_nonneg (hw0 o3) (hg j o1 o2 o3))))))
      (Finset.mem_univ j)
  have h2 : w j * (∑ o3 : ι, w o3 * g j j j o3)
      ≤ ∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g j j o2 o3) := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun o2 : ι => w o2 * (∑ o3 : ι, w o3 * g j j o2 o3))
      (fun o2 _ => mul_nonneg (hw0 o2) (Finset.sum_nonneg (fun o3 _ =>
        mul_nonneg (hw0 o3) (hg j j o2 o3))))
      (Finset.mem_univ j)
  have h1' : w j ^ 2 * (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g j j o2 o3))
      ≤ w j * (∑ o1 : ι, w o1 * (∑ o2 : ι, w o2 *
          (∑ o3 : ι, w o3 * g j o1 o2 o3))) := by
    have := mul_le_mul_of_nonneg_left h1 (hw0 j)
    calc
      w j ^ 2 * (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g j j o2 o3))
          = w j * (w j * (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g j j o2 o3))) := by ring
      _ ≤ w j * (∑ o1 : ι, w o1 * (∑ o2 : ι, w o2 *
          (∑ o3 : ι, w o3 * g j o1 o2 o3))) := this
  have h2' : w j ^ 3 * (∑ o3 : ι, w o3 * g j j j o3)
      ≤ w j ^ 2 * (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g j j o2 o3)) := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ w j ^ 2)
    calc
      w j ^ 3 * (∑ o3 : ι, w o3 * g j j j o3)
          = w j ^ 2 * (w j * (∑ o3 : ι, w o3 * g j j j o3)) := by ring
      _ ≤ w j ^ 2 * (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g j j o2 o3)) := this
  exact le_trans h2' (le_trans h1' (le_trans h0 le_rfl))

set_option maxHeartbeats 2000000 in
lemma windowT_three_copies_insertion_le
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hr0 : 0 ≤ r) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j ^ 3 * windowT (fourTuple (matchingArray j.1 j.2)
      (matchingArray j.1 j.2) (matchingArray j.1 j.2) C)
      ≤ windowT (fourTuple C C C C) := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hAcouple : ∀ o : Option (MatchingIndex q), IsCoupling (A o) := by
    intro o; cases o with
    | none => exact hI
    | some i => exact matchingArray_isCoupling i.1 i.2
  have hTnonneg : ∀ a b c d : Option (MatchingIndex q),
      0 ≤ windowT (fourTuple (A a) (A b) (A c) (A d)) := by
    intro a b c d
    apply windowT_nonneg
    intro v; fin_cases v <;> simp [fourTuple, hAcouple]
  have hgen := weighted_sum_ge_three_prefix W hW0
    (fun a b c d => windowT (fourTuple (A a) (A b) (A c) (A d))) hTnonneg (some j)
  have hinner : (∑ o : Option (MatchingIndex q), W o *
      windowT (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o)))
      = windowT (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) := by
    have hh := windowT_update_weighted_sum_finset
      (L := fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) C) (v := 3) (s := Finset.univ)
      (w := W) (A := A) (fun o _ => hW0 o) hWsum
    have hh0 : windowT (Function.update (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) 3 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
          windowT (Function.update (fourTuple (matchingArray j.1 j.2)
            (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) 3 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hh
    rw [hCmix] at hh0
    simp_rw [fourTuple_update_three] at hh0
    exact hh0.symm
  have hWident := windowT_fourTuple_weighted_sum (w := W) hW0 hWsum (A := A)
  have hWident' : windowT (fourTuple C C C C)
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hWident
    change windowT (fourTuple Cmix Cmix Cmix Cmix) =
      ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) at h
    rw [hCmix] at h
    exact h
  have hfac : (∑ o0 : Option (MatchingIndex q), W o0 *
      (∑ o1 : Option (MatchingIndex q), W o1 *
        (∑ o2 : Option (MatchingIndex q), W o2 *
          (∑ o3 : Option (MatchingIndex q), W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3))))))
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o0 _
    apply Finset.sum_congr rfl; intro o1 _
    apply Finset.sum_congr rfl; intro o2 _
    apply Finset.sum_congr rfl; intro o3 _
    ring
  have hgen' : w j ^ 3 * windowT (fourTuple (matchingArray j.1 j.2)
      (matchingArray j.1 j.2) (matchingArray j.1 j.2) C)
      ≤ ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hgen
    dsimp [W, A] at h
    rw [hinner] at h
    rwa [hfac] at h
  exact le_trans hgen' (le_of_eq hWident'.symm)
set_option maxHeartbeats 2000000 in
lemma windowFunctional_three_copies_insertion_le
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hr0 : 0 ≤ r) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j ^ 3 * (windowFunctional (fourTuple (matchingArray j.1 j.2)
      (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) - 3)
      ≤ windowFunctional (fourTuple C C C C) - 3 := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hAcouple : ∀ o : Option (MatchingIndex q), IsCoupling (A o) := by
    intro o; cases o with
    | none => exact hI
    | some i => exact matchingArray_isCoupling i.1 i.2
  have hEnonneg : ∀ a b c d : Option (MatchingIndex q),
      0 ≤ windowFunctional (fourTuple (A a) (A b) (A c) (A d)) - 3 := by
    intro a b c d
    have := universal_windowFunctional_ge_three hqodd hq5
      (fourTuple (A a) (A b) (A c) (A d))
      (fun v => by fin_cases v <;> simp [fourTuple, hAcouple])
    linarith
  have hgen := weighted_sum_ge_three_prefix W hW0
    (fun a b c d => windowFunctional (fourTuple (A a) (A b) (A c) (A d)) - 3)
    hEnonneg (some j)
  have hinnerF : windowFunctional (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C)
      = (∑ o : Option (MatchingIndex q), W o *
      windowFunctional (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o))) := by
    have hh := windowFunctional_update_weighted_sum_finset
      (L := fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) C) (v := 3) (s := Finset.univ)
      (w := W) (A := A) (fun o _ => hW0 o) hWsum
    have hh0 : windowFunctional (Function.update (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) 3 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
          windowFunctional (Function.update (fourTuple (matchingArray j.1 j.2)
            (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) 3 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hh
    rw [hCmix] at hh0
    simp_rw [fourTuple_update_three] at hh0
    exact hh0
  have hinner : (∑ o : Option (MatchingIndex q), W o *
      (windowFunctional (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o)) - 3))
      = windowFunctional (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) - 3 := by
    rw [hinnerF]
    have hthree : (3 : ℝ) = ∑ o : Option (MatchingIndex q), W o * 3 := by
      rw [← Finset.sum_mul, hWsum]
      ring
    calc
      (∑ o : Option (MatchingIndex q), W o *
        (windowFunctional (fourTuple (matchingArray j.1 j.2)
          (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o)) - 3))
          = ∑ o : Option (MatchingIndex q),
              (W o * windowFunctional (fourTuple (matchingArray j.1 j.2)
                (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o))
                - W o * 3) := by
              apply Finset.sum_congr rfl
              intro o _
              ring
      _ = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple (matchingArray j.1 j.2)
                (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o)))
            - (∑ o : Option (MatchingIndex q), W o * 3) := by
              rw [Finset.sum_sub_distrib]
      _ = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple (matchingArray j.1 j.2)
                (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o))) - 3 := by
              linarith [hthree]
  have hWident := windowFunctional_fourTuple_weighted_sum (w := W) hW0 hWsum (A := A)
  have hWident' : windowFunctional (fourTuple C C C C)
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hWident
    change windowFunctional (fourTuple Cmix Cmix Cmix Cmix) =
      ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) at h
    rw [hCmix] at h
    exact h
  have hfacE : (∑ o0 : Option (MatchingIndex q), W o0 *
      (∑ o1 : Option (MatchingIndex q), W o1 *
        (∑ o2 : Option (MatchingIndex q), W o2 *
          (∑ o3 : Option (MatchingIndex q), W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3)))))
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o0 _
    apply Finset.sum_congr rfl; intro o1 _
    apply Finset.sum_congr rfl; intro o2 _
    apply Finset.sum_congr rfl; intro o3 _
    ring
  have hprod1 : (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
      ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
        W o0 * W o1 * W o2 * W o3) = 1 := by
    have h3 : ∀ o0 o1 o2 : Option (MatchingIndex q),
        (∑ o3 : Option (MatchingIndex q), W o0 * W o1 * W o2 * W o3)
          = W o0 * W o1 * W o2 := by
      intro o0 o1 o2
      rw [← Finset.mul_sum]
      simp [hWsum]
    have h2 : ∀ o0 o1 : Option (MatchingIndex q),
        (∑ o2 : Option (MatchingIndex q), W o0 * W o1 * W o2)
          = W o0 * W o1 := by
      intro o0 o1
      rw [← Finset.mul_sum]
      simp [hWsum]
    have h1 : ∀ o0 : Option (MatchingIndex q),
        (∑ o1 : Option (MatchingIndex q), W o0 * W o1) = W o0 := by
      intro o0
      rw [← Finset.mul_sum]
      simp [hWsum]
    calc
      (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3)
          = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), W o0 * W o1 * W o2 := by simp_rw [h3]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              W o0 * W o1 := by simp_rw [h2]
      _ = ∑ o0 : Option (MatchingIndex q), W o0 := by simp_rw [h1]
      _ = 1 := hWsum
  have hWidentEx : windowFunctional (fourTuple C C C C) - 3
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    have hmul3 : (∑ o0 : Option (MatchingIndex q),
        ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 * 3) = 3 := by
      simp_rw [← Finset.sum_mul]
      rw [hprod1]
      ring
    calc
      windowFunctional (fourTuple C C C C) - 3
          = (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3))) - 3 := by
              rw [hWident']
      _ = (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)))
            - (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 * 3) := by rw [hmul3]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
            ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
              (W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3))
                - W o0 * W o1 * W o2 * W o3 * 3) := by
              simp_rw [Finset.sum_sub_distrib]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
            ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
              W o0 * W o1 * W o2 * W o3 *
                (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
              apply Finset.sum_congr rfl; intro o0 _
              apply Finset.sum_congr rfl; intro o1 _
              apply Finset.sum_congr rfl; intro o2 _
              apply Finset.sum_congr rfl; intro o3 _
              ring
  have hgen' : w j ^ 3 * (windowFunctional (fourTuple (matchingArray j.1 j.2)
      (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) - 3)
      ≤ ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    have h := hgen
    dsimp [W, A] at h
    rw [hinner] at h
    rwa [hfacE] at h
  exact le_trans hgen' (le_of_eq hWidentEx.symm)

lemma three_copies_insertion_bounds_of_high_weight
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r εT εE c : ℝ}
    (hC : IsCoupling C) (hI : IsCoupling I) (hr0 : 0 ≤ r)
    (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) (hc : 0 < c) (hcj : c ≤ w j)
    (hT : windowT (fourTuple C C C C) < εT)
    (hE : windowFunctional (fourTuple C C C C) - 3 < εE) :
    windowT (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) < εT / c ^ 3
      ∧ windowFunctional (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) - 3 < εE / c ^ 3 := by
  have hTineq := windowT_three_copies_insertion_le hI hr0 hw0 hsum heq j
  have hEineq := windowFunctional_three_copies_insertion_le hqodd hq5 hI hr0 hw0 hsum heq j
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  have hwpow : c ^ 3 ≤ w j ^ 3 := pow_le_pow_left₀ (le_of_lt hc) hcj 3
  have hTnonneg : 0 ≤ windowT (fourTuple (matchingArray j.1 j.2)
      (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) := by
    apply windowT_nonneg
    intro v; fin_cases v <;> simp [fourTuple, matchingArray_isCoupling j.1 j.2, hC]
  have hTle : c ^ 3 * windowT (fourTuple (matchingArray j.1 j.2)
      (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) < εT := by
    calc
      c ^ 3 * _ ≤ w j ^ 3 * _ := mul_le_mul_of_nonneg_right hwpow hTnonneg
      _ ≤ windowT (fourTuple C C C C) := hTineq
      _ < εT := hT
  have hEnonneg : 0 ≤ windowFunctional (fourTuple (matchingArray j.1 j.2)
      (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) - 3 := by
    have hcpl : ∀ v : Fin 4, IsCoupling (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C v) := by
      intro v; fin_cases v <;> simp [fourTuple, matchingArray_isCoupling j.1 j.2, hC]
    have := universal_windowFunctional_ge_three hqodd hq5
      (fourTuple (matchingArray j.1 j.2)
        (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) hcpl
    linarith
  have hEle : c ^ 3 * (windowFunctional (fourTuple (matchingArray j.1 j.2)
      (matchingArray j.1 j.2) (matchingArray j.1 j.2) C) - 3) < εE := by
    calc
      c ^ 3 * _ ≤ w j ^ 3 * _ := mul_le_mul_of_nonneg_right hwpow hEnonneg
      _ ≤ windowFunctional (fourTuple C C C C) - 3 := hEineq
      _ < εE := hE
  constructor
  · rw [lt_div_iff₀ hc3]
    linarith
  · rw [lt_div_iff₀ hc3]
    linarith

lemma goodMatchingWeight_nonneg {q : ℕ} (w : MatchingIndex q → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) : 0 ≤ goodMatchingWeight w := by
  classical
  unfold goodMatchingWeight
  apply Finset.sum_nonneg; intro p0 _
  apply Finset.sum_nonneg; intro p1 _
  apply Finset.sum_nonneg; intro p2 _
  apply Finset.sum_nonneg; intro p3 _
  by_cases hG : GoodMatchingTuple p0 p1 p2 p3
  · simp [hG]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw0 p0) (hw0 p1)) (hw0 p2)) (hw0 p3)
  · simp [hG]

lemma badMatchingWeight_nonneg {q : ℕ} (w : MatchingIndex q → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) : 0 ≤ badMatchingWeight w := by
  classical
  unfold badMatchingWeight
  apply Finset.sum_nonneg; intro p0 _
  apply Finset.sum_nonneg; intro p1 _
  apply Finset.sum_nonneg; intro p2 _
  apply Finset.sum_nonneg; intro p3 _
  by_cases hG : GoodMatchingTuple p0 p1 p2 p3
  · simp [hG]
  · simp [hG]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw0 p0) (hw0 p1)) (hw0 p2)) (hw0 p3)

lemma goodMatchingWeight_le_one {q : ℕ} (w : MatchingIndex q → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hwsum : (∑ i : MatchingIndex q, w i) = 1) :
    goodMatchingWeight w ≤ 1 := by
  have hpart := goodMatchingWeight_add_badMatchingWeight w hwsum
  have hbad := badMatchingWeight_nonneg w hw0
  linarith

lemma weighted_sum_ge_three_suffix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (g : ι → ι → ι → ι → ℝ) (hg : ∀ a b c d, 0 ≤ g a b c d) (j : ι) :
    w j ^ 3 * (∑ o : ι, w o * g o j j j)
      ≤ ∑ o0 : ι, w o0 * (∑ o1 : ι, w o1 *
          (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))) := by
  classical
  have ho0 : ∀ o0 : ι, w j ^ 3 * g o0 j j j
      ≤ ∑ o1 : ι, w o1 * (∑ o2 : ι, w o2 *
          (∑ o3 : ι, w o3 * g o0 o1 o2 o3)) := by
    intro o0
    have h1 : w j * (∑ o2 : ι, w o2 *
        (∑ o3 : ι, w o3 * g o0 j o2 o3))
        ≤ ∑ o1 : ι, w o1 * (∑ o2 : ι, w o2 *
            (∑ o3 : ι, w o3 * g o0 o1 o2 o3)) := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun o1 : ι => w o1 * (∑ o2 : ι, w o2 *
            (∑ o3 : ι, w o3 * g o0 o1 o2 o3)))
        (fun o1 _ => mul_nonneg (hw0 o1) (Finset.sum_nonneg (fun o2 _ =>
          mul_nonneg (hw0 o2) (Finset.sum_nonneg (fun o3 _ =>
            mul_nonneg (hw0 o3) (hg o0 o1 o2 o3))))))
        (Finset.mem_univ j)
    have h2 : w j * (∑ o3 : ι, w o3 * g o0 j j o3)
        ≤ ∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 j o2 o3) := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun o2 : ι => w o2 * (∑ o3 : ι, w o3 * g o0 j o2 o3))
        (fun o2 _ => mul_nonneg (hw0 o2) (Finset.sum_nonneg (fun o3 _ =>
          mul_nonneg (hw0 o3) (hg o0 j o2 o3))))
        (Finset.mem_univ j)
    have h3 : w j * g o0 j j j
        ≤ ∑ o3 : ι, w o3 * g o0 j j o3 := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun o3 : ι => w o3 * g o0 j j o3)
        (fun o3 _ => mul_nonneg (hw0 o3) (hg o0 j j o3))
        (Finset.mem_univ j)
    have h2' : w j ^ 2 * (∑ o3 : ι, w o3 * g o0 j j o3)
        ≤ w j * (∑ o2 : ι, w o2 *
            (∑ o3 : ι, w o3 * g o0 j o2 o3)) := by
      have := mul_le_mul_of_nonneg_left h2 (hw0 j)
      calc
        w j ^ 2 * (∑ o3 : ι, w o3 * g o0 j j o3)
            = w j * (w j * (∑ o3 : ι, w o3 * g o0 j j o3)) := by ring
        _ ≤ _ := this
    have h3' : w j ^ 3 * g o0 j j j
        ≤ w j ^ 2 * (∑ o3 : ι, w o3 * g o0 j j o3) := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ w j ^ 2)
      calc
        w j ^ 3 * g o0 j j j
            = w j ^ 2 * (w j * g o0 j j j) := by ring
        _ ≤ _ := this
    exact le_trans h3' (le_trans h2' h1)
  calc
    w j ^ 3 * (∑ o : ι, w o * g o j j j)
        = ∑ o0 : ι, w o0 * (w j ^ 3 * g o0 j j j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro o0 _; ring
    _ ≤ ∑ o0 : ι, w o0 * (∑ o1 : ι, w o1 * (∑ o2 : ι, w o2 *
          (∑ o3 : ι, w o3 * g o0 o1 o2 o3))) := by
          apply Finset.sum_le_sum; intro o0 _
          exact mul_le_mul_of_nonneg_left (ho0 o0) (hw0 o0)
set_option maxHeartbeats 2000000 in
lemma windowT_three_copies_insertion_zero_le
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hr0 : 0 ≤ r) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j ^ 3 * windowT (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2))
      ≤ windowT (fourTuple C C C C) := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hAcouple : ∀ o : Option (MatchingIndex q), IsCoupling (A o) := by
    intro o; cases o with
    | none => exact hI
    | some i => exact matchingArray_isCoupling i.1 i.2
  have hTnonneg : ∀ a b c d : Option (MatchingIndex q),
      0 ≤ windowT (fourTuple (A a) (A b) (A c) (A d)) := by
    intro a b c d
    apply windowT_nonneg
    intro v; fin_cases v <;> simp [fourTuple, hAcouple]
  have hgen := weighted_sum_ge_three_suffix W hW0
    (fun a b c d => windowT (fourTuple (A a) (A b) (A c) (A d))) hTnonneg (some j)
  have hinner : (∑ o : Option (MatchingIndex q), W o *
      windowT (fourTuple (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)))
      = windowT (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) := by
    have hh := windowT_update_weighted_sum_finset
      (L := fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) (v := 0) (s := Finset.univ)
      (w := W) (A := A) (fun o _ => hW0 o) hWsum
    have hh0 : windowT (Function.update (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) 0 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
          windowT (Function.update (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) 0 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hh
    rw [hCmix] at hh0
    simp_rw [fourTuple_update_zero] at hh0
    exact hh0.symm
  have hWident := windowT_fourTuple_weighted_sum (w := W) hW0 hWsum (A := A)
  have hWident' : windowT (fourTuple C C C C)
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hWident
    change windowT (fourTuple Cmix Cmix Cmix Cmix) =
      ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) at h
    rw [hCmix] at h
    exact h
  have hfac : (∑ o0 : Option (MatchingIndex q), W o0 *
      (∑ o1 : Option (MatchingIndex q), W o1 *
        (∑ o2 : Option (MatchingIndex q), W o2 *
          (∑ o3 : Option (MatchingIndex q), W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3))))))
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o0 _
    apply Finset.sum_congr rfl; intro o1 _
    apply Finset.sum_congr rfl; intro o2 _
    apply Finset.sum_congr rfl; intro o3 _
    ring
  have hgen' : w j ^ 3 * windowT (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2))
      ≤ ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hgen
    dsimp [W, A] at h
    rw [hinner] at h
    rwa [hfac] at h
  exact le_trans hgen' (le_of_eq hWident'.symm)

set_option maxHeartbeats 2000000 in
lemma windowFunctional_three_copies_insertion_zero_le
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hr0 : 0 ≤ r) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j ^ 3 * (windowFunctional (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3)
      ≤ windowFunctional (fourTuple C C C C) - 3 := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hAcouple : ∀ o : Option (MatchingIndex q), IsCoupling (A o) := by
    intro o; cases o with
    | none => exact hI
    | some i => exact matchingArray_isCoupling i.1 i.2
  have hEnonneg : ∀ a b c d : Option (MatchingIndex q),
      0 ≤ windowFunctional (fourTuple (A a) (A b) (A c) (A d)) - 3 := by
    intro a b c d
    have := universal_windowFunctional_ge_three hqodd hq5
      (fourTuple (A a) (A b) (A c) (A d))
      (fun v => by fin_cases v <;> simp [fourTuple, hAcouple])
    linarith
  have hgen := weighted_sum_ge_three_suffix W hW0
    (fun a b c d => windowFunctional (fourTuple (A a) (A b) (A c) (A d)) - 3)
    hEnonneg (some j)
  have hinnerF : windowFunctional (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2))
      = (∑ o : Option (MatchingIndex q), W o *
      windowFunctional (fourTuple (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2))) := by
    have hh := windowFunctional_update_weighted_sum_finset
      (L := fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) (v := 0) (s := Finset.univ)
      (w := W) (A := A) (fun o _ => hW0 o) hWsum
    have hh0 : windowFunctional (Function.update (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) 0 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
          windowFunctional (Function.update (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) 0 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hh
    rw [hCmix] at hh0
    simp_rw [fourTuple_update_zero] at hh0
    exact hh0
  have hinner : (∑ o : Option (MatchingIndex q), W o *
      (windowFunctional (fourTuple (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3))
      = windowFunctional (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3 := by
    rw [hinnerF]
    have hthree : (3 : ℝ) = ∑ o : Option (MatchingIndex q), W o * 3 := by
      rw [← Finset.sum_mul, hWsum]
      ring
    calc
      (∑ o : Option (MatchingIndex q), W o *
        (windowFunctional (fourTuple (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3))
          = ∑ o : Option (MatchingIndex q),
              (W o * windowFunctional (fourTuple (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2))
                - W o * 3) := by
              apply Finset.sum_congr rfl
              intro o _
              ring
      _ = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)))
            - (∑ o : Option (MatchingIndex q), W o * 3) := by
              rw [Finset.sum_sub_distrib]
      _ = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2))) - 3 := by
              linarith [hthree]
  have hWident := windowFunctional_fourTuple_weighted_sum (w := W) hW0 hWsum (A := A)
  have hWident' : windowFunctional (fourTuple C C C C)
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hWident
    change windowFunctional (fourTuple Cmix Cmix Cmix Cmix) =
      ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) at h
    rw [hCmix] at h
    exact h
  have hfacE : (∑ o0 : Option (MatchingIndex q), W o0 *
      (∑ o1 : Option (MatchingIndex q), W o1 *
        (∑ o2 : Option (MatchingIndex q), W o2 *
          (∑ o3 : Option (MatchingIndex q), W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3)))))
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o0 _
    apply Finset.sum_congr rfl; intro o1 _
    apply Finset.sum_congr rfl; intro o2 _
    apply Finset.sum_congr rfl; intro o3 _
    ring
  have hprod1 : (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
      ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
        W o0 * W o1 * W o2 * W o3) = 1 := by
    have h3 : ∀ o0 o1 o2 : Option (MatchingIndex q),
        (∑ o3 : Option (MatchingIndex q), W o0 * W o1 * W o2 * W o3)
          = W o0 * W o1 * W o2 := by
      intro o0 o1 o2
      rw [← Finset.mul_sum]
      simp [hWsum]
    have h2 : ∀ o0 o1 : Option (MatchingIndex q),
        (∑ o2 : Option (MatchingIndex q), W o0 * W o1 * W o2)
          = W o0 * W o1 := by
      intro o0 o1
      rw [← Finset.mul_sum]
      simp [hWsum]
    have h1 : ∀ o0 : Option (MatchingIndex q),
        (∑ o1 : Option (MatchingIndex q), W o0 * W o1) = W o0 := by
      intro o0
      rw [← Finset.mul_sum]
      simp [hWsum]
    calc
      (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3)
          = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), W o0 * W o1 * W o2 := by simp_rw [h3]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              W o0 * W o1 := by simp_rw [h2]
      _ = ∑ o0 : Option (MatchingIndex q), W o0 := by simp_rw [h1]
      _ = 1 := hWsum
  have hWidentEx : windowFunctional (fourTuple C C C C) - 3
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    have hmul3 : (∑ o0 : Option (MatchingIndex q),
        ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 * 3) = 3 := by
      simp_rw [← Finset.sum_mul]
      rw [hprod1]
      ring
    calc
      windowFunctional (fourTuple C C C C) - 3
          = (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3))) - 3 := by
              rw [hWident']
      _ = (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)))
            - (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 * 3) := by rw [hmul3]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
            ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
              (W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3))
                - W o0 * W o1 * W o2 * W o3 * 3) := by
              simp_rw [Finset.sum_sub_distrib]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
            ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
              W o0 * W o1 * W o2 * W o3 *
                (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
              apply Finset.sum_congr rfl; intro o0 _
              apply Finset.sum_congr rfl; intro o1 _
              apply Finset.sum_congr rfl; intro o2 _
              apply Finset.sum_congr rfl; intro o3 _
              ring
  have hgen' : w j ^ 3 * (windowFunctional (fourTuple C (matchingArray j.1 j.2) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3)
      ≤ ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    have h := hgen
    dsimp [W, A] at h
    rw [hinner] at h
    rwa [hfacE] at h
  exact le_trans hgen' (le_of_eq hWidentEx.symm)


lemma weighted_sum_ge_three_middle_one {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (g : ι → ι → ι → ι → ℝ) (hg : ∀ a b c d, 0 ≤ g a b c d) (j : ι) :
    w j ^ 3 * (∑ o : ι, w o * g j o j j)
      ≤ ∑ o0 : ι, w o0 * (∑ o1 : ι, w o1 *
          (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))) := by
  classical
  let H : ι → ℝ := fun o0 => ∑ o1 : ι, w o1 *
    (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))
  let K : ι → ι → ℝ := fun o0 o1 =>
    ∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3)
  let S : ι → ι → ι → ℝ := fun o0 o1 o2 =>
    ∑ o3 : ι, w o3 * g o0 o1 o2 o3
  have hK : ∀ o1 : ι, w j ^ 2 * g j o1 j j ≤ K j o1 := by
    intro o1
    have hS : w j * g j o1 j j ≤ S j o1 j := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun o3 : ι => w o3 * g j o1 j o3)
        (fun o3 _ => mul_nonneg (hw0 o3) (hg j o1 j o3))
        (Finset.mem_univ j)
    have hKsel : w j * S j o1 j ≤ K j o1 := by
      apply Finset.single_le_sum (s := Finset.univ)
        (f := fun o2 : ι => w o2 * S j o1 o2)
      · intro o2 _
        apply mul_nonneg (hw0 o2)
        dsimp [S]
        exact Finset.sum_nonneg (fun o3 _ => mul_nonneg (hw0 o3) (hg j o1 o2 o3))
      · exact Finset.mem_univ j
    calc
      w j ^ 2 * g j o1 j j = w j * (w j * g j o1 j j) := by ring
      _ ≤ w j * S j o1 j := mul_le_mul_of_nonneg_left hS (hw0 j)
      _ ≤ K j o1 := hKsel
  have hH : w j ^ 2 * (∑ o1 : ι, w o1 * g j o1 j j) ≤ H j := by
    calc
      w j ^ 2 * (∑ o1 : ι, w o1 * g j o1 j j)
          = ∑ o1 : ι, w o1 * (w j ^ 2 * g j o1 j j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro o1 _; ring
      _ ≤ ∑ o1 : ι, w o1 * K j o1 := by
            apply Finset.sum_le_sum; intro o1 _
            exact mul_le_mul_of_nonneg_left (hK o1) (hw0 o1)
      _ = H j := rfl
  have hH0 : ∀ o0 : ι, 0 ≤ H o0 := by
    intro o0
    dsimp [H]
    apply Finset.sum_nonneg; intro o1 _
    apply mul_nonneg (hw0 o1)
    apply Finset.sum_nonneg; intro o2 _
    apply mul_nonneg (hw0 o2)
    apply Finset.sum_nonneg; intro o3 _
    exact mul_nonneg (hw0 o3) (hg o0 o1 o2 o3)
  have hA : w j * H j ≤ ∑ o0 : ι, w o0 * H o0 := by
    exact Finset.single_le_sum (fun o0 _ => mul_nonneg (hw0 o0) (hH0 o0))
      (Finset.mem_univ j)
  calc
    w j ^ 3 * (∑ o : ι, w o * g j o j j)
        = w j * (w j ^ 2 * (∑ o1 : ι, w o1 * g j o1 j j)) := by ring
    _ ≤ w j * H j := mul_le_mul_of_nonneg_left hH (hw0 j)
    _ ≤ ∑ o0 : ι, w o0 * H o0 := hA
    _ = ∑ o0 : ι, w o0 * (∑ o1 : ι, w o1 *
          (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))) := by
        rfl

lemma weighted_sum_ge_three_middle_two {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (g : ι → ι → ι → ι → ℝ) (hg : ∀ a b c d, 0 ≤ g a b c d) (j : ι) :
    w j ^ 3 * (∑ o : ι, w o * g j j o j)
      ≤ ∑ o0 : ι, w o0 * (∑ o1 : ι, w o1 *
          (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))) := by
  classical
  let H : ι → ℝ := fun o0 => ∑ o1 : ι, w o1 *
    (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))
  let K : ι → ι → ℝ := fun o0 o1 =>
    ∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3)
  let S : ι → ι → ι → ℝ := fun o0 o1 o2 =>
    ∑ o3 : ι, w o3 * g o0 o1 o2 o3
  have hS : ∀ o2 : ι, w j * g j j o2 j ≤ S j j o2 := by
    intro o2
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun o3 : ι => w o3 * g j j o2 o3)
      (fun o3 _ => mul_nonneg (hw0 o3) (hg j j o2 o3))
      (Finset.mem_univ j)
  have hK : w j * (∑ o2 : ι, w o2 * g j j o2 j) ≤ K j j := by
    calc
      w j * (∑ o2 : ι, w o2 * g j j o2 j)
          = ∑ o2 : ι, w o2 * (w j * g j j o2 j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro o2 _; ring
      _ ≤ ∑ o2 : ι, w o2 * S j j o2 := by
            apply Finset.sum_le_sum; intro o2 _
            exact mul_le_mul_of_nonneg_left (hS o2) (hw0 o2)
      _ = K j j := rfl
  have hH : w j * K j j ≤ H j := by
    apply Finset.single_le_sum (s := Finset.univ)
      (f := fun o1 : ι => w o1 * K j o1)
    · intro o1 _
      apply mul_nonneg (hw0 o1)
      dsimp [K]
      apply Finset.sum_nonneg; intro o2 _
      apply mul_nonneg (hw0 o2)
      exact Finset.sum_nonneg (fun o3 _ => mul_nonneg (hw0 o3) (hg j o1 o2 o3))
    · exact Finset.mem_univ j
  have hH0 : ∀ o0 : ι, 0 ≤ H o0 := by
    intro o0
    dsimp [H]
    apply Finset.sum_nonneg; intro o1 _
    apply mul_nonneg (hw0 o1)
    apply Finset.sum_nonneg; intro o2 _
    apply mul_nonneg (hw0 o2)
    exact Finset.sum_nonneg (fun o3 _ => mul_nonneg (hw0 o3) (hg o0 o1 o2 o3))
  have hA : w j * H j ≤ ∑ o0 : ι, w o0 * H o0 := by
    exact Finset.single_le_sum (fun o0 _ => mul_nonneg (hw0 o0) (hH0 o0))
      (Finset.mem_univ j)
  calc
    w j ^ 3 * (∑ o : ι, w o * g j j o j)
        = w j ^ 2 * (w j * (∑ o : ι, w o * g j j o j)) := by ring
    _ ≤ w j ^ 2 * K j j := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = w j * (w j * K j j) := by ring
    _ ≤ w j * H j := mul_le_mul_of_nonneg_left hH (hw0 j)
    _ ≤ ∑ o0 : ι, w o0 * H o0 := hA
    _ = ∑ o0 : ι, w o0 * (∑ o1 : ι, w o1 *
          (∑ o2 : ι, w o2 * (∑ o3 : ι, w o3 * g o0 o1 o2 o3))) := by rfl
set_option maxHeartbeats 2000000 in
lemma windowT_three_copies_insertion_one_le
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hr0 : 0 ≤ r) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j ^ 3 * windowT (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2))
      ≤ windowT (fourTuple C C C C) := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hAcouple : ∀ o : Option (MatchingIndex q), IsCoupling (A o) := by
    intro o; cases o with
    | none => exact hI
    | some i => exact matchingArray_isCoupling i.1 i.2
  have hTnonneg : ∀ a b c d : Option (MatchingIndex q),
      0 ≤ windowT (fourTuple (A a) (A b) (A c) (A d)) := by
    intro a b c d
    apply windowT_nonneg
    intro v; fin_cases v <;> simp [fourTuple, hAcouple]
  have hgen := weighted_sum_ge_three_middle_one W hW0
    (fun a b c d => windowT (fourTuple (A a) (A b) (A c) (A d))) hTnonneg (some j)
  have hinner : (∑ o : Option (MatchingIndex q), W o *
      windowT (fourTuple (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2)))
      = windowT (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) := by
    have hh := windowT_update_weighted_sum_finset
      (L := fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) (v := 1) (s := Finset.univ)
      (w := W) (A := A) (fun o _ => hW0 o) hWsum
    have hh0 : windowT (Function.update (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) 1 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
          windowT (Function.update (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) 1 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hh
    rw [hCmix] at hh0
    simp_rw [fourTuple_update_one] at hh0
    exact hh0.symm
  have hWident := windowT_fourTuple_weighted_sum (w := W) hW0 hWsum (A := A)
  have hWident' : windowT (fourTuple C C C C)
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hWident
    change windowT (fourTuple Cmix Cmix Cmix Cmix) =
      ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) at h
    rw [hCmix] at h
    exact h
  have hfac : (∑ o0 : Option (MatchingIndex q), W o0 *
      (∑ o1 : Option (MatchingIndex q), W o1 *
        (∑ o2 : Option (MatchingIndex q), W o2 *
          (∑ o3 : Option (MatchingIndex q), W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3))))))
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o0 _
    apply Finset.sum_congr rfl; intro o1 _
    apply Finset.sum_congr rfl; intro o2 _
    apply Finset.sum_congr rfl; intro o3 _
    ring
  have hgen' : w j ^ 3 * windowT (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2))
      ≤ ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hgen
    dsimp [W, A] at h
    rw [hinner] at h
    rwa [hfac] at h
  exact le_trans hgen' (le_of_eq hWident'.symm)

set_option maxHeartbeats 2000000 in
lemma windowFunctional_three_copies_insertion_one_le
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hr0 : 0 ≤ r) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j ^ 3 * (windowFunctional (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3)
      ≤ windowFunctional (fourTuple C C C C) - 3 := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hAcouple : ∀ o : Option (MatchingIndex q), IsCoupling (A o) := by
    intro o; cases o with
    | none => exact hI
    | some i => exact matchingArray_isCoupling i.1 i.2
  have hEnonneg : ∀ a b c d : Option (MatchingIndex q),
      0 ≤ windowFunctional (fourTuple (A a) (A b) (A c) (A d)) - 3 := by
    intro a b c d
    have := universal_windowFunctional_ge_three hqodd hq5
      (fourTuple (A a) (A b) (A c) (A d))
      (fun v => by fin_cases v <;> simp [fourTuple, hAcouple])
    linarith
  have hgen := weighted_sum_ge_three_middle_one W hW0
    (fun a b c d => windowFunctional (fourTuple (A a) (A b) (A c) (A d)) - 3)
    hEnonneg (some j)
  have hinnerF : windowFunctional (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2))
      = (∑ o : Option (MatchingIndex q), W o *
      windowFunctional (fourTuple (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2))) := by
    have hh := windowFunctional_update_weighted_sum_finset
      (L := fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) (v := 1) (s := Finset.univ)
      (w := W) (A := A) (fun o _ => hW0 o) hWsum
    have hh0 : windowFunctional (Function.update (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) 1 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
          windowFunctional (Function.update (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) 1 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hh
    rw [hCmix] at hh0
    simp_rw [fourTuple_update_one] at hh0
    exact hh0
  have hinner : (∑ o : Option (MatchingIndex q), W o *
      (windowFunctional (fourTuple (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3))
      = windowFunctional (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3 := by
    rw [hinnerF]
    have hthree : (3 : ℝ) = ∑ o : Option (MatchingIndex q), W o * 3 := by
      rw [← Finset.sum_mul, hWsum]
      ring
    calc
      (∑ o : Option (MatchingIndex q), W o *
        (windowFunctional (fourTuple (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3))
          = ∑ o : Option (MatchingIndex q),
              (W o * windowFunctional (fourTuple (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2))
                - W o * 3) := by
              apply Finset.sum_congr rfl
              intro o _
              ring
      _ = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2)))
            - (∑ o : Option (MatchingIndex q), W o * 3) := by
              rw [Finset.sum_sub_distrib]
      _ = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2) (matchingArray j.1 j.2))) - 3 := by
              linarith [hthree]
  have hWident := windowFunctional_fourTuple_weighted_sum (w := W) hW0 hWsum (A := A)
  have hWident' : windowFunctional (fourTuple C C C C)
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hWident
    change windowFunctional (fourTuple Cmix Cmix Cmix Cmix) =
      ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) at h
    rw [hCmix] at h
    exact h
  have hfacE : (∑ o0 : Option (MatchingIndex q), W o0 *
      (∑ o1 : Option (MatchingIndex q), W o1 *
        (∑ o2 : Option (MatchingIndex q), W o2 *
          (∑ o3 : Option (MatchingIndex q), W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3)))))
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o0 _
    apply Finset.sum_congr rfl; intro o1 _
    apply Finset.sum_congr rfl; intro o2 _
    apply Finset.sum_congr rfl; intro o3 _
    ring
  have hprod1 : (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
      ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
        W o0 * W o1 * W o2 * W o3) = 1 := by
    have h3 : ∀ o0 o1 o2 : Option (MatchingIndex q),
        (∑ o3 : Option (MatchingIndex q), W o0 * W o1 * W o2 * W o3)
          = W o0 * W o1 * W o2 := by
      intro o0 o1 o2
      rw [← Finset.mul_sum]
      simp [hWsum]
    have h2 : ∀ o0 o1 : Option (MatchingIndex q),
        (∑ o2 : Option (MatchingIndex q), W o0 * W o1 * W o2)
          = W o0 * W o1 := by
      intro o0 o1
      rw [← Finset.mul_sum]
      simp [hWsum]
    have h1 : ∀ o0 : Option (MatchingIndex q),
        (∑ o1 : Option (MatchingIndex q), W o0 * W o1) = W o0 := by
      intro o0
      rw [← Finset.mul_sum]
      simp [hWsum]
    calc
      (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3)
          = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), W o0 * W o1 * W o2 := by simp_rw [h3]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              W o0 * W o1 := by simp_rw [h2]
      _ = ∑ o0 : Option (MatchingIndex q), W o0 := by simp_rw [h1]
      _ = 1 := hWsum
  have hWidentEx : windowFunctional (fourTuple C C C C) - 3
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    have hmul3 : (∑ o0 : Option (MatchingIndex q),
        ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 * 3) = 3 := by
      simp_rw [← Finset.sum_mul]
      rw [hprod1]
      ring
    calc
      windowFunctional (fourTuple C C C C) - 3
          = (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3))) - 3 := by
              rw [hWident']
      _ = (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)))
            - (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 * 3) := by rw [hmul3]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
            ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
              (W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3))
                - W o0 * W o1 * W o2 * W o3 * 3) := by
              simp_rw [Finset.sum_sub_distrib]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
            ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
              W o0 * W o1 * W o2 * W o3 *
                (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
              apply Finset.sum_congr rfl; intro o0 _
              apply Finset.sum_congr rfl; intro o1 _
              apply Finset.sum_congr rfl; intro o2 _
              apply Finset.sum_congr rfl; intro o3 _
              ring
  have hgen' : w j ^ 3 * (windowFunctional (fourTuple (matchingArray j.1 j.2) C (matchingArray j.1 j.2) (matchingArray j.1 j.2)) - 3)
      ≤ ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    have h := hgen
    dsimp [W, A] at h
    rw [hinner] at h
    rwa [hfacE] at h
  exact le_trans hgen' (le_of_eq hWidentEx.symm)


set_option maxHeartbeats 2000000 in
lemma windowT_three_copies_insertion_two_le
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hr0 : 0 ≤ r) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j ^ 3 * windowT (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2))
      ≤ windowT (fourTuple C C C C) := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hAcouple : ∀ o : Option (MatchingIndex q), IsCoupling (A o) := by
    intro o; cases o with
    | none => exact hI
    | some i => exact matchingArray_isCoupling i.1 i.2
  have hTnonneg : ∀ a b c d : Option (MatchingIndex q),
      0 ≤ windowT (fourTuple (A a) (A b) (A c) (A d)) := by
    intro a b c d
    apply windowT_nonneg
    intro v; fin_cases v <;> simp [fourTuple, hAcouple]
  have hgen := weighted_sum_ge_three_middle_two W hW0
    (fun a b c d => windowT (fourTuple (A a) (A b) (A c) (A d))) hTnonneg (some j)
  have hinner : (∑ o : Option (MatchingIndex q), W o *
      windowT (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2)))
      = windowT (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) := by
    have hh := windowT_update_weighted_sum_finset
      (L := fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) (v := 2) (s := Finset.univ)
      (w := W) (A := A) (fun o _ => hW0 o) hWsum
    have hh0 : windowT (Function.update (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) 2 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
          windowT (Function.update (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) 2 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hh
    rw [hCmix] at hh0
    simp_rw [fourTuple_update_two] at hh0
    exact hh0.symm
  have hWident := windowT_fourTuple_weighted_sum (w := W) hW0 hWsum (A := A)
  have hWident' : windowT (fourTuple C C C C)
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hWident
    change windowT (fourTuple Cmix Cmix Cmix Cmix) =
      ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) at h
    rw [hCmix] at h
    exact h
  have hfac : (∑ o0 : Option (MatchingIndex q), W o0 *
      (∑ o1 : Option (MatchingIndex q), W o1 *
        (∑ o2 : Option (MatchingIndex q), W o2 *
          (∑ o3 : Option (MatchingIndex q), W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3))))))
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o0 _
    apply Finset.sum_congr rfl; intro o1 _
    apply Finset.sum_congr rfl; intro o2 _
    apply Finset.sum_congr rfl; intro o3 _
    ring
  have hgen' : w j ^ 3 * windowT (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2))
      ≤ ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowT (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hgen
    dsimp [W, A] at h
    rw [hinner] at h
    rwa [hfac] at h
  exact le_trans hgen' (le_of_eq hWident'.symm)

set_option maxHeartbeats 2000000 in
lemma windowFunctional_three_copies_insertion_two_le
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r : ℝ}
    (hI : IsCoupling I) (hr0 : 0 ≤ r) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) :
    w j ^ 3 * (windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) - 3)
      ≤ windowFunctional (fourTuple C C C C) - 3 := by
  classical
  let W : Option (MatchingIndex q) → ℝ := fun o =>
    match o with | none => r | some i => w i
  let A : Option (MatchingIndex q) → Fin q → Fin q → Fin q → ℝ := fun o =>
    match o with | none => I | some i => matchingArray i.1 i.2
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o; cases o with
    | none => exact hr0
    | some i => exact hw0 i
  have hWsum : (∑ o : Option (MatchingIndex q), W o) = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    linarith
  let Cmix : Fin q → Fin q → Fin q → ℝ := fun x y z => ∑ o : Option (MatchingIndex q), W o * A o x y z
  have hCmix : Cmix = C := by
    funext x y z
    rw [heq x y z]
    dsimp [Cmix, W, A]
    rw [Fintype.sum_option]
    dsimp
    ring
  have hAcouple : ∀ o : Option (MatchingIndex q), IsCoupling (A o) := by
    intro o; cases o with
    | none => exact hI
    | some i => exact matchingArray_isCoupling i.1 i.2
  have hEnonneg : ∀ a b c d : Option (MatchingIndex q),
      0 ≤ windowFunctional (fourTuple (A a) (A b) (A c) (A d)) - 3 := by
    intro a b c d
    have := universal_windowFunctional_ge_three hqodd hq5
      (fourTuple (A a) (A b) (A c) (A d))
      (fun v => by fin_cases v <;> simp [fourTuple, hAcouple])
    linarith
  have hgen := weighted_sum_ge_three_middle_two W hW0
    (fun a b c d => windowFunctional (fourTuple (A a) (A b) (A c) (A d)) - 3)
    hEnonneg (some j)
  have hinnerF : windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2))
      = (∑ o : Option (MatchingIndex q), W o *
      windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2))) := by
    have hh := windowFunctional_update_weighted_sum_finset
      (L := fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) (v := 2) (s := Finset.univ)
      (w := W) (A := A) (fun o _ => hW0 o) hWsum
    have hh0 : windowFunctional (Function.update (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) 2 Cmix)
        = ∑ o : Option (MatchingIndex q), W o *
          windowFunctional (Function.update (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) 2 (A o)) := by
      simpa only [Finset.mem_univ, true_implies] using hh
    rw [hCmix] at hh0
    simp_rw [fourTuple_update_two] at hh0
    exact hh0
  have hinner : (∑ o : Option (MatchingIndex q), W o *
      (windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2)) - 3))
      = windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) - 3 := by
    rw [hinnerF]
    have hthree : (3 : ℝ) = ∑ o : Option (MatchingIndex q), W o * 3 := by
      rw [← Finset.sum_mul, hWsum]
      ring
    calc
      (∑ o : Option (MatchingIndex q), W o *
        (windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2)) - 3))
          = ∑ o : Option (MatchingIndex q),
              (W o * windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2))
                - W o * 3) := by
              apply Finset.sum_congr rfl
              intro o _
              ring
      _ = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2)))
            - (∑ o : Option (MatchingIndex q), W o * 3) := by
              rw [Finset.sum_sub_distrib]
      _ = (∑ o : Option (MatchingIndex q), W o *
              windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) (A o) (matchingArray j.1 j.2))) - 3 := by
              linarith [hthree]
  have hWident := windowFunctional_fourTuple_weighted_sum (w := W) hW0 hWsum (A := A)
  have hWident' : windowFunctional (fourTuple C C C C)
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) := by
    have h := hWident
    change windowFunctional (fourTuple Cmix Cmix Cmix Cmix) =
      ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) at h
    rw [hCmix] at h
    exact h
  have hfacE : (∑ o0 : Option (MatchingIndex q), W o0 *
      (∑ o1 : Option (MatchingIndex q), W o1 *
        (∑ o2 : Option (MatchingIndex q), W o2 *
          (∑ o3 : Option (MatchingIndex q), W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3)))))
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o0 _
    apply Finset.sum_congr rfl; intro o1 _
    apply Finset.sum_congr rfl; intro o2 _
    apply Finset.sum_congr rfl; intro o3 _
    ring
  have hprod1 : (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
      ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
        W o0 * W o1 * W o2 * W o3) = 1 := by
    have h3 : ∀ o0 o1 o2 : Option (MatchingIndex q),
        (∑ o3 : Option (MatchingIndex q), W o0 * W o1 * W o2 * W o3)
          = W o0 * W o1 * W o2 := by
      intro o0 o1 o2
      rw [← Finset.mul_sum]
      simp [hWsum]
    have h2 : ∀ o0 o1 : Option (MatchingIndex q),
        (∑ o2 : Option (MatchingIndex q), W o0 * W o1 * W o2)
          = W o0 * W o1 := by
      intro o0 o1
      rw [← Finset.mul_sum]
      simp [hWsum]
    have h1 : ∀ o0 : Option (MatchingIndex q),
        (∑ o1 : Option (MatchingIndex q), W o0 * W o1) = W o0 := by
      intro o0
      rw [← Finset.mul_sum]
      simp [hWsum]
    calc
      (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3)
          = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), W o0 * W o1 * W o2 := by simp_rw [h3]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              W o0 * W o1 := by simp_rw [h2]
      _ = ∑ o0 : Option (MatchingIndex q), W o0 := by simp_rw [h1]
      _ = 1 := hWsum
  have hWidentEx : windowFunctional (fourTuple C C C C) - 3
      = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    have hmul3 : (∑ o0 : Option (MatchingIndex q),
        ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 * 3) = 3 := by
      simp_rw [← Finset.sum_mul]
      rw [hprod1]
      ring
    calc
      windowFunctional (fourTuple C C C C) - 3
          = (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3))) - 3 := by
              rw [hWident']
      _ = (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)))
            - (∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
              ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
                W o0 * W o1 * W o2 * W o3 * 3) := by rw [hmul3]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
            ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
              (W o0 * W o1 * W o2 * W o3 *
                  windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3))
                - W o0 * W o1 * W o2 * W o3 * 3) := by
              simp_rw [Finset.sum_sub_distrib]
      _ = ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
            ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
              W o0 * W o1 * W o2 * W o3 *
                (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
              apply Finset.sum_congr rfl; intro o0 _
              apply Finset.sum_congr rfl; intro o1 _
              apply Finset.sum_congr rfl; intro o2 _
              apply Finset.sum_congr rfl; intro o3 _
              ring
  have hgen' : w j ^ 3 * (windowFunctional (fourTuple (matchingArray j.1 j.2) (matchingArray j.1 j.2) C (matchingArray j.1 j.2)) - 3)
      ≤ ∑ o0 : Option (MatchingIndex q), ∑ o1 : Option (MatchingIndex q),
        ∑ o2 : Option (MatchingIndex q), ∑ o3 : Option (MatchingIndex q),
          W o0 * W o1 * W o2 * W o3 *
            (windowFunctional (fourTuple (A o0) (A o1) (A o2) (A o3)) - 3) := by
    have h := hgen
    dsimp [W, A] at h
    rw [hinner] at h
    rwa [hfacE] at h
  exact le_trans hgen' (le_of_eq hWidentEx.symm)



set_option maxHeartbeats 2000000 in
lemma four_insertion_bounds_of_high_weight
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r εT εE c : ℝ}
    (hC : IsCoupling C) (hI : IsCoupling I) (hr0 : 0 ≤ r)
    (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) (hc : 0 < c) (hcj : c ≤ w j)
    (hT : windowT (fourTuple C C C C) < εT)
    (hE : windowFunctional (fourTuple C C C C) - 3 < εE) :
    let J := matchingArray j.1 j.2
    (windowT (fourTuple C J J J) + windowT (fourTuple J C J J)
      + windowT (fourTuple J J C J) + windowT (fourTuple J J J C) < 4 * εT / c ^ 3)
    ∧ (windowFunctional (fourTuple C J J J) + windowFunctional (fourTuple J C J J)
      + windowFunctional (fourTuple J J C J) + windowFunctional (fourTuple J J J C) - 12
        < 4 * εE / c ^ 3) := by
  classical
  intro J
  have hT0 := windowT_three_copies_insertion_zero_le hI hr0 hw0 hsum heq j
  have hT1 := windowT_three_copies_insertion_one_le hI hr0 hw0 hsum heq j
  have hT2 := windowT_three_copies_insertion_two_le hI hr0 hw0 hsum heq j
  have hT3 := windowT_three_copies_insertion_le hI hr0 hw0 hsum heq j
  have hF0 := windowFunctional_three_copies_insertion_zero_le hqodd hq5 hI hr0 hw0 hsum heq j
  have hF1 := windowFunctional_three_copies_insertion_one_le hqodd hq5 hI hr0 hw0 hsum heq j
  have hF2 := windowFunctional_three_copies_insertion_two_le hqodd hq5 hI hr0 hw0 hsum heq j
  have hF3 := windowFunctional_three_copies_insertion_le hqodd hq5 hI hr0 hw0 hsum heq j
  have hc3 : 0 < c ^ 3 := pow_pos hc 3
  have hwpow : c ^ 3 ≤ w j ^ 3 := pow_le_pow_left₀ (le_of_lt hc) hcj 3
  have hTnonneg' : 0 ≤ windowT (fourTuple C J J J) + windowT (fourTuple J C J J)
      + windowT (fourTuple J J C J) + windowT (fourTuple J J J C) := by
    have h0 : 0 ≤ windowT (fourTuple C J J J) := by
      apply windowT_nonneg; intro v; fin_cases v <;> simp [fourTuple, hC, J, matchingArray_isCoupling j.1 j.2]
    have h1 : 0 ≤ windowT (fourTuple J C J J) := by
      apply windowT_nonneg; intro v; fin_cases v <;> simp [fourTuple, hC, J, matchingArray_isCoupling j.1 j.2]
    have h2 : 0 ≤ windowT (fourTuple J J C J) := by
      apply windowT_nonneg; intro v; fin_cases v <;> simp [fourTuple, hC, J, matchingArray_isCoupling j.1 j.2]
    have h3 : 0 ≤ windowT (fourTuple J J J C) := by
      apply windowT_nonneg; intro v; fin_cases v <;> simp [fourTuple, hC, J, matchingArray_isCoupling j.1 j.2]
    linarith
  have hEnonneg' : 0 ≤ (windowFunctional (fourTuple C J J J) - 3)
      + (windowFunctional (fourTuple J C J J) - 3)
      + (windowFunctional (fourTuple J J C J) - 3)
      + (windowFunctional (fourTuple J J J C) - 3) := by
    have h0 : 0 ≤ windowFunctional (fourTuple C J J J) - 3 := by
      have hcpl : ∀ v : Fin 4, IsCoupling (fourTuple C J J J v) := by
        intro v; fin_cases v <;> simp [fourTuple, hC, J, matchingArray_isCoupling j.1 j.2]
      have := universal_windowFunctional_ge_three hqodd hq5 (fourTuple C J J J) hcpl
      linarith
    have h1 : 0 ≤ windowFunctional (fourTuple J C J J) - 3 := by
      have hcpl : ∀ v : Fin 4, IsCoupling (fourTuple J C J J v) := by
        intro v; fin_cases v <;> simp [fourTuple, hC, J, matchingArray_isCoupling j.1 j.2]
      have := universal_windowFunctional_ge_three hqodd hq5 (fourTuple J C J J) hcpl
      linarith
    have h2 : 0 ≤ windowFunctional (fourTuple J J C J) - 3 := by
      have hcpl : ∀ v : Fin 4, IsCoupling (fourTuple J J C J v) := by
        intro v; fin_cases v <;> simp [fourTuple, hC, J, matchingArray_isCoupling j.1 j.2]
      have := universal_windowFunctional_ge_three hqodd hq5 (fourTuple J J C J) hcpl
      linarith
    have h3 : 0 ≤ windowFunctional (fourTuple J J J C) - 3 := by
      have hcpl : ∀ v : Fin 4, IsCoupling (fourTuple J J J C v) := by
        intro v; fin_cases v <;> simp [fourTuple, hC, J, matchingArray_isCoupling j.1 j.2]
      have := universal_windowFunctional_ge_three hqodd hq5 (fourTuple J J J C) hcpl
      linarith
    linarith
  have hsumT : w j ^ 3 * (windowT (fourTuple C J J J) + windowT (fourTuple J C J J)
      + windowT (fourTuple J J C J) + windowT (fourTuple J J J C)) < 4 * εT := by
    nlinarith [hT0, hT1, hT2, hT3, hT]
  have hsumE : w j ^ 3 * ((windowFunctional (fourTuple C J J J) - 3)
      + (windowFunctional (fourTuple J C J J) - 3)
      + (windowFunctional (fourTuple J J C J) - 3)
      + (windowFunctional (fourTuple J J J C) - 3)) < 4 * εE := by
    nlinarith [hF0, hF1, hF2, hF3, hE]
  constructor
  · rw [lt_div_iff₀ hc3]
    have h1 : c ^ 3 * (windowT (fourTuple C J J J) + windowT (fourTuple J C J J)
        + windowT (fourTuple J J C J) + windowT (fourTuple J J J C)) ≤
        w j ^ 3 * (windowT (fourTuple C J J J) + windowT (fourTuple J C J J)
        + windowT (fourTuple J J C J) + windowT (fourTuple J J J C)) :=
      mul_le_mul_of_nonneg_right hwpow hTnonneg'
    linarith
  · rw [lt_div_iff₀ hc3]
    have hEexpr : (windowFunctional (fourTuple C J J J) - 3)
        + (windowFunctional (fourTuple J C J J) - 3)
        + (windowFunctional (fourTuple J J C J) - 3)
        + (windowFunctional (fourTuple J J J C) - 3)
        = windowFunctional (fourTuple C J J J) + windowFunctional (fourTuple J C J J)
          + windowFunctional (fourTuple J J C J) + windowFunctional (fourTuple J J J C) - 12 := by ring
    have h1 : c ^ 3 * ((windowFunctional (fourTuple C J J J) - 3)
        + (windowFunctional (fourTuple J C J J) - 3)
        + (windowFunctional (fourTuple J J C J) - 3)
        + (windowFunctional (fourTuple J J J C) - 3)) ≤
        w j ^ 3 * ((windowFunctional (fourTuple C J J J) - 3)
        + (windowFunctional (fourTuple J C J J) - 3)
        + (windowFunctional (fourTuple J J C J) - 3)
        + (windowFunctional (fourTuple J J J C) - 3)) :=
      mul_le_mul_of_nonneg_right hwpow hEnonneg'
    rw [← hEexpr]
    nlinarith

lemma windowL_update_weighted_sum_finset
    {ι : Type*} (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4)
    (s : Finset ι) (w : ι → ℝ) (A : ι → Fin q → Fin q → Fin q → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hws : (∑ i ∈ s, w i) = 1) :
    windowL (Function.update L v (fun x y z => ∑ i ∈ s, w i * A i x y z))
      = ∑ i ∈ s, w i * windowL (Function.update L v (A i)) := by
  classical
  have hF := windowFunctional_update_weighted_sum_finset L v s w A hw0 hws
  have hT := windowT_update_weighted_sum_finset L v s w A hw0 hws
  have hrel : ∀ B : Fin 4 → Fin q → Fin q → Fin q → ℝ,
      windowL B = windowFunctional B - 3 * windowT B := by
    intro B
    unfold windowFunctional
    ring
  calc
    windowL (Function.update L v (fun x y z => ∑ i ∈ s, w i * A i x y z))
        = windowFunctional (Function.update L v (fun x y z => ∑ i ∈ s, w i * A i x y z))
            - 3 * windowT (Function.update L v (fun x y z => ∑ i ∈ s, w i * A i x y z)) := hrel _
    _ = (∑ i ∈ s, w i * windowFunctional (Function.update L v (A i)))
            - 3 * (∑ i ∈ s, w i * windowT (Function.update L v (A i))) := by rw [hF, hT]
    _ = ∑ i ∈ s, w i * windowL (Function.update L v (A i)) := by
          rw [Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hrel (Function.update L v (A i))]
          ring

noncomputable def singleTriple (x y z : Fin q) : Fin q → Fin q → Fin q → ℝ :=
  fun a b c => if a = x ∧ b = y ∧ c = z then 1 else 0

lemma singleTriple_apply (x y z a b c : Fin q) :
    singleTriple x y z a b c = if a = x ∧ b = y ∧ c = z then 1 else 0 := rfl

lemma singleTriple_self (x y z : Fin q) :
    singleTriple x y z x y z = 1 := by simp [singleTriple]

lemma sum_mul_singleTriple (L : Fin q → Fin q → Fin q → ℝ) (x y z : Fin q) :
    (∑ p : Fin q × Fin q × Fin q,
      L p.1 p.2.1 p.2.2 * singleTriple p.1 p.2.1 p.2.2 x y z)
      = L x y z := by
  classical
  let p0 : Fin q × Fin q × Fin q := (x, y, z)
  rw [Finset.sum_eq_single p0]
  · simp [p0, singleTriple_self]
  · intro p _ hp
    have hxyz : ¬ (p.1 = x ∧ p.2.1 = y ∧ p.2.2 = z) := by
      intro h
      apply hp
      rcases p with ⟨a, b, c⟩
      simp_all [p0]
    have hxyz' : ¬ (x = p.1 ∧ y = p.2.1 ∧ z = p.2.2) := by
      rintro ⟨h1, h2, h3⟩
      exact hxyz ⟨h1.symm, h2.symm, h3.symm⟩
    simp [singleTriple, hxyz']
  · intro hp0
    simp at hp0

lemma windowL_insert_coupling_eq_sum_singleTriple
    (hq : 0 < q) {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4) :
    windowL (Function.update B v L)
      = (∑ p : Fin q × Fin q × Fin q,
          L p.1 p.2.1 p.2.2 * windowL (Function.update B v
            (singleTriple p.1 p.2.1 p.2.2)))
        + (1 - (q : ℝ)) * windowL (Function.update B v
            (fun _ _ _ => (0 : ℝ))) := by
  classical
  let G : (Fin q → Fin q → Fin q → ℝ) → ℝ := fun X =>
    windowL (Function.update B v X)
  let w : Fin q × Fin q × Fin q → ℝ := fun p =>
    L p.1 p.2.1 p.2.2 / (q : ℝ)
  let A : Fin q × Fin q × Fin q → Fin q → Fin q → Fin q → ℝ := fun p =>
    fun x y z => (q : ℝ) * singleTriple p.1 p.2.1 p.2.2 x y z
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqRne : (q : ℝ) ≠ 0 := hqR.ne'
  have hw0 : ∀ p, 0 ≤ w p := by
    intro p
    exact div_nonneg (hL.1 p.1 p.2.1 p.2.2) (le_of_lt hqR)
  have hws : (∑ p : Fin q × Fin q × Fin q, w p) = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    have htotal : (∑ p : Fin q × Fin q × Fin q, L p.1 p.2.1 p.2.2) = (q : ℝ) := by
      simpa [Fintype.sum_prod_type] using total_mass_eq hL
    rw [htotal]
    field_simp [hqRne]
  have hmix : (fun x y z => ∑ p : Fin q × Fin q × Fin q,
      w p * A p x y z) = L := by
    funext x y z
    rw [← sum_mul_singleTriple L x y z]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [w, A]
    field_simp [hqRne]
  have hmixG : G L = ∑ p : Fin q × Fin q × Fin q, w p * G (A p) := by
    have h := windowL_update_weighted_sum_finset B v (Finset.univ) w A
      (fun p _ => hw0 p) (by simpa using hws)
    dsimp [G]
    have h0 : (fun x y z => ∑ p : Fin q × Fin q × Fin q,
        w p * A p x y z) = L := by
      simpa using hmix
    simpa only [Finset.mem_univ, true_implies, h0] using h
  have hscale : ∀ p : Fin q × Fin q × Fin q,
      G (A p) = (q : ℝ) * G (singleTriple p.1 p.2.1 p.2.2)
        + (1 - (q : ℝ)) * G (fun _ _ _ => (0 : ℝ)) := by
    intro p
    dsimp [A, G]
    have h := windowL_update_affine B v (q : ℝ) (1 - (q : ℝ))
      (singleTriple p.1 p.2.1 p.2.2) (fun _ _ _ => (0 : ℝ))
      (by ring)
    have hmul : (fun x y z => (q : ℝ) * singleTriple p.1 p.2.1 p.2.2 x y z
        + (1 - (q : ℝ)) * (fun _ _ _ => (0 : ℝ)) x y z)
        = (fun x y z => (q : ℝ) * singleTriple p.1 p.2.1 p.2.2 x y z) := by
      funext x y z
      simp
    rw [hmul] at h
    exact h
  calc
    windowL (Function.update B v L)
        = G L := rfl
    _ = ∑ p : Fin q × Fin q × Fin q, w p * G (A p) := hmixG
    _ = ∑ p : Fin q × Fin q × Fin q, w p *
          ((q : ℝ) * G (singleTriple p.1 p.2.1 p.2.2)
            + (1 - (q : ℝ)) * G (fun _ _ _ => (0 : ℝ))) := by
          apply Finset.sum_congr rfl; intro p _; rw [hscale p]
    _ = (∑ p : Fin q × Fin q × Fin q,
          L p.1 p.2.1 p.2.2 * G (singleTriple p.1 p.2.1 p.2.2))
          + (1 - (q : ℝ)) * G (fun _ _ _ => (0 : ℝ)) := by
          have hsplit : ∀ p : Fin q × Fin q × Fin q,
              w p * ((q : ℝ) * G (singleTriple p.1 p.2.1 p.2.2)
                + (1 - (q : ℝ)) * G (fun _ _ _ => (0 : ℝ)))
              = L p.1 p.2.1 p.2.2 * G (singleTriple p.1 p.2.1 p.2.2)
                + w p * ((1 - (q : ℝ)) * G (fun _ _ _ => (0 : ℝ))) := by
            intro p
            dsimp [w]
            field_simp [hqRne]
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_mul]
          rw [hws]
          ring
    _ = _ := rfl

set_option maxHeartbeats 2000000 in
lemma margXY_zero : margXY (fun _ _ _ : Fin q => (0 : ℝ)) = 0 := by
  funext x y
  simp [margXY]

lemma margXZ_zero : margXZ (fun _ _ _ : Fin q => (0 : ℝ)) = 0 := by
  funext x y
  simp [margXZ]

lemma margYZ_zero : margYZ (fun _ _ _ : Fin q => (0 : ℝ)) = 0 := by
  funext x y
  simp [margYZ]
lemma localMarg_zero (i j : Fin 3) :
    localMarg (fun _ _ _ : Fin q => (0 : ℝ)) i j = 0 := by
  classical
  unfold localMarg
  split_ifs <;> funext x y <;> simp [margXY_zero, margXZ_zero, margYZ_zero]
lemma windowL_update_zero_component (B : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v : Fin 4) :
    windowL (Function.update B v (fun _ _ _ => (0 : ℝ))) = 3 * (q : ℝ) := by
  classical
  have hquad : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d →
      b ≠ c → b ≠ d → c ≠ d →
      quadOriented (Function.update B v (fun _ _ _ => (0 : ℝ))) a b c d = 0 := by
    intro a b c d hab hac had hbc hbd hcd
    have hv : v = a ∨ v = b ∨ v = c ∨ v = d := by
      have hcard : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
        simp [hab, hac, had, hbc, hbd, hcd]
      have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      have hmem : v ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
      simpa using hmem
    unfold quadOriented
    rcases hv with hv | hv | hv | hv
    · subst v; have hzero : marginAt (Function.update B a (fun _ _ _ => (0 : ℝ))) a d b = 0 := by
        unfold marginAt
        split_ifs <;> simp [localMarg_zero]
      rw [hzero]
      simp [trace4]
    · subst v; have hzero : marginAt (Function.update B b (fun _ _ _ => (0 : ℝ))) b a c = 0 := by
        unfold marginAt
        split_ifs <;> simp [localMarg_zero]
      rw [hzero]
      simp [trace4, mul_assoc]
    · subst v; have hzero : marginAt (Function.update B c (fun _ _ _ => (0 : ℝ))) c b d = 0 := by
        unfold marginAt
        split_ifs <;> simp [localMarg_zero]
      rw [hzero]
      simp [trace4, mul_assoc]
    · subst v; have hzero : marginAt (Function.update B d (fun _ _ _ => (0 : ℝ))) d c a = 0 := by
        unfold marginAt
        split_ifs <;> simp [localMarg_zero]
      rw [hzero]
      simp [trace4, mul_assoc]
  unfold windowL
  have h1 := hquad 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := hquad 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := hquad 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h1, h2, h3]
  ring

noncomputable def insertionTripleCost (B : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v : Fin 4) (p : Fin q × Fin q × Fin q) : ℝ :=
  windowL (Function.update B v (singleTriple p.1 p.2.1 p.2.2))

lemma windowL_insert_coupling_eq_sum_cost (hq : 0 < q)
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4) :
    windowL (Function.update B v L)
      = (∑ p : Fin q × Fin q × Fin q,
          L p.1 p.2.1 p.2.2 * insertionTripleCost B v p)
        + (1 - (q : ℝ)) * (3 * (q : ℝ)) := by
  rw [windowL_insert_coupling_eq_sum_singleTriple hq hL B v]
  rw [windowL_update_zero_component B v]
  simp [insertionTripleCost]

noncomputable def exceptionalSet (p : Equiv.Perm (Fin q)) : Finset (Fin q) :=
  (p ^ 2).supportFinset

lemma exceptionalSet_card_of_goodMatchingLaw {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) : (exceptionalSet p).card = 3 := by
  dsimp [exceptionalSet]
  rw [← movedCount_eq_supportFinset_card]
  exact GoodMatchingLaw_movedCount_sq_eq_three h

noncomputable def exceptionalFraction (p : Equiv.Perm (Fin q))
    (z : Fin q × Fin q × Fin q) : ℝ :=
  ((if z.1 ∈ exceptionalSet p then (1 : ℝ) else 0)
    + (if z.2.1 ∈ exceptionalSet p then (1 : ℝ) else 0)
    + (if z.2.2 ∈ exceptionalSet p then (1 : ℝ) else 0)) / 3

lemma exceptionalFraction_nonneg (p : Equiv.Perm (Fin q))
    (z : Fin q × Fin q × Fin q) : 0 ≤ exceptionalFraction p z := by
  unfold exceptionalFraction
  positivity

lemma exceptionalFraction_le_one (p : Equiv.Perm (Fin q))
    (z : Fin q × Fin q × Fin q) : exceptionalFraction p z ≤ 1 := by
  unfold exceptionalFraction
  split_ifs <;> norm_num

noncomputable def insertionFail (B : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v : Fin 4) (p : Fin q × Fin q × Fin q) : ℝ :=
  insertionTripleCost B v p - 3 * (q : ℝ) + 3

def FourCostStatement (J : Fin q → Fin q → Fin q → ℝ)
    (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ z : Fin q × Fin q × Fin q,
    (∑ v : Fin 4, insertionFail (fourTuple J J J J) v z)
      ≥ 4 * exceptionalFraction p z
        + (if J z.1 z.2.1 z.2.2 = 0 then 1 else 0)

lemma windowL_insert_coupling_eq_sum_fail (hq : 0 < q)
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4) :
    windowL (Function.update B v L)
      = ∑ p : Fin q × Fin q × Fin q,
          L p.1 p.2.1 p.2.2 * insertionFail B v p := by
  classical
  rw [windowL_insert_coupling_eq_sum_cost hq hL B v]
  have htotal : (∑ p : Fin q × Fin q × Fin q,
      L p.1 p.2.1 p.2.2) = (q : ℝ) := by
    simpa [Fintype.sum_prod_type] using total_mass_eq hL
  have hcost : ∀ p : Fin q × Fin q × Fin q,
      L p.1 p.2.1 p.2.2 * insertionTripleCost B v p
        = L p.1 p.2.1 p.2.2 * insertionFail B v p
          + L p.1 p.2.1 p.2.2 * (3 * (q : ℝ) - 3) := by
    intro p
    unfold insertionFail
    ring
  simp_rw [hcost, Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul]
  rw [htotal]
  ring

lemma sum_windowL_insert_eq_sum_fail
    (hq : 0 < q) {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    (∑ v : Fin 4, windowL (Function.update B v L))
      = ∑ z : Fin q × Fin q × Fin q,
          L z.1 z.2.1 z.2.2 *
            (∑ v : Fin 4, insertionFail B v z) := by
  classical
  simp_rw [windowL_insert_coupling_eq_sum_fail hq hL B]
  calc
    (∑ v : Fin 4, ∑ z : Fin q × Fin q × Fin q,
        L z.1 z.2.1 z.2.2 * insertionFail B v z)
        = ∑ z : Fin q × Fin q × Fin q, ∑ v : Fin 4,
            L z.1 z.2.1 z.2.2 * insertionFail B v z := Finset.sum_comm
    _ = ∑ z : Fin q × Fin q × Fin q,
          L z.1 z.2.1 z.2.2 *
            (∑ v : Fin 4, insertionFail B v z) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum]

lemma sum_update_fourTuple_eq
    (J C : Fin q → Fin q → Fin q → ℝ)
    (F : (Fin 4 → Fin q → Fin q → Fin q → ℝ) → ℝ) :
    (∑ v : Fin 4, F (Function.update (fourTuple J J J J) v C))
      = F (fourTuple C J J J) + F (fourTuple J C J J)
        + F (fourTuple J J C J) + F (fourTuple J J J C) := by
  rw [Fin.sum_univ_four]
  simp only [fourTuple_update_zero, fourTuple_update_one,
    fourTuple_update_two, fourTuple_update_three]

lemma sum_mul_exceptionalFraction_eq_three
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    {p : Equiv.Perm (Fin q)} (hcard : (exceptionalSet p).card = 3) :
    (∑ z : Fin q × Fin q × Fin q,
      L z.1 z.2.1 z.2.2 * exceptionalFraction p z) = 3 := by
  classical
  have hx : (∑ z : Fin q × Fin q × Fin q,
      L z.1 z.2.1 z.2.2 * (if z.1 ∈ exceptionalSet p then (1 : ℝ) else 0)) = 3 := by
    calc
      (∑ z : Fin q × Fin q × Fin q,
        L z.1 z.2.1 z.2.2 * (if z.1 ∈ exceptionalSet p then (1 : ℝ) else 0))
          = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              (if x ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z := by
              simp_rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro z _
              ring
      _ = ∑ x : Fin q, (if x ∈ exceptionalSet p then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl; intro x _
              have hpull : (∑ y : Fin q, ∑ z : Fin q,
                  (if x ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z)
                  = (if x ∈ exceptionalSet p then (1 : ℝ) else 0) *
                    (∑ y : Fin q, ∑ z : Fin q, L x y z) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro y _
                rw [Finset.mul_sum]
              rw [hpull, hL.2.1 x, mul_one]
      _ = 3 := by simp [hcard]
  have hy : (∑ z : Fin q × Fin q × Fin q,
      L z.1 z.2.1 z.2.2 * (if z.2.1 ∈ exceptionalSet p then (1 : ℝ) else 0)) = 3 := by
    calc
      (∑ z : Fin q × Fin q × Fin q,
        L z.1 z.2.1 z.2.2 * (if z.2.1 ∈ exceptionalSet p then (1 : ℝ) else 0))
          = ∑ y : Fin q, ∑ x : Fin q, ∑ z : Fin q,
              (if y ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z := by
              simp_rw [Fintype.sum_prod_type]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro z _
              ring
      _ = ∑ y : Fin q, (if y ∈ exceptionalSet p then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl; intro y _
              have hpull : (∑ x : Fin q, ∑ z : Fin q,
                  (if y ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z)
                  = (if y ∈ exceptionalSet p then (1 : ℝ) else 0) *
                    (∑ x : Fin q, ∑ z : Fin q, L x y z) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.mul_sum]
              rw [hpull, hL.2.2.1 y, mul_one]
      _ = 3 := by simp [hcard]
  have hz : (∑ z : Fin q × Fin q × Fin q,
      L z.1 z.2.1 z.2.2 * (if z.2.2 ∈ exceptionalSet p then (1 : ℝ) else 0)) = 3 := by
    calc
      (∑ z : Fin q × Fin q × Fin q,
        L z.1 z.2.1 z.2.2 * (if z.2.2 ∈ exceptionalSet p then (1 : ℝ) else 0))
          = ∑ z : Fin q, ∑ x : Fin q, ∑ y : Fin q,
              (if z ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z := by
              simp_rw [Fintype.sum_prod_type]
              calc
                (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
                    L x y z * (if z ∈ exceptionalSet p then (1 : ℝ) else 0))
                    = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
                        (if z ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z := by
                        apply Finset.sum_congr rfl; intro x _
                        apply Finset.sum_congr rfl; intro y _
                        apply Finset.sum_congr rfl; intro z _
                        ring
                _ = ∑ x : Fin q, ∑ z : Fin q, ∑ y : Fin q,
                        (if z ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z := by
                        apply Finset.sum_congr rfl; intro x _
                        exact Finset.sum_comm
                _ = ∑ z : Fin q, ∑ x : Fin q, ∑ y : Fin q,
                        (if z ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z :=
                        Finset.sum_comm
      _ = ∑ z : Fin q, (if z ∈ exceptionalSet p then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl; intro z _
              have hpull : (∑ x : Fin q, ∑ y : Fin q,
                  (if z ∈ exceptionalSet p then (1 : ℝ) else 0) * L x y z)
                  = (if z ∈ exceptionalSet p then (1 : ℝ) else 0) *
                    (∑ x : Fin q, ∑ y : Fin q, L x y z) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.mul_sum]
              rw [hpull, hL.2.2.2 z, mul_one]
      _ = 3 := by simp [hcard]
  unfold exceptionalFraction
  have hrewrite : ∀ z : Fin q × Fin q × Fin q,
      L z.1 z.2.1 z.2.2 *
        (((if z.1 ∈ exceptionalSet p then (1 : ℝ) else 0)
          + (if z.2.1 ∈ exceptionalSet p then (1 : ℝ) else 0)
          + (if z.2.2 ∈ exceptionalSet p then (1 : ℝ) else 0)) / 3)
        = (1 / 3 : ℝ) *
          (L z.1 z.2.1 z.2.2 * (if z.1 ∈ exceptionalSet p then (1 : ℝ) else 0)
            + L z.1 z.2.1 z.2.2 * (if z.2.1 ∈ exceptionalSet p then (1 : ℝ) else 0)
            + L z.1 z.2.1 z.2.2 * (if z.2.2 ∈ exceptionalSet p then (1 : ℝ) else 0)) := by
    intro z
    ring
  simp_rw [hrewrite]
  rw [← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hx, hy, hz]
  norm_num

set_option maxHeartbeats 4000000 in
lemma mass_outside_J_lt_of_fourCost
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r εT εE c : ℝ}
    (hC : IsCoupling C) (hI : IsCoupling I) (hr0 : 0 ≤ r)
    (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) (hc : 0 < c) (hcj : c ≤ w j)
    (hT : windowT (fourTuple C C C C) < εT)
    (hE : windowFunctional (fourTuple C C C C) - 3 < εE)
    (hlaw : GoodMatchingLaw j.1 (j.2 * j.1⁻¹))
    (hfour : FourCostStatement (matchingArray j.1 j.2) j.1) :
    (∑ z : Fin q × Fin q × Fin q,
      (if matchingArray j.1 j.2 z.1 z.2.1 z.2.2 = 0 then
        C z.1 z.2.1 z.2.2 else 0)) < 4 * εE / c ^ 3 := by
  classical
  let J : Fin q → Fin q → Fin q → ℝ := matchingArray j.1 j.2
  let B : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple J J J J
  have hcard : (exceptionalSet j.1).card = 3 :=
    exceptionalSet_card_of_goodMatchingLaw hlaw
  have hsumE3 : (∑ z : Fin q × Fin q × Fin q,
      C z.1 z.2.1 z.2.2 * exceptionalFraction j.1 z) = 3 :=
    sum_mul_exceptionalFraction_eq_three hC hcard
  let outside : ℝ := ∑ z : Fin q × Fin q × Fin q,
      (if J z.1 z.2.1 z.2.2 = 0 then C z.1 z.2.1 z.2.2 else 0)
  have hqpos : 0 < q := by omega
  have hsumfail := sum_windowL_insert_eq_sum_fail hqpos hC B
  have hlower : 12 + outside ≤ ∑ v : Fin 4, windowL (Function.update B v C) := by
    have hRHS : (∑ z : Fin q × Fin q × Fin q,
        C z.1 z.2.1 z.2.2 * (4 * exceptionalFraction j.1 z
          + (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0))) = 12 + outside := by
      calc
        (∑ z : Fin q × Fin q × Fin q,
          C z.1 z.2.1 z.2.2 * (4 * exceptionalFraction j.1 z
            + (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)))
            = (∑ z : Fin q × Fin q × Fin q,
                C z.1 z.2.1 z.2.2 * (4 * exceptionalFraction j.1 z))
              + (∑ z : Fin q × Fin q × Fin q,
                C z.1 z.2.1 z.2.2 *
                  (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)) := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro z _; ring
        _ = 4 * (∑ z : Fin q × Fin q × Fin q,
                C z.1 z.2.1 z.2.2 * exceptionalFraction j.1 z) + outside := by
                  have hA : (∑ z : Fin q × Fin q × Fin q,
                      C z.1 z.2.1 z.2.2 * (4 * exceptionalFraction j.1 z))
                      = 4 * (∑ z : Fin q × Fin q × Fin q,
                          C z.1 z.2.1 z.2.2 * exceptionalFraction j.1 z) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro z _
                    ring
                  have hB : (∑ z : Fin q × Fin q × Fin q,
                      C z.1 z.2.1 z.2.2 *
                        (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0))
                      = outside := by
                    dsimp [outside]
                    apply Finset.sum_congr rfl
                    intro z _
                    by_cases hz : J z.1 z.2.1 z.2.2 = 0 <;> simp [hz]
                  rw [hA, hB]
        _ = 12 + outside := by rw [hsumE3]; norm_num
    calc
      12 + outside = (∑ z : Fin q × Fin q × Fin q,
          C z.1 z.2.1 z.2.2 * (4 * exceptionalFraction j.1 z
            + (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0))) := hRHS.symm
      _ ≤ (∑ z : Fin q × Fin q × Fin q,
          C z.1 z.2.1 z.2.2 * (∑ v : Fin 4, insertionFail B v z)) := by
            apply Finset.sum_le_sum
            intro z _
            apply mul_le_mul_of_nonneg_left _ (hC.1 z.1 z.2.1 z.2.2)
            exact hfour z
      _ = ∑ v : Fin 4, windowL (Function.update B v C) := hsumfail.symm
  have hTupd_nonneg : 0 ≤ ∑ v : Fin 4, windowT (Function.update B v C) := by
    apply Finset.sum_nonneg
    intro v _
    apply windowT_nonneg
    intro i
    by_cases hi : i = v
    · subst i
      simpa using hC
    · have hiv : v ≠ i := fun h => hi h.symm
      simp only [Function.update_apply, if_neg hi]
      dsimp [B, J]
      fin_cases i <;> simp [fourTuple, matchingArray_isCoupling j.1 j.2]
  have hb := four_insertion_bounds_of_high_weight hqodd hq5 hC hI hr0 hw0 hsum heq
    j hc hcj hT hE
  dsimp only at hb
  have hsumL_eq : (∑ v : Fin 4, windowL (Function.update B v C))
      = windowL (fourTuple C J J J) + windowL (fourTuple J C J J)
        + windowL (fourTuple J J C J) + windowL (fourTuple J J J C) := by
    simpa [B] using sum_update_fourTuple_eq (J := J) (C := C) (F := windowL)
  have hsumT_eq : (∑ v : Fin 4, windowT (Function.update B v C))
      = windowT (fourTuple C J J J) + windowT (fourTuple J C J J)
        + windowT (fourTuple J J C J) + windowT (fourTuple J J J C) := by
    simpa [B] using sum_update_fourTuple_eq (J := J) (C := C) (F := windowT)
  have hsumF_eq : (∑ v : Fin 4, windowFunctional (Function.update B v C))
      = windowFunctional (fourTuple C J J J) + windowFunctional (fourTuple J C J J)
        + windowFunctional (fourTuple J J C J) + windowFunctional (fourTuple J J J C) := by
    simpa [B] using sum_update_fourTuple_eq (J := J) (C := C) (F := windowFunctional)
  have hTsum_lt : (∑ v : Fin 4, windowT (Function.update B v C)) < 4 * εT / c ^ 3 := by
    rw [hsumT_eq]
    simpa [J] using hb.1
  have hFsum_lt : windowFunctional (fourTuple C J J J) + windowFunctional (fourTuple J C J J)
        + windowFunctional (fourTuple J J C J) + windowFunctional (fourTuple J J J C) - 12
        < 4 * εE / c ^ 3 := by
    simpa [J] using hb.2
  have hFsum_lt' : (∑ v : Fin 4, windowFunctional (Function.update B v C)) - 12
        < 4 * εE / c ^ 3 := by
    simpa [hsumF_eq] using hFsum_lt
  have hrel : (∑ v : Fin 4, windowFunctional (Function.update B v C))
      = (∑ v : Fin 4, windowL (Function.update B v C))
        + 3 * (∑ v : Fin 4, windowT (Function.update B v C)) := by
    calc
      (∑ v : Fin 4, windowFunctional (Function.update B v C))
          = ∑ v : Fin 4, (windowL (Function.update B v C)
              + 3 * windowT (Function.update B v C)) := by
                apply Finset.sum_congr rfl; intro v _
                unfold windowFunctional
                ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hLupper : (∑ v : Fin 4, windowL (Function.update B v C)) - 12
      < 4 * εE / c ^ 3 := by
    linarith [hFsum_lt', hrel, hTupd_nonneg]
  linarith [hlower, hLupper]

lemma l1Dist_matchingArray_eq_two_mul_outside
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (p r : Equiv.Perm (Fin q)) :
    l1Dist L (matchingArray p r)
      = 2 * (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          if matchingArray p r x y z = 0 then L x y z else 0) := by
  classical
  have hpass : ∀ x y z, matchingArray p r x y z = 0
      ∨ matchingArray p r x y z = 1 := by
    intro x y z
    unfold matchingArray
    split_ifs <;> simp
  have hpt : ∀ x y z : Fin q, |L x y z - matchingArray p r x y z|
      = (if matchingArray p r x y z = 0 then L x y z else 1 - L x y z) := by
    intro x y z
    rcases hpass x y z with h0 | h1
    · rw [h0]
      simp only [sub_zero, if_true]
      exact abs_of_nonneg (hL.1 x y z)
    · have hle1 : L x y z ≤ 1 := by
        have hzle : L x y z ≤ ∑ z : Fin q, L x y z :=
          Finset.single_le_sum (fun z _ => hL.1 x y z) (Finset.mem_univ z)
        have hylem : (∑ z : Fin q, L x y z) ≤ ∑ y : Fin q, ∑ z : Fin q, L x y z :=
          Finset.single_le_sum (fun y _ => Finset.sum_nonneg (fun z _ => hL.1 x y z))
            (Finset.mem_univ y)
        have hrow := hL.2.1 x
        linarith
      rw [h1]
      have hnot0 : ¬ (1 : ℝ) = 0 := by norm_num
      simp only [if_neg hnot0]
      rw [abs_of_nonpos (by linarith)]
      ring
  let O : ℝ := ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    if matchingArray p r x y z = 0 then L x y z else 0
  let I : ℝ := ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    if matchingArray p r x y z = 1 then L x y z else 0
  let Q1 : ℝ := ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    if matchingArray p r x y z = 1 then (1 : ℝ) else 0
  have hsplit : l1Dist L (matchingArray p r) = O + (Q1 - I) := by
    unfold l1Dist
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          |L x y z - matchingArray p r x y z|)
          = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
              ((if matchingArray p r x y z = 0 then L x y z else 0)
                + (if matchingArray p r x y z = 1 then (1 : ℝ) else 0)
                - (if matchingArray p r x y z = 1 then L x y z else 0)) := by
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro z _
              rw [hpt x y z]
              rcases hpass x y z with h0 | h1
              · simp [h0]
              · simp [h1]
      _ = O + (Q1 - I) := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
              ring
  have hOI : O + I = (q : ℝ) := by
    have htotal := total_mass_eq hL
    calc
      O + I = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, L x y z := by
        unfold O I
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro z _
        rcases hpass x y z with h0 | h1
        · simp [h0]
        · simp [h1]
      _ = (q : ℝ) := htotal
  have hQ1 : Q1 = (q : ℝ) := by
    unfold Q1
    calc
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          if matchingArray p r x y z = 1 then (1 : ℝ) else 0)
          = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, matchingArray p r x y z := by
              apply Finset.sum_congr rfl; intro x _
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro z _
              rcases hpass x y z with h0 | h1
              · simp [h0]
              · simp [h1]
      _ = (q : ℝ) := total_mass_eq (matchingArray_isCoupling p r)
  have hQ1I : Q1 - I = O := by linarith [hOI, hQ1]
  rw [hsplit, hQ1I]
  dsimp [O]
  ring

lemma l1Dist_matchingArray_lt_of_fourCost
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r εT εE c : ℝ}
    (hC : IsCoupling C) (hI : IsCoupling I) (hr0 : 0 ≤ r)
    (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (j : MatchingIndex q) (hc : 0 < c) (hcj : c ≤ w j)
    (hT : windowT (fourTuple C C C C) < εT)
    (hE : windowFunctional (fourTuple C C C C) - 3 < εE)
    (hlaw : GoodMatchingLaw j.1 (j.2 * j.1⁻¹))
    (hfour : FourCostStatement (matchingArray j.1 j.2) j.1) :
    l1Dist C (matchingArray j.1 j.2) < 8 * εE / c ^ 3 := by
  have hmass := mass_outside_J_lt_of_fourCost hqodd hq5 hC hI hr0 hw0 hsum heq
    j hc hcj hT hE hlaw hfour
  have hmass' : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      if matchingArray j.1 j.2 x y z = 0 then C x y z else 0)
      < 4 * εE / c ^ 3 := by
    simpa [Fintype.sum_prod_type] using hmass
  rw [l1Dist_matchingArray_eq_two_mul_outside hC j.1 j.2]
  have h2 := mul_lt_mul_of_pos_left hmass' (by norm_num : (0 : ℝ) < 2)
  have h2' : 2 * (4 * εE / c ^ 3) = 8 * εE / c ^ 3 := by ring
  rw [h2'] at h2
  exact h2

set_option maxHeartbeats 2000000 in
lemma fourCost_weighted_windowL_ge
    (hq : 0 < q)
    {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    {J : Fin q → Fin q → Fin q → ℝ} {p : Equiv.Perm (Fin q)}
    (hcard : (exceptionalSet p).card = 3)
    (hfour : FourCostStatement J p) :
    let B : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple J J J J
    12 + (∑ z : Fin q × Fin q × Fin q,
      if J z.1 z.2.1 z.2.2 = 0 then L z.1 z.2.1 z.2.2 else 0)
      ≤ ∑ v : Fin 4, windowL (Function.update B v L) := by
  classical
  intro B
  let outside : ℝ := ∑ z : Fin q × Fin q × Fin q,
      (if J z.1 z.2.1 z.2.2 = 0 then L z.1 z.2.1 z.2.2 else 0)
  have hsumE3 : (∑ z : Fin q × Fin q × Fin q,
      L z.1 z.2.1 z.2.2 * exceptionalFraction p z) = 3 :=
    sum_mul_exceptionalFraction_eq_three hL hcard
  have hsumfail := sum_windowL_insert_eq_sum_fail hq hL B
  have hRHS : (∑ z : Fin q × Fin q × Fin q,
      L z.1 z.2.1 z.2.2 * (4 * exceptionalFraction p z
        + (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0))) = 12 + outside := by
    calc
      (∑ z : Fin q × Fin q × Fin q,
        L z.1 z.2.1 z.2.2 * (4 * exceptionalFraction p z
          + (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)))
          = (∑ z : Fin q × Fin q × Fin q,
              L z.1 z.2.1 z.2.2 * (4 * exceptionalFraction p z))
            + (∑ z : Fin q × Fin q × Fin q,
              L z.1 z.2.1 z.2.2 *
                (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro z _; ring
      _ = 4 * (∑ z : Fin q × Fin q × Fin q,
              L z.1 z.2.1 z.2.2 * exceptionalFraction p z) + outside := by
                have hA : (∑ z : Fin q × Fin q × Fin q,
                    L z.1 z.2.1 z.2.2 * (4 * exceptionalFraction p z))
                    = 4 * (∑ z : Fin q × Fin q × Fin q,
                        L z.1 z.2.1 z.2.2 * exceptionalFraction p z) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro z _; ring
                have hB' : (∑ z : Fin q × Fin q × Fin q,
                    L z.1 z.2.1 z.2.2 *
                      (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0))
                    = outside := by
                  dsimp [outside]
                  apply Finset.sum_congr rfl; intro z _
                  by_cases hz : J z.1 z.2.1 z.2.2 = 0 <;> simp [hz]
                rw [hA, hB']
      _ = 12 + outside := by rw [hsumE3]; norm_num
  calc
    12 + outside = (∑ z : Fin q × Fin q × Fin q,
        L z.1 z.2.1 z.2.2 * (4 * exceptionalFraction p z
          + (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0))) := hRHS.symm
    _ ≤ (∑ z : Fin q × Fin q × Fin q,
        L z.1 z.2.1 z.2.2 * (∑ v : Fin 4, insertionFail B v z)) := by
          apply Finset.sum_le_sum; intro z _
          apply mul_le_mul_of_nonneg_left _ (hL.1 z.1 z.2.1 z.2.2)
          exact hfour z
    _ = ∑ v : Fin 4, windowL (Function.update B v L) := hsumfail.symm

lemma exceptionalFraction_eq_values (p : Equiv.Perm (Fin q))
    (z : Fin q × Fin q × Fin q) :
    exceptionalFraction p z = 0 ∨ exceptionalFraction p z = 1 / 3
      ∨ exceptionalFraction p z = 2 / 3 ∨ exceptionalFraction p z = 1 := by
  unfold exceptionalFraction
  by_cases h1 : z.1 ∈ exceptionalSet p <;> by_cases h2 : z.2.1 ∈ exceptionalSet p
    <;> by_cases h3 : z.2.2 ∈ exceptionalSet p <;>
      simp [h1, h2, h3] <;> norm_num

set_option maxHeartbeats 4000000 in
lemma l1Dist_paperMatchingArray_lt_of_goodMatchingWeight
    (hfourU : ∀ {q : ℕ} {p R : Equiv.Perm (Fin q)},
      GoodMatchingLaw p R → FourCostStatement (paperMatchingArray p R) p)
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C I : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {r δ ηT ηE ε : ℝ}
    (hC : IsCoupling C) (hI : IsCoupling I) (hr0 : 0 ≤ r)
    (hrpos : 0 < r) (hrlt : r < 1)
    (hw0 : ∀ i, 0 ≤ w i)
    (hsum : (∑ i : MatchingIndex q, w i) + r = 1)
    (heq : ∀ x y z, C x y z =
      (∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z) + r * I x y z)
    (hgood : 1 - 2 * δ < goodMatchingWeight (fun i => w i / (1 - r)))
    (hδ1 : 2 * δ < 1)
    (hδ2 : 2 * δ < ((1 - 2 * δ) / 3) ^ 4)
    (hT : windowT (fourTuple C C C C) < ηT)
    (hE : windowFunctional (fourTuple C C C C) - 3 < ηE)
    (hε : 8 * ηE / ((1 - r) * (1 - 2 * δ) / 3) ^ 3 < ε) :
    ∃ p R : Equiv.Perm (Fin q),
      GoodMatchingLaw p R ∧ l1Dist C (paperMatchingArray p R) < ε := by
  classical
  let w' : MatchingIndex q → ℝ := fun i => w i / (1 - r)
  have h1rpos : 0 < 1 - r := by linarith
  have hw'0 : ∀ i, 0 ≤ w' i := by
    intro i
    exact div_nonneg (hw0 i) h1rpos.le
  have hsumw' : (∑ i : MatchingIndex q, w' i) = 1 := by
    dsimp [w']
    rw [← Finset.sum_div]
    field_simp [h1rpos.ne']
    linarith
  obtain ⟨j, hlaw, hwj⟩ :=
    exists_goodMatchingLaw_of_goodMatchingWeight w' hw'0 hsumw' hδ1 hδ2 hgood
  let p : Equiv.Perm (Fin q) := j.1
  let R : Equiv.Perm (Fin q) := j.2 * j.1⁻¹
  have hRp : R * p = j.2 := by
    dsimp [R, p]
    group
  let c : ℝ := (1 - r) * (1 - 2 * δ) / 3
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hwj' : c ≤ w j := by
    have htmp := hwj
    dsimp [w'] at htmp
    have hw_j : w j = (1 - r) * (w j / (1 - r)) := by
      field_simp [h1rpos.ne']
    rw [hw_j]
    dsimp [c]
    nlinarith
  have hfour : FourCostStatement (matchingArray j.1 j.2) j.1 := by
    have h := hfourU hlaw
    have hp : paperMatchingArray p R = matchingArray j.1 j.2 := by
      dsimp [paperMatchingArray, p, R]
      rw [hRp]
    rw [hp] at h
    exact h
  have hdist := l1Dist_matchingArray_lt_of_fourCost hqodd hq5 hC hI hr0 hw0
    hsum heq j hcpos hwj' hT hE hlaw hfour
  refine ⟨p, R, hlaw, ?_⟩
  have hp : paperMatchingArray p R = matchingArray j.1 j.2 := by
    dsimp [paperMatchingArray, p, R]
    rw [hRp]
  rw [hp]
  exact lt_of_lt_of_le hdist (le_of_lt hε)

lemma l1Dist_paperMatchingArray_lt_of_pure_matchingWeight
    (hfourU : ∀ {q : ℕ} {p R : Equiv.Perm (Fin q)},
      GoodMatchingLaw p R → FourCostStatement (paperMatchingArray p R) p)
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    {C : Fin q → Fin q → Fin q → ℝ}
    {w : MatchingIndex q → ℝ} {δ ηT ηE ε : ℝ}
    (hC : IsCoupling C)
    (hw0 : ∀ i, 0 ≤ w i)
    (hwsum : (∑ i : MatchingIndex q, w i) = 1)
    (heq : ∀ x y z, C x y z =
      ∑ i : MatchingIndex q, w i * matchingArray i.1 i.2 x y z)
    (hgood : 1 - 2 * δ < goodMatchingWeight w)
    (hδ1 : 2 * δ < 1)
    (hδ2 : 2 * δ < ((1 - 2 * δ) / 3) ^ 4)
    (hT : windowT (fourTuple C C C C) < ηT)
    (hE : windowFunctional (fourTuple C C C C) - 3 < ηE)
    (hε : 8 * ηE / ((1 - 2 * δ) / 3) ^ 3 < ε) :
    ∃ p R : Equiv.Perm (Fin q),
      GoodMatchingLaw p R ∧ l1Dist C (paperMatchingArray p R) < ε := by
  classical
  obtain ⟨j, hlaw, hwj⟩ :=
    exists_goodMatchingLaw_of_goodMatchingWeight w hw0 hwsum hδ1 hδ2 hgood
  let p : Equiv.Perm (Fin q) := j.1
  let R : Equiv.Perm (Fin q) := j.2 * j.1⁻¹
  have hRp : R * p = j.2 := by
    dsimp [R, p]; group
  let c : ℝ := (1 - 2 * δ) / 3
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hfour : FourCostStatement (matchingArray j.1 j.2) j.1 := by
    have h := hfourU hlaw
    have hp : paperMatchingArray p R = matchingArray j.1 j.2 := by
      dsimp [paperMatchingArray, p, R]; rw [hRp]
    rw [hp] at h
    exact h
  have hdist := l1Dist_matchingArray_lt_of_fourCost hqodd hq5 hC hC (le_refl 0)
    hw0 (by simpa using hwsum) (by
      intro x y z
      rw [heq x y z]
      ring) j hcpos hwj hT hE hlaw hfour
  refine ⟨p, R, hlaw, ?_⟩
  have hp : paperMatchingArray p R = matchingArray j.1 j.2 := by
    dsimp [paperMatchingArray, p, R]; rw [hRp]
  rw [hp]
  exact lt_of_lt_of_le hdist (le_of_lt hε)

set_option maxHeartbeats 4000000 in
theorem windowRigidity_strongRate_of_fourCost
    (hfourU : ∀ {q : ℕ} {p R : Equiv.Perm (Fin q)},
      GoodMatchingLaw p R → FourCostStatement (paperMatchingArray p R) p)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n)) (hq5 : ∀ n, 5 ≤ qseq n)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hCseq : ∀ n, IsCoupling (Cseq n))
    (wseq : (n : ℕ) →
      (Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n))) → ℝ)
    (rseq : ℕ → ℝ)
    (Iseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hw0 : ∀ n p, 0 ≤ wseq n p) (hr0 : ∀ n, 0 ≤ rseq n)
    (hsum : ∀ n, (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
      wseq n p) + rseq n = 1)
    (hI : ∀ n, 0 < rseq n → IsCoupling (Iseq n) ∧ Irreducible (Iseq n))
    (heq : ∀ n x y z, Cseq n x y z =
      (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p * matchingArray p.1 p.2 x y z) + rseq n * Iseq n x y z)
    (hT : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N,
      windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
        < ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10))
    (hE : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N,
      windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3
        < ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r
          ∧ l1Dist (Cseq n) (paperMatchingArray p r) < ε := by
  classical
  have hrtend := irreducible_weight_tends_zero_of_strong_rate qseq hqodd hq5
    Cseq hCseq wseq rseq Iseq hw0 hr0 hsum hI heq hT hE
  intro ε hεpos
  let δ : ℝ := 1 / 1000
  let η : ℝ := min (ε / 20000) (1 / 20000)
  have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
  have hηeps : η ≤ ε / 20000 := min_le_left _ _
  have hηsmall : η ≤ 1 / 20000 := min_le_right _ _
  have hδ1 : 2 * δ < 1 := by dsimp [δ]; norm_num
  have hδ2 : 2 * δ < ((1 - 2 * δ) / 3) ^ 4 := by dsimp [δ]; norm_num
  have hc0geom : (1 / 4 : ℝ) ≤ (1 - 2 * δ) / 3 := by dsimp [δ]; norm_num
  have hc0cube : (1 / 64 : ℝ) ≤ ((1 - 2 * δ) / 3) ^ 3 := by
    calc
      (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ 3 := by norm_num
      _ ≤ ((1 - 2 * δ) / 3) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hc0geom 3
  have hεpure : 8 * η / ((1 - 2 * δ) / 3) ^ 3 < ε := by
    have h := mul_le_mul_of_nonneg_left hηeps (by norm_num : (0 : ℝ) ≤ 8 / ((1 - 2 * δ) / 3) ^ 3)
    have hcoef : (8 : ℝ) / ((1 - 2 * δ) / 3) ^ 3 ≤ 512 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hc0cube]
    calc
      8 * η / ((1 - 2 * δ) / 3) ^ 3
          = (8 / ((1 - 2 * δ) / 3) ^ 3) * η := by ring
      _ ≤ (8 / ((1 - 2 * δ) / 3) ^ 3) * (ε / 20000) := h
      _ ≤ 512 * (ε / 20000) := by
            exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ < ε := by nlinarith
  obtain ⟨N0, hN0⟩ := hrtend (1 / 2) (by norm_num)
  let ρ : ℝ := min 1 η
  have hρpos : 0 < ρ := lt_min (by norm_num) hηpos
  obtain ⟨NT, hNT⟩ := hT ρ hρpos
  obtain ⟨NE, hNE⟩ := hE ρ hρpos
  have hbound_le : ∀ n, ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10) ≤ η := by
    intro n
    have hρle1 : ρ ≤ 1 := min_le_left _ _
    have hρleη : ρ ≤ η := min_le_right _ _
    have hρ0 : 0 ≤ ρ := le_of_lt hρpos
    have hpow : ρ ^ 4 ≤ ρ := by
      have h2 : ρ ^ 4 ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρle1 (by norm_num)
      simpa using h2
    have hden : (1 : ℝ) ≤ 1000000 * ((qseq n : ℝ) + 1) ^ 10 := by
      have hx1 : (1 : ℝ) ≤ (qseq n : ℝ) + 1 := by
        have hq0 : (0 : ℝ) ≤ (qseq n : ℝ) := Nat.cast_nonneg _
        linarith
      have hp1 : (1 : ℝ) ≤ ((qseq n : ℝ) + 1) ^ 10 := one_le_pow₀ hx1
      nlinarith
    have hqnonneg : 0 ≤ ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10) := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1000000 * ((qseq n : ℝ) + 1) ^ 10)]
    nlinarith [le_trans hpow hρleη, hρ0]
  refine ⟨max N0 (max NT NE), ?_⟩
  intro n hn
  have hN0n : N0 ≤ n := le_trans (le_max_left N0 (max NT NE)) hn
  have hmaxNTNE : max NT NE ≤ n := le_trans (le_max_right N0 (max NT NE)) hn
  have hNTn : NT ≤ n := le_trans (le_max_left NT NE) hmaxNTNE
  have hNEn : NE ≤ n := le_trans (le_max_right NT NE) hmaxNTNE
  have hTη : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) < η :=
    lt_of_lt_of_le (hNT n hNTn) (hbound_le n)
  have hEη : windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3 < η :=
    lt_of_lt_of_le (hNE n hNEn) (hbound_le n)
  have hrle : rseq n ≤ 1 / 2 := le_of_lt (hN0 n hN0n)
  have hrlt : rseq n < 1 := lt_of_le_of_lt hrle (by norm_num)
  have hηδ : η ≤ δ := by
    have h1 : η ≤ 1 / 20000 := hηsmall
    dsimp [δ]
    linarith
  have hTδ : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) < δ :=
    lt_of_lt_of_le hTη hηδ
  have hEδ : windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3 < δ :=
    lt_of_lt_of_le hEη hηδ
  by_cases hrz : rseq n = 0
  · have hsumw : (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p) = 1 := by
      have h := hsum n
      rw [hrz] at h
      simpa using h
    have heqpure : ∀ x y z, Cseq n x y z =
        ∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
          wseq n p * matchingArray p.1 p.2 x y z := by
      intro x y z
      have h := heq n x y z
      rw [hrz] at h
      simpa using h
    let M : Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ :=
      fun x y z => ∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p * matchingArray p.1 p.2 x y z
    have hCmix : M = Cseq n := by
      funext x y z
      exact (heqpure x y z).symm
    have hTδ' : windowT (fourTuple M M M M) < δ := by
      simpa [hCmix] using hTδ
    have hEδ' : windowFunctional (fourTuple M M M M) - 3 < δ := by
      simpa [hCmix] using hEδ
    have hgood0 := matching_good_weight_ge_one_sub_two_mul (hqodd n) (hq5 n)
      (wseq n) (hw0 n) hsumw hTδ' hEδ'
    exact l1Dist_paperMatchingArray_lt_of_pure_matchingWeight hfourU (hqodd n) (hq5 n)
      (hCseq n) (hw0 n) hsumw heqpure hgood0 hδ1 hδ2 hTη hEη hεpure
  · have hrpos : 0 < rseq n := lt_of_le_of_ne (hr0 n) (Ne.symm hrz)
    have hIc : IsCoupling (Iseq n) := (hI n hrpos).1
    have hrge : (1 / 2 : ℝ) ≤ 1 - rseq n := by linarith
    have hpow : ((1 / 2 : ℝ)) ^ 4 ≤ (1 - rseq n) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hrge 4
    have hden : (1 / 16000 : ℝ) ≤ (1 - rseq n) ^ 4 * δ := by
      dsimp [δ]
      nlinarith [hpow]
    have hηltden : η < (1 - rseq n) ^ 4 * δ := by
      dsimp [δ] at hden ⊢
      linarith [hηsmall, hden]
    have hTscaled : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
        < (1 - rseq n) ^ 4 * δ := lt_of_lt_of_le hTη (le_of_lt hηltden)
    have hEscaled : windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3
        < (1 - rseq n) ^ 4 * δ := lt_of_lt_of_le hEη (le_of_lt hηltden)
    have hgoodPos := matching_decomposition_good_weight_ge (hqodd n) (hq5 n)
      (hCseq n) hIc (hw0 n) hrpos hrlt (hsum n) (heq n) hTscaled hEscaled
    have hcge : (1 / 8 : ℝ) ≤ (1 - rseq n) * (1 - 2 * δ) / 3 := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - rseq n := by linarith
      nlinarith [hc0geom]
    have hccube : (1 / 512 : ℝ) ≤ ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3 := by
      calc
        (1 / 512 : ℝ) = (1 / 8 : ℝ) ^ 3 := by norm_num
        _ ≤ ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hcge 3
    have hεstep : 8 * η / ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3 < ε := by
      have hcoef : (8 : ℝ) / ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3 ≤ 4096 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hccube]
      calc
        8 * η / ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3
            = (8 / ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3) * η := by ring
        _ ≤ 4096 * (ε / 20000) := by
              exact mul_le_mul hcoef hηeps (by positivity) (by norm_num)
        _ < ε := by nlinarith
    exact l1Dist_paperMatchingArray_lt_of_goodMatchingWeight hfourU (hqodd n) (hq5 n)
      (hCseq n) hIc (hr0 n) hrpos hrlt (hw0 n) (hsum n) (heq n)
      hgoodPos hδ1 hδ2 hTη hEη hεstep

lemma fourCostStatement_iff_count
    (J : Fin q → Fin q → Fin q → ℝ) (p : Equiv.Perm (Fin q)) :
    FourCostStatement J p ↔
      ∀ z : Fin q × Fin q × Fin q,
        3 * (∑ v : Fin 4, insertionFail (fourTuple J J J J) v z)
          ≥ 4 * ((if z.1 ∈ exceptionalSet p then (1 : ℝ) else 0)
            + (if z.2.1 ∈ exceptionalSet p then (1 : ℝ) else 0)
            + (if z.2.2 ∈ exceptionalSet p then (1 : ℝ) else 0))
            + 3 * (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0) := by
  unfold FourCostStatement
  constructor
  · intro h z
    have hz := h z
    unfold exceptionalFraction at hz
    linarith
  · intro h z
    have hz := h z
    unfold exceptionalFraction
    linarith

lemma mem_exceptionalSet_iff {p : Equiv.Perm (Fin q)} {x : Fin q} :
    x ∈ exceptionalSet p ↔ (p ^ 2) x ≠ x := by
  unfold exceptionalSet
  exact Equiv.Perm.mem_supportFinset_iff

lemma exceptionalSet_pow_two_ne {p : Equiv.Perm (Fin q)} {x : Fin q}
    (hx : x ∈ exceptionalSet p) : (p ^ 2) x ≠ x := by
  exact (mem_exceptionalSet_iff).mp hx

lemma exceptionalSet_maps {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    {x : Fin q} (hx : x ∈ exceptionalSet p) : p x ∈ exceptionalSet p := by
  rw [mem_exceptionalSet_iff] at hx ⊢
  intro hfix
  apply hx
  apply p.injective
  simpa [pow_two, Equiv.Perm.mul_apply] using hfix

lemma outside_exceptionalSet_pow_two_eq {p : Equiv.Perm (Fin q)} {x : Fin q}
    (hx : x ∉ exceptionalSet p) : (p ^ 2) x = x := by
  by_contra h
  exact hx ((mem_exceptionalSet_iff).mpr h)

lemma goodMatchingLaw_p_ne_self {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) (x : Fin q) : p x ≠ x := by
  classical
  intro hpx
  have hmoved : (Finset.univ.filter (fun y : Fin q => p y ≠ y)).card = q := by
    simpa [movedCount] using GoodMatchingLaw_movedCount_eq h
  have hsub : (Finset.univ.filter (fun y : Fin q => p y ≠ y))
      ⊆ Finset.univ.erase x := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ y⟩
    intro hyx
    subst y
    exact hy.2 hpx
  have hcardle := Finset.card_le_card hsub
  have herase : (Finset.univ.erase x).card = q - 1 := by simp
  omega

lemma exceptionalSet_symm_maps {p : Equiv.Perm (Fin q)} {y : Fin q}
    (hy : y ∈ exceptionalSet p) : p.symm y ∈ exceptionalSet p := by
  by_contra hs
  have hfix := outside_exceptionalSet_pow_two_eq hs
  have hfix' : p (p (p.symm y)) = p.symm y := by
    simpa [pow_two, Equiv.Perm.mul_apply] using hfix
  have hpy : p y = p.symm y := by simpa using hfix'
  have hyfix : (p ^ 2) y = y := by
    rw [pow_two, Equiv.Perm.mul_apply, hpy, Equiv.apply_symm_apply]
  exact (mem_exceptionalSet_iff.mp hy) hyfix

lemma exceptionalSet_eq_orbit {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {x : Fin q} (hx : x ∈ exceptionalSet p) :
    exceptionalSet p = {x, p x, (p ^ 2) x} := by
  classical
  have hxS : x ∈ exceptionalSet p := hx
  have hpxS : p x ∈ exceptionalSet p := exceptionalSet_maps h hxS
  have hp2xS : (p ^ 2) x ∈ exceptionalSet p := exceptionalSet_maps h hpxS
  have hsub : ({x, p x, (p ^ 2) x} : Finset (Fin q)) ⊆ exceptionalSet p := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hxS
    · exact hpxS
    · exact hp2xS
  have hxx : x ≠ p x := (goodMatchingLaw_p_ne_self h x).symm
  have hx2 : x ≠ (p ^ 2) x := by
    intro hxx2
    exact (mem_exceptionalSet_iff.mp hxS) hxx2.symm
  have hpx2 : p x ≠ (p ^ 2) x := by
    intro h1
    apply hxx
    apply p.injective
    simpa [pow_two, Equiv.Perm.mul_apply] using h1
  have hcard3 : ({x, p x, (p ^ 2) x} : Finset (Fin q)).card = 3 := by
    have hx_not : x ∉ ({p x, (p ^ 2) x} : Finset (Fin q)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hxx h
      · exact hx2 h
    have hpx_not : p x ∉ ({((p ^ 2) x)} : Finset (Fin q)) := by
      simp only [Finset.mem_singleton]
      exact hpx2
    rw [Finset.card_insert_of_notMem hx_not,
      Finset.card_insert_of_notMem hpx_not, Finset.card_singleton]
  have hcardS : (exceptionalSet p).card = 3 :=
    exceptionalSet_card_of_goodMatchingLaw h
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hcardS])).symm

lemma exceptionalSet_pow_three {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {x : Fin q} (hx : x ∈ exceptionalSet p) :
    (p ^ 3) x = x := by
  classical
  have hpxS : p x ∈ exceptionalSet p := exceptionalSet_maps h hx
  have hp2xS : (p ^ 2) x ∈ exceptionalSet p := exceptionalSet_maps h hpxS
  have hp3xS : (p ^ 3) x ∈ exceptionalSet p := by
    have := exceptionalSet_maps h hp2xS
    simpa [pow_succ, Equiv.Perm.mul_apply] using this
  have horbit := exceptionalSet_eq_orbit h hx
  rw [horbit] at hp3xS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp3xS
  rcases hp3xS with h3 | h3 | h3
  · exact h3
  · exfalso
    have h2 : (p ^ 2) x = x := by
      apply p.injective
      simpa [pow_succ, pow_two, Equiv.Perm.mul_apply] using h3
    exact (mem_exceptionalSet_iff.mp hx) h2
  · exfalso
    have h1 : p x = x := by
      apply p.injective
      simpa [pow_succ, pow_two, Equiv.Perm.mul_apply] using h3
    exact goodMatchingLaw_p_ne_self h x h1

lemma paperMatchingArray_apply (p R : Equiv.Perm (Fin q)) (x y z : Fin q) :
    paperMatchingArray p R x y z
      = if y = p x ∧ z = R (p x) then 1 else 0 := rfl

lemma paperMatchingArray_eq_zero_iff (p R : Equiv.Perm (Fin q)) (x y z : Fin q) :
    paperMatchingArray p R x y z = 0
      ↔ ¬ (y = p x ∧ z = R (p x)) := by
  rw [paperMatchingArray_apply]
  split_ifs <;> simp_all

lemma paperMatchingArray_eq_one_iff (p R : Equiv.Perm (Fin q)) (x y z : Fin q) :
    paperMatchingArray p R x y z = 1
      ↔ y = p x ∧ z = R (p x) := by
  rw [paperMatchingArray_apply]
  split_ifs <;> simp_all

lemma paperMatchingArray_support_eq (p R : Equiv.Perm (Fin q)) :
    (Finset.univ.filter (fun x : Fin q =>
      paperMatchingArray p R x (p x) (R (p x)) = 1)) = Finset.univ := by
  ext x
  simp [paperMatchingArray_apply]

lemma paperMatchingArray_self (p : Equiv.Perm (Fin q)) :
    paperMatchingArray p p = matchingArray p (p ^ 2) := by
  unfold paperMatchingArray
  rw [pow_two]

lemma paperMatchingArray_inv (p : Equiv.Perm (Fin q)) :
    paperMatchingArray p p⁻¹ = matchingArray p 1 := by
  unfold paperMatchingArray
  rw [inv_mul_cancel]

lemma paperMatchingArray_eq_self_or_inv {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) :
    paperMatchingArray p R = matchingArray p (p ^ 2)
      ∨ paperMatchingArray p R = matchingArray p 1 := by
  rcases h with ⟨k, hcycle, hk, hR | hR⟩
  · left
    rw [hR]
    exact paperMatchingArray_self p
  · right
    rw [hR]
    exact paperMatchingArray_inv p

lemma fourCostStatement_paperMatchingArray_of_two
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (h1 : FourCostStatement (matchingArray p (p ^ 2)) p)
    (h2 : FourCostStatement (matchingArray p 1) p) :
    FourCostStatement (paperMatchingArray p R) p := by
  rcases paperMatchingArray_eq_self_or_inv h with hJ | hJ
  · exact Eq.mpr (congrArg (fun J => FourCostStatement J p) hJ) h1
  · exact Eq.mpr (congrArg (fun J => FourCostStatement J p) hJ) h2

lemma outside_exceptionalSet_apply_apply {p : Equiv.Perm (Fin q)} {x : Fin q}
    (hx : x ∉ exceptionalSet p) : p (p x) = x := by
  simpa [pow_two, Equiv.Perm.mul_apply] using outside_exceptionalSet_pow_two_eq hx

lemma outside_exceptionalSet_symm_eq {p : Equiv.Perm (Fin q)} {x : Fin q}
    (hx : x ∉ exceptionalSet p) : p.symm x = p x := by
  apply p.injective
  rw [Equiv.apply_symm_apply, outside_exceptionalSet_apply_apply hx]

lemma exceptionalSet_apply_apply_eq_of_not_mem {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {x : Fin q} (hx : x ∉ exceptionalSet p) :
    p (p x) = x := outside_exceptionalSet_apply_apply hx

lemma exceptionalSet_symm_eq_pow_two {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {x : Fin q} (hx : x ∈ exceptionalSet p) :
    p.symm x = (p ^ 2) x := by
  apply p.injective
  calc
    p (p.symm x) = x := Equiv.apply_symm_apply p x
    _ = p (p (p x)) := by
          symm
          simpa [pow_succ, Equiv.Perm.mul_apply] using exceptionalSet_pow_three h hx
    _ = p ((p ^ 2) x) := by simp [pow_two, Equiv.Perm.mul_apply]

lemma exceptionalSet_pow_two_pow_two {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {x : Fin q} (hx : x ∈ exceptionalSet p) :
    (p ^ 2) ((p ^ 2) x) = p x := by
  have h4 : (p ^ 4) x = p x := by
    have := congrArg (fun y => p y) (exceptionalSet_pow_three h hx)
    simpa [pow_succ, Equiv.Perm.mul_apply] using this
  simpa [pow_succ, pow_two, Equiv.Perm.mul_apply] using h4

lemma exceptionalSet_apply_pow_three {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {x : Fin q} (hx : x ∈ exceptionalSet p) :
    p x ∈ exceptionalSet p ∧ (p ^ 2) x ∈ exceptionalSet p := by
  exact ⟨exceptionalSet_maps h hx, exceptionalSet_maps h (exceptionalSet_maps h hx)⟩

lemma sum_support_insertionFail_eq_twelve {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) :
    (∑ z : Fin q × Fin q × Fin q,
      paperMatchingArray p R z.1 z.2.1 z.2.2 *
        (∑ v : Fin 4, insertionFail
          (fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
            (paperMatchingArray p R) (paperMatchingArray p R)) v z)) = 12 := by
  classical
  let J : Fin q → Fin q → Fin q → ℝ := paperMatchingArray p R
  have hqpos : 0 < q := by
    rcases h with ⟨k, hc, hk, hr⟩
    omega
  have hJc : IsCoupling J := paperMatchingArray_isCoupling p R
  have hsumfail := sum_windowL_insert_eq_sum_fail hqpos hJc
    (fourTuple J J J J)
  have hLHS : (∑ v : Fin 4, windowL (Function.update (fourTuple J J J J) v J)) = 12 := by
    have hwin : ∀ v : Fin 4,
        windowL (Function.update (fourTuple J J J J) v J) = 3 := by
      intro v
      have hfour : fourTuple J J J J = (fun _ : Fin 4 => J) := by
        funext u
        fin_cases u <;> simp [fourTuple]
      have hsame : Function.update (fourTuple J J J J) v J = fourTuple J J J J := by
        rw [hfour]
        funext u x y z
        by_cases huv : u = v
        · subst u; simp
        · simp [Function.update_apply, huv]
      rw [hsame]
      exact GoodMatchingLaw_windowL_eq_three h
    simp [hwin]
    norm_num
  rw [hLHS] at hsumfail
  simpa [J] using hsumfail.symm

noncomputable def relabelArray (σ : Equiv.Perm (Fin q))
    (L : Fin q → Fin q → Fin q → ℝ) : Fin q → Fin q → Fin q → ℝ :=
  fun x y z => L (σ x) (σ y) (σ z)

lemma margXY_relabel (σ : Equiv.Perm (Fin q))
    (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) :
    margXY (relabelArray σ L) a b = margXY L (σ a) (σ b) := by
  unfold margXY relabelArray
  exact Equiv.sum_comp σ (fun z => L (σ a) (σ b) z)

lemma margXZ_relabel (σ : Equiv.Perm (Fin q))
    (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) :
    margXZ (relabelArray σ L) a b = margXZ L (σ a) (σ b) := by
  unfold margXZ relabelArray
  exact Equiv.sum_comp σ (fun y => L (σ a) y (σ b))

lemma margYZ_relabel (σ : Equiv.Perm (Fin q))
    (L : Fin q → Fin q → Fin q → ℝ) (a b : Fin q) :
    margYZ (relabelArray σ L) a b = margYZ L (σ a) (σ b) := by
  unfold margYZ relabelArray
  exact Equiv.sum_comp σ (fun x => L x (σ a) (σ b))

lemma localMarg_relabel (σ : Equiv.Perm (Fin q))
    (L : Fin q → Fin q → Fin q → ℝ) (i j : Fin 3) (a b : Fin q) :
    localMarg (relabelArray σ L) i j a b = localMarg L i j (σ a) (σ b) := by
  unfold localMarg
  fin_cases i <;> fin_cases j <;>
    simp [margXY_relabel, margXZ_relabel, margYZ_relabel]

lemma marginAt_relabel (σ : Equiv.Perm (Fin q))
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v pred succ : Fin 4)
    (a b : Fin q) :
    marginAt (fun i => relabelArray σ (L i)) v pred succ a b
      = marginAt L v pred succ (σ a) (σ b) := by
  unfold marginAt
  split_ifs <;> simp [localMarg_relabel]

noncomputable def relabelMatrix (σ : Equiv.Perm (Fin q))
    (M : Fin q → Fin q → ℝ) : Fin q → Fin q → ℝ :=
  fun a b => M (σ a) (σ b)

lemma trace4_relabelMatrix (σ : Equiv.Perm (Fin q))
    (U V W X : Fin q → Fin q → ℝ) :
    trace4 (relabelMatrix σ U) (relabelMatrix σ V)
      (relabelMatrix σ W) (relabelMatrix σ X) = trace4 U V W X := by
  unfold trace4 relabelMatrix
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
        U (σ a) (σ b) * V (σ b) (σ c) * W (σ c) (σ d) * X (σ d) (σ a))
        = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
            U a (σ b) * V (σ b) (σ c) * W (σ c) (σ d) * X (σ d) a := by
          exact Equiv.sum_comp σ (fun a : Fin q => ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
            U a (σ b) * V (σ b) (σ c) * W (σ c) (σ d) * X (σ d) a)
    _ = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
            U a b * V b (σ c) * W (σ c) (σ d) * X (σ d) a := by
          apply Finset.sum_congr rfl; intro a _
          exact Equiv.sum_comp σ (fun b : Fin q => ∑ c : Fin q, ∑ d : Fin q,
            U a b * V b (σ c) * W (σ c) (σ d) * X (σ d) a)
    _ = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
            U a b * V b c * W c (σ d) * X (σ d) a := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          exact Equiv.sum_comp σ (fun c : Fin q => ∑ d : Fin q,
            U a b * V b c * W c (σ d) * X (σ d) a)
    _ = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
            U a b * V b c * W c d * X d a := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _
          exact Equiv.sum_comp σ (fun d : Fin q => U a b * V b c * W c d * X d a)

lemma quadOriented_relabel (σ : Equiv.Perm (Fin q))
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (a b c d : Fin 4) :
    quadOriented (fun i => relabelArray σ (L i)) a b c d
      = quadOriented L a b c d := by
  unfold quadOriented
  have e1 : marginAt (fun i => relabelArray σ (L i)) a d b
      = relabelMatrix σ (marginAt L a d b) := by
    funext x y; exact marginAt_relabel σ L a d b x y
  have e2 : marginAt (fun i => relabelArray σ (L i)) b a c
      = relabelMatrix σ (marginAt L b a c) := by
    funext x y; exact marginAt_relabel σ L b a c x y
  have e3 : marginAt (fun i => relabelArray σ (L i)) c b d
      = relabelMatrix σ (marginAt L c b d) := by
    funext x y; exact marginAt_relabel σ L c b d x y
  have e4 : marginAt (fun i => relabelArray σ (L i)) d c a
      = relabelMatrix σ (marginAt L d c a) := by
    funext x y; exact marginAt_relabel σ L d c a x y
  rw [e1, e2, e3, e4]
  exact trace4_relabelMatrix σ _ _ _ _

lemma windowL_relabel (σ : Equiv.Perm (Fin q))
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    windowL (fun i => relabelArray σ (L i)) = windowL L := by
  unfold windowL
  simp_rw [quadOriented_relabel]

lemma relabelArray_singleTriple (σ : Equiv.Perm (Fin q)) (x y z : Fin q) :
    relabelArray σ (singleTriple x y z)
      = singleTriple (σ.symm x) (σ.symm y) (σ.symm z) := by
  funext a b c
  unfold relabelArray singleTriple
  by_cases h : a = σ.symm x ∧ b = σ.symm y ∧ c = σ.symm z
  · have hσ : σ a = x ∧ σ b = y ∧ σ c = z := by
      rcases h with ⟨h1, h2, h3⟩
      constructor
      · rw [h1, Equiv.apply_symm_apply]
      · constructor
        · rw [h2, Equiv.apply_symm_apply]
        · rw [h3, Equiv.apply_symm_apply]
    rw [if_pos hσ, if_pos h]
  · have hσ : ¬ (σ a = x ∧ σ b = y ∧ σ c = z) := by
      intro h'
      apply h
      constructor
      · rw [← σ.symm_apply_apply a, h'.1]
      · constructor
        · rw [← σ.symm_apply_apply b, h'.2.1]
        · rw [← σ.symm_apply_apply c, h'.2.2]
    rw [if_neg hσ, if_neg h]

lemma update_relabel (σ : Equiv.Perm (Fin q))
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4)
    (L : Fin q → Fin q → Fin q → ℝ) :
    (fun i => relabelArray σ (Function.update B v L i))
      = Function.update (fun i => relabelArray σ (B i)) v (relabelArray σ L) := by
  funext i x y z
  by_cases hi : i = v
  · subst i
    simp [relabelArray]
  · simp [hi, relabelArray]

lemma insertionTripleCost_relabel (σ : Equiv.Perm (Fin q))
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4) (x y z : Fin q) :
    insertionTripleCost (fun i => relabelArray σ (B i)) v
        (σ.symm x, σ.symm y, σ.symm z)
      = insertionTripleCost B v (x, y, z) := by
  unfold insertionTripleCost
  have hL : relabelArray σ (singleTriple x y z)
      = singleTriple (σ.symm x) (σ.symm y) (σ.symm z) :=
    relabelArray_singleTriple σ x y z
  have hup := update_relabel σ B v (singleTriple x y z)
  have hup' : Function.update (fun i => relabelArray σ (B i)) v
        (singleTriple (σ.symm x) (σ.symm y) (σ.symm z))
      = fun i => relabelArray σ
          (Function.update B v (singleTriple x y z) i) := by
    rw [← hL]
    exact hup.symm
  rw [hup']
  exact windowL_relabel σ _

lemma insertionFail_relabel (σ : Equiv.Perm (Fin q))
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4) (x y z : Fin q) :
    insertionFail (fun i => relabelArray σ (B i)) v
        (σ.symm x, σ.symm y, σ.symm z)
      = insertionFail B v (x, y, z) := by
  unfold insertionFail
  rw [insertionTripleCost_relabel]

lemma mem_exceptionalSet_conj (σ p : Equiv.Perm (Fin q)) (x : Fin q) :
    x ∈ exceptionalSet (σ.symm * p * σ) ↔ σ x ∈ exceptionalSet p := by
  rw [mem_exceptionalSet_iff, mem_exceptionalSet_iff]
  have hconj : ((σ.symm * p * σ) ^ 2) x = σ.symm ((p ^ 2) (σ x)) := by
    simp [pow_two, Equiv.Perm.mul_apply]
  rw [hconj]
  constructor
  · intro h hfix
    apply h
    rw [hfix, Equiv.symm_apply_apply]
  · intro h hfix
    apply h
    have := congrArg (fun y => σ y) hfix
    simpa using this

lemma exceptionalFraction_conj (σ p : Equiv.Perm (Fin q))
    (z : Fin q × Fin q × Fin q) :
    exceptionalFraction (σ.symm * p * σ)
      (σ.symm z.1, σ.symm z.2.1, σ.symm z.2.2)
      = exceptionalFraction p z := by
  unfold exceptionalFraction
  simp only [mem_exceptionalSet_conj]
  simp [Equiv.apply_symm_apply]

lemma relabelArray_fourTuple (σ : Equiv.Perm (Fin q))
    (J : Fin q → Fin q → Fin q → ℝ) :
    (fun i => relabelArray σ (fourTuple J J J J i))
      = fourTuple (relabelArray σ J) (relabelArray σ J)
          (relabelArray σ J) (relabelArray σ J) := by
  funext i
  fin_cases i <;> rfl

lemma relabelArray_paperMatchingArray (σ p R : Equiv.Perm (Fin q)) :
    relabelArray σ (paperMatchingArray p R)
      = paperMatchingArray (σ.symm * p * σ) (σ.symm * R * σ) := by
  funext x y z
  unfold relabelArray paperMatchingArray matchingArray
  simp [Equiv.Perm.mul_apply]
  have hj : (σ y = p (σ x) ∧ σ z = R (p (σ x)))
      ↔ (y = σ.symm (p (σ x)) ∧ z = σ.symm (R (p (σ x)))) := by
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [← h1]; simp
      · rw [← h2]; simp
    · rintro ⟨h1, h2⟩
      constructor
      · have := congrArg (fun t => σ t) h1
        simpa using this
      · have := congrArg (fun t => σ t) h2
        simpa using this
  simp only [hj]

lemma FourCostStatement_conj (σ : Equiv.Perm (Fin q))
    {J : Fin q → Fin q → Fin q → ℝ} {p : Equiv.Perm (Fin q)}
    (h : FourCostStatement J p) :
    FourCostStatement (relabelArray σ J) (σ.symm * p * σ) := by
  classical
  intro z
  let w : Fin q × Fin q × Fin q := (σ z.1, σ z.2.1, σ z.2.2)
  have hz := h w
  have hsum : (∑ v : Fin 4,
      insertionFail (fourTuple (relabelArray σ J) (relabelArray σ J)
        (relabelArray σ J) (relabelArray σ J)) v z)
      = ∑ v : Fin 4, insertionFail (fourTuple J J J J) v w := by
    apply Finset.sum_congr rfl
    intro v _
    have hv := insertionFail_relabel σ (fourTuple J J J J) v w.1 w.2.1 w.2.2
    rw [relabelArray_fourTuple] at hv
    simpa [w] using hv
  have hfrac0 := exceptionalFraction_conj σ p w
  have hfrac : exceptionalFraction (σ.symm * p * σ) z = exceptionalFraction p w := by
    simpa [w] using hfrac0
  have hJz : (if relabelArray σ J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)
      = if J w.1 w.2.1 w.2.2 = 0 then (1 : ℝ) else 0 := by
    rfl
  rw [hsum, hfrac, hJz]
  exact hz

lemma FourCostStatement_paperMatchingArray_conj
    (σ p R : Equiv.Perm (Fin q))
    (h : FourCostStatement (paperMatchingArray p R) p) :
    FourCostStatement (paperMatchingArray (σ.symm * p * σ) (σ.symm * R * σ))
      (σ.symm * p * σ) := by
  have h' := FourCostStatement_conj σ h
  have hJ := relabelArray_paperMatchingArray σ p R
  exact Eq.mp (congrArg (fun J => FourCostStatement J (σ.symm * p * σ)) hJ) h'

lemma fourCostStatement_of_canonical_cycleType
    {q k : ℕ} {pc p R : Equiv.Perm (Fin q)}
    (hpc : pc.cycleType = Multiset.replicate k 2 + ({3} : Multiset ℕ))
    (hpcyc : p.cycleType = Multiset.replicate k 2 + ({3} : Multiset ℕ))
    (hR : R = p ∨ R = p⁻¹)
    (hself : FourCostStatement (paperMatchingArray pc pc) pc)
    (hinv : FourCostStatement (paperMatchingArray pc pc⁻¹) pc) :
    FourCostStatement (paperMatchingArray p R) p := by
  have hconj : IsConj pc p :=
    (Equiv.Perm.isConj_iff_cycleType_eq).mpr (hpc.trans hpcyc.symm)
  rw [isConj_iff] at hconj
  rcases hconj with ⟨σ, hσ⟩
  have hσinv : σ * pc⁻¹ * σ⁻¹ = p⁻¹ := by
    rw [← hσ]
    group
  rcases hR with hR | hR
  · have h1 := FourCostStatement_paperMatchingArray_conj σ.symm pc pc hself
    simp only [Equiv.symm_symm] at h1
    change FourCostStatement (paperMatchingArray (σ * pc * σ⁻¹) (σ * pc * σ⁻¹))
      (σ * pc * σ⁻¹) at h1
    rw [hσ] at h1
    simpa [hR] using h1
  · have h2 := FourCostStatement_paperMatchingArray_conj σ.symm pc pc⁻¹ hinv
    simp only [Equiv.symm_symm] at h2
    change FourCostStatement (paperMatchingArray (σ * pc * σ⁻¹) (σ * pc⁻¹ * σ⁻¹))
      (σ * pc * σ⁻¹) at h2
    rw [hσ, hσinv] at h2
    simpa [hR] using h2

lemma canonicalCyclePerm_exists (k : ℕ) :
    ∃ g : Equiv.Perm (Fin (2 * k + 3)),
      g.cycleType = Multiset.replicate k 2 + ({3} : Multiset ℕ) :=
  (Equiv.Perm.exists_with_cycleType_iff
    (α := Fin (2 * k + 3))
    (m := Multiset.replicate k 2 + ({3} : Multiset ℕ))).mpr (by
      constructor
      · simp [Multiset.sum_replicate]
        omega
      · intro a ha
        simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at ha
        rcases ha with ⟨i, hi, rfl⟩ | rfl <;> omega)

noncomputable def canonicalCyclePerm (k : ℕ) : Equiv.Perm (Fin (2 * k + 3)) :=
  Classical.choose (canonicalCyclePerm_exists k)

lemma canonicalCyclePerm_cycleType (k : ℕ) :
    (canonicalCyclePerm k).cycleType
      = Multiset.replicate k 2 + ({3} : Multiset ℕ) := by
  exact Classical.choose_spec (canonicalCyclePerm_exists k)

lemma fourCostStatement_all_of_canonicalCyclePerm
    (h : ∀ k : ℕ,
      FourCostStatement (paperMatchingArray (canonicalCyclePerm k) (canonicalCyclePerm k))
          (canonicalCyclePerm k)
        ∧ FourCostStatement
            (paperMatchingArray (canonicalCyclePerm k) (canonicalCyclePerm k)⁻¹)
            (canonicalCyclePerm k))
    {q : ℕ} {p R : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p R) :
    FourCostStatement (paperMatchingArray p R) p := by
  rcases hp with ⟨k, hcyc, hq, hR⟩
  subst q
  have hk := h k
  exact fourCostStatement_of_canonical_cycleType
    (canonicalCyclePerm_cycleType k) hcyc hR hk.1 hk.2

lemma canonicalCyclePerm_goodSelf (k : ℕ) :
    GoodMatchingLaw (canonicalCyclePerm k) (canonicalCyclePerm k) := by
  refine ⟨k, canonicalCyclePerm_cycleType k, by omega, Or.inl rfl⟩

lemma canonicalCyclePerm_goodInv (k : ℕ) :
    GoodMatchingLaw (canonicalCyclePerm k) (canonicalCyclePerm k)⁻¹ := by
  refine ⟨k, canonicalCyclePerm_cycleType k, by omega, Or.inr rfl⟩

lemma canonicalCyclePerm_exceptionalSet_card (k : ℕ) :
    (exceptionalSet (canonicalCyclePerm k)).card = 3 :=
  exceptionalSet_card_of_goodMatchingLaw (canonicalCyclePerm_goodSelf k)

lemma canonicalCyclePerm_ne_self (k : ℕ) (x : Fin (2 * k + 3)) :
    canonicalCyclePerm k x ≠ x :=
  goodMatchingLaw_p_ne_self (canonicalCyclePerm_goodSelf k) x

lemma canonicalCyclePerm_exceptionalSet_pow_three (k : ℕ)
    {x : Fin (2 * k + 3)} (hx : x ∈ exceptionalSet (canonicalCyclePerm k)) :
    ((canonicalCyclePerm k) ^ 3) x = x :=
  exceptionalSet_pow_three (canonicalCyclePerm_goodSelf k) hx

def paperFailureTable (σ s t : Fin 3) : ℕ :=
  match σ.val, s.val, t.val with
  | 1, 0, 0 => 4 | 1, 0, 1 => 4 | 1, 0, 2 => 5
  | 1, 1, 0 => 4 | 1, 1, 1 => 0 | 1, 1, 2 => 3
  | 1, 2, 0 => 5 | 1, 2, 1 => 3 | 1, 2, 2 => 8
  | 2, 0, 0 => 6 | 2, 0, 1 => 6 | 2, 0, 2 => 4
  | 2, 1, 0 => 4 | 2, 1, 1 => 3 | 2, 1, 2 => 0
  | 2, 2, 0 => 6 | 2, 2, 1 => 4 | 2, 2, 2 => 3
  | _, _, _ => 1

lemma paperFailureTable_eq_zero_iff (σ s t : Fin 3) :
    paperFailureTable σ s t = 0
      ↔ (σ = 1 ∧ s = 1 ∧ t = 1) ∨ (σ = 2 ∧ s = 1 ∧ t = 2) := by
  fin_cases σ <;> fin_cases s <;> fin_cases t <;> decide

lemma paperFailureTable_nonneg (σ s t : Fin 3) : 0 ≤ paperFailureTable σ s t := by
  omega

lemma exceptionalTriple_eq_orbit_steps {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) (z : Fin q × Fin q × Fin q)
    (hz1 : z.1 ∈ exceptionalSet p) (hz2 : z.2.1 ∈ exceptionalSet p)
    (hz3 : z.2.2 ∈ exceptionalSet p) :
    ∃ a : Fin q, a ∈ exceptionalSet p ∧ z.1 = a ∧
      ∃ s t : ℕ, s < 3 ∧ t < 3 ∧
        z.2.1 = (p ^ s) a ∧ z.2.2 = (p ^ t) z.2.1 := by
  classical
  have hstep : ∀ a b : Fin q, a ∈ exceptionalSet p → b ∈ exceptionalSet p →
      ∃ t : ℕ, t < 3 ∧ b = (p ^ t) a := by
    intro a b ha hb
    have hseta := exceptionalSet_eq_orbit h ha
    have hbmem : b ∈ ({a, p a, (p ^ 2) a} : Finset (Fin q)) := by
      rw [← hseta]; exact hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
    rcases hbmem with hb' | hb' | hb'
    · exact ⟨0, by norm_num, by simpa using hb'⟩
    · exact ⟨1, by norm_num, by simpa using hb'⟩
    · exact ⟨2, by norm_num, by simpa using hb'⟩
  obtain ⟨s, hs, h2eq⟩ := hstep z.1 z.2.1 hz1 hz2
  obtain ⟨t, ht, h3eq⟩ := hstep z.2.1 z.2.2 hz2 hz3
  exact ⟨z.1, hz1, rfl, s, t, hs, ht, h2eq, h3eq⟩

lemma exceptionalFraction_eq_one_of_all_mem (p : Equiv.Perm (Fin q))
    (z : Fin q × Fin q × Fin q) (h1 : z.1 ∈ exceptionalSet p)
    (h2 : z.2.1 ∈ exceptionalSet p) (h3 : z.2.2 ∈ exceptionalSet p) :
    exceptionalFraction p z = 1 := by
  unfold exceptionalFraction
  simp [h1, h2, h3]
  norm_num

lemma exceptionalFraction_eq_zero_of_none_mem (p : Equiv.Perm (Fin q))
    (z : Fin q × Fin q × Fin q) (h1 : z.1 ∉ exceptionalSet p)
    (h2 : z.2.1 ∉ exceptionalSet p) (h3 : z.2.2 ∉ exceptionalSet p) :
    exceptionalFraction p z = 0 := by
  unfold exceptionalFraction
  simp [h1, h2, h3]

def UniversalFourCost : Prop :=
  ∀ {q : ℕ} {p R : Equiv.Perm (Fin q)},
    GoodMatchingLaw p R → FourCostStatement (paperMatchingArray p R) p

lemma universalFourCost_iff_canonicalCyclePerm :
    UniversalFourCost ↔
      ∀ k : ℕ,
        FourCostStatement (paperMatchingArray (canonicalCyclePerm k) (canonicalCyclePerm k))
          (canonicalCyclePerm k)
        ∧ FourCostStatement
            (paperMatchingArray (canonicalCyclePerm k) (canonicalCyclePerm k)⁻¹)
            (canonicalCyclePerm k) := by
  constructor
  · intro h k
    exact ⟨h (canonicalCyclePerm_goodSelf k), h (canonicalCyclePerm_goodInv k)⟩
  · intro h q p R hp
    exact fourCostStatement_all_of_canonicalCyclePerm h hp

lemma exists_pow_eq_of_exceptionalSet {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {a b : Fin q}
    (ha : a ∈ exceptionalSet p) (hb : b ∈ exceptionalSet p) :
    ∃ t : ℕ, t < 3 ∧ b = (p ^ t) a := by
  classical
  have hseta := exceptionalSet_eq_orbit h ha
  have hbmem : b ∈ ({a, p a, (p ^ 2) a} : Finset (Fin q)) := by
    rw [← hseta]; exact hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
  rcases hbmem with hb' | hb' | hb'
  · exact ⟨0, by norm_num, by simpa using hb'⟩
  · exact ⟨1, by norm_num, by simpa using hb'⟩
  · exact ⟨2, by norm_num, by simpa using hb'⟩

noncomputable def exceptionalExponent {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {a b : Fin q}
    (ha : a ∈ exceptionalSet p) (hb : b ∈ exceptionalSet p) : Fin 3 :=
  ⟨Classical.choose (exists_pow_eq_of_exceptionalSet h ha hb), by
    have hs := Classical.choose_spec (exists_pow_eq_of_exceptionalSet h ha hb)
    omega⟩

lemma exceptionalExponent_spec {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {a b : Fin q}
    (ha : a ∈ exceptionalSet p) (hb : b ∈ exceptionalSet p) :
    b = (p ^ (exceptionalExponent h ha hb).val) a := by
  unfold exceptionalExponent
  exact (Classical.choose_spec (exists_pow_eq_of_exceptionalSet h ha hb)).2

lemma exceptionalExponent_spec_succ {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {a b : Fin q}
    (ha : a ∈ exceptionalSet p) (hb : b ∈ exceptionalSet p) :
    p b = (p ^ ((exceptionalExponent h ha hb).val + 1)) a := by
  have hb_eq := exceptionalExponent_spec h ha hb
  calc
    p b = p ((p ^ (exceptionalExponent h ha hb).val) a) :=
      congrArg (fun x => p x) hb_eq
    _ = (p ^ ((exceptionalExponent h ha hb).val + 1)) a := by
      rw [pow_succ']
      simp [Equiv.Perm.mul_apply]

lemma exceptionalExponent_pow_val_lt (h : GoodMatchingLaw p R) {a b : Fin q}
    (ha : a ∈ exceptionalSet p) (hb : b ∈ exceptionalSet p) :
    (exceptionalExponent h ha hb).val < 3 :=
  (exceptionalExponent h ha hb).isLt

def localCoordFin4 (a b : Fin 4) : Fin 3 :=
  if h : a = b then 0 else coordIndex a b (fun hba => h hba.symm)

def nextFin4 : Fin 4 → Fin 4 := ![1, 2, 3, 0]

def cycleMapFin3 (r : Fin 3) : Fin 4 → Fin 4 :=
  if r.val = 0 then ![0, 1, 2, 3]
  else if r.val = 1 then ![0, 1, 3, 2]
  else ![0, 2, 1, 3]

def uTripleZ (σ : Fin 3) : Fin 3 → ZMod 3 :=
  ![0, 1, 1 + (σ.val : ZMod 3)]

def vTripleZ (s t : Fin 3) : Fin 3 → ZMod 3 :=
  ![0, (s.val : ZMod 3), (s.val : ZMod 3) + (t.val : ZMod 3)]

def modularCycleSum (w : Fin 4 → Fin 3 → ZMod 3) (r : Fin 3) : ZMod 3 :=
  ∑ k : Fin 4,
    (w (cycleMapFin3 r k)
        (localCoordFin4 (cycleMapFin3 r k) (cycleMapFin3 r (nextFin4 k)))
      - w (cycleMapFin3 r (nextFin4 k))
        (localCoordFin4 (cycleMapFin3 r (nextFin4 k)) (cycleMapFin3 r k)))

def modularTestRow (σ s t : Fin 3) (i : Fin 4) : Fin 4 → Fin 3 → ZMod 3 :=
  fun j => if j = i then vTripleZ s t else uTripleZ σ

def paperTestCount (σ s t : Fin 3) : ℕ :=
  ∑ i : Fin 4, ∑ r : Fin 3,
    if modularCycleSum (modularTestRow σ s t i) r = 0 then 0 else 1

private lemma modularCycleSum_eq_r0 (w : Fin 4 → Fin 3 → ZMod 3) :
    modularCycleSum w 0 =
      (w 0 0 - w 1 0) + (w 1 1 - w 2 1) + (w 2 2 - w 3 2) + (w 3 0 - w 0 2) := by
  simp [modularCycleSum, Fin.sum_univ_four, cycleMapFin3, nextFin4, localCoordFin4, coordIndex]
  ring

private lemma modularCycleSum_eq_r1 (w : Fin 4 → Fin 3 → ZMod 3) :
    modularCycleSum w 1 =
      (w 0 0 - w 1 0) + (w 1 2 - w 3 1) + (w 3 2 - w 2 2) + (w 2 0 - w 0 1) := by
  simp [modularCycleSum, Fin.sum_univ_four, cycleMapFin3, nextFin4, localCoordFin4, coordIndex]
  ring

private lemma modularCycleSum_eq_r2 (w : Fin 4 → Fin 3 → ZMod 3) :
    modularCycleSum w 2 =
      (w 0 1 - w 2 0) + (w 2 1 - w 1 1) + (w 1 2 - w 3 1) + (w 3 0 - w 0 2) := by
  simp [modularCycleSum, Fin.sum_univ_four, cycleMapFin3, nextFin4, localCoordFin4, coordIndex]
  ring

lemma paperTestCount_eq_table (σ s t : Fin 3) (hσ : σ = 1 ∨ σ = 2) :
    paperTestCount σ s t = 4 + paperFailureTable σ s t := by
  unfold paperTestCount
  simp only [Fin.sum_univ_four, Fin.sum_univ_three,
    modularCycleSum_eq_r0, modularCycleSum_eq_r1, modularCycleSum_eq_r2,
    modularTestRow, uTripleZ, vTripleZ]
  simp only [Fin.isValue, ite_true, ite_false,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rcases hσ with rfl | rfl <;> fin_cases s <;> fin_cases t <;> decide

lemma exceptional_pow_three_eq_iff {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {a : Fin q} (ha : a ∈ exceptionalSet p)
    {u v : ℕ} (hu : u < 3) (hv : v < 3) :
    (p ^ u) a = (p ^ v) a ↔ u = v := by
  constructor
  · intro heq
    have ha_ne_pa : a ≠ p a := (goodMatchingLaw_p_ne_self h a).symm
    have ha_ne_p2 : a ≠ (p ^ 2) a := by
      intro h2
      exact (mem_exceptionalSet_iff.mp ha) h2.symm
    have hpa_ne_p2 : p a ≠ (p ^ 2) a := by
      intro h2
      apply ha_ne_pa
      apply p.injective
      simpa [pow_two, Equiv.Perm.mul_apply] using h2
    interval_cases u <;> interval_cases v <;>
      simp_all [pow_zero, pow_one, pow_two, pow_succ, Equiv.Perm.mul_apply]
  · rintro rfl
    rfl

lemma exceptional_paperMatching_support_iff {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) {a : Fin q} (ha : a ∈ exceptionalSet p)
    {s t : ℕ} (hs : s < 3) (ht : t < 3) :
    paperMatchingArray p R a ((p ^ s) a) ((p ^ (s + t)) a) = 1
      ↔ (R = p ∧ s = 1 ∧ t = 1) ∨ (R = p⁻¹ ∧ s = 1 ∧ t = 2) := by
  rw [paperMatchingArray_apply]
  have h3 : (p ^ 3) a = a := exceptionalSet_pow_three h ha
  have h4 : (p ^ 4) a = p a := by
    calc
      (p ^ 4) a = p ((p ^ 3) a) := by
        simp [pow_succ, Equiv.Perm.mul_apply]
      _ = p a := by rw [h3]
  have h01 : (p ^ 0) a ≠ (p ^ 1) a := by
    intro hh
    have := (exceptional_pow_three_eq_iff h ha (by norm_num) (by norm_num)).mp hh
    norm_num at this
  have h02 : (p ^ 0) a ≠ (p ^ 2) a := by
    intro hh
    have := (exceptional_pow_three_eq_iff h ha (by norm_num) (by norm_num)).mp hh
    norm_num at this
  have h12 : (p ^ 1) a ≠ (p ^ 2) a := by
    intro hh
    have := (exceptional_pow_three_eq_iff h ha (by norm_num) (by norm_num)).mp hh
    norm_num at this
  have h01' : a ≠ p a := by simpa using h01
  have h02' : a ≠ p (p a) := by
    simpa [pow_two, Equiv.Perm.mul_apply] using h02
  have h12' : p a ≠ p (p a) := by
    simpa [pow_two, Equiv.Perm.mul_apply] using h12
  have hpne : p ≠ p⁻¹ := by
    intro hp
    apply h12'
    have := congrArg (fun f : Equiv.Perm (Fin q) => f a) hp
    simpa [exceptionalSet_symm_eq_pow_two h ha, pow_two, Equiv.Perm.mul_apply] using this
  have h01'' : p a ≠ a := h01'.symm
  have h02'' : p (p a) ≠ a := h02'.symm
  have h12'' : p (p a) ≠ p a := h12'.symm
  have hpne' : p⁻¹ ≠ p := hpne.symm
  rcases h with ⟨k, hcyc, hq, hR⟩
  rcases hR with hR | hR
  · rw [hR]
    interval_cases s <;> interval_cases t <;>
      simp [h3, h4, h01', h02', h12', h01'', h02'', h12'', hpne, hpne',
        pow_zero, pow_one, pow_two]
  · rw [hR]
    interval_cases s <;> interval_cases t <;>
      simp [h3, h4, h01', h02', h12', h01'', h02'', h12'', hpne, hpne',
        pow_zero, pow_one, pow_two]

lemma exceptionalTriple_eq_orbit_steps_add {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) (z : Fin q × Fin q × Fin q)
    (hz1 : z.1 ∈ exceptionalSet p) (hz2 : z.2.1 ∈ exceptionalSet p)
    (hz3 : z.2.2 ∈ exceptionalSet p) :
    ∃ a : Fin q, a ∈ exceptionalSet p ∧ z.1 = a ∧
      ∃ s t : ℕ, s < 3 ∧ t < 3 ∧
        z.2.1 = (p ^ s) a ∧ z.2.2 = (p ^ (s + t)) a := by
  obtain ⟨a, ha, h1, s, t, hs, ht, h2, h3⟩ :=
    exceptionalTriple_eq_orbit_steps h z hz1 hz2 hz3
  refine ⟨a, ha, h1, s, t, hs, ht, h2, ?_⟩
  rw [h2] at h3
  calc
    z.2.2 = (p ^ t) ((p ^ s) a) := h3
    _ = (p ^ (t + s)) a := by
      rw [pow_add, Equiv.Perm.mul_apply]
    _ = (p ^ (s + t)) a := by rw [add_comm]

def ExceptionalBridgeSelf (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ (a : Fin q) (ha : a ∈ exceptionalSet p) (s t : ℕ) (hs : s < 3) (ht : t < 3),
    (∑ v : Fin 4,
      insertionFail (fourTuple (paperMatchingArray p p) (paperMatchingArray p p)
        (paperMatchingArray p p) (paperMatchingArray p p)) v
        (a, (p ^ s) a, (p ^ (s + t)) a))
      = paperTestCount (1 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩

def ExceptionalBridgeInv (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ (a : Fin q) (ha : a ∈ exceptionalSet p) (s t : ℕ) (hs : s < 3) (ht : t < 3),
    (∑ v : Fin 4,
      insertionFail (fourTuple (paperMatchingArray p p⁻¹) (paperMatchingArray p p⁻¹)
        (paperMatchingArray p p⁻¹) (paperMatchingArray p p⁻¹)) v
        (a, (p ^ s) a, (p ^ (s + t)) a))
      = paperTestCount (2 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩

lemma fourCost_exceptional_self_of_bridge
    {p : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p p)
    (hbridge : ExceptionalBridgeSelf p) :
    ∀ z : Fin q × Fin q × Fin q,
      z.1 ∈ exceptionalSet p → z.2.1 ∈ exceptionalSet p →
      z.2.2 ∈ exceptionalSet p →
      4 * exceptionalFraction p z
        + (if paperMatchingArray p p z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)
      ≤ ∑ v : Fin 4,
          insertionFail (fourTuple (paperMatchingArray p p) (paperMatchingArray p p)
            (paperMatchingArray p p) (paperMatchingArray p p)) v z := by
  classical
  intro z hz1 hz2 hz3
  obtain ⟨a, ha, h1, s, t, hs, ht, h2, h3⟩ :=
    exceptionalTriple_eq_orbit_steps_add h z hz1 hz2 hz3
  have hzeq : z = (a, (p ^ s) a, (p ^ (s + t)) a) := by
    apply Prod.ext
    · exact h1
    · apply Prod.ext
      · simpa using h2
      · simpa using h3
  have he : exceptionalFraction p z = 1 :=
    exceptionalFraction_eq_one_of_all_mem p z hz1 hz2 hz3
  have hsum := hbridge a ha s t hs ht
  have htest := paperTestCount_eq_table (1 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ (Or.inl rfl)
  have hsupport := exceptional_paperMatching_support_iff h ha hs ht
  have hpne : p ≠ p⁻¹ := by
    intro hp
    have h12 : p a ≠ (p ^ 2) a := by
      intro hh
      have := (exceptional_pow_three_eq_iff h ha (u := 1) (v := 2)
        (by norm_num) (by norm_num)).mp
        (by simpa using hh)
      norm_num at this
    have hcongr := congrArg (fun f : Equiv.Perm (Fin q) => f a) hp
    have hs2 : p⁻¹ a = (p ^ 2) a := by
      simpa using exceptionalSet_symm_eq_pow_two h ha
    rw [hs2] at hcongr
    exact h12 hcongr
  rw [he, hzeq]
  rw [hsum]
  rw [htest]
  have hJiff : paperMatchingArray p p a ((p ^ s) a) ((p ^ (s + t)) a) = 1
      ↔ s = 1 ∧ t = 1 := by
    simpa [hpne] using hsupport
  have hvals : paperMatchingArray p p a ((p ^ s) a) ((p ^ (s + t)) a) = 0
      ∨ paperMatchingArray p p a ((p ^ s) a) ((p ^ (s + t)) a) = 1 := by
    unfold paperMatchingArray matchingArray
    split_ifs <;> simp
  by_cases hzero : paperMatchingArray p p a ((p ^ s) a) ((p ^ (s + t)) a) = 0
  · rw [if_pos hzero]
    have hnot : ¬ (s = 1 ∧ t = 1) := by
      intro hst
      have : paperMatchingArray p p a ((p ^ s) a) ((p ^ (s + t)) a) = 1 := hJiff.mpr hst
      rw [hzero] at this
      norm_num at this
    have htabne : paperFailureTable (1 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ ≠ 0 := by
      intro htab
      rw [paperFailureTable_eq_zero_iff] at htab
      rcases htab with ⟨_, hs1, ht1⟩ | ⟨h2', _, _⟩
      · exact hnot ⟨congrArg Fin.val hs1, congrArg Fin.val ht1⟩
      · norm_num at h2'
    have hpos : 0 < paperFailureTable (1 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ :=
      Nat.pos_of_ne_zero htabne
    have hge1 : 1 ≤ paperFailureTable (1 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ :=
      Nat.succ_le_of_lt hpos
    have hge1R : (1 : ℝ) ≤ (paperFailureTable (1 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ : ℝ) := by
      exact_mod_cast hge1
    norm_num
    linarith
  · rw [if_neg hzero]
    have hJone : paperMatchingArray p p a ((p ^ s) a) ((p ^ (s + t)) a) = 1 := by
      rcases hvals with h0 | h1
      · exact absurd h0 hzero
      · exact h1
    have hst : s = 1 ∧ t = 1 := hJiff.mp hJone
    have htab : paperFailureTable (1 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ = 0 := by
      rw [paperFailureTable_eq_zero_iff]
      left
      exact ⟨rfl, Fin.ext hst.1, Fin.ext hst.2⟩
    rw [htab]
    norm_num

lemma fourCost_exceptional_inv_of_bridge
    {p : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p p⁻¹)
    (hbridge : ExceptionalBridgeInv p) :
    ∀ z : Fin q × Fin q × Fin q,
      z.1 ∈ exceptionalSet p → z.2.1 ∈ exceptionalSet p →
      z.2.2 ∈ exceptionalSet p →
      4 * exceptionalFraction p z
        + (if paperMatchingArray p p⁻¹ z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)
      ≤ ∑ v : Fin 4,
          insertionFail (fourTuple (paperMatchingArray p p⁻¹) (paperMatchingArray p p⁻¹)
            (paperMatchingArray p p⁻¹) (paperMatchingArray p p⁻¹)) v z := by
  classical
  intro z hz1 hz2 hz3
  obtain ⟨a, ha, h1, s, t, hs, ht, h2, h3⟩ :=
    exceptionalTriple_eq_orbit_steps_add h z hz1 hz2 hz3
  have hzeq : z = (a, (p ^ s) a, (p ^ (s + t)) a) := by
    apply Prod.ext
    · exact h1
    · apply Prod.ext
      · simpa using h2
      · simpa using h3
  have he : exceptionalFraction p z = 1 :=
    exceptionalFraction_eq_one_of_all_mem p z hz1 hz2 hz3
  have hsum := hbridge a ha s t hs ht
  have htest := paperTestCount_eq_table (2 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ (Or.inr rfl)
  have hsupport := exceptional_paperMatching_support_iff h ha hs ht
  have hpne : p⁻¹ ≠ p := by
    intro hp
    have h12 : p a ≠ (p ^ 2) a := by
      intro hh
      have := (exceptional_pow_three_eq_iff h ha (u := 1) (v := 2)
        (by norm_num) (by norm_num)).mp (by simpa using hh)
      norm_num at this
    have hcongr := congrArg (fun f : Equiv.Perm (Fin q) => f a) hp
    have hs2 : p⁻¹ a = (p ^ 2) a := by
      simpa using exceptionalSet_symm_eq_pow_two h ha
    rw [hs2] at hcongr
    exact h12 hcongr.symm
  rw [he, hzeq]
  rw [hsum]
  rw [htest]
  have hJiff : paperMatchingArray p p⁻¹ a ((p ^ s) a) ((p ^ (s + t)) a) = 1
      ↔ s = 1 ∧ t = 2 := by
    simpa [hpne] using hsupport
  have hvals : paperMatchingArray p p⁻¹ a ((p ^ s) a) ((p ^ (s + t)) a) = 0
      ∨ paperMatchingArray p p⁻¹ a ((p ^ s) a) ((p ^ (s + t)) a) = 1 := by
    unfold paperMatchingArray matchingArray
    split_ifs <;> simp
  by_cases hzero : paperMatchingArray p p⁻¹ a ((p ^ s) a) ((p ^ (s + t)) a) = 0
  · rw [if_pos hzero]
    have hnot : ¬ (s = 1 ∧ t = 2) := by
      intro hst
      have : paperMatchingArray p p⁻¹ a ((p ^ s) a) ((p ^ (s + t)) a) = 1 := hJiff.mpr hst
      rw [hzero] at this
      norm_num at this
    have htabne : paperFailureTable (2 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ ≠ 0 := by
      intro htab
      rw [paperFailureTable_eq_zero_iff] at htab
      rcases htab with ⟨h1', _, _⟩ | ⟨_, hs1, ht2⟩
      · norm_num at h1'
      · exact hnot ⟨congrArg Fin.val hs1, congrArg Fin.val ht2⟩
    have hpos : 0 < paperFailureTable (2 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ :=
      Nat.pos_of_ne_zero htabne
    have hge1 : 1 ≤ paperFailureTable (2 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ :=
      Nat.succ_le_of_lt hpos
    have hge1R : (1 : ℝ) ≤ (paperFailureTable (2 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ : ℝ) := by
      exact_mod_cast hge1
    norm_num
    linarith
  · rw [if_neg hzero]
    have hJone : paperMatchingArray p p⁻¹ a ((p ^ s) a) ((p ^ (s + t)) a) = 1 := by
      rcases hvals with h0 | h1
      · exact absurd h0 hzero
      · exact h1
    have hst : s = 1 ∧ t = 2 := hJiff.mp hJone
    have htab : paperFailureTable (2 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ = 0 := by
      rw [paperFailureTable_eq_zero_iff]
      right
      exact ⟨rfl, Fin.ext hst.1, Fin.ext hst.2⟩
    rw [htab]
    norm_num

lemma fourCost_exceptional_rows_of_bridge
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (hself : R = p → ExceptionalBridgeSelf p)
    (hinv : R = p⁻¹ → ExceptionalBridgeInv p) :
    ∀ z : Fin q × Fin q × Fin q,
      z.1 ∈ exceptionalSet p → z.2.1 ∈ exceptionalSet p →
      z.2.2 ∈ exceptionalSet p →
      4 * exceptionalFraction p z
        + (if paperMatchingArray p R z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)
      ≤ ∑ v : Fin 4,
          insertionFail (fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
            (paperMatchingArray p R) (paperMatchingArray p R)) v z := by
  classical
  rcases h with ⟨k, hcyc, hq, hR⟩
  rcases hR with hR | hR
  · have hselfLaw : GoodMatchingLaw p p := ⟨k, hcyc, hq, Or.inl rfl⟩
    have hb := hself hR
    have hres := fourCost_exceptional_self_of_bridge hselfLaw hb
    intro z h1 h2 h3
    simpa [hR] using hres z h1 h2 h3
  · have hinvLaw : GoodMatchingLaw p p⁻¹ := ⟨k, hcyc, hq, Or.inr rfl⟩
    have hb := hinv hR
    have hres := fourCost_exceptional_inv_of_bridge hinvLaw hb
    intro z h1 h2 h3
    simpa [hR] using hres z h1 h2 h3

def fourCostInequality (J : Fin q → Fin q → Fin q → ℝ) (p : Equiv.Perm (Fin q))
    (z : Fin q × Fin q × Fin q) : Prop :=
  4 * exceptionalFraction p z
    + (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0)
  ≤ ∑ v : Fin 4,
      insertionFail (fourTuple J J J J) v z

def FourCostStatementAllExceptional (J : Fin q → Fin q → Fin q → ℝ)
    (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ z : Fin q × Fin q × Fin q,
    z.1 ∈ exceptionalSet p → z.2.1 ∈ exceptionalSet p →
    z.2.2 ∈ exceptionalSet p → fourCostInequality J p z

def FourCostStatementOffExceptional (J : Fin q → Fin q → Fin q → ℝ)
    (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ z : Fin q × Fin q × Fin q,
    (z.1 ∉ exceptionalSet p ∨ z.2.1 ∉ exceptionalSet p ∨
      z.2.2 ∉ exceptionalSet p) → fourCostInequality J p z

lemma FourCostStatement_iff_parts (J : Fin q → Fin q → Fin q → ℝ)
    (p : Equiv.Perm (Fin q)) :
    FourCostStatement J p
      ↔ FourCostStatementAllExceptional J p ∧ FourCostStatementOffExceptional J p := by
  unfold FourCostStatement FourCostStatementAllExceptional
    FourCostStatementOffExceptional fourCostInequality
  constructor
  · intro h
    constructor
    · intro z h1 h2 h3; exact h z
    · intro z hz; exact h z
  · rintro ⟨hall, hoff⟩ z
    by_cases h1 : z.1 ∈ exceptionalSet p <;>
      by_cases h2 : z.2.1 ∈ exceptionalSet p <;>
      by_cases h3 : z.2.2 ∈ exceptionalSet p
    · exact hall z h1 h2 h3
    all_goals exact hoff z (by simp [h1, h2, h3])

lemma FourCostStatement_of_bridge_and_off
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (hself : R = p → ExceptionalBridgeSelf p)
    (hinv : R = p⁻¹ → ExceptionalBridgeInv p)
    (hoff : FourCostStatementOffExceptional (paperMatchingArray p R) p) :
    FourCostStatement (paperMatchingArray p R) p := by
  rw [FourCostStatement_iff_parts]
  refine ⟨?_, hoff⟩
  intro z h1 h2 h3
  exact fourCost_exceptional_rows_of_bridge h hself hinv z h1 h2 h3

lemma exceptionalSet_apply_iff {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) (x : Fin q) :
    p x ∈ exceptionalSet p ↔ x ∈ exceptionalSet p := by
  constructor
  · intro hpx
    have := exceptionalSet_symm_maps hpx
    simpa using this
  · exact exceptionalSet_maps h

lemma exceptionalSet_symm_apply_iff {p R : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p R) (x : Fin q) :
    p.symm x ∈ exceptionalSet p ↔ x ∈ exceptionalSet p := by
  have hx := exceptionalSet_apply_iff h (x := p.symm x)
  simpa using hx.symm

lemma paperMatchingArray_eq_zero_of_membership_mixed
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q)
    (hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p)
      ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p))) :
    paperMatchingArray p R z.1 z.2.1 z.2.2 = 0 := by
  classical
  have hgood := h
  rcases h with ⟨k, hcyc, hq, hR⟩
  have hvals : paperMatchingArray p R z.1 z.2.1 z.2.2 = 0 ∨
      paperMatchingArray p R z.1 z.2.1 z.2.2 = 1 := by
    unfold paperMatchingArray matchingArray
    split_ifs <;> simp
  rcases hvals with h0 | h1
  · exact h0
  · exfalso
    rw [paperMatchingArray_apply] at h1
    split_ifs at h1 with hcond
    · have hxy : z.1 ∈ exceptionalSet p ↔ z.2.1 ∈ exceptionalSet p := by
        rw [show z.2.1 = p z.1 from hcond.1]
        exact (exceptionalSet_apply_iff hgood z.1).symm
      have hyz : z.2.1 ∈ exceptionalSet p ↔ z.2.2 ∈ exceptionalSet p := by
        rcases hR with hR | hR
        · rw [hcond.1, hcond.2, hR]
          exact (exceptionalSet_apply_iff hgood (p z.1)).symm
        · rw [hcond.1, hcond.2, hR]
          simpa using exceptionalSet_apply_iff hgood z.1
      by_cases h1mem : z.1 ∈ exceptionalSet p
      · exact hmix (Or.inl ⟨h1mem, hxy.mp h1mem, hyz.mp (hxy.mp h1mem)⟩)
      · have h2not : z.2.1 ∉ exceptionalSet p := by
          intro h2
          exact h1mem (hxy.mpr h2)
        exact hmix (Or.inr ⟨h1mem, h2not, fun h3 => h2not (hyz.mpr h3)⟩)
    · norm_num at h1

lemma paperMatchingArray_eq_one_iff_of_ordinary
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q) (hx : z.1 ∉ exceptionalSet p) :
    paperMatchingArray p R z.1 z.2.1 z.2.2 = 1
      ↔ z.2.1 = p z.1 ∧ z.2.2 = z.1 := by
  classical
  have hgood := h
  rcases h with ⟨k, hcyc, hq, hR⟩
  have hiff : paperMatchingArray p R z.1 z.2.1 z.2.2 = 1
      ↔ z.2.1 = p z.1 ∧ z.2.2 = R (p z.1) := by
    rw [paperMatchingArray_apply]
    split_ifs <;> simp_all
  have hRpx : R (p z.1) = z.1 := by
    rcases hR with hR | hR
    · rw [hR]
      exact outside_exceptionalSet_apply_apply hx
    · rw [hR]
      exact Equiv.symm_apply_apply p z.1
  rw [hiff, hRpx]

lemma fourCostInequality_of_membership_mixed
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q)
    (hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p)
      ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p))) :
    fourCostInequality (paperMatchingArray p R) p z
      ↔ 4 * exceptionalFraction p z + 1
        ≤ ∑ v : Fin 4,
            insertionFail (fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
              (paperMatchingArray p R) (paperMatchingArray p R)) v z := by
  unfold fourCostInequality
  rw [paperMatchingArray_eq_zero_of_membership_mixed h z hmix]
  norm_num

def FourCostStatementAllOrdinary (J : Fin q → Fin q → Fin q → ℝ)
    (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ z : Fin q × Fin q × Fin q,
    z.1 ∉ exceptionalSet p → z.2.1 ∉ exceptionalSet p →
    z.2.2 ∉ exceptionalSet p → fourCostInequality J p z

def FourCostStatementMixed (J : Fin q → Fin q → Fin q → ℝ)
    (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ z : Fin q × Fin q × Fin q,
    ¬ (z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p ∧
        z.2.2 ∈ exceptionalSet p) →
    ¬ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p ∧
        z.2.2 ∉ exceptionalSet p) →
    fourCostInequality J p z

lemma FourCostStatementOffExceptional_iff
    (J : Fin q → Fin q → Fin q → ℝ) (p : Equiv.Perm (Fin q)) :
    FourCostStatementOffExceptional J p
      ↔ FourCostStatementAllOrdinary J p ∧ FourCostStatementMixed J p := by
  unfold FourCostStatementOffExceptional FourCostStatementAllOrdinary FourCostStatementMixed
  constructor
  · intro h
    constructor
    · intro z h1 h2 h3; exact h z (Or.inl h1)
    · intro z hnotall hnotord
      apply h z
      by_contra hor
      push_neg at hor
      exact hnotall ⟨hor.1, hor.2.1, hor.2.2⟩
  · rintro ⟨hord, hmix⟩ z hz
    by_cases hnotord : z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p ∧
        z.2.2 ∉ exceptionalSet p
    · exact hord z hnotord.1 hnotord.2.1 hnotord.2.2
    · apply hmix z
      · intro hall
        rcases hz with h1 | h1 | h1
        · exact h1 hall.1
        · exact h1 hall.2.1
        · exact h1 hall.2.2
      · exact hnotord

lemma FourCostStatement_iff_three_parts (J : Fin q → Fin q → Fin q → ℝ)
    (p : Equiv.Perm (Fin q)) :
    FourCostStatement J p
      ↔ FourCostStatementAllExceptional J p
        ∧ FourCostStatementAllOrdinary J p
        ∧ FourCostStatementMixed J p := by
  rw [FourCostStatement_iff_parts, FourCostStatementOffExceptional_iff]

lemma insertionFail_eq_three_sub_quad
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) (v : Fin 4)
    (z : Fin q × Fin q × Fin q) :
    insertionFail B v z
      = 3 - (quadOriented (Function.update B v
            (singleTriple z.1 z.2.1 z.2.2)) 0 1 2 3
          + quadOriented (Function.update B v
            (singleTriple z.1 z.2.1 z.2.2)) 0 1 3 2
          + quadOriented (Function.update B v
            (singleTriple z.1 z.2.1 z.2.2)) 0 2 1 3) := by
  unfold insertionFail insertionTripleCost windowL
  norm_num
  ring

lemma margXY_nonneg_of_nonneg {L : Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ x y z, 0 ≤ L x y z) (a b : Fin q) : 0 ≤ margXY L a b := by
  unfold margXY
  exact Finset.sum_nonneg (fun z _ => hL a b z)

lemma margXZ_nonneg_of_nonneg {L : Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ x y z, 0 ≤ L x y z) (a b : Fin q) : 0 ≤ margXZ L a b := by
  unfold margXZ
  exact Finset.sum_nonneg (fun y _ => hL a y b)

lemma margYZ_nonneg_of_nonneg {L : Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ x y z, 0 ≤ L x y z) (a b : Fin q) : 0 ≤ margYZ L a b := by
  unfold margYZ
  exact Finset.sum_nonneg (fun x _ => hL x a b)

lemma localMarg_nonneg_of_nonneg {L : Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ x y z, 0 ≤ L x y z) (i j : Fin 3) (a b : Fin q) :
    0 ≤ localMarg L i j a b := by
  unfold localMarg
  fin_cases i <;> fin_cases j <;>
    simp [margXY_nonneg_of_nonneg hL, margXZ_nonneg_of_nonneg hL,
      margYZ_nonneg_of_nonneg hL]

lemma marginAt_nonneg_of_nonneg
    {L : Fin 4 → Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ v x y z, 0 ≤ L v x y z) (v pred succ : Fin 4) (a b : Fin q) :
    0 ≤ marginAt L v pred succ a b := by
  unfold marginAt
  by_cases h1 : pred ≠ v <;> by_cases h2 : succ ≠ v <;>
    simp [h1, h2, localMarg_nonneg_of_nonneg (hL v)]

lemma quadOriented_nonneg_of_nonneg
    {L : Fin 4 → Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ v x y z, 0 ≤ L v x y z) (a b c d : Fin 4) :
    0 ≤ quadOriented L a b c d := by
  unfold quadOriented
  exact trace4_nonneg
    (marginAt_nonneg_of_nonneg hL a d b)
    (marginAt_nonneg_of_nonneg hL b a c)
    (marginAt_nonneg_of_nonneg hL c b d)
    (marginAt_nonneg_of_nonneg hL d c a)

lemma singleTriple_nonneg (x y z : Fin q) : ∀ a b c : Fin q,
    0 ≤ singleTriple x y z a b c := by
  intro a b c
  unfold singleTriple
  split_ifs <;> norm_num

lemma insertionFail_le_three_of_nonneg
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hB : ∀ v x y z, 0 ≤ B v x y z) (v : Fin 4)
    (z : Fin q × Fin q × Fin q) :
    insertionFail B v z ≤ 3 := by
  have hU : ∀ i a b c, 0 ≤ Function.update B v (singleTriple z.1 z.2.1 z.2.2) i a b c := by
    intro i a b c
    by_cases hi : i = v
    · subst i
      simpa using singleTriple_nonneg z.1 z.2.1 z.2.2 a b c
    · simp only [Function.update_apply, if_neg hi]
      exact hB i a b c
  rw [insertionFail_eq_three_sub_quad]
  have h0 := quadOriented_nonneg_of_nonneg hU 0 1 2 3
  have h1 := quadOriented_nonneg_of_nonneg hU 0 1 3 2
  have h2 := quadOriented_nonneg_of_nonneg hU 0 2 1 3
  linarith


lemma paperMatchingArray_nonneg (p R : Equiv.Perm (Fin q)) (x y z : Fin q) :
    0 ≤ paperMatchingArray p R x y z := by
  unfold paperMatchingArray matchingArray
  split_ifs <;> norm_num

lemma fourTuple_paperMatchingArray_nonneg (p R : Equiv.Perm (Fin q)) :
    ∀ v x y z, 0 ≤ fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R) v x y z := by
  intro v x y z
  unfold fourTuple
  split_ifs <;> exact paperMatchingArray_nonneg p R x y z

lemma insertionFail_paperMatchingArray_le_three
    (p R : Equiv.Perm (Fin q)) (v : Fin 4) (z : Fin q × Fin q × Fin q) :
    insertionFail (fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)) v z ≤ 3 :=
  insertionFail_le_three_of_nonneg _ (fourTuple_paperMatchingArray_nonneg p R) v z

lemma trace4_le_sum_of_three_coupling {U V W X : Fin q → Fin q → ℝ}
    (hU : ∀ a b, 0 ≤ U a b)
    (hV : IsCoupling2 V) (hW : IsCoupling2 W) (hX : IsCoupling2 X) :
    trace4 U V W X ≤ ∑ a : Fin q, ∑ b : Fin q, U a b := by
  classical
  let H : Fin q → Fin q → ℝ := matMul (matMul V W) X
  have hH : IsCoupling2 H := isCoupling2_matMul (isCoupling2_matMul hV hW) hX
  rw [trace4_eq_trace2_matMul]
  unfold trace2
  calc
    (∑ a : Fin q, ∑ b : Fin q, U a b * H b a)
        ≤ ∑ a : Fin q, ∑ b : Fin q, U a b * 1 := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          exact mul_le_mul_of_nonneg_left (isCoupling2_le_one hH b a) (hU a b)
    _ = ∑ a : Fin q, ∑ b : Fin q, U a b := by simp
lemma sum_singleTriple_all (x y z : Fin q) :
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
      singleTriple x y z a b c) = 1 := by
  have h := sum_mul_singleTriple (fun _ _ _ : Fin q => (1 : ℝ)) x y z
  have h1 : (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
      singleTriple a b c x y z) = 1 := by
    simpa [Fintype.sum_prod_type] using h
  rw [show (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
      singleTriple x y z a b c)
      = (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
          singleTriple a b c x y z) by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    unfold singleTriple
    by_cases h : a = x ∧ b = y ∧ c = z
    · have h' : x = a ∧ y = b ∧ z = c :=
        ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      rw [if_pos h, if_pos h']
    · have h' : ¬ (x = a ∧ y = b ∧ z = c) := by
        intro hh; exact h ⟨hh.1.symm, hh.2.1.symm, hh.2.2.symm⟩
      rw [if_neg h, if_neg h']]
  exact h1

lemma sum_margXY_singleTriple (x y z : Fin q) :
    (∑ a : Fin q, ∑ b : Fin q,
      margXY (singleTriple x y z) a b) = 1 := by
  simpa [margXY] using sum_singleTriple_all x y z

lemma sum_margXZ_singleTriple (x y z : Fin q) :
    (∑ a : Fin q, ∑ b : Fin q,
      margXZ (singleTriple x y z) a b) = 1 := by
  unfold margXZ
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ y' : Fin q,
        singleTriple x y z a y' b)
        = ∑ a : Fin q, ∑ y' : Fin q, ∑ b : Fin q,
            singleTriple x y z a y' b := by
          apply Finset.sum_congr rfl; intro a _
          exact Finset.sum_comm
    _ = 1 := sum_singleTriple_all x y z

lemma sum_margYZ_singleTriple (x y z : Fin q) :
    (∑ a : Fin q, ∑ b : Fin q,
      margYZ (singleTriple x y z) a b) = 1 := by
  unfold margYZ
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ x' : Fin q,
        singleTriple x y z x' a b)
        = ∑ a : Fin q, ∑ x' : Fin q, ∑ b : Fin q,
            singleTriple x y z x' a b := by
          apply Finset.sum_congr rfl; intro a _
          exact Finset.sum_comm
    _ = ∑ x' : Fin q, ∑ a : Fin q, ∑ b : Fin q,
            singleTriple x y z x' a b := Finset.sum_comm
    _ = 1 := sum_singleTriple_all x y z

lemma sum_matrix_transpose (M : Fin q → Fin q → ℝ) :
    (∑ a : Fin q, ∑ b : Fin q, M b a)
      = ∑ a : Fin q, ∑ b : Fin q, M a b := by
  rw [Finset.sum_comm]

lemma sum_localMarg_singleTriple (x y z : Fin q) (i j : Fin 3) (hij : i ≠ j) :
    (∑ a : Fin q, ∑ b : Fin q,
      localMarg (singleTriple x y z) i j a b) = 1 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [localMarg, sum_margXY_singleTriple x y z,
      sum_margXZ_singleTriple x y z, sum_margYZ_singleTriple x y z,
      sum_matrix_transpose]


lemma trace4_localMarg_singleTriple_le_one (x y z : Fin q)
    {i j : Fin 3} (hij : i ≠ j) {V W X : Fin q → Fin q → ℝ}
    (hV : IsCoupling2 V) (hW : IsCoupling2 W) (hX : IsCoupling2 X) :
    trace4 (localMarg (singleTriple x y z) i j) V W X ≤ 1 := by
  have hU : ∀ a b, 0 ≤ localMarg (singleTriple x y z) i j a b :=
    localMarg_nonneg_of_nonneg (singleTriple_nonneg x y z) i j
  have h := trace4_le_sum_of_three_coupling hU hV hW hX
  have hsum := sum_localMarg_singleTriple x y z i j hij
  linarith

lemma marginAt_update_self_singleTriple
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v pred succ : Fin 4) (hpv : pred ≠ v) (hsv : succ ≠ v)
    (x y z : Fin q) :
    marginAt (Function.update B v (singleTriple x y z)) v pred succ
      = localMarg (singleTriple x y z) (coordIndex v pred hpv) (coordIndex v succ hsv) := by
  unfold marginAt
  rw [dif_pos hpv, dif_pos hsv]
  simp

lemma coordIndex_ne_of_ne (v pred succ : Fin 4)
    (hpv : pred ≠ v) (hsv : succ ≠ v) (hps : pred ≠ succ) :
    coordIndex v pred hpv ≠ coordIndex v succ hsv := by
  intro h
  apply hps
  have := congrArg (neighborAt v) h
  simpa [neighborAt_coordIndex v pred hpv, neighborAt_coordIndex v succ hsv] using this

lemma marginAt_update_ne_isCoupling2
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hB : ∀ i, IsCoupling (B i)) {v w pred succ : Fin 4}
    (hwv : w ≠ v) (hpv : pred ≠ w) (hsv : succ ≠ w) (hps : pred ≠ succ)
    (x y z : Fin q) :
    IsCoupling2 (marginAt (Function.update B v (singleTriple x y z)) w pred succ) := by
  have hm : marginAt (Function.update B v (singleTriple x y z)) w pred succ
      = marginAt B w pred succ := by
    unfold marginAt
    simp [Function.update_apply, hwv]
  rw [hm]
  exact marginAt_isCoupling2 (L := B) hB (v := w) (pred := pred) (succ := succ)
    hpv hsv hps

lemma quadOriented_update_singleTriple_le_one_first
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hB : ∀ i, IsCoupling (B i)) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x y z : Fin q) :
    quadOriented (Function.update B a (singleTriple x y z)) a b c d ≤ 1 := by
  classical
  let L := Function.update B a (singleTriple x y z)
  have hMa : marginAt L a d b
      = localMarg (singleTriple x y z) (coordIndex a d had.symm) (coordIndex a b hab.symm) :=
    marginAt_update_self_singleTriple B a d b had.symm hab.symm x y z
  have hMb : IsCoupling2 (marginAt L b a c) := by
    exact marginAt_update_ne_isCoupling2 (B := B) hB (v := a) (w := b) (pred := a) (succ := c)
      hab.symm hab hbc.symm hac x y z
  have hMc : IsCoupling2 (marginAt L c b d) := by
    exact marginAt_update_ne_isCoupling2 (B := B) hB (v := a) (w := c) (pred := b) (succ := d)
      hac.symm hbc hcd.symm hbd x y z
  have hMd : IsCoupling2 (marginAt L d c a) := by
    exact marginAt_update_ne_isCoupling2 (B := B) hB (v := a) (w := d) (pred := c) (succ := a)
      had.symm hcd had hac.symm x y z
  unfold quadOriented
  rw [marginAt_update_self_singleTriple B a d b had.symm hab.symm x y z]
  exact trace4_localMarg_singleTriple_le_one x y z
    (coordIndex_ne_of_ne a d b had.symm hab.symm hbd.symm) hMb hMc hMd

lemma quadOriented_update_singleTriple_le_one
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hB : ∀ i, IsCoupling (B i)) {a b c d v : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hv : v = a ∨ v = b ∨ v = c ∨ v = d)
    (x y z : Fin q) :
    quadOriented (Function.update B v (singleTriple x y z)) a b c d ≤ 1 := by
  classical
  by_cases hva : v = a
  · subst v
    exact quadOriented_update_singleTriple_le_one_first B hB hab hac had hbc hbd hcd x y z
  · by_cases hvb : v = b
    · subst v
      rw [quadOriented_cyclic _ a b c d]
      exact quadOriented_update_singleTriple_le_one_first B hB hbc hbd hab.symm hcd hac.symm had.symm x y z
    · by_cases hvc : v = c
      · subst v
        rw [quadOriented_cyclic _ a b c d, quadOriented_cyclic _ b c d a]
        exact quadOriented_update_singleTriple_le_one_first B hB hcd hac.symm hbc.symm
          had.symm hbd.symm hab x y z
      · by_cases hvd : v = d
        · subst v
          rw [quadOriented_cyclic _ a b c d, quadOriented_cyclic _ b c d a,
            quadOriented_cyclic _ c d a b]
          exact quadOriented_update_singleTriple_le_one_first B hB had.symm hbd.symm hcd.symm hab hac hbc x y z
        · rcases hv with h | h | h | h
          · exact False.elim (absurd h hva)
          · exact False.elim (absurd h hvb)
          · exact False.elim (absurd h hvc)
          · exact False.elim (absurd h hvd)

lemma insertionFail_paperMatchingArray_nonneg
    (p R : Equiv.Perm (Fin q)) (v : Fin 4) (z : Fin q × Fin q × Fin q) :
    0 ≤ insertionFail (fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)) v z := by
  classical
  have hB : ∀ i, IsCoupling (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R) i) := by
    intro i
    fin_cases i <;> simpa [fourTuple] using paperMatchingArray_isCoupling p R
  let B := fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
    (paperMatchingArray p R) (paperMatchingArray p R)
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> decide
  have h0 := quadOriented_update_singleTriple_le_one B hB
    (a := 0) (b := 1) (c := 2) (d := 3) (v := v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by fin_cases v <;> decide) z.1 z.2.1 z.2.2
  have h1 := quadOriented_update_singleTriple_le_one B hB
    (a := 0) (b := 1) (c := 3) (d := 2) (v := v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by fin_cases v <;> decide) z.1 z.2.1 z.2.2
  have h2 := quadOriented_update_singleTriple_le_one B hB
    (a := 0) (b := 2) (c := 1) (d := 3) (v := v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by fin_cases v <;> decide) z.1 z.2.1 z.2.2
  rw [insertionFail_eq_three_sub_quad]
  linarith

lemma fourCostInequality_of_ordinary_support
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q) (hx : z.1 ∉ exceptionalSet p)
    (hJ : paperMatchingArray p R z.1 z.2.1 z.2.2 = 1) :
    fourCostInequality (paperMatchingArray p R) p z := by
  classical
  have hsup := (paperMatchingArray_eq_one_iff_of_ordinary h z hx).mp hJ
  have hy : z.2.1 ∉ exceptionalSet p := by
    intro hmem
    rw [hsup.1] at hmem
    exact hx ((exceptionalSet_apply_iff h z.1).mp hmem)
  have hz : z.2.2 ∉ exceptionalSet p := by
    intro hmem
    apply hx
    rw [← hsup.2]
    exact hmem
  have he : exceptionalFraction p z = 0 :=
    exceptionalFraction_eq_zero_of_none_mem p z hx hy hz
  unfold fourCostInequality
  rw [he, hJ]
  norm_num
  exact Finset.sum_nonneg (fun v _ => insertionFail_paperMatchingArray_nonneg p R v z)

lemma sum_insertionFail_paperMatching_range
    (p R : Equiv.Perm (Fin q)) (z : Fin q × Fin q × Fin q) :
    0 ≤ (∑ v : Fin 4,
      insertionFail (fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
        (paperMatchingArray p R) (paperMatchingArray p R)) v z)
    ∧ (∑ v : Fin 4,
      insertionFail (fourTuple (paperMatchingArray p R) (paperMatchingArray p R)
        (paperMatchingArray p R) (paperMatchingArray p R)) v z) ≤ 12 := by
  constructor
  · exact Finset.sum_nonneg (fun v _ => insertionFail_paperMatchingArray_nonneg p R v z)
  · have h := Finset.sum_le_sum
      (s := (Finset.univ : Finset (Fin 4)))
      (f := fun v : Fin 4 => insertionFail (fourTuple (paperMatchingArray p R)
        (paperMatchingArray p R) (paperMatchingArray p R)
        (paperMatchingArray p R)) v z)
      (g := fun _ : Fin 4 => (3 : ℝ))
      (fun v _ => insertionFail_paperMatchingArray_le_three p R v z)
    norm_num at h
    exact h

lemma sum_insertionFail_eq_twelve_sub_quad
    (B : Fin 4 → Fin q → Fin q → Fin q → ℝ) (z : Fin q × Fin q × Fin q) :
    (∑ v : Fin 4, insertionFail B v z)
      = 12 - ∑ v : Fin 4,
          (quadOriented (Function.update B v (singleTriple z.1 z.2.1 z.2.2)) 0 1 2 3
            + quadOriented (Function.update B v (singleTriple z.1 z.2.1 z.2.2)) 0 1 3 2
            + quadOriented (Function.update B v (singleTriple z.1 z.2.1 z.2.2)) 0 2 1 3) := by
  simp_rw [insertionFail_eq_three_sub_quad]
  rw [Finset.sum_sub_distrib]
  simp
  norm_num

lemma goodMatchingLaw_self_ne_inv {p : Equiv.Perm (Fin q)}
    (h : GoodMatchingLaw p p) : p ≠ p⁻¹ := by
  classical
  intro hp
  have hsq : p ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [hp]
    exact inv_mul_cancel p
  have hempty : exceptionalSet p = ∅ := by
    ext x
    simp [mem_exceptionalSet_iff, hsq]
  have hcard := exceptionalSet_card_of_goodMatchingLaw h
  rw [hempty] at hcard
  norm_num at hcard

def CanonicalFourCostSufficient (k : ℕ) : Prop :=
  ExceptionalBridgeSelf (canonicalCyclePerm k)
    ∧ ExceptionalBridgeInv (canonicalCyclePerm k)
    ∧ FourCostStatementOffExceptional
        (paperMatchingArray (canonicalCyclePerm k) (canonicalCyclePerm k))
        (canonicalCyclePerm k)
    ∧ FourCostStatementOffExceptional
        (paperMatchingArray (canonicalCyclePerm k) (canonicalCyclePerm k)⁻¹)
        (canonicalCyclePerm k)

lemma universalFourCost_of_canonical_sufficient
    (h : ∀ k : ℕ, CanonicalFourCostSufficient k) :
    UniversalFourCost := by
  apply universalFourCost_iff_canonicalCyclePerm.mpr
  intro k
  rcases h k with ⟨hS, hI, hOffS, hOffI⟩
  have hpne := goodMatchingLaw_self_ne_inv (canonicalCyclePerm_goodSelf k)
  have hFullS : FourCostStatement
      (paperMatchingArray (canonicalCyclePerm k) (canonicalCyclePerm k))
      (canonicalCyclePerm k) := by
    apply FourCostStatement_of_bridge_and_off (canonicalCyclePerm_goodSelf k)
    · intro _; exact hS
    · intro hEq; exact False.elim (hpne hEq)
    · exact hOffS
  have hFullI : FourCostStatement
      (paperMatchingArray (canonicalCyclePerm k) (canonicalCyclePerm k)⁻¹)
      (canonicalCyclePerm k) := by
    apply FourCostStatement_of_bridge_and_off (canonicalCyclePerm_goodInv k)
    · intro hEq; exact False.elim (hpne hEq.symm)
    · intro _; exact hI
    · exact hOffI
  exact ⟨hFullS, hFullI⟩

lemma universalFourCost_iff_canonicalCyclePerm_parts :
    UniversalFourCost ↔
      ∀ k : ℕ,
        let pc := canonicalCyclePerm k
        (FourCostStatementAllExceptional (paperMatchingArray pc pc) pc
          ∧ FourCostStatementAllOrdinary (paperMatchingArray pc pc) pc
          ∧ FourCostStatementMixed (paperMatchingArray pc pc) pc)
        ∧ (FourCostStatementAllExceptional (paperMatchingArray pc pc⁻¹) pc
          ∧ FourCostStatementAllOrdinary (paperMatchingArray pc pc⁻¹) pc
          ∧ FourCostStatementMixed (paperMatchingArray pc pc⁻¹) pc) := by
  rw [universalFourCost_iff_canonicalCyclePerm]
  constructor
  · intro h k
    exact ⟨(FourCostStatement_iff_three_parts _ _).mp (h k).1,
      (FourCostStatement_iff_three_parts _ _).mp (h k).2⟩
  · intro h k
    exact ⟨(FourCostStatement_iff_three_parts _ _).mpr (h k).1,
      (FourCostStatement_iff_three_parts _ _).mpr (h k).2⟩

lemma fourCostInequality_mixed_one_third
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q)
    (hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p)
      ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p)))
    (he : exceptionalFraction p z = 1 / 3) :
    fourCostInequality (paperMatchingArray p R) p z
      ↔ (7 / 3 : ℝ) ≤ ∑ v : Fin 4,
          insertionFail (fourTuple (paperMatchingArray p R)
            (paperMatchingArray p R) (paperMatchingArray p R)
            (paperMatchingArray p R)) v z := by
  rw [fourCostInequality_of_membership_mixed h z hmix, he]
  norm_num

lemma fourCostInequality_mixed_two_thirds
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q)
    (hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p)
      ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p)))
    (he : exceptionalFraction p z = 2 / 3) :
    fourCostInequality (paperMatchingArray p R) p z
      ↔ (11 / 3 : ℝ) ≤ ∑ v : Fin 4,
          insertionFail (fourTuple (paperMatchingArray p R)
            (paperMatchingArray p R) (paperMatchingArray p R)
            (paperMatchingArray p R)) v z := by
  rw [fourCostInequality_of_membership_mixed h z hmix, he]
  norm_num
lemma FourCostStatementMixed_of_thresholds
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R)
    (hth : ∀ z : Fin q × Fin q × Fin q,
      ¬ (z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p) →
      ¬ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p) →
      (exceptionalFraction p z = 1 / 3 →
        (7 / 3 : ℝ) ≤ ∑ v : Fin 4,
          insertionFail (fourTuple (paperMatchingArray p R)
            (paperMatchingArray p R) (paperMatchingArray p R)
            (paperMatchingArray p R)) v z)
      ∧ (exceptionalFraction p z = 2 / 3 →
        (11 / 3 : ℝ) ≤ ∑ v : Fin 4,
          insertionFail (fourTuple (paperMatchingArray p R)
            (paperMatchingArray p R) (paperMatchingArray p R)
            (paperMatchingArray p R)) v z)) :
    FourCostStatementMixed (paperMatchingArray p R) p := by
  classical
  intro z hnotall hnotord
  have hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p)
      ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p)) := by
    rintro (h | h')
    · exact hnotall h
    · exact hnotord h'
  have hne0 : exceptionalFraction p z ≠ 0 := by
    intro he0
    apply hnotord
    unfold exceptionalFraction at he0
    by_cases h1 : z.1 ∈ exceptionalSet p <;>
      by_cases h2 : z.2.1 ∈ exceptionalSet p <;>
      by_cases h3 : z.2.2 ∈ exceptionalSet p <;>
      simp_all
  have hne1 : exceptionalFraction p z ≠ 1 := by
    intro he1
    apply hnotall
    unfold exceptionalFraction at he1
    by_cases h1 : z.1 ∈ exceptionalSet p <;>
      by_cases h2 : z.2.1 ∈ exceptionalSet p <;>
      by_cases h3 : z.2.2 ∈ exceptionalSet p <;>
      simp_all <;> norm_num at he1
  rcases exceptionalFraction_eq_values p z with he | he | he | he
  · exact absurd he hne0
  · exact (fourCostInequality_mixed_one_third h z hmix he).mpr
      ((hth z hnotall hnotord).1 he)
  · exact (fourCostInequality_mixed_two_thirds h z hmix he).mpr
      ((hth z hnotall hnotord).2 he)
  · exact absurd he hne1


lemma FourCostStatementMixed_iff_thresholds
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R) :
    FourCostStatementMixed (paperMatchingArray p R) p
      ↔ ∀ z : Fin q × Fin q × Fin q,
        ¬ (z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
          ∧ z.2.2 ∈ exceptionalSet p) →
        ¬ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
          ∧ z.2.2 ∉ exceptionalSet p) →
        (exceptionalFraction p z = 1 / 3 →
          (7 / 3 : ℝ) ≤ ∑ v : Fin 4,
            insertionFail (fourTuple (paperMatchingArray p R)
              (paperMatchingArray p R) (paperMatchingArray p R)
              (paperMatchingArray p R)) v z)
        ∧ (exceptionalFraction p z = 2 / 3 →
          (11 / 3 : ℝ) ≤ ∑ v : Fin 4,
            insertionFail (fourTuple (paperMatchingArray p R)
              (paperMatchingArray p R) (paperMatchingArray p R)
              (paperMatchingArray p R)) v z) := by
  constructor
  · intro hM z h1 h2
    have hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
          ∧ z.2.2 ∈ exceptionalSet p)
        ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
          ∧ z.2.2 ∉ exceptionalSet p)) := by
      rintro (hA | hB)
      · exact h1 hA
      · exact h2 hB
    constructor
    · intro he
      exact (fourCostInequality_mixed_one_third h z hmix he).mp (hM z h1 h2)
    · intro he
      exact (fourCostInequality_mixed_two_thirds h z hmix he).mp (hM z h1 h2)
  · exact FourCostStatementMixed_of_thresholds h

lemma exceptionalFraction_eq_one_third_or_two_thirds_of_mixed
    (p : Equiv.Perm (Fin q)) (z : Fin q × Fin q × Fin q)
    (hnotall : ¬ (z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
      ∧ z.2.2 ∈ exceptionalSet p))
    (hnotord : ¬ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
      ∧ z.2.2 ∉ exceptionalSet p)) :
    exceptionalFraction p z = 1 / 3 ∨ exceptionalFraction p z = 2 / 3 := by
  have hne0 : exceptionalFraction p z ≠ 0 := by
    intro he0
    apply hnotord
    unfold exceptionalFraction at he0
    by_cases h1 : z.1 ∈ exceptionalSet p <;>
      by_cases h2 : z.2.1 ∈ exceptionalSet p <;>
      by_cases h3 : z.2.2 ∈ exceptionalSet p <;>
      simp_all
  have hne1 : exceptionalFraction p z ≠ 1 := by
    intro he1
    apply hnotall
    unfold exceptionalFraction at he1
    by_cases h1 : z.1 ∈ exceptionalSet p <;>
      by_cases h2 : z.2.1 ∈ exceptionalSet p <;>
      by_cases h3 : z.2.2 ∈ exceptionalSet p <;>
      simp_all <;> norm_num at he1
  rcases exceptionalFraction_eq_values p z with he | he | he | he
  · exact absurd he hne0
  · exact Or.inl he
  · exact Or.inr he
  · exact absurd he hne1

def FourCostStatementAllOrdinaryOutside
    (J : Fin q → Fin q → Fin q → ℝ) (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ z : Fin q × Fin q × Fin q,
    z.1 ∉ exceptionalSet p → z.2.1 ∉ exceptionalSet p →
    z.2.2 ∉ exceptionalSet p → J z.1 z.2.1 z.2.2 = 0 →
    fourCostInequality J p z

lemma FourCostStatementAllOrdinary_paperMatching_iff_outside
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R) :
    FourCostStatementAllOrdinary (paperMatchingArray p R) p
      ↔ FourCostStatementAllOrdinaryOutside (paperMatchingArray p R) p := by
  constructor
  · intro hall z h1 h2 h3 hJ
    exact hall z h1 h2 h3
  · intro hout z h1 h2 h3
    by_cases hJ : paperMatchingArray p R z.1 z.2.1 z.2.2 = 0
    · exact hout z h1 h2 h3 hJ
    · have hJ1 : paperMatchingArray p R z.1 z.2.1 z.2.2 = 1 := by
        have hvals : paperMatchingArray p R z.1 z.2.1 z.2.2 = 0
            ∨ paperMatchingArray p R z.1 z.2.1 z.2.2 = 1 := by
          unfold paperMatchingArray matchingArray
          split_ifs <;> simp
        rcases hvals with h0 | h1
        · exact absurd h0 hJ
        · exact h1
      exact fourCostInequality_of_ordinary_support h z h1 hJ1

def MixedThresholdCondition (p R : Equiv.Perm (Fin q)) : Prop :=
  ∀ z : Fin q × Fin q × Fin q,
    ¬ (z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
      ∧ z.2.2 ∈ exceptionalSet p) →
    ¬ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
      ∧ z.2.2 ∉ exceptionalSet p) →
    (exceptionalFraction p z = 1 / 3 →
      (7 / 3 : ℝ) ≤ ∑ v : Fin 4,
        insertionFail (fourTuple (paperMatchingArray p R)
          (paperMatchingArray p R) (paperMatchingArray p R)
          (paperMatchingArray p R)) v z)
    ∧ (exceptionalFraction p z = 2 / 3 →
      (11 / 3 : ℝ) ≤ ∑ v : Fin 4,
        insertionFail (fourTuple (paperMatchingArray p R)
          (paperMatchingArray p R) (paperMatchingArray p R)
          (paperMatchingArray p R)) v z)

lemma FourCostStatementMixed_iff_thresholdCondition
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R) :
    FourCostStatementMixed (paperMatchingArray p R) p
      ↔ MixedThresholdCondition p R :=
  FourCostStatementMixed_iff_thresholds h

lemma universalFourCost_iff_canonicalCyclePerm_thresholdParts :
    UniversalFourCost ↔
      ∀ k : ℕ,
        let pc := canonicalCyclePerm k
        (FourCostStatementAllExceptional (paperMatchingArray pc pc) pc
          ∧ FourCostStatementAllOrdinary (paperMatchingArray pc pc) pc
          ∧ MixedThresholdCondition pc pc)
        ∧ (FourCostStatementAllExceptional (paperMatchingArray pc pc⁻¹) pc
          ∧ FourCostStatementAllOrdinary (paperMatchingArray pc pc⁻¹) pc
          ∧ MixedThresholdCondition pc pc⁻¹) := by
  rw [universalFourCost_iff_canonicalCyclePerm_parts]
  constructor
  · intro h k
    rcases h k with ⟨⟨hAE, hAO, hAM⟩, ⟨hBE, hBO, hBM⟩⟩
    exact ⟨⟨hAE, hAO, (FourCostStatementMixed_iff_thresholdCondition
        (canonicalCyclePerm_goodSelf k)).mp hAM⟩,
      ⟨hBE, hBO, (FourCostStatementMixed_iff_thresholdCondition
        (canonicalCyclePerm_goodInv k)).mp hBM⟩⟩
  · intro h k
    rcases h k with ⟨⟨hAE, hAO, hAM⟩, ⟨hBE, hBO, hBM⟩⟩
    exact ⟨⟨hAE, hAO, (FourCostStatementMixed_iff_thresholdCondition
        (canonicalCyclePerm_goodSelf k)).mpr hAM⟩,
      ⟨hBE, hBO, (FourCostStatementMixed_iff_thresholdCondition
        (canonicalCyclePerm_goodInv k)).mpr hBM⟩⟩

lemma FourCostStatementAllOrdinaryOutside_of_pointwise
    (J : Fin q → Fin q → Fin q → ℝ) (p : Equiv.Perm (Fin q))
    (h : ∀ z : Fin q × Fin q × Fin q,
      z.1 ∉ exceptionalSet p → z.2.1 ∉ exceptionalSet p →
      z.2.2 ∉ exceptionalSet p → J z.1 z.2.1 z.2.2 = 0 →
      ∀ v : Fin 4, (1 : ℝ) ≤ insertionFail (fourTuple J J J J) v z) :
    FourCostStatementAllOrdinaryOutside J p := by
  intro z h1 h2 h3 hJ
  unfold fourCostInequality
  rw [exceptionalFraction_eq_zero_of_none_mem p z h1 h2 h3, hJ]
  norm_num
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (f := fun v : Fin 4 => (1 : ℝ))
    (g := fun v : Fin 4 => insertionFail (fourTuple J J J J) v z)
    (fun v _ => h z h1 h2 h3 hJ v)
  simp at hsum
  linarith

lemma FourCostStatementMixed_of_two_at_each_position
    (J : Fin q → Fin q → Fin q → ℝ) (p : Equiv.Perm (Fin q))
    (h : ∀ z : Fin q × Fin q × Fin q,
      ¬ (z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p) →
      ¬ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p) →
      ∀ v : Fin 4, (2 : ℝ) ≤ insertionFail (fourTuple J J J J) v z) :
    FourCostStatementMixed J p := by
  intro z h1 h2
  have hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p)
      ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p)) := by
    rintro (hA | hB)
    · exact h1 hA
    · exact h2 hB
  unfold fourCostInequality
  have hle : 4 * exceptionalFraction p z + (if J z.1 z.2.1 z.2.2 = 0 then (1 : ℝ) else 0) ≤ 5 := by
    have h0 := exceptionalFraction_nonneg p z
    have h1e := exceptionalFraction_le_one p z
    split_ifs <;> linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (f := fun v : Fin 4 => (2 : ℝ))
    (g := fun v : Fin 4 => insertionFail (fourTuple J J J J) v z)
    (fun v _ => h z h1 h2 v)
  simp at hsum
  linarith

lemma FourCostStatementAllOrdinaryOutside_iff_sum
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R) :
    FourCostStatementAllOrdinaryOutside (paperMatchingArray p R) p
      ↔ ∀ z : Fin q × Fin q × Fin q,
          z.1 ∉ exceptionalSet p → z.2.1 ∉ exceptionalSet p →
          z.2.2 ∉ exceptionalSet p →
          paperMatchingArray p R z.1 z.2.1 z.2.2 = 0 →
          (1 : ℝ) ≤ ∑ v : Fin 4,
            insertionFail (fourTuple (paperMatchingArray p R)
              (paperMatchingArray p R) (paperMatchingArray p R)
              (paperMatchingArray p R)) v z := by
  constructor
  · intro hout z h1 h2 h3 hJ
    have := hout z h1 h2 h3 hJ
    unfold fourCostInequality at this
    rw [exceptionalFraction_eq_zero_of_none_mem p z h1 h2 h3, hJ] at this
    norm_num at this
    exact this
  · intro hsum z h1 h2 h3 hJ
    unfold fourCostInequality
    rw [exceptionalFraction_eq_zero_of_none_mem p z h1 h2 h3, hJ]
    norm_num
    exact hsum z h1 h2 h3 hJ

lemma matMul_permMatrix_mul (π ρ : Equiv.Perm (Fin q)) :
    matMul (permMatrix π) (permMatrix ρ) = permMatrix (ρ * π) := by
  funext a c
  unfold matMul permMatrix
  rw [Equiv.Perm.mul_apply]
  by_cases h : ρ (π a) = c
  · rw [if_pos h]
    rw [Finset.sum_eq_single (π a)]
    · simp [h]
    · intro b _ hb
      have hne : π a ≠ b := Ne.symm hb
      simp [hne]
    · intro hnot; exfalso; apply hnot; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hpa : π a = b
    · subst b; simp [h]
    · simp [hpa]

noncomputable def singleMatrix (a b : Fin q) : Fin q → Fin q → ℝ :=
  fun x y => if x = a ∧ y = b then 1 else 0

lemma trace4_singleMatrix_permMatrix (a b : Fin q) (π ρ σ : Equiv.Perm (Fin q)) :
    trace4 (singleMatrix a b) (permMatrix π) (permMatrix ρ) (permMatrix σ)
      = if σ (ρ (π b)) = a then 1 else 0 := by
  rw [trace4_eq_trace2_matMul]
  have h1 := matMul_permMatrix_mul π ρ
  have h2 := matMul_permMatrix_mul (ρ * π) σ
  rw [h1, h2]
  unfold trace2 singleMatrix permMatrix
  simp [Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases h : σ (ρ (π b)) = a <;> simp [h]
    · intro y _ hy
      simp [hy]
    · intro hnot
      exfalso; exact hnot (Finset.mem_univ b)
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    simp [hx]
  · intro hnot
    exfalso; exact hnot (Finset.mem_univ a)

lemma localMarg_singleTriple_20 (x y z : Fin q) :
    localMarg (singleTriple x y z) 2 0 = singleMatrix z x := by
  classical
  funext a b
  by_cases hb : b = x <;> by_cases ha : a = z <;>
    simp [localMarg, margXZ, singleTriple, singleMatrix, hb, ha]

lemma localMarg_singleTriple_10 (x y z : Fin q) :
    localMarg (singleTriple x y z) 1 0 = singleMatrix y x := by
  classical
  funext a b
  by_cases hb : b = x <;> by_cases ha : a = y <;>
    simp [localMarg, margXY, singleTriple, singleMatrix, hb, ha]

lemma localMarg_singleTriple_21 (x y z : Fin q) :
    localMarg (singleTriple x y z) 2 1 = singleMatrix z y := by
  classical
  funext a b
  by_cases hb : b = y <;> by_cases ha : a = z <;>
    simp [localMarg, margYZ, singleTriple, singleMatrix, hb, ha]

lemma quadOriented_update_zero_0123 (p R : Equiv.Perm (Fin q)) (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 0 (singleTriple x y z)) 0 1 2 3
      = if z = x then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 0 (singleTriple x y z)
  have h0 : marginAt L 0 3 1 = singleMatrix z x := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_20]
  have h1 : marginAt L 1 0 2 = permMatrix p := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
  have h2 : marginAt L 2 1 3 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h3 : marginAt L 3 2 0 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h1, h2, h3, trace4_singleMatrix_permMatrix]
  have hx : r.symm (R (p x)) = x := by
    rw [Equiv.symm_apply_eq]
    simp [r, Equiv.Perm.mul_apply]
  rw [hx]
  by_cases hzx : z = x
  · subst z; simp
  · have hxz : x ≠ z := fun h => hzx h.symm
    simp [hzx, hxz]
lemma quadOriented_update_zero_0132 {q : ℕ} (p R : Equiv.Perm (Fin q)) (h : GoodMatchingLaw p R)
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 0 (singleTriple x y z)) 0 1 3 2
      = if y = R x then 1 else 0 := by
  classical
  rcases h with ⟨k, hcyc, hq, hR⟩
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 0 (singleTriple x y z)
  have h0 : marginAt L 0 2 1 = singleMatrix y x := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_10]
  have h1 : marginAt L 1 0 3 = permMatrix r := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rfl
  have h3 : marginAt L 3 1 2 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h2 : marginAt L 2 3 0 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h1, h3, h2, trace4_singleMatrix_permMatrix]
  have hx : r.symm (R (r x)) = R x := by
    rcases hR with hR | hR
    · subst R
      rw [Equiv.symm_apply_eq]
      simp [r, Equiv.Perm.mul_apply]
    · subst R
      have hr : r = 1 := by simp [r]
      rw [hr]
      rw [Equiv.symm_apply_eq]
      simp
  rw [hx]
  by_cases hy : y = R x
  · rw [hy]
  · have hxy : R x ≠ y := fun h => hy h.symm
    simp [hy, hxy]
lemma quadOriented_update_zero_0213 {q : ℕ} (p R : Equiv.Perm (Fin q)) (h : GoodMatchingLaw p R)
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 0 (singleTriple x y z)) 0 2 1 3
      = if z = R y then 1 else 0 := by
  classical
  rcases h with ⟨k, hcyc, hq, hR⟩
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 0 (singleTriple x y z)
  have h0 : marginAt L 0 3 2 = singleMatrix z y := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_21]
  have h2 : marginAt L 2 0 1 = permMatrix p := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
  have h1 : marginAt L 1 2 3 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h3 : marginAt L 3 1 0 = permMatrix p.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h2, h1, h3, trace4_singleMatrix_permMatrix]
  have hz : p.symm (R (p y)) = R y := by
    rcases hR with hR | hR
    · subst R
      simp [Equiv.Perm.mul_apply]
    · subst R
      simp [Equiv.Perm.mul_apply]
  rw [hz]
  by_cases hzy : z = R y
  · rw [hzy]
  · have hyz : R y ≠ z := fun h => hzy h.symm
    simp [hzy, hyz]
lemma insertionFail_zero_ordinary_nonJ_ge_one {q : ℕ}
    (p R : Equiv.Perm (Fin q)) (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q)
    (hx : z.1 ∉ exceptionalSet p) (hy : z.2.1 ∉ exceptionalSet p)
    (hz : z.2.2 ∉ exceptionalSet p)
    (hJ : paperMatchingArray p R z.1 z.2.1 z.2.2 = 0) :
    (1 : ℝ) ≤ insertionFail (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 0 z := by
  classical
  have hgood := h
  rcases h with ⟨k, hcyc, hq, hRcase⟩
  have hq0 := quadOriented_update_zero_0123 p R z.1 z.2.1 z.2.2
  have hq1 := quadOriented_update_zero_0132 p R hgood z.1 z.2.1 z.2.2
  have hq2 := quadOriented_update_zero_0213 p R hgood z.1 z.2.1 z.2.2
  rw [insertionFail_eq_three_sub_quad, hq0, hq1, hq2]
  by_cases hzx : z.2.2 = z.1
  · rw [if_pos hzx]
    by_cases hzy : z.2.1 = R z.1
    · rw [if_pos hzy]
      by_cases hzw : z.2.2 = R z.2.1
      · exfalso
        have hRpx : R z.1 = p z.1 := by
          rcases hRcase with hRcase | hRcase
          · rw [hRcase]
          · rw [hRcase]
            exact outside_exceptionalSet_symm_eq hx
        have hJ1 : paperMatchingArray p R z.1 z.2.1 z.2.2 = 1 :=
          (paperMatchingArray_eq_one_iff_of_ordinary hgood z hx).mpr
            ⟨hzy.trans hRpx, hzx⟩
        rw [hJ1] at hJ
        norm_num at hJ
      · rw [if_neg hzw]
        norm_num
    · rw [if_neg hzy]
      have hc : (if z.2.2 = R z.2.1 then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      linarith
  · rw [if_neg hzx]
    have hb : (if z.2.1 = R z.1 then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hc : (if z.2.2 = R z.2.1 then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    linarith

lemma FourCostStatementAllOrdinary_paperMatching
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R) :
    FourCostStatementAllOrdinary (paperMatchingArray p R) p := by
  rw [FourCostStatementAllOrdinary_paperMatching_iff_outside h,
    FourCostStatementAllOrdinaryOutside_iff_sum h]
  intro z h1 h2 h3 hJ
  have hzero := insertionFail_zero_ordinary_nonJ_ge_one p R h z h1 h2 h3 hJ
  have hle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin 4)))
    (f := fun v : Fin 4 => insertionFail (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) v z)
    (fun v _ => insertionFail_paperMatchingArray_nonneg p R v z)
    (Finset.mem_univ (0 : Fin 4))
  linarith
lemma insertionFail_zero_mixed_ge_two {q : ℕ}
    (p R : Equiv.Perm (Fin q)) (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q)
    (hnotall : ¬ (z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
      ∧ z.2.2 ∈ exceptionalSet p))
    (hnotord : ¬ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
      ∧ z.2.2 ∉ exceptionalSet p)) :
    (2 : ℝ) ≤ insertionFail (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 0 z := by
  classical
  have hgood := h
  rcases h with ⟨k, hcyc, hq, hRcase⟩
  have hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p)
      ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p)) := by
    rintro (hA | hB)
    · exact hnotall hA
    · exact hnotord hB
  have hRmem : ∀ x : Fin q, R x ∈ exceptionalSet p ↔ x ∈ exceptionalSet p := by
    intro x
    rcases hRcase with hRcase | hRcase
    · rw [hRcase]
      exact exceptionalSet_apply_iff hgood x
    · rw [hRcase]
      exact exceptionalSet_symm_apply_iff hgood x
  have hcontra_from_eq : ∀ (hxy : z.1 ∈ exceptionalSet p ↔ z.2.1 ∈ exceptionalSet p)
      (hyz : z.2.1 ∈ exceptionalSet p ↔ z.2.2 ∈ exceptionalSet p), False := by
    intro hxy hyz
    by_cases hx : z.1 ∈ exceptionalSet p
    · apply hmix
      left
      exact ⟨hx, hxy.mp hx, hyz.mp (hxy.mp hx)⟩
    · apply hmix
      right
      have hy : z.2.1 ∉ exceptionalSet p := fun hy => hx (hxy.mpr hy)
      exact ⟨hx, hy, fun hz => hy (hyz.mpr hz)⟩
  have hq0 := quadOriented_update_zero_0123 p R z.1 z.2.1 z.2.2
  have hq1 := quadOriented_update_zero_0132 p R hgood z.1 z.2.1 z.2.2
  have hq2 := quadOriented_update_zero_0213 p R hgood z.1 z.2.1 z.2.2
  rw [insertionFail_eq_three_sub_quad, hq0, hq1, hq2]
  by_cases hA : z.2.2 = z.1
  · have hBnot : ¬ z.2.1 = R z.1 := by
      intro hB
      apply hcontra_from_eq
      · rw [hB]
        exact (hRmem z.1).symm
      · rw [hA, hB]
        exact hRmem z.1
    have hCnot : ¬ z.2.2 = R z.2.1 := by
      intro hC
      apply hcontra_from_eq
      · rw [← hA, hC]
        exact hRmem z.2.1
      · rw [hC]
        exact (hRmem z.2.1).symm
    rw [if_pos hA, if_neg hBnot, if_neg hCnot]
    norm_num
  · rw [if_neg hA]
    by_cases hB : z.2.1 = R z.1
    · have hCnot : ¬ z.2.2 = R z.2.1 := by
        intro hC
        apply hcontra_from_eq
        · rw [hB]
          exact (hRmem z.1).symm
        · rw [hC]
          exact (hRmem z.2.1).symm
      rw [if_pos hB, if_neg hCnot]
      norm_num
    · rw [if_neg hB]
      have hc : (if z.2.2 = R z.2.1 then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      linarith

lemma localMarg_singleTriple_01 (x y z : Fin q) :
    localMarg (singleTriple x y z) 0 1 = singleMatrix x y := by
  classical
  funext a b
  by_cases hb : b = y <;> by_cases ha : a = x <;>
    simp [localMarg, margXY, singleTriple, singleMatrix, hb, ha]

lemma localMarg_singleTriple_02 (x y z : Fin q) :
    localMarg (singleTriple x y z) 0 2 = singleMatrix x z := by
  classical
  funext a b
  by_cases hb : b = z <;> by_cases ha : a = x <;>
    simp [localMarg, margXZ, singleTriple, singleMatrix, hb, ha]

lemma localMarg_singleTriple_12 (x y z : Fin q) :
    localMarg (singleTriple x y z) 1 2 = singleMatrix y z := by
  classical
  funext a b
  by_cases hb : b = z <;> by_cases ha : a = y <;>
    simp [localMarg, margYZ, singleTriple, singleMatrix, hb, ha]
lemma quadOriented_update_one_0123 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 1 (singleTriple x y z)) 0 1 2 3
      = if (R * p).symm ((R * p).symm (R y)) = x then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 1 (singleTriple x y z)
  have h0 : marginAt L 0 3 1 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  have h1 : marginAt L 1 0 2 = singleMatrix x y := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_01]
  have h2 : marginAt L 2 1 3 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h3 : marginAt L 3 2 0 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h1, h2, h3]
  rw [trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma quadOriented_update_one_0132 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 1 (singleTriple x y z)) 0 1 3 2
      = if p.symm ((R * p).symm (R z)) = x then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 1 (singleTriple x y z)
  have h0 : marginAt L 0 2 1 = permMatrix p.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
    rw [permMatrix_transpose_eq]
  have h1 : marginAt L 1 0 3 = singleMatrix x z := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_02]
  have h3 : marginAt L 3 1 2 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h2 : marginAt L 2 3 0 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h1, h3, h2]
  rw [trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma quadOriented_update_one_0213 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 1 (singleTriple x y z)) 0 2 1 3
      = if p ((p * (R * p).symm) (p.symm z)) = y then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 1 (singleTriple x y z)
  have h0 : marginAt L 0 3 2 = permMatrix (p * r.symm) := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_21 p r
  have h2 : marginAt L 2 0 1 = permMatrix p := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
  have h1 : marginAt L 1 2 3 = singleMatrix y z := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_12]
  have h3 : marginAt L 3 1 0 = permMatrix p.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h2, h1, h3]
  rw [trace4_rotate_left, trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma insertionFail_one_mixed_ge_two {q : ℕ}
    (p R : Equiv.Perm (Fin q)) (h : GoodMatchingLaw p R)
    (z : Fin q × Fin q × Fin q)
    (hnotall : ¬ (z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
      ∧ z.2.2 ∈ exceptionalSet p))
    (hnotord : ¬ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
      ∧ z.2.2 ∉ exceptionalSet p)) :
    (2 : ℝ) ≤ insertionFail (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 1 z := by
  classical
  have hgood := h
  rcases h with ⟨k, hcyc, hq, hRcase⟩
  have hmix : ¬ ((z.1 ∈ exceptionalSet p ∧ z.2.1 ∈ exceptionalSet p
        ∧ z.2.2 ∈ exceptionalSet p)
      ∨ (z.1 ∉ exceptionalSet p ∧ z.2.1 ∉ exceptionalSet p
        ∧ z.2.2 ∉ exceptionalSet p)) := by
    rintro (hA | hB)
    · exact hnotall hA
    · exact hnotord hB
  have hRmem : ∀ x : Fin q, R x ∈ exceptionalSet p ↔ x ∈ exceptionalSet p := by
    intro x
    rcases hRcase with hRcase | hRcase
    · rw [hRcase]
      exact exceptionalSet_apply_iff hgood x
    · rw [hRcase]
      exact exceptionalSet_symm_apply_iff hgood x
  have hpmem : ∀ x : Fin q, p x ∈ exceptionalSet p ↔ x ∈ exceptionalSet p :=
    exceptionalSet_apply_iff hgood
  have hpsmem : ∀ x : Fin q, p.symm x ∈ exceptionalSet p ↔ x ∈ exceptionalSet p :=
    exceptionalSet_symm_apply_iff hgood
  have hrmem : ∀ x : Fin q, (R * p) x ∈ exceptionalSet p ↔ x ∈ exceptionalSet p := by
    intro x
    rw [Equiv.Perm.mul_apply]
    exact (hRmem (p x)).trans (hpmem x)
  have hrmem_symm : ∀ x : Fin q, (R * p).symm x ∈ exceptionalSet p ↔ x ∈ exceptionalSet p := by
    intro x
    have hx := hrmem ((R * p).symm x)
    simpa using hx.symm
  have hcontra_from_eq : ∀ (hxy : z.1 ∈ exceptionalSet p ↔ z.2.1 ∈ exceptionalSet p)
      (hyz : z.2.1 ∈ exceptionalSet p ↔ z.2.2 ∈ exceptionalSet p), False := by
    intro hxy hyz
    by_cases hx : z.1 ∈ exceptionalSet p
    · apply hmix
      left
      exact ⟨hx, hxy.mp hx, hyz.mp (hxy.mp hx)⟩
    · apply hmix
      right
      have hy : z.2.1 ∉ exceptionalSet p := fun hy => hx (hxy.mpr hy)
      exact ⟨hx, hy, fun hz => hy (hyz.mpr hz)⟩
  have hmemA : ((R * p).symm ((R * p).symm (R z.2.1)) ∈ exceptionalSet p)
      ↔ z.2.1 ∈ exceptionalSet p := by
    simp only [hrmem_symm, hRmem]
  have hmemB : p.symm ((R * p).symm (R z.2.2)) ∈ exceptionalSet p
      ↔ z.2.2 ∈ exceptionalSet p := by
    simp only [hpsmem, hrmem_symm, hRmem]
  have hmemC : p ((p * (R * p).symm) (p.symm z.2.2)) ∈ exceptionalSet p
      ↔ z.2.2 ∈ exceptionalSet p := by
    simp only [Equiv.Perm.mul_apply, hpmem, hpsmem, hrmem_symm, hRmem]
  have hq0 := quadOriented_update_one_0123 p R z.1 z.2.1 z.2.2
  have hq1 := quadOriented_update_one_0132 p R z.1 z.2.1 z.2.2
  have hq2 := quadOriented_update_one_0213 p R z.1 z.2.1 z.2.2
  rw [insertionFail_eq_three_sub_quad, hq0, hq1, hq2]
  by_cases hA : (R * p).symm ((R * p).symm (R z.2.1)) = z.1
  · have hBnot : ¬ p.symm ((R * p).symm (R z.2.2)) = z.1 := by
      intro hB
      have hxy : z.1 ∈ exceptionalSet p ↔ z.2.1 ∈ exceptionalSet p := by
        rw [← hA]
        exact hmemA
      have hxz : z.1 ∈ exceptionalSet p ↔ z.2.2 ∈ exceptionalSet p := by
        rw [← hB]
        exact hmemB
      exact hcontra_from_eq hxy (hxy.symm.trans hxz)
    have hCnot : ¬ p ((p * (R * p).symm) (p.symm z.2.2)) = z.2.1 := by
      intro hC
      have hxy : z.1 ∈ exceptionalSet p ↔ z.2.1 ∈ exceptionalSet p := by
        rw [← hA]
        exact hmemA
      have hyz : z.2.1 ∈ exceptionalSet p ↔ z.2.2 ∈ exceptionalSet p := by
        rw [← hC]
        exact hmemC
      exact hcontra_from_eq hxy hyz
    rw [if_pos hA, if_neg hBnot, if_neg hCnot]
    norm_num
  · rw [if_neg hA]
    by_cases hB : p.symm ((R * p).symm (R z.2.2)) = z.1
    · have hCnot : ¬ p ((p * (R * p).symm) (p.symm z.2.2)) = z.2.1 := by
        intro hC
        have hxz : z.1 ∈ exceptionalSet p ↔ z.2.2 ∈ exceptionalSet p := by
          rw [← hB]
          exact hmemB
        have hyz : z.2.1 ∈ exceptionalSet p ↔ z.2.2 ∈ exceptionalSet p := by
          rw [← hC]
          exact hmemC
        exact hcontra_from_eq (hxz.trans hyz.symm) hyz
      rw [if_pos hB, if_neg hCnot]
      norm_num
    · rw [if_neg hB]
      have hc : (if p ((p * (R * p).symm) (p.symm z.2.2)) = z.2.1
          then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      linarith
lemma FourCostStatementMixed_paperMatching {q : ℕ}
    (p R : Equiv.Perm (Fin q)) (h : GoodMatchingLaw p R) :
    FourCostStatementMixed (paperMatchingArray p R) p := by
  classical
  apply FourCostStatementMixed_of_thresholds h
  intro z hna hno
  let f : Fin 4 → ℝ := fun v =>
    insertionFail (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) v z
  have h0 : (2 : ℝ) ≤ f 0 := insertionFail_zero_mixed_ge_two p R h z hna hno
  have h1 : (2 : ℝ) ≤ f 1 := insertionFail_one_mixed_ge_two p R h z hna hno
  have h2 : (0 : ℝ) ≤ f 2 := insertionFail_paperMatchingArray_nonneg p R 2 z
  have h3 : (0 : ℝ) ≤ f 3 := insertionFail_paperMatchingArray_nonneg p R 3 z
  have hsum4 : (4 : ℝ) ≤ ∑ v : Fin 4, f v := by
    have hsplit : (∑ v : Fin 4, f v) = f 0 + f 1 + f 2 + f 3 := by
      simp [Fin.sum_univ_four]
    linarith
  constructor
  · intro he
    linarith
  · intro he
    linarith

lemma FourCostStatementOffExceptional_paperMatching
    {p R : Equiv.Perm (Fin q)} (h : GoodMatchingLaw p R) :
    FourCostStatementOffExceptional (paperMatchingArray p R) p := by
  rw [FourCostStatementOffExceptional_iff]
  exact ⟨FourCostStatementAllOrdinary_paperMatching h,
    FourCostStatementMixed_paperMatching p R h⟩

lemma universalFourCost_of_canonical_bridges
    (hbr : ∀ k : ℕ,
      ExceptionalBridgeSelf (canonicalCyclePerm k)
        ∧ ExceptionalBridgeInv (canonicalCyclePerm k)) :
    UniversalFourCost := by
  apply universalFourCost_of_canonical_sufficient
  intro k
  rcases hbr k with ⟨hS, hI⟩
  exact ⟨hS, hI,
    FourCostStatementOffExceptional_paperMatching (canonicalCyclePerm_goodSelf k),
    FourCostStatementOffExceptional_paperMatching (canonicalCyclePerm_goodInv k)⟩
lemma quadOriented_update_two_0123 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 2 (singleTriple x y z)) 0 1 2 3
      = if p ((R * p).symm ((R * p).symm z)) = y then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 2 (singleTriple x y z)
  have h0 : marginAt L 0 3 1 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  have h1 : marginAt L 1 0 2 = permMatrix p := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
  have h2 : marginAt L 2 1 3 = singleMatrix y z := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_12]
  have h3 : marginAt L 3 2 0 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h1, h2, h3]
  rw [trace4_rotate_left, trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma quadOriented_update_two_0132 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 2 (singleTriple x y z)) 0 1 3 2
      = if R ((R * p) (p.symm x)) = z then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 2 (singleTriple x y z)
  have h0 : marginAt L 0 2 1 = permMatrix p.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
    rw [permMatrix_transpose_eq]
  have h1 : marginAt L 1 0 3 = permMatrix r := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rfl
  have h3 : marginAt L 3 1 2 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h2 : marginAt L 2 3 0 = singleMatrix z x := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_20]
  unfold quadOriented
  rw [h0, h1, h3, h2]
  rw [trace4_rotate_left, trace4_rotate_left, trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma quadOriented_update_two_0213 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 2 (singleTriple x y z)) 0 2 1 3
      = if (p * (R * p).symm) (p.symm (R y)) = x then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 2 (singleTriple x y z)
  have h0 : marginAt L 0 3 2 = permMatrix (p * r.symm) := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_21 p r
  have h2 : marginAt L 2 0 1 = singleMatrix x y := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_01]
  have h1 : marginAt L 1 2 3 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h3 : marginAt L 3 1 0 = permMatrix p.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h2, h1, h3]
  rw [trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma quadOriented_update_three_0123 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 3 (singleTriple x y z)) 0 1 2 3
      = if R (p ((R * p).symm x)) = z then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 3 (singleTriple x y z)
  have h0 : marginAt L 0 3 1 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  have h1 : marginAt L 1 0 2 = permMatrix p := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
  have h2 : marginAt L 2 1 3 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h3 : marginAt L 3 2 0 = singleMatrix z x := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_20]
  unfold quadOriented
  rw [h0, h1, h2, h3]
  rw [trace4_rotate_left, trace4_rotate_left, trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma quadOriented_update_three_0132 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 3 (singleTriple x y z)) 0 1 3 2
      = if (R * p) (p.symm ((R * p).symm z)) = y then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 3 (singleTriple x y z)
  have h0 : marginAt L 0 2 1 = permMatrix p.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
    rw [permMatrix_transpose_eq]
  have h1 : marginAt L 1 0 3 = permMatrix r := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rfl
  have h3 : marginAt L 3 1 2 = singleMatrix y z := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_12]
  have h2 : marginAt L 2 3 0 = permMatrix r.symm := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXZ_matchingArray]
    rw [permMatrix_transpose_eq]
  unfold quadOriented
  rw [h0, h1, h3, h2]
  rw [trace4_rotate_left, trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma quadOriented_update_three_0213 {q : ℕ} (p R : Equiv.Perm (Fin q))
    (x y z : Fin q) :
    quadOriented (Function.update (fourTuple (paperMatchingArray p R)
      (paperMatchingArray p R) (paperMatchingArray p R)
      (paperMatchingArray p R)) 3 (singleTriple x y z)) 0 2 1 3
      = if R (p ((p * (R * p).symm) x)) = y then 1 else 0 := by
  classical
  let J := paperMatchingArray p R
  let r := R * p
  let L := Function.update (fourTuple J J J J) 3 (singleTriple x y z)
  have h0 : marginAt L 0 3 2 = permMatrix (p * r.symm) := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_21 p r
  have h2 : marginAt L 2 0 1 = permMatrix p := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margXY_matchingArray]
  have h1 : marginAt L 1 2 3 = permMatrix R := by
    simp [L, J, paperMatchingArray, marginAt, fourTuple, coordIndex, localMarg,
      margYZ_matchingArray]
    rw [mul_assoc]
    change permMatrix (R * (p * p⁻¹)) = permMatrix R
    rw [mul_inv_cancel]
    rfl
  have h3 : marginAt L 3 1 0 = singleMatrix y x := by
    simp [L, marginAt_update_self_singleTriple, coordIndex, localMarg_singleTriple_10]
  unfold quadOriented
  rw [h0, h2, h1, h3]
  rw [trace4_rotate_left, trace4_rotate_left, trace4_rotate_left]
  rw [trace4_singleMatrix_permMatrix]
lemma exceptionalSet_pp_symm_eq {q : ℕ} (p : Equiv.Perm (Fin q)) (h : GoodMatchingLaw p p) {x : Fin q}
    (hx : x ∈ exceptionalSet p) : (p * p).symm x = p x := by
  rw [Equiv.symm_apply_eq]
  have h3 := exceptionalSet_pow_three h hx
  simpa [Equiv.Perm.mul_apply, pow_succ] using h3.symm

set_option maxHeartbeats 8000000 in
theorem exceptionalBridgeSelf_of_goodMatchingLaw {q : ℕ} (p : Equiv.Perm (Fin q))
    (h : GoodMatchingLaw p p) : ExceptionalBridgeSelf p := by
  classical
  intro a ha s t hs ht
  have hpaS : p a ∈ exceptionalSet p := exceptionalSet_maps h ha
  have hp2S : p (p a) ∈ exceptionalSet p := exceptionalSet_maps h hpaS
  have hpsS : p.symm a ∈ exceptionalSet p := exceptionalSet_symm_maps ha
  have h3a : (p ^ 3) a = a := exceptionalSet_pow_three h ha
  have h4a : (p ^ 4) a = p a := by
    rw [show (4 : ℕ) = 1 + 3 by norm_num, pow_add]
    simp [Equiv.Perm.mul_apply, h3a]
  have hpppa : p (p (p a)) = a := by
    simpa [pow_succ, Equiv.Perm.mul_apply] using exceptionalSet_pow_three h ha
  have hne1 : a ≠ p a := by
    intro hh
    exact goodMatchingLaw_p_ne_self h a hh.symm
  have hne1' : p a ≠ a := goodMatchingLaw_p_ne_self h a
  have hne2 : p (p a) ≠ a := by
    intro hh
    have hEq : (p ^ 2) a = (p ^ 0) a := by
      simpa [pow_two, Equiv.Perm.mul_apply] using hh
    have hnum := (exceptional_pow_three_eq_iff h ha (u := 2) (v := 0)
      (by norm_num) (by norm_num)).mp hEq
    norm_num at hnum
  have hne2' : a ≠ p (p a) := fun hh => hne2 hh.symm
  have hne12 : p a ≠ p (p a) := by
    intro hh
    exact hne1 (p.injective hh)
  have hne12' : p (p a) ≠ p a := fun hh => hne12 hh.symm
  rw [sum_insertionFail_eq_twelve_sub_quad]
  simp only [Fin.sum_univ_four,
    quadOriented_update_zero_0123, quadOriented_update_zero_0132 p p h,
    quadOriented_update_zero_0213 p p h,
    quadOriented_update_one_0123, quadOriented_update_one_0132, quadOriented_update_one_0213,
    quadOriented_update_two_0123, quadOriented_update_two_0132, quadOriented_update_two_0213,
    quadOriented_update_three_0123, quadOriented_update_three_0132,
    quadOriented_update_three_0213]
  have hpsne : p.symm a ≠ a := by
    intro hh
    apply hne1
    have hp := congrArg p hh
    simpa using hp
  have hpsne' : a ≠ p.symm a := fun hh => hpsne hh.symm
  rw [paperTestCount_eq_table (1 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ (by decide)]
  interval_cases s <;> interval_cases t <;>
    simp [exceptionalSet_pp_symm_eq p h ha, exceptionalSet_pp_symm_eq p h hpaS, exceptionalSet_pp_symm_eq p h hp2S,
      exceptionalSet_pp_symm_eq p h hpsS, hpppa, h3a, h4a, hne1, hne1', hne2, hne2', hne12, hne12',
      hpsne, hpsne', pow_two, pow_zero, Equiv.Perm.mul_apply, paperFailureTable]
  all_goals norm_num
theorem exceptionalBridgeInv_of_goodMatchingLaw {q : ℕ} (p : Equiv.Perm (Fin q))
    (h : GoodMatchingLaw p p) : ExceptionalBridgeInv p := by
  classical
  intro a ha s t hs ht
  have hInvLaw : GoodMatchingLaw p p⁻¹ := by
    rcases h with ⟨k, hcyc, hq, _⟩
    exact ⟨k, hcyc, hq, Or.inr rfl⟩
  have hpaS : p a ∈ exceptionalSet p := exceptionalSet_maps h ha
  have hp2S : p (p a) ∈ exceptionalSet p := exceptionalSet_maps h hpaS
  have hpsS : p.symm a ∈ exceptionalSet p := exceptionalSet_symm_maps ha
  have h3a : (p ^ 3) a = a := exceptionalSet_pow_three h ha
  have h4a : (p ^ 4) a = p a := by
    rw [show (4 : ℕ) = 1 + 3 by norm_num, pow_add]
    simp [Equiv.Perm.mul_apply, h3a]
  have hpppa : p (p (p a)) = a := by
    simpa [pow_succ, Equiv.Perm.mul_apply] using exceptionalSet_pow_three h ha
  have hne1 : a ≠ p a := by
    intro hh
    exact goodMatchingLaw_p_ne_self h a hh.symm
  have hne1' : p a ≠ a := goodMatchingLaw_p_ne_self h a
  have hne2 : p (p a) ≠ a := by
    intro hh
    have hEq : (p ^ 2) a = (p ^ 0) a := by
      simpa [pow_two, Equiv.Perm.mul_apply] using hh
    have hnum := (exceptional_pow_three_eq_iff h ha (u := 2) (v := 0)
      (by norm_num) (by norm_num)).mp hEq
    norm_num at hnum
  have hne2' : a ≠ p (p a) := fun hh => hne2 hh.symm
  have hne12 : p a ≠ p (p a) := by
    intro hh
    exact hne1 (p.injective hh)
  have hne12' : p (p a) ≠ p a := fun hh => hne12 hh.symm
  rw [sum_insertionFail_eq_twelve_sub_quad]
  simp only [Fin.sum_univ_four,
    quadOriented_update_zero_0123, quadOriented_update_zero_0132 p p⁻¹ hInvLaw,
    quadOriented_update_zero_0213 p p⁻¹ hInvLaw,
    quadOriented_update_one_0123, quadOriented_update_one_0132, quadOriented_update_one_0213,
    quadOriented_update_two_0123, quadOriented_update_two_0132, quadOriented_update_two_0213,
    quadOriented_update_three_0123, quadOriented_update_three_0132,
    quadOriented_update_three_0213]
  have hpsne : p.symm a ≠ a := by
    intro hh
    apply hne1
    have hp := congrArg p hh
    simpa using hp
  have hpsne' : a ≠ p.symm a := fun hh => hpsne hh.symm
  have hs1 : (Equiv.symm (1 : Equiv.Perm (Fin q))) = 1 := by ext x; rfl
  have hsym1 : p.symm a = p (p a) := by
    rw [Equiv.symm_apply_eq]
    exact h3a.symm
  have hsym2 : p.symm (p.symm a) = p a := by
    rw [hsym1]
    simp
  rw [paperTestCount_eq_table (2 : Fin 3) ⟨s, hs⟩ ⟨t, ht⟩ (by decide)]
  interval_cases s <;> interval_cases t <;>
    simp [exceptionalSet_pp_symm_eq p h ha, exceptionalSet_pp_symm_eq p h hpaS, exceptionalSet_pp_symm_eq p h hp2S,
      exceptionalSet_pp_symm_eq p h hpsS, hpppa, h3a, h4a, hne1, hne1', hne2, hne2', hne12, hne12',
      hpsne, hpsne', hs1, hsym1, hsym2, pow_two, pow_zero, Equiv.Perm.mul_apply, paperFailureTable]
  all_goals norm_num

theorem universalFourCost_holds : UniversalFourCost := by
  apply universalFourCost_of_canonical_bridges
  intro k
  exact ⟨exceptionalBridgeSelf_of_goodMatchingLaw (canonicalCyclePerm k)
      (canonicalCyclePerm_goodSelf k),
    exceptionalBridgeInv_of_goodMatchingLaw (canonicalCyclePerm k)
      (canonicalCyclePerm_goodSelf k)⟩
theorem windowRigidity_strongRate
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n)) (hq5 : ∀ n, 5 ≤ qseq n)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hCseq : ∀ n, IsCoupling (Cseq n))
    (wseq : (n : ℕ) →
      (Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n))) → ℝ)
    (rseq : ℕ → ℝ)
    (Iseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hw0 : ∀ n p, 0 ≤ wseq n p) (hr0 : ∀ n, 0 ≤ rseq n)
    (hsum : ∀ n, (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
      wseq n p) + rseq n = 1)
    (hI : ∀ n, 0 < rseq n → IsCoupling (Iseq n) ∧ Irreducible (Iseq n))
    (heq : ∀ n x y z, Cseq n x y z =
      (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p * matchingArray p.1 p.2 x y z) + rseq n * Iseq n x y z)
    (hT : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N,
      windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
        < ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10))
    (hE : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N,
      windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3
        < ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r
          ∧ l1Dist (Cseq n) (paperMatchingArray p r) < ε  := by
  exact windowRigidity_strongRate_of_fourCost universalFourCost_holds qseq hqodd hq5
    Cseq hCseq wseq rseq Iseq hw0 hr0 hsum hI heq hT hE

set_option maxHeartbeats 1000000 in
lemma windowFunctional_abs_sub_three_lt {q : ℕ}
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h1 : |windowL L - 3| < ε / 4) (h2 : |windowT L| < ε / 4) :
    |windowFunctional L - 3| < ε := by
  have hbound : |windowFunctional L - 3|
      ≤ |windowL L - 3| + 3 * |windowT L| := by
    unfold windowFunctional
    calc
      |windowL L + 3 * windowT L - 3|
          = |(windowL L - 3) + 3 * windowT L| := by ring
      _ ≤ |windowL L - 3| + |3 * windowT L| := abs_add_le _ _
      _ = |windowL L - 3| + 3 * |windowT L| := by
        rw [abs_mul]
        norm_num
  nlinarith

lemma windowFunctional_tendsto_three_of_windowL_windowT
    (qseq : ℕ → ℕ)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  rcases hL (ε / 4) hε4 with ⟨NL, hNL⟩
  rcases hT (ε / 4) hε4 with ⟨NT, hNT⟩
  refine ⟨max NL NT, fun n hn => ?_⟩
  exact windowFunctional_abs_sub_three_lt _ hε
    (hNL n (le_trans (le_max_left _ _) hn))
    (hNT n (le_trans (le_max_right _ _) hn))
theorem windowRigidity_strongRate_couplings
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n)) (hq5 : ∀ n, 5 ≤ qseq n)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hCseq : ∀ n, IsCoupling (Cseq n))
    (hT : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N,
      windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
        < ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10))
    (hE : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N,
      windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3
        < ρ ^ 4 / (1000000 * ((qseq n : ℝ) + 1) ^ 10)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧ l1Dist (Cseq n) (paperMatchingArray p r) < ε := by
  classical
  have hqpos : ∀ n, 0 < qseq n := by
    intro n
    rcases hqodd n with ⟨k, hk⟩
    omega
  have hdec : ∀ n, ∃ w : (Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n))) → ℝ,
      ∃ r : ℝ, ∃ I : Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ,
        (∀ p, 0 ≤ w p) ∧ 0 ≤ r ∧
        (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)), w p) + r = 1 ∧
        (0 < r → IsCoupling I ∧ Irreducible I) ∧
        ∀ x y z : Fin (qseq n),
          Cseq n x y z = (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
              w p * matchingArray p.1 p.2 x y z) + r * I x y z := by
    intro n
    have hEq : IsEqualMarginal (Cseq n) 1 := hCseq n
    exact exists_matching_decomposition (q := qseq n) (hqpos n) hEq (by norm_num)
  choose wseq rseq Iseq hprop using hdec
  exact windowRigidity_strongRate qseq hqodd hq5 Cseq hCseq wseq rseq Iseq
    (fun n => (hprop n).1) (fun n => (hprop n).2.1) (fun n => (hprop n).2.2.1)
    (fun n => (hprop n).2.2.2.1) (fun n => (hprop n).2.2.2.2)
    hT hE

set_option maxHeartbeats 1000000 in
lemma windowL_abs_sub_three_lt_of_windowFunctional {q : ℕ}
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hF : |windowFunctional L - 3| < ε / 4) (hT : |windowT L| < ε / 4) :
    |windowL L - 3| < ε := by
  have hrewrite : windowL L - 3 = (windowFunctional L - 3) - 3 * windowT L := by
    unfold windowFunctional
    ring
  have hbound : |windowL L - 3|
      ≤ |windowFunctional L - 3| + 3 * |windowT L| := by
    rw [hrewrite]
    calc
      |(windowFunctional L - 3) - 3 * windowT L|
          ≤ |windowFunctional L - 3| + |3 * windowT L| := abs_sub _ _
      _ = |windowFunctional L - 3| + 3 * |windowT L| := by
        rw [abs_mul]
        norm_num
  nlinarith

lemma windowL_tendsto_three_of_windowFunctional_windowT
    (qseq : ℕ → ℕ)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hF : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  rcases hF (ε / 4) hε4 with ⟨NF, hNF⟩
  rcases hT (ε / 4) hε4 with ⟨NT, hNT⟩
  refine ⟨max NF NT, fun n hn => ?_⟩
  exact windowL_abs_sub_three_lt_of_windowFunctional _ hε
    (hNF n (le_trans (le_max_left _ _) hn))
    (hNT n (le_trans (le_max_right _ _) hn))
theorem windowRigidity_weakRate_of_hrtend
    (hfourU : ∀ {q : ℕ} {p R : Equiv.Perm (Fin q)},
      GoodMatchingLaw p R → FourCostStatement (paperMatchingArray p R) p)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n)) (hq5 : ∀ n, 5 ≤ qseq n)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hCseq : ∀ n, IsCoupling (Cseq n))
    (wseq : (n : ℕ) →
      (Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n))) → ℝ)
    (rseq : ℕ → ℝ)
    (Iseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hw0 : ∀ n p, 0 ≤ wseq n p) (hr0 : ∀ n, 0 ≤ rseq n)
    (hsum : ∀ n, (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
      wseq n p) + rseq n = 1)
    (hI : ∀ n, 0 < rseq n → IsCoupling (Iseq n) ∧ Irreducible (Iseq n))
    (heq : ∀ n x y z, Cseq n x y z =
      (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p * matchingArray p.1 p.2 x y z) + rseq n * Iseq n x y z)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε)
    (hrtend : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N, rseq n < ρ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r
          ∧ l1Dist (Cseq n) (paperMatchingArray p r) < ε := by
  classical
  have hFweak := windowFunctional_tendsto_three_of_windowL_windowT qseq Cseq hL hT

  intro ε hεpos
  let δ : ℝ := 1 / 1000
  let η : ℝ := min (ε / 20000) (1 / 20000)
  have hηpos : 0 < η := lt_min (by positivity) (by norm_num)
  have hηeps : η ≤ ε / 20000 := min_le_left _ _
  have hηsmall : η ≤ 1 / 20000 := min_le_right _ _
  have hδ1 : 2 * δ < 1 := by dsimp [δ]; norm_num
  have hδ2 : 2 * δ < ((1 - 2 * δ) / 3) ^ 4 := by dsimp [δ]; norm_num
  have hc0geom : (1 / 4 : ℝ) ≤ (1 - 2 * δ) / 3 := by dsimp [δ]; norm_num
  have hc0cube : (1 / 64 : ℝ) ≤ ((1 - 2 * δ) / 3) ^ 3 := by
    calc
      (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ 3 := by norm_num
      _ ≤ ((1 - 2 * δ) / 3) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hc0geom 3
  have hεpure : 8 * η / ((1 - 2 * δ) / 3) ^ 3 < ε := by
    have h := mul_le_mul_of_nonneg_left hηeps (by norm_num : (0 : ℝ) ≤ 8 / ((1 - 2 * δ) / 3) ^ 3)
    have hcoef : (8 : ℝ) / ((1 - 2 * δ) / 3) ^ 3 ≤ 512 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hc0cube]
    calc
      8 * η / ((1 - 2 * δ) / 3) ^ 3
          = (8 / ((1 - 2 * δ) / 3) ^ 3) * η := by ring
      _ ≤ (8 / ((1 - 2 * δ) / 3) ^ 3) * (ε / 20000) := h
      _ ≤ 512 * (ε / 20000) := by
            exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ < ε := by nlinarith
  obtain ⟨N0, hN0⟩ := hrtend (1 / 2) (by norm_num)
  obtain ⟨NT, hNT⟩ := hT η hηpos
  obtain ⟨NE, hNE⟩ := hFweak η hηpos
  refine ⟨max N0 (max NT NE), ?_⟩
  intro n hn
  have hN0n : N0 ≤ n := le_trans (le_max_left N0 (max NT NE)) hn
  have hmaxNTNE : max NT NE ≤ n := le_trans (le_max_right N0 (max NT NE)) hn
  have hNTn : NT ≤ n := le_trans (le_max_left NT NE) hmaxNTNE
  have hNEn : NE ≤ n := le_trans (le_max_right NT NE) hmaxNTNE
  have hTη : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) < η :=
    (abs_lt.mp (hNT n hNTn)).2
  have hEη : windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3 < η :=
    (abs_lt.mp (hNE n hNEn)).2
  have hrle : rseq n ≤ 1 / 2 := le_of_lt (hN0 n hN0n)
  have hrlt : rseq n < 1 := lt_of_le_of_lt hrle (by norm_num)
  have hηδ : η ≤ δ := by
    have h1 : η ≤ 1 / 20000 := hηsmall
    dsimp [δ]
    linarith
  have hTδ : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) < δ :=
    lt_of_lt_of_le hTη hηδ
  have hEδ : windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3 < δ :=
    lt_of_lt_of_le hEη hηδ
  by_cases hrz : rseq n = 0
  · have hsumw : (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p) = 1 := by
      have h := hsum n
      rw [hrz] at h
      simpa using h
    have heqpure : ∀ x y z, Cseq n x y z =
        ∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
          wseq n p * matchingArray p.1 p.2 x y z := by
      intro x y z
      have h := heq n x y z
      rw [hrz] at h
      simpa using h
    let M : Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ :=
      fun x y z => ∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p * matchingArray p.1 p.2 x y z
    have hCmix : M = Cseq n := by
      funext x y z
      exact (heqpure x y z).symm
    have hTδ' : windowT (fourTuple M M M M) < δ := by
      simpa [hCmix] using hTδ
    have hEδ' : windowFunctional (fourTuple M M M M) - 3 < δ := by
      simpa [hCmix] using hEδ
    have hgood0 := matching_good_weight_ge_one_sub_two_mul (hqodd n) (hq5 n)
      (wseq n) (hw0 n) hsumw hTδ' hEδ'
    exact l1Dist_paperMatchingArray_lt_of_pure_matchingWeight hfourU (hqodd n) (hq5 n)
      (hCseq n) (hw0 n) hsumw heqpure hgood0 hδ1 hδ2 hTη hEη hεpure
  · have hrpos : 0 < rseq n := lt_of_le_of_ne (hr0 n) (Ne.symm hrz)
    have hIc : IsCoupling (Iseq n) := (hI n hrpos).1
    have hrge : (1 / 2 : ℝ) ≤ 1 - rseq n := by linarith
    have hpow : ((1 / 2 : ℝ)) ^ 4 ≤ (1 - rseq n) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hrge 4
    have hden : (1 / 16000 : ℝ) ≤ (1 - rseq n) ^ 4 * δ := by
      dsimp [δ]
      nlinarith [hpow]
    have hηltden : η < (1 - rseq n) ^ 4 * δ := by
      dsimp [δ] at hden ⊢
      linarith [hηsmall, hden]
    have hTscaled : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
        < (1 - rseq n) ^ 4 * δ := lt_of_lt_of_le hTη (le_of_lt hηltden)
    have hEscaled : windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3
        < (1 - rseq n) ^ 4 * δ := lt_of_lt_of_le hEη (le_of_lt hηltden)
    have hgoodPos := matching_decomposition_good_weight_ge (hqodd n) (hq5 n)
      (hCseq n) hIc (hw0 n) hrpos hrlt (hsum n) (heq n) hTscaled hEscaled
    have hcge : (1 / 8 : ℝ) ≤ (1 - rseq n) * (1 - 2 * δ) / 3 := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - rseq n := by linarith
      nlinarith [hc0geom]
    have hccube : (1 / 512 : ℝ) ≤ ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3 := by
      calc
        (1 / 512 : ℝ) = (1 / 8 : ℝ) ^ 3 := by norm_num
        _ ≤ ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hcge 3
    have hεstep : 8 * η / ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3 < ε := by
      have hcoef : (8 : ℝ) / ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3 ≤ 4096 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hccube]
      calc
        8 * η / ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3
            = (8 / ((1 - rseq n) * (1 - 2 * δ) / 3) ^ 3) * η := by ring
        _ ≤ 4096 * (ε / 20000) := by
              exact mul_le_mul hcoef hηeps (by positivity) (by norm_num)
        _ < ε := by nlinarith
    exact l1Dist_paperMatchingArray_lt_of_goodMatchingWeight hfourU (hqodd n) (hq5 n)
      (hCseq n) hIc (hr0 n) hrpos hrlt (hw0 n) (hsum n) (heq n)
      hgoodPos hδ1 hδ2 hTη hEη hεstep

def QualitativeIrreducibleWeightStatement : Prop :=
  ∀ (qseq : ℕ → ℕ), (∀ n, Odd (qseq n)) → (∀ n, 5 ≤ qseq n) →
    ∀ (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ),
      (∀ n, IsCoupling (Cseq n)) →
    ∀ (wseq : (n : ℕ) →
        (Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n))) → ℝ)
      (rseq : ℕ → ℝ)
      (Iseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ),
      (∀ n p, 0 ≤ wseq n p) → (∀ n, 0 ≤ rseq n) →
      (∀ n, (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p) + rseq n = 1) →
      (∀ n, 0 < rseq n → IsCoupling (Iseq n) ∧ Irreducible (Iseq n)) →
      (∀ n x y z, Cseq n x y z =
        (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
          wseq n p * matchingArray p.1 p.2 x y z) + rseq n * Iseq n x y z) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        |windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε) →
      ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n ≥ N, rseq n < ρ

set_option maxHeartbeats 2000000 in
theorem windowRigidityStatement_of_qualitative
    (hQ : QualitativeIrreducibleWeightStatement) : WindowRigidityStatement := by
  classical
  intro qseq hqodd hqbound Cseq hC hL hT
  obtain ⟨N5, hN5⟩ := hqbound 5
  let q' : ℕ → ℕ := fun m => qseq (N5 + m)
  let C' : (n : ℕ) → Fin (q' n) → Fin (q' n) → Fin (q' n) → ℝ :=
    fun m => Cseq (N5 + m)
  have hqodd' : ∀ m, Odd (q' m) := fun m => hqodd (N5 + m)
  have hq5' : ∀ m, 5 ≤ q' m := fun m => hN5 (N5 + m) (by omega)
  have hC' : ∀ m, IsCoupling (C' m) := fun m => hC (N5 + m)
  have hL' : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      |windowL (fourTuple (C' m) (C' m) (C' m) (C' m)) - 3| < ε := by
    intro ε hε
    rcases hL ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm => hN (N5 + m) (by omega)⟩
  have hT' : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      |windowT (fourTuple (C' m) (C' m) (C' m) (C' m))| < ε := by
    intro ε hε
    rcases hT ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm => hN (N5 + m) (by omega)⟩
  have hqpos : ∀ m, 0 < q' m := by
    intro m
    rcases hqodd' m with ⟨k, hk⟩
    omega
  have hdec : ∀ m, ∃ w : (Equiv.Perm (Fin (q' m)) × Equiv.Perm (Fin (q' m))) → ℝ,
      ∃ r : ℝ, ∃ I : Fin (q' m) → Fin (q' m) → Fin (q' m) → ℝ,
        (∀ p, 0 ≤ w p) ∧ 0 ≤ r ∧
        (∑ p : Equiv.Perm (Fin (q' m)) × Equiv.Perm (Fin (q' m)), w p) + r = 1 ∧
        (0 < r → IsCoupling I ∧ Irreducible I) ∧
        ∀ x y z : Fin (q' m),
          C' m x y z = (∑ p : Equiv.Perm (Fin (q' m)) × Equiv.Perm (Fin (q' m)),
              w p * matchingArray p.1 p.2 x y z) + r * I x y z := by
    intro m
    have hEq : IsEqualMarginal (C' m) 1 := hC' m
    exact exists_matching_decomposition (q := q' m) (hqpos m) hEq (by norm_num)
  choose wseq rseq Iseq hprop using hdec
  have hrt := hQ q' hqodd' hq5' C' hC' wseq rseq Iseq
    (fun m => (hprop m).1) (fun m => (hprop m).2.1) (fun m => (hprop m).2.2.1)
    (fun m => (hprop m).2.2.2.1) (fun m => (hprop m).2.2.2.2) hL' hT'
  have hres := windowRigidity_weakRate_of_hrtend universalFourCost_holds q' hqodd' hq5'
    C' hC' wseq rseq Iseq (fun m => (hprop m).1) (fun m => (hprop m).2.1)
    (fun m => (hprop m).2.2.1) (fun m => (hprop m).2.2.2.1)
    (fun m => (hprop m).2.2.2.2) hL' hT' hrt
  intro ε hε
  rcases hres ε hε with ⟨M, hM⟩
  refine ⟨N5 + M, fun n hn => ?_⟩
  have hmn : M ≤ n - N5 := by omega
  rcases hM (n - N5) hmn with ⟨p, r, hgood, hdist⟩
  have hsum : N5 + (n - N5) = n := by omega
  rw [← hsum]
  exact ⟨p, r, hgood, hdist⟩

/-- Conditional version of `WindowRigidityStatement` in the equivalent
`windowFunctional` formulation. -/
theorem windowRigidity_of_windowFunctional
    (hW : WindowRigidityStatement)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqbound : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hCseq : ∀ n, IsCoupling (Cseq n))
    (hF : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧ l1Dist (Cseq n) (paperMatchingArray p r) < ε := by
  have hL := windowL_tendsto_three_of_windowFunctional_windowT qseq Cseq hF hT
  exact hW qseq hqodd hqbound Cseq hCseq hL hT
lemma irreducible_windows_tendsto_zero_of_weight_bounded
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n)) (hq5 : ∀ n, 5 ≤ qseq n)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hCseq : ∀ n, IsCoupling (Cseq n))
    (wseq : (n : ℕ) →
      (Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n))) → ℝ)
    (rseq : ℕ → ℝ)
    (Iseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hw0 : ∀ n p, 0 ≤ wseq n p) (hr0 : ∀ n, 0 ≤ rseq n)
    (hsum : ∀ n, (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
      wseq n p) + rseq n = 1)
    (hI : ∀ n, 0 < rseq n → IsCoupling (Iseq n) ∧ Irreducible (Iseq n))
    (heq : ∀ n x y z, Cseq n x y z =
      (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p * matchingArray p.1 p.2 x y z) + rseq n * Iseq n x y z)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε)
    {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ∃ N0 : ℕ, ∀ n ≥ N0, ρ ≤ rseq n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      windowFunctional (fourTuple (Iseq n) (Iseq n) (Iseq n) (Iseq n)) - 3 < ε
        ∧ windowT (fourTuple (Iseq n) (Iseq n) (Iseq n) (Iseq n)) < ε := by
  classical
  have hFconv : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
      windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3 < δ := by
    intro δ hδ
    have hδ4 : 0 < δ / 4 := by positivity
    rcases hL (δ / 4) hδ4 with ⟨NL, hNL⟩
    rcases hT (δ / 4) hδ4 with ⟨NT, hNT⟩
    refine ⟨max NL NT, fun n hn => ?_⟩
    have hLlt := hNL n (le_trans (le_max_left _ _) hn)
    have hTlt := hNT n (le_trans (le_max_right _ _) hn)
    have habs := windowFunctional_abs_sub_three_lt
      (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) hδ hLlt hTlt
    linarith [abs_lt.mp habs]
  rcases hρr with ⟨N0, hN0⟩
  intro ε hε
  have hρε : 0 < ρ ^ 4 * ε := by positivity
  rcases hT (ρ ^ 4 * ε) hρε with ⟨NT, hNT⟩
  rcases hFconv (ρ ^ 4 * ε) hρε with ⟨NE, hNE⟩
  refine ⟨max N0 (max NT NE), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hnT : NT ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnE : NE ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hρn : ρ ≤ rseq n := hN0 n hn0
  have hrpos : 0 < rseq n := lt_of_lt_of_le hρ0 hρn
  obtain ⟨hIc, hIi⟩ := hI n hrpos
  have hTC : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
      < ρ ^ 4 * ε := (abs_lt.mp (hNT n hnT)).2
  have hEC : windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3
      < ρ ^ 4 * ε := hNE n hnE
  have hrle1 : rseq n ≤ 1 := by
    have hwsum0 : 0 ≤ ∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p := Finset.sum_nonneg (fun p _ => hw0 n p)
    linarith [hsum n]
  by_cases hr1 : rseq n = 1
  · have hsum1 := hsum n
    rw [hr1] at hsum1
    have hwsum : (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
        wseq n p) = 0 := by linarith
    have hwz : ∀ p, wseq n p = 0 := by
      intro p
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hw0 n q)).mp hwsum p
        (Finset.mem_univ p)
    have hCI : Cseq n = Iseq n := by
      funext x y z
      have h := heq n x y z
      rw [hr1] at h
      have hs0 : (∑ p : Equiv.Perm (Fin (qseq n)) × Equiv.Perm (Fin (qseq n)),
          wseq n p * matchingArray p.1 p.2 x y z) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        simp [hwz p]
      rw [hs0, zero_add, one_mul] at h
      exact h
    rw [← hCI]
    have hρle1 : ρ ≤ 1 := by linarith
    have hρ4le1 : ρ ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hρ0) hρle1
    have hmul : ρ ^ 4 * ε ≤ ε := by
      simpa using mul_le_mul_of_nonneg_right hρ4le1 (le_of_lt hε)
    exact ⟨lt_of_lt_of_le hEC hmul, lt_of_lt_of_le hTC hmul⟩
  · have hrlt : rseq n < 1 := lt_of_le_of_ne hrle1 hr1
    obtain ⟨M, hM, hMix⟩ :=
      matching_decomposition_binary (hCseq n) hIc (hw0 n) hrpos hrlt (hsum n) (heq n)
    have hCmix : Cseq n = fun x y z => rseq n * Iseq n x y z
        + (1 - rseq n) * M x y z := by
      funext x y z
      exact hMix x y z
    have hTC' : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
        < ρ ^ 4 * ε := hTC
    have hEC' : windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3
        < ρ ^ 4 * ε := hEC
    have hb := binary_decomposition_irreducible_bounds (hqodd n) (hq5 n)
      hIc hM (hCseq n) (hr0 n) hrle1 hCmix hρ0 hρn hTC' hEC'
    exact ⟨hb.2, hb.1⟩
/-- The remaining qualitative irreducible-window conflict: no sequence of
irreducible couplings has `windowL -> 3` and `windowT -> 0`. -/
def IrreducibleWindowGapStatement : Prop :=
  ∀ (qseq : ℕ → ℕ), (∀ n, Odd (qseq n)) → (∀ n, 5 ≤ qseq n) →
    ∀ Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ,
      (∀ n, IsCoupling (Cseq n)) →
      (∀ n, Irreducible (Cseq n)) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        |windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε) →
      False

theorem qualitativeIrreducibleWeightStatement_of_irreducibleWindowGap
    (hgap : IrreducibleWindowGapStatement) :
    QualitativeIrreducibleWeightStatement := by
  classical
  intro qseq hqodd hq5 Cseq hCseq wseq rseq Iseq hw0 hr0 hsum hI heq hL hT ρ hρ0
  by_contra hno
  push_neg at hno
  let next : ℕ → ℕ := fun N => Classical.choose (hno N)
  have hnext : ∀ N : ℕ, N ≤ next N ∧ ρ ≤ rseq (next N) :=
    fun N => Classical.choose_spec (hno N)
  let idx : ℕ → ℕ := fun k =>
    Nat.rec (next 0) (fun _ prev => next (prev + 1)) k
  have hidx_ge : ∀ k : ℕ, k ≤ idx k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        change k + 1 ≤ next (idx k + 1)
        exact le_trans (Nat.succ_le_succ ih) (hnext (idx k + 1)).1
  have hidx_rho : ∀ k : ℕ, ρ ≤ rseq (idx k) := by
    intro k
    cases k with
    | zero =>
        change ρ ≤ rseq (next 0)
        exact (hnext 0).2
    | succ k =>
        change ρ ≤ rseq (next (idx k + 1))
        exact (hnext (idx k + 1)).2
  let q' : ℕ → ℕ := fun k => qseq (idx k)
  let C' : (k : ℕ) → Fin (q' k) → Fin (q' k) → Fin (q' k) → ℝ :=
    fun k => Cseq (idx k)
  have hqodd' : ∀ k, Odd (q' k) := fun k => hqodd (idx k)
  have hq5' : ∀ k, 5 ≤ q' k := fun k => hq5 (idx k)
  have hC' : ∀ k, IsCoupling (C' k) := fun k => hCseq (idx k)
  let w' : (k : ℕ) →
      (Equiv.Perm (Fin (q' k)) × Equiv.Perm (Fin (q' k))) → ℝ :=
    fun k => wseq (idx k)
  let r' : ℕ → ℝ := fun k => rseq (idx k)
  let I' : (k : ℕ) → Fin (q' k) → Fin (q' k) → Fin (q' k) → ℝ :=
    fun k => Iseq (idx k)
  have hw0' : ∀ k p, 0 ≤ w' k p := fun k p => hw0 (idx k) p
  have hr0' : ∀ k, 0 ≤ r' k := fun k => hr0 (idx k)
  have hsum' : ∀ k, (∑ p : Equiv.Perm (Fin (q' k)) × Equiv.Perm (Fin (q' k)),
      w' k p) + r' k = 1 := fun k => hsum (idx k)
  have hI' : ∀ k, 0 < r' k → IsCoupling (I' k) ∧ Irreducible (I' k) :=
    fun k hk => hI (idx k) hk
  have heq' : ∀ k x y z,
      C' k x y z =
        (∑ p : Equiv.Perm (Fin (q' k)) × Equiv.Perm (Fin (q' k)),
          w' k p * matchingArray p.1 p.2 x y z) + r' k * I' k x y z :=
    fun k x y z => heq (idx k) x y z
  have hL' : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      |windowL (fourTuple (C' k) (C' k) (C' k) (C' k)) - 3| < ε := by
    intro ε hε
    rcases hL ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk => hN (idx k) (le_trans hk (hidx_ge k))⟩
  have hT' : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      |windowT (fourTuple (C' k) (C' k) (C' k) (C' k))| < ε := by
    intro ε hε
    rcases hT ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk => hN (idx k) (le_trans hk (hidx_ge k))⟩
  have hconv := irreducible_windows_tendsto_zero_of_weight_bounded q' hqodd' hq5'
    C' hC' w' r' I' hw0' hr0' hsum' hI' heq' hL' hT' hρ0
    ⟨0, fun k _ => hidx_rho k⟩
  have hIc' : ∀ k, IsCoupling (I' k) := by
    intro k
    have hpos : 0 < r' k := lt_of_lt_of_le hρ0 (hidx_rho k)
    exact (hI' k hpos).1
  have hIirred' : ∀ k, Irreducible (I' k) := by
    intro k
    have hpos : 0 < r' k := lt_of_lt_of_le hρ0 (hidx_rho k)
    exact (hI' k hpos).2
  have hTI_abs : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      |windowT (fourTuple (I' k) (I' k) (I' k) (I' k))| < ε := by
    intro ε hε
    rcases hconv ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hnn : 0 ≤ windowT (fourTuple (I' k) (I' k) (I' k) (I' k)) := by
      apply windowT_nonneg
      intro v
      fin_cases v <;> simp [fourTuple, hIc' k]
    rw [abs_of_nonneg hnn]
    exact (hN k hk).2
  have hFI_abs : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      |windowFunctional (fourTuple (I' k) (I' k) (I' k) (I' k)) - 3| < ε := by
    intro ε hε
    rcases hconv ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hFnonneg : 0 ≤ windowFunctional (fourTuple (I' k) (I' k) (I' k) (I' k)) - 3 := by
      have h3 := universal_windowFunctional_ge_three (hqodd' k) (hq5' k)
        (fourTuple (I' k) (I' k) (I' k) (I' k))
        (fun v => by fin_cases v <;> simp [fourTuple, hIc' k])
      linarith
    rw [abs_of_nonneg hFnonneg]
    exact (hN k hk).1
  have hLI_abs : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      |windowL (fourTuple (I' k) (I' k) (I' k) (I' k)) - 3| < ε :=
    windowL_tendsto_three_of_windowFunctional_windowT q' I' hFI_abs hTI_abs
  exact hgap q' hqodd' hq5' I' hIc' hIirred' hLI_abs hTI_abs

theorem windowRigidityStatement_of_irreducibleWindowGap
    (hgap : IrreducibleWindowGapStatement) : WindowRigidityStatement :=
  windowRigidityStatement_of_qualitative
    (qualitativeIrreducibleWeightStatement_of_irreducibleWindowGap hgap)
lemma irreducible_marginal_frobDefect_ge_uniform {q : ℕ}
    {C : Fin q → Fin q → Fin q → ℝ} (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hL : windowL (fourTuple C C C C) = 3 + ε) :
    1 - 76 * ε ≤ frobDefect (margXY C)
      ∧ 1 - 76 * ε ≤ frobDefect (margXZ C)
      ∧ 1 - 76 * ε ≤ frobDefect (margYZ C) := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  have hLc : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v; fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  rcases exists_pairFailureCharge_le_windowL_of_irreducible_zero L hLc hI0 with
    ⟨σ1, σ2, σ3, hcharge⟩
  let R : Fin q → Fin q → Fin q → ℝ :=
    relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) C
  let σ' : Equiv.Perm (Fin q) := σ2⁻¹ * σ3⁻¹ * σ1
  have hRc : IsCoupling R := by
    dsimp [R]
    exact isCoupling_relabel3 hC (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRi : Irreducible R := by
    dsimp [R]
    exact irreducible_relabel3 hI (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRC : charge R σ' ≤ 3 + ε := by
    dsimp [R, σ']
    rw [charge_relabel_eq_pairFailureCharge C σ1 σ2 σ3]
    simpa [L, fourTuple, hL] using hcharge
  rcases near_identityMixture_of_charge_le_uniform hRc hRi σ' hε0 hεsmall hRC with
    ⟨a, lam, hlam0, hsum, hla, hl1⟩
  have hXY := abs_frobDefect_margXY_identityMixture_le hRc hlam0 hsum hla hl1
  have hXZ := abs_frobDefect_margXZ_identityMixture_le hRc hlam0 hsum hla hl1
  have hYZ := abs_frobDefect_margYZ_identityMixture_le hRc hlam0 hsum hla hl1
  have mXY := one_le_frobDefect_margXY_identityMixture hlam0 hsum hla
  have mXZ := one_le_frobDefect_margXZ_identityMixture hlam0 hsum hla
  have mYZ := one_le_frobDefect_margYZ_identityMixture hlam0 hsum hla
  have hlowR_xy : 1 - 76 * ε ≤ frobDefect (margXY R) := by
    have := (abs_le.mp hXY).1
    linarith
  have hlowR_xz : 1 - 76 * ε ≤ frobDefect (margXZ R) := by
    have := (abs_le.mp hXZ).1
    linarith
  have hlowR_yz : 1 - 76 * ε ≤ frobDefect (margYZ R) := by
    have := (abs_le.mp hYZ).1
    linarith
  have hrel := frobDefect_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  dsimp [R] at hlowR_xy hlowR_xz hlowR_yz
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrel.1]; exact hlowR_xy
  · rw [← hrel.2.1]; exact hlowR_xz
  · rw [← hrel.2.2]; exact hlowR_yz

lemma irreducible_cycle_defects_ge_uniform {q : ℕ}
    {C : Fin q → Fin q → Fin q → ℝ} (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hLwin : windowL (fourTuple C C C C) = 3 + ε) :
    1 - 76 * ε ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3
      ∧ 1 - 76 * ε ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 3 2
      ∧ 1 - 76 * ε ≤ (q : ℝ) - quadOriented (fourTuple C C C C) 0 2 1 3 := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v; fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  have hlow := irreducible_marginal_frobDefect_ge_uniform hC hI hε0 hεsmall hLwin
  have hxy : 1 - 76 * ε ≤ frobDefect (margXY C) := hlow.1
  have hxz : 1 - 76 * ε ≤ frobDefect (margXZ C) := hlow.2.1
  have hyz : 1 - 76 * ε ≤ frobDefect (margYZ C) := hlow.2.2
  have hxyt : 1 - 76 * ε
      ≤ frobDefect (fun a b => margXY C b a) := by
    rw [frobDefect_transpose]
    exact hxy
  have hxzt : 1 - 76 * ε
      ≤ frobDefect (fun a b => margXZ C b a) := by
    rw [frobDefect_transpose]
    exact hxz
  have hyzt : 1 - 76 * ε
      ≤ frobDefect (fun a b => margYZ C b a) := by
    rw [frobDefect_transpose]
    exact hyz
  have hA0c : IsCoupling2 (marginAt L 0 3 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hA1c : IsCoupling2 (marginAt L 1 0 2) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 (marginAt L 2 1 3) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 (marginAt L 3 2 0) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  have hA0d : 1 - 76 * ε
      ≤ frobDefect (marginAt L 0 3 1) := by
    rw [show marginAt L 0 3 1 = fun a b => margXZ C b a by
      simpa [L, fourTuple] using marginAt_zero_three_one L]
    exact hxzt
  have hA1d : 1 - 76 * ε
      ≤ frobDefect (marginAt L 1 0 2) := by
    rw [show marginAt L 1 0 2 = margXY C by
      simpa [L, fourTuple] using marginAt_one_zero_two L]
    exact hxy
  have hAd := (trace4_defect_ge_half_all_pairs hA0c hA1c hA2c hA3c).1
  have hAg : 1 - 76 * ε
      ≤ (q : ℝ) - quadOriented L 0 1 2 3 := by
    dsimp [quadOriented]
    linarith
  have hB0c : IsCoupling2 (marginAt L 0 2 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
  have hB1c : IsCoupling2 (marginAt L 1 0 3) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
  have hB3c : IsCoupling2 (marginAt L 3 1 2) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
  have hB2c : IsCoupling2 (marginAt L 2 3 0) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
  have hB0d : 1 - 76 * ε
      ≤ frobDefect (marginAt L 0 2 1) := by
    rw [show marginAt L 0 2 1 = fun a b => margXY C b a by
      simpa [L, fourTuple] using marginAt_zero_two_one L]
    exact hxyt
  have hB1d : 1 - 76 * ε
      ≤ frobDefect (marginAt L 1 0 3) := by
    rw [show marginAt L 1 0 3 = margXZ C by
      simpa [L, fourTuple] using marginAt_one_zero_three L]
    exact hxz
  have hBd := (trace4_defect_ge_half_all_pairs hB0c hB1c hB3c hB2c).1
  have hBg : 1 - 76 * ε
      ≤ (q : ℝ) - quadOriented L 0 1 3 2 := by
    dsimp [quadOriented]
    linarith
  have hC0c : IsCoupling2 (marginAt L 0 3 2) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 2)
      (by decide) (by decide) (by decide)
  have hC2c : IsCoupling2 (marginAt L 2 0 1) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 0) (succ := 1)
      (by decide) (by decide) (by decide)
  have hC1c : IsCoupling2 (marginAt L 1 2 3) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 2) (succ := 3)
      (by decide) (by decide) (by decide)
  have hC3c : IsCoupling2 (marginAt L 3 1 0) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 0)
      (by decide) (by decide) (by decide)
  have hC0d : 1 - 76 * ε
      ≤ frobDefect (marginAt L 0 3 2) := by
    rw [show marginAt L 0 3 2 = fun a b => margYZ C b a by
      simpa [L, fourTuple] using marginAt_zero_three_two L]
    exact hyzt
  have hC2d : 1 - 76 * ε
      ≤ frobDefect (marginAt L 2 0 1) := by
    rw [show marginAt L 2 0 1 = margXY C by
      simpa [L, fourTuple] using marginAt_two_zero_one L]
    exact hxy
  have hCd := (trace4_defect_ge_half_all_pairs hC0c hC2c hC1c hC3c).1
  have hCg : 1 - 76 * ε
      ≤ (q : ℝ) - quadOriented L 0 2 1 3 := by
    dsimp [quadOriented]
    linarith
  dsimp only [L] at hAg hBg hCg ⊢
  exact ⟨hAg, hBg, hCg⟩


lemma irreducible_cycle_defects_le_uniform {q : ℕ}
    {C : Fin q → Fin q → Fin q → ℝ} (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hLwin : windowL (fourTuple C C C C) = 3 + ε) :
    (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3 ≤ 1 + 153 * ε
      ∧ (q : ℝ) - quadOriented (fourTuple C C C C) 0 1 3 2 ≤ 1 + 153 * ε
      ∧ (q : ℝ) - quadOriented (fourTuple C C C C) 0 2 1 3 ≤ 1 + 153 * ε := by
  have hlow := irreducible_cycle_defects_ge_uniform hC hI hε0 hεsmall hLwin
  have hsum : windowL (fourTuple C C C C)
      = ((q : ℝ) - quadOriented (fourTuple C C C C) 0 1 2 3)
        + ((q : ℝ) - quadOriented (fourTuple C C C C) 0 1 3 2)
        + ((q : ℝ) - quadOriented (fourTuple C C C C) 0 2 1 3) := rfl
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hlow.1, hlow.2.1, hlow.2.2, hLwin, hsum]
lemma irreducible_marginal_frobDefect_le_uniform {q : ℕ}
    {C : Fin q → Fin q → Fin q → ℝ} (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hLwin : windowL (fourTuple C C C C) = 3 + ε) :
    frobDefect (margXY C) ≤ 1 + 382 * ε := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  have hL : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v; fin_cases v <;> simp [L, fourTuple, hC]
  have hlow := irreducible_marginal_frobDefect_ge_uniform hC hI hε0 hεsmall hLwin
  have hxy : 1 - 76 * ε ≤ frobDefect (margXY C) := hlow.1
  have hxz : 1 - 76 * ε ≤ frobDefect (margXZ C) := hlow.2.1
  have hyz : 1 - 76 * ε ≤ frobDefect (margYZ C) := hlow.2.2
  have hxzt : 1 - 76 * ε ≤ frobDefect (fun a b => margXZ C b a) := by
    rw [frobDefect_transpose]; exact hxz
  have hle := irreducible_cycle_defects_le_uniform hC hI hε0 hεsmall hLwin
  have hA0c : IsCoupling2 (marginAt L 0 3 1) :=
    marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hA1c : IsCoupling2 (marginAt L 1 0 2) :=
    marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 (marginAt L 2 1 3) :=
    marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 (marginAt L 3 2 0) :=
    marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  have hA0d : 1 - 76 * ε ≤ frobDefect (marginAt L 0 3 1) := by
    rw [show marginAt L 0 3 1 = fun a b => margXZ C b a by
      simpa [L, fourTuple] using marginAt_zero_three_one L]
    exact hxzt
  have hA1d : 1 - 76 * ε ≤ frobDefect (marginAt L 1 0 2) := by
    rw [show marginAt L 1 0 2 = margXY C by
      simpa [L, fourTuple] using marginAt_one_zero_two L]
    exact hxy
  have hA2d : 1 - 76 * ε ≤ frobDefect (marginAt L 2 1 3) := by
    rw [show marginAt L 2 1 3 = margYZ C by
      simpa [L, fourTuple] using marginAt_two_one_three L]
    exact hyz
  have hA3d : 1 - 76 * ε ≤ frobDefect (marginAt L 3 2 0) := by
    rw [show marginAt L 3 2 0 = fun a b => margXZ C b a by
      simpa [L, fourTuple] using marginAt_three_two_zero L]
    exact hxzt
  have hAall := trace4_defect_ge_half_all_pairs hA0c hA1c hA2c hA3c
  have hA01 := hAall.1
  have hleA : (q : ℝ) - trace4 (marginAt L 0 3 1) (marginAt L 1 0 2)
        (marginAt L 2 1 3) (marginAt L 3 2 0) ≤ 1 + 153 * ε := by
    simpa [quadOriented, L] using hle.1
  have e1 : frobDefect (marginAt L 1 0 2) = frobDefect (margXY C) := by
    rw [show marginAt L 1 0 2 = margXY C by
      simpa [L, fourTuple] using marginAt_one_zero_two L]
  nlinarith [hA01, hA1d, hA0d, hleA, e1]
lemma irreducible_nearMixture_concentrated {q : ℕ}
    {C : Fin q → Fin q → Fin q → ℝ} (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hLwin : windowL (fourTuple C C C C) = 3 + ε) :
    ∃ a : Fin q, ∃ lam : Fin q → ℝ, ∃ i : Fin q,
      (∀ j : Fin q, 0 ≤ lam j) ∧ (∑ j : Fin q, lam j) = 1 ∧ lam a = 0
        ∧ 1 - 611 * ε ≤ lam i := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  have hLc : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v; fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  rcases exists_pairFailureCharge_le_windowL_of_irreducible_zero L hLc hI0 with
    ⟨σ1, σ2, σ3, hcharge⟩
  let R : Fin q → Fin q → Fin q → ℝ :=
    relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) C
  let σ' : Equiv.Perm (Fin q) := σ2⁻¹ * σ3⁻¹ * σ1
  have hRc : IsCoupling R := by
    dsimp [R]
    exact isCoupling_relabel3 hC (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRi : Irreducible R := by
    dsimp [R]
    exact irreducible_relabel3 hI (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRC : charge R σ' ≤ 3 + ε := by
    dsimp [R, σ']
    rw [charge_relabel_eq_pairFailureCharge C σ1 σ2 σ3]
    simpa [L, fourTuple, hLwin] using hcharge
  rcases near_identityMixture_of_charge_le_uniform hRc hRi σ' hε0 hεsmall hRC with
    ⟨a, lam, hlam0, hsum, hla, hl1⟩
  have hdR := abs_frobDefect_margXY_identityMixture_le hRc hlam0 hsum hla hl1
  have hdC := irreducible_marginal_frobDefect_le_uniform hC hI hε0 hεsmall hLwin
  have hrel := frobDefect_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hdRle : frobDefect (margXY R) ≤ 1 + 382 * ε := by
    dsimp [R]
    rw [hrel.1]
    exact hdC
  have hdm_upper : frobDefect (margXY (identityMixture a lam)) ≤ 1 + 458 * ε := by
    have := (abs_le.mp hdR).1
    linarith
  have hform := frobDefect_margXY_identityMixture hla hsum
  have hS : 1 - 611 * ε ≤ ∑ j : Fin q, lam j ^ 2 := by
    rw [hform] at hdm_upper
    nlinarith
  rcases exists_le_sum_sq_of_nonneg_sum hlam0 hsum with ⟨i, hi⟩
  exact ⟨a, lam, i, hlam0, hsum, hla, by linarith⟩
lemma trace3_comp_perm {q : ℕ} (α β γ : Equiv.Perm (Fin q))
    (U V W : Fin q → Fin q → ℝ) :
    trace3 (fun x y => U (α x) (β y))
      (fun y z => V (β y) (γ z))
      (fun z x => W (γ z) (α x)) = trace3 U V W := by
  unfold trace3
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
        U (α a) (β b) * V (β b) (γ c) * W (γ c) (α a))
        = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
            U a (β b) * V (β b) (γ c) * W (γ c) a := by
          exact Equiv.sum_comp α (fun a : Fin q => ∑ b : Fin q, ∑ c : Fin q,
            U a (β b) * V (β b) (γ c) * W (γ c) a)
    _ = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
            U a b * V b (γ c) * W (γ c) a := by
          apply Finset.sum_congr rfl; intro a _
          exact Equiv.sum_comp β (fun b : Fin q => ∑ c : Fin q,
            U a b * V b (γ c) * W (γ c) a)
    _ = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
            U a b * V b c * W c a := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          exact Equiv.sum_comp γ (fun c : Fin q =>
            U a b * V b c * W c a)



lemma common_irreducible_P3_preserves_set_uniform
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hLwin : windowL (fourTuple C C C C) = 3 + ε)
    (hai : a ≠ i)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hno : 4 * E + 153 * ε < (1 / 2 : ℝ)) :
    ∀ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)) := by
  classical
  by_contra h
  push_neg at h
  have hlow := cycleA_defect_ge_three_halves_sub hC hai hXY hXZ hYZ h
  have hup := (irreducible_cycle_defects_le_uniform hC hI hε0 hεsmall hLwin).1
  have hLsub : windowL (fourTuple C C C C) - 3 = ε := by linarith [hLwin]
  have hcoef153 : (153 : ℝ) ≤ 1 + 2000 * ((q : ℝ) + 1) ^ 4 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hp : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := one_le_pow₀ hq1
    nlinarith
  have hno2 : 4 * E + 153 * ε < (1 / 2 : ℝ) := by nlinarith [hno, hcoef153, hε0]
  linarith

lemma common_irreducible_P3_stabilizer_uniform
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hLwin : windowL (fourTuple C C C C) = 3 + ε)
    (hai : a ≠ i)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hno : 4 * E + 153 * ε < (1 / 2 : ℝ)) :
    (∀ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)))
    ∧ (∀ x, x ∉ ({a, i} : Finset (Fin q)) → (σ3 * σ2) x = x) := by
  classical
  have hS := common_irreducible_P3_preserves_set_uniform hC hI hε0 hεsmall hLwin hai
    hXY hXZ hYZ hno
  refine ⟨hS, ?_⟩
  intro x hxnot
  by_contra hmove
  have hlow := cycleA_defect_ge_two_sub hC hai hXY hXZ hYZ hS ⟨x, hxnot, hmove⟩
  have hup := (irreducible_cycle_defects_le_uniform hC hI hε0 hεsmall hLwin).1
  have hLsub : windowL (fourTuple C C C C) - 3 = ε := by linarith [hLwin]
  have hcoef153 : (153 : ℝ) ≤ 1 + 2000 * ((q : ℝ) + 1) ^ 4 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hp : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := one_le_pow₀ hq1
    nlinarith
  have hno2 : 4 * E + 153 * ε < (1 / 2 : ℝ) := by nlinarith [hno, hcoef153, hε0]
  nlinarith

lemma common_irreducible_sigma2_preserves_set_uniform
    {C : Fin q → Fin q → Fin q → ℝ} {a i : Fin q}
    {σ2 σ3 : Equiv.Perm (Fin q)} {E : ℝ}
    (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hLwin : windowL (fourTuple C C C C) = 3 + ε)
    (hai : a ≠ i)
    (hP3S : ∀ x ∈ ({a, i} : Finset (Fin q)),
      (σ3 * σ2) x ∈ ({a, i} : Finset (Fin q)))
    (hP3fix : ∀ x, x ∉ ({a, i} : Finset (Fin q)) → (σ3 * σ2) x = x)
    (hXY : matrixL1 (margXY C)
      (fun x y => halfBlockMatrix a i x (σ2.symm y)) ≤ E)
    (hXZ : matrixL1 (margXZ C)
      (fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)) ≤ E)
    (hYZ : matrixL1 (margYZ C)
      (fun y z => halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)) ≤ E)
    (hno : 4 * E + 153 * ε < (1 / 2 : ℝ)) :
    ∀ x ∈ ({a, i} : Finset (Fin q)), σ2 x ∈ ({a, i} : Finset (Fin q)) := by
  classical
  by_contra hnot2
  push_neg at hnot2
  have hnotpi : ∃ x ∈ ({a, i} : Finset (Fin q)),
      σ2.symm x ∉ ({a, i} : Finset (Fin q)) := by
    by_contra h
    push_neg at h
    have h2 := perm_symm_maps_pair_of_maps_pair
      (a := a) (i := i) (P := σ2.symm) h
    rcases hnot2 with ⟨x, hx, hpx⟩
    exact hpx (by simpa using h2 x hx)
  have htrace := matrixTrace_sq_permMatrix_halfBlockMatrix_le_of_not_maps
    (a := a) (i := i) hai σ2.symm hnotpi
  have hlow := cycleB_defect_ge_seven_quarters_sub hC hai hP3S hP3fix
    hXY hXZ hYZ htrace
  have hup := (irreducible_cycle_defects_le_uniform hC hI hε0 hεsmall hLwin).2.1
  have hLsub : windowL (fourTuple C C C C) - 3 = ε := by linarith [hLwin]
  have hcoef153 : (153 : ℝ) ≤ 1 + 2000 * ((q : ℝ) + 1) ^ 4 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    have hp : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := one_le_pow₀ hq1
    nlinarith
  have hno2 : 4 * E + 153 * ε < (1 / 2 : ℝ) := by nlinarith [hno, hcoef153, hε0]
  linarith

lemma irreducible_window_conflict {q : ℕ}
    {C : Fin q → Fin q → Fin q → ℝ} (hC : IsCoupling C) (hI : Irreducible C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεsmall : ε ≤ 1 / 20000)
    (hLwin : windowL (fourTuple C C C C) = 3 + ε)
    (hTsmall : windowT (fourTuple C C C C) < (1 / 2 : ℝ)) : False := by
  classical
  let L : Fin 4 → Fin q → Fin q → Fin q → ℝ := fourTuple C C C C
  have hLc : ∀ v : Fin 4, IsCoupling (L v) := by
    intro v; fin_cases v <;> simp [L, fourTuple, hC]
  have hI0 : Irreducible (L 0) := by simpa [L, fourTuple] using hI
  rcases exists_pairFailureCharge_le_windowL_of_irreducible_zero L hLc hI0 with
    ⟨σ1, σ2, σ3, hcharge⟩
  let R : Fin q → Fin q → Fin q → ℝ :=
    relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) C
  let σ' : Equiv.Perm (Fin q) := σ2⁻¹ * σ3⁻¹ * σ1
  have hRc : IsCoupling R := by
    dsimp [R]
    exact isCoupling_relabel3 hC (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRi : Irreducible R := by
    dsimp [R]
    exact irreducible_relabel3 hI (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRC : charge R σ' ≤ 3 + ε := by
    dsimp [R, σ']
    rw [charge_relabel_eq_pairFailureCharge C σ1 σ2 σ3]
    simpa [L, fourTuple, hLwin] using hcharge
  have hε100 : ε ≤ 1 / 100 := by linarith
  rcases near_identityMixture_of_charge_le_uniform hRc hRi σ' hε0 hε100 hRC with
    ⟨a, lam, hlam0, hsum, hla, hl1⟩
  have hdR := abs_frobDefect_margXY_identityMixture_le hRc hlam0 hsum hla hl1
  have hdC := irreducible_marginal_frobDefect_le_uniform hC hI hε0 hε100 hLwin
  have hrel := frobDefect_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hdRle : frobDefect (margXY R) ≤ 1 + 382 * ε := by
    dsimp [R]; rw [hrel.1]; exact hdC
  have hdm_upper : frobDefect (margXY (identityMixture a lam)) ≤ 1 + 458 * ε := by
    have := (abs_le.mp hdR).1
    linarith
  have hform := frobDefect_margXY_identityMixture hla hsum
  have hS : 1 - 611 * ε ≤ ∑ j : Fin q, lam j ^ 2 := by
    rw [hform] at hdm_upper
    nlinarith
  rcases exists_le_sum_sq_of_nonneg_sum hlam0 hsum with ⟨i, hi⟩
  have hli : 1 - 611 * ε ≤ lam i := by linarith
  have hai : a ≠ i := by
    intro h
    rw [h] at hla
    linarith
  let H : Fin q → Fin q → ℝ := fun x y => halfBlockMatrix a i x (σ2.symm y)
  let HXZ : Fin q → Fin q → ℝ := fun x z => halfBlockMatrix a i x ((σ3 * σ2).symm z)
  have hXYR : matrixL1 (margXY R) (halfBlockMatrix a i) ≤ 38 * ε + 3 * (1 - lam i) := by
    have h1 := matrixL1_margXY_le_l1Dist R (identityMixture a lam)
    have h2 := matrixL1_identityMarginal_oneHot_le_three (Ne.symm hai) hla hlam0 hsum
    have hm : margXY (identityMixture a lam) = identityMarginal a lam := by
      funext x y; exact margXY_identityMixture hla hsum x y
    have hmb : halfBlockMatrix a i = identityMarginal a (oneHot i) := rfl
    calc
      matrixL1 (margXY R) (halfBlockMatrix a i)
          = matrixL1 (margXY R) (identityMarginal a (oneHot i)) := by rw [hmb]
      _ ≤ matrixL1 (margXY R) (margXY (identityMixture a lam))
            + matrixL1 (margXY (identityMixture a lam))
                (identityMarginal a (oneHot i)) := matrixL1_triangle _ _ _
      _ ≤ l1Dist R (identityMixture a lam) + 3 * (1 - lam i) := by
            simpa [hm] using add_le_add h1 h2
      _ ≤ 38 * ε + 3 * (1 - lam i) := by linarith [hl1]
  have hXZR : matrixL1 (margXZ R) (halfBlockMatrix a i) ≤ 38 * ε + 3 * (1 - lam i) := by
    have h1 := matrixL1_margXZ_le_l1Dist R (identityMixture a lam)
    have h2 := matrixL1_identityMarginal_oneHot_le_three (Ne.symm hai) hla hlam0 hsum
    have hm : margXZ (identityMixture a lam) = identityMarginal a lam := by
      funext x y; exact margXZ_identityMixture hla hsum x y
    have hmb : halfBlockMatrix a i = identityMarginal a (oneHot i) := rfl
    calc
      matrixL1 (margXZ R) (halfBlockMatrix a i)
          = matrixL1 (margXZ R) (identityMarginal a (oneHot i)) := by rw [hmb]
      _ ≤ matrixL1 (margXZ R) (margXZ (identityMixture a lam))
            + matrixL1 (margXZ (identityMixture a lam))
                (identityMarginal a (oneHot i)) := matrixL1_triangle _ _ _
      _ ≤ l1Dist R (identityMixture a lam) + 3 * (1 - lam i) := by
            simpa [hm] using add_le_add h1 h2
      _ ≤ 38 * ε + 3 * (1 - lam i) := by linarith [hl1]
  have hYZR : matrixL1 (margYZ R) (halfBlockMatrix a i) ≤ 38 * ε + 3 * (1 - lam i) := by
    have h1 := matrixL1_margYZ_le_l1Dist R (identityMixture a lam)
    have h2 := matrixL1_identityMarginal_oneHot_le_three (Ne.symm hai) hla hlam0 hsum
    have hm : margYZ (identityMixture a lam) = identityMarginal a lam := by
      funext x y; exact margYZ_identityMixture hla hsum x y
    have hmb : halfBlockMatrix a i = identityMarginal a (oneHot i) := rfl
    calc
      matrixL1 (margYZ R) (halfBlockMatrix a i)
          = matrixL1 (margYZ R) (identityMarginal a (oneHot i)) := by rw [hmb]
      _ ≤ matrixL1 (margYZ R) (margYZ (identityMixture a lam))
            + matrixL1 (margYZ (identityMixture a lam))
                (identityMarginal a (oneHot i)) := matrixL1_triangle _ _ _
      _ ≤ l1Dist R (identityMixture a lam) + 3 * (1 - lam i) := by
            simpa [hm] using add_le_add h1 h2
      _ ≤ 38 * ε + 3 * (1 - lam i) := by linarith [hl1]
  have hE : 38 * ε + 3 * (1 - lam i) ≤ 2000 * ε := by linarith
  have hXYR' : matrixL1 (margXY R) (halfBlockMatrix a i) ≤ 2000 * ε := hXYR.trans hE
  have hXZR' : matrixL1 (margXZ R) (halfBlockMatrix a i) ≤ 2000 * ε := hXZR.trans hE
  have hYZR' : matrixL1 (margYZ R) (halfBlockMatrix a i) ≤ 2000 * ε := hYZR.trans hE
  have hmXY := margXY_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hmXZ := margXZ_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hmYZ := margYZ_relabel3 C (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hXYC : matrixL1 (margXY C) H ≤ 2000 * ε := by
    have hcomp := matrixL1_comp_equiv (margXY C) H (Equiv.refl (Fin q)) σ2
    have hleft : matrixL1 (fun x y => margXY C x (σ2 y))
        (fun x y => H x (σ2 y)) ≤ 2000 * ε := by
      simpa [H, hmXY, R] using hXYR'
    rwa [← hcomp]
  let HYZ : Fin q → Fin q → ℝ := fun y z =>
    halfBlockMatrix a i (σ2.symm y) ((σ3 * σ2).symm z)
  have hXZC : matrixL1 (margXZ C) HXZ ≤ 2000 * ε := by
    have hcomp := matrixL1_comp_equiv (margXZ C) HXZ (Equiv.refl (Fin q)) (σ3 * σ2)
    have hfun : (fun x z => HXZ x ((σ3 * σ2) z)) = halfBlockMatrix a i := by
      funext x z
      have hz : (σ3 * σ2).symm ((σ3 * σ2) z) = z :=
        Equiv.symm_apply_apply (σ3 * σ2) z
      change halfBlockMatrix a i x ((σ3 * σ2).symm ((σ3 * σ2) z)) = halfBlockMatrix a i x z
      rw [hz]
    have hleft : matrixL1 (fun x z => margXZ C x ((σ3 * σ2) z))
        (fun x z => HXZ x ((σ3 * σ2) z)) ≤ 2000 * ε := by
      rw [hfun]; simpa [hmXZ, R] using hXZR'
    rwa [← hcomp]
  have hYZC : matrixL1 (margYZ C) HYZ ≤ 2000 * ε := by
    have hcomp := matrixL1_comp_equiv (margYZ C) HYZ σ2 (σ3 * σ2)
    have hfun : (fun y z => HYZ (σ2 y) ((σ3 * σ2) z)) = halfBlockMatrix a i := by
      funext y z
      have hz : (σ3 * σ2).symm ((σ3 * σ2) z) = z :=
        Equiv.symm_apply_apply (σ3 * σ2) z
      dsimp [HYZ]
      have hy : σ2.symm (σ2 y) = y := Equiv.symm_apply_apply σ2 y
      rw [hy]
      change halfBlockMatrix a i y ((σ3 * σ2).symm ((σ3 * σ2) z)) = halfBlockMatrix a i y z
      rw [hz]
    have hleft : matrixL1 (fun y z => margYZ C (σ2 y) ((σ3 * σ2) z))
        (fun y z => HYZ (σ2 y) ((σ3 * σ2) z)) ≤ 2000 * ε := by
      rw [hfun]; simpa [hmYZ, R] using hYZR'
    rwa [← hcomp]
  have hno : 4 * (2000 * ε) + 153 * ε < (1 / 2 : ℝ) := by
    nlinarith [hεsmall, hε0]
  have hP3 := common_irreducible_P3_stabilizer_uniform hC hI hε0 hε100 hLwin
    hai hXYC hXZC hYZC hno
  have hσ2S := common_irreducible_sigma2_preserves_set_uniform hC hI hε0 hε100 hLwin
    hai hP3.1 hP3.2 hXYC hXZC hYZC hno
  have hTbound : windowT (fourTuple C C C C) < (1 : ℝ) - 3 * (2000 * ε) := by
    nlinarith [hTsmall, hε0, hεsmall]
  exact tri012_windowT_conflict hC hai hσ2S hXYC hTbound
theorem irreducibleWindowGapStatement_holds : IrreducibleWindowGapStatement := by
  classical
  intro qseq hqodd hq5 Cseq hCseq hIseq hL hT
  have hLpos : 0 < (1 / 20000 : ℝ) := by norm_num
  have hTpos : 0 < (1 / 2 : ℝ) := by norm_num
  rcases hL (1 / 20000) hLpos with ⟨NL, hNL⟩
  rcases hT (1 / 2) hTpos with ⟨NT, hNT⟩
  let n := max NL NT
  have hnL : NL ≤ n := le_max_left _ _
  have hnT : NT ≤ n := le_max_right _ _
  have hcouple : ∀ v : Fin 4, IsCoupling (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n) v) := by
    intro v; fin_cases v <;> simpa [fourTuple] using hCseq n
  have hI0 : Irreducible (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n) 0) := by
    simpa [fourTuple] using hIseq n
  have hLge : (3 : ℝ) ≤ windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) :=
    windowL_ge_three_of_irreducible_zero _ hcouple hI0
  have hLdiff : |windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < 1 / 20000 := hNL n hnL
  have hε0 : 0 ≤ windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3 := by linarith
  have hεsmall : windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3 ≤ 1 / 20000 := by
    have := (abs_lt.mp hLdiff).2
    linarith
  have hLwin : windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))
      = 3 + (windowL (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3) := by ring
  have hTsmall : windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) < (1 / 2 : ℝ) :=
    (abs_lt.mp (hNT n hnT)).2
  exact irreducible_window_conflict (hCseq n) (hIseq n) hε0 hεsmall hLwin hTsmall
theorem windowRigidityStatement_holds : WindowRigidityStatement :=
  windowRigidityStatement_of_irreducibleWindowGap irreducibleWindowGapStatement_holds
theorem windowRigidity_of_windowFunctional_unconditional
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqbound : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ)
    (hCseq : ∀ n, IsCoupling (Cseq n))
    (hF : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple (Cseq n) (Cseq n) (Cseq n) (Cseq n))| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧ l1Dist (Cseq n) (paperMatchingArray p r) < ε :=
  windowRigidity_of_windowFunctional windowRigidityStatement_holds
    qseq hqodd hqbound Cseq hCseq hF hT
end UniformTuran
