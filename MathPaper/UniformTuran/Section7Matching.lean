import MathPaper.UniformTuran.Section7Local

/-!
# Matching arrays

A matching array is supported on `(x, p x, r x)` for two permutations
`p,r`.  We record its coupling property and its evident supported matching.
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

noncomputable def matchingArray (p r : Equiv.Perm (Fin q)) :
    Fin q → Fin q → Fin q → ℝ :=
  fun x y z => if y = p x ∧ z = r x then 1 else 0

lemma matchingArray_apply (p r : Equiv.Perm (Fin q)) (x y z : Fin q) :
    matchingArray p r x y z = if y = p x ∧ z = r x then 1 else 0 := rfl

lemma matchingArray_hasMatching (p r : Equiv.Perm (Fin q)) :
    HasMatching (matchingArray p r) := by
  refine ⟨p, r, p.bijective, r.bijective, ?_⟩
  intro x
  simp [matchingArray]

lemma matchingArray_isCoupling (p r : Equiv.Perm (Fin q)) :
    IsCoupling (matchingArray p r) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    unfold matchingArray
    split_ifs <;> norm_num
  · intro x
    unfold matchingArray
    have h : ∀ y : Fin q,
        (∑ z : Fin q, (if y = p x ∧ z = r x then (1 : ℝ) else 0))
          = if y = p x then 1 else 0 := by
      intro y
      by_cases hy : y = p x
      · simp [hy]
      · simp [hy]
    simp_rw [h]
    simp
  · intro y
    unfold matchingArray
    have h : ∀ x : Fin q,
        (∑ z : Fin q, (if y = p x ∧ z = r x then (1 : ℝ) else 0))
          = if p x = y then 1 else 0 := by
      intro x
      by_cases hx : p x = y
      · rw [← hx]
        simp
      · have hyx : y ≠ p x := fun hh => hx hh.symm
        simp [hx, hyx]
    simp_rw [h]
    rw [Finset.sum_eq_single (p.symm y)]
    · simp
    · intro x _ hx
      have hne : p x ≠ y := by
        intro hpx
        apply hx
        apply p.injective
        simpa using hpx
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim

  · intro z
    unfold matchingArray
    have h : ∀ x : Fin q,
        (∑ y : Fin q, (if y = p x ∧ z = r x then (1 : ℝ) else 0))
          = if r x = z then 1 else 0 := by
      intro x
      by_cases hx : r x = z
      · rw [← hx]
        simp
      · have hzx : z ≠ r x := fun hh => hx hh.symm
        simp [hx, hzx]
    simp_rw [h]
    rw [Finset.sum_eq_single (r.symm z)]
    · simp
    · intro x _ hx
      have hne : r x ≠ z := by
        intro hrx
        apply hx
        apply r.injective
        simpa using hrx
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- Nonnegative array whose three families of one-dimensional marginals are all `c`. -/
def IsEqualMarginal (L : Fin q → Fin q → Fin q → ℝ) (c : ℝ) : Prop :=
  (∀ x y z, 0 ≤ L x y z)
    ∧ (∀ x, (∑ y : Fin q, ∑ z : Fin q, L x y z) = c)
    ∧ (∀ y, (∑ x : Fin q, ∑ z : Fin q, L x y z) = c)
    ∧ (∀ z, (∑ x : Fin q, ∑ y : Fin q, L x y z) = c)

lemma isCoupling_iff_isEqualMarginal_one {L : Fin q → Fin q → Fin q → ℝ} :
    IsCoupling L ↔ IsEqualMarginal L 1 := Iff.rfl

noncomputable def supportTri (L : Fin q → Fin q → Fin q → ℝ) :
    Finset (Fin q × Fin q × Fin q) :=
  (Finset.univ : Finset (Fin q × Fin q × Fin q)).filter
    (fun p => L p.1 p.2.1 p.2.2 ≠ 0)

noncomputable def supportCard (L : Fin q → Fin q → Fin q → ℝ) : ℕ :=
  (supportTri L).card

lemma sum_mul_matchingArray_row (p r : Equiv.Perm (Fin q)) (x : Fin q) (t : ℝ) :
    (∑ y : Fin q, ∑ z : Fin q, t * matchingArray p r x y z) = t := by
  have h := (matchingArray_isCoupling p r).2.1 x
  calc
    (∑ y : Fin q, ∑ z : Fin q, t * matchingArray p r x y z)
        = t * (∑ y : Fin q, ∑ z : Fin q, matchingArray p r x y z) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
    _ = t := by rw [h, mul_one]

lemma sum_mul_matchingArray_col (p r : Equiv.Perm (Fin q)) (y : Fin q) (t : ℝ) :
    (∑ x : Fin q, ∑ z : Fin q, t * matchingArray p r x y z) = t := by
  have h := (matchingArray_isCoupling p r).2.2.1 y
  calc
    (∑ x : Fin q, ∑ z : Fin q, t * matchingArray p r x y z)
        = t * (∑ x : Fin q, ∑ z : Fin q, matchingArray p r x y z) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ = t := by rw [h, mul_one]

lemma sum_mul_matchingArray_depth (p r : Equiv.Perm (Fin q)) (z : Fin q) (t : ℝ) :
    (∑ x : Fin q, ∑ y : Fin q, t * matchingArray p r x y z) = t := by
  have h := (matchingArray_isCoupling p r).2.2.2 z
  calc
    (∑ x : Fin q, ∑ y : Fin q, t * matchingArray p r x y z)
        = t * (∑ x : Fin q, ∑ y : Fin q, matchingArray p r x y z) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ = t := by rw [h, mul_one]
lemma exists_matching_step_of_equalMarginal {L : Fin q → Fin q → Fin q → ℝ}
    {c : ℝ} (hq : 0 < q) (hL : IsEqualMarginal L c) (hc : 0 < c)
    (hM : HasMatching L) :
    ∃ p r : Equiv.Perm (Fin q), ∃ t : ℝ,
      0 < t ∧ t ≤ c ∧
      IsEqualMarginal (fun x y z => L x y z - t * matchingArray p r x y z) (c - t)
      ∧ supportCard (fun x y z => L x y z - t * matchingArray p r x y z)
          < supportCard L := by
  classical
  rcases hM with ⟨f, g, hf, hg, hpos⟩
  let p : Equiv.Perm (Fin q) := Equiv.ofBijective f hf
  let r : Equiv.Perm (Fin q) := Equiv.ofBijective g hg
  have hp : ∀ x : Fin q, p x = f x := fun x => rfl
  have hr : ∀ x : Fin q, r x = g x := fun x => rfl
  have hpos' : ∀ x : Fin q, 0 < L x (p x) (r x) := by
    intro x
    simpa [hp, hr] using hpos x
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := Finset.univ_nonempty
  rcases Finset.exists_min_image (Finset.univ : Finset (Fin q))
      (fun x => L x (p x) (r x)) hne with ⟨x0, hx0mem, hmin⟩
  let t : ℝ := L x0 (p x0) (r x0)
  let R : Fin q → Fin q → Fin q → ℝ :=
    fun x y z => L x y z - t * matchingArray p r x y z
  have htpos : 0 < t := hpos' x0
  have htle : t ≤ c := by
    have h1 : L x0 (p x0) (r x0) ≤ ∑ z : Fin q, L x0 (p x0) z :=
      Finset.single_le_sum (f := fun z : Fin q => L x0 (p x0) z)
        (fun z _ => hL.1 x0 (p x0) z) (Finset.mem_univ (r x0))
    have h2 : (∑ z : Fin q, L x0 (p x0) z)
        ≤ ∑ y : Fin q, ∑ z : Fin q, L x0 y z :=
      Finset.single_le_sum
        (f := fun y : Fin q => ∑ z : Fin q, L x0 y z)
        (by
          intro y _
          exact Finset.sum_nonneg (fun z _ => hL.1 x0 y z))
        (Finset.mem_univ (p x0))
    rw [hL.2.1 x0] at h2
    linarith
  have hR0 : ∀ x y z, 0 ≤ R x y z := by
    intro x y z
    by_cases hm : y = p x ∧ z = r x
    · have hle : t ≤ L x (p x) (r x) := hmin x (Finset.mem_univ x)
      simp [R, matchingArray, hm]
      linarith
    · simp [R, matchingArray, hm]
      exact hL.1 x y z
  have hRrow : ∀ x : Fin q, (∑ y : Fin q, ∑ z : Fin q, R x y z) = c - t := by
    intro x
    have hsub : (∑ y : Fin q, ∑ z : Fin q, R x y z)
        = (∑ y : Fin q, ∑ z : Fin q, L x y z)
          - (∑ y : Fin q, ∑ z : Fin q, t * matchingArray p r x y z) := by
      unfold R
      simp_rw [Finset.sum_sub_distrib]
    rw [hsub, hL.2.1 x, sum_mul_matchingArray_row p r x t]
  have hRcol : ∀ y : Fin q, (∑ x : Fin q, ∑ z : Fin q, R x y z) = c - t := by
    intro y
    have hsub : (∑ x : Fin q, ∑ z : Fin q, R x y z)
        = (∑ x : Fin q, ∑ z : Fin q, L x y z)
          - (∑ x : Fin q, ∑ z : Fin q, t * matchingArray p r x y z) := by
      unfold R
      simp_rw [Finset.sum_sub_distrib]
    rw [hsub, hL.2.2.1 y, sum_mul_matchingArray_col p r y t]
  have hRdepth : ∀ z : Fin q, (∑ x : Fin q, ∑ y : Fin q, R x y z) = c - t := by
    intro z
    have hsub : (∑ x : Fin q, ∑ y : Fin q, R x y z)
        = (∑ x : Fin q, ∑ y : Fin q, L x y z)
          - (∑ x : Fin q, ∑ y : Fin q, t * matchingArray p r x y z) := by
      unfold R
      simp_rw [Finset.sum_sub_distrib]
    rw [hsub, hL.2.2.2 z, sum_mul_matchingArray_depth p r z t]
  have hR : IsEqualMarginal R (c - t) := ⟨hR0, hRrow, hRcol, hRdepth⟩
  have hsubset : supportTri R ⊆ supportTri L := by
    intro pnt hpnt
    rcases pnt with ⟨x, y, z⟩
    simp only [supportTri, Finset.mem_filter, Finset.mem_univ, true_and] at hpnt ⊢
    by_contra hL0
    by_cases hm : y = p x ∧ z = r x
    · have hmval : matchingArray p r x y z = 1 := by simp [matchingArray, hm]
      have hneg : R x y z = -t := by
        unfold R
        rw [hmval, hL0]
        ring
      have hnon := hR0 x y z
      linarith
    · have hz : R x y z = 0 := by simp [R, matchingArray, hm, hL0]
      exact hpnt hz
  have hmemL : (x0, p x0, r x0) ∈ supportTri L := by
    simp only [supportTri, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_of_gt (hpos' x0)
  have hnotmemR : (x0, p x0, r x0) ∉ supportTri R := by
    have hzeroR : R x0 (p x0) (r x0) = 0 := by
      simp [R, matchingArray, t]
    simp only [supportTri, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hzeroR]
    simp
  have hneSupport : supportTri R ≠ supportTri L := by
    intro heq
    apply hnotmemR
    rw [heq]
    exact hmemL
  have hstrict : supportTri R ⊂ supportTri L :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hneSupport⟩
  have hcard : supportCard R < supportCard L := Finset.card_lt_card hstrict
  exact ⟨p, r, t, htpos, htle, hR, hcard⟩

lemma isCoupling_div_of_isEqualMarginal {L : Fin q → Fin q → Fin q → ℝ}
    {c : ℝ} (hc : 0 < c) (hL : IsEqualMarginal L c) :
    IsCoupling (fun x y z => L x y z / c) := by
  rw [isCoupling_iff_isEqualMarginal_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    exact div_nonneg (hL.1 x y z) (le_of_lt hc)
  · intro x
    calc
      (∑ y : Fin q, ∑ z : Fin q, L x y z / c)
          = (∑ y : Fin q, ∑ z : Fin q, L x y z) / c := by
            simp_rw [← Finset.sum_div]
      _ = 1 := by
            rw [hL.2.1 x]
            field_simp [hc.ne']
  · intro y
    calc
      (∑ x : Fin q, ∑ z : Fin q, L x y z / c)
          = (∑ x : Fin q, ∑ z : Fin q, L x y z) / c := by
            simp_rw [← Finset.sum_div]
      _ = 1 := by
            rw [hL.2.2.1 y]
            field_simp [hc.ne']
  · intro z
    calc
      (∑ x : Fin q, ∑ y : Fin q, L x y z / c)
          = (∑ x : Fin q, ∑ y : Fin q, L x y z) / c := by
            simp_rw [← Finset.sum_div]
      _ = 1 := by
            rw [hL.2.2.2 z]
            field_simp [hc.ne']

lemma irreducible_div_of_isEqualMarginal {L : Fin q → Fin q → Fin q → ℝ}
    {c : ℝ} (hc : 0 < c) (hL : IsEqualMarginal L c) (hI : Irreducible L) :
    Irreducible (fun x y z => L x y z / c) := by
  intro hM
  rcases hM with ⟨f, g, hf, hg, hpos⟩
  apply hI
  refine ⟨f, g, hf, hg, ?_⟩
  intro x
  have h := hpos x
  have hposdiv : 0 < L x (f x) (g x) := by
    have := mul_pos h hc
    simpa [div_mul_cancel₀ _ hc.ne'] using this
  exact hposdiv

lemma equalMarginal_eq_zero_of_marginal_zero {L : Fin q → Fin q → Fin q → ℝ}
    {c : ℝ} (hL : IsEqualMarginal L c) (hc : c = 0) : L = 0 := by
  funext x y z
  change L x y z = 0
  have hnon := hL.1 x y z
  have hrow := hL.2.1 x
  have hle : L x y z ≤ ∑ y' : Fin q, ∑ z' : Fin q, L x y' z' := by
    calc
      L x y z ≤ ∑ z' : Fin q, L x y z' :=
        Finset.single_le_sum (f := fun z' : Fin q => L x y z')
          (fun z' _ => hL.1 x y z') (Finset.mem_univ z)
      _ ≤ ∑ y' : Fin q, ∑ z' : Fin q, L x y' z' :=
        Finset.single_le_sum (f := fun y' : Fin q => ∑ z' : Fin q, L x y' z')
          (by
            intro y' _
            exact Finset.sum_nonneg (fun z' _ => hL.1 x y' z'))
          (Finset.mem_univ y)
  linarith

theorem exists_matching_decomposition {L : Fin q → Fin q → Fin q → ℝ}
    {c : ℝ} (hq : 0 < q) (hL : IsEqualMarginal L c) (hc : 0 ≤ c) :
    ∃ w : (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) → ℝ,
      ∃ r : ℝ, ∃ I : Fin q → Fin q → Fin q → ℝ,
        (∀ p, 0 ≤ w p) ∧ 0 ≤ r ∧
        (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), w p) + r = c ∧
        (0 < r → IsCoupling I ∧ Irreducible I) ∧
        ∀ x y z : Fin q,
          L x y z = (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
              w p * matchingArray p.1 p.2 x y z) + r * I x y z := by
  classical
  let P : ℕ → Prop := fun n =>
    ∀ (L : Fin q → Fin q → Fin q → ℝ) (c : ℝ),
      supportCard L = n → IsEqualMarginal L c → 0 ≤ c →
      ∃ w : (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) → ℝ,
        ∃ r : ℝ, ∃ I : Fin q → Fin q → Fin q → ℝ,
          (∀ p, 0 ≤ w p) ∧ 0 ≤ r ∧
          (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), w p) + r = c ∧
          (0 < r → IsCoupling I ∧ Irreducible I) ∧
          ∀ x y z : Fin q,
            L x y z = (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
                w p * matchingArray p.1 p.2 x y z) + r * I x y z
  have hmain : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro L c hcard hL hc
        by_cases hc0 : c = 0
        · have hLzero := equalMarginal_eq_zero_of_marginal_zero hL hc0
          refine ⟨fun _ => 0, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
          · intro p; norm_num
          · norm_num
          · simp [hc0]
          · intro hr; linarith
          · intro x y z
            rw [hLzero]
            simp
        · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          by_cases hIrr : Irreducible L
          · refine ⟨fun _ => 0, c,
              fun x y z => L x y z / c, ?_, ?_, ?_, ?_, ?_⟩
            · intro p; norm_num
            · exact le_of_lt hcpos
            · simp
            · intro hr
              exact ⟨isCoupling_div_of_isEqualMarginal hcpos hL,
                irreducible_div_of_isEqualMarginal hcpos hL hIrr⟩
            · intro x y z
              field_simp [hcpos.ne']
              simp
          · have hM : HasMatching L := by
              by_contra hm
              exact hIrr hm
            rcases exists_matching_step_of_equalMarginal hq hL hcpos hM with
              ⟨p0, r0, t, htpos, htle, hR, hcardR⟩
            have hcRt : 0 ≤ c - t := by linarith
            have hcard_lt : supportCard
                (fun x y z => L x y z - t * matchingArray p0 r0 x y z) < n := by
              simpa [hcard] using hcardR
            rcases ih _ hcard_lt
                (fun x y z => L x y z - t * matchingArray p0 r0 x y z)
                (c - t) rfl hR hcRt with
              ⟨w, r, I, hw0, hr0, hsum, hI, heq⟩
            let pstar : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) := (p0, r0)
            let w' : (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) → ℝ :=
              fun p => w p + (if p = pstar then t else 0)
            have hw0' : ∀ p, 0 ≤ w' p := by
              intro p
              unfold w'
              by_cases hp : p = pstar
              · subst p
                simp only [if_true]
                linarith [hw0 pstar, htpos.le]
              · simp [hp, hw0 p]
            have hsum' : (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), w' p) + r
                = c := by
              unfold w'
              rw [Finset.sum_add_distrib]
              have hsumite : (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
                  (if p = pstar then t else 0)) = t := by
                simp
              rw [hsumite]
              linarith
            refine ⟨w', r, I, hw0', hr0, hsum', hI, ?_⟩
            intro x y z
            have hsplit : L x y z
                = (L x y z - t * matchingArray p0 r0 x y z)
                  + t * matchingArray p0 r0 x y z := by ring
            calc
              L x y z
                  = (L x y z - t * matchingArray p0 r0 x y z)
                    + t * matchingArray p0 r0 x y z := hsplit
              _ = ((∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
                    w p * matchingArray p.1 p.2 x y z) + r * I x y z)
                    + t * matchingArray p0 r0 x y z := by rw [heq]
              _ = (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
                    w' p * matchingArray p.1 p.2 x y z) + r * I x y z := by
                have hsumstar : (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
                    w' p * matchingArray p.1 p.2 x y z)
                    = (∑ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
                      w p * matchingArray p.1 p.2 x y z)
                      + t * matchingArray p0 r0 x y z := by
                  unfold w'
                  simp_rw [add_mul, Finset.sum_add_distrib]
                  congr 1
                  have hiff : ∀ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
                      (if p = pstar then t else 0) * matchingArray p.1 p.2 x y z
                        = if p = pstar then
                            t * matchingArray pstar.1 pstar.2 x y z else 0 := by
                    intro p
                    by_cases hp : p = pstar
                    · simp [hp]
                    · simp [hp]
                  simp_rw [hiff]
                  simp [pstar]
                rw [hsumstar]
                ring
  exact hmain (supportCard L) L c rfl hL hc

end UniformTuran
