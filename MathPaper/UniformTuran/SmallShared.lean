import MathPaper.UniformTuran.TheoremGeneral
import MathPaper.UniformTuran.FinalPenalty
import MathPaper.UniformTuran.ForestErrorBound

/-!
# Shared helpers for explicit small-uniformity bounds (`k = 4, 5, 6`)

Provides:
1. Explicit closed forms for `b_4, b_5, b_6` and `b_6' / 15`, plus
   `1 - B_k(q) ≤ A_k / q` in the stated ranges.
2. The sharp general two-edge moment upper bound `I2_le_sharp`
   (matching `5/4` at `k = 4` and `9/4` at `k = 5`).
3. A reusable palette setup lemma `admissible_palette_setup`.
4. The per-rank symmetry identity `sum_spanningAverageError_rank_eq`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Explicit polynomials and lower bounds on `B_k(q)` -/

lemma Pj_four (y : ℝ) :
    Pj 4 y = y ^ 4 - 6 * y ^ 3 + 15 * y ^ 2 - 13 * y := by
  have hs0 : Nat.stirlingSecond 4 0 = 0 := by decide
  have hs1 : Nat.stirlingSecond 4 1 = 1 := by decide
  have hs2 : Nat.stirlingSecond 4 2 = 7 := by decide
  have hs3 : Nat.stirlingSecond 4 3 = 6 := by decide
  have hs4 : Nat.stirlingSecond 4 4 = 1 := by decide
  unfold Pj
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, hs0, hs1, hs2, hs3, hs4]
  push_cast
  ring

lemma Pj_five (y : ℝ) :
    Pj 5 y = y ^ 5 - 10 * y ^ 4 + 45 * y ^ 3 - 95 * y ^ 2 + 75 * y := by
  have hs0 : Nat.stirlingSecond 5 0 = 0 := by decide
  have hs1 : Nat.stirlingSecond 5 1 = 1 := by decide
  have hs2 : Nat.stirlingSecond 5 2 = 15 := by decide
  have hs3 : Nat.stirlingSecond 5 3 = 25 := by decide
  have hs4 : Nat.stirlingSecond 5 4 = 10 := by decide
  have hs5 : Nat.stirlingSecond 5 5 = 1 := by decide
  unfold Pj
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, hs0, hs1, hs2, hs3, hs4, hs5]
  push_cast
  ring

lemma Pj_six (y : ℝ) :
    Pj 6 y = y ^ 6 - 15 * y ^ 5 + 105 * y ^ 4 - 390 * y ^ 3 + 735 * y ^ 2 - 541 * y := by
  have hs0 : Nat.stirlingSecond 6 0 = 0 := by decide
  have hs1 : Nat.stirlingSecond 6 1 = 1 := by decide
  have hs2 : Nat.stirlingSecond 6 2 = 31 := by decide
  have hs3 : Nat.stirlingSecond 6 3 = 90 := by decide
  have hs4 : Nat.stirlingSecond 6 4 = 65 := by decide
  have hs5 : Nat.stirlingSecond 6 5 = 15 := by decide
  have hs6 : Nat.stirlingSecond 6 6 = 1 := by decide
  unfold Pj
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, hs0, hs1, hs2, hs3, hs4, hs5, hs6]
  push_cast
  ring

lemma bk_four_eq (h : ℝ) (hh : h ≠ 0) :
    bk 4 h = 1 - 6 * h + 15 * h ^ 2 - 13 * h ^ 3 := by
  unfold bk
  rw [Pj_four]
  field_simp [hh]

lemma bk_five_eq (h : ℝ) (hh : h ≠ 0) :
    bk 5 h = 1 - 10 * h + 45 * h ^ 2 - 95 * h ^ 3 + 75 * h ^ 4 := by
  unfold bk
  rw [Pj_five]
  field_simp [hh]

lemma bk_six_eq (h : ℝ) (hh : h ≠ 0) :
    bk 6 h = 1 - 15 * h + 105 * h ^ 2 - 390 * h ^ 3 + 735 * h ^ 4 - 541 * h ^ 5 := by
  unfold bk
  rw [Pj_six]
  field_simp [hh]

lemma bkPrime_six_eq (h : ℝ) (hh : 0 < h) :
    bkPrime 6 h / 15 = -1 + 14 * h - 78 * h ^ 2 + 196 * h ^ 3 - (541 / 3 : ℝ) * h ^ 4 := by
  let f : ℝ → ℝ := fun x =>
    1 - 15 * x + 105 * x ^ 2 - 390 * x ^ 3 + 735 * x ^ 4 - 541 * x ^ 5
  have hEv : bk 6 =ᶠ[nhds h] f := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    exact bk_six_eq x (ne_of_gt hx)
  unfold bkPrime
  rw [hEv.deriv_eq]
  have hd : HasDerivAt f
      (-15 + 210 * h - 1170 * h ^ 2 + 2940 * h ^ 3 - 2705 * h ^ 4) h := by
    have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 h := hasDerivAt_const h 1
    have h1 : HasDerivAt (fun x : ℝ => 15 * x) (15 * 1) h :=
      (hasDerivAt_id h).const_mul 15
    have h2 : HasDerivAt (fun x : ℝ => 105 * x ^ 2) (105 * (2 * h ^ 1)) h :=
      (hasDerivAt_pow 2 h).const_mul 105
    have h3 : HasDerivAt (fun x : ℝ => 390 * x ^ 3) (390 * (3 * h ^ 2)) h :=
      (hasDerivAt_pow 3 h).const_mul 390
    have h4 : HasDerivAt (fun x : ℝ => 735 * x ^ 4) (735 * (4 * h ^ 3)) h :=
      (hasDerivAt_pow 4 h).const_mul 735
    have h5 : HasDerivAt (fun x : ℝ => 541 * x ^ 5) (541 * (5 * h ^ 4)) h :=
      (hasDerivAt_pow 5 h).const_mul 541
    have hall := (((((h0.sub h1).add h2).sub h3).add h4).sub h5)
    convert hall using 1
    ring
  rw [hd.deriv]
  ring

lemma one_sub_Bk_4_le {q : ℕ} (hq : 1 ≤ q) :
    1 - Bk 4 q ≤ (Acoef 4 : ℝ) * (q : ℝ)⁻¹ := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hA : (Acoef 4 : ℝ) = 6 := by norm_num [Acoef]
  rw [hA]
  unfold Bk
  rw [bk_four_eq h (ne_of_gt hh0)]
  nlinarith [sq_nonneg h]

lemma one_sub_Bk_5_le {q : ℕ} (hq : 3 ≤ q) :
    1 - Bk 5 q ≤ (Acoef 5 : ℝ) * (q : ℝ)⁻¹ := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hh3 : h ≤ 1 / 3 := by
    dsimp [h]
    rw [inv_le_comm₀ hqR (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num
    linarith
  have hA : (Acoef 5 : ℝ) = 10 := by norm_num [Acoef]
  rw [hA]
  unfold Bk
  rw [bk_five_eq h (ne_of_gt hh0)]
  have hquad : 0 ≤ 45 - 95 * h + 75 * h ^ 2 := by nlinarith [sq_nonneg (h - 19 / 30)]
  nlinarith [mul_nonneg (sq_nonneg h) hquad]

lemma one_sub_Bk_6_le {q : ℕ} (hq : 4 ≤ q) :
    1 - Bk 6 q ≤ (Acoef 6 : ℝ) * (q : ℝ)⁻¹ := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set h : ℝ := (q : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hh4 : h ≤ 1 / 4 := by
    dsimp [h]
    rw [inv_le_comm₀ hqR (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
    linarith
  have hA : (Acoef 6 : ℝ) = 15 := by norm_num [Acoef]
  rw [hA]
  unfold Bk
  rw [bk_six_eq h (ne_of_gt hh0)]
  have hpoly : 0 ≤ 105 - 390 * h + 735 * h ^ 2 - 541 * h ^ 3 := by
    have h1 : 0 ≤ 735 * h ^ 2 - 541 * h ^ 3 := by
      have : 0 ≤ 735 - 541 * h := by linarith
      exact mul_nonneg (sq_nonneg h) this |> fun hx => by linarith
    have h2 : 0 ≤ 105 - 390 * h := by linarith
    linarith
  have hmul : 0 ≤ h ^ 2 * (105 - 390 * h + 735 * h ^ 2 - 541 * h ^ 3) :=
    mul_nonneg (sq_nonneg h) hpoly
  linarith

/-! ### Section 2: Sharp two-edge moment bound `I2_le_sharp` -/

section TwoEdgeSharp

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Conditional bad probability for an unordered pair `{u, v}` at endpoint `w`. -/
noncomputable def symFcond (μ : γ → ℝ) (R : PairRelations k γ)
    (u v w : Fin k) (a : γ) : ℝ :=
  if u < v then fcond μ R u v w a else fcond μ R v u w a

lemma symFcond_comm (μ : γ → ℝ) (R : PairRelations k γ) (u v w : Fin k) (a : γ) :
    symFcond μ R u v w a = symFcond μ R v u w a := by
  unfold symFcond
  by_cases huv : u < v
  · have hvu : ¬ v < u := not_lt_of_gt huv
    simp [huv, hvu]
  · by_cases hvu : v < u
    · simp [huv, hvu]
    · have : u = v := le_antisymm (le_of_not_gt hvu) (le_of_not_gt huv)
      subst this; rfl

lemma symFcond_eq_fcond_of_lt (μ : γ → ℝ) (R : PairRelations k γ)
    {u v : Fin k} (huv : u < v) (w : Fin k) (a : γ) :
    symFcond μ R u v w a = fcond μ R u v w a := by
  simp [symFcond, huv]

lemma edgeBad_mk_iff_sym (R : PairRelations k γ) (c : Fin k → γ) {u v : Fin k}
    (huv : u ≠ v) :
    edgeBad R c s(u, v) ↔ (if u < v then BadEdge R u v c else BadEdge R v u c) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [if_pos hlt]
    exact edgeBad_mk_iff_of_lt hlt c
  · rw [if_neg (not_lt_of_gt hgt), Sym2.eq_swap]
    exact edgeBad_mk_iff_of_lt hgt c

lemma expectColor_symFcond (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    {u v : Fin k} (huv : u ≠ v) (hμ : IsProbability μ) (w : Fin k) :
    expectColor μ (fun a => symFcond μ R u v w a - h) = edgeDelta μ R h s(u, v) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [edgeDelta_mk_of_lt hlt]
    unfold Delta
    rw [delta_sub_eq_expect_fcond_sub hμ R u v w h]
    apply expectColor_congr_on_support
    intro a _
    rw [symFcond_eq_fcond_of_lt μ R hlt]
  · rw [Sym2.eq_swap, edgeDelta_mk_of_lt hgt]
    unfold Delta
    rw [delta_sub_eq_expect_fcond_sub hμ R v u w h]
    apply expectColor_congr_on_support
    intro a _
    rw [symFcond_comm, symFcond_eq_fcond_of_lt μ R hgt]

/-- For an edge `s(u, v)` and endpoint `u`, the indicator on the bad event equals
`symFcond` after integrating out the other endpoint `v`. -/
lemma edgeBad_condWeight_eq (μ : γ → ℝ) (hμ : IsProbability μ)
    (R : PairRelations k γ) {u v : Fin k} (huv : u ≠ v) {a : γ} (ha : μ a ≠ 0) :
    (∑ x : γ, μ x * (if u < v then (if (a, x) ∈ R u v then (0 : ℝ) else 1)
                      else (if (x, a) ∈ R v u then (0 : ℝ) else 1)))
      = symFcond μ R u v u a := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · simp_rw [if_pos hlt]
    rw [symFcond_eq_fcond_of_lt μ R hlt]
    unfold fcond condProb
    rw [if_neg ha, condWeight_bad_left μ hμ.2 R huv a]
  · have hnuv : ¬ u < v := not_lt_of_gt hgt
    simp_rw [if_neg hnuv]
    rw [symFcond_comm, symFcond_eq_fcond_of_lt μ R hgt]
    unfold fcond condProb
    rw [if_neg ha, condWeight_bad_right μ hμ.2 R huv.symm a]

/-- Exact probability of two adjacent edges `s(v, u)` and `s(v, w)` with `v, u, w`
pairwise distinct. -/
lemma eventProb_two_adj {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    {v u w : Fin k} (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    eventProb μ (fun c => edgeBad R c s(v, u) ∧ edgeBad R c s(v, w))
      = expectColor μ (fun a => symFcond μ R v u v a * symFcond μ R v w v a) := by
  let ind1 : γ → γ → ℝ := fun a x =>
    if v < u then (if (a, x) ∈ R v u then (0 : ℝ) else 1)
    else (if (x, a) ∈ R u v then (0 : ℝ) else 1)
  let ind2 : γ → γ → ℝ := fun a y =>
    if v < w then (if (a, y) ∈ R v w then (0 : ℝ) else 1)
    else (if (y, a) ∈ R w v then (0 : ℝ) else 1)
  let g : (Fin k → γ) → Fin k → γ → ℝ := fun _ t =>
    if t = v then fun _ => (0 : ℝ) else μ
  have hfact : ∀ c : Fin k → γ,
      (if edgeBad R c s(v, u) ∧ edgeBad R c s(v, w) then wordWeight μ c else 0)
        = ∏ t : Fin k,
            (if t = v then μ (c v)
             else if t = u then μ (c u) * ind1 (c v) (c u)
             else if t = w then μ (c w) * ind2 (c v) (c w)
             else μ (c t)) := by
    intro c
    have he1 : (if edgeBad R c s(v, u) then (1 : ℝ) else 0) = ind1 (c v) (c u) := by
      rw [edgeBad_mk_iff_sym R c hvu]
      by_cases h : v < u <;> simp [ind1, BadEdge, h]
    have he2 : (if edgeBad R c s(v, w) then (1 : ℝ) else 0) = ind2 (c v) (c w) := by
      rw [edgeBad_mk_iff_sym R c hvw]
      by_cases h : v < w <;> simp [ind2, BadEdge, h]
    have hprod : (∏ t : Fin k,
          (if t = v then μ (c v)
           else if t = u then μ (c u) * ind1 (c v) (c u)
           else if t = w then μ (c w) * ind2 (c v) (c w)
           else μ (c t)))
        = (∏ t : Fin k, μ (c t)) * ind1 (c v) (c u) * ind2 (c v) (c w) := by
      have hfactor : ∀ t : Fin k,
          (if t = v then μ (c v)
           else if t = u then μ (c u) * ind1 (c v) (c u)
           else if t = w then μ (c w) * ind2 (c v) (c w)
           else μ (c t))
          = μ (c t) * (if t = u then ind1 (c v) (c u)
                       else if t = w then ind2 (c v) (c w) else 1) := by
        intro t
        by_cases htv : t = v
        · subst t; simp [hvu, hvw]
        · by_cases htu : t = u
          · subst t; simp [htv]
          · by_cases htw : t = w
            · subst t; simp [htv, htu]
            · simp [htv, htu, htw]
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib]
      have hrest : (∏ t : Fin k,
            (if t = u then ind1 (c v) (c u)
             else if t = w then ind2 (c v) (c w) else 1))
          = ind1 (c v) (c u) * ind2 (c v) (c w) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
        simp only [if_true]
        have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase u) _ hw_mem]
        simp only [if_neg huw.symm, if_true]
        have hones : (∏ t ∈ (Finset.univ.erase u).erase w,
            (if t = u then ind1 (c v) (c u)
             else if t = w then ind2 (c v) (c w) else 1)) = 1 := by
          apply Finset.prod_eq_one
          intro t ht
          have htw' : t ≠ w := (Finset.mem_erase.mp ht).1
          have htu' : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [htu', htw']
        rw [hones, mul_one]
      rw [hrest]
      ring
    rw [hprod]
    unfold wordWeight
    rw [← he1, ← he2]
    by_cases h1 : edgeBad R c s(v, u) <;> by_cases h2 : edgeBad R c s(v, w) <;> simp [h1, h2]
  have hsum_fixed : ∀ a : γ,
      (∑ c : Fin k → γ, if c v = a then
        (∏ t : Fin k,
          (if t = v then μ (c v)
           else if t = u then μ (c u) * ind1 (c v) (c u)
           else if t = w then μ (c w) * ind2 (c v) (c w)
           else μ (c t))) else 0)
      = μ a * ((∑ x : γ, μ x * ind1 a x) * (∑ y : γ, μ y * ind2 a y)) := by
    intro a
    let hfun : Fin k → γ → ℝ := fun t x =>
      if t = v then (if x = a then μ a else 0)
      else if t = u then μ x * ind1 a x
      else if t = w then μ x * ind2 a x
      else μ x
    have hpt : ∀ c : Fin k → γ,
        (if c v = a then
          (∏ t : Fin k,
            (if t = v then μ (c v)
             else if t = u then μ (c u) * ind1 (c v) (c u)
             else if t = w then μ (c w) * ind2 (c v) (c w)
             else μ (c t))) else 0)
        = ∏ t : Fin k, hfun t (c t) := by
      intro c
      by_cases hcv : c v = a
      · rw [if_pos hcv]
        apply Finset.prod_congr rfl
        intro t _
        dsimp [hfun]
        rw [hcv]
        by_cases htv : t = v
        · subst t; simp [hcv]
        · by_cases htu : t = u
          · subst t; simp [htv]
          · by_cases htw : t = w
            · subst t; simp [htv, htu]
            · simp [htv, htu, htw]
      · rw [if_neg hcv]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        simp [hfun, hcv]
    simp_rw [hpt]
    have hprod_sum : (∑ c : Fin k → γ, ∏ t : Fin k, hfun t (c t))
        = ∏ t : Fin k, ∑ x : γ, hfun t x := by
      simpa using (Fintype.prod_sum hfun).symm
    rw [hprod_sum]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    have hvs : (∑ x : γ, hfun v x) = μ a := by
      simp [hfun]
    rw [hvs]
    have hu_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvu.symm, Finset.mem_univ u⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase v) _ hu_mem]
    have hus : (∑ x : γ, hfun u x) = ∑ x : γ, μ x * ind1 a x := by
      simp [hfun, hvu.symm]
    rw [hus]
    have hw_mem : w ∈ (Finset.univ.erase v).erase u :=
      Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩⟩
    rw [← Finset.mul_prod_erase ((Finset.univ.erase v).erase u) _ hw_mem]
    have hws : (∑ x : γ, hfun w x) = ∑ x : γ, μ x * ind2 a x := by
      simp [hfun, hvw.symm, huw.symm]
    rw [hws]
    have hrest : (∏ t ∈ ((Finset.univ.erase v).erase u).erase w, ∑ x : γ, hfun t x) = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      have htw' : t ≠ w := (Finset.mem_erase.mp ht).1
      have htu' : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have htv' : t ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
      simp only [hfun, if_neg htv', if_neg htu', if_neg htw']
      exact hμ.2
    rw [hrest, mul_one]
  unfold eventProb expectColor
  have h1 : (∑ c : Fin k → γ,
        if edgeBad R c s(v, u) ∧ edgeBad R c s(v, w) then wordWeight μ c else 0)
      = ∑ a : γ, ∑ c : Fin k → γ, if c v = a then
          (∏ t : Fin k,
            (if t = v then μ (c v)
             else if t = u then μ (c u) * ind1 (c v) (c u)
             else if t = w then μ (c w) * ind2 (c v) (c w)
             else μ (c t))) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_ite_eq]
    simp [hfact c]
  rw [h1]
  apply Finset.sum_congr rfl
  intro a _
  rw [hsum_fixed a]
  by_cases ha : μ a = 0
  · simp [ha]
  · congr 1
    rw [edgeBad_condWeight_eq μ hμ R hvu ha, edgeBad_condWeight_eq μ hμ R hvw ha]

/-- Exact independence probability for two disjoint edges. -/
lemma eventProb_two_disj_eq {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    {i j p q : Fin k} (hij : i ≠ j) (hpq : p ≠ q)
    (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    eventProb μ (fun c => edgeBad R c s(i, j) ∧ edgeBad R c s(p, q))
      = eventProb μ (fun c => edgeBad R c s(i, j))
        * eventProb μ (fun c => edgeBad R c s(p, q)) := by
  let ind1 : γ → γ → ℝ := fun x y =>
    if i < j then (if (x, y) ∈ R i j then (0 : ℝ) else 1)
    else (if (y, x) ∈ R j i then (0 : ℝ) else 1)
  let ind2 : γ → γ → ℝ := fun x y =>
    if p < q then (if (x, y) ∈ R p q then (0 : ℝ) else 1)
    else (if (y, x) ∈ R q p then (0 : ℝ) else 1)
  have hsingle : ∀ {u v : Fin k} (huv : u ≠ v),
      eventProb μ (fun c => edgeBad R c s(u, v))
        = ∑ x : γ, ∑ y : γ, μ x * μ y *
            (if u < v then (if (x, y) ∈ R u v then (0 : ℝ) else 1)
             else (if (y, x) ∈ R v u then (0 : ℝ) else 1)) := by
    intro u v huv
    have h1 := delta_eq_expect_fcond μ R (min u v) (max u v) (min u v)
    unfold eventProb
    let ind : γ → γ → ℝ := fun x y =>
      if u < v then (if (x, y) ∈ R u v then (0 : ℝ) else 1)
      else (if (y, x) ∈ R v u then (0 : ℝ) else 1)
    have hpt : ∀ c : Fin k → γ,
        (if edgeBad R c s(u, v) then wordWeight μ c else 0)
        = (∑ x : γ, ∑ y : γ, if c u = x ∧ c v = y then
            (∏ t : Fin k,
              if t = u then (if c u = x then μ x * ind x y else 0)
              else if t = v then (if c v = y then μ y else 0)
              else μ (c t)) else 0) := by
      intro c
      rw [← Fintype.sum_prod_type']
      rw [Finset.sum_eq_single (c u, c v)]
      · simp only [true_and, if_true]
        have he : (if edgeBad R c s(u, v) then (1 : ℝ) else 0) = ind (c u) (c v) := by
          rw [edgeBad_mk_iff_sym R c huv]
          by_cases h : u < v <;> simp [ind, BadEdge, h]
        have hp : (∏ t : Fin k,
              if t = u then μ (c u) * ind (c u) (c v)
              else if t = v then μ (c v)
              else μ (c t))
            = wordWeight μ c * ind (c u) (c v) := by
          unfold wordWeight
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
          rw [← Finset.mul_prod_erase Finset.univ (fun t => μ (c t)) (Finset.mem_univ u)]
          simp only [if_true]
          have heq : (∏ t ∈ Finset.univ.erase u,
                if t = u then μ (c u) * ind (c u) (c v)
                else if t = v then μ (c v)
                else μ (c t))
              = ∏ t ∈ Finset.univ.erase u, μ (c t) := by
            apply Finset.prod_congr rfl
            intro t ht
            have htu : t ≠ u := (Finset.mem_erase.mp ht).1
            by_cases htv : t = v
            · subst t; simp [htu]
            · simp [htu, htv]
          rw [heq]; ring
        rw [hp, ← he]
        by_cases h1 : edgeBad R c s(u, v) <;> simp [h1]
      · intro z _ hz
        rw [if_neg]
        intro hcz
        exact hz (Prod.ext hcz.1.symm hcz.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    let hfun : Fin k → γ → ℝ := fun t z =>
      if t = u then (if z = x then μ x * ind x y else 0)
      else if t = v then (if z = y then μ y else 0)
      else μ z
    have hsum_eq : (∑ c : Fin k → γ, if c u = x ∧ c v = y then
          (∏ t : Fin k,
            if t = u then (if c u = x then μ x * ind x y else 0)
            else if t = v then (if c v = y then μ y else 0)
            else μ (c t)) else 0)
        = ∑ c : Fin k → γ, ∏ t : Fin k, hfun t (c t) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c u = x ∧ c v = y
      · rw [if_pos hc]
        apply Finset.prod_congr rfl
        intro t _
        dsimp [hfun]
        by_cases htu : t = u
        · subst t; simp [hc.1]
        · by_cases htv : t = v
          · subst t; simp [htu, hc.2]
          · simp [htu, htv]
      · rw [if_neg hc]
        symm
        by_cases hcu : c u = x
        · have hcv : c v ≠ y := fun h => hc ⟨hcu, h⟩
          apply Finset.prod_eq_zero (Finset.mem_univ v)
          simp [hfun, huv.symm, hcv]
        · apply Finset.prod_eq_zero (Finset.mem_univ u)
          simp [hfun, hcu]
    rw [hsum_eq]
    have hps : (∑ c : Fin k → γ, ∏ t : Fin k, hfun t (c t))
        = ∏ t : Fin k, ∑ z : γ, hfun t z := by
      simpa using (Fintype.prod_sum hfun).symm
    rw [hps]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
    have hus : (∑ z : γ, hfun u z) = μ x * ind x y := by simp [hfun]
    rw [hus]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase u) _ hv_mem]
    have hvs : (∑ z : γ, hfun v z) = μ y := by simp [hfun, huv.symm]
    rw [hvs]
    have hrest : (∏ t ∈ (Finset.univ.erase u).erase v, ∑ z : γ, hfun t z) = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      have htv : t ≠ v := (Finset.mem_erase.mp ht).1
      have htu : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp only [hfun, if_neg htu, if_neg htv]
      exact hμ.2
    rw [hrest, mul_one]
    dsimp [ind]
    ring
  rw [hsingle hij, hsingle hpq]
  have hLHS : eventProb μ (fun c => edgeBad R c s(i, j) ∧ edgeBad R c s(p, q))
      = ∑ x : γ, ∑ y : γ, ∑ z : γ, ∑ w : γ,
          μ x * μ y * μ z * μ w * ind1 x y * ind2 z w := by
    unfold eventProb
    have hpt : ∀ c : Fin k → γ,
        (if edgeBad R c s(i, j) ∧ edgeBad R c s(p, q) then wordWeight μ c else 0)
        = ∑ x : γ, ∑ y : γ, ∑ z : γ, ∑ w : γ,
            (∏ t : Fin k,
              (if t = i then (if c i = x then μ x * ind1 x y else 0)
               else if t = j then (if c j = y then μ y else 0)
               else if t = p then (if c p = z then μ z * ind2 z w else 0)
               else if t = q then (if c q = w then μ w else 0)
               else μ (c t))) := by
      intro c
      have hterm : ∀ x y z w : γ,
          (∏ t : Fin k,
            (if t = i then (if c i = x then μ x * ind1 x y else 0)
             else if t = j then (if c j = y then μ y else 0)
             else if t = p then (if c p = z then μ z * ind2 z w else 0)
             else if t = q then (if c q = w then μ w else 0)
             else μ (c t)))
          = if x = c i then if y = c j then if z = c p then if w = c q then
              wordWeight μ c * ind1 (c i) (c j) * ind2 (c p) (c q)
            else 0 else 0 else 0 else 0 := by
        intro x y z w
        by_cases hx : x = c i
        · subst x
          by_cases hy : y = c j
          · subst y
            by_cases hz : z = c p
            · subst z
              by_cases hw : w = c q
              · subst w
                simp only [if_true]
                have hf : ∀ t : Fin k,
                    (if t = i then μ (c i) * ind1 (c i) (c j)
                     else if t = j then μ (c j)
                     else if t = p then μ (c p) * ind2 (c p) (c q)
                     else if t = q then μ (c q)
                     else μ (c t))
                    = μ (c t) * (if t = i then ind1 (c i) (c j)
                                 else if t = p then ind2 (c p) (c q) else 1) := by
                  intro t
                  by_cases h1 : t = i
                  · subst t; simp
                  · by_cases h2 : t = j
                    · subst t; simp [h1, hjp]
                    · by_cases h3 : t = p
                      · subst t; simp [h1, h2]
                      · by_cases h4 : t = q
                        · subst t; simp [h1, h2, h3]
                        · simp [h1, h2, h3, h4]
                simp_rw [hf]
                rw [Finset.prod_mul_distrib]
                unfold wordWeight
                rw [← Finset.mul_prod_erase Finset.univ
                  (fun t => if t = i then ind1 (c i) (c j) else if t = p then ind2 (c p) (c q) else 1)
                  (Finset.mem_univ i)]
                simp only [if_true]
                have hpm : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hip.symm, Finset.mem_univ p⟩
                rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hpm]
                simp only [if_neg hip.symm, if_true]
                have hones : (∏ t ∈ (Finset.univ.erase i).erase p,
                    (if t = i then ind1 (c i) (c j)
                     else if t = p then ind2 (c p) (c q) else 1)) = 1 := by
                  apply Finset.prod_eq_one
                  intro t ht
                  have htp : t ≠ p := (Finset.mem_erase.mp ht).1
                  have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
                  simp [hti, htp]
                rw [hones, mul_one]; ring
              · simp only [hw, if_false]
                apply Finset.prod_eq_zero (Finset.mem_univ q)
                simp [hiq.symm, hjq.symm, hpq.symm, Ne.symm hw]
            · simp only [hz, if_false]
              apply Finset.prod_eq_zero (Finset.mem_univ p)
              simp [hip.symm, hjp.symm, Ne.symm hz]
          · simp only [hy, if_false]
            apply Finset.prod_eq_zero (Finset.mem_univ j)
            simp [hij.symm, Ne.symm hy]
        · simp only [hx, if_false]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [Ne.symm hx]
      simp_rw [hterm]
      have hsum4 : (∑ x : γ, ∑ y : γ, ∑ z : γ, ∑ w : γ,
            if x = c i then if y = c j then if z = c p then if w = c q then
              wordWeight μ c * ind1 (c i) (c j) * ind2 (c p) (c q)
            else 0 else 0 else 0 else 0)
          = wordWeight μ c * ind1 (c i) (c j) * ind2 (c p) (c q) := by
        rw [Finset.sum_eq_single (c i)]
        · simp only [if_true]
          rw [Finset.sum_eq_single (c j)]
          · simp only [if_true]
            rw [Finset.sum_eq_single (c p)]
            · simp only [if_true]
              rw [Finset.sum_eq_single (c q)]
              · exact if_pos rfl
              · intro w _ hw; exact if_neg hw
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro z _ hz; simp_rw [if_neg hz]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy; simp_rw [if_neg hy]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx; simp_rw [if_neg hx]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum4]
      have he1 : (if edgeBad R c s(i, j) then (1 : ℝ) else 0) = ind1 (c i) (c j) := by
        rw [edgeBad_mk_iff_sym R c hij]
        by_cases h : i < j <;> simp [ind1, BadEdge, h]
      have he2 : (if edgeBad R c s(p, q) then (1 : ℝ) else 0) = ind2 (c p) (c q) := by
        rw [edgeBad_mk_iff_sym R c hpq]
        by_cases h : p < q <;> simp [ind2, BadEdge, h]
      rw [← he1, ← he2]
      by_cases h1 : edgeBad R c s(i, j) <;> by_cases h2 : edgeBad R c s(p, q) <;> simp [h1, h2]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    let hfun : Fin k → γ → ℝ := fun t a =>
      if t = i then (if a = x then μ x * ind1 x y else 0)
      else if t = j then (if a = y then μ y else 0)
      else if t = p then (if a = z then μ z * ind2 z w else 0)
      else if t = q then (if a = w then μ w else 0)
      else μ a
    have hps : (∑ c : Fin k → γ, ∏ t : Fin k, hfun t (c t))
        = ∏ t : Fin k, ∑ a : γ, hfun t a := by
      simpa using (Fintype.prod_sum hfun).symm
    have hrew : (∑ c : Fin k → γ, ∏ t : Fin k,
          (if t = i then (if c i = x then μ x * ind1 x y else 0)
           else if t = j then (if c j = y then μ y else 0)
           else if t = p then (if c p = z then μ z * ind2 z w else 0)
           else if t = q then (if c q = w then μ w else 0)
           else μ (c t)))
        = ∑ c : Fin k → γ, ∏ t : Fin k, hfun t (c t) := by
      apply Finset.sum_congr rfl; intro c _
      apply Finset.prod_congr rfl; intro t _
      dsimp [hfun]
      by_cases h1 : t = i
      · subst t; simp
      · by_cases h2 : t = j
        · subst t; simp [h1]
        · by_cases h3 : t = p
          · subst t; simp [h1, h2]
          · by_cases h4 : t = q
            · subst t; simp [h1, h2, h3]
            · simp [h1, h2, h3, h4]
    rw [hrew, hps]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have his : (∑ a : γ, hfun i a) = μ x * ind1 x y := by simp [hfun]
    rw [his]
    have hjm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hjm]
    have hjs : (∑ a : γ, hfun j a) = μ y := by simp [hfun, hij.symm]
    rw [hjs]
    have hpm : p ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hjp.symm, Finset.mem_erase.mpr ⟨hip.symm, Finset.mem_univ p⟩⟩
    rw [← Finset.mul_prod_erase ((Finset.univ.erase i).erase j) _ hpm]
    have hps' : (∑ a : γ, hfun p a) = μ z * ind2 z w := by simp [hfun, hip.symm, hjp.symm]
    rw [hps']
    have hqm : q ∈ ((Finset.univ.erase i).erase j).erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hjq.symm, Finset.mem_erase.mpr ⟨hiq.symm, Finset.mem_univ q⟩⟩⟩
    rw [← Finset.mul_prod_erase (((Finset.univ.erase i).erase j).erase p) _ hqm]
    have hqs : (∑ a : γ, hfun q a) = μ w := by simp [hfun, hiq.symm, hjq.symm, hpq.symm]
    rw [hqs]
    have hrest : (∏ t ∈ (((Finset.univ.erase i).erase j).erase p).erase q, ∑ a : γ, hfun t a) = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      have h1 : t ≠ q := (Finset.mem_erase.mp ht).1
      have h2 : t ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have h3 : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
      have h4 : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).2).1
      simp only [hfun, if_neg h4, if_neg h3, if_neg h2, if_neg h1]
      exact hμ.2
    rw [hrest, mul_one]; ring
  rw [hLHS]
  calc (∑ x : γ, ∑ y : γ, ∑ z : γ, ∑ w : γ,
          μ x * μ y * μ z * μ w * ind1 x y * ind2 z w)
      = ∑ x : γ, ∑ y : γ, (μ x * μ y * ind1 x y) *
          (∑ z : γ, ∑ w : γ, μ z * μ w * ind2 z w) := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro w _
          ring
    _ = (∑ x : γ, ∑ y : γ, μ x * μ y * ind1 x y) *
          (∑ z : γ, ∑ w : γ, μ z * μ w * ind2 z w) := by
          simp_rw [← Finset.sum_mul]

lemma eventProb_edgeBad_eq_h_add_edgeDelta {μ : γ → ℝ} (R : PairRelations k γ)
    (h : ℝ) {e : Sym2 (Fin k)} (he : e ∈ allEdges k) :
    eventProb μ (fun c => edgeBad R c e) = h + edgeDelta μ R h e := by
  rw [mem_allEdges] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      intro hEq; subst hEq; exact he (by simp [Sym2.IsDiag])
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [edgeDelta_mk_of_lt hlt]
      unfold Delta delta
      have hcongr : ∀ c : Fin k → γ, edgeBad R c s(u, v) ↔ BadEdge R u v c :=
        edgeBad_mk_iff_of_lt hlt
      rw [eventProb_congr hcongr]
      ring
    · rw [Sym2.eq_swap, edgeDelta_mk_of_lt hgt]
      unfold Delta delta
      have hcongr : ∀ c : Fin k → γ, edgeBad R c s(v, u) ↔ BadEdge R v u c :=
        edgeBad_mk_iff_of_lt hgt
      rw [eventProb_congr hcongr]
      ring

lemma edgeVe_eq_sum_symFcond {μ : γ → ℝ} (R : PairRelations k γ) (h : ℝ)
    {u v : Fin k} (huv : u ≠ v) :
    edgeVe μ R h s(u, v)
      = expectColor μ (fun a => (symFcond μ R u v u a - h) ^ 2)
        + expectColor μ (fun a => (symFcond μ R u v v a - h) ^ 2) := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [edgeVe_mk_of_lt hlt]
    unfold Ve
    simp only [symFcond, if_pos hlt]
  · rw [Sym2.eq_swap, edgeVe_mk_of_lt hgt]
    unfold Ve
    simp only [symFcond, if_pos hgt, if_neg (not_lt_of_gt hgt), add_comm]

private lemma sym2_out_eq {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

private lemma symBad_iff_edgeBad_of_mem {R : PairRelations k γ} (c : Fin k → γ)
    {e : Sym2 (Fin k)} (he : e ∈ allEdges k) :
    symBad R c e ↔ edgeBad R c e := by
  rw [mem_allEdges] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      intro hEq; subst hEq; exact he (by simp [Sym2.IsDiag])
    rw [symBad_mk, edgeBad_mk_iff_sym R c huv]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp [huv, hlt, min_eq_left hlt.le, max_eq_right hlt.le, BadEdge]
    · simp [huv, not_lt_of_gt hgt, min_eq_right hgt.le, max_eq_left hgt.le, BadEdge]

/-- Exact `pGraph` upper bound for a pair of distinct edges `e, f ∈ allEdges k`. -/
lemma pGraph_pair_le {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (h : ℝ) {e f : Sym2 (Fin k)} (he : e ∈ allEdges k) (hf : f ∈ allEdges k)
    (hef : e ≠ f) :
    pGraph μ R (SimpleGraph.fromEdgeSet (({e, f} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k))))
      ≤ h ^ 2 + h * (edgeDelta μ R h e + edgeDelta μ R h f)
        + if hsh : ∃ v, v ∈ e ∧ v ∈ f then
            (let v := Classical.choose hsh
             (1 / 2) * (expectColor μ (fun a => (symFcond μ R v (if e.out.1 = v then e.out.2 else e.out.1) v a - h) ^ 2)
               + expectColor μ (fun a => (symFcond μ R v (if f.out.1 = v then f.out.2 else f.out.1) v a - h) ^ 2)))
          else (1 / 2) * ((edgeDelta μ R h e) ^ 2 + (edgeDelta μ R h f) ^ 2) := by
  have hsub : ({e, f} : Finset (Sym2 (Fin k))) ⊆ allEdges k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpEq : pGraph μ R (SimpleGraph.fromEdgeSet (({e, f} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k))))
      = eventProb μ (fun c => edgeBad R c e ∧ edgeBad R c f) := by
    rw [← eventProb_BadAll_eq_pGraph hsub]
    apply eventProb_congr
    intro c
    unfold BadAll
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(symBad_iff_edgeBad_of_mem c he).mp h1, (symBad_iff_edgeBad_of_mem c hf).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(symBad_iff_edgeBad_of_mem c he).mpr h1, (symBad_iff_edgeBad_of_mem c hf).mpr h2⟩
  rw [hpEq]
  by_cases hshare : ∃ v, v ∈ e ∧ v ∈ f
  · rw [dif_pos hshare]
    set v := Classical.choose hshare
    have hve : v ∈ e := (Classical.choose_spec hshare).1
    have hvf : v ∈ f := (Classical.choose_spec hshare).2
    let u := if e.out.1 = v then e.out.2 else e.out.1
    let w := if f.out.1 = v then f.out.2 else f.out.1
    have he_eq : e = s(v, u) := by
      have hout : s(e.out.1, e.out.2) = e := sym2_out_eq e
      rw [← hout] at hve ⊢
      simp only [Sym2.mem_iff] at hve
      dsimp [u]
      rcases hve with h1 | h2
      · rw [if_pos h1.symm, h1]
      · by_cases h1 : e.out.1 = v
        · rw [if_pos h1, h1, h2]
        · rw [if_neg h1, h2, Sym2.eq_swap]
    have hf_eq : f = s(v, w) := by
      have hout : s(f.out.1, f.out.2) = f := sym2_out_eq f
      rw [← hout] at hvf ⊢
      simp only [Sym2.mem_iff] at hvf
      dsimp [w]
      rcases hvf with h1 | h2
      · rw [if_pos h1.symm, h1]
      · by_cases h1 : f.out.1 = v
        · rw [if_pos h1, h1, h2]
        · rw [if_neg h1, h2, Sym2.eq_swap]
    have hvu : v ≠ u := by
      intro hEq; rw [he_eq, hEq] at he; rw [mem_allEdges] at he; exact he (by simp [Sym2.IsDiag])
    have hvw : v ≠ w := by
      intro hEq; rw [hf_eq, hEq] at hf; rw [mem_allEdges] at hf; exact hf (by simp [Sym2.IsDiag])
    have huw : u ≠ w := by
      intro hEq; apply hef; rw [he_eq, hf_eq, hEq]
    conv_lhs => rw [he_eq, hf_eq]
    rw [eventProb_two_adj hμ R hvu hvw huw]
    have hpair_adj : ∀ {u' w' : Fin k}, v ≠ u' → v ≠ w' →
        expectColor μ (fun a => symFcond μ R v u' v a * symFcond μ R v w' v a)
          ≤ h ^ 2 + h * (edgeDelta μ R h s(v, u') + edgeDelta μ R h s(v, w'))
            + (1 / 2) * (expectColor μ (fun a => (symFcond μ R v u' v a - h) ^ 2)
              + expectColor μ (fun a => (symFcond μ R v w' v a - h) ^ 2)) := by
      intro u' w' hvu' hvw'
      set X' : γ → ℝ := fun a => symFcond μ R v u' v a - h
      set Y' : γ → ℝ := fun a => symFcond μ R v w' v a - h
      have hexp' : expectColor μ (fun a => symFcond μ R v u' v a * symFcond μ R v w' v a)
          = h ^ 2 + h * (expectColor μ X' + expectColor μ Y')
            + expectColor μ (fun a => X' a * Y' a) := by
        have hpt : ∀ a : γ, symFcond μ R v u' v a * symFcond μ R v w' v a
            = h ^ 2 + h * X' a + h * Y' a + X' a * Y' a := by
          intro a; dsimp [X', Y']; ring
        simp_rw [hpt]
        rw [expectColor_add, expectColor_add, expectColor_add,
          expectColor_const (h ^ 2) hμ.2, expectColor_smul, expectColor_smul]
        ring
      have hamgm' : expectColor μ (fun a => X' a * Y' a)
          ≤ (1 / 2) * (expectColor μ (fun a => (X' a) ^ 2) + expectColor μ (fun a => (Y' a) ^ 2)) := by
        rw [← expectColor_add, ← expectColor_smul]
        apply expectColor_mono hμ.1
        intro a
        have hxy : ∀ r s : ℝ, r * s ≤ (1 / 2) * (r ^ 2 + s ^ 2) := fun r s => by
          nlinarith [sq_nonneg (r - s)]
        exact hxy (X' a) (Y' a)
      rw [hexp', expectColor_symFcond μ R h hvu' hμ v, expectColor_symFcond μ R h hvw' hμ v]
      have hfin := add_le_add_right hamgm' (h ^ 2 + h * (edgeDelta μ R h s(v, u') + edgeDelta μ R h s(v, w')))
      linarith only [hfin]
    have hres := hpair_adj hvu hvw
    have hde : edgeDelta μ R h s(v, u) = edgeDelta μ R h e := congrArg (edgeDelta μ R h) he_eq.symm
    have hdf : edgeDelta μ R h s(v, w) = edgeDelta μ R h f := congrArg (edgeDelta μ R h) hf_eq.symm
    rw [hde, hdf] at hres
    exact hres
  · rw [dif_neg hshare]
    induction e using Sym2.ind with
    | _ i j =>
      induction f using Sym2.ind with
      | _ p q =>
        have hij : i ≠ j := by
          intro hEq; subst hEq; rw [mem_allEdges] at he; exact he (by simp [Sym2.IsDiag])
        have hpq : p ≠ q := by
          intro hEq; subst hEq; rw [mem_allEdges] at hf; exact hf (by simp [Sym2.IsDiag])
        have hip : i ≠ p := by intro hEq; subst hEq; exact hshare ⟨i, by simp, by simp⟩
        have hiq : i ≠ q := by intro hEq; subst hEq; exact hshare ⟨i, by simp, by simp⟩
        have hjp : j ≠ p := by intro hEq; subst hEq; exact hshare ⟨j, by simp, by simp⟩
        have hjq : j ≠ q := by intro hEq; subst hEq; exact hshare ⟨j, by simp, by simp⟩
        rw [eventProb_two_disj_eq hμ R hij hpq hip hiq hjp hjq,
          eventProb_edgeBad_eq_h_add_edgeDelta R h he,
          eventProb_edgeBad_eq_h_add_edgeDelta R h hf]
        nlinarith [sq_nonneg (edgeDelta μ R h s(i, j) - edgeDelta μ R h s(p, q))]

/-- **Sharp two-edge moment upper bound** (Lemmas `lem:moments` and `lem:k5-forests`). -/
theorem I2_le_sharp (hk : 2 ≤ k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) :
    (∑ T ∈ (allEdges k).powersetCard 2,
        pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
      ≤ (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2
        + ((Acoef k : ℝ) - 1) * h * totalDelta μ R h
        + (((k : ℝ) - 2) / 2 + (Nat.choose (k - 2) 2 : ℝ) / 4) * totalVe μ R h := by
  let g : Sym2 (Fin k) → Sym2 (Fin k) → ℝ := fun e f =>
    pGraph μ R (SimpleGraph.fromEdgeSet (({e, f} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k))))
  have hdouble : 2 * (∑ T ∈ (allEdges k).powersetCard 2,
        pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
      = ∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, g e f := by
    let P := (allEdges k).offDiag
    have hsumP : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, g e f)
        = ∑ p ∈ P, g p.1 p.2 := by
      have h1 : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, g e f)
          = ∑ e ∈ allEdges k, ∑ f ∈ allEdges k, if e ≠ f then g e f else 0 := by
        apply Finset.sum_congr rfl; intro e _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext f; simp [Finset.mem_erase, ne_comm, and_comm]
      have h2 : (∑ e ∈ allEdges k, ∑ f ∈ allEdges k, if e ≠ f then g e f else 0)
          = ∑ p ∈ (allEdges k) ×ˢ (allEdges k), if p.1 ≠ p.2 then g p.1 p.2 else 0 := by
        rw [Finset.sum_product]
      rw [h1, h2]
      dsimp [P]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ⟨x, y⟩; simp [Finset.mem_offDiag, and_assoc]
    rw [hsumP]
    have hmaps : ∀ p ∈ P, ({p.1, p.2} : Finset (Sym2 (Fin k))) ∈ (allEdges k).powersetCard 2 := by
      intro p hp
      rw [Finset.mem_offDiag] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hp.2.2⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hp.1; exact hp.2.1]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p => g p.1 p.2)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
    have ha : a ∈ allEdges k := hT.1 (by simp)
    have hb : b ∈ allEdges k := hT.1 (by simp)
    have hfib : P.filter (fun p => ({p.1, p.2} : Finset (Sym2 (Fin k))) = {a, b})
        = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, _, hxy⟩, hset⟩
        have hx : x = a ∨ x = b := by
          have : x ∈ ({a, b} : Finset (Sym2 (Fin k))) := by rw [← hset]; simp
          simpa using this
        have hy : y = a ∨ y = b := by
          have : y ∈ ({a, b} : Finset (Sym2 (Fin k))) := by rw [← hset]; simp
          simpa using this
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨ha, hb, hab⟩, rfl⟩
        · refine ⟨⟨hb, ha, hab.symm⟩, ?_⟩; ext z; simp [or_comm]
    rw [hfib, Finset.sum_pair (by intro hEq; exact hab (congrArg Prod.fst hEq))]
    dsimp [g]
    have hcomm : ({b, a} : Finset (Sym2 (Fin k))) = {a, b} := by ext z; simp [or_comm]
    rw [hcomm]
    ring
  -- Bound each ordered pair (e, f) by a symmetric expression in e and f
  let adjW : Sym2 (Fin k) → Sym2 (Fin k) → ℝ := fun e f =>
    if hsh : ∃ v, v ∈ e ∧ v ∈ f then
      let v := Classical.choose hsh
      expectColor μ (fun a => (symFcond μ R v (if e.out.1 = v then e.out.2 else e.out.1) v a - h) ^ 2)
    else 0
  let disjW : Sym2 (Fin k) → Sym2 (Fin k) → ℝ := fun e f =>
    if ∃ v, v ∈ e ∧ v ∈ f then 0 else (edgeDelta μ R h e) ^ 2
  have hpair_sym : ∀ e ∈ allEdges k, ∀ f ∈ (allEdges k).erase e,
      g e f ≤ h ^ 2 + h * (edgeDelta μ R h e + edgeDelta μ R h f)
        + (1 / 2) * (adjW e f + adjW f e)
        + (1 / 2) * (disjW e f + disjW f e) := by
    intro e he f hf
    have hef : e ≠ f := (Finset.mem_erase.mp hf).1.symm
    have hfm : f ∈ allEdges k := (Finset.mem_erase.mp hf).2
    have hp := pGraph_pair_le hμ R h he hfm hef
    dsimp [g]
    by_cases hsh : ∃ v, v ∈ e ∧ v ∈ f
    · have hsh' : ∃ v, v ∈ f ∧ v ∈ e := by rcases hsh with ⟨v, h1, h2⟩; exact ⟨v, h2, h1⟩
      have huniq : Classical.choose hsh = Classical.choose hsh' := by
        set v1 := Classical.choose hsh
        set v2 := Classical.choose hsh'
        have hv1e : v1 ∈ e := (Classical.choose_spec hsh).1
        have hv1f : v1 ∈ f := (Classical.choose_spec hsh).2
        have hv2f : v2 ∈ f := (Classical.choose_spec hsh').1
        have hv2e : v2 ∈ e := (Classical.choose_spec hsh').2
        by_contra hne
        have he_eq : e = s(v1, v2) := by
          have hout := sym2_out_eq e
          rw [← hout] at hv1e hv2e ⊢
          simp only [Sym2.mem_iff] at hv1e hv2e
          rcases hv1e with h1 | h1 <;> rcases hv2e with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [← h1, ← h2]
          · rw [← h1, ← h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hne
        have hf_eq : f = s(v1, v2) := by
          have hout := sym2_out_eq f
          rw [← hout] at hv1f hv2f ⊢
          simp only [Sym2.mem_iff] at hv1f hv2f
          rcases hv1f with h1 | h1 <;> rcases hv2f with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [← h1, ← h2]
          · rw [← h1, ← h2, Sym2.eq_swap]
          · exact absurd (h1.trans h2.symm) hne
        exact hef (he_eq.trans hf_eq.symm)
      have hA : adjW e f =
          expectColor μ (fun a => (symFcond μ R (Classical.choose hsh)
            (if e.out.1 = Classical.choose hsh then e.out.2 else e.out.1)
            (Classical.choose hsh) a - h) ^ 2) := by
        simp [adjW, hsh]
      have hA' : adjW f e =
          expectColor μ (fun a => (symFcond μ R (Classical.choose hsh)
            (if f.out.1 = Classical.choose hsh then f.out.2 else f.out.1)
            (Classical.choose hsh) a - h) ^ 2) := by
        simp only [adjW, dif_pos hsh', huniq]
      rw [dif_pos hsh] at hp
      have hD0 : disjW e f = 0 := by simp [disjW, hsh]
      have hD0' : disjW f e = 0 := by simp [disjW, hsh']
      rw [hA, hA', hD0, hD0']
      linarith
    · have hsh' : ¬ ∃ v, v ∈ f ∧ v ∈ e := by rintro ⟨v, h1, h2⟩; exact hsh ⟨v, h2, h1⟩
      rw [dif_neg hsh] at hp
      have hA0 : adjW e f = 0 := by simp [adjW, hsh]
      have hA0' : adjW f e = 0 := by simp [adjW, hsh']
      have hD : disjW e f = (edgeDelta μ R h e) ^ 2 := by simp [disjW, hsh]
      have hD' : disjW f e = (edgeDelta μ R h f) ^ 2 := by simp [disjW, hsh']
      rw [hA0, hA0', hD, hD']
      linarith
  -- Sum over all ordered pairs (e, f)
  have hsum_bound : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, g e f)
      ≤ (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, h ^ 2)
        + 2 * h * (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, edgeDelta μ R h e)
        + (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, adjW e f)
        + (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, disjW e f) := by
    have hstep1 := Finset.sum_le_sum (fun e (he : e ∈ allEdges k) =>
      Finset.sum_le_sum (fun f (hf : f ∈ (allEdges k).erase e) => hpair_sym e he f hf))
    have hswap : ∀ F : Sym2 (Fin k) → Sym2 (Fin k) → ℝ,
        (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, F f e)
          = ∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, F e f := by
      intro F
      have h1 : ∀ G : Sym2 (Fin k) → Sym2 (Fin k) → ℝ,
          (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, G e f)
            = ∑ e ∈ allEdges k, ∑ f ∈ allEdges k, if e ≠ f then G e f else 0 := by
        intro G; apply Finset.sum_congr rfl; intro e _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext f; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [h1 (fun e f => F f e), h1 F, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro f _
      simp [ne_comm]
    have hDswap := hswap (fun e _ => edgeDelta μ R h e)
    have hAswap := hswap adjW
    have hWswap := hswap disjW
    have hR : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e,
          (h ^ 2 + h * (edgeDelta μ R h e + edgeDelta μ R h f)
            + (1 / 2) * (adjW e f + adjW f e)
            + (1 / 2) * (disjW e f + disjW f e)))
        = (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, h ^ 2)
          + h * ((∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, edgeDelta μ R h e)
            + (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, edgeDelta μ R h f))
          + (1 / 2) * ((∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, adjW e f)
            + (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, adjW f e))
          + (1 / 2) * ((∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, disjW e f)
            + (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, disjW f e)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hDswap2 : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, edgeDelta μ R h f)
        = ∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, edgeDelta μ R h e := hDswap
    rw [hR, hDswap2, hAswap, hWswap] at hstep1
    linarith only [hstep1]
  have hAcard : (allEdges k).card = Acoef k := by
    rw [card_allEdges]; unfold Acoef; exact Nat.choose_two_right k
  have hconst : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, h ^ 2)
      = 2 * (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2 := by
    have hinner : ∀ e ∈ allEdges k,
        (∑ f ∈ (allEdges k).erase e, h ^ 2) = ((Acoef k : ℝ) - 1) * h ^ 2 := by
      intro e he
      rw [Finset.sum_const, Finset.card_erase_of_mem he, hAcard, nsmul_eq_mul]
      have hA1 : 1 ≤ Acoef k := Acoef_pos hk
      rw [Nat.cast_sub hA1]; norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hAcard, nsmul_eq_mul]
    rw [Nat.cast_choose_two]
    ring
  have hlin : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, edgeDelta μ R h e)
      = ((Acoef k : ℝ) - 1) * totalDelta μ R h := by
    have hinner : ∀ e ∈ allEdges k,
        (∑ f ∈ (allEdges k).erase e, edgeDelta μ R h e)
          = ((Acoef k : ℝ) - 1) * edgeDelta μ R h e := by
      intro e he
      rw [Finset.sum_const, Finset.card_erase_of_mem he, hAcard, nsmul_eq_mul]
      have hA1 : 1 ≤ Acoef k := Acoef_pos hk
      rw [Nat.cast_sub hA1]; push_cast; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rfl
  have hadj_sum : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, adjW e f)
      = ((k : ℝ) - 2) * totalVe μ R h := by
    have hinner : ∀ e ∈ allEdges k,
        (∑ f ∈ (allEdges k).erase e, adjW e f) = ((k : ℝ) - 2) * edgeVe μ R h e := by
      intro e he
      have hne_out : e.out.1 ≠ e.out.2 := by
        have hout := sym2_out_eq e
        intro hEq
        rw [← hout, hEq] at he
        rw [mem_allEdges] at he
        exact he (by simp [Sym2.IsDiag])
      set u := e.out.1
      set v := e.out.2
      have he_eq : e = s(u, v) := (sym2_out_eq e).symm
      let Su : Finset (Sym2 (Fin k)) :=
        ((Finset.univ.erase u).erase v).image (fun w => s(u, w))
      let Sv : Finset (Sym2 (Fin k)) :=
        ((Finset.univ.erase u).erase v).image (fun w => s(v, w))
      have hdisj : Disjoint Su Sv := by
        apply Finset.disjoint_left.mpr
        intro f h1 h2
        rw [Finset.mem_image] at h1 h2
        obtain ⟨w1, hw1, rfl⟩ := h1
        obtain ⟨w2, hw2, heq⟩ := h2
        have hw1v : w1 ≠ v := (Finset.mem_erase.mp hw1).1
        have hw1u : w1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1).2).1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne_out h.symm
        · exact hw1v h.symm
      have hsub : Su ∪ Sv ⊆ (allEdges k).erase e := by
        intro f hf
        rcases Finset.mem_union.mp hf with h1 | h2
        · rw [Finset.mem_image] at h1
          obtain ⟨w, hw, rfl⟩ := h1
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hEq; rw [he_eq, Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
            · exact hwv h
            · exact hne_out h
          · rw [mem_allEdges]; simp [Sym2.IsDiag, hwu.symm]
        · rw [Finset.mem_image] at h2
          obtain ⟨w, hw, rfl⟩ := h2
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hEq; rw [he_eq, Sym2.eq_iff] at hEq
            rcases hEq with ⟨h, _⟩ | ⟨_, h⟩
            · exact hne_out h.symm
            · exact hwu h
          · rw [mem_allEdges]; simp [Sym2.IsDiag, hwv.symm]
      have hzero : ∀ f ∈ (allEdges k).erase e, f ∉ Su ∪ Sv → adjW e f = 0 := by
        intro f hf hnot
        have hef : f ≠ e := (Finset.mem_erase.mp hf).1
        have hfm : f ∈ allEdges k := (Finset.mem_erase.mp hf).2
        have hno : ¬ ∃ x, x ∈ e ∧ x ∈ f := by
          rintro ⟨x, hxe, hxf⟩
          rw [he_eq, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · have hout := sym2_out_eq f
            rw [← hout] at hxf
            simp only [Sym2.mem_iff] at hxf
            let w := if f.out.1 = u then f.out.2 else f.out.1
            have hf_eq : f = s(u, w) := by
              rw [← hout]; dsimp [w]
              rcases hxf with h1 | h1
              · rw [if_pos h1.symm, h1]
              · by_cases h2 : f.out.1 = u
                · rw [if_pos h2, h2, h1]
                · rw [if_neg h2, h1, Sym2.eq_swap]
            have hwu : w ≠ u := by
              intro hEq; rw [hf_eq, hEq] at hfm; rw [mem_allEdges] at hfm; exact hfm (by simp [Sym2.IsDiag])
            have hwv : w ≠ v := by
              intro hEq; apply hef; rw [hf_eq, he_eq, hEq]
            apply hnot
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩, hf_eq.symm⟩)
          · have hout := sym2_out_eq f
            rw [← hout] at hxf
            simp only [Sym2.mem_iff] at hxf
            let w := if f.out.1 = v then f.out.2 else f.out.1
            have hf_eq : f = s(v, w) := by
              rw [← hout]; dsimp [w]
              rcases hxf with h1 | h1
              · rw [if_pos h1.symm, h1]
              · by_cases h2 : f.out.1 = v
                · rw [if_pos h2, h2, h1]
                · rw [if_neg h2, h1, Sym2.eq_swap]
            have hwv : w ≠ v := by
              intro hEq; rw [hf_eq, hEq] at hfm; rw [mem_allEdges] at hfm; exact hfm (by simp [Sym2.IsDiag])
            have hwu : w ≠ u := by
              intro hEq; apply hef; rw [hf_eq, he_eq, hEq, Sym2.eq_swap]
            apply hnot
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩, hf_eq.symm⟩)
        simp [adjW, hno]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
      have hcardW : ((Finset.univ.erase u).erase v : Finset (Fin k)).card = k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_out.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        omega
      have hSu : ∑ f ∈ Su, adjW e f =
          ((k : ℝ) - 2) * expectColor μ (fun a => (symFcond μ R u v u a - h) ^ 2) := by
        have hconst : ∀ f ∈ Su, adjW e f =
            expectColor μ (fun a => (symFcond μ R u v u a - h) ^ 2) := by
          intro f hf
          rw [Finset.mem_image] at hf
          obtain ⟨w, hw, rfl⟩ := hf
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hsh : ∃ x, x ∈ e ∧ x ∈ s(u, w) := ⟨u, by rw [he_eq]; simp, by simp⟩
          have hch : Classical.choose hsh = u := by
            have hspec := Classical.choose_spec hsh
            have h1 : Classical.choose hsh = u ∨ Classical.choose hsh = v := by
              have hmem : Classical.choose hsh ∈ s(u, v) := he_eq ▸ hspec.1
              exact Sym2.mem_iff.mp hmem
            have h2 : Classical.choose hsh = u ∨ Classical.choose hsh = w :=
              Sym2.mem_iff.mp hspec.2
            rcases h1 with hx | hx
            · exact hx
            · rcases h2 with hy | hy
              · exact hy
              · exact absurd (hx.symm.trans hy).symm hwv
          dsimp only [adjW]
          rw [dif_pos hsh, hch, if_pos (rfl : e.out.1 = u)]
        have hcardSu : Su.card = k - 2 := by
          dsimp [Su]
          rw [Finset.card_image_of_injOn]
          · exact hcardW
          · intro w1 hw1 w2 hw2 hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hw2).2).1
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcardSu, nsmul_eq_mul, Nat.cast_sub hk]
        push_cast; rfl
      have hSv : ∑ f ∈ Sv, adjW e f =
          ((k : ℝ) - 2) * expectColor μ (fun a => (symFcond μ R u v v a - h) ^ 2) := by
        have hconst : ∀ f ∈ Sv, adjW e f =
            expectColor μ (fun a => (symFcond μ R u v v a - h) ^ 2) := by
          intro f hf
          rw [Finset.mem_image] at hf
          obtain ⟨w, hw, rfl⟩ := hf
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have hsh : ∃ x, x ∈ e ∧ x ∈ s(v, w) := ⟨v, by rw [he_eq]; simp, by simp⟩
          have hch : Classical.choose hsh = v := by
            have hspec := Classical.choose_spec hsh
            have h1 : Classical.choose hsh = u ∨ Classical.choose hsh = v := by
              have hmem : Classical.choose hsh ∈ s(u, v) := he_eq ▸ hspec.1
              exact Sym2.mem_iff.mp hmem
            have h2 : Classical.choose hsh = v ∨ Classical.choose hsh = w :=
              Sym2.mem_iff.mp hspec.2
            rcases h1 with hx | hx
            · rcases h2 with hy | hy
              · exact hy
              · exact absurd (hx.symm.trans hy).symm hwu
            · exact hx
          dsimp only [adjW]
          rw [dif_pos hsh, hch, if_neg hne_out]
          congr 1; funext a; rw [symFcond_comm]
        have hcardSv : Sv.card = k - 2 := by
          dsimp [Sv]
          rw [Finset.card_image_of_injOn]
          · exact hcardW
          · intro w1 hw1 w2 hw2 hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h.symm (Finset.mem_erase.mp hw2).1
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcardSv, nsmul_eq_mul, Nat.cast_sub hk]
        push_cast; rfl
      rw [hSu, hSv, ← mul_add, he_eq, edgeVe_eq_sum_symFcond R h hne_out]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rfl
  have hdisj_sum : (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, disjW e f)
      ≤ ((Nat.choose (k - 2) 2 : ℝ) / 2) * totalVe μ R h := by
    have hinner : ∀ e ∈ allEdges k,
        (∑ f ∈ (allEdges k).erase e, disjW e f)
          ≤ ((Nat.choose (k - 2) 2 : ℝ) / 2) * edgeVe μ R h e := by
      intro e he
      set u := e.out.1
      set v := e.out.2
      have hne_out : u ≠ v := by
        intro hEq; have hm := he; rw [← sym2_out_eq e, show e.out.1 = u from rfl,
          show e.out.2 = v from rfl, hEq] at hm
        rw [mem_allEdges] at hm; exact hm (by simp [Sym2.IsDiag])
      have he_eq : e = s(u, v) := (sym2_out_eq e).symm
      let W : Finset (Fin k) := (Finset.univ.erase u).erase v
      let D : Finset (Sym2 (Fin k)) := (W.powersetCard 2).image (fun s =>
        if hs : s.card = 2 then s(Classical.choose (Finset.card_eq_two.mp hs),
          Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hs))) else s(u, u))
      have hfilt : ((allEdges k).erase e).filter (fun f => ¬ ∃ x, x ∈ e ∧ x ∈ f) ⊆ D := by
        intro f hf
        have hfm : f ∈ allEdges k := (Finset.mem_erase.mp (Finset.mem_filter.mp hf).1).2
        have hno : ¬ ∃ x, x ∈ e ∧ x ∈ f := (Finset.mem_filter.mp hf).2
        set p := f.out.1
        set q := f.out.2
        have hpq : p ≠ q := by
          intro hEq; have hm := hfm; rw [← sym2_out_eq f, show f.out.1 = p from rfl,
            show f.out.2 = q from rfl, hEq] at hm
          rw [mem_allEdges] at hm; exact hm (by simp [Sym2.IsDiag])
        have hpu : p ≠ u := by intro hEq; apply hno; exact ⟨u, by rw [he_eq]; simp, by rw [← sym2_out_eq f, show f.out.1 = p from rfl, ← hEq]; simp⟩
        have hpv : p ≠ v := by intro hEq; apply hno; exact ⟨v, by rw [he_eq]; simp, by rw [← sym2_out_eq f, show f.out.1 = p from rfl, ← hEq]; simp⟩
        have hqu : q ≠ u := by intro hEq; apply hno; exact ⟨u, by rw [he_eq]; simp, by rw [← sym2_out_eq f, show f.out.2 = q from rfl, ← hEq]; simp⟩
        have hqv : q ≠ v := by intro hEq; apply hno; exact ⟨v, by rw [he_eq]; simp, by rw [← sym2_out_eq f, show f.out.2 = q from rfl, ← hEq]; simp⟩
        refine Finset.mem_image.mpr ⟨{p, q}, ?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨?_, Finset.card_pair hpq⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;>
            exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩⟩
        · have hs : ({p, q} : Finset (Fin k)).card = 2 := Finset.card_pair hpq
          rw [dif_pos hs]
          set a := Classical.choose (Finset.card_eq_two.mp hs)
          set b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hs))
          have hspec := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hs))
          have hab : a ≠ b := hspec.1
          have hpair : ({p, q} : Finset (Fin k)) = {a, b} := hspec.2
          rw [← sym2_out_eq f]
          have ha : a = p ∨ a = q := by
            have : a ∈ ({p, q} : Finset (Fin k)) := by rw [hpair]; simp
            simpa using this
          have hb : b = p ∨ b = q := by
            have : b ∈ ({p, q} : Finset (Fin k)) := by rw [hpair]; simp
            simpa using this
          change s(a, b) = s(p, q)
          rcases ha with ha1 | ha1 <;> rcases hb with hb1 | hb1
          · exact absurd (ha1.trans hb1.symm) hab
          · rw [ha1, hb1]
          · rw [ha1, hb1, Sym2.eq_swap]
          · exact absurd (ha1.trans hb1.symm) hab
      have hcardD : D.card ≤ Nat.choose (k - 2) 2 := by
        calc D.card ≤ (W.powersetCard 2).card := Finset.card_image_le
          _ = Nat.choose W.card 2 := Finset.card_powersetCard 2 W
          _ = Nat.choose (k - 2) 2 := by
              congr 1
              dsimp [W]
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_out.symm, Finset.mem_univ v⟩),
                Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
              omega
      have hcardF : (((allEdges k).erase e).filter (fun f => ¬ ∃ x, x ∈ e ∧ x ∈ f)).card
          ≤ Nat.choose (k - 2) 2 :=
        le_trans (Finset.card_le_card hfilt) hcardD
      have hsum_eq : (∑ f ∈ (allEdges k).erase e, disjW e f)
          = ((((allEdges k).erase e).filter (fun f => ¬ ∃ x, x ∈ e ∧ x ∈ f)).card : ℝ)
            * (edgeDelta μ R h e) ^ 2 := by
        have hrew : (∑ f ∈ (allEdges k).erase e, disjW e f)
            = ∑ f ∈ ((allEdges k).erase e).filter (fun f => ¬ ∃ x, x ∈ e ∧ x ∈ f),
                (edgeDelta μ R h e) ^ 2 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro f _
          dsimp [disjW]
          by_cases hsh : ∃ v, v ∈ e ∧ v ∈ f <;> simp [hsh]
        rw [hrew, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have h1 : ((((allEdges k).erase e).filter (fun f => ¬ ∃ x, x ∈ e ∧ x ∈ f)).card : ℝ)
          * (edgeDelta μ R h e) ^ 2
          ≤ (Nat.choose (k - 2) 2 : ℝ) * (edgeDelta μ R h e) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (sq_nonneg _)
      have hed : (edgeDelta μ R h e) ^ 2 ≤ edgeVe μ R h e / 2 := by
        rw [he_eq]
        exact edgeDelta_sq_le_half_edgeVe hμ R h hne_out
      have h2 := mul_le_mul_of_nonneg_left hed
        (Nat.cast_nonneg (Nat.choose (k - 2) 2))
      linarith only [h1, h2]
    have := Finset.sum_le_sum hinner
    rw [← Finset.mul_sum] at this
    exact this
  have hlin2 : 2 * h * (∑ e ∈ allEdges k, ∑ f ∈ (allEdges k).erase e, edgeDelta μ R h e)
      = 2 * h * (((Acoef k : ℝ) - 1) * totalDelta μ R h) := by
    rw [hlin]
  have hcomb :
      (2 * (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2
        + 2 * h * (((Acoef k : ℝ) - 1) * totalDelta μ R h)
        + ((k : ℝ) - 2) * totalVe μ R h
        + ((Nat.choose (k - 2) 2 : ℝ) / 2) * totalVe μ R h) / 2
      = (Nat.choose (Acoef k) 2 : ℝ) * h ^ 2
        + ((Acoef k : ℝ) - 1) * h * totalDelta μ R h
        + (((k : ℝ) - 2) / 2 + (Nat.choose (k - 2) 2 : ℝ) / 4) * totalVe μ R h := by
    ring
  linarith only [hdouble, hsum_bound, hconst, hlin2, hadj_sum, hdisj_sum, hcomb]

end TwoEdgeSharp

/-! ### Section 3: Reusable palette setup -/

/-- Shared reduction from a putative counterexample palette `P` with `B_k(q) < P.density`
to a maximizing measure `μ` satisfying all Section 3/4 hypotheses. -/
lemma admissible_palette_setup {k q : ℕ} (hk : 4 ≤ k) (hq : 0 < q)
    {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (F : SimpleGraph β) (hcol : F.Colorable (q + 1))
    {c : ℕ} (hc : 1 ≤ c) (P : Palette k (Fin c))
    (hP : Admissible P (suspension F k))
    (hlt : Bk k q < P.density)
    (hBk_low : 1 - Bk k q ≤ (Acoef k : ℝ) * (q : ℝ)⁻¹)
    (hLq : Lk k ≤ (q : ℝ)) :
    ∃ (μ : Fin c → ℝ) (M : ℝ),
      IsProbability μ ∧
      AuxLoopless (by omega : 0 < k) (projectionRelations P) ∧
      AuxTFree (by omega : 0 < k) (projectionRelations P) (q + 1) ∧
      M = (k : ℝ) * (1 - eventProb μ (GoodWord (projectionRelations P))) ∧
      0 ≤ M ∧
      M ≤ Lk k * (q : ℝ)⁻¹ ∧
      M ≤ 1 ∧
      (q : ℝ)⁻¹ ≤ M ∧
      (∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : Fin c,
        μ a ≠ 0 → fcond μ (projectionRelations P) i j v a ≤ M) ∧
      0 ≤ totalDelta μ (projectionRelations P) (q : ℝ)⁻¹ ∧
      totalVe μ (projectionRelations P) (q : ℝ)⁻¹
        ≤ ck k * M * totalDelta μ (projectionRelations P) (q : ℝ)⁻¹ ∧
      Bk k q < eventProb μ (GoodWord (projectionRelations P)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  haveI : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  let R : PairRelations k (Fin c) := projectionRelations P
  have hloop : AuxLoopless (by omega : 0 < k) R :=
    auxLoopless_of_admissible (by omega : 0 < k) P F hP
  have hTfree : AuxTFree (by omega : 0 < k) R (q + 1) :=
    auxTFree_of_admissible (by omega : 2 ≤ k) P F hP hcol
  obtain ⟨μ, hμ, hmax, hfcond⟩ := weights_bound_exists (by omega : 0 < k) R
  have hd_eq : weightedDensity μ (closurePalette R) = eventProb μ (GoodWord R) :=
    weightedDensity_closurePalette_eq_eventProb μ R
  let unif : Fin c → ℝ := fun _ => (c : ℝ)⁻¹
  have hunif : IsProbability unif := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg c), ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    exact mul_inv_cancel₀ hcR
  have hP_le_d : P.density ≤ eventProb μ (GoodWord R) := by
    calc P.density = weightedDensity unif P := (weightedDensity_uniform P).symm
      _ ≤ weightedDensity unif (closurePalette R) := by
          unfold weightedDensity
          apply Finset.sum_le_sum_of_subset_of_nonneg (allowed_subset_pairClosurePalette P)
          intro w _ _
          exact wordWeight_nonneg hunif.1 w
      _ ≤ weightedDensity μ (closurePalette R) := hmax unif hunif
      _ = eventProb μ (GoodWord R) := hd_eq
  have hBk_lt_d : Bk k q < eventProb μ (GoodWord R) := lt_of_lt_of_le hlt hP_le_d
  set M : ℝ := (k : ℝ) * (1 - eventProb μ (GoodWord R)) with hM_def
  have hM0 : 0 ≤ M :=
    mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (eventProb_le_one hμ (GoodWord R)))
  have h1d_le : 1 - eventProb μ (GoodWord R) ≤ (Acoef k : ℝ) * (q : ℝ)⁻¹ :=
    le_trans (by linarith : 1 - eventProb μ (GoodWord R) ≤ 1 - Bk k q) hBk_low
  have hMle : M ≤ Lk k * (q : ℝ)⁻¹ := by
    rw [hM_def]; unfold Lk
    calc (k : ℝ) * (1 - eventProb μ (GoodWord R))
        ≤ (k : ℝ) * ((Acoef k : ℝ) * (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left h1d_le (Nat.cast_nonneg k)
      _ = (k : ℝ) * (Acoef k : ℝ) * (q : ℝ)⁻¹ := by ring
  have hM1 : M ≤ 1 := by
    have hLq_inv : Lk k * (q : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hqR]; linarith
    exact le_trans hMle hLq_inv
  have hfcond' : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : Fin c,
      μ a ≠ 0 → fcond μ R i j v a ≤ M :=
    fun i j v hij hv a ha => hfcond i j v a hij hv ha
  have hhM : (q : ℝ)⁻¹ ≤ M := by
    have hinv := inv_q_le_one_sub_eventProb hk hq hμ R hloop hTfree hM0 hfcond'
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h1d0 : 0 ≤ 1 - eventProb μ (GoodWord R) :=
      sub_nonneg.mpr (eventProb_le_one hμ (GoodWord R))
    calc (q : ℝ)⁻¹ ≤ 1 - eventProb μ (GoodWord R) := hinv
      _ = 1 * (1 - eventProb μ (GoodWord R)) := by ring
      _ ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R)) :=
        mul_le_mul_of_nonneg_right hk1 h1d0
  have hA0 : 0 ≤ layerA0 (by omega : 0 < k) μ R (q : ℝ)⁻¹ :=
    layerA0_nonneg (by omega : 0 < k) (by omega : 2 ≤ k) hq hμ R hloop hTfree
      hM0 hfcond' rfl
  have hA0_le : layerA0 (by omega : 0 < k) μ R (q : ℝ)⁻¹
      ≤ 2 * layerT (by omega : 0 < k) μ R (q : ℝ)⁻¹ :=
    layerA0_le_two_mul_layerT (by omega : 0 < k) (by omega : 2 ≤ k) hq hμ R hloop hTfree rfl
  have hlayerT : layerT (by omega : 0 < k) μ R (q : ℝ)⁻¹ = totalDelta μ R (q : ℝ)⁻¹ :=
    layerT_eq_totalDelta (by omega : 0 < k) μ R (q : ℝ)⁻¹
  have ht : 0 ≤ totalDelta μ R (q : ℝ)⁻¹ := by linarith
  have hv := variance_bound_totalVe (by omega : 3 ≤ k) hq hμ R hloop hTfree hM0 hfcond'
  exact ⟨μ, M, hμ, hloop, hTfree, hM_def, hM0, hMle, hM1, hhM, hfcond', ht, hv, hBk_lt_d⟩

/-! ### Section 4: Per-rank symmetry identity for `spanningAverageError` -/

lemma sum_spanningAverageError_rank_eq {k r : ℕ} (hk : 4 ≤ k) (hr2 : 2 ≤ r)
    {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations k γ) (M h : ℝ) :
    (∑ T ∈ (allEdges k).powerset.filter (fun (T : Finset (Sym2 (Fin k))) =>
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
          graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = r),
      spanningAverageError μ R (M := M) (h := h)
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
      = ((Acoef k : ℝ)⁻¹ * (nkr k r : ℝ) * (r : ℝ) * cr r * M ^ (r - 2))
        * totalVe μ R h := by
  let S_r : Finset (Finset (Sym2 (Fin k))) :=
    (allEdges k).powerset.filter (fun (T : Finset (Sym2 (Fin k))) =>
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = r)
  let c_r : Sym2 (Fin k) → ℝ := fun e =>
    ∑ T ∈ S_r, spanningErrorWeight M h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e
  have hLHS : (∑ T ∈ S_r, spanningAverageError μ R (M := M) (h := h)
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
      = ∑ e ∈ allEdges k, c_r e * edgeVe μ R h e := by
    calc (∑ T ∈ S_r, spanningAverageError μ R (M := M) (h := h)
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))))
        = ∑ T ∈ S_r, ∑ e ∈ allEdges k,
            spanningErrorWeight M h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e
              * edgeVe μ R h e := by
            apply Finset.sum_congr rfl
            intro T _
            exact spanningAverageError_eq_sum_spanningErrorWeight R M h _
      _ = ∑ e ∈ allEdges k, ∑ T ∈ S_r,
            spanningErrorWeight M h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e
              * edgeVe μ R h e := Finset.sum_comm
      _ = ∑ e ∈ allEdges k, c_r e * edgeVe μ R h e := by
            apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_mul]
  have hperm : ∀ (σ : Equiv.Perm (Fin k)) (e : Sym2 (Fin k)),
      c_r (Sym2.map σ e) = c_r e := by
    intro σ e
    have hcomp : ∀ x : Sym2 (Fin k), Sym2.map σ (Sym2.map σ.symm x) = x := by
      intro x
      induction x using Sym2.ind with | _ a b => simp
    have hcomp' : ∀ x : Sym2 (Fin k), Sym2.map σ.symm (Sym2.map σ x) = x := by
      intro x
      induction x using Sym2.ind with | _ a b => simp
    dsimp [c_r]
    apply Finset.sum_bij (fun T _ => T.image (Sym2.map σ.symm))
    · intro T hT
      have hT' := Finset.mem_filter.mp hT
      have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp hT'.1
      have hG := fromEdgeSet_image_perm T hTsub σ.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact (mem_allEdges_sym2_map_iff y σ.symm).mpr (hTsub hy)
      · rw [hG]; exact (isBipartite_map_perm_iff _ σ.symm).mpr hT'.2.1
      · rw [hG, graphRank_map_perm]; exact hT'.2.2
    · intro T1 _ T2 _ hEq
      have h1 : (T1.image (Sym2.map σ.symm)).image (Sym2.map σ) = T1 := by
        ext x; simp [hcomp, hcomp']
      have h2 : (T2.image (Sym2.map σ.symm)).image (Sym2.map σ) = T2 := by
        ext x; simp [hcomp, hcomp']
      rw [← h1, ← h2, hEq]
    · intro U hU
      have hU' := Finset.mem_filter.mp hU
      have hUsub : U ⊆ allEdges k := Finset.mem_powerset.mp hU'.1
      refine ⟨U.image (Sym2.map σ), ?_, by ext x; simp [hcomp, hcomp']⟩
      have hG := fromEdgeSet_image_perm U hUsub σ
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact (mem_allEdges_sym2_map_iff y σ).mpr (hUsub hy)
      · rw [hG]; exact (isBipartite_map_perm_iff _ σ).mpr hU'.2.1
      · rw [hG, graphRank_map_perm]; exact hU'.2.2
    · intro T hT
      have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      let U : Finset (Sym2 (Fin k)) := T.image (Sym2.map σ.symm)
      have hUsub : U ⊆ allEdges k := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact (mem_allEdges_sym2_map_iff y σ.symm).mpr (hTsub hy)
      have hG : SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
          = (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).map σ := by
        have h1 : U.image (Sym2.map σ) = T := by ext x; simp [U, hcomp, hcomp']
        rw [← h1]
        exact fromEdgeSet_image_perm U hUsub σ
      have hrank := graphRank_map_perm (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ
      have hdcard := spanningForests_card_map_perm
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ
      have hsum := sum_spanningForests_indicator_map_perm
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ e
      unfold spanningErrorWeight
      rw [hG, hrank, hdcard, hsum]
  have hconst : ∀ {e e' : Sym2 (Fin k)}, e ∈ allEdges k → e' ∈ allEdges k →
      c_r e = c_r e' := by
    intro e e' he he'
    obtain ⟨σ, hσ⟩ := exists_perm_sym2_map_of_mem he he'
    simpa [hσ] using (hperm σ e).symm
  have hsum_c : (∑ e ∈ allEdges k, c_r e)
      = (nkr k r : ℝ) * (r : ℝ) * cr r * M ^ (r - 2) := by
    dsimp [c_r]
    rw [Finset.sum_comm]
    have hpt : ∀ T ∈ S_r,
        (∑ e ∈ allEdges k,
          spanningErrorWeight M h (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e)
        = (r : ℝ) * cr r * M ^ (r - 2) := by
      intro T hT
      have hrT : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = r :=
        (Finset.mem_filter.mp hT).2.2
      rw [sum_spanningErrorWeight_eq, hrT, if_pos hr2]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, card_bip_rank_subsets]
    ring
  let e0 : Sym2 (Fin k) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have he0 : e0 ∈ allEdges k := by
    rw [mem_allEdges]; simp [e0, Sym2.mk_isDiag_iff]
  have hsum_c2 : (∑ e ∈ allEdges k, c_r e) = (Acoef k : ℝ) * c_r e0 := by
    rw [Finset.sum_congr rfl (fun e he => hconst he he0), Finset.sum_const, nsmul_eq_mul]
    have hchoose : Nat.choose k 2 = Acoef k := by unfold Acoef; exact Nat.choose_two_right k
    rw [card_allEdges, hchoose]
  have hApos : (0 : ℝ) < (Acoef k : ℝ) := by exact_mod_cast Acoef_pos (by omega : 2 ≤ k)
  have hce0 : c_r e0 = (Acoef k : ℝ)⁻¹ * (nkr k r : ℝ) * (r : ℝ) * cr r * M ^ (r - 2) := by
    have hprod := hsum_c2.symm.trans hsum_c
    field_simp [ne_of_gt hApos] at hprod ⊢
    linarith
  rw [hLHS]
  calc (∑ e ∈ allEdges k, c_r e * edgeVe μ R h e)
      = ∑ e ∈ allEdges k, c_r e0 * edgeVe μ R h e := by
          apply Finset.sum_congr rfl; intro e he; rw [hconst he he0]
    _ = c_r e0 * totalVe μ R h := by rw [totalVe, Finset.mul_sum]
    _ = ((Acoef k : ℝ)⁻¹ * (nkr k r : ℝ) * (r : ℝ) * cr r * M ^ (r - 2))
          * totalVe μ R h := by rw [hce0]

end UniformTuran
