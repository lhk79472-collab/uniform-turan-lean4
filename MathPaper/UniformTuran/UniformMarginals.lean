import MathPaper.UniformTuran.WindowGluing
import MathPaper.UniformTuran.Section7LocalMain
import MathPaper.UniformTuran.StandardTemplateGk
import MathPaper.UniformTuran.MarginalCorrection
import MathPaper.UniformTuran.EvenConstruction
import MathPaper.UniformTuran.BipRankBound
import MathPaper.UniformTuran.ForestFunctionalExpansion
import MathPaper.UniformTuran.Section5DefectBound
import MathPaper.UniformTuran.OddWeightOpt

/-!
# Corollary `cor:unimarg`: laws with uniform one-dimensional marginals

For fixed `k = m + 1 ≥ 4` and all sufficiently large `q`, the maximum of
`eventProb μ (GoodWord (R_id m q))` over all label laws `μ` on `Fin m → Fin q`
with uniform one-dimensional marginals is `Bk (m + 1) q` for even `q` and
`Gk (m + 1) q 1` for odd `q`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Exact closure bound for uniform label laws -/

lemma fcond_R_id_of_uniform {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ)
    {i j v : Fin (m + 1)} (hij : i < j) (hv : v = i ∨ v = j)
    {a : Fin m → Fin q} (ha : μ a ≠ 0) :
    fcond μ (R_id m q) i j v a = (q : ℝ)⁻¹ := by
  have hij' : i.val < j.val := hij
  unfold fcond condProb
  rw [ite_eq_right ha]
  rcases hv with rfl | rfl
  · rw [condWeight_bad_left μ hμ.1.2 (R_id m q) (ne_of_lt hij) a]
    have hrew : (∑ y : Fin m → Fin q, μ y * if (a, y) ∈ R_id m q v j then (0 : ℝ) else 1)
        = labelMarginal μ ⟨v.val, by omega⟩ (a ⟨j.val - 1, by omega⟩) := by
      unfold labelMarginal
      apply Finset.sum_congr rfl; intro y _
      have hiff : (a, y) ∈ R_id m q v j ↔
          y ⟨v.val, by omega⟩ ≠ a ⟨j.val - 1, by omega⟩ := by
        rw [R_id, mem_rowGaugePairRelations_iff _ v j hij']
        simp
      by_cases h : y ⟨v.val, by omega⟩ = a ⟨j.val - 1, by omega⟩
      · have hnot : (a, y) ∉ R_id m q v j := by rw [hiff]; exact not_not.mpr h
        rw [ite_eq_right hnot, ite_eq_left h, mul_one]
      · have hmem : (a, y) ∈ R_id m q v j := (hiff.mpr h)
        rw [ite_eq_left hmem, ite_eq_right h, mul_zero]
    rw [hrew, hμ.2, one_div]
  · rw [condWeight_bad_right μ hμ.1.2 (R_id m q) (ne_of_lt hij) a]
    have hrew : (∑ x : Fin m → Fin q, μ x * if (x, a) ∈ R_id m q i v then (0 : ℝ) else 1)
        = labelMarginal μ ⟨v.val - 1, by omega⟩ (a ⟨i.val, by omega⟩) := by
      unfold labelMarginal
      apply Finset.sum_congr rfl; intro x _
      have hiff : (x, a) ∈ R_id m q i v ↔
          a ⟨i.val, by omega⟩ ≠ x ⟨v.val - 1, by omega⟩ := by
        rw [R_id, mem_rowGaugePairRelations_iff _ i v hij']
        simp
      by_cases h : x ⟨v.val - 1, by omega⟩ = a ⟨i.val, by omega⟩
      · have hnot : (x, a) ∉ R_id m q i v := by rw [hiff]; exact not_not.mpr h.symm
        rw [ite_eq_right hnot, ite_eq_left h, mul_one]
      · have hmem : (x, a) ∈ R_id m q i v := hiff.mpr (Ne.symm h)
        rw [ite_eq_left hmem, ite_eq_right h, mul_zero]
    rw [hrew, hμ.2, one_div]

lemma delta_R_id_of_uniform {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ)
    {i j : Fin (m + 1)} (hij : i < j) :
    delta μ (R_id m q) i j = (q : ℝ)⁻¹ := by
  have h := delta_sub_eq_expect_fcond_sub hμ.1 (R_id m q) i j i (q : ℝ)⁻¹
  have hz : expectColor μ (fun a => fcond μ (R_id m q) i j i a - (q : ℝ)⁻¹) = 0 := by
    unfold expectColor
    apply Finset.sum_eq_zero; intro a _
    by_cases ha : μ a = 0
    · simp [ha]
    · dsimp only
      rw [fcond_R_id_of_uniform hq hμ hij (Or.inl rfl) ha, sub_self, mul_zero]
  rw [hz] at h
  linarith

/-- For any probability measure and relations whose conditional bad probabilities
are identically `h` on the support, `forestFunctional μ R = bk k h`. -/
lemma forestFunctional_eq_bk_of_fcond_eq {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    [Nonempty γ] (hk : 4 ≤ k) {μ : γ → ℝ} (hμ : IsProbability μ)
    {R : PairRelations k γ} {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hf : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a = h) :
    forestFunctional μ R = bk k h := by
  have hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x :=
    fun x hx => bk_eq_bipPolynomial_of_pos hx
  have hmain := hmain_of_polynomial hk (μ := μ) R h hh0 hpoly
  have herror := herror_bound (μ := μ) hk R h h
  have hfunc := functional_expansion_of_sum_identities hμ R hh0.le hh0.le hh1 le_rfl
    (fun i j v hij hv a ha => (hf i j v hij hv a ha).le) hmain herror
  have htd : totalDelta μ R h = 0 := by
    unfold totalDelta
    apply Finset.sum_eq_zero; intro e he
    induction e using Sym2.ind with
    | mk i j =>
      have hne : i ≠ j := by
        have h' := (mem_allEdges (k := k) (e := s(i, j))).mp he
        simpa [Sym2.mk_isDiag_iff] using h'
      have hdel : ∀ (a b : Fin k), a < b → Delta μ R h a b = 0 := fun a b hab => by
        have hd := delta_sub_eq_expect_fcond_sub hμ R a b a h
        unfold Delta
        rw [hd]
        unfold expectColor
        apply Finset.sum_eq_zero; intro x _
        by_cases hx : μ x = 0
        · simp [hx]
        · dsimp only
          rw [hf a b a hab (Or.inl rfl) x hx, sub_self, mul_zero]
      unfold edgeDelta
      rcases lt_or_gt_of_ne hne with hij | hji
      · simp only [Sym2.lift_mk, ite_eq_left hij, hdel i j hij]
      · simp only [Sym2.lift_mk, ite_eq_right (not_lt.mpr hji.le), hdel j i hji]
  have htv : totalVe μ R h = 0 := by
    unfold totalVe
    apply Finset.sum_eq_zero; intro e he
    induction e using Sym2.ind with
    | mk i j =>
      have hne : i ≠ j := by
        have h' := (mem_allEdges (k := k) (e := s(i, j))).mp he
        simpa [Sym2.mk_isDiag_iff] using h'
      have hve : ∀ (a b : Fin k), a < b → Ve μ R h a b = 0 := fun a b hab => by
        unfold Ve
        have h1 : expectColor μ (fun x => (fcond μ R a b a x - h) ^ 2) = 0 := by
          unfold expectColor; apply Finset.sum_eq_zero; intro x _
          by_cases hx : μ x = 0 <;> [simp [hx]; simp [hf a b a hab (Or.inl rfl) x hx]]
        have h2 : expectColor μ (fun x => (fcond μ R a b b x - h) ^ 2) = 0 := by
          unfold expectColor; apply Finset.sum_eq_zero; intro x _
          by_cases hx : μ x = 0 <;> [simp [hx]; simp [hf a b b hab (Or.inr rfl) x hx]]
        linarith
      unfold edgeVe
      rcases lt_or_gt_of_ne hne with hij | hji
      · simp only [Sym2.lift_mk, ite_eq_left hij, hve i j hij]
      · simp only [Sym2.lift_mk, ite_eq_right (not_lt.mpr hji.le), hve j i hji]
  rw [htd, htv, mul_zero, mul_zero, sub_zero] at hfunc
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hfunc)

/-- Exact closure inequality for any uniform label law on `Fin m → Fin q`. -/
theorem closure_uniform_R_id {m q : ℕ} (hm : 3 ≤ m) (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) :
    eventProb μ (GoodWord (R_id m q))
      ≤ Bk (m + 1) q
        - (1 - Nk (m + 1) * (q : ℝ)⁻¹) * tau μ (R_id m q)
        - (1 - 8 * Nk (m + 1) * (q : ℝ)⁻¹) * omega μ (R_id m q) := by
  haveI : Nonempty (Fin m → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hh0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqR
  have hh1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have hf : ∀ (i j v : Fin (m + 1)), i < j → (v = i ∨ v = j) → ∀ a : Fin m → Fin q,
      μ a ≠ 0 → fcond μ (R_id m q) i j v a = (q : ℝ)⁻¹ :=
    fun _ _ _ hij hv _ ha => fcond_R_id_of_uniform hq hμ hij hv ha
  have hcl := closure_master hμ.1 (R := R_id m q) (M := (q : ℝ)⁻¹) hh0.le hh1
    (fun i j v hij hv a ha => (hf i j v hij hv a ha).le)
  rw [forestFunctional_eq_bk_of_fcond_eq (by omega) hμ.1 hh0 hh1 hf] at hcl
  exact hcl

/-! ### Section 2: Attainment helpers (even and odd) -/

private lemma gaugeLaw_inv_cancel {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) :
    gaugeLaw P (gaugeLaw (fun s => (P s)⁻¹) μ) = μ := by
  funext x
  simp [gaugeLaw]

private lemma constantRowLaw_uniform_isUniformLabelLaw {m q : ℕ} (hq : 0 < q) :
    IsUniformLabelLaw q (constantRowLaw (m := m) (fun _ : Fin q => (q : ℝ)⁻¹)) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨isLabelLaw_constantRowLaw (fun _ => by positivity) ?_, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR]
  · intro s a
    unfold labelMarginal constantRowLaw
    rw [Finset.sum_eq_single (fun _ : Fin m => a)]
    · simp only [if_pos rfl]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (h s).symm)]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro x _ hx
      split_ifs with hxa
      · apply Finset.sum_eq_zero; intro b _
        split_ifs with hb
        · exfalso; apply hx; funext t; rw [hb t, ← hb s, hxa]
        · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma gaugeLaw_isUniformLabelLaw {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) :
    IsUniformLabelLaw q (gaugeLaw P μ) :=
  ⟨gaugeLaw_isLabelLaw P hμ.1, fun s a => by
    rw [labelMarginal_gaugeLaw]; exact hμ.2 s (P s a)⟩

private lemma exists_uniform_eq_Bk_of_even {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hEven : Even q) (hkq : 2 * (m + 1) ≤ q) :
    ∃ μ : (Fin m → Fin q) → ℝ,
      IsUniformLabelLaw q μ ∧ eventProb μ (GoodWord (R_id m q)) = Bk (m + 1) q := by
  obtain ⟨p, hp_inv, hp_fp⟩ := exists_fixedPointFree_involutive_of_even hEven
  let pPerm : Equiv.Perm (Fin q) := ⟨p, p, hp_inv, hp_inv⟩
  let P : Fin m → Equiv.Perm (Fin q) := fun s => pPerm ^ s.val
  let unif : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
  let μ0 : (Fin m → Fin q) → ℝ := constantRowLaw (m := m) unif
  let μ : (Fin m → Fin q) → ℝ := gaugeLaw (fun s => (P s)⁻¹) μ0
  refine ⟨μ, gaugeLaw_isUniformLabelLaw _ (constantRowLaw_uniform_isUniformLabelLaw hq), ?_⟩
  rw [← rowGaugeDensity_gaugeLaw P μ, gaugeLaw_inv_cancel]
  -- Show `rowGaugeDensity P μ0 = (labelPalette (m+1) q (fun s => p^[s])).density`.
  have hd_eq : rowGaugeDensity P μ0 = ((pAvoidWords p (m + 1)).card : ℝ) / (q : ℝ) ^ (m + 1) := by
    have hconst : rowGaugeDensity P μ0
        = ∑ a : Fin (m + 1) → Fin q,
            if rowGaugeConstGood P a then ((q : ℝ)⁻¹) ^ (m + 1) else 0 := by
      rw [rowGaugeDensity_constantRowLaw hm P unif]
      apply Finset.sum_congr rfl; intro a _
      simp [unif, Finset.prod_const]
    rw [hconst, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hinv_eq : pPerm⁻¹ = pPerm := Equiv.ext fun x =>
      pPerm.symm_apply_eq.mpr (hp_inv x).symm
    have hcov_iff : ∀ (a : Fin (m + 1) → Fin q) (i j : Fin (m + 1)), i.val < j.val →
        (a j = ((pPerm ^ i.val)⁻¹ * pPerm ^ (j.val - 1)) (a i)
          ↔ (pPerm ^ j.val)⁻¹ (a j) = p ((pPerm ^ i.val)⁻¹ (a i))) := by
      intro a i j hij
      have hcomm : pPerm ^ (j.val - 1) * pPerm ^ i.val = pPerm ^ i.val * pPerm ^ (j.val - 1) := by
        rw [← pow_add, ← pow_add, Nat.add_comm]
      have hcancel : ((pPerm ^ i.val)⁻¹ * pPerm ^ (j.val - 1)) (a i)
          = (pPerm ^ (j.val - 1)) ((pPerm ^ i.val)⁻¹ (a i)) := by
        have h1 : (pPerm ^ i.val)⁻¹ * pPerm ^ (j.val - 1) = pPerm ^ (j.val - 1) * (pPerm ^ i.val)⁻¹ := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
        rw [h1, Equiv.Perm.mul_apply]
      rw [hcancel]
      have hpow : (pPerm ^ j.val)⁻¹ = pPerm⁻¹ * (pPerm ^ (j.val - 1))⁻¹ := by
        rw [show pPerm ^ j.val = pPerm ^ (j.val - 1) * pPerm by
          rw [← pow_succ, show j.val - 1 + 1 = j.val by omega], mul_inv_rev]
      constructor
      · intro h
        rw [h, hpow, Equiv.Perm.mul_apply]
        have : (pPerm ^ (j.val - 1))⁻¹ ((pPerm ^ (j.val - 1)) ((pPerm ^ i.val)⁻¹ (a i)))
            = (pPerm ^ i.val)⁻¹ (a i) := (pPerm ^ (j.val - 1)).symm_apply_apply _
        change pPerm⁻¹ ((pPerm ^ (j.val - 1))⁻¹ ((pPerm ^ (j.val - 1)) ((pPerm ^ i.val)⁻¹ (a i)))) = _
        rw [this, hinv_eq]; rfl
      · intro h
        have h1 : (pPerm ^ j.val) ((pPerm ^ j.val)⁻¹ (a j)) = (pPerm ^ j.val) (p ((pPerm ^ i.val)⁻¹ (a i))) :=
          congrArg (pPerm ^ j.val) h
        have h2 : (pPerm ^ j.val) ((pPerm ^ j.val)⁻¹ (a j)) = a j := (pPerm ^ j.val).apply_symm_apply _
        rw [h2, show j.val = (j.val - 1) + 1 by omega, pow_succ, Equiv.Perm.mul_apply] at h1
        change a j = (pPerm ^ (j.val - 1)) (p (p ((pPerm ^ i.val)⁻¹ (a i)))) at h1
        rw [hp_inv] at h1
        exact h1
    have hcov : (Finset.univ.filter (rowGaugeConstGood P)).card
        = (pAvoidWords p (m + 1)).card := by
      let cov : (Fin (m + 1) → Fin q) ≃ (Fin (m + 1) → Fin q) :=
        { toFun := fun a i => (pPerm ^ i.val)⁻¹ (a i)
          invFun := fun y i => (pPerm ^ i.val) (y i)
          left_inv := fun a => funext fun i => by simp
          right_inv := fun y => funext fun i => by simp }
      refine Finset.card_bij (fun a _ => cov a) ?_ ?_ ?_
      · intro a ha
        have hg : rowGaugeConstGood P a := (Finset.mem_filter.mp ha).2
        simp only [pAvoidWords, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i j hij hEq
        exact hg i j hij ((hcov_iff a i j hij).mpr hEq)
      · intro a1 _ a2 _ h; exact cov.injective h
      · intro y hy
        simp only [pAvoidWords, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨cov.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, cov.apply_symm_apply y⟩
        intro i j hij hEq
        have := (hcov_iff (cov.symm y) i j hij).mp hEq
        exact hy i j hij (by simpa [cov] using this)
    rw [hcov, inv_pow, div_eq_mul_inv]
  rw [hd_eq]
  have hcard := card_pAvoidWords_eq_Pj (γ := Fin q) hp_inv hp_fp (k := m + 1) (by simpa using hkq)
  rw [Fintype.card_fin] at hcard
  rw [hcard]
  unfold Bk bk
  simp only [inv_inv, inv_pow, div_eq_mul_inv, mul_comm]

private lemma exists_uniform_eq_Gk_one_of_odd {m q : ℕ} (hm : 0 < m) (hq : 3 < q)
    (hodd : Odd q) (hkq : 2 * (m + 1) ≤ q - 3) :
    ∃ μ : (Fin m → Fin q) → ℝ,
      IsUniformLabelLaw q μ ∧ eventProb μ (GoodWord (R_id m q)) = Gk (m + 1) q 1 := by
  let e : OddColor q ≃ Fin q := oddEquiv q hq.le
  let p : Equiv.Perm (Fin q) := e.permCongr (oddPerm_equiv q)
  have hgood : GoodMatchingLaw p p⁻¹ := oddPerm_goodMatchingLaw hodd hq.le
  let P : Fin m → Equiv.Perm (Fin q) := fun s => p ^ s.val
  have hchain : StandardTemplateChain p P :=
    ⟨fun s hs => by simp [P, hs], fun s t hst => Or.inl (by simp [P, ← hst, pow_succ'])⟩
  let unif : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
  let μ0 : (Fin m → Fin q) → ℝ := constantRowLaw (m := m) unif
  let μ : (Fin m → Fin q) → ℝ := gaugeLaw (fun s => (P s)⁻¹) μ0
  refine ⟨μ, gaugeLaw_isUniformLabelLaw _ (constantRowLaw_uniform_isUniformLabelLaw (by omega)), ?_⟩
  rw [← rowGaugeDensity_gaugeLaw P μ, gaugeLaw_inv_cancel]
  rw [rowGaugeDensity_constantRowLaw_groupValue hm hq hkq hgood hchain unif (q : ℝ)⁻¹ (q : ℝ)⁻¹
    (fun _ _ => rfl) (fun _ _ => rfl)]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  unfold Gk Wk
  rw [show (q : ℝ) - 3 + 3 * 1 = (q : ℝ) by ring, div_eq_mul_inv, ← inv_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j hj
  have hjk : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [one_pow, mul_one, show ((q : ℝ)⁻¹) ^ (m + 1) = ((q : ℝ)⁻¹) ^ j * ((q : ℝ)⁻¹) ^ (m + 1 - j) by
    rw [← pow_add, Nat.add_sub_cancel' hjk]]
  ring

/-! ### Section 3: Corollary `cor:unimarg` -/

theorem cor_unimarg (m : ℕ) (hm : 3 ≤ m) :
    ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
      (Even q →
        (∀ μ : (Fin m → Fin q) → ℝ, IsUniformLabelLaw q μ →
          eventProb μ (GoodWord (R_id m q)) ≤ Bk (m + 1) q) ∧
        (∃ μ : (Fin m → Fin q) → ℝ, IsUniformLabelLaw q μ ∧
          eventProb μ (GoodWord (R_id m q)) = Bk (m + 1) q)) ∧
      (Odd q →
        (∀ μ : (Fin m → Fin q) → ℝ, IsUniformLabelLaw q μ →
          eventProb μ (GoodWord (R_id m q)) ≤ Gk (m + 1) q 1) ∧
        (∃ μ : (Fin m → Fin q) → ℝ, IsUniformLabelLaw q μ ∧
          eventProb μ (GoodWord (R_id m q)) = Gk (m + 1) q 1)) := by
  let k : ℕ := m + 1
  have hk4 : 4 ≤ k := by omega
  let Qbase : ℕ := max (2 * k + 3) (Nat.ceil (16 * Nk k))
  -- Upper bound for even `q` holds for every `q ≥ Qbase`.
  have heven_ub : ∀ q : ℕ, Qbase ≤ q → ∀ μ : (Fin m → Fin q) → ℝ, IsUniformLabelLaw q μ →
      eventProb μ (GoodWord (R_id m q)) ≤ Bk k q := by
    intro q hq μ hμ
    have hqpos : 0 < q := by have := le_trans (le_max_left _ _) hq; omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have h16 : 16 * Nk k ≤ (q : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hq)
    have h8 : 8 * Nk k * (q : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hqR]; linarith [Nk_nonneg k]
    have h1 : Nk k * (q : ℝ)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hqR]; linarith [Nk_nonneg k]
    have hcl := closure_uniform_R_id hm hqpos hμ
    have htau0 : 0 ≤ tau μ (R_id m q) := tau_nonneg hμ.1.1 _
    have homega0 : 0 ≤ omega μ (R_id m q) := omega_nonneg hμ.1.1 _
    have ht1 : 0 ≤ (1 - Nk k * (q : ℝ)⁻¹) * tau μ (R_id m q) := mul_nonneg (by linarith) htau0
    have ht2 : 0 ≤ (1 - 8 * Nk k * (q : ℝ)⁻¹) * omega μ (R_id m q) := mul_nonneg (by linarith) homega0
    linarith
  -- Upper bound for odd `q` holds eventually by contradiction.
  have hodd_ub : ∃ q0 : ℕ, Qbase ≤ q0 ∧ ∀ q : ℕ, Odd q → q0 ≤ q →
      ∀ μ : (Fin m → Fin q) → ℝ, IsUniformLabelLaw q μ →
        eventProb μ (GoodWord (R_id m q)) ≤ Gk k q 1 := by
    by_contra hnot
    have hcex : ∀ n : ℕ, ∃ (q : ℕ) (μ : (Fin m → Fin q) → ℝ),
        Odd q ∧ max Qbase n ≤ q ∧ IsUniformLabelLaw q μ ∧
        Gk k q 1 < eventProb μ (GoodWord (R_id m q)) := by
      intro n
      have hn : ¬ ∀ q : ℕ, Odd q → max Qbase n ≤ q →
          ∀ μ : (Fin m → Fin q) → ℝ, IsUniformLabelLaw q μ →
            eventProb μ (GoodWord (R_id m q)) ≤ Gk k q 1 := fun h =>
        hnot ⟨max Qbase n, le_max_left _ _, h⟩
      push Not at hn
      rcases hn with ⟨q, h1, h2, μ, h3, h4⟩
      exact ⟨q, μ, h1, h2, h3, h4⟩
    choose qseq μseq hqodd hqge hμu hgt using hcex
    have hqpos : ∀ n, 0 < qseq n := fun n => by rcases hqodd n with ⟨t, ht⟩; omega
    have hqUnbounded : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n := fun B =>
      ⟨B, fun n hn => le_trans hn (le_trans (le_max_right Qbase n) (hqge n))⟩
    have hdev0 : ∀ n s, coordinateMarginalDeviationSq (μseq n) s ≤ 0 * ((qseq n : ℝ) ^ 4)⁻¹ := by
      intro n s
      rw [(hμu n).2.coordinateMarginalDeviationSq_eq_zero s, zero_mul]
    have htau_eq : ∀ n, tau (marginalCorrect (μseq n)) (R_id m (qseq n)) = tau (μseq n) (R_id m (qseq n)) := by
      intro n
      have h := abs_tau_marginalCorrect_sub_le (hqpos n) (hμu n).1 (le_rfl : (0 : ℝ) ≤ 0) (hdev0 n)
      simp only [Real.sqrt_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
      exact h.symm
    have homega_eq : ∀ n, omega (marginalCorrect (μseq n)) (R_id m (qseq n)) = omega (μseq n) (R_id m (qseq n)) := by
      intro n
      have h := abs_omega_marginalCorrect_sub_le (hqpos n) (hμu n).1 (le_rfl : (0 : ℝ) ≤ 0) (hdev0 n)
      simp only [Real.sqrt_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
      exact h.symm
    let K5 : ℝ := 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2)
    let K8 : ℝ := 8 * Nk k
    have hdef_bd : ∀ n,
        (1 - Nk k * (qseq n : ℝ)⁻¹) * tau (μseq n) (R_id m (qseq n))
          + (1 - K8 * (qseq n : ℝ)⁻¹) * omega (μseq n) (R_id m (qseq n))
        ≤ 3 * (Nat.choose k 4 : ℝ) * ((qseq n : ℝ)⁻¹) ^ 4 + K5 * ((qseq n : ℝ)⁻¹) ^ 5 := by
      intro n
      have h2k : 2 * k + 3 ≤ qseq n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (hqge n))
      have hcl := closure_uniform_R_id hm (hqpos n) (hμu n)
      have hsharp := Bk_sub_Gk_one_le_sharp hk4 (hqodd n) h2k
      linarith [hgt n]
    have htau_lim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (qseq n : ℝ) ^ 3 * tau (marginalCorrect (μseq n)) (R_id m (qseq n)) < ε := by
      intro ε hε
      let Kτ : ℝ := 2 * (3 * (Nat.choose k 4 : ℝ) + K5) + 1
      have hKτ : 0 < Kτ := by positivity
      obtain ⟨N, hN⟩ := hqUnbounded (max Qbase (Nat.ceil (Kτ / ε) + 1))
      refine ⟨N, fun n hn => ?_⟩
      rw [htau_eq n]
      have hqB := hN n hn
      have hqQ : Qbase ≤ qseq n := le_trans (le_max_left _ _) hqB
      have hqR : (0 : ℝ) < (qseq n : ℝ) := by exact_mod_cast hqpos n
      have hinv_le1 : (qseq n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hqpos n)
      have h16 : 16 * Nk k ≤ (qseq n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hqQ)
      have hhalf1 : (1 / 2 : ℝ) ≤ 1 - Nk k * (qseq n : ℝ)⁻¹ := by
        have : Nk k * (qseq n : ℝ)⁻¹ ≤ 1 / 16 := by rw [mul_inv_le_iff₀ hqR]; linarith [Nk_nonneg k]
        linarith
      have hhalf2 : 0 ≤ 1 - K8 * (qseq n : ℝ)⁻¹ := by
        have : K8 * (qseq n : ℝ)⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hqR]; dsimp [K8]; linarith [Nk_nonneg k]
        linarith
      have hbd := hdef_bd n
      have hom0 : 0 ≤ omega (μseq n) (R_id m (qseq n)) := omega_nonneg (hμu n).1.1 _
      have ht0 : 0 ≤ tau (μseq n) (R_id m (qseq n)) := tau_nonneg (hμu n).1.1 _
      have hpow5 : ((qseq n : ℝ)⁻¹) ^ 5 ≤ ((qseq n : ℝ)⁻¹) ^ 4 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hqR.le) hinv_le1 (by omega)
      have htau_le : tau (μseq n) (R_id m (qseq n)) ≤ 2 * (3 * (Nat.choose k 4 : ℝ) + K5) * ((qseq n : ℝ)⁻¹) ^ 4 := by
        have h1 : (1 / 2 : ℝ) * tau (μseq n) (R_id m (qseq n))
            ≤ (3 * (Nat.choose k 4 : ℝ) + K5) * ((qseq n : ℝ)⁻¹) ^ 4 := by
          have := mul_le_mul_of_nonneg_right hhalf1 ht0
          have := mul_nonneg hhalf2 hom0
          have := mul_le_mul_of_nonneg_left hpow5 (by positivity : 0 ≤ K5)
          linarith
        linarith
      have hq3_le : (qseq n : ℝ) ^ 3 * tau (μseq n) (R_id m (qseq n)) ≤ Kτ * (qseq n : ℝ)⁻¹ := by
        have h := mul_le_mul_of_nonneg_left htau_le (by positivity : (0 : ℝ) ≤ (qseq n : ℝ) ^ 3)
        have hrew : (qseq n : ℝ) ^ 3 * (2 * (3 * (Nat.choose k 4 : ℝ) + K5) * ((qseq n : ℝ)⁻¹) ^ 4)
            = 2 * (3 * (Nat.choose k 4 : ℝ) + K5) * (qseq n : ℝ)⁻¹ := by field_simp [hqR.ne']
        have h1 := h.trans_eq hrew
        dsimp [Kτ]; linarith [inv_nonneg.mpr hqR.le]
      have hlt_q : Kτ / ε < (qseq n : ℝ) := by
        have hnat : Nat.ceil (Kτ / ε) + 1 ≤ qseq n := le_trans (le_max_right _ _) hqB
        have h1 := Nat.le_ceil (Kτ / ε)
        have h2 : (Nat.ceil (Kτ / ε) : ℝ) + 1 ≤ (qseq n : ℝ) := by exact_mod_cast hnat
        linarith
      have hmul : Kτ * (qseq n : ℝ)⁻¹ < ε := by
        rw [mul_inv_lt_iff₀ hqR]
        have := (div_lt_iff₀ hε).mp hlt_q
        linarith
      exact lt_of_le_of_lt hq3_le hmul
    have homega_lim : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (qseq n : ℝ) ^ 4 * omega (marginalCorrect (μseq n)) (R_id m (qseq n))
          ≤ 3 * (Nat.choose (m + 1) 4 : ℝ) + ε := by
      intro ε hε
      let Kω : ℝ := 2 * (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) + 1
      have hK80 : 0 ≤ K8 := by dsimp [K8]; linarith [Nk_nonneg k]
      have hK50 : 0 ≤ K5 := by positivity
      have hKω : 0 < Kω := by dsimp [Kω]; nlinarith
      obtain ⟨N, hN⟩ := hqUnbounded (max Qbase (Nat.ceil (Kω / ε) + 1))
      refine ⟨N, fun n hn => ?_⟩
      rw [homega_eq n]
      have hqB := hN n hn
      have hqQ : Qbase ≤ qseq n := le_trans (le_max_left _ _) hqB
      have hqR : (0 : ℝ) < (qseq n : ℝ) := by exact_mod_cast hqpos n
      have h16 : 16 * Nk k ≤ (qseq n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hqQ)
      have hK8_le : K8 * (qseq n : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ hqR]; dsimp [K8]; linarith [Nk_nonneg k]
      have hhalf : (1 / 2 : ℝ) ≤ 1 - K8 * (qseq n : ℝ)⁻¹ := by linarith
      have ht_nn : 0 ≤ (1 - Nk k * (qseq n : ℝ)⁻¹) * tau (μseq n) (R_id m (qseq n)) :=
        mul_nonneg (by
          have h1 : Nk k * (qseq n : ℝ)⁻¹ ≤ 1 / 16 := by
            rw [mul_inv_le_iff₀ hqR]; linarith [Nk_nonneg k]
          linarith) (tau_nonneg (hμu n).1.1 _)
      have hbd : (1 - K8 * (qseq n : ℝ)⁻¹) * omega (μseq n) (R_id m (qseq n))
          ≤ 3 * (Nat.choose k 4 : ℝ) * ((qseq n : ℝ)⁻¹) ^ 4 + K5 * ((qseq n : ℝ)⁻¹) ^ 5 := by
        linarith [hdef_bd n]
      have hq4_om : (1 - K8 * (qseq n : ℝ)⁻¹) * ((qseq n : ℝ) ^ 4 * omega (μseq n) (R_id m (qseq n)))
          ≤ 3 * (Nat.choose k 4 : ℝ) + K5 * (qseq n : ℝ)⁻¹ := by
        have h := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (qseq n : ℝ) ^ 4)
        have hrew : (qseq n : ℝ) ^ 4 * (3 * (Nat.choose k 4 : ℝ) * ((qseq n : ℝ)⁻¹) ^ 4
            + K5 * ((qseq n : ℝ)⁻¹) ^ 5)
            = 3 * (Nat.choose k 4 : ℝ) + K5 * (qseq n : ℝ)⁻¹ := by field_simp [hqR.ne']
        have h' := h.trans_eq hrew
        linarith
      have homega_q4 : (qseq n : ℝ) ^ 4 * omega (μseq n) (R_id m (qseq n))
          ≤ 3 * (Nat.choose k 4 : ℝ) + Kω * (qseq n : ℝ)⁻¹ := by
        have hpos_rhs : 0 ≤ K5 + K8 * (3 * (Nat.choose k 4 : ℝ)) := by
          have : 0 ≤ K5 := by positivity
          have : 0 ≤ (3 * (Nat.choose k 4 : ℝ)) := by positivity
          nlinarith
        have h1 : (1 - K8 * (qseq n : ℝ)⁻¹)
            * ((qseq n : ℝ) ^ 4 * omega (μseq n) (R_id m (qseq n)) - 3 * (Nat.choose k 4 : ℝ))
            ≤ (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) * (qseq n : ℝ)⁻¹ := by linarith
        have h2 : (1 / 2 : ℝ) * ((qseq n : ℝ) ^ 4 * omega (μseq n) (R_id m (qseq n)) - 3 * (Nat.choose k 4 : ℝ))
            ≤ (K5 + K8 * (3 * (Nat.choose k 4 : ℝ))) * (qseq n : ℝ)⁻¹ := by
          by_cases hneg : (qseq n : ℝ) ^ 4 * omega (μseq n) (R_id m (qseq n)) - 3 * (Nat.choose k 4 : ℝ) ≤ 0
          · linarith [mul_nonneg hpos_rhs (inv_nonneg.mpr hqR.le)]
          · push_neg at hneg; exact (mul_le_mul_of_nonneg_right hhalf hneg.le).trans h1
        dsimp [Kω]; linarith [inv_nonneg.mpr hqR.le]
      have hlt_q : Kω / ε < (qseq n : ℝ) := by
        have hnat : Nat.ceil (Kω / ε) + 1 ≤ qseq n := le_trans (le_max_right _ _) hqB
        have h1 := Nat.le_ceil (Kω / ε)
        have h2 : (Nat.ceil (Kω / ε) : ℝ) + 1 ≤ (qseq n : ℝ) := by exact_mod_cast hnat
        linarith
      have hmul : Kω * (qseq n : ℝ)⁻¹ ≤ ε := by
        rw [mul_inv_le_iff₀ hqR]
        linarith [(div_lt_iff₀ hε).mp hlt_q]
      linarith
    obtain ⟨N0, pseq, Pseq, hgood_seq, hchain_seq, hRsmall_seq⟩ :=
      exists_standardTemplateChain_of_seq hm qseq hqodd hqUnbounded μseq (fun n => (hμu n).1)
        0 le_rfl hdev0 htau_lim homega_lim
    let q' : ℕ → ℕ := fun n => qseq (n + N0)
    let p' : ∀ n, Equiv.Perm (Fin (q' n)) := fun n => pseq (n + N0)
    let P' : ∀ n, Fin m → Equiv.Perm (Fin (q' n)) := fun n => Pseq (n + N0)
    let μ' : ∀ n, (Fin m → Fin (q' n)) → ℝ := fun n => gaugeLaw (P' n) (μseq (n + N0))
    let E' : ∀ n, Finset (Fin (q' n)) := fun n => standardExceptional (p' n)
    have hlocal := standardTemplateLocalComparisonTarget_holds m hm q'
      (fun n => hqodd (n + N0))
      (fun B => let ⟨N, hN⟩ := hqUnbounded B; ⟨N, fun n hn => hN (n + N0) (by omega)⟩)
      p' P' μ' E'
      (fun n => hgood_seq (n + N0) (by omega))
      (fun n => hchain_seq (n + N0) (by omega))
      (fun n => (gaugeLaw_isUniformLabelLaw (P' n) (hμu (n + N0))).1)
      (fun _ => rfl)
      ⟨0, le_rfl, fun n s => by
        dsimp [μ']; rw [coordinateMarginalDeviationSq_gaugeLaw]; exact hdev0 (n + N0) s⟩
      (fun ε hε => let ⟨N, hN⟩ := hRsmall_seq ε hε; ⟨N, fun n hn => hN (n + N0) (by omega)⟩)
      (1 / 4 : ℝ) (by norm_num)
    obtain ⟨N1, hN1⟩ := hlocal
    have hloc := hN1 N1 le_rfl
    set idx : ℕ := N1 + N0
    have hμ'_u : IsUniformLabelLaw (q' N1) (μ' N1) :=
      gaugeLaw_isUniformLabelLaw (P' N1) (hμu idx)
    have havg : averageLabelMarginal (μ' N1) = fun _ => (q' N1 : ℝ)⁻¹ := by
      funext a; unfold averageLabelMarginal
      simp_rw [hμ'_u.2 _ a]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm0]
    have hgv : groupAverageVector (averageLabelMarginal (μ' N1)) (E' N1)
        = fun _ => (q' N1 : ℝ)⁻¹ := by
      funext a
      have hEcard : (E' N1).card = 3 := standardExceptional_card (hgood_seq idx (by omega))
      have hq3 : 3 < q' N1 := by
        have h : 2 * k + 3 ≤ qseq idx := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (hqge idx))
        change 3 < qseq (N1 + N0); change 2 * (m + 1) + 3 ≤ qseq (N1 + N0) at h; omega
      have hEc_card : (Finset.univ \ E' N1).card = q' N1 - 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hEcard]
      rw [havg]; unfold groupAverageVector
      split_ifs
      · simp [hEcard, Finset.sum_const, nsmul_eq_mul]
      · have hne : ((q' N1 - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q' N1 - 3 ≠ 0)
        simp [hEc_card, Finset.sum_const, nsmul_eq_mul, hne]
    have hq_2k : 2 * (m + 1) + 3 ≤ q' N1 := by
      have h : 2 * k + 3 ≤ qseq idx := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (hqge idx))
      exact h
    have hrhs_eq : rowGaugeDensity (P' N1)
          (constantRowLaw (m := m) (groupAverageVector (averageLabelMarginal (μ' N1)) (E' N1)))
        = Gk k (q' N1) 1 := by
      rw [hgv, rowGaugeDensity_constantRowLaw_groupValue (by omega : 0 < m)
        (by omega : 3 < q' N1) (by omega : 2 * (m + 1) ≤ q' N1 - 3)
        (hgood_seq idx (by omega)) (hchain_seq idx (by omega))
        (fun _ => (q' N1 : ℝ)⁻¹) (q' N1 : ℝ)⁻¹ (q' N1 : ℝ)⁻¹
        (fun _ _ => rfl) (fun _ _ => rfl)]
      have hqR : (q' N1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : q' N1 ≠ 0)
      unfold Gk Wk
      rw [show (q' N1 : ℝ) - 3 + 3 * 1 = (q' N1 : ℝ) by ring, div_eq_mul_inv, ← inv_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j hj
      have hjk : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, show ((q' N1 : ℝ)⁻¹) ^ (m + 1) = ((q' N1 : ℝ)⁻¹) ^ j * ((q' N1 : ℝ)⁻¹) ^ (m + 1 - j) by
        rw [← pow_add, Nat.add_sub_cancel' hjk]]
      ring
    have hlhs : rowGaugeDensity (P' N1) (μ' N1) = eventProb (μseq idx) (GoodWord (R_id m (qseq idx))) :=
      rowGaugeDensity_gaugeLaw (P' N1) (μseq idx)
    have hX0_nn : 0 ≤ paperX0 (μ' N1) (E' N1) := paperX0_nonneg _ _
    have hR_nn : 0 ≤ ((q' N1 : ℝ) ^ 3)⁻¹ * nonconstantRowMass (μ' N1) :=
      mul_nonneg (by positivity) hμ'_u.1.nonconstantRowMass_nonneg
    linarith [hloc, hrhs_eq, hlhs, hgt idx]
  obtain ⟨q0, hq0_ge, hodd_ub'⟩ := hodd_ub
  refine ⟨q0, fun q hq => ?_⟩
  have hqB : Qbase ≤ q := le_trans hq0_ge hq
  have h2k : 2 * k + 3 ≤ q := le_trans (le_max_left _ _) hqB
  refine ⟨fun hEven => ⟨heven_ub q hqB, exists_uniform_eq_Bk_of_even (by omega) (by omega) hEven (by omega)⟩,
          fun hOdd => ⟨hodd_ub' q hOdd hq, exists_uniform_eq_Gk_one_of_odd (by omega) (by omega) hOdd (by omega)⟩⟩

end UniformTuran
