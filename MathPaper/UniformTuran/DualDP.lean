import MathPaper.UniformTuran.UniformMarginals
import MathPaper.UniformTuran.StandardTemplateGk
import MathPaper.UniformTuran.Section7Window
import MathPaper.UniformTuran.Section7Universal
import MathPaper.UniformTuran.CountingRecurrence
import MathPaper.UniformTuran.EvenConstruction
import MathPaper.UniformTuran.OddWeightOpt
import MathPaper.UniformTuran.SmallK5

/-!
# Theorem 1.4 (`thm:DP`): the dual DP colour function `P*_DP(K_k, q)`

Formalizes full `q`-fold DP-covers of `K_k`, the dual DP colour function
`dualDPColorFunction k q`, and proves:
- For `k ≥ 4`, even `q ≥ 8 * 2^(k choose 2)`: `dualDPColorFunction k q = P_k(q)`.
- For `k ≥ 4` and all sufficiently large odd `q`: `dualDPColorFunction k q = W_k(q, 1)`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Definitions and closure bound for DP-covers -/

/-- A full `q`-fold DP-cover of `K_k`: a perfect matching (permutation) on each edge,
with opposite orientations inverse to each other. -/
structure FullDPCover (k q : ℕ) where
  match_ : Fin k → Fin k → Equiv.Perm (Fin q)
  symm : ∀ i j, i ≠ j → match_ j i = (match_ i j)⁻¹

/-- A proper DP-colouring for `cov`: choose one colour from each vertex list so no
chosen edge pair is matched. -/
def IsDPColoring {k q : ℕ} (cov : FullDPCover k q) (c : Fin k → Fin q) : Prop :=
  ∀ i j : Fin k, i < j → c j ≠ cov.match_ i j (c i)

/-- The number of DP-colourings of `cov`. -/
noncomputable def dpColoringCount {k q : ℕ} (cov : FullDPCover k q) : ℕ := by
  classical
  exact (Finset.univ.filter (IsDPColoring cov)).card

/-- The dual DP colour function `P*_DP(K_k, q)`: maximum number of DP-colourings
over all full `q`-fold DP-covers of `K_k`. -/
noncomputable def dualDPColorFunction (k q : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ cov : FullDPCover k q, dpColoringCount cov = n }

lemma dpColoringCount_le_pow {k q : ℕ} (cov : FullDPCover k q) :
    dpColoringCount cov ≤ q ^ k := by
  unfold dpColoringCount
  calc (Finset.univ.filter (IsDPColoring cov)).card
      ≤ (Finset.univ : Finset (Fin k → Fin q)).card := Finset.card_le_univ _
    _ = q ^ k := by simp

lemma dualDPColorFunction_eq_of_isGreatest {k q N : ℕ}
    (hub : ∀ cov : FullDPCover k q, dpColoringCount cov ≤ N)
    (hatt : ∃ cov : FullDPCover k q, dpColoringCount cov = N) :
    dualDPColorFunction k q = N := by
  unfold dualDPColorFunction
  apply IsGreatest.csSup_eq
  refine ⟨hatt, ?_⟩
  rintro n ⟨cov, rfl⟩
  exact hub cov

/-- The pair relations associated to a DP-cover. -/
noncomputable def coverRel {k q : ℕ} (cov : FullDPCover k q) : PairRelations k (Fin q) :=
  fun i j =>
    if i < j then
      Finset.univ.filter (fun ab : Fin q × Fin q => ab.2 ≠ cov.match_ i j ab.1)
    else ∅

lemma mem_coverRel {k q : ℕ} (cov : FullDPCover k q) {i j : Fin k} (hij : i < j)
    (a b : Fin q) :
    (a, b) ∈ coverRel cov i j ↔ b ≠ cov.match_ i j a := by
  simp [coverRel, hij]

lemma goodWord_coverRel_iff {k q : ℕ} (cov : FullDPCover k q) (c : Fin k → Fin q) :
    GoodWord (coverRel cov) c ↔ IsDPColoring cov c := by
  unfold GoodWord IsDPColoring
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij =>
    mem_coverRel cov hij (c i) (c j)

lemma eventProb_uniform_coverRel {k q : ℕ} (hq : 0 < q) (cov : FullDPCover k q) :
    eventProb (fun _ : Fin q => (q : ℝ)⁻¹) (GoodWord (coverRel cov))
      = (dpColoringCount cov : ℝ) / (q : ℝ) ^ k := by
  unfold eventProb dpColoringCount
  have hrew : (∑ c : Fin k → Fin q,
      if GoodWord (coverRel cov) c then wordWeight (fun _ : Fin q => (q : ℝ)⁻¹) c else 0)
      = ∑ c : Fin k → Fin q,
          if IsDPColoring cov c then ((q : ℝ)⁻¹) ^ k else 0 := by
    apply Finset.sum_congr rfl; intro c _
    have hiff := goodWord_coverRel_iff cov c
    by_cases h : GoodWord (coverRel cov) c
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      simp [wordWeight, Finset.prod_const]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

lemma fcond_coverRel_uniform {k q : ℕ} (hq : 0 < q) (cov : FullDPCover k q)
    {i j v : Fin k} (hij : i < j) (hv : v = i ∨ v = j) (a : Fin q) :
    fcond (fun _ : Fin q => (q : ℝ)⁻¹) (coverRel cov) i j v a = (q : ℝ)⁻¹ := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hμ1 : (∑ _x : Fin q, (q : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR]
  unfold fcond condProb
  rw [ite_eq_right (inv_ne_zero hqR)]
  rcases hv with rfl | rfl
  · rw [condWeight_bad_left _ hμ1 (coverRel cov) (ne_of_lt hij) a]
    have hrew : (∑ y : Fin q, (q : ℝ)⁻¹ * if (a, y) ∈ coverRel cov v j then (0 : ℝ) else 1)
        = ∑ y : Fin q, if y = cov.match_ v j a then (q : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl; intro y _
      have hiff := mem_coverRel cov hij a y
      by_cases h : y = cov.match_ v j a
      · rw [ite_eq_right (by rw [hiff]; exact not_not.mpr h), ite_eq_left h, mul_one]
      · rw [ite_eq_left (hiff.mpr h), ite_eq_right h, mul_zero]
    rw [hrew, Finset.sum_eq_single (cov.match_ v j a)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [condWeight_bad_right _ hμ1 (coverRel cov) (ne_of_lt hij) a]
    have hrew : (∑ x : Fin q, (q : ℝ)⁻¹ * if (x, a) ∈ coverRel cov i v then (0 : ℝ) else 1)
        = ∑ x : Fin q, if x = (cov.match_ i v)⁻¹ a then (q : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl; intro x _
      have hiff := mem_coverRel cov hij x a
      have hinv_iff : a = cov.match_ i v x ↔ x = (cov.match_ i v)⁻¹ a :=
        ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩
      by_cases h : x = (cov.match_ i v)⁻¹ a
      · rw [ite_eq_right (by rw [hiff]; exact not_not.mpr (hinv_iff.mpr h)), ite_eq_left h, mul_one]
      · rw [ite_eq_left (hiff.mpr (mt hinv_iff.mp h)), ite_eq_right h, mul_zero]
    rw [hrew, Finset.sum_eq_single ((cov.match_ i v)⁻¹ a)]
    · rw [ite_eq_left rfl]
    · intro x _ hx; rw [ite_eq_right hx]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact closure inequality for any full `q`-fold DP-cover of `K_k`. -/
theorem closure_dpCover {k q : ℕ} (hk : 4 ≤ k) (hq : 0 < q) (cov : FullDPCover k q) :
    let μ : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
    (dpColoringCount cov : ℝ) / (q : ℝ) ^ k
      ≤ Bk k q
        - (1 - Nk k * (q : ℝ)⁻¹) * tau μ (coverRel cov)
        - (1 - 8 * Nk k * (q : ℝ)⁻¹) * omega μ (coverRel cov) := by
  intro μ
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hh0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hqR
  have hh1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have hμ : IsProbability μ := ⟨fun _ => hh0.le, by
    simp [μ, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR.ne']⟩
  have hf : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : Fin q,
      μ a ≠ 0 → fcond μ (coverRel cov) i j v a = (q : ℝ)⁻¹ :=
    fun _ _ _ hij hv a _ => fcond_coverRel_uniform hq cov hij hv a
  have hcl := closure_master hμ (R := coverRel cov) (M := (q : ℝ)⁻¹) hh0.le hh1
    (fun i j v hij hv a ha => (hf i j v hij hv a ha).le)
  rw [forestFunctional_eq_bk_of_fcond_eq hk hμ hh0 hh1 hf,
      eventProb_uniform_coverRel hq cov] at hcl
  exact hcl

/-! ### Section 2: Constant-matching covers (lower bounds for even and odd `q`) -/

/-- A DP-cover using the same permutation `p` on every forward edge `(i < j)`. -/
def constDPCover {k q : ℕ} (p : Equiv.Perm (Fin q)) : FullDPCover k q where
  match_ i j := if i < j then p else p⁻¹
  symm i j hne := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, not_lt.mpr h.le]

lemma dpColoringCount_constDPCover_even {k q : ℕ} (hq : 0 < q)
    (hEven : Even q) (hkq : 2 * k ≤ q) :
    ∃ cov : FullDPCover k q, (dpColoringCount cov : ℝ) = Pj k (q : ℝ) := by
  obtain ⟨p, hp_inv, hp_fp⟩ := exists_fixedPointFree_involutive_of_even hEven
  let pPerm : Equiv.Perm (Fin q) := ⟨p, p, hp_inv, hp_inv⟩
  refine ⟨constDPCover pPerm, ?_⟩
  have heq : (Finset.univ.filter (IsDPColoring (constDPCover pPerm))) = pAvoidWords p k := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pAvoidWords]
    unfold IsDPColoring constDPCover PAvoid
    exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => by
      dsimp only
      rw [ite_eq_left hij]
      rfl
  unfold dpColoringCount
  rw [heq]
  have hc := card_pAvoidWords_eq_Pj (γ := Fin q) hp_inv hp_fp (k := k) (by simpa using hkq)
  rwa [Fintype.card_fin] at hc

lemma dpColoringCount_constDPCover_odd {k q : ℕ} (hk : 4 ≤ k)
    (hodd : Odd q) (hkq : 2 * k + 3 ≤ q) :
    ∃ cov : FullDPCover k q, (dpColoringCount cov : ℝ) = Wk k q 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 0 < m := by omega
  have hq3 : 3 < q := by omega
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let e : OddColor q ≃ Fin q := oddEquiv q hq3.le
  let p : Equiv.Perm (Fin q) := e.permCongr (oddPerm_equiv q)
  let P : Fin m → Equiv.Perm (Fin q) := fun s => p ^ s.val
  refine ⟨constDPCover p⁻¹, ?_⟩
  have hG1 : Gk (m + 1) q 1
      = rowGaugeDensity P (constantRowLaw (m := m) (fun _ : Fin q => (q : ℝ)⁻¹)) :=
    Gk_one_eq_rowGaugeDensity hm hodd hkq
  have hd_eq : (dpColoringCount (constDPCover p⁻¹ : FullDPCover (m + 1) q) : ℝ) / (q : ℝ) ^ (m + 1)
      = rowGaugeDensity P (constantRowLaw (m := m) (fun _ : Fin q => (q : ℝ)⁻¹)) := by
    rw [← eventProb_uniform_coverRel (by omega : 0 < q) (constDPCover p⁻¹)]
    rw [rowGaugeDensity_constantRowLaw hm P (fun _ : Fin q => (q : ℝ)⁻¹)]
    let cov : (Fin (m + 1) → Fin q) ≃ (Fin (m + 1) → Fin q) :=
      { toFun := fun a i => (p ^ i.val)⁻¹ (a i)
        invFun := fun y i => (p ^ i.val) (y i)
        left_inv := fun a => funext fun i => by simp
        right_inv := fun y => funext fun i => by simp }
    unfold eventProb
    symm
    refine Fintype.sum_equiv cov _ _ fun a => ?_
    have hiff : rowGaugeConstGood P a ↔ GoodWord (coverRel (constDPCover p⁻¹)) (cov a) := by
      rw [goodWord_coverRel_iff]
      unfold rowGaugeConstGood IsDPColoring constDPCover
      refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
      have hstep : a j = ((p ^ i.val)⁻¹ * p ^ (j.val - 1)) (a i)
          ↔ (p ^ j.val)⁻¹ (a j) = p⁻¹ ((p ^ i.val)⁻¹ (a i)) := by
        have hrel : (p ^ i.val)⁻¹ * p ^ (j.val - 1) = p ^ (j.val - 1) * (p ^ i.val)⁻¹ := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
        have hpow : p ^ j.val = p ^ (j.val - 1) * p := by
          rw [← pow_succ, show j.val - 1 + 1 = j.val by omega]
        have hinv : (p ^ j.val)⁻¹ = p⁻¹ * (p ^ (j.val - 1))⁻¹ := by
          rw [hpow, mul_inv_rev]
        rw [hrel, Equiv.Perm.mul_apply]
        constructor
        · intro h; rw [h, hinv, Equiv.Perm.mul_apply]; simp
        · intro h
          have h1 := congrArg (p ^ j.val) h
          have h2 : (p ^ j.val) ((p ^ j.val)⁻¹ (a j)) = a j := (p ^ j.val).apply_symm_apply _
          rw [h2, hpow, Equiv.Perm.mul_apply] at h1
          simpa using h1
      dsimp only
      rw [ite_eq_left (Fin.lt_def.mpr hij)]
      exact not_congr hstep
    by_cases h : rowGaugeConstGood P a
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      simp [wordWeight, Finset.prod_const]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  have hGk_eq : Gk (m + 1) q 1 = Wk (m + 1) q 1 / (q : ℝ) ^ (m + 1) := by
    unfold Gk; rw [show (q : ℝ) - 3 + 3 * 1 = (q : ℝ) by ring]
  rw [← hG1, hGk_eq] at hd_eq
  exact (div_left_inj₀ (pow_ne_zero _ hqR)).mp hd_eq

/-! ### Section 3: Even `q` theorem for general `k ≥ 4` -/

theorem dualDPColorFunction_even {k q : ℕ} (hk : 4 ≤ k) (hEven : Even q)
    (hq : 8 * 2 ^ (Nat.choose k 2) ≤ q) :
    (dualDPColorFunction k q : ℝ) = Pj k (q : ℝ) := by
  have hN_eq : Nk k = ((2 ^ Nat.choose k 2 : ℕ) : ℝ) := by
    unfold Nk; rw [Acoef_eq_choose_two]; norm_cast
  have h8Nk : 8 * Nk k ≤ (q : ℝ) := by
    rw [hN_eq]; exact_mod_cast hq
  have hqpos : 0 < q := by
    have : 1 ≤ 2 ^ Nat.choose k 2 := Nat.one_le_two_pow
    omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have h2k : 2 * k ≤ q := by
    have hch : k ≤ Nat.choose k 2 := by
      have h2 := Nat.choose_two_right k
      have hk4 : 4 ≤ k := hk
      rw [h2]
      exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (Nat.mul_le_mul_left k (by omega))
    have hpow : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hpow2 : 2 ^ k ≤ 2 ^ Nat.choose k 2 := Nat.pow_le_pow_right (by norm_num) hch
    omega
  obtain ⟨cov0, hcov0⟩ := dpColoringCount_constDPCover_even hqpos hEven h2k
  have hEq : dualDPColorFunction k q = dpColoringCount cov0 := by
    apply dualDPColorFunction_eq_of_isGreatest _ ⟨cov0, rfl⟩
    intro cov
    have hcl := closure_dpCover hk hqpos cov
    have h8 : 8 * Nk k * (q : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hqR]; linarith [Nk_nonneg k]
    have h1 : Nk k * (q : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hqR]; linarith [Nk_nonneg k]
    have ht0 : 0 ≤ (1 - Nk k * (q : ℝ)⁻¹) * tau (fun _ : Fin q => (q : ℝ)⁻¹) (coverRel cov) :=
      mul_nonneg (by linarith) (tau_nonneg (fun _ => by positivity) _)
    have ho0 : 0 ≤ (1 - 8 * Nk k * (q : ℝ)⁻¹) * omega (fun _ : Fin q => (q : ℝ)⁻¹) (coverRel cov) :=
      mul_nonneg (by linarith) (omega_nonneg (fun _ => by positivity) _)
    have hBk_eq : Bk k q = Pj k (q : ℝ) / (q : ℝ) ^ k := by
      unfold Bk bk; rw [inv_inv, inv_pow, div_eq_mul_inv, mul_comm]
    have hleR : (dpColoringCount cov : ℝ) / (q : ℝ) ^ k
        ≤ (dpColoringCount cov0 : ℝ) / (q : ℝ) ^ k := by
      rw [hcov0, ← hBk_eq]; linarith
    have hleR' : (dpColoringCount cov : ℝ) ≤ (dpColoringCount cov0 : ℝ) :=
      (div_le_div_iff_of_pos_right (pow_pos hqR k)).mp hleR
    exact_mod_cast hleR'
  rw [hEq, hcov0]

/-! ### Section 4: Odd `q` classification via integrality -/

/-- Exact integer formula for the triangle probability in a DP-cover. -/
lemma pGraph_triangle_coverRel {k q : ℕ} (hq : 0 < q) (cov : FullDPCover k q)
    {a b c : Fin k} (hab : a < b) (hbc : b < c) :
    (q : ℝ) ^ 3 * pGraph (fun _ : Fin q => (q : ℝ)⁻¹) (coverRel cov) (cliqueOn {a, b, c})
      = ((Finset.univ.filter (fun x : Fin q =>
            cov.match_ b c (cov.match_ a b x) = cov.match_ a c x)).card : ℝ) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hac : a < c := lt_trans hab hbc
  let S : Finset (Fin k) := {a, b, c}
  let μ : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
  have hcond_eq : ∀ w : Fin k → Fin q,
      GraphEvent (coverRel cov) (cliqueOn S) w
        ↔ w b = cov.match_ a b (w a) ∧ w c = cov.match_ b c (w b) ∧ w c = cov.match_ a c (w a) := by
    intro w; unfold GraphEvent
    constructor
    · intro h
      have h1 := h a b hab (by simp [cliqueOn_adj, S, ne_of_lt hab])
      have h2 := h b c hbc (by simp [cliqueOn_adj, S, ne_of_lt hbc])
      have h3 := h a c hac (by simp [cliqueOn_adj, S, ne_of_lt hac])
      rw [mem_coverRel cov hab, not_not] at h1
      rw [mem_coverRel cov hbc, not_not] at h2
      rw [mem_coverRel cov hac, not_not] at h3
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩ i j hij hadj
      simp only [cliqueOn_adj, S, Finset.mem_insert, Finset.mem_singleton] at hadj
      rcases hadj with ⟨_, rfl | rfl | rfl, rfl | rfl | rfl⟩
      · exact absurd hij (lt_irrefl _)
      · rw [mem_coverRel cov hab, not_not]; exact h1
      · rw [mem_coverRel cov hac, not_not]; exact h3
      · exact absurd (lt_trans hij hab) (lt_irrefl _)
      · exact absurd hij (lt_irrefl _)
      · rw [mem_coverRel cov hbc, not_not]; exact h2
      · exact absurd (lt_trans hij hac) (lt_irrefl _)
      · exact absurd (lt_trans hij hbc) (lt_irrefl _)
      · exact absurd hij (lt_irrefl _)
  -- Split `Fin k → Fin q` into `{a, b, c}` and complement.
  let P := fun t : Fin k => t ∈ S
  let e := Equiv.piEquivPiSubtypeProd P (fun _ : Fin k => Fin q)
  have hsum : pGraph μ (coverRel cov) (cliqueOn S)
      = (∑ u : {t : Fin k // P t} → Fin q,
          if u ⟨b, by simp [P, S]⟩ = cov.match_ a b (u ⟨a, by simp [P, S]⟩) ∧
             u ⟨c, by simp [P, S]⟩ = cov.match_ b c (u ⟨b, by simp [P, S]⟩) ∧
             u ⟨c, by simp [P, S]⟩ = cov.match_ a c (u ⟨a, by simp [P, S]⟩)
          then ((q : ℝ)⁻¹) ^ 3 else 0) := by
    unfold pGraph eventProb wordWeight
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    have hScard : S.card = 3 := by
      have : [a, b, c].Nodup := by
        simp [ne_of_lt hab, ne_of_lt hac, ne_of_lt hbc]
      simpa [S] using List.toFinset_card_of_nodup this
    have htail : (∑ v : {t : Fin k // ¬ P t} → Fin q,
        ∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹) = 1 := by
      have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin q)))
        (g := fun (_ : {t : Fin k // ¬ P t}) (_ : Fin q) => (q : ℝ)⁻¹)
      rw [Fintype.piFinset_univ] at this
      rw [this]; simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR]
    have hprod_S : (∏ _t : {t : Fin k // P t}, (q : ℝ)⁻¹) = ((q : ℝ)⁻¹) ^ 3 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hScard]
    calc (∑ u : {t : Fin k // P t} → Fin q, ∑ v : {t : Fin k // ¬ P t} → Fin q,
            if GraphEvent (coverRel cov) (cliqueOn S) (e.symm (u, v))
            then ∏ _t : Fin k, (q : ℝ)⁻¹ else 0)
        = ∑ u : {t : Fin k // P t} → Fin q,
            (if u ⟨b, by simp [P, S]⟩ = cov.match_ a b (u ⟨a, by simp [P, S]⟩) ∧
                   u ⟨c, by simp [P, S]⟩ = cov.match_ b c (u ⟨b, by simp [P, S]⟩) ∧
                   u ⟨c, by simp [P, S]⟩ = cov.match_ a c (u ⟨a, by simp [P, S]⟩)
                then ((q : ℝ)⁻¹) ^ 3 else 0)
              * ∑ v : {t : Fin k // ¬ P t} → Fin q, ∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
          rw [hcond_eq]
          have ha_e : e.symm (u, v) a = u ⟨a, by simp [P, S]⟩ := by simp [e, P, S]
          have hb_e : e.symm (u, v) b = u ⟨b, by simp [P, S]⟩ := by simp [e, P, S]
          have hc_e : e.symm (u, v) c = u ⟨c, by simp [P, S]⟩ := by simp [e, P, S]
          rw [ha_e, hb_e, hc_e]
          have hps : (∏ _t : Fin k, (q : ℝ)⁻¹)
              = (∏ _t : {t : Fin k // P t}, (q : ℝ)⁻¹) * (∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
            congr 1
            · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
            · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
          rw [hps, hprod_S]; split_ifs <;> ring
      _ = _ := by simp_rw [htail, mul_one]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun u : {t : Fin k // P t} → Fin q =>
        u ⟨b, by simp [P, S]⟩ = cov.match_ a b (u ⟨a, by simp [P, S]⟩) ∧
        u ⟨c, by simp [P, S]⟩ = cov.match_ b c (u ⟨b, by simp [P, S]⟩) ∧
        u ⟨c, by simp [P, S]⟩ = cov.match_ a c (u ⟨a, by simp [P, S]⟩))).card
      = (Finset.univ.filter (fun x : Fin q =>
          cov.match_ b c (cov.match_ a b x) = cov.match_ a c x)).card := by
    refine Finset.card_bij (fun u _ => u ⟨a, by simp [P, S]⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← h1, ← h2, h3]⟩
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨h11, h12, _⟩ := (Finset.mem_filter.mp hu1).2
      obtain ⟨h21, h22, _⟩ := (Finset.mem_filter.mp hu2).2
      funext ⟨t, ht⟩
      simp only [P, S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact heq
      · rw [h11, h21, heq]
      · rw [h12, h22, h11, h21, heq]
    · intro x hx
      have hfx : cov.match_ b c (cov.match_ a b x) = cov.match_ a c x :=
        (Finset.mem_filter.mp hx).2
      let u : {t : Fin k // P t} → Fin q := fun t =>
        if t.1 = a then x else if t.1 = b then cov.match_ a b x else cov.match_ a c x
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · simp [u, ne_of_gt hab]
      · simp [u, ne_of_gt hab, ne_of_gt hac, ne_of_gt hbc, hfx]
      · simp [u, ne_of_gt hac, ne_of_gt hbc]
      · simp [u]
  rw [hcard]; field_simp [hqR]

set_option maxHeartbeats 600000 in
/-- Exact integer formula for a 4-cycle defect `q^4 * ω_C` in a DP-cover:
it equals the number of moved points of the monodromy around `C`. -/
lemma omegaComponent_fourCycle_coverRel {k q : ℕ} (hq : 0 < q) (cov : FullDPCover k q)
    {v0 v1 v2 v3 : Fin k}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    {H : SimpleGraph (Fin k)}
    (hH : H = SimpleGraph.fromEdgeSet
      ({s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v0)} : Set (Sym2 (Fin k)))) :
    let μ : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
    (q : ℝ) ^ 4 * omegaComponent μ (coverRel cov) H
      = (movedCount (cov.match_ v3 v0 * cov.match_ v2 v3 * cov.match_ v1 v2 * cov.match_ v0 v1) : ℝ) := by
  intro μ
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hμ_prob : IsProbability μ := ⟨fun _ => by positivity, by
    simp [μ, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR]⟩
  -- For any edge `i ≠ j`, `(c i, c j) ∉ coverRel cov i j` (when `i < j`) iff `c j = cov.match_ i j (c i)`.
  have hbad_edge : ∀ (i j : Fin k) (hne : i ≠ j) (c : Fin k → Fin q),
      ((i < j → (c i, c j) ∉ coverRel cov i j) ∧ (j < i → (c j, c i) ∉ coverRel cov j i))
        ↔ c j = cov.match_ i j (c i) := by
    intro i j hne c
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [h, not_lt.mpr h.le, IsEmpty.forall_iff, and_true, true_implies]
      rw [mem_coverRel cov h, not_not]
    · simp only [h, not_lt.mpr h.le, IsEmpty.forall_iff, true_and, true_implies]
      rw [mem_coverRel cov h, not_not, cov.symm i j hne]
      exact ⟨fun heq => by rw [heq]; simp, fun heq => by rw [heq]; simp⟩
  have hH_adj : ∀ x y, H.Adj x y ↔
      (x = v0 ∧ y = v1) ∨ (x = v1 ∧ y = v0) ∨
      (x = v1 ∧ y = v2) ∨ (x = v2 ∧ y = v1) ∨
      (x = v2 ∧ y = v3) ∨ (x = v3 ∧ y = v2) ∨
      (x = v3 ∧ y = v0) ∨ (x = v0 ∧ y = v3) := by
    intro x y; rw [hH, SimpleGraph.fromEdgeSet_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨(h | h) | (h | h) | (h | h) | (h | h), _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · intro h; refine ⟨?_, ?_⟩
      · rcases h with h | h | h | h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact h01 | exact h01.symm | exact h12 | exact h12.symm |
                  exact h23 | exact h23.symm | exact h03 | exact h03.symm
  -- Helper: compute `pGraph` of a 3-edge path on `{v0, v1, v2, v3}` = `q⁻³`.
  have hpath_eq : ∀ (u0 u1 u2 u3 : Fin k)
      (n01 : u0 ≠ u1) (n02 : u0 ≠ u2) (n03 : u0 ≠ u3)
      (n12 : u1 ≠ u2) (n13 : u1 ≠ u3) (n23 : u2 ≠ u3)
      (G : SimpleGraph (Fin k)),
      (∀ x y, G.Adj x y ↔
        (x = u0 ∧ y = u1) ∨ (x = u1 ∧ y = u0) ∨
        (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u1) ∨
        (x = u2 ∧ y = u3) ∨ (x = u3 ∧ y = u2)) →
      pGraph μ (coverRel cov) G = ((q : ℝ)⁻¹) ^ 3 := by
    intro u0 u1 u2 u3 n01 n02 n03 n12 n13 n23 G hG
    let S : Finset (Fin k) := {u0, u1, u2, u3}
    let P := fun t : Fin k => t ∈ S
    let e := Equiv.piEquivPiSubtypeProd P (fun _ : Fin k => Fin q)
    have hge_iff : ∀ w : Fin k → Fin q,
        GraphEvent (coverRel cov) G w ↔
          w u1 = cov.match_ u0 u1 (w u0) ∧ w u2 = cov.match_ u1 u2 (w u1) ∧
          w u3 = cov.match_ u2 u3 (w u2) := by
      intro w; unfold GraphEvent
      constructor
      · intro h
        have h1 : w u1 = cov.match_ u0 u1 (w u0) := (hbad_edge u0 u1 n01 w).mp
          ⟨fun hlt => h u0 u1 hlt ((hG _ _).mpr (Or.inl ⟨rfl, rfl⟩)),
           fun hgt => h u1 u0 hgt ((hG _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        have h2 : w u2 = cov.match_ u1 u2 (w u1) := (hbad_edge u1 u2 n12 w).mp
          ⟨fun hlt => h u1 u2 hlt ((hG _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
           fun hgt => h u2 u1 hgt ((hG _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
        have h3 : w u3 = cov.match_ u2 u3 (w u2) := (hbad_edge u2 u3 n23 w).mp
          ⟨fun hlt => h u2 u3 hlt ((hG _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))),
           fun hgt => h u3 u2 hgt ((hG _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩ i j hij hadj
        rcases (hG i j).mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ |
          ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> subst hi <;> subst hj
        · exact ((hbad_edge _ _ n01 w).mpr h1).1 hij
        · exact ((hbad_edge _ _ n01 w).mpr h1).2 hij
        · exact ((hbad_edge _ _ n12 w).mpr h2).1 hij
        · exact ((hbad_edge _ _ n12 w).mpr h2).2 hij
        · exact ((hbad_edge _ _ n23 w).mpr h3).1 hij
        · exact ((hbad_edge _ _ n23 w).mpr h3).2 hij
    have hScard : S.card = 4 := by
      have : [u0, u1, u2, u3].Nodup := by simp [n01, n02, n03, n12, n13, n23]
      simpa [S] using List.toFinset_card_of_nodup this
    have htail : (∑ v : {t : Fin k // ¬ P t} → Fin q,
        ∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹) = 1 := by
      have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin q)))
        (g := fun (_ : {t : Fin k // ¬ P t}) (_ : Fin q) => (q : ℝ)⁻¹)
      rw [Fintype.piFinset_univ] at this
      rw [this]; simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR]
    have hprod_S : (∏ _t : {t : Fin k // P t}, (q : ℝ)⁻¹) = ((q : ℝ)⁻¹) ^ 4 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hScard]
    unfold pGraph eventProb wordWeight
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    have hrew : (∑ u, ∑ v, if GraphEvent (coverRel cov) G (e.symm (u, v))
            then ∏ _t : Fin k, (q : ℝ)⁻¹ else 0)
        = ∑ u : {t : Fin k // P t} → Fin q,
            if u ⟨u1, by simp [P, S]⟩ = cov.match_ u0 u1 (u ⟨u0, by simp [P, S]⟩) ∧
               u ⟨u2, by simp [P, S]⟩ = cov.match_ u1 u2 (u ⟨u1, by simp [P, S]⟩) ∧
               u ⟨u3, by simp [P, S]⟩ = cov.match_ u2 u3 (u ⟨u2, by simp [P, S]⟩)
            then ((q : ℝ)⁻¹) ^ 4 else 0 := by
      apply Finset.sum_congr rfl; intro u _
      have hsub : (∑ v : {t : Fin k // ¬ P t} → Fin q,
            if GraphEvent (coverRel cov) G (e.symm (u, v)) then ∏ _t : Fin k, (q : ℝ)⁻¹ else 0)
          = (if u ⟨u1, by simp [P, S]⟩ = cov.match_ u0 u1 (u ⟨u0, by simp [P, S]⟩) ∧
                u ⟨u2, by simp [P, S]⟩ = cov.match_ u1 u2 (u ⟨u1, by simp [P, S]⟩) ∧
                u ⟨u3, by simp [P, S]⟩ = cov.match_ u2 u3 (u ⟨u2, by simp [P, S]⟩)
             then ((q : ℝ)⁻¹) ^ 4 else 0)
            * ∑ v : {t : Fin k // ¬ P t} → Fin q, ∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
        rw [hge_iff]
        have he0 : e.symm (u, v) u0 = u ⟨u0, by simp [P, S]⟩ := by simp [e, P, S]
        have he1 : e.symm (u, v) u1 = u ⟨u1, by simp [P, S]⟩ := by simp [e, P, S]
        have he2 : e.symm (u, v) u2 = u ⟨u2, by simp [P, S]⟩ := by simp [e, P, S]
        have he3 : e.symm (u, v) u3 = u ⟨u3, by simp [P, S]⟩ := by simp [e, P, S]
        rw [he0, he1, he2, he3]
        have hps : (∏ _t : Fin k, (q : ℝ)⁻¹)
            = (∏ _t : {t : Fin k // P t}, (q : ℝ)⁻¹) * (∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
          congr 1 <;> simp only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
        rw [hps, hprod_S]; split_ifs <;> ring
      rw [hsub, htail, mul_one]
    rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun u : {t : Fin k // P t} → Fin q =>
          u ⟨u1, by simp [P, S]⟩ = cov.match_ u0 u1 (u ⟨u0, by simp [P, S]⟩) ∧
          u ⟨u2, by simp [P, S]⟩ = cov.match_ u1 u2 (u ⟨u1, by simp [P, S]⟩) ∧
          u ⟨u3, by simp [P, S]⟩ = cov.match_ u2 u3 (u ⟨u2, by simp [P, S]⟩))).card = q := by
      have hbi : (Finset.univ.filter (fun u : {t : Fin k // P t} → Fin q =>
          u ⟨u1, by simp [P, S]⟩ = cov.match_ u0 u1 (u ⟨u0, by simp [P, S]⟩) ∧
          u ⟨u2, by simp [P, S]⟩ = cov.match_ u1 u2 (u ⟨u1, by simp [P, S]⟩) ∧
          u ⟨u3, by simp [P, S]⟩ = cov.match_ u2 u3 (u ⟨u2, by simp [P, S]⟩))).card
          = (Finset.univ : Finset (Fin q)).card := by
        refine Finset.card_bij (fun u _ => u ⟨u0, by simp [P, S]⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro w1 hw1 w2 hw2 heq
          obtain ⟨a1, a2, a3⟩ := (Finset.mem_filter.mp hw1).2
          obtain ⟨b1, b2, b3⟩ := (Finset.mem_filter.mp hw2).2
          funext ⟨t, ht⟩
          simp only [P, S, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact heq
          · rw [a1, b1, heq]
          · rw [a2, b2, a1, b1, heq]
          · rw [a3, b3, a2, b2, a1, b1, heq]
        · intro x _
          let w : {t : Fin k // P t} → Fin q := fun t =>
            if t.1 = u0 then x
            else if t.1 = u1 then cov.match_ u0 u1 x
            else if t.1 = u2 then cov.match_ u1 u2 (cov.match_ u0 u1 x)
            else cov.match_ u2 u3 (cov.match_ u1 u2 (cov.match_ u0 u1 x))
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
          · simp [w, n01.symm]
          · simp [w, n01.symm, n02.symm, n12.symm]
          · simp [w, n01.symm, n02.symm, n03.symm, n12.symm, n13.symm, n23.symm]
          · simp [w]
      rw [hbi, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; field_simp [hqR]
  -- Compute `pGraph μ (coverRel cov) H` = `(q - movedCount π) / q^4`.
  let π : Equiv.Perm (Fin q) := cov.match_ v3 v0 * cov.match_ v2 v3 * cov.match_ v1 v2 * cov.match_ v0 v1
  have hH_p : (q : ℝ) ^ 4 * pGraph μ (coverRel cov) H = ((Finset.univ.filter (fun x : Fin q => π x = x)).card : ℝ) := by
    let S : Finset (Fin k) := {v0, v1, v2, v3}
    let P := fun t : Fin k => t ∈ S
    let e := Equiv.piEquivPiSubtypeProd P (fun _ : Fin k => Fin q)
    have hge_iff : ∀ w : Fin k → Fin q,
        GraphEvent (coverRel cov) H w ↔
          w v1 = cov.match_ v0 v1 (w v0) ∧ w v2 = cov.match_ v1 v2 (w v1) ∧
          w v3 = cov.match_ v2 v3 (w v2) ∧ w v0 = cov.match_ v3 v0 (w v3) := by
      intro w; unfold GraphEvent
      constructor
      · intro h
        have e1 := (hbad_edge v0 v1 h01 w).mp ⟨fun hlt => h v0 v1 hlt ((hH_adj _ _).mpr (Or.inl ⟨rfl, rfl⟩)),
          fun hgt => h v1 v0 hgt ((hH_adj _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        have e2 := (hbad_edge v1 v2 h12 w).mp ⟨fun hlt => h v1 v2 hlt ((hH_adj _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
          fun hgt => h v2 v1 hgt ((hH_adj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
        have e3 := (hbad_edge v2 v3 h23 w).mp ⟨fun hlt => h v2 v3 hlt ((hH_adj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))),
          fun hgt => h v3 v2 hgt ((hH_adj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩
        have e4 := (hbad_edge v3 v0 h03.symm w).mp ⟨fun hlt => h v3 v0 hlt ((hH_adj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))),
          fun hgt => h v0 v3 hgt ((hH_adj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))⟩
        exact ⟨e1, e2, e3, e4⟩
      · rintro ⟨e1, e2, e3, e4⟩ i j hij hadj
        rcases (hH_adj i j).mp hadj with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ |
          ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> subst hi <;> subst hj
        · exact ((hbad_edge _ _ h01 w).mpr e1).1 hij
        · exact ((hbad_edge _ _ h01 w).mpr e1).2 hij
        · exact ((hbad_edge _ _ h12 w).mpr e2).1 hij
        · exact ((hbad_edge _ _ h12 w).mpr e2).2 hij
        · exact ((hbad_edge _ _ h23 w).mpr e3).1 hij
        · exact ((hbad_edge _ _ h23 w).mpr e3).2 hij
        · exact ((hbad_edge _ _ h03.symm w).mpr e4).1 hij
        · exact ((hbad_edge _ _ h03.symm w).mpr e4).2 hij
    have hScard : S.card = 4 := by
      have : [v0, v1, v2, v3].Nodup := by simp [h01, h02, h03, h12, h13, h23]
      simpa [S] using List.toFinset_card_of_nodup this
    have htail : (∑ v : {t : Fin k // ¬ P t} → Fin q,
        ∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹) = 1 := by
      have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin q)))
        (g := fun (_ : {t : Fin k // ¬ P t}) (_ : Fin q) => (q : ℝ)⁻¹)
      rw [Fintype.piFinset_univ] at this
      rw [this]; simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hqR]
    have hprod_S : (∏ _t : {t : Fin k // P t}, (q : ℝ)⁻¹) = ((q : ℝ)⁻¹) ^ 4 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hScard]
    unfold pGraph eventProb wordWeight
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    have hrew : (∑ u, ∑ v, if GraphEvent (coverRel cov) H (e.symm (u, v))
            then ∏ _t : Fin k, (q : ℝ)⁻¹ else 0)
        = ∑ u : {t : Fin k // P t} → Fin q,
            if u ⟨v1, by simp [P, S]⟩ = cov.match_ v0 v1 (u ⟨v0, by simp [P, S]⟩) ∧
               u ⟨v2, by simp [P, S]⟩ = cov.match_ v1 v2 (u ⟨v1, by simp [P, S]⟩) ∧
               u ⟨v3, by simp [P, S]⟩ = cov.match_ v2 v3 (u ⟨v2, by simp [P, S]⟩) ∧
               u ⟨v0, by simp [P, S]⟩ = cov.match_ v3 v0 (u ⟨v3, by simp [P, S]⟩)
            then ((q : ℝ)⁻¹) ^ 4 else 0 := by
      apply Finset.sum_congr rfl; intro u _
      have hsub : (∑ v : {t : Fin k // ¬ P t} → Fin q,
            if GraphEvent (coverRel cov) H (e.symm (u, v)) then ∏ _t : Fin k, (q : ℝ)⁻¹ else 0)
          = (if u ⟨v1, by simp [P, S]⟩ = cov.match_ v0 v1 (u ⟨v0, by simp [P, S]⟩) ∧
                u ⟨v2, by simp [P, S]⟩ = cov.match_ v1 v2 (u ⟨v1, by simp [P, S]⟩) ∧
                u ⟨v3, by simp [P, S]⟩ = cov.match_ v2 v3 (u ⟨v2, by simp [P, S]⟩) ∧
                u ⟨v0, by simp [P, S]⟩ = cov.match_ v3 v0 (u ⟨v3, by simp [P, S]⟩)
             then ((q : ℝ)⁻¹) ^ 4 else 0)
            * ∑ v : {t : Fin k // ¬ P t} → Fin q, ∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
        rw [hge_iff]
        have he0 : e.symm (u, v) v0 = u ⟨v0, by simp [P, S]⟩ := by simp [e, P, S]
        have he1 : e.symm (u, v) v1 = u ⟨v1, by simp [P, S]⟩ := by simp [e, P, S]
        have he2 : e.symm (u, v) v2 = u ⟨v2, by simp [P, S]⟩ := by simp [e, P, S]
        have he3 : e.symm (u, v) v3 = u ⟨v3, by simp [P, S]⟩ := by simp [e, P, S]
        rw [he0, he1, he2, he3]
        have hps : (∏ _t : Fin k, (q : ℝ)⁻¹)
            = (∏ _t : {t : Fin k // P t}, (q : ℝ)⁻¹) * (∏ _t : {t : Fin k // ¬ P t}, (q : ℝ)⁻¹) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
          congr 1 <;> simp only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
        rw [hps, hprod_S]; split_ifs <;> ring
      rw [hsub, htail, mul_one]
    rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun u : {t : Fin k // P t} → Fin q =>
          u ⟨v1, by simp [P, S]⟩ = cov.match_ v0 v1 (u ⟨v0, by simp [P, S]⟩) ∧
          u ⟨v2, by simp [P, S]⟩ = cov.match_ v1 v2 (u ⟨v1, by simp [P, S]⟩) ∧
          u ⟨v3, by simp [P, S]⟩ = cov.match_ v2 v3 (u ⟨v2, by simp [P, S]⟩) ∧
          u ⟨v0, by simp [P, S]⟩ = cov.match_ v3 v0 (u ⟨v3, by simp [P, S]⟩))).card
        = (Finset.univ.filter (fun x : Fin q => π x = x)).card := by
      refine Finset.card_bij (fun u _ => u ⟨v0, by simp [P, S]⟩) ?_ ?_ ?_
      · intro u hu
        obtain ⟨a1, a2, a3, a4⟩ := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [π, Equiv.Perm.mul_apply]; rw [← a1, ← a2, ← a3, ← a4]
      · intro w1 hw1 w2 hw2 heq
        obtain ⟨a1, a2, a3, _⟩ := (Finset.mem_filter.mp hw1).2
        obtain ⟨b1, b2, b3, _⟩ := (Finset.mem_filter.mp hw2).2
        funext ⟨t, ht⟩
        simp only [P, S, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact heq
        · rw [a1, b1, heq]
        · rw [a2, b2, a1, b1, heq]
        · rw [a3, b3, a2, b2, a1, b1, heq]
      · intro x hx
        have hfx : π x = x := (Finset.mem_filter.mp hx).2
        let w : {t : Fin k // P t} → Fin q := fun t =>
          if t.1 = v0 then x
          else if t.1 = v1 then cov.match_ v0 v1 x
          else if t.1 = v2 then cov.match_ v1 v2 (cov.match_ v0 v1 x)
          else cov.match_ v2 v3 (cov.match_ v1 v2 (cov.match_ v0 v1 x))
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp [w, h01.symm]
        · simp [w, h01.symm, h02.symm, h12.symm]
        · simp [w, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
        · simp [w, h03.symm, h13.symm, h23.symm]; exact hfx.symm
        · simp [w]
    rw [hcard]; field_simp [hqR]
  -- Sum over the 4 edges of `H`.
  let ES : Finset (Sym2 (Fin k)) := Finset.univ.filter (fun e => e ∈ H.edgeSet)
  have hES_eq : ES = {s(v0, v1), s(v1, v2), s(v2, v3), s(v3, v0)} := by
    ext x; induction x using Sym2.ind with
    | mk a b =>
      simp only [ES, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
        hH_adj a b, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro (h | h | h | h | h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro ((h | h) | (h | h) | (h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hn1 : s(v0, v1) ∉ ({s(v1, v2), s(v2, v3), s(v3, v0)} : Finset _) := by
    simp [Sym2.eq_iff, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have hn2 : s(v1, v2) ∉ ({s(v2, v3), s(v3, v0)} : Finset _) := by
    simp [Sym2.eq_iff, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have hn3 : s(v2, v3) ∉ ({s(v3, v0)} : Finset _) := by
    simp [Sym2.eq_iff, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have hsum_del : ∑ e ∈ ES, pGraph μ (coverRel cov) (H.deleteEdges {e}) = 4 * ((q : ℝ)⁻¹) ^ 3 := by
    rw [hES_eq, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_singleton]
    have hd1 : pGraph μ (coverRel cov) (H.deleteEdges {s(v0, v1)}) = ((q : ℝ)⁻¹) ^ 3 :=
      hpath_eq v1 v2 v3 v0 h12 h13 h01.symm h23 h02.symm h03.symm _ fun x y => by
        rw [SimpleGraph.deleteEdges_adj, hH_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨h, hn⟩; rcases h with h | h | h | h | h | h | h | h
          · exact absurd (Or.inl h) hn
          · exact absurd (Or.inr h) hn
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · intro h; refine ⟨?_, ?_⟩
          · rcases h with h | h | h | h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
              simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at h
    have hd2 : pGraph μ (coverRel cov) (H.deleteEdges {s(v1, v2)}) = ((q : ℝ)⁻¹) ^ 3 :=
      hpath_eq v2 v3 v0 v1 h23 h02.symm h12.symm h03.symm h13.symm h01 _ fun x y => by
        rw [SimpleGraph.deleteEdges_adj, hH_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨h, hn⟩; rcases h with h | h | h | h | h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact absurd (Or.inl h) hn
          · exact absurd (Or.inr h) hn
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · intro h; refine ⟨?_, ?_⟩
          · rcases h with h | h | h | h | h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
              simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at h
    have hd3 : pGraph μ (coverRel cov) (H.deleteEdges {s(v2, v3)}) = ((q : ℝ)⁻¹) ^ 3 :=
      hpath_eq v3 v0 v1 v2 h03.symm h13.symm h23.symm h01 h02 h12 _ fun x y => by
        rw [SimpleGraph.deleteEdges_adj, hH_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨h, hn⟩; rcases h with h | h | h | h | h | h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact absurd (Or.inl h) hn
          · exact absurd (Or.inr h) hn
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · intro h; refine ⟨?_, ?_⟩
          · rcases h with h | h | h | h | h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
              simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at h
    have hd4 : pGraph μ (coverRel cov) (H.deleteEdges {s(v3, v0)}) = ((q : ℝ)⁻¹) ^ 3 :=
      hpath_eq v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 _ fun x y => by
        rw [SimpleGraph.deleteEdges_adj, hH_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨h, hn⟩; rcases h with h | h | h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact absurd (Or.inl h) hn
          · exact absurd (Or.inr h) hn
        · intro h; refine ⟨?_, ?_⟩
          · rcases h with h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
              simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at h
    rw [hd1, hd2, hd3, hd4]; ring
  unfold omegaComponent
  change (q : ℝ) ^ 4 * ((1 / 4 : ℝ) * (∑ e ∈ ES, pGraph μ (coverRel cov) (H.deleteEdges {e}))
    - pGraph μ (coverRel cov) H) = _
  rw [hsum_del]
  have h1 : (q : ℝ) ^ 4 * ((1 / 4 : ℝ) * (4 * ((q : ℝ)⁻¹) ^ 3) - pGraph μ (coverRel cov) H)
      = (q : ℝ) - (q : ℝ) ^ 4 * pGraph μ (coverRel cov) H := by field_simp [hqR]
  rw [h1, hH_p]
  have hfix : (Finset.univ.filter (fun x : Fin q => π x = x)).card + movedCount π = q := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
      (p := fun x => π x = x)
    simpa [movedCount, Finset.card_univ, Fintype.card_fin] using this
  have hfixR : ((Finset.univ.filter (fun x : Fin q => π x = x)).card : ℝ) + (movedCount π : ℝ) = (q : ℝ) := by
    exact_mod_cast hfix
  linarith

/-- For any permutation `π`, `movedCount (π ^ 2)` equals the sum of all cycle lengths `≥ 3`. -/
private lemma movedCount_sq_eq_sum_big_cycles {q : ℕ} (π : Equiv.Perm (Fin q)) :
    movedCount (π ^ 2) = (π.cycleType.filter (fun c => 3 ≤ c)).sum := by
  have hunion : π.cycleFactorsFinset.biUnion Equiv.Perm.supportFinset = π.supportFinset := by
    ext x; simp only [Finset.mem_biUnion, Equiv.Perm.mem_supportFinset_iff]
    constructor
    · rintro ⟨σ, hσ, hx⟩
      have hmem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hσ
      have hσx : σ x = π x := hmem.2 x (Equiv.Perm.mem_supportFinset_iff.mpr hx)
      rwa [← hσx]
    · intro hx
      refine ⟨π.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
        (Equiv.Perm.mem_supportFinset_iff.mpr hx), ?_⟩
      rwa [Equiv.Perm.cycleOf_apply_self]
  have hall : (∑ σ ∈ π.cycleFactorsFinset, (σ.supportFinset.filter (fun x => (π ^ 2) x ≠ x)).card)
      = (π.supportFinset.filter (fun x => (π ^ 2) x ≠ x)).card := by
    rw [← hunion, Finset.filter_biUnion, Finset.card_biUnion]
    intro σ1 h1 σ2 h2 hne
    exact Finset.disjoint_filter_filter
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π h1 h2 hne).disjoint_supportFinset
  have hfilt_eq : Finset.univ.filter (fun x : Fin q => (π ^ 2) x ≠ x)
      = π.supportFinset.filter (fun x => (π ^ 2) x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_supportFinset_iff]
    constructor
    · intro h2; exact ⟨fun h1 => h2 (by simp [pow_two, Equiv.Perm.mul_apply, h1]), h2⟩
    · exact And.right
  unfold movedCount
  rw [hfilt_eq, ← hall]
  have hterm : ∀ σ ∈ π.cycleFactorsFinset,
      (σ.supportFinset.filter (fun x => (π ^ 2) x ≠ x)).card
        = if 3 ≤ σ.supportFinset.card then σ.supportFinset.card else 0 := by
    intro σ hσ
    have hmem := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hσ
    have hcyc := hmem.1
    have hge2 : 2 ≤ σ.supportFinset.card := hcyc.two_le_card_supportFinset
    have hπ2 : ∀ x ∈ σ.supportFinset, (π ^ 2) x = (σ ^ 2) x := fun x hx => by
      simp only [pow_two, Equiv.Perm.mul_apply]
      have h1 : σ x = π x := hmem.2 x hx
      have hσx : σ x ∈ σ.supportFinset := by
        rw [Equiv.Perm.mem_supportFinset_iff]
        exact fun h => (Equiv.Perm.mem_supportFinset_iff.mp hx) (σ.injective h)
      have h2 : σ (σ x) = π (σ x) := hmem.2 (σ x) hσx
      rw [← h1, ← h2]
    by_cases h3 : 3 ≤ σ.supportFinset.card
    · rw [ite_eq_left h3]
      have hfilt : σ.supportFinset.filter (fun x => (π ^ 2) x ≠ x) = σ.supportFinset := by
        apply Finset.filter_true_of_mem; intro x hx
        rw [hπ2 x hx]
        intro heq
        have hpow_eq : σ ^ 2 = 1 := by
          refine Equiv.Perm.ext fun y => ?_
          by_cases hy : y ∈ σ.supportFinset
          · obtain ⟨m, hm⟩ := hcyc.sameCycle (Equiv.Perm.mem_supportFinset_iff.mp hx)
              (Equiv.Perm.mem_supportFinset_iff.mp hy)
            rw [← hm]
            have hc : (σ ^ 2) * (σ ^ m) = (σ ^ m) * (σ ^ 2) := by
              rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
            have h1 := congrArg (fun f : Equiv.Perm (Fin q) => f x) hc
            simp only [Equiv.Perm.mul_apply] at h1
            rw [Equiv.Perm.one_apply]
            exact h1.trans (congrArg (σ ^ m) heq)
          · have hfy := Equiv.Perm.notMem_supportFinset_iff.mp hy
            simp [pow_two, Equiv.Perm.mul_apply, hfy]
        have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one hpow_eq
        have hord : orderOf σ = σ.supportFinset.card := hcyc.orderOf
        rw [hord] at hdvd
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega
      rw [hfilt]
    · rw [ite_eq_right h3]
      have hcard2 : σ.supportFinset.card = 2 := by omega
      have hord : orderOf σ = σ.supportFinset.card := hcyc.orderOf
      have hsq1 : σ ^ 2 = 1 := by
        have := pow_orderOf_eq_one σ
        rwa [hord, hcard2] at this
      have hfilt : σ.supportFinset.filter (fun x => (π ^ 2) x ≠ x) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr; intro x hx
        rw [hπ2 x hx, hsq1]; simp
      rw [hfilt, Finset.card_empty]
  rw [Finset.sum_congr rfl hterm]
  have hct_eq : π.cycleType = π.cycleFactorsFinset.val.map (fun σ => σ.supportFinset.card) :=
    Equiv.Perm.cycleType_def π
  rw [hct_eq, Multiset.filter_map]
  change ∑ σ ∈ π.cycleFactorsFinset, (if 3 ≤ σ.supportFinset.card then σ.supportFinset.card else 0)
      = ((π.cycleFactorsFinset.val.filter (fun σ => 3 ≤ σ.supportFinset.card)).map
          (fun σ => σ.supportFinset.card)).sum
  rw [show ((π.cycleFactorsFinset.val.filter (fun σ => 3 ≤ σ.supportFinset.card)).map
        (fun σ => σ.supportFinset.card)).sum
      = ∑ σ ∈ π.cycleFactorsFinset.filter (fun σ => 3 ≤ σ.supportFinset.card), σ.supportFinset.card from rfl,
      Finset.sum_filter]

/-- `movedCount (π ^ 2) ≠ 2` for every permutation `π`. -/
private lemma movedCount_sq_ne_two {q : ℕ} (π : Equiv.Perm (Fin q)) :
    movedCount (π ^ 2) ≠ 2 := by
  rw [movedCount_sq_eq_sum_big_cycles]
  intro h2
  have hne : (π.cycleType.filter (fun c => 3 ≤ c)) ≠ 0 := by
    intro h0; rw [h0] at h2; simp at h2
  obtain ⟨c0, hc0⟩ := Multiset.exists_mem_of_ne_zero hne
  have hadd := Multiset.sum_cons c0 ((π.cycleType.filter (fun c => 3 ≤ c)).erase c0)
  rw [Multiset.cons_erase hc0] at hadd
  have hge := (Multiset.mem_filter.mp hc0).2
  omega

/-- A derangement on an odd number of points cannot be an involution. -/
private lemma movedCount_sq_ne_zero_of_derangement_odd {q : ℕ} (hodd : Odd q)
    {π : Equiv.Perm (Fin q)} (hder : ∀ x : Fin q, π x ≠ x) :
    movedCount (π ^ 2) ≠ 0 := by
  rw [movedCount_sq_eq_sum_big_cycles]
  intro h0
  have hall2 : ∀ c ∈ π.cycleType, c = 2 := fun c hc => by
    have hge2 := Equiv.Perm.two_le_of_mem_cycleType hc
    by_contra hne2
    have hge3 : 3 ≤ c := by omega
    have hm : c ∈ π.cycleType.filter (fun d => 3 ≤ d) := Multiset.mem_filter.mpr ⟨hc, hge3⟩
    have hadd := Multiset.sum_cons c ((π.cycleType.filter (fun d => 3 ≤ d)).erase c)
    rw [Multiset.cons_erase hm] at hadd
    omega
  have hsum : π.cycleType.sum = q := by
    rw [Equiv.Perm.sum_cycleType, show π.supportFinset = Finset.univ by
      ext x; simp [Equiv.Perm.mem_supportFinset_iff, hder x], Finset.card_univ, Fintype.card_fin]
  have hev : Even π.cycleType.sum := by
    rw [Multiset.eq_replicate.mpr ⟨rfl, hall2⟩]; simp [even_iff_two_dvd]
  rw [hsum] at hev
  rcases hodd with ⟨t, ht⟩; rcases hev with ⟨s, hs⟩; omega

private lemma movedCount_sq_ge_three_of_derangement_odd {q : ℕ} (hodd : Odd q)
    {π : Equiv.Perm (Fin q)} (hder : ∀ x : Fin q, π x ≠ x) :
    3 ≤ movedCount (π ^ 2) := by
  have h0 := movedCount_sq_ne_zero_of_derangement_odd hodd hder
  have h1 := movedCount_ne_one (π ^ 2)
  have h2 := movedCount_sq_ne_two π
  omega

/-- If `π` is a derangement on an odd number of points and `movedCount (π ^ 2) = 3`,
then `GoodMatchingLaw π π⁻¹`. -/
private lemma goodMatchingLaw_of_derangement_sq_three {q : ℕ} (hodd : Odd q)
    {π : Equiv.Perm (Fin q)} (hder : ∀ x : Fin q, π x ≠ x)
    (hsq3 : movedCount (π ^ 2) = 3) :
    GoodMatchingLaw π π⁻¹ := by
  have hsupp_eq : π.supportFinset = Finset.univ := by
    ext x; simp [Equiv.Perm.mem_supportFinset_iff, hder x]
  have hsum_q : π.cycleType.sum = q := by
    rw [Equiv.Perm.sum_cycleType, hsupp_eq, Finset.card_univ, Fintype.card_fin]
  have hbig_sum : (π.cycleType.filter (fun c => 3 ≤ c)).sum = 3 := by
    rw [← movedCount_sq_eq_sum_big_cycles]; exact hsq3
  have hge2 : ∀ c ∈ π.cycleType, 2 ≤ c := fun c hc => Equiv.Perm.two_le_of_mem_cycleType hc
  have hbig_eq : π.cycleType.filter (fun c => 3 ≤ c) = {3} := by
    have hmem : ∀ c ∈ π.cycleType.filter (fun c => 3 ≤ c), 3 ≤ c := fun c hc => (Multiset.mem_filter.mp hc).2
    have hne : (π.cycleType.filter (fun c => 3 ≤ c)) ≠ 0 := by
      intro h0; rw [h0] at hbig_sum; simp at hbig_sum
    obtain ⟨c0, hc0⟩ := Multiset.exists_mem_of_ne_zero hne
    have hadd0 := Multiset.sum_cons c0 ((π.cycleType.filter (fun c => 3 ≤ c)).erase c0)
    rw [Multiset.cons_erase hc0] at hadd0
    have hc0_eq : c0 = 3 := by have := hmem c0 hc0; omega
    subst hc0_eq
    have hrest : ((π.cycleType.filter (fun c => 3 ≤ c)).erase 3).sum = 0 := by omega
    have hrest0 : (π.cycleType.filter (fun c => 3 ≤ c)).erase 3 = 0 := by
      by_contra hne'
      obtain ⟨c1, hc1⟩ := Multiset.exists_mem_of_ne_zero hne'
      have hadd1 := Multiset.sum_cons c1 (((π.cycleType.filter (fun c => 3 ≤ c)).erase 3).erase c1)
      rw [Multiset.cons_erase hc1] at hadd1
      have h2 := hmem c1 (Multiset.mem_of_mem_erase hc1)
      omega
    rw [← Multiset.cons_erase hc0, hrest0]; rfl
  have hsmall_eq : π.cycleType.filter (fun c => ¬ 3 ≤ c)
      = Multiset.replicate (π.cycleType.filter (fun c => ¬ 3 ≤ c)).card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, fun c hc => by
      have := hge2 c (Multiset.mem_filter.mp hc).1
      have := (Multiset.mem_filter.mp hc).2; omega⟩
  have hct_split : π.cycleType
      = π.cycleType.filter (fun c => ¬ 3 ≤ c) + π.cycleType.filter (fun c => 3 ≤ c) :=
    (Multiset.filter_add_not (fun c => 3 ≤ c) π.cycleType).symm.trans (add_comm _ _)
  let r : ℕ := (π.cycleType.filter (fun c => ¬ 3 ≤ c)).card
  have hct_final : π.cycleType = Multiset.replicate r 2 + {3} := by
    rw [hct_split, hsmall_eq, hbig_eq]
  refine ⟨r, hct_final, ?_, Or.inr rfl⟩
  rw [hct_final] at hsum_q
  simpa [Multiset.sum_replicate, mul_comm] using hsum_q

/-- The elementary 4-set matching-cover lower bound and equality characterization:
for derangements `A, B, C` on an odd `q`,
`movedCount (B * A) + movedCount (B⁻¹ * C) + movedCount (C * A⁻¹) ≥ 3`,
and equality holds iff `GoodMatchingLaw A A⁻¹` and `B, C ∈ {A, A⁻¹}`. -/
private lemma four_set_matching_bound {q : ℕ} (hodd : Odd q)
    {A B C : Equiv.Perm (Fin q)}
    (hA : ∀ x, A x ≠ x) :
    3 ≤ movedCount (B * A) + movedCount (B⁻¹ * C) + movedCount (C * A⁻¹) ∧
    (movedCount (B * A) + movedCount (B⁻¹ * C) + movedCount (C * A⁻¹) = 3 →
      GoodMatchingLaw A A⁻¹ ∧ (B = A ∨ B = A⁻¹) ∧ (C = A ∨ C = A⁻¹)) := by
  let p1 := B * A
  let p2 := B⁻¹ * C
  let p3 := C * A⁻¹
  change 3 ≤ movedCount p1 + movedCount p2 + movedCount p3 ∧
    (movedCount p1 + movedCount p2 + movedCount p3 = 3 →
      GoodMatchingLaw A A⁻¹ ∧ (B = A ∨ B = A⁻¹) ∧ (C = A ∨ C = A⁻¹))
  have hge2_of_ne0 : ∀ π : Equiv.Perm (Fin q), movedCount π ≠ 0 → 2 ≤ movedCount π := fun π h0 => by
    have h1 := movedCount_ne_one π; omega
  have hA2_ge3 : 3 ≤ movedCount (A ^ 2) := movedCount_sq_ge_three_of_derangement_odd hodd hA
  have hinvA2 : movedCount (A⁻¹ ^ 2) = movedCount (A ^ 2) := by
    have : A⁻¹ ^ 2 = (A ^ 2)⁻¹ := by rw [pow_two, pow_two, mul_inv_rev]
    rw [this, movedCount_inv]
  by_cases h1 : movedCount p1 = 0
  · have e1 : B * A = 1 := eq_one_of_movedCount_eq_zero h1
    have hBA : B = A⁻¹ := eq_inv_of_mul_eq_one_left e1
    by_cases h2 : movedCount p2 = 0
    · have e2 : B⁻¹ * C = 1 := eq_one_of_movedCount_eq_zero h2
      have hBC : B = C := eq_of_inv_mul_eq_one e2
      have hCA : C = A⁻¹ := hBC.symm.trans hBA
      have hp3 : movedCount p3 = movedCount (A ^ 2) := by
        rw [show p3 = A⁻¹ ^ 2 by dsimp [p3]; rw [hCA, pow_two], hinvA2]
      refine ⟨by omega, fun heq => ?_⟩
      have hsq3 : movedCount (A ^ 2) = 3 := by omega
      exact ⟨goodMatchingLaw_of_derangement_sq_three hodd hA hsq3, Or.inr hBA, Or.inr hCA⟩
    · by_cases h3 : movedCount p3 = 0
      · have e3 : C * A⁻¹ = 1 := eq_one_of_movedCount_eq_zero h3
        have hCA : C = A := eq_of_mul_inv_eq_one e3
        have hp2 : movedCount p2 = movedCount (A ^ 2) := by
          rw [show p2 = A ^ 2 by dsimp [p2]; rw [hBA, hCA, inv_inv, pow_two]]
        refine ⟨by omega, fun heq => ?_⟩
        have hsq3 : movedCount (A ^ 2) = 3 := by omega
        exact ⟨goodMatchingLaw_of_derangement_sq_three hodd hA hsq3, Or.inr hBA, Or.inl hCA⟩
      · have h2ge := hge2_of_ne0 p2 h2
        have h3ge := hge2_of_ne0 p3 h3
        exact ⟨by omega, fun heq => by omega⟩
  · have h1ge := hge2_of_ne0 p1 h1
    by_cases h2 : movedCount p2 = 0
    · have e2 : B⁻¹ * C = 1 := eq_one_of_movedCount_eq_zero h2
      have hBC : B = C := eq_of_inv_mul_eq_one e2
      by_cases h3 : movedCount p3 = 0
      · have e3 : C * A⁻¹ = 1 := eq_one_of_movedCount_eq_zero h3
        have hCA : C = A := eq_of_mul_inv_eq_one e3
        have hp1 : movedCount p1 = movedCount (A ^ 2) := by
          rw [show p1 = A ^ 2 by dsimp [p1]; rw [hBC, hCA, pow_two]]
        refine ⟨by omega, fun heq => ?_⟩
        have hsq3 : movedCount (A ^ 2) = 3 := by omega
        exact ⟨goodMatchingLaw_of_derangement_sq_three hodd hA hsq3, Or.inl (hBC.trans hCA), Or.inl hCA⟩
      · have h3ge := hge2_of_ne0 p3 h3
        exact ⟨by omega, fun heq => by omega⟩
    · have h2ge := hge2_of_ne0 p2 h2
      exact ⟨by omega, fun heq => by omega⟩

/-- Gauge transformation of a DP-cover by vertex relabellings `g : Fin k → Perm (Fin q)`. -/
def gaugeDPCover {k q : ℕ} (g : Fin k → Equiv.Perm (Fin q)) (cov : FullDPCover k q) :
    FullDPCover k q where
  match_ i j := g j * cov.match_ i j * (g i)⁻¹
  symm i j hne := by
    rw [cov.symm i j hne]; group

lemma dpColoringCount_gaugeDPCover {k q : ℕ} (g : Fin k → Equiv.Perm (Fin q))
    (cov : FullDPCover k q) :
    dpColoringCount (gaugeDPCover g cov) = dpColoringCount cov := by
  unfold dpColoringCount
  let e : (Fin k → Fin q) ≃ (Fin k → Fin q) :=
    { toFun := fun c i => (g i)⁻¹ (c i)
      invFun := fun c i => g i (c i)
      left_inv := fun c => funext fun i => by simp
      right_inv := fun c => funext fun i => by simp }
  refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
  · intro c hc
    have hdp := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij heq => hdp i j hij ?_⟩
    have h1 := congrArg (g j) heq
    simpa [e, gaugeDPCover, Equiv.Perm.mul_apply] using h1
  · intro c1 _ c2 _ h; exact e.injective h
  · intro c hc
    have hdp := (Finset.mem_filter.mp hc).2
    refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij heq => hdp i j hij ?_⟩,
      e.apply_symm_apply c⟩
    have h1 := congrArg (⇑((g j)⁻¹)) heq
    simpa [e, gaugeDPCover, Equiv.Perm.mul_apply] using h1

lemma tau_gaugeDPCover {k q : ℕ} (hq : 0 < q) (g : Fin k → Equiv.Perm (Fin q))
    (cov : FullDPCover k q) :
    tau (fun _ : Fin q => (q : ℝ)⁻¹) (coverRel (gaugeDPCover g cov))
      = tau (fun _ : Fin q => (q : ℝ)⁻¹) (coverRel cov) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold tau
  apply Finset.sum_congr rfl; intro S hS
  have hcard : S.card = 3 := mem_triangles.mp hS
  let eS := S.orderEmbOfFin hcard
  have hSeq : S = {eS 0, eS 1, eS 2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      let t := (S.orderIsoOfFin hcard).symm ⟨x, hx⟩
      have ht : eS t = x := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨x, hx⟩)
      have hcases : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
      rcases hcases t with h0 | h1 | h2
      · rw [h0] at ht; exact Or.inl ht.symm
      · rw [h1] at ht; exact Or.inr (Or.inl ht.symm)
      · rw [h2] at ht; exact Or.inr (Or.inr ht.symm)
    · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S hcard _
  rw [hSeq]
  have h1 := pGraph_triangle_coverRel hq (gaugeDPCover g cov)
    (eS.strictMono (by decide : (0 : Fin 3) < 1)) (eS.strictMono (by decide : (1 : Fin 3) < 2))
  have h2 := pGraph_triangle_coverRel hq cov
    (eS.strictMono (by decide : (0 : Fin 3) < 1)) (eS.strictMono (by decide : (1 : Fin 3) < 2))
  have hcard_eq : (Finset.univ.filter (fun x : Fin q =>
        (gaugeDPCover g cov).match_ (eS 1) (eS 2) ((gaugeDPCover g cov).match_ (eS 0) (eS 1) x)
          = (gaugeDPCover g cov).match_ (eS 0) (eS 2) x)).card
      = (Finset.univ.filter (fun x : Fin q =>
        cov.match_ (eS 1) (eS 2) (cov.match_ (eS 0) (eS 1) x)
          = cov.match_ (eS 0) (eS 2) x)).card := by
    refine Finset.card_bij (fun x _ => (g (eS 0))⁻¹ x) ?_ (fun _ _ _ _ h => (g (eS 0))⁻¹.injective h) ?_
    · intro x hx
      have hfx := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (g (eS 2)).injective ?_⟩
      simpa [gaugeDPCover, Equiv.Perm.mul_apply] using hfx
    · intro y hy
      have hfy := (Finset.mem_filter.mp hy).2
      refine ⟨g (eS 0) y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa [gaugeDPCover, Equiv.Perm.mul_apply] using congrArg (g (eS 2)) hfy
  rw [hcard_eq] at h1
  exact mul_left_cancel₀ (pow_ne_zero 3 hqR) (h1.trans h2.symm)

lemma omega_gaugeDPCover {k q : ℕ} (hq : 0 < q) (g : Fin k → Equiv.Perm (Fin q))
    (cov : FullDPCover k q) :
    omega (fun _ : Fin q => (q : ℝ)⁻¹) (coverRel (gaugeDPCover g cov))
      = omega (fun _ : Fin q => (q : ℝ)⁻¹) (coverRel cov) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold omega
  apply Finset.sum_congr rfl; intro H hH
  obtain ⟨emb, hemb_inj, hemb_iff, hemb_surj⟩ := mem_fourCycles.mp hH
  have hHeq : H = SimpleGraph.fromEdgeSet
      ({s(emb 0, emb 1), s(emb 1, emb 2), s(emb 2, emb 3), s(emb 3, emb 0)} : Set (Sym2 (Fin k))) := by
    ext x y; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · intro hxy; refine ⟨?_, H.ne_of_adj hxy⟩
      obtain ⟨i, j, rfl, rfl⟩ := hemb_surj x y hxy
      have hc := (hemb_iff i j).mp hxy
      have hcases : ∀ a b : Fin 4, cycle4Adj a b →
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
          (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
        unfold cycle4Adj; decide
      rcases hcases i j hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · rintro ⟨h, _⟩
      rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hemb_iff 0 1).mpr (Or.inl rfl)
      · exact (hemb_iff 1 0).mpr (Or.inr rfl)
      · exact (hemb_iff 1 2).mpr (Or.inl rfl)
      · exact (hemb_iff 2 1).mpr (Or.inr rfl)
      · exact (hemb_iff 2 3).mpr (Or.inl rfl)
      · exact (hemb_iff 3 2).mpr (Or.inr rfl)
      · exact (hemb_iff 3 0).mpr (Or.inl rfl)
      · exact (hemb_iff 0 3).mpr (Or.inr rfl)
  have h1 := omegaComponent_fourCycle_coverRel hq (gaugeDPCover g cov)
    (hemb_inj.ne (by decide)) (hemb_inj.ne (by decide)) (hemb_inj.ne (by decide))
    (hemb_inj.ne (by decide)) (hemb_inj.ne (by decide)) (hemb_inj.ne (by decide)) hHeq
  have h2 := omegaComponent_fourCycle_coverRel hq cov
    (hemb_inj.ne (by decide)) (hemb_inj.ne (by decide)) (hemb_inj.ne (by decide))
    (hemb_inj.ne (by decide)) (hemb_inj.ne (by decide)) (hemb_inj.ne (by decide)) hHeq
  have hmono : movedCount ((gaugeDPCover g cov).match_ (emb 3) (emb 0)
        * (gaugeDPCover g cov).match_ (emb 2) (emb 3)
        * (gaugeDPCover g cov).match_ (emb 1) (emb 2)
        * (gaugeDPCover g cov).match_ (emb 0) (emb 1))
      = movedCount (cov.match_ (emb 3) (emb 0) * cov.match_ (emb 2) (emb 3)
        * cov.match_ (emb 1) (emb 2) * cov.match_ (emb 0) (emb 1)) := by
    have hconj : (gaugeDPCover g cov).match_ (emb 3) (emb 0)
          * (gaugeDPCover g cov).match_ (emb 2) (emb 3)
          * (gaugeDPCover g cov).match_ (emb 1) (emb 2)
          * (gaugeDPCover g cov).match_ (emb 0) (emb 1)
        = g (emb 0) * (cov.match_ (emb 3) (emb 0) * cov.match_ (emb 2) (emb 3)
          * cov.match_ (emb 1) (emb 2) * cov.match_ (emb 0) (emb 1)) * (g (emb 0))⁻¹ := by
      dsimp [gaugeDPCover]; group
    rw [hconj, movedCount_conj]
  rw [hmono] at h1
  exact mul_left_cancel₀ (pow_ne_zero 4 hqR) (h1.trans h2.symm)

/-- Reindexing vertices of a DP-cover by a permutation `σ : Fin k ≃ Fin k` preserves `dpColoringCount`. -/
def reindexDPCover {k q : ℕ} (σ : Fin k ≃ Fin k) (cov : FullDPCover k q) :
    FullDPCover k q where
  match_ i j := cov.match_ (σ i) (σ j)
  symm i j hne := cov.symm (σ i) (σ j) (σ.injective.ne hne)

lemma dpColoringCount_reindexDPCover {k q : ℕ} (σ : Fin k ≃ Fin k) (cov : FullDPCover k q) :
    dpColoringCount (reindexDPCover σ cov) = dpColoringCount cov := by
  have hiff_all : ∀ (c : Fin k → Fin q),
      IsDPColoring cov c ↔ ∀ i j : Fin k, i ≠ j → c j ≠ cov.match_ i j (c i) := by
    intro c; constructor
    · intro h i j hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h i j hlt
      · intro heq; apply h j i hgt
        rw [cov.symm i j hne, heq]; simp
    · intro h i j hij; exact h i j (ne_of_lt hij)
  have hiff_all' : ∀ (c : Fin k → Fin q),
      IsDPColoring (reindexDPCover σ cov) c ↔ ∀ i j : Fin k, i ≠ j → c j ≠ (reindexDPCover σ cov).match_ i j (c i) := by
    intro c; constructor
    · intro h i j hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h i j hlt
      · intro heq; apply h j i hgt
        rw [(reindexDPCover σ cov).symm i j hne, heq]; simp
    · intro h i j hij; exact h i j (ne_of_lt hij)
  unfold dpColoringCount
  let e : (Fin k → Fin q) ≃ (Fin k → Fin q) :=
    { toFun := fun c i => c (σ.symm i)
      invFun := fun c i => c (σ i)
      left_inv := fun c => funext fun i => by simp
      right_inv := fun c => funext fun i => by simp }
  refine Finset.card_bij (fun c _ => e c) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro c hc
    have hdp := (hiff_all' c).mp (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_all (e c)).mpr fun i j hne => ?_⟩
    simpa [e, reindexDPCover] using hdp (σ.symm i) (σ.symm j) (σ.symm.injective.ne hne)
  · intro c hc
    have hdp := (hiff_all c).mp (Finset.mem_filter.mp hc).2
    refine ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_all' (e.symm c)).mpr fun i j hne => ?_⟩,
      e.apply_symm_apply c⟩
    simpa [e, reindexDPCover] using hdp (σ i) (σ j) (σ.injective.ne hne)

set_option maxHeartbeats 800000 in
/-- **Theorem 1.4 (odd case)**: for every `k ≥ 4`, there exists `q0` such that
for all odd `q ≥ q0`, `dualDPColorFunction k q = W_k(q, 1)`. -/
theorem dualDPColorFunction_odd_eventually (k : ℕ) (hk : 4 ≤ k) :
    ∃ q0 : ℕ, 2 * k + 3 ≤ q0 ∧ ∀ q : ℕ, Odd q → q0 ≤ q →
      (dualDPColorFunction k q : ℝ) = Wk k q 1 := by
  let K5 : ℝ := 3 * (k : ℝ) * (2 : ℝ) ^ (Nat.choose k 2)
  let K8 : ℝ := 8 * Nk k
  let D : ℝ := 3 * (Nat.choose k 4 : ℝ)
  let Ctot : ℝ := 2 * (K5 + K8 * D) + 2
  let q0 : ℕ := max (max (2 * k + 3) (Nat.ceil (16 * Nk k) + 1)) (Nat.ceil Ctot + 1)
  refine ⟨q0, le_trans (le_max_left _ _) (le_max_left _ _), fun q hodd hq => ?_⟩
  have h2k : 2 * k + 3 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  obtain ⟨cov0, hcov0⟩ := dpColoringCount_constDPCover_odd hk hodd h2k
  have hEq : dualDPColorFunction k q = dpColoringCount cov0 := by
    apply dualDPColorFunction_eq_of_isGreatest _ ⟨cov0, rfl⟩
    intro cov
    by_contra hlt; push Not at hlt
    have hgtR : Wk k q 1 < (dpColoringCount cov : ℝ) := by
      rw [← hcov0]; exact_mod_cast hlt
    have hGk_lt : Gk k q 1 < (dpColoringCount cov : ℝ) / (q : ℝ) ^ k := by
      unfold Gk; rw [show (q : ℝ) - 3 + 3 * 1 = (q : ℝ) by ring]
      exact (div_lt_div_iff_of_pos_right (pow_pos hqR k)).mpr hgtR
    let μ : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
    have hcl := closure_dpCover hk hqpos cov
    have hsharp := Bk_sub_Gk_one_le_sharp hk hodd h2k
    have h16 : 16 * Nk k ≤ (q : ℝ) := by
      have hceil : Nat.ceil (16 * Nk k) ≤ q :=
        le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hCtot_lt : Ctot < (q : ℝ) := by
      have h1 := Nat.le_ceil Ctot
      have h2 : Nat.ceil Ctot + 1 ≤ q := le_trans (le_max_right _ _) hq
      have h2R : (Nat.ceil Ctot : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h2
      linarith
    have hhalf1 : (1 / 2 : ℝ) ≤ 1 - Nk k * (q : ℝ)⁻¹ := by
      have : Nk k * (q : ℝ)⁻¹ ≤ 1 / 16 := by rw [mul_inv_le_iff₀ hqR]; linarith [Nk_nonneg k]
      linarith
    have hhalf2 : (1 / 2 : ℝ) ≤ 1 - K8 * (q : ℝ)⁻¹ := by
      have : K8 * (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hqR]; dsimp [K8]; linarith [Nk_nonneg k]
      linarith
    have htau0 : 0 ≤ tau μ (coverRel cov) := tau_nonneg (fun _ => by positivity) _
    have homega0 : 0 ≤ omega μ (coverRel cov) := omega_nonneg (fun _ => by positivity) _
    have hdef : (1 - Nk k * (q : ℝ)⁻¹) * tau μ (coverRel cov)
        + (1 - K8 * (q : ℝ)⁻¹) * omega μ (coverRel cov)
        ≤ D * ((q : ℝ)⁻¹) ^ 4 + K5 * ((q : ℝ)⁻¹) ^ 5 := by
      dsimp [D, K5, K8]; linarith
    -- Every triangle count is a nonnegative integer; deduce `tau = 0`.
    have hq3_tau_lt : (q : ℝ) ^ 3 * tau μ (coverRel cov) < 1 := by
      have hinv_le1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hqpos)
      have hpow5 : ((q : ℝ)⁻¹) ^ 5 ≤ ((q : ℝ)⁻¹) ^ 4 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hqR.le) hinv_le1 (by omega)
      have h1 : (1 / 2 : ℝ) * tau μ (coverRel cov) ≤ (D + K5) * ((q : ℝ)⁻¹) ^ 4 := by
        have := mul_le_mul_of_nonneg_right hhalf1 htau0
        have := mul_nonneg (by linarith : 0 ≤ 1 - K8 * (q : ℝ)⁻¹) homega0
        have := mul_le_mul_of_nonneg_left hpow5 (by positivity : 0 ≤ K5)
        linarith
      have hq3 : (q : ℝ) ^ 3 * tau μ (coverRel cov) ≤ 2 * (D + K5) * (q : ℝ)⁻¹ := by
        have hm := mul_le_mul_of_nonneg_left (by linarith : tau μ (coverRel cov) ≤ 2 * (D + K5) * ((q : ℝ)⁻¹) ^ 4)
          (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 3)
        exact hm.trans_eq (by field_simp [hqR.ne'])
      have hle_C : 2 * (D + K5) ≤ Ctot := by
        dsimp [Ctot]
        have hK81 : (1 : ℝ) ≤ K8 := by
          dsimp [K8]; unfold Nk; rw [Acoef_eq_choose_two]
          have : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.choose k 2 := one_le_pow₀ (by norm_num)
          linarith
        have hD1 : (1 : ℝ) ≤ D := by
          dsimp [D]
          have : 1 ≤ Nat.choose k 4 := Nat.choose_pos hk
          have : (1 : ℝ) ≤ (Nat.choose k 4 : ℝ) := by exact_mod_cast this
          linarith
        nlinarith
      have hmul : Ctot * (q : ℝ)⁻¹ < 1 := by rw [mul_inv_lt_iff₀ hqR]; linarith
      calc (q : ℝ) ^ 3 * tau μ (coverRel cov)
          ≤ 2 * (D + K5) * (q : ℝ)⁻¹ := hq3
        _ ≤ Ctot * (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hle_C (inv_nonneg.mpr hqR.le)
        _ < 1 := hmul
    -- Show every triangle in `cov` has zero consistent triples.
    have htri_zero : ∀ (a b c : Fin k), a ≠ b → b ≠ c → a ≠ c →
        ∀ x : Fin q, cov.match_ b c (cov.match_ a b x) ≠ cov.match_ a c x := by
      have hord_zero : ∀ (a b c : Fin k), a < b → b < c →
          ∀ x : Fin q, cov.match_ b c (cov.match_ a b x) ≠ cov.match_ a c x := by
        intro a b c hab hbc
        have hac : a < c := lt_trans hab hbc
        have hmem : ({a, b, c} : Finset (Fin k)) ∈ triangles k := by
          rw [mem_triangles]
          have : [a, b, c].Nodup := by simp [ne_of_lt hab, ne_of_lt hac, ne_of_lt hbc]
          simpa using List.toFinset_card_of_nodup this
        have hsingle : pGraph μ (coverRel cov) (cliqueOn {a, b, c}) ≤ tau μ (coverRel cov) :=
          Finset.single_le_sum (fun S _ => pGraph_nonneg (fun _ => by positivity) _ _) hmem
        have hlt1 : ((Finset.univ.filter (fun x : Fin q =>
            cov.match_ b c (cov.match_ a b x) = cov.match_ a c x)).card : ℝ) < 1 := by
          rw [← pGraph_triangle_coverRel hqpos cov hab hbc]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsingle (by positivity)) hq3_tau_lt
        have hcard0 : (Finset.univ.filter (fun x : Fin q =>
            cov.match_ b c (cov.match_ a b x) = cov.match_ a c x)).card = 0 := by
          have hlt1N : (Finset.univ.filter (fun x : Fin q =>
              cov.match_ b c (cov.match_ a b x) = cov.match_ a c x)).card < 1 := by
            exact_mod_cast hlt1
          omega
        intro x hx
        have hpos : 0 < (Finset.univ.filter (fun z : Fin q =>
            cov.match_ b c (cov.match_ a b z) = cov.match_ a c z)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        omega
      intro a b c hab hbc hac x hx
      have hsym : ∀ u v : Fin k, u ≠ v → ∀ z, cov.match_ v u z = (cov.match_ u v)⁻¹ z :=
        fun u v hne z => by rw [cov.symm u v hne]
      rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
        rcases lt_or_gt_of_ne hac with h3 | h3
      · exact hord_zero a b c h1 h2 x hx
      · exact absurd (lt_trans h1 h2) (not_lt.mpr h3.le)
      · exact hord_zero a c b h3 h2 x (by
          rw [hsym b c hbc, ← hx]; simp)
      · exact hord_zero c a b h3 h1 (cov.match_ a c x) (by
          rw [hsym a c hac, hsym b c hbc]; simp; rw [← hx]; simp)
      · exact hord_zero b a c h1 h3 (cov.match_ a b x) (by
          rw [hsym a b hab, hx]; simp)
      · exact hord_zero b c a h2 h3 (cov.match_ a b x) (by
          rw [hx, hsym a c hac, hsym a b hab]; simp)
      · exact absurd (lt_trans h2 h1) (not_lt.mpr h3.le)
      · exact hord_zero c b a h2 h1 (cov.match_ a c x) (by
          have h1' : cov.match_ c b (cov.match_ a c x) = cov.match_ a b x := by
            rw [hsym b c hbc, ← hx]; simp
          rw [h1', hsym a b hab, hsym a c hac]; simp)
    -- Every 4-cycle loss is a nonnegative integer, and total sum ≤ D = 3 * C(k, 4).
    have hq4_omega_lt : (q : ℝ) ^ 4 * omega μ (coverRel cov) < D + 1 := by
      have hq4_om : (1 - K8 * (q : ℝ)⁻¹) * ((q : ℝ) ^ 4 * omega μ (coverRel cov))
          ≤ D + K5 * (q : ℝ)⁻¹ := by
        have hbd : (1 - K8 * (q : ℝ)⁻¹) * omega μ (coverRel cov)
            ≤ D * ((q : ℝ)⁻¹) ^ 4 + K5 * ((q : ℝ)⁻¹) ^ 5 := by
          have := mul_nonneg (by linarith : 0 ≤ 1 - Nk k * (q : ℝ)⁻¹) htau0
          linarith
        have hm := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 4)
        have hrew := hm.trans_eq (by field_simp [hqR.ne'] :
          (q : ℝ) ^ 4 * (D * ((q : ℝ)⁻¹) ^ 4 + K5 * ((q : ℝ)⁻¹) ^ 5) = D + K5 * (q : ℝ)⁻¹)
        linarith
      have h1 : (1 - K8 * (q : ℝ)⁻¹) * ((q : ℝ) ^ 4 * omega μ (coverRel cov) - D)
          ≤ (K5 + K8 * D) * (q : ℝ)⁻¹ := by linarith
      have hpos_rhs : 0 ≤ K5 + K8 * D := by
        have : 0 ≤ K5 := by positivity
        have : 0 ≤ K8 := by dsimp [K8]; linarith [Nk_nonneg k]
        have : 0 ≤ D := by positivity
        nlinarith
      have h2 : (1 / 2 : ℝ) * ((q : ℝ) ^ 4 * omega μ (coverRel cov) - D)
          ≤ (K5 + K8 * D) * (q : ℝ)⁻¹ := by
        by_cases hneg : (q : ℝ) ^ 4 * omega μ (coverRel cov) - D ≤ 0
        · linarith [mul_nonneg hpos_rhs (inv_nonneg.mpr hqR.le)]
        · push Not at hneg; exact (mul_le_mul_of_nonneg_right hhalf2 hneg.le).trans h1
      have hmul : Ctot * (q : ℝ)⁻¹ < 1 := by rw [mul_inv_lt_iff₀ hqR]; linarith
      have hle_C : 2 * (K5 + K8 * D) ≤ Ctot := by dsimp [Ctot]; linarith
      have hle_C' := mul_le_mul_of_nonneg_right hle_C (inv_nonneg.mpr hqR.le)
      linarith
    -- For every 4-subset `S`, define `loss S := ∑ of the 3 four-cycles on S` (an integer ≥ 3).
    let P4 := (Finset.univ : Finset (Fin k)).powersetCard 4
    let suppV : SimpleGraph (Fin k) → Finset (Fin k) := fun H =>
      Finset.univ.filter (fun v => ∃ w, H.Adj v w)
    have hsupp_mem : ∀ H ∈ fourCycles k, suppV H ∈ P4 := fun H hH => by
      obtain ⟨emb, hemb_inj, hemb_iff, hemb_surj⟩ := mem_fourCycles.mp hH
      have heq : suppV H = Finset.univ.image emb := by
        ext v; simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨w, hvw⟩; obtain ⟨i, _, rfl, _⟩ := hemb_surj v w hvw; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i
          · exact ⟨emb 1, (hemb_iff 0 1).mpr (Or.inl rfl)⟩
          · exact ⟨emb 2, (hemb_iff 1 2).mpr (Or.inl rfl)⟩
          · exact ⟨emb 3, (hemb_iff 2 3).mpr (Or.inl rfl)⟩
          · exact ⟨emb 0, (hemb_iff 3 0).mpr (Or.inl rfl)⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [heq, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    -- Helper: for any 4 distinct vertices, the sum of the 3 four-cycle losses is `≥ 3` and `= 3` implies structure.
    let fourLoss : Fin k → Fin k → Fin k → Fin k → ℕ := fun v0 v1 v2 v3 =>
      movedCount (cov.match_ v3 v0 * cov.match_ v2 v3 * cov.match_ v1 v2 * cov.match_ v0 v1)
      + movedCount (cov.match_ v2 v0 * cov.match_ v3 v2 * cov.match_ v1 v3 * cov.match_ v0 v1)
      + movedCount (cov.match_ v3 v0 * cov.match_ v1 v3 * cov.match_ v2 v1 * cov.match_ v0 v2)
    have hfourLoss_prop : ∀ v0 v1 v2 v3 : Fin k,
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
        3 ≤ fourLoss v0 v1 v2 v3 ∧
        (fourLoss v0 v1 v2 v3 = 3 →
          let A := (cov.match_ v0 v2)⁻¹ * cov.match_ v1 v2 * cov.match_ v0 v1
          let B := (cov.match_ v0 v3)⁻¹ * cov.match_ v2 v3 * cov.match_ v0 v2
          let C := (cov.match_ v0 v3)⁻¹ * cov.match_ v1 v3 * cov.match_ v0 v1
          GoodMatchingLaw A A⁻¹ ∧ (B = A ∨ B = A⁻¹) ∧ (C = A ∨ C = A⁻¹)) := by
      intro v0 v1 v2 v3 h01 h02 h03 h12 h13 h23
      let A := (cov.match_ v0 v2)⁻¹ * cov.match_ v1 v2 * cov.match_ v0 v1
      let B := (cov.match_ v0 v3)⁻¹ * cov.match_ v2 v3 * cov.match_ v0 v2
      let C := (cov.match_ v0 v3)⁻¹ * cov.match_ v1 v3 * cov.match_ v0 v1
      have hA_der : ∀ x, A x ≠ x := fun x hx => by
        apply htri_zero v0 v1 v2 h01 h12 h02 x
        have := congrArg (cov.match_ v0 v2) hx
        simpa [A, Equiv.Perm.mul_apply] using this
      have hm1 : movedCount (cov.match_ v3 v0 * cov.match_ v2 v3 * cov.match_ v1 v2 * cov.match_ v0 v1)
          = movedCount (B * A) := by
        congr 1; dsimp [A, B]; rw [cov.symm v0 v3 h03]; group
      have hm2 : movedCount (cov.match_ v2 v0 * cov.match_ v3 v2 * cov.match_ v1 v3 * cov.match_ v0 v1)
          = movedCount (B⁻¹ * C) := by
        congr 1; dsimp [B, C]; rw [cov.symm v0 v2 h02, cov.symm v2 v3 h23]; group
      have hm3 : movedCount (cov.match_ v3 v0 * cov.match_ v1 v3 * cov.match_ v2 v1 * cov.match_ v0 v2)
          = movedCount (C * A⁻¹) := by
        congr 1; dsimp [A, C]; rw [cov.symm v0 v3 h03, cov.symm v1 v2 h12]; group
      have heq_loss : fourLoss v0 v1 v2 v3 = movedCount (B * A) + movedCount (B⁻¹ * C) + movedCount (C * A⁻¹) := by
        dsimp [fourLoss]; rw [hm1, hm2, hm3]
      rw [heq_loss]
      exact four_set_matching_bound hodd hA_der
    -- Sum of `q^4 * omegaComponent` over fiber of `S ∈ P4` equals `fourLoss (eS 0) (eS 1) (eS 2) (eS 3)`.
    have hfib_sum : ∀ S ∈ P4,
        (∑ H ∈ (fourCycles k).filter (fun H => suppV H = S), (q : ℝ) ^ 4 * omegaComponent μ (coverRel cov) H)
          = if hS : S.card = 4 then
              let eS := S.orderEmbOfFin hS
              (fourLoss (eS 0) (eS 1) (eS 2) (eS 3) : ℝ)
            else 0 := by
      intro S hS
      have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
      rw [dif_pos hcard]
      let eS := S.orderEmbOfFin hcard
      let mkC4 : (Fin 4 → Fin 4) → SimpleGraph (Fin k) := fun σ =>
        SimpleGraph.fromEdgeSet
          ({s(eS (σ 0), eS (σ 1)), s(eS (σ 1), eS (σ 2)),
            s(eS (σ 2), eS (σ 3)), s(eS (σ 3), eS (σ 0))} : Set (Sym2 (Fin k)))
      let σ1 : Fin 4 → Fin 4 := ![0, 1, 2, 3]
      let σ2 : Fin 4 → Fin 4 := ![0, 1, 3, 2]
      let σ3 : Fin 4 → Fin 4 := ![0, 2, 1, 3]
      have hfib : (fourCycles k).filter (fun H => suppV H = S) = {mkC4 σ1, mkC4 σ2, mkC4 σ3} := by
        have hmem_mk : ∀ σ : Fin 4 → Fin 4, Function.Injective σ →
            mkC4 σ ∈ (fourCycles k).filter (fun H => suppV H = S) := by
          intro σ hσ
          have n01 := hσ.ne (by decide : (0 : Fin 4) ≠ 1)
          have n02 := hσ.ne (by decide : (0 : Fin 4) ≠ 2)
          have n03 := hσ.ne (by decide : (0 : Fin 4) ≠ 3)
          have n12 := hσ.ne (by decide : (1 : Fin 4) ≠ 2)
          have n13 := hσ.ne (by decide : (1 : Fin 4) ≠ 3)
          have n23 := hσ.ne (by decide : (2 : Fin 4) ≠ 3)
          have hadj : ∀ x y, (mkC4 σ).Adj x y ↔
              (x = eS (σ 0) ∧ y = eS (σ 1)) ∨ (x = eS (σ 1) ∧ y = eS (σ 0)) ∨
              (x = eS (σ 1) ∧ y = eS (σ 2)) ∨ (x = eS (σ 2) ∧ y = eS (σ 1)) ∨
              (x = eS (σ 2) ∧ y = eS (σ 3)) ∨ (x = eS (σ 3) ∧ y = eS (σ 2)) ∨
              (x = eS (σ 3) ∧ y = eS (σ 0)) ∨ (x = eS (σ 0) ∧ y = eS (σ 3)) := by
            intro x y; simp only [mkC4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
              Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro ⟨h, _⟩
              rcases h with (h | h) | (h | h) | (h | h) | (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · intro h; refine ⟨?_, ?_⟩
              · rcases h with h | h | h | h | h | h | h | h
                · exact Or.inl (Or.inl h)
                · exact Or.inl (Or.inr h)
                · exact Or.inr (Or.inl (Or.inl h))
                · exact Or.inr (Or.inl (Or.inr h))
                · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
              · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  exact eS.injective.ne (by first | exact n01 | exact n01.symm | exact n12 | exact n12.symm | exact n23 | exact n23.symm | exact n03 | exact n03.symm)
          refine Finset.mem_filter.mpr ⟨mem_fourCycles.mpr ⟨fun i => eS (σ i), eS.injective.comp hσ,
            fun i j => by rw [hadj]; fin_cases i <;> fin_cases j <;> simp [cycle4Adj, eS.injective.eq_iff, n01, n02, n03, n12, n13, n23, n01.symm, n02.symm, n03.symm, n12.symm, n13.symm, n23.symm],
            fun x y hxy => by rw [hadj] at hxy; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                              · exact ⟨0, 1, rfl, rfl⟩
                              · exact ⟨1, 0, rfl, rfl⟩
                              · exact ⟨1, 2, rfl, rfl⟩
                              · exact ⟨2, 1, rfl, rfl⟩
                              · exact ⟨2, 3, rfl, rfl⟩
                              · exact ⟨3, 2, rfl, rfl⟩
                              · exact ⟨3, 0, rfl, rfl⟩
                              · exact ⟨0, 3, rfl, rfl⟩⟩, ?_⟩
          ext v; simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w, hvw⟩; rw [hadj] at hvw
            rcases hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              exact Finset.orderEmbOfFin_mem S hcard _
          · intro hv
            let t := (S.orderIsoOfFin hcard).symm ⟨v, hv⟩
            have ht : eS t = v := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨v, hv⟩)
            obtain ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card σ |>.mpr ⟨hσ, rfl⟩).2 t
            rw [show v = eS (σ i) by rw [← ht, hi]]
            fin_cases i
            · exact ⟨eS (σ 1), (hadj _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
            · exact ⟨eS (σ 2), (hadj _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
            · exact ⟨eS (σ 3), (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
            · exact ⟨eS (σ 0), (hadj _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))⟩
        ext H; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hH
          obtain ⟨hHc, hHs⟩ := Finset.mem_filter.mp hH
          obtain ⟨emb, hemb_inj, hemb_iff, hemb_surj⟩ := mem_fourCycles.mp hHc
          have hmemS : ∀ i : Fin 4, emb i ∈ S := fun i => by
            rw [← hHs]; simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and]
            fin_cases i
            · exact ⟨emb 1, (hemb_iff 0 1).mpr (Or.inl rfl)⟩
            · exact ⟨emb 2, (hemb_iff 1 2).mpr (Or.inl rfl)⟩
            · exact ⟨emb 3, (hemb_iff 2 3).mpr (Or.inl rfl)⟩
            · exact ⟨emb 0, (hemb_iff 3 0).mpr (Or.inl rfl)⟩
          let τ : Fin 4 → Fin 4 := fun i => (S.orderIsoOfFin hcard).symm ⟨emb i, hmemS i⟩
          have hτ_val : ∀ i, eS (τ i) = emb i := fun i =>
            congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨emb i, hmemS i⟩)
          have hτ_inj : Function.Injective τ := fun i j h => hemb_inj (by rw [← hτ_val i, ← hτ_val j, h])
          have hHeq_τ : H = SimpleGraph.fromEdgeSet
              ({s(eS (τ 0), eS (τ 1)), s(eS (τ 1), eS (τ 2)),
                s(eS (τ 2), eS (τ 3)), s(eS (τ 3), eS (τ 0))} : Set (Sym2 (Fin k))) := by
            ext x y; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
              Sym2.eq_iff, hτ_val]
            constructor
            · intro hxy; refine ⟨?_, H.ne_of_adj hxy⟩
              obtain ⟨i, j, rfl, rfl⟩ := hemb_surj x y hxy
              have hc := (hemb_iff i j).mp hxy
              have hall : ∀ a b : Fin 4, cycle4Adj a b →
                  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
                  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
                unfold cycle4Adj; decide
              rcases hall i j hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
              · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
              · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            · rintro ⟨h, _⟩
              rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
                (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact (hemb_iff 0 1).mpr (Or.inl rfl)
              · exact (hemb_iff 1 0).mpr (Or.inr rfl)
              · exact (hemb_iff 1 2).mpr (Or.inl rfl)
              · exact (hemb_iff 2 1).mpr (Or.inr rfl)
              · exact (hemb_iff 2 3).mpr (Or.inl rfl)
              · exact (hemb_iff 3 2).mpr (Or.inr rfl)
              · exact (hemb_iff 3 0).mpr (Or.inl rfl)
              · exact (hemb_iff 0 3).mpr (Or.inr rfl)
          have hset_cases :
              ({s(eS (τ 0), eS (τ 1)), s(eS (τ 1), eS (τ 2)),
                s(eS (τ 2), eS (τ 3)), s(eS (τ 3), eS (τ 0))} : Set (Sym2 (Fin k)))
                = {s(eS 0, eS 1), s(eS 1, eS 2), s(eS 2, eS 3), s(eS 3, eS 0)}
              ∨ ({s(eS (τ 0), eS (τ 1)), s(eS (τ 1), eS (τ 2)),
                  s(eS (τ 2), eS (τ 3)), s(eS (τ 3), eS (τ 0))} : Set (Sym2 (Fin k)))
                = {s(eS 0, eS 1), s(eS 1, eS 3), s(eS 3, eS 2), s(eS 2, eS 0)}
              ∨ ({s(eS (τ 0), eS (τ 1)), s(eS (τ 1), eS (τ 2)),
                  s(eS (τ 2), eS (τ 3)), s(eS (τ 3), eS (τ 0))} : Set (Sym2 (Fin k)))
                = {s(eS 0, eS 2), s(eS 2, eS 1), s(eS 1, eS 3), s(eS 3, eS 0)} := by
            have h01 := hτ_inj.ne (by decide : (0 : Fin 4) ≠ 1)
            have h02 := hτ_inj.ne (by decide : (0 : Fin 4) ≠ 2)
            have h03 := hτ_inj.ne (by decide : (0 : Fin 4) ≠ 3)
            have h12 := hτ_inj.ne (by decide : (1 : Fin 4) ≠ 2)
            have h13 := hτ_inj.ne (by decide : (1 : Fin 4) ≠ 3)
            have h23 := hτ_inj.ne (by decide : (2 : Fin 4) ≠ 3)
            have hfin4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
                ({s(eS a, eS b), s(eS b, eS c), s(eS c, eS d), s(eS d, eS a)} : Set (Sym2 (Fin k)))
                  = {s(eS 0, eS 1), s(eS 1, eS 2), s(eS 2, eS 3), s(eS 3, eS 0)}
                ∨ ({s(eS a, eS b), s(eS b, eS c), s(eS c, eS d), s(eS d, eS a)} : Set (Sym2 (Fin k)))
                  = {s(eS 0, eS 1), s(eS 1, eS 3), s(eS 3, eS 2), s(eS 2, eS 0)}
                ∨ ({s(eS a, eS b), s(eS b, eS c), s(eS c, eS d), s(eS d, eS a)} : Set (Sym2 (Fin k)))
                  = {s(eS 0, eS 2), s(eS 2, eS 1), s(eS 1, eS 3), s(eS 3, eS 0)} := by
              intro a b c d hab hac had hbc hbd hcd
              have hrot : ∀ x y z : Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
                  ({s(eS 0, eS x), s(eS x, eS y), s(eS y, eS z), s(eS z, eS 0)} : Set (Sym2 (Fin k)))
                    = {s(eS 0, eS 1), s(eS 1, eS 2), s(eS 2, eS 3), s(eS 3, eS 0)}
                  ∨ ({s(eS 0, eS x), s(eS x, eS y), s(eS y, eS z), s(eS z, eS 0)} : Set (Sym2 (Fin k)))
                    = {s(eS 0, eS 1), s(eS 1, eS 3), s(eS 3, eS 2), s(eS 2, eS 0)}
                  ∨ ({s(eS 0, eS x), s(eS x, eS y), s(eS y, eS z), s(eS z, eS 0)} : Set (Sym2 (Fin k)))
                    = {s(eS 0, eS 2), s(eS 2, eS 1), s(eS 1, eS 3), s(eS 3, eS 0)} := by
                intro x y z hx hy hz hxy hxz hyz
                have h123 : ∀ u : Fin 4, u ≠ 0 → u = 1 ∨ u = 2 ∨ u = 3 := by
                  intro u hu; fin_cases u <;> [exact absurd rfl hu; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
                rcases h123 x hx with rfl | rfl | rfl <;>
                rcases h123 y hy with rfl | rfl | rfl <;>
                rcases h123 z hz with rfl | rfl | rfl
                all_goals try exact absurd rfl hxy
                all_goals try exact absurd rfl hxz
                all_goals try exact absurd rfl hyz
                · left; rfl
                · right; left; rfl
                · right; right; rfl
                · right; left; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
                    Sym2.eq_swap (a := eS 2) (b := eS 0), Sym2.eq_swap (a := eS 2) (b := eS 3),
                    Sym2.eq_swap (a := eS 3) (b := eS 1), Sym2.eq_swap (a := eS 1) (b := eS 0)]
                  constructor <;> (rintro (h | h | h | h) <;> simp [h])
                · right; right; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
                    Sym2.eq_swap (a := eS 3) (b := eS 0), Sym2.eq_swap (a := eS 3) (b := eS 1),
                    Sym2.eq_swap (a := eS 1) (b := eS 2), Sym2.eq_swap (a := eS 2) (b := eS 0)]
                  constructor <;> (rintro (h | h | h | h) <;> simp [h])
                · left; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
                    Sym2.eq_swap (a := eS 3) (b := eS 0), Sym2.eq_swap (a := eS 3) (b := eS 2),
                    Sym2.eq_swap (a := eS 2) (b := eS 1), Sym2.eq_swap (a := eS 1) (b := eS 0)]
                  constructor <;> (rintro (h | h | h | h) <;> simp [h])
              have hm0 : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
                fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
                all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
                                | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
                                | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
                                | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
              rcases hm0 with rfl | rfl | rfl | rfl
              · exact hrot b c d hab.symm hac.symm had.symm hbc hbd hcd
              · have he : ({s(eS a, eS 0), s(eS 0, eS c), s(eS c, eS d), s(eS d, eS a)} : Set _)
                    = {s(eS 0, eS c), s(eS c, eS d), s(eS d, eS a), s(eS a, eS 0)} := by
                  ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                  constructor <;> (rintro (h | h | h | h) <;> simp [h])
                rw [he]; exact hrot c d a hbc.symm hbd.symm hab hcd hac.symm had.symm
              · have he : ({s(eS a, eS b), s(eS b, eS 0), s(eS 0, eS d), s(eS d, eS a)} : Set _)
                    = {s(eS 0, eS d), s(eS d, eS a), s(eS a, eS b), s(eS b, eS 0)} := by
                  ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                  constructor <;> (rintro (h | h | h | h) <;> simp [h])
                rw [he]; exact hrot d a b hcd.symm hac hbc had.symm hbd.symm hab
              · have he : ({s(eS a, eS b), s(eS b, eS c), s(eS c, eS 0), s(eS 0, eS a)} : Set _)
                    = {s(eS 0, eS a), s(eS a, eS b), s(eS b, eS c), s(eS c, eS 0)} := by
                  ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                  constructor <;> (rintro (h | h | h | h) <;> simp [h])
                rw [he]; exact hrot a b c had hbd hcd hab hac hbc
            exact hfin4 (τ 0) (τ 1) (τ 2) (τ 3) h01 h02 h03 h12 h13 h23
          have hmk1 : mkC4 σ1 = SimpleGraph.fromEdgeSet
              ({s(eS 0, eS 1), s(eS 1, eS 2), s(eS 2, eS 3), s(eS 3, eS 0)} : Set (Sym2 (Fin k))) := by
            dsimp only [mkC4]; rw [show σ1 0 = 0 from rfl, show σ1 1 = 1 from rfl, show σ1 2 = 2 from rfl, show σ1 3 = 3 from rfl]
          have hmk2 : mkC4 σ2 = SimpleGraph.fromEdgeSet
              ({s(eS 0, eS 1), s(eS 1, eS 3), s(eS 3, eS 2), s(eS 2, eS 0)} : Set (Sym2 (Fin k))) := by
            dsimp only [mkC4]; rw [show σ2 0 = 0 from rfl, show σ2 1 = 1 from rfl, show σ2 2 = 3 from rfl, show σ2 3 = 2 from rfl]
          have hmk3 : mkC4 σ3 = SimpleGraph.fromEdgeSet
              ({s(eS 0, eS 2), s(eS 2, eS 1), s(eS 1, eS 3), s(eS 3, eS 0)} : Set (Sym2 (Fin k))) := by
            dsimp only [mkC4]; rw [show σ3 0 = 0 from rfl, show σ3 1 = 2 from rfl, show σ3 2 = 1 from rfl, show σ3 3 = 3 from rfl]
          rw [hHeq_τ]
          rcases hset_cases with h | h | h
          · left; rw [hmk1, h]
          · right; left; rw [hmk2, h]
          · right; right; rw [hmk3, h]
        · rintro (rfl | rfl | rfl)
          · exact hmem_mk σ1 (show Function.Injective (![0, 1, 2, 3] : Fin 4 → Fin 4) by decide)
          · exact hmem_mk σ2 (show Function.Injective (![0, 1, 3, 2] : Fin 4 → Fin 4) by decide)
          · exact hmem_mk σ3 (show Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) by decide)
      have hadjC : ∀ σ : Fin 4 → Fin 4, ∀ x y, (mkC4 σ).Adj x y ↔
          (s(x, y) = s(eS (σ 0), eS (σ 1)) ∨ s(x, y) = s(eS (σ 1), eS (σ 2)) ∨
            s(x, y) = s(eS (σ 2), eS (σ 3)) ∨ s(x, y) = s(eS (σ 3), eS (σ 0))) ∧ x ≠ y := by
        intro σ x y; simp only [mkC4, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      have h12_ne : mkC4 σ1 ≠ mkC4 σ2 := fun h => by
        have h0 : (mkC4 σ1).Adj (eS 1) (eS 2) := (hadjC σ1 _ _).mpr ⟨Or.inr (Or.inl rfl), eS.injective.ne (by decide)⟩
        rw [h] at h0
        have h1 := ((hadjC σ2 _ _).mp h0).1
        simp [σ2, Sym2.eq_iff, eS.injective.eq_iff] at h1
      have h13_ne : mkC4 σ1 ≠ mkC4 σ3 := fun h => by
        have h0 : (mkC4 σ1).Adj (eS 0) (eS 1) := (hadjC σ1 _ _).mpr ⟨Or.inl rfl, eS.injective.ne (by decide)⟩
        rw [h] at h0
        have h1 := ((hadjC σ3 _ _).mp h0).1
        simp [σ3, Sym2.eq_iff, eS.injective.eq_iff] at h1
      have h23_ne : mkC4 σ2 ≠ mkC4 σ3 := fun h => by
        have h0 : (mkC4 σ2).Adj (eS 0) (eS 1) := (hadjC σ2 _ _).mpr ⟨Or.inl rfl, eS.injective.ne (by decide)⟩
        rw [h] at h0
        have h1 := ((hadjC σ3 _ _).mp h0).1
        simp [σ3, Sym2.eq_iff, eS.injective.eq_iff] at h1
      rw [hfib, Finset.sum_insert (by simp [h12_ne, h13_ne]),
          Finset.sum_insert (by simp [h23_ne]), Finset.sum_singleton]
      have h1 := omegaComponent_fourCycle_coverRel hqpos cov
        (eS.injective.ne (by decide : (0 : Fin 4) ≠ 1)) (eS.injective.ne (by decide : (0 : Fin 4) ≠ 2))
        (eS.injective.ne (by decide : (0 : Fin 4) ≠ 3)) (eS.injective.ne (by decide : (1 : Fin 4) ≠ 2))
        (eS.injective.ne (by decide : (1 : Fin 4) ≠ 3)) (eS.injective.ne (by decide : (2 : Fin 4) ≠ 3))
        (rfl : mkC4 σ1 = _)
      have h2 := omegaComponent_fourCycle_coverRel hqpos cov
        (eS.injective.ne (by decide : (0 : Fin 4) ≠ 1)) (eS.injective.ne (by decide : (0 : Fin 4) ≠ 3))
        (eS.injective.ne (by decide : (0 : Fin 4) ≠ 2)) (eS.injective.ne (by decide : (1 : Fin 4) ≠ 3))
        (eS.injective.ne (by decide : (1 : Fin 4) ≠ 2)) (eS.injective.ne (by decide : (3 : Fin 4) ≠ 2))
        (rfl : mkC4 σ2 = _)
      have h3 := omegaComponent_fourCycle_coverRel hqpos cov
        (eS.injective.ne (by decide : (0 : Fin 4) ≠ 2)) (eS.injective.ne (by decide : (0 : Fin 4) ≠ 1))
        (eS.injective.ne (by decide : (0 : Fin 4) ≠ 3)) (eS.injective.ne (by decide : (2 : Fin 4) ≠ 1))
        (eS.injective.ne (by decide : (2 : Fin 4) ≠ 3)) (eS.injective.ne (by decide : (1 : Fin 4) ≠ 3))
        (rfl : mkC4 σ3 = _)
      dsimp only [μ] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      dsimp only [fourLoss]
      push_cast; ring
    -- Total sum of `fourLoss` over all 4-subsets is `≤ 3 * C(k, 4)`, forcing equality on every 4-subset!
    have hsum_nat_le : (∑ S ∈ P4, if hS : S.card = 4 then fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) else 0)
        ≤ 3 * Nat.choose k 4 := by
      have hsumR : ((∑ S ∈ P4, if hS : S.card = 4 then fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) else 0 : ℕ) : ℝ)
          = (q : ℝ) ^ 4 * omega μ (coverRel cov) := by
        unfold omega
        rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := suppV) (t := P4) hsupp_mem]
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro S hS
        rw [hfib_sum S hS]
        have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
        simp [dif_pos hcard]
      have hltR : ((∑ S ∈ P4, if hS : S.card = 4 then fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) else 0 : ℕ) : ℝ)
          < ((3 * Nat.choose k 4 + 1 : ℕ) : ℝ) := by
        rw [hsumR]; push_cast; dsimp [D] at hq4_omega_lt; exact hq4_omega_lt
      have hltN : (∑ S ∈ P4, if hS : S.card = 4 then fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) else 0)
          < 3 * Nat.choose k 4 + 1 := by exact_mod_cast hltR
      omega
    have hsum_nat_ge : 3 * Nat.choose k 4
        ≤ ∑ S ∈ P4, if hS : S.card = 4 then fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) else 0 := by
      have hcardP4 : P4.card = Nat.choose k 4 := by
        simp [P4, Finset.card_powersetCard, Fintype.card_fin]
      calc 3 * Nat.choose k 4 = ∑ _S ∈ P4, 3 := by rw [Finset.sum_const, smul_eq_mul, hcardP4, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun S hS => by
            have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
            rw [dif_pos hcard]
            let eS := S.orderEmbOfFin hcard
            exact (hfourLoss_prop (eS 0) (eS 1) (eS 2) (eS 3)
              (eS.injective.ne (by decide)) (eS.injective.ne (by decide))
              (eS.injective.ne (by decide)) (eS.injective.ne (by decide))
              (eS.injective.ne (by decide)) (eS.injective.ne (by decide))).1
    have hsum_eq : ∀ S ∈ P4, ∀ (hS : S.card = 4),
        fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) = 3 := by
      have heq_tot : (∑ S ∈ P4, if hS : S.card = 4 then fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) else 0)
          = ∑ _S ∈ P4, 3 := by
        have hcardP4 : P4.card = Nat.choose k 4 := by
          simp [P4, Finset.card_powersetCard, Fintype.card_fin]
        rw [Finset.sum_const, smul_eq_mul, hcardP4, mul_comm]
        exact le_antisymm hsum_nat_le hsum_nat_ge
      have hsub0 : ∑ S ∈ P4, ((if hS : S.card = 4 then fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) else 0) - 3) = 0 := by
        have hge : ∀ S ∈ P4, 3 ≤ (if hS : S.card = 4 then fourLoss (S.orderEmbOfFin hS 0) (S.orderEmbOfFin hS 1) (S.orderEmbOfFin hS 2) (S.orderEmbOfFin hS 3) else 0) := by
          intro S hS; have hcard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2; rw [dif_pos hcard]
          let eS := S.orderEmbOfFin hcard
          exact (hfourLoss_prop (eS 0) (eS 1) (eS 2) (eS 3)
            (eS.injective.ne (by decide)) (eS.injective.ne (by decide))
            (eS.injective.ne (by decide)) (eS.injective.ne (by decide))
            (eS.injective.ne (by decide)) (eS.injective.ne (by decide))).1
        have := Finset.sum_tsub_distrib P4 hge
        omega
      intro S hS hcard
      have h0 := (Finset.sum_eq_zero_iff.mp hsub0) S hS
      rw [dif_pos hcard] at h0
      have hge := (hfourLoss_prop (S.orderEmbOfFin hcard 0) (S.orderEmbOfFin hcard 1)
        (S.orderEmbOfFin hcard 2) (S.orderEmbOfFin hcard 3)
        ((S.orderEmbOfFin hcard).injective.ne (by decide)) ((S.orderEmbOfFin hcard).injective.ne (by decide))
        ((S.orderEmbOfFin hcard).injective.ne (by decide)) ((S.orderEmbOfFin hcard).injective.ne (by decide))
        ((S.orderEmbOfFin hcard).injective.ne (by decide)) ((S.orderEmbOfFin hcard).injective.ne (by decide))).1
      omega
    -- Normalize at root `0 : Fin k` so `M' 0 i = 1` for all `i ≠ 0`.
    let r0 : Fin k := ⟨0, by omega⟩
    let g0 : Fin k → Equiv.Perm (Fin q) := fun i => if i = r0 then 1 else (cov.match_ r0 i)⁻¹
    let cov' : FullDPCover k q := gaugeDPCover g0 cov
    have hcov'_0 : ∀ i : Fin k, i ≠ r0 → cov'.match_ r0 i = 1 := fun i hi => by
      dsimp [cov', gaugeDPCover, g0]; simp [hi]
    have hcov'_der : ∀ i j : Fin k, i ≠ j → i ≠ r0 → j ≠ r0 → ∀ x : Fin q, cov'.match_ i j x ≠ x := by
      intro i j hij hi hj x hx
      apply htri_zero r0 i j hi.symm hij hj.symm x
      have := congrArg (cov.match_ r0 j) hx
      simpa [cov', gaugeDPCover, g0, hi, hj, Equiv.Perm.mul_apply] using this
    -- Every triple of distinct nonroot vertices `(a, b, c)` has `GoodMatchingLaw (M' a b) (M' a b)⁻¹` and `M' b c, M' a c ∈ {M' a b, (M' a b)⁻¹}`.
    have htriple_rel : ∀ a b c : Fin k,
        a ≠ r0 → b ≠ r0 → c ≠ r0 → a ≠ b → a ≠ c → b ≠ c →
        GoodMatchingLaw (cov'.match_ a b) (cov'.match_ a b)⁻¹ ∧
        (cov'.match_ b c = cov'.match_ a b ∨ cov'.match_ b c = (cov'.match_ a b)⁻¹) ∧
        (cov'.match_ a c = cov'.match_ a b ∨ cov'.match_ a c = (cov'.match_ a b)⁻¹) := by
      intro a b c ha hb hc hab hac hbc
      let S : Finset (Fin k) := {r0, a, b, c}
      have hcard : S.card = 4 := by
        have : [r0, a, b, c].Nodup := by simp [ha.symm, hb.symm, hc.symm, hab, hac, hbc]
        simpa [S] using List.toFinset_card_of_nodup this
      have hS_mem : S ∈ P4 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      have heq3 := hsum_eq S hS_mem hcard
      let eS := S.orderEmbOfFin hcard
      -- Show `eS 0 = r0` (since `r0 = 0` is the minimum element of `Fin k`).
      have heS0 : eS 0 = r0 := by
        have hr0_mem : r0 ∈ S := by simp [S]
        let t := (S.orderIsoOfFin hcard).symm ⟨r0, hr0_mem⟩
        have ht : eS t = r0 := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨r0, hr0_mem⟩)
        have hle : eS 0 ≤ eS t := eS.monotone (Fin.zero_le t)
        rw [ht] at hle
        exact Fin.ext (by have := hle; exact Nat.eq_zero_of_le_zero this)
      -- `{eS 1, eS 2, eS 3}` is a permutation of `{a, b, c}`.
      have hM'_eq : ∀ u v : Fin k, u ≠ r0 → v ≠ r0 →
          (cov.match_ r0 v)⁻¹ * cov.match_ u v * cov.match_ r0 u = cov'.match_ u v := fun u v hu hv => by
        dsimp [cov', gaugeDPCover, g0]; simp [hu, hv]
      have hloss_3 : fourLoss (eS 0) (eS 1) (eS 2) (eS 3) = 3 := heq3
      -- Rewrite the 3 four-cycle losses in `cov'` (gauge invariance of `movedCount`).
      have hL_cov' :
          movedCount (cov'.match_ (eS 2) (eS 3) * cov'.match_ (eS 1) (eS 2))
          + movedCount ((cov'.match_ (eS 2) (eS 3))⁻¹ * cov'.match_ (eS 1) (eS 3))
          + movedCount (cov'.match_ (eS 1) (eS 3) * (cov'.match_ (eS 1) (eS 2))⁻¹) = 3 := by
        have hne_0 : ∀ i : Fin 4, i ≠ 0 → eS i ≠ r0 := fun i hi => by
          rw [← heS0]; exact eS.injective.ne hi
        have h12' : cov'.match_ (eS 1) (eS 2) = (cov.match_ r0 (eS 2))⁻¹ * cov.match_ (eS 1) (eS 2) * cov.match_ r0 (eS 1) :=
          (hM'_eq _ _ (hne_0 1 (by decide)) (hne_0 2 (by decide))).symm
        have h23' : cov'.match_ (eS 2) (eS 3) = (cov.match_ r0 (eS 3))⁻¹ * cov.match_ (eS 2) (eS 3) * cov.match_ r0 (eS 2) :=
          (hM'_eq _ _ (hne_0 2 (by decide)) (hne_0 3 (by decide))).symm
        have h13' : cov'.match_ (eS 1) (eS 3) = (cov.match_ r0 (eS 3))⁻¹ * cov.match_ (eS 1) (eS 3) * cov.match_ r0 (eS 1) :=
          (hM'_eq _ _ (hne_0 1 (by decide)) (hne_0 3 (by decide))).symm
        have hm1 : movedCount (cov.match_ (eS 3) (eS 0) * cov.match_ (eS 2) (eS 3) * cov.match_ (eS 1) (eS 2) * cov.match_ (eS 0) (eS 1))
            = movedCount (cov'.match_ (eS 2) (eS 3) * cov'.match_ (eS 1) (eS 2)) := by
          rw [heS0, h12', h23']; congr 1
          rw [cov.symm r0 (eS 3) (hne_0 3 (by decide)).symm]; group
        have hm2 : movedCount (cov.match_ (eS 2) (eS 0) * cov.match_ (eS 3) (eS 2) * cov.match_ (eS 1) (eS 3) * cov.match_ (eS 0) (eS 1))
            = movedCount ((cov'.match_ (eS 2) (eS 3))⁻¹ * cov'.match_ (eS 1) (eS 3)) := by
          rw [heS0, h23', h13']; congr 1
          rw [cov.symm r0 (eS 2) (hne_0 2 (by decide)).symm, cov.symm (eS 2) (eS 3) (eS.injective.ne (by decide))]; group
        have hm3 : movedCount (cov.match_ (eS 3) (eS 0) * cov.match_ (eS 1) (eS 3) * cov.match_ (eS 2) (eS 1) * cov.match_ (eS 0) (eS 2))
            = movedCount (cov'.match_ (eS 1) (eS 3) * (cov'.match_ (eS 1) (eS 2))⁻¹) := by
          rw [heS0, h12', h13']; congr 1
          rw [cov.symm r0 (eS 3) (hne_0 3 (by decide)).symm, cov.symm (eS 1) (eS 2) (eS.injective.ne (by decide))]; group
        dsimp [fourLoss] at hloss_3
        rw [← hm1, ← hm2, ← hm3]; exact hloss_3
      have hne1 : eS 1 ≠ r0 := by rw [← heS0]; exact eS.injective.ne (by decide)
      have hne2 : eS 2 ≠ r0 := by rw [← heS0]; exact eS.injective.ne (by decide)
      have hne3 : eS 3 ≠ r0 := by rw [← heS0]; exact eS.injective.ne (by decide)
      obtain ⟨hG_12, h23_in, h13_in⟩ := (four_set_matching_bound hodd
        (hcov'_der (eS 1) (eS 2) (eS.injective.ne (by decide)) hne1 hne2)).2 hL_cov'
      -- All 6 ordered pairs among `{eS 1, eS 2, eS 3}` lie in `{pS, pS⁻¹}` and satisfy `GoodMatchingLaw`.
      let pS := cov'.match_ (eS 1) (eS 2)
      have hG_inv : GoodMatchingLaw pS⁻¹ pS := by
        obtain ⟨r, hct, hr, _⟩ := hG_12
        refine ⟨r, ?_, hr, Or.inr (inv_inv pS).symm⟩
        rw [Equiv.Perm.cycleType_inv]; exact hct
      have hpair_in : ∀ u v : Fin k, u ∈ ({eS 1, eS 2, eS 3} : Finset (Fin k)) →
          v ∈ ({eS 1, eS 2, eS 3} : Finset (Fin k)) → u ≠ v →
          cov'.match_ u v = pS ∨ cov'.match_ u v = pS⁻¹ := by
        intro u v hu hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl rfl
        · exact h13_in
        · rw [cov'.symm (eS 1) (eS 2) huv.symm]; exact Or.inr rfl
        · exact absurd rfl huv
        · exact h23_in
        · rw [cov'.symm (eS 1) (eS 3) huv.symm]
          rcases h13_in with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl (inv_inv pS)
        · rw [cov'.symm (eS 2) (eS 3) huv.symm]
          rcases h23_in with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl (inv_inv pS)
        · exact absurd rfl huv
      have hmem_abc : ∀ x : Fin k, x ∈ ({a, b, c} : Finset (Fin k)) →
          x ∈ ({eS 1, eS 2, eS 3} : Finset (Fin k)) := by
        intro x hx
        have hxS : x ∈ S := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [S]
        have ⟨t, ht⟩ : ∃ t : Fin 4, eS t = x :=
          ⟨(S.orderIsoOfFin hcard).symm ⟨x, hxS⟩,
           congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨x, hxS⟩)⟩
        have hxr0 : x ≠ r0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        fin_cases t
        · exact absurd (ht.symm.trans heS0) hxr0
        · simp [← ht]
        · simp [← ht]
        · simp [← ht]
      have hab_in := hpair_in a b (hmem_abc a (by simp)) (hmem_abc b (by simp)) hab
      have hbc_in := hpair_in b c (hmem_abc b (by simp)) (hmem_abc c (by simp)) hbc
      have hac_in := hpair_in a c (hmem_abc a (by simp)) (hmem_abc c (by simp)) hac
      rcases hab_in with he | he <;> rw [he]
      · exact ⟨hG_12, hbc_in, hac_in⟩
      · exact ⟨hG_inv, by rcases hbc_in with h | h <;> [exact Or.inr (by rw [h, inv_inv]); exact Or.inl h],
                       by rcases hac_in with h | h <;> [exact Or.inr (by rw [h, inv_inv]); exact Or.inl h]⟩
    -- Pick a base pair `(a0, b0)` of distinct nonroot vertices and set `p := cov'.match_ a0 b0`.
    let a0 : Fin k := ⟨1, by omega⟩
    let b0 : Fin k := ⟨2, by omega⟩
    have ha0 : a0 ≠ r0 := by intro h; have := congrArg Fin.val h; simp [a0, r0] at this
    have hb0 : b0 ≠ r0 := by intro h; have := congrArg Fin.val h; simp [b0, r0] at this
    have hab0 : a0 ≠ b0 := by intro h; have := congrArg Fin.val h; simp [a0, b0] at this
    let p : Equiv.Perm (Fin q) := cov'.match_ a0 b0
    have hG_p : GoodMatchingLaw p p⁻¹ :=
      (htriple_rel a0 b0 ⟨3, by omega⟩ ha0 hb0
        (by intro h; have := congrArg Fin.val h; simp [r0] at this)
        hab0
        (by intro h; have := congrArg Fin.val h; simp [a0] at this)
        (by intro h; have := congrArg Fin.val h; simp [b0] at this)).1
    have h_all_in : ∀ u v : Fin k, u ≠ r0 → v ≠ r0 → u ≠ v →
        cov'.match_ u v = p ∨ cov'.match_ u v = p⁻¹ := by
      have h_from_a0 : ∀ v : Fin k, v ≠ r0 → v ≠ a0 →
          cov'.match_ a0 v = p ∨ cov'.match_ a0 v = p⁻¹ := fun v hv hva => by
        by_cases hvb : v = b0
        · subst hvb; exact Or.inl rfl
        · exact (htriple_rel a0 b0 v ha0 hb0 hv hab0 hva.symm (Ne.symm hvb)).2.2
      intro u v hu hv huv
      by_cases hua : u = a0
      · subst hua; exact h_from_a0 v hv huv.symm
      · by_cases hva : v = a0
        · subst hva
          rw [cov'.symm a0 u (Ne.symm hua)]
          rcases h_from_a0 u hu hua with h | h <;> rw [h] <;> simp
        · have hu_in := h_from_a0 u hu hua
          have hrel := (htriple_rel a0 u v ha0 hu hv (Ne.symm hua) (Ne.symm hva) huv).2.1
          rcases hu_in with h | h <;> rw [h] at hrel
          · exact hrel
          · rcases hrel with h' | h' <;> [exact Or.inr h'; exact Or.inl (by rw [h', inv_inv])]
    -- Strict tournament order `u ≺ v ↔ cov'.match_ u v = p` on nonroot vertices.
    have hp_ne_inv : p ≠ p⁻¹ := fun h => by
      have hsq : p ^ 2 = 1 := by
        calc p ^ 2 = p * p := pow_two p
          _ = p * p⁻¹ := congrArg (p * ·) h
          _ = 1 := mul_inv_cancel p
      have h3 := GoodMatchingLaw_movedCount_sq_eq_three hG_p
      rw [hsq] at h3; simp [movedCount] at h3
    let NonRoot := {i : Fin k // i ≠ r0}
    -- Use `ltNR u v := u ≠ v ∧ cov'.match_ u.1 v.1 = p`.
    let ltNR : NonRoot → NonRoot → Prop := fun u v => u ≠ v ∧ cov'.match_ u.1 v.1 = p
    have hlt_asymm : ∀ u v : NonRoot, ltNR u v → ¬ ltNR v u := fun u v ⟨hne, huv⟩ ⟨_, hvu⟩ => by
      rw [cov'.symm u.1 v.1 (Subtype.coe_ne_coe.mpr hne), huv] at hvu
      exact hp_ne_inv hvu.symm
    have hlt_total : ∀ u v : NonRoot, u ≠ v → ltNR u v ∨ ltNR v u := fun u v hne => by
      rcases h_all_in u.1 v.1 u.2 v.2 (Subtype.coe_ne_coe.mpr hne) with h | h
      · exact Or.inl ⟨hne, h⟩
      · right; refine ⟨hne.symm, ?_⟩
        rw [cov'.symm u.1 v.1 (Subtype.coe_ne_coe.mpr hne), h, inv_inv]
    have hlt_trans : ∀ u v w : NonRoot, ltNR u v → ltNR v w → ltNR u w := fun u v w ⟨huv, muv⟩ ⟨hvw, mvw⟩ => by
      have huw : u ≠ w := fun h => by subst h; exact hlt_asymm u v ⟨huv, muv⟩ ⟨hvw, mvw⟩
      refine ⟨huw, ?_⟩
      rcases h_all_in u.1 w.1 u.2 w.2 (Subtype.coe_ne_coe.mpr huw) with h | h
      · exact h
      · exfalso
        have h3 := GoodMatchingLaw_movedCount_sq_eq_three hG_p
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h3]; norm_num : 0 < movedCount (p ^ 2))
        have hpx : (p ^ 2) x ≠ x := (Finset.mem_filter.mp hx).2
        have hpow6 : p ^ 6 = 1 := GoodMatchingLaw_pow_six hG_p
        -- Any point moved by `p^2` is fixed by `p^3` (lies in the unique 3-cycle!).
        have hp3_fix : (p ^ 3) x = x := by
          have hpx1 : p x ≠ x := fun h1 => hpx (by simp [pow_two, Equiv.Perm.mul_apply, h1])
          have hord : orderOf (p.cycleOf x) = (p.cycleOf x).supportFinset.card :=
            (Equiv.Perm.isCycle_cycleOf p hpx1).orderOf
          have hfac : p.cycleOf x ∈ p.cycleFactorsFinset :=
            Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_supportFinset_iff.mpr hpx1)
          have hmem_ct : (p.cycleOf x).supportFinset.card ∈ p.cycleType := by
            have hct_eq : p.cycleType = p.cycleFactorsFinset.val.map (fun σ => σ.supportFinset.card) :=
              Equiv.Perm.cycleType_def p
            rw [hct_eq]
            exact Multiset.mem_map.mpr ⟨p.cycleOf x, hfac, rfl⟩
          have hmem_f := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hfac
          have hx0 : x ∈ (p.cycleOf x).supportFinset :=
            Equiv.Perm.mem_supportFinset_iff.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hpx1)
          have hx1 : p.cycleOf x x ∈ (p.cycleOf x).supportFinset :=
            Equiv.Perm.mem_supportFinset_iff.mpr (fun h0 =>
              (Equiv.Perm.mem_supportFinset_iff.mp hx0) ((p.cycleOf x).injective h0))
          have hx2 : p.cycleOf x (p.cycleOf x x) ∈ (p.cycleOf x).supportFinset :=
            Equiv.Perm.mem_supportFinset_iff.mpr (fun h0 =>
              (Equiv.Perm.mem_supportFinset_iff.mp hx1) ((p.cycleOf x).injective h0))
          obtain ⟨r, hct, _, _⟩ := hG_p
          rw [hct] at hmem_ct
          have hc3 : (p.cycleOf x).supportFinset.card = 3 := by
            rcases Multiset.mem_add.mp hmem_ct with hrep | hsing
            · exfalso
              have hc2 : (p.cycleOf x).supportFinset.card = 2 := (Multiset.mem_replicate.mp hrep).2
              have hsq1 : p.cycleOf x ^ 2 = 1 := by
                have := pow_orderOf_eq_one (p.cycleOf x); rwa [hord, hc2] at this
              have h0 : p.cycleOf x x = p x := hmem_f.2 x hx0
              have h1 : p.cycleOf x (p.cycleOf x x) = p (p.cycleOf x x) := hmem_f.2 _ hx1
              apply hpx; simp only [pow_two, Equiv.Perm.mul_apply, ← h0, ← h1]
              exact congrArg (fun f : Equiv.Perm (Fin q) => f x) hsq1
            · exact Multiset.mem_singleton.mp hsing
          have hpow3 : p.cycleOf x ^ 3 = 1 := by
            have := pow_orderOf_eq_one (p.cycleOf x); rwa [hord, hc3] at this
          have h0 : p.cycleOf x x = p x := hmem_f.2 x hx0
          have h1 : p.cycleOf x (p.cycleOf x x) = p (p.cycleOf x x) := hmem_f.2 _ hx1
          have h2 : p.cycleOf x (p.cycleOf x (p.cycleOf x x)) = p (p.cycleOf x (p.cycleOf x x)) := hmem_f.2 _ hx2
          simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, ← h0, ← h1, ← h2]
          exact congrArg (fun f : Equiv.Perm (Fin q) => f x) hpow3
        have : cov'.match_ v.1 w.1 (cov'.match_ u.1 v.1 x) = cov'.match_ u.1 w.1 x := by
          rw [muv, mvw, h]
          have hp3 : p (p (p x)) = x := by simpa [pow_succ, Equiv.Perm.mul_apply] using hp3_fix
          have := congrArg (⇑(p⁻¹)) hp3
          simpa [pow_succ, Equiv.Perm.mul_apply] using this
        have htri' : cov'.match_ v.1 w.1 (cov'.match_ u.1 v.1 x) ≠ cov'.match_ u.1 w.1 x := by
          intro heq
          apply htri_zero u.1 v.1 w.1 (Subtype.coe_ne_coe.mpr huv) (Subtype.coe_ne_coe.mpr hvw)
            (Subtype.coe_ne_coe.mpr huw) (cov.match_ r0 u.1 x)
          have := congrArg (cov.match_ r0 w.1) heq
          simpa [cov', gaugeDPCover, g0, u.2, v.2, w.2, Equiv.Perm.mul_apply] using this
        exact htri' this
    -- Sort `NonRoot` by `ltNR` using in-degree `indeg u := card {v | ltNR v u}`.
    have hNR_card : Fintype.card NonRoot = k - 1 := by
      rw [Fintype.card_subtype_compl,
          show Fintype.card {x : Fin k // x = r0} = 1 from Fintype.card_unique,
          Fintype.card_fin]
    let indeg : NonRoot → ℕ := fun u => (Finset.univ.filter (fun v : NonRoot => ltNR v u)).card
    have hindeg_lt : ∀ u : NonRoot, indeg u < k - 1 := fun u => by
      have hsub : Finset.univ.filter (fun v : NonRoot => ltNR v u) ⊂ Finset.univ := by
        refine Finset.ssubset_univ_iff.mpr fun heq => ?_
        have : u ∈ Finset.univ.filter (fun v : NonRoot => ltNR v u) := by rw [heq]; exact Finset.mem_univ u
        exact (Finset.mem_filter.mp this).2.1 rfl
      have hcard := Finset.card_lt_card hsub
      rw [Finset.card_univ, hNR_card] at hcard
      exact hcard
    have hindeg_mono : ∀ u v : NonRoot, ltNR u v → indeg u < indeg v := fun u v huv => by
      have hssub : Finset.univ.filter (fun w : NonRoot => ltNR w u)
          ⊂ Finset.univ.filter (fun w : NonRoot => ltNR w v) := by
        refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, ?_⟩
        · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_trans w u v (Finset.mem_filter.mp hw).2 huv⟩
        · simp [ltNR]
      exact Finset.card_lt_card hssub
    let rk : NonRoot → Fin (k - 1) := fun u => ⟨indeg u, hindeg_lt u⟩
    have hrk_inj : Function.Injective rk := fun u v heq => by
      by_contra hne
      rcases hlt_total u v hne with h | h
      · exact (ne_of_lt (hindeg_mono u v h)) (congrArg Fin.val heq)
      · exact (ne_of_gt (hindeg_mono v u h)) (congrArg Fin.val heq)
    let rkEquiv : NonRoot ≃ Fin (k - 1) :=
      Equiv.ofBijective rk (Fintype.bijective_iff_injective_and_card rk |>.mpr
        ⟨hrk_inj, by rw [hNR_card, Fintype.card_fin]⟩)
    let σ : Fin k ≃ Fin k :=
      { toFun := fun i => if hi : i = r0 then r0 else (rkEquiv.symm ⟨i.val - 1, by omega⟩).1
        invFun := fun v => if hv : v = r0 then r0 else ⟨(rkEquiv ⟨v, hv⟩).val + 1, by omega⟩
        left_inv := fun i => by
          by_cases hi : i = r0
          · simp [hi]
          · have hv : (rkEquiv.symm ⟨i.val - 1, by omega⟩).1 ≠ r0 := (rkEquiv.symm _).2
            have hi1 : 1 ≤ i.val := by
              by_contra h0; exact hi (Fin.ext (by simp [r0]; omega))
            simp [hi, hv, show i.val - 1 + 1 = i.val by omega]
        right_inv := fun v => by
          by_cases hv : v = r0
          · simp [hv]
          · have hi : (⟨(rkEquiv ⟨v, hv⟩).val + 1, by omega⟩ : Fin k) ≠ r0 := by
              intro h; have := congrArg Fin.val h; simp [r0] at this
            simp [hv, hi] }
    -- Reindex `cov'` by `σ` and re-gauge root `r0` by `p⁻¹` to obtain `constDPCover p`.
    let g1 : Fin k → Equiv.Perm (Fin q) := fun i => if i = r0 then p⁻¹ else 1
    have hcnt_p : dpColoringCount cov = dpColoringCount (constDPCover (k := k) p) := by
      have h1 : dpColoringCount cov = dpColoringCount (gaugeDPCover g1 (reindexDPCover σ cov')) := by
        rw [dpColoringCount_gaugeDPCover, dpColoringCount_reindexDPCover, dpColoringCount_gaugeDPCover]
      rw [h1]; unfold dpColoringCount; congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsDPColoring]
      exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => by
        rw [show (gaugeDPCover g1 (reindexDPCover σ cov')).match_ i j = (constDPCover (k := k) p).match_ i j from
          by
            by_cases hi : i = r0
            · have hj : j ≠ r0 := (ne_of_lt (hi ▸ hij)).symm
              dsimp [gaugeDPCover, reindexDPCover, constDPCover, g1, σ]
              simp only [hi, hj, dite_true, dite_false, ite_true, ite_false, one_mul, inv_inv]
              rw [hcov'_0 _ (rkEquiv.symm _).2, one_mul]
              rw [ite_eq_left (show (r0 : Fin k) < j from hi ▸ hij)]
            · have hj : j ≠ r0 := by intro h; rw [h] at hij; exact absurd hij (by simp [r0, Fin.lt_def])
              dsimp [gaugeDPCover, reindexDPCover, constDPCover, g1, σ]
              simp only [hi, hj, dite_false, ite_false, one_mul, inv_one, mul_one]
              rw [ite_eq_left hij]
              let u := rkEquiv.symm ⟨i.val - 1, by omega⟩
              let v := rkEquiv.symm ⟨j.val - 1, by omega⟩
              have hi1 : 1 ≤ i.val := by by_contra h0; exact hi (Fin.ext (by simp [r0]; omega))
              have hj1 : 1 ≤ j.val := by by_contra h0; exact hj (Fin.ext (by simp [r0]; omega))
              have huv : u ≠ v := fun h => by
                have := congrArg (fun x => (rkEquiv x).val) h
                simp [u, v] at this; exact (ne_of_lt hij) (Fin.ext (by omega))
              rcases hlt_total u v huv with h | h
              · exact h.2
              · exfalso
                have := hindeg_mono v u h
                change (rkEquiv v).val < (rkEquiv u).val at this
                simp [u, v] at this; have : i.val < j.val := hij; omega]
    -- Show `dpColoringCount (constDPCover p) = Wk k q 1` (since `p` is conjugate to `p₀⁻¹` where `p₀` is from `oddEquiv`!).
    have hcnt_W : (dpColoringCount (constDPCover (k := k) p) : ℝ) = Wk k q 1 := by
      let e0 : OddColor q ≃ Fin q := oddEquiv q (by omega)
      let p0 : Equiv.Perm (Fin q) := e0.permCongr (oddPerm_equiv q)
      have hG0 : GoodMatchingLaw p0⁻¹ p0 := by
        obtain ⟨r, hct, hr, _⟩ := oddPerm_goodMatchingLaw hodd (by omega : 3 ≤ q)
        exact ⟨r, by rw [Equiv.Perm.cycleType_inv]; exact hct, hr, Or.inr (inv_inv p0).symm⟩
      have hct_eq : p.cycleType = p0⁻¹.cycleType := by
        obtain ⟨r1, h1, hr1, _⟩ := hG_p
        obtain ⟨r2, h2, hr2, _⟩ := hG0
        rw [h1, h2, show r1 = r2 by omega]
      obtain ⟨hconj, hh⟩ := Equiv.Perm.isConj_iff_cycleType_eq.mpr hct_eq.symm |> fun h =>
        (isConj_iff.mp h)
      have hdp_eq : dpColoringCount (constDPCover (k := k) p) = dpColoringCount (constDPCover (k := k) p0⁻¹) := by
        rw [← dpColoringCount_gaugeDPCover (fun _ => hconj) (constDPCover (k := k) p0⁻¹)]
        unfold dpColoringCount; congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsDPColoring]
        exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => by
          simp [gaugeDPCover, constDPCover, hij, hh]
      rw [hdp_eq]
      -- Same proof as `dpColoringCount_constDPCover_odd`!
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hG1 := Gk_one_eq_rowGaugeDensity (by omega : 0 < m) hodd h2k
      have hd_eq : (dpColoringCount (constDPCover p0⁻¹ : FullDPCover (m + 1) q) : ℝ) / (q : ℝ) ^ (m + 1)
          = rowGaugeDensity (fun s : Fin m => p0 ^ s.val) (constantRowLaw (m := m) (fun _ : Fin q => (q : ℝ)⁻¹)) := by
        rw [← eventProb_uniform_coverRel hqpos (constDPCover p0⁻¹),
            rowGaugeDensity_constantRowLaw (by omega : 0 < m) _ _]
        let cov_e : (Fin (m + 1) → Fin q) ≃ (Fin (m + 1) → Fin q) :=
          { toFun := fun a i => (p0 ^ i.val)⁻¹ (a i)
            invFun := fun y i => (p0 ^ i.val) (y i)
            left_inv := fun a => funext fun i => by simp
            right_inv := fun y => funext fun i => by simp }
        unfold eventProb
        symm; refine Fintype.sum_equiv cov_e _ _ fun a => ?_
        have hiff : rowGaugeConstGood (fun s : Fin m => p0 ^ s.val) a
            ↔ GoodWord (coverRel (constDPCover p0⁻¹)) (cov_e a) := by
          rw [goodWord_coverRel_iff]; unfold rowGaugeConstGood IsDPColoring constDPCover
          refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
          dsimp only; rw [ite_eq_left (Fin.lt_def.mpr hij)]
          have hcomm : p0 ^ (j.val - 1) * p0 ^ i.val = p0 ^ i.val * p0 ^ (j.val - 1) := by
            rw [← pow_add, ← pow_add, Nat.add_comm]
          have hrel : (p0 ^ i.val)⁻¹ * p0 ^ (j.val - 1) = p0 ^ (j.val - 1) * (p0 ^ i.val)⁻¹ := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
          have hpow : p0 ^ j.val = p0 ^ (j.val - 1) * p0 := by
            rw [← pow_succ, show j.val - 1 + 1 = j.val by omega]
          have hstep : a j = ((p0 ^ i.val)⁻¹ * p0 ^ (j.val - 1)) (a i)
              ↔ (p0 ^ j.val)⁻¹ (a j) = p0⁻¹ ((p0 ^ i.val)⁻¹ (a i)) := by
            rw [hrel, Equiv.Perm.mul_apply]
            constructor
            · intro h; rw [h, hpow, mul_inv_rev, Equiv.Perm.mul_apply]; simp
            · intro h
              have h1 := congrArg (p0 ^ j.val) h
              have h2 : (p0 ^ j.val) ((p0 ^ j.val)⁻¹ (a j)) = a j := (p0 ^ j.val).apply_symm_apply _
              rw [h2, hpow, Equiv.Perm.mul_apply] at h1
              simpa using h1
          exact not_congr hstep
        by_cases h : rowGaugeConstGood (fun s : Fin m => p0 ^ s.val) a
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; simp [wordWeight, Finset.prod_const]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      have hGk_eq : Gk (m + 1) q 1 = Wk (m + 1) q 1 / (q : ℝ) ^ (m + 1) := by
        unfold Gk; rw [show (q : ℝ) - 3 + 3 * 1 = (q : ℝ) by ring]
      rw [← hG1, hGk_eq] at hd_eq
      exact (div_left_inj₀ (pow_ne_zero _ hqR.ne')).mp hd_eq
    have hcnt_pR : (dpColoringCount cov : ℝ) = (dpColoringCount (constDPCover (k := k) p) : ℝ) := by
      exact_mod_cast hcnt_p
    linarith [hgtR, hcnt_pR, hcnt_W]
  rw [hEq, hcov0]

/-! ### Section 5: Sharp `k = 5` even theorem (`10 ≤ q`) and combined Theorem 1.4 (`thm:DP`) -/

private lemma card_allEdges_5_ddp : (allEdges 5).card = 10 := by
  rw [card_allEdges]; norm_num [Nat.choose]

private lemma mem_of_fromEdgeSet_adj_5 {T : Finset (Sym2 (Fin 5))} {a b : Fin 5}
    (h : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).Adj a b) : s(a, b) ∈ T := by
  rw [SimpleGraph.fromEdgeSet_adj] at h; exact h.1

private def fromEdgeSet_map_iso {σ : Equiv.Perm (Fin 5)} {T : Finset (Sym2 (Fin 5))} :
    SimpleGraph.fromEdgeSet ((T.image (Sym2.map σ) : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))
      ≃g SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))) where
  toEquiv := σ.symm
  map_rel_iff' {a b} := by
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image,
      ne_eq, σ.symm.injective.eq_iff]
    constructor
    · rintro ⟨h, hne⟩
      refine ⟨⟨s(σ.symm a, σ.symm b), h, by simp⟩, hne⟩
    · rintro ⟨⟨e, he, heq⟩, hne⟩
      refine ⟨?_, hne⟩
      have h1 : Sym2.map σ.symm (Sym2.map σ e) = Sym2.map σ.symm s(a, b) :=
        congrArg (Sym2.map σ.symm) heq
      have h2 : Sym2.map σ.symm (Sym2.map σ e) = e := by
        induction e using Sym2.ind with | _ x y => simp
      rw [h2] at h1
      change s(σ.symm a, σ.symm b) ∈ T
      have h3 : Sym2.map σ.symm s(a, b) = s(σ.symm a, σ.symm b) := rfl
      rw [h3] at h1
      rwa [← h1]

private lemma graphRank_iso {G H : SimpleGraph (Fin 5)} (e : G ≃g H) :
    graphRank G = graphRank H := by
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  haveI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [graphRank_eq_sum_component_sizes G, graphRank_eq_sum_component_sizes H]
  let cEquiv : G.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := SimpleGraph.ConnectedComponent.map e.toHom
      invFun := SimpleGraph.ConnectedComponent.map e.symm.toHom
      left_inv := fun c => by
        refine c.ind fun x => ?_
        simp [SimpleGraph.ConnectedComponent.map_mk]
      right_inv := fun c => by
        refine c.ind fun x => ?_
        simp [SimpleGraph.ConnectedComponent.map_mk] }
  refine Fintype.sum_equiv cEquiv _ _ fun c => ?_
  congr 1
  have hbij : Set.BijOn e.toEquiv c.supp (cEquiv c).supp := by
    refine ⟨fun x hx => ?_, e.toEquiv.injective.injOn, fun y hy => ?_⟩
    · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
      change SimpleGraph.ConnectedComponent.map e.toHom (G.connectedComponentMk x) = _
      rw [hx]; rfl
    · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
      have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hy
      change SimpleGraph.ConnectedComponent.map e.symm.toHom (H.connectedComponentMk y) =
        SimpleGraph.ConnectedComponent.map e.symm.toHom (cEquiv c) at this
      rw [SimpleGraph.ConnectedComponent.map_mk] at this
      exact this.trans (cEquiv.symm_apply_apply c)
  exact hbij.ncard_eq

private lemma isBipartite_iso {G H : SimpleGraph (Fin 5)} (e : G ≃g H) :
    G.IsBipartite ↔ H.IsBipartite := by
  constructor
  · rintro ⟨col⟩; exact ⟨⟨col ∘ e.symm, fun h => col.valid (e.symm.map_adj_iff.mpr h)⟩⟩
  · rintro ⟨col⟩; exact ⟨⟨col ∘ e, fun h => col.valid (e.map_adj_iff.mpr h)⟩⟩

private lemma triangleEdgeSet_map (σ : Equiv.Perm (Fin 5)) (S : Finset (Fin 5)) :
    (triangleEdgeSet S).image (Sym2.map σ) = triangleEdgeSet (S.image σ) := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [triangleEdgeSet, Finset.mem_image, Finset.mem_offDiag]
  constructor
  · rintro ⟨_, ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩, heq⟩
    exact ⟨(σ x, σ y), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, σ.injective.ne hxy⟩, heq⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩, hxy⟩, heq⟩
    exact ⟨s(x', y'), ⟨(x', y'), ⟨hx', hy', fun h => hxy (congrArg σ h)⟩, rfl⟩, heq⟩

private lemma card_NB4_5_le :
    (((allEdges 5).powerset.filter (fun T : Finset (Sym2 (Fin 5)) =>
      ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧
        Even T.card ∧
        graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4))).card ≤ 241 := by
  let NB4 := (allEdges 5).powerset.filter (fun T : Finset (Sym2 (Fin 5)) =>
    ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧
      Even T.card ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
  let N6 := NB4.filter (fun T => T.card = 6)
  let N8 := NB4.filter (fun T => T.card = 8)
  let N10 := NB4.filter (fun T => T.card = 10)
  have hsub : NB4 ⊆ N6 ∪ (N8 ∪ N10) := by
    intro T hT
    have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hNB : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite :=
      (Finset.mem_filter.mp hT).2.1
    have hEv : Even T.card := (Finset.mem_filter.mp hT).2.2.1
    have hEvG : Even (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).edgeSet.ncard := by
      rwa [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]
    obtain ⟨S, hScard, hSclique⟩ := K5Helpers.containsTriangle_of_not_bip_even_5 hNB hEvG
    have htri_sub : triangleEdgeSet S ⊆ T := by
      intro e he; rw [triangleEdgeSet, Finset.mem_image] at he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he; rw [Finset.mem_offDiag] at hxy
      exact mem_of_fromEdgeSet_adj_5 (hSclique (by simp [cliqueOn_adj, hxy.1, hxy.2.1, hxy.2.2]))
    have hge4 : 4 ≤ T.card := by
      have h3 := (triangleEdgeSet_card hScard).symm.trans_le (Finset.card_le_card htri_sub)
      obtain ⟨r, hr⟩ := hEv; omega
    have hne4 : T.card ≠ 4 := fun h4 => by
      have hrank := (Finset.mem_filter.mp hT).2.2.2
      have hrank_tri : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) ≤ 3 := by
        have hdiff_c : (T \ triangleEdgeSet S).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card htri_sub
          rw [triangleEdgeSet_card hScard, h4] at this; omega
        obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hdiff_c
        have he0_mem : e0 ∈ T := (Finset.mem_sdiff.mp (by rw [he0]; simp)).1
        have hT_eq : T = insert e0 (triangleEdgeSet S) := by
          ext e; constructor
          · intro he
            by_cases hS' : e ∈ triangleEdgeSet S
            · exact Finset.mem_insert_of_mem hS'
            · have : e ∈ T \ triangleEdgeSet S := Finset.mem_sdiff.mpr ⟨he, hS'⟩
              rw [he0, Finset.mem_singleton] at this; exact this ▸ Finset.mem_insert_self _ _
          · intro he; rcases Finset.mem_insert.mp he with rfl | hS'
            · exact he0_mem
            · exact htri_sub hS'
        -- 4 edges containing a triangle leave at least 1 edge incident to at most 1 new vertex,
        -- so the graph has either a component of size 4 + 1 (rank 3) or 3 + 2 (rank 3).
        haveI : Fintype (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).ConnectedComponent := Fintype.ofFinite _
        rw [graphRank_eq_sum_component_sizes]
        let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
        let Vset : Finset (Fin 5) := S ∪ {e0.out.1, e0.out.2}
        have hinc : ∀ u v : Fin 5, G.Adj u v → u ∈ Vset ∧ v ∈ Vset := fun u v huv => by
          have hm := mem_of_fromEdgeSet_adj_5 huv; rw [hT_eq] at hm
          rcases Finset.mem_insert.mp hm with heq | hS'
          · have hmem1 : u ∈ e0 := by rw [← heq]; simp
            have hmem2 : v ∈ e0 := by rw [← heq]; simp
            rw [show e0 = s(e0.out.1, e0.out.2) from (Quot.out_eq e0).symm] at hmem1 hmem2
            exact ⟨Finset.mem_union_right _ (by simpa using hmem1),
                   Finset.mem_union_right _ (by simpa using hmem2)⟩
          · rw [triangleEdgeSet, Finset.mem_image] at hS'
            obtain ⟨⟨x, y⟩, hxy, heq⟩ := hS'; rw [Finset.mem_offDiag] at hxy
            change s(x, y) = s(u, v) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Finset.mem_union_left _ hxy.1, Finset.mem_union_left _ hxy.2.1⟩
            · exact ⟨Finset.mem_union_left _ hxy.2.1, Finset.mem_union_left _ hxy.1⟩
        by_cases hV : Vset.card ≤ 4
        · obtain ⟨w, hw⟩ : ∃ w : Fin 5, w ∉ Vset := by
            by_contra hall; push_neg at hall
            have : Vset = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
            rw [this, Finset.card_univ, Fintype.card_fin] at hV; omega
          let cw := G.connectedComponentMk w
          have hcw1 : cw.supp.ncard = 1 := by
            have heq : cw.supp = {w} := by
              ext x; rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
              constructor
              · intro hx
                have hreach : G.Reachable w x := (SimpleGraph.ConnectedComponent.exact hx).symm
                by_contra hxw
                obtain ⟨q⟩ := hreach
                cases q with
                | nil => exact hxw rfl
                | cons h' _ => exact hw (hinc _ _ h').1
              · rintro rfl; rfl
            rw [heq, Set.ncard_singleton]
          have hsum_v : ∑ c : G.ConnectedComponent, c.supp.ncard = 5 := by
            have h1 : (∑ c : G.ConnectedComponent, c.supp.ncard)
                = ∑ c : G.ConnectedComponent,
                    (Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)).card := by
              apply Finset.sum_congr rfl; intro c _
              have : c.supp = ((Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) : Set (Fin 5)) := by
                ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
              rw [this, Set.ncard_coe_finset]
            rw [h1, ← Finset.card_biUnion]
            · rw [show Finset.univ.biUnion (fun c : G.ConnectedComponent =>
                  Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) = Finset.univ by ext x; simp,
                  Finset.card_univ, Fintype.card_fin]
            · intro c1 _ c2 _ hne
              exact Finset.disjoint_left.mpr fun x h1 h2 => hne
                ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hcard_ge2 : 2 ≤ Fintype.card G.ConnectedComponent := by
            have : ∃ x ∈ S, G.connectedComponentMk x ≠ cw := by
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hScard]; norm_num : 0 < S.card)
              refine ⟨x, hx, fun heq => ?_⟩
              have hxw : x ≠ w := fun h => hw (h ▸ Finset.mem_union_left _ hx)
              have hreach : G.Reachable w x := SimpleGraph.ConnectedComponent.exact heq.symm
              obtain ⟨q⟩ := hreach
              cases q with
              | nil => exact hxw rfl
              | cons h' _ => exact hw (hinc _ _ h').1
            obtain ⟨x, _, hx⟩ := this
            exact Fintype.one_lt_card_iff.mpr ⟨G.connectedComponentMk x, cw, hx⟩
          have hsum_eq : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1)
              = (∑ c : G.ConnectedComponent, c.supp.ncard) - Fintype.card G.ConnectedComponent := by
            have hadd := Finset.sum_add_distrib (s := (Finset.univ : Finset G.ConnectedComponent))
              (f := fun c => c.supp.ncard - 1) (g := fun _ => 1)
            have h1 : ∀ c : G.ConnectedComponent, c.supp.ncard - 1 + 1 = c.supp.ncard := fun c => by
              have := c.nonempty_supp.ncard_pos; omega
            have h2 : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1 + 1) = 5 := by
              rw [Finset.sum_congr rfl fun c _ => h1 c, hsum_v]
            rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hadd
            rw [hsum_v]; exact Nat.eq_sub_of_add_eq hadd.symm
          have hsum_v' : ∑ c : G.ConnectedComponent, c.supp.ncard = 5 := hsum_v
          rw [hsum_eq, hsum_v'] at *; omega
        · -- `|Vset| = 5`, so `e0` is disjoint from `S` → components of size 3 and 2 (rank 3).
          have hdisj_e : e0.out.1 ∉ S ∧ e0.out.2 ∉ S := by
            have hle : Vset.card ≤ S.card + ({e0.out.1, e0.out.2} : Finset (Fin 5)).card :=
              Finset.card_union_le _ _
            have hne_e : e0.out.1 ≠ e0.out.2 := by
              intro heq; have hnd := mem_allEdges.mp (hTsub he0_mem)
              rw [show e0 = s(e0.out.1, e0.out.2) from (Quot.out_eq e0).symm, heq] at hnd
              exact hnd (by simp [Sym2.IsDiag])
            have h2 : ({e0.out.1, e0.out.2} : Finset (Fin 5)).card = 2 := by simp [hne_e]
            constructor <;> intro hm
            · have : Vset.card ≤ 4 := by
                have hsubV : Vset ⊆ S ∪ {e0.out.2} := by
                  intro x hx; simp only [Vset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx with hx | rfl | rfl
                  · exact Or.inl hx
                  · exact Or.inl hm
                  · exact Or.inr rfl
                exact (Finset.card_le_card hsubV).trans (by
                  have hcu := Finset.card_union_le S {e0.out.2}; rw [hScard, Finset.card_singleton] at hcu; omega)
              omega
            · have : Vset.card ≤ 4 := by
                have hsubV : Vset ⊆ S ∪ {e0.out.1} := by
                  intro x hx; simp only [Vset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx with hx | rfl | rfl
                  · exact Or.inl hx
                  · exact Or.inr rfl
                  · exact Or.inl hm
                exact (Finset.card_le_card hsubV).trans (by
                  have hcu := Finset.card_union_le S {e0.out.1}; rw [hScard, Finset.card_singleton] at hcu; omega)
              omega
          obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hScard]; norm_num : 0 < S.card)
          have hno_cross : ∀ u v : Fin 5, G.Adj u v → (u ∈ S ↔ v ∈ S) := fun u v huv => by
            have hm := mem_of_fromEdgeSet_adj_5 huv; rw [hT_eq] at hm
            rcases Finset.mem_insert.mp hm with heq | hS'
            · have h1 : u ∈ e0 := by rw [← heq]; simp
              have h2 : v ∈ e0 := by rw [← heq]; simp
              rw [show e0 = s(e0.out.1, e0.out.2) from (Quot.out_eq e0).symm] at h1 h2
              rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with rfl | rfl <;>
                simp [hdisj_e.1, hdisj_e.2]
            · rw [triangleEdgeSet, Finset.mem_image] at hS'
              obtain ⟨⟨a, b⟩, hab, heq⟩ := hS'; rw [Finset.mem_offDiag] at hab
              change s(a, b) = s(u, v) at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab.1, hab.2.1]
          have hno_reach : ¬ G.Reachable x0 e0.out.1 := fun ⟨p⟩ => by
            have hinv : ∀ {u v : Fin 5}, G.Walk u v → (u ∈ S ↔ v ∈ S) := fun w => by
              induction w with
              | nil => rfl
              | cons h _ ih => exact (hno_cross _ _ h).trans ih
            exact hdisj_e.1 ((hinv p).mp hx0)
          have hcard_ge2 : 2 ≤ Fintype.card G.ConnectedComponent :=
            Fintype.one_lt_card_iff.mpr ⟨G.connectedComponentMk x0, G.connectedComponentMk e0.out.1,
              fun heq => hno_reach (SimpleGraph.ConnectedComponent.exact heq)⟩
          have hsum_v : ∑ c : G.ConnectedComponent, c.supp.ncard = 5 := by
            have h1 : (∑ c : G.ConnectedComponent, c.supp.ncard)
                = ∑ c : G.ConnectedComponent,
                    (Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)).card := by
              apply Finset.sum_congr rfl; intro c _
              have : c.supp = ((Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) : Set (Fin 5)) := by
                ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
              rw [this, Set.ncard_coe_finset]
            rw [h1, ← Finset.card_biUnion]
            · rw [show Finset.univ.biUnion (fun c : G.ConnectedComponent =>
                  Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) = Finset.univ by ext x; simp,
                  Finset.card_univ, Fintype.card_fin]
            · intro c1 _ c2 _ hne
              exact Finset.disjoint_left.mpr fun x h1 h2 => hne
                ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hsum_eq : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1)
              = (∑ c : G.ConnectedComponent, c.supp.ncard) - Fintype.card G.ConnectedComponent := by
            have hadd := Finset.sum_add_distrib (s := (Finset.univ : Finset G.ConnectedComponent))
              (f := fun c => c.supp.ncard - 1) (g := fun _ => 1)
            have h1 : ∀ c : G.ConnectedComponent, c.supp.ncard - 1 + 1 = c.supp.ncard := fun c => by
              have := c.nonempty_supp.ncard_pos; omega
            have h2 : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1 + 1) = 5 := by
              rw [Finset.sum_congr rfl fun c _ => h1 c, hsum_v]
            rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hadd
            rw [hsum_v]; exact Nat.eq_sub_of_add_eq hadd.symm
          have hsum_v' : ∑ c : G.ConnectedComponent, c.supp.ncard = 5 := hsum_v
          rw [hsum_eq, hsum_v'] at *; omega
      omega
    have hle10 : T.card ≤ 10 := (Finset.card_le_card hTsub).trans card_allEdges_5_ddp.le
    obtain ⟨r, hr⟩ := hEv
    have : T.card = 6 ∨ T.card = 8 ∨ T.card = 10 := by omega
    rcases this with h6 | h8 | h10
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h6⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h8⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, h10⟩))
  -- `|N6| ≤ 210 - 10 - 5 = 195`, `|N8| ≤ 45`, `|N10| ≤ 1`.
  have hN10 : N10.card ≤ 1 := by
    calc N10.card ≤ ((allEdges 5).powersetCard 10).card :=
          Finset.card_le_card fun T hT => Finset.mem_powersetCard.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1,
             (Finset.mem_filter.mp hT).2⟩
      _ = Nat.choose 10 10 := by rw [Finset.card_powersetCard, card_allEdges_5_ddp]
      _ = 1 := by norm_num [Nat.choose]
  have hN8 : N8.card ≤ 45 := by
    calc N8.card ≤ ((allEdges 5).powersetCard 8).card :=
          Finset.card_le_card fun T hT => Finset.mem_powersetCard.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1,
             (Finset.mem_filter.mp hT).2⟩
      _ = Nat.choose 10 8 := by rw [Finset.card_powersetCard, card_allEdges_5_ddp]
      _ = 45 := by norm_num [Nat.choose]
  let mkK23 : Finset (Fin 5) → Finset (Sym2 (Fin 5)) := fun A =>
    (allEdges 5).filter (fun e => ∃ a ∈ A, ∃ b ∈ Finset.univ \ A, e = s(a, b))
  let bipK23Fam : Finset (Finset (Sym2 (Fin 5))) :=
    ((Finset.univ : Finset (Fin 5)).powersetCard 2).image mkK23
  let mkK4 : Fin 5 → Finset (Sym2 (Fin 5)) := fun v => (allEdges 5).filter (fun e => v ∉ e)
  let k4Fam : Finset (Finset (Sym2 (Fin 5))) := (Finset.univ : Finset (Fin 5)).image mkK4
  have hk23_sub : bipK23Fam ⊆ (allEdges 5).powersetCard 6 := by
    intro T hT; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
    have hAc : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩
    have heq : mkK23 A = (A ×ˢ (Finset.univ \ A)).image (fun p => s(p.1, p.2)) := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [mkK23, Finset.mem_filter, mem_allEdges, Sym2.mk_isDiag_iff,
        Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Sym2.eq_iff]
      constructor
      · rintro ⟨_, a, ha, b, hb, h⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(x, y), ⟨h1 ▸ ha, h2 ▸ hb⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(y, x), ⟨h2 ▸ ha, h1 ▸ hb⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨fun h => hb (h ▸ ha), a, ha, b, hb, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨fun h => hb (h.symm ▸ ha), a, ha, b, hb, Or.inr ⟨rfl, rfl⟩⟩
    rw [heq, Finset.card_image_of_injOn]
    · rw [Finset.card_product, hAc]
      have hdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [hAc, Finset.card_univ, Fintype.card_fin] at hdiff; omega
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq'
      have h1' := Finset.mem_product.mp h1; have h2' := Finset.mem_product.mp h2
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd h1'.1 (Finset.mem_sdiff.mp h2'.2).2
  have hk23_card : bipK23Fam.card = 10 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; norm_num [Nat.choose]
    · intro A1 hA1 A2 hA2 heq
      have h1c : A1.card = 2 := (Finset.mem_powersetCard.mp hA1).2
      have h2c : A2.card = 2 := (Finset.mem_powersetCard.mp hA2).2
      by_contra hne
      have hex1 : ∃ x ∈ A1, x ∉ A2 := by
        by_contra h; push_neg at h
        exact hne (Finset.eq_of_subset_of_card_le h (by omega))
      have hex2 : ∃ z : Fin 5, z ∉ A1 ∧ z ∉ A2 := by
        have : (A1 ∪ A2).card ≤ 4 := (Finset.card_union_le A1 A2).trans (by omega)
        by_contra hall; push_neg at hall
        have : A1 ∪ A2 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun z =>
          Finset.mem_union.mpr (by by_cases hz : z ∈ A1; exact Or.inl hz; exact Or.inr (hall z hz))
        rw [this, Finset.card_univ, Fintype.card_fin] at ‹_ ≤ 4›; omega
      obtain ⟨x, hx1, hx2⟩ := hex1
      obtain ⟨z, hz1, hz2⟩ := hex2
      have hin1 : s(x, z) ∈ mkK23 A1 := by
        refine Finset.mem_filter.mpr ⟨mem_allEdges.mpr (mt Sym2.mk_isDiag_iff.mp fun h => hz1 (h ▸ hx1)),
          x, hx1, z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz1⟩, rfl⟩
      rw [heq] at hin1
      obtain ⟨a, ha2, b, hb2, heq'⟩ := (Finset.mem_filter.mp hin1).2
      rw [Sym2.eq_iff] at heq'
      rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx2 ha2
      · exact hz2 ha2
  have hk4_sub : k4Fam ⊆ (allEdges 5).powersetCard 6 := by
    intro T hT; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
    refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩
    have hEq : mkK4 v = (Finset.univ.erase v).offDiag.image Sym2.mk.uncurry := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mkK4, Finset.mem_filter, mem_allEdges, Sym2.mk_isDiag_iff, Sym2.mem_iff, not_or,
        Finset.mem_image, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true, Function.uncurry]
      constructor
      · rintro ⟨hne, hva, hvb⟩; exact ⟨(a, b), ⟨Ne.symm hva, Ne.symm hvb, hne⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, heq⟩; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hxy, Ne.symm hx, Ne.symm hy⟩
        · exact ⟨hxy.symm, Ne.symm hy, Ne.symm hx⟩
    rw [hEq, Sym2.card_image_offDiag, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]; norm_num [Nat.choose]
  have hk4_card : k4Fam.card = 5 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro v1 v2 heq
      by_contra hne
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin 5, w ≠ v1 ∧ w ≠ v2 := by
        have hlt : ({v1, v2} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
        have : ∃ w ∈ (Finset.univ : Finset (Fin 5)), w ∉ ({v1, v2} : Finset (Fin 5)) := by
          by_contra hall; push_neg at hall
          have := Finset.card_le_card (s := Finset.univ) (t := ({v1, v2} : Finset (Fin 5)))
            fun w _ => hall w (Finset.mem_univ w)
          rw [Finset.card_univ, Fintype.card_fin] at this; omega
        obtain ⟨w, _, hw⟩ := this
        exact ⟨w, fun h => hw (by simp [h]), fun h => hw (by simp [h])⟩
      have hin : s(v1, w) ∈ mkK4 v2 := Finset.mem_filter.mpr
        ⟨mem_allEdges.mpr (mt Sym2.mk_isDiag_iff.mp hw1.symm), by simp [Sym2.mem_iff, Ne.symm hne, hw2.symm]⟩
      rw [← heq] at hin
      exact (Finset.mem_filter.mp hin).2 (by simp)
  have hdisj_k23_k4 : Disjoint bipK23Fam k4Fam := by
    refine Finset.disjoint_left.mpr fun T h1 h2 => ?_
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v, _, heq⟩ := Finset.mem_image.mp h2
    have hAc : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    by_cases hv : v ∈ A
    · have hpos : 0 < (Finset.univ \ A).card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        rw [hAc, Finset.card_univ, Fintype.card_fin] at this; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      have hin : s(v, b) ∈ mkK23 A := Finset.mem_filter.mpr
        ⟨mem_allEdges.mpr (mt Sym2.mk_isDiag_iff.mp fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hv)),
         v, hv, b, hb, rfl⟩
      rw [← heq] at hin; exact (Finset.mem_filter.mp hin).2 (by simp)
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hAc]; norm_num : 0 < A.card)
      have hin : s(a, v) ∈ mkK23 A := Finset.mem_filter.mpr
        ⟨mem_allEdges.mpr (mt Sym2.mk_isDiag_iff.mp fun h => hv (h ▸ ha)),
         a, ha, v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rw [← heq] at hin; exact (Finset.mem_filter.mp hin).2 (by simp)
  have hdisj_N6_k23 : Disjoint N6 bipK23Fam := by
    refine Finset.disjoint_left.mpr fun T h1 h2 => ?_
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp h2
    apply (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
    refine ⟨⟨fun x => if x ∈ A then 0 else 1, fun {x y} hxy => ?_⟩⟩
    obtain ⟨a, ha, b, hb, heq⟩ := (Finset.mem_filter.mp (mem_of_fromEdgeSet_adj_5 hxy)).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, (Finset.mem_sdiff.mp hb).2]
  have hdisj_N6_k4 : Disjoint N6 k4Fam := by
    refine Finset.disjoint_left.mpr fun T h1 h2 => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
    have hrank4 : graphRank (SimpleGraph.fromEdgeSet (mkK4 v : Set (Sym2 (Fin 5)))) = 4 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.2
    let G := SimpleGraph.fromEdgeSet (mkK4 v : Set (Sym2 (Fin 5)))
    haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hsum_v : ∑ c : G.ConnectedComponent, c.supp.ncard = 5 := by
      have h1 : (∑ c : G.ConnectedComponent, c.supp.ncard)
          = ∑ c : G.ConnectedComponent,
              (Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)).card := by
        apply Finset.sum_congr rfl; intro c _
        have : c.supp = ((Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) : Set (Fin 5)) := by
          ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
        rw [this, Set.ncard_coe_finset]
      rw [h1, ← Finset.card_biUnion]
      · rw [show Finset.univ.biUnion (fun c : G.ConnectedComponent =>
            Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) = Finset.univ by ext x; simp,
            Finset.card_univ, Fintype.card_fin]
      · intro c1 _ c2 _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 => hne
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hno_adj_v : ∀ w : Fin 5, ¬ G.Adj v w := fun w hvw =>
      (Finset.mem_filter.mp (mem_of_fromEdgeSet_adj_5 hvw)).2 (by simp)
    obtain ⟨u, huv⟩ : ∃ u : Fin 5, u ≠ v := by
      rcases eq_or_ne (0 : Fin 5) v with rfl | h0
      · exact ⟨1, by decide⟩
      · exact ⟨0, h0⟩
    have hcard_ge2 : 2 ≤ Fintype.card G.ConnectedComponent :=
      Fintype.one_lt_card_iff.mpr ⟨G.connectedComponentMk v, G.connectedComponentMk u, fun heq => by
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
        cases p with
        | nil => exact huv rfl
        | cons h _ => exact hno_adj_v _ h⟩
    have hsum_eq : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1)
        = (∑ c : G.ConnectedComponent, c.supp.ncard) - Fintype.card G.ConnectedComponent := by
      have hadd := Finset.sum_add_distrib (s := (Finset.univ : Finset G.ConnectedComponent))
        (f := fun c => c.supp.ncard - 1) (g := fun _ => 1)
      have h1' : ∀ c : G.ConnectedComponent, c.supp.ncard - 1 + 1 = c.supp.ncard := fun c => by
        have := c.nonempty_supp.ncard_pos; omega
      have h2' : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1 + 1) = 5 := by
        rw [Finset.sum_congr rfl fun c _ => h1' c, hsum_v]
      rw [h2', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hadd
      rw [hsum_v]; exact Nat.eq_sub_of_add_eq hadd.symm
    rw [graphRank_eq_sum_component_sizes, hsum_eq, hsum_v] at hrank4
    omega
  have hN6 : N6.card ≤ 195 := by
    have hN6_sub : N6 ⊆ (allEdges 5).powersetCard 6 := fun T hT =>
      Finset.mem_powersetCard.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1,
         (Finset.mem_filter.mp hT).2⟩
    have hu : N6 ∪ (bipK23Fam ∪ k4Fam) ⊆ (allEdges 5).powersetCard 6 :=
      Finset.union_subset hN6_sub (Finset.union_subset hk23_sub hk4_sub)
    have hd : Disjoint N6 (bipK23Fam ∪ k4Fam) := Finset.disjoint_union_right.mpr ⟨hdisj_N6_k23, hdisj_N6_k4⟩
    have htot := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hdisj_k23_k4,
        hk23_card, hk4_card, Finset.card_powersetCard, card_allEdges_5_ddp,
        show Nat.choose 10 6 = 210 by norm_num [Nat.choose]] at htot
    omega
  calc NB4.card ≤ (N6 ∪ (N8 ∪ N10)).card := Finset.card_le_card hsub
    _ ≤ N6.card + (N8 ∪ N10).card := Finset.card_union_le _ _
    _ ≤ N6.card + (N8.card + N10.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 195 + (45 + 1) := by omega
    _ = 241 := by norm_num

private lemma nonBipEvenSum_k5_sharp {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations 5 γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    nonBipEvenSum μ R ≤ ((15 / 2 : ℝ) * M + (241 / 10 : ℝ) * M ^ 2) * tau μ R := by
  let NB : Finset (Finset (Sym2 (Fin 5))) := (allEdges 5).powerset.filter (fun T =>
    ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).IsBipartite ∧ Even T.card)
  let NB3 : Finset (Finset (Sym2 (Fin 5))) := NB.filter (fun T =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 3)
  let NB4 : Finset (Finset (Sym2 (Fin 5))) := NB.filter (fun T =>
    graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = 4)
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have hEq_sum : nonBipEvenSum μ R = ∑ T ∈ NB, pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) := by
    unfold nonBipEvenSum; rw [← Finset.sum_filter]
  have hpart : NB = NB3 ∪ NB4 := by
    ext T; simp only [Finset.mem_union, NB3, NB4, Finset.mem_filter]
    constructor
    · intro hT
      have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))
      have hNB : ¬ G.IsBipartite := (Finset.mem_filter.mp hT).2.1
      have hEvT : Even T.card := (Finset.mem_filter.mp hT).2.2
      have hEvG : Even G.edgeSet.ncard := by
        rwa [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]
      obtain ⟨S, hScard, hSclique⟩ := K5Helpers.containsTriangle_of_not_bip_even_5 hNB hEvG
      have hrank_le : graphRank G ≤ 4 := by
        have := graphRank_le_pred_card (k := 5) (by omega) G; omega
      have hrank_ge3 : 3 ≤ graphRank G := by
        have htri_sub : triangleEdgeSet S ⊆ T := by
          intro e he; rw [triangleEdgeSet, Finset.mem_image] at he
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he; rw [Finset.mem_offDiag] at hxy
          exact mem_of_fromEdgeSet_adj_5 (hSclique (by simp [cliqueOn_adj, hxy.1, hxy.2.1, hxy.2.2]))
        have hT_ge4 : 4 ≤ T.card := by
          have h3 := (triangleEdgeSet_card hScard).symm.trans_le (Finset.card_le_card htri_sub)
          obtain ⟨r, hr⟩ := hEvT; omega
        by_contra hlt3
        haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
        have hsum := graphRank_eq_sum_component_sizes G
        have hcle3 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 3 := fun c => by
          have hs := Finset.single_le_sum (s := Finset.univ)
            (f := fun d : G.ConnectedComponent => d.supp.ncard - 1)
            (by intro d _; exact Nat.zero_le _) (Finset.mem_univ c)
          omega
        -- At most 3 edges when every component has size ≤ 3 and `∑ (m_i - 1) ≤ 2`.
        have hT_le : T.card ≤ ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 := by
          have hsub_e : T ⊆ Finset.univ.biUnion (fun c : G.ConnectedComponent =>
              (Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)).offDiag.image Sym2.mk.uncurry) := by
            intro e he; induction e using Sym2.ind with | _ a b =>
            have hne : a ≠ b := by
              have hnd := mem_allEdges.mp (hTsub he); simpa [Sym2.mk_isDiag_iff] using hnd
            have hadj : G.Adj a b := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hne⟩
            refine Finset.mem_biUnion.mpr ⟨G.connectedComponentMk a, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.ConnectedComponent.sound hadj.symm.reachable⟩,
                 hne⟩, rfl⟩⟩
          calc T.card
              ≤ ∑ c : G.ConnectedComponent,
                  ((Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)).offDiag.image
                    Sym2.mk.uncurry).card := (Finset.card_le_card hsub_e).trans Finset.card_biUnion_le
            _ = ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 := by
                apply Finset.sum_congr rfl; intro c _
                rw [Sym2.card_image_offDiag]
                have heq : c.supp = ((Finset.univ.filter (fun x : Fin 5 => G.connectedComponentMk x = c)) : Set (Fin 5)) := by
                  ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
                rw [heq, Set.ncard_coe_finset]
        have hmax : ∑ c : G.ConnectedComponent, Nat.choose c.supp.ncard 2 ≤ 3 := by
          have hsum2 : ∑ c : G.ConnectedComponent, (c.supp.ncard - 1) ≤ 2 := by omega
          by_cases hex3 : ∃ c0 : G.ConnectedComponent, c0.supp.ncard = 3
          · obtain ⟨c0, hc0⟩ := hex3
            have hdec := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
              (fun d => d.supp.ncard - 1) (Finset.mem_univ c0)
            rw [hc0] at hdec
            have hrest0 : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
                (d.supp.ncard - 1) = 0 := by omega
            have hdec2 := Finset.add_sum_erase (Finset.univ : Finset G.ConnectedComponent)
              (fun d => Nat.choose d.supp.ncard 2) (Finset.mem_univ c0)
            rw [← hdec2, hc0]
            have hsc : ∑ d ∈ (Finset.univ : Finset G.ConnectedComponent).erase c0,
                Nat.choose d.supp.ncard 2 = 0 := by
              apply Finset.sum_eq_zero; intro d hd
              have hd0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest0 d hd
              have hpos := d.nonempty_supp.ncard_pos
              rw [show d.supp.ncard = 1 by omega]; norm_num [Nat.choose]
            rw [hsc]; norm_num [Nat.choose]
          · push_neg at hex3
            have hle2 : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ 2 := fun c => by
              have := hcle3 c; have := hex3 c; omega
            have hch : ∀ m : ℕ, 1 ≤ m → m ≤ 2 → Nat.choose m 2 ≤ m - 1 := fun m h1 h2 => by
              rcases m with _ | _ | _ | m <;> (try omega) <;> norm_num [Nat.choose]
            exact (Finset.sum_le_sum fun c _ => hch _ c.nonempty_supp.ncard_pos (hle2 c)).trans (by omega)
        omega
      rcases (show graphRank G = 3 ∨ graphRank G = 4 by omega) with h3 | h4
      · exact Or.inl ⟨hT, h3⟩
      · exact Or.inr ⟨hT, h4⟩
    · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
  have hdisj : Disjoint NB3 NB4 := Finset.disjoint_left.mpr fun T h3 h4 => by
    have e3 := (Finset.mem_filter.mp h3).2; have e4 := (Finset.mem_filter.mp h4).2; omega
  -- Helper: `S_5`-symmetry double-counting bound for any `S_5`-invariant rank class `F ⊆ NB`.
  let tCount : Finset (Sym2 (Fin 5)) → ℕ := fun T =>
    ((triangles 5).filter (fun S => triangleEdgeSet S ⊆ T)).card
  have ht_pos : ∀ T ∈ NB, 0 < tCount T := fun T hT => by
    have hTsub : T ⊆ allEdges 5 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hEvG : Even (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).edgeSet.ncard := by
      rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub]
      exact (Finset.mem_filter.mp hT).2.2
    obtain ⟨S, hScard, hSclique⟩ := K5Helpers.containsTriangle_of_not_bip_even_5 (Finset.mem_filter.mp hT).2.1 hEvG
    refine Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨mem_triangles.mpr hScard, fun e he => ?_⟩⟩
    rw [triangleEdgeSet, Finset.mem_image] at he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he; rw [Finset.mem_offDiag] at hxy
    exact mem_of_fromEdgeSet_adj_5 (hSclique (by simp [cliqueOn_adj, hxy.1, hxy.2.1, hxy.2.2]))
  have hsym_bound : ∀ (F : Finset (Finset (Sym2 (Fin 5)))) (r : ℕ),
      F ⊆ NB →
      (∀ T ∈ F, graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) = r) →
      (∀ (σ : Equiv.Perm (Fin 5)) (T : Finset (Sym2 (Fin 5))), T ∈ F ↔ T.image (Sym2.map σ) ∈ F) →
      ∑ T ∈ F, pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        ≤ ((F.card : ℝ) / 10) * M ^ (r + 1 - 3) * tau μ R := by
    intro F r hF_sub hF_rk hF_sym
    let wt : Finset (Fin 5) → ℝ := fun S =>
      ∑ T ∈ F, if triangleEdgeSet S ⊆ T then (tCount T : ℝ)⁻¹ else 0
    have hwt_const : ∀ S1 ∈ triangles 5, ∀ S2 ∈ triangles 5, wt S1 = wt S2 := by
      intro S1 hS1 S2 hS2
      have hc1 : S1.card = 3 := mem_triangles.mp hS1
      have hc2 : S2.card = 3 := mem_triangles.mp hS2
      let eIn : {x : Fin 5 // x ∈ S1} ≃ {x : Fin 5 // x ∈ S2} :=
        Fintype.equivOfCardEq (by simp [hc1, hc2])
      let eOut : {x : Fin 5 // x ∉ S1} ≃ {x : Fin 5 // x ∉ S2} :=
        Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
          have : Fintype.card {x : Fin 5 // x ∈ S1} = 3 := by simp [hc1]
          have : Fintype.card {x : Fin 5 // x ∈ S2} = 3 := by simp [hc2]
          omega)
      let σ : Equiv.Perm (Fin 5) :=
        { toFun := fun x => if hx : x ∈ S1 then (eIn ⟨x, hx⟩).1 else (eOut ⟨x, hx⟩).1
          invFun := fun y => if hy : y ∈ S2 then (eIn.symm ⟨y, hy⟩).1 else (eOut.symm ⟨y, hy⟩).1
          left_inv := fun x => by by_cases hx : x ∈ S1 <;> simp [hx, (eIn _).2, (eOut _).2]
          right_inv := fun y => by by_cases hy : y ∈ S2 <;> simp [hy, (eIn.symm _).2, (eOut.symm _).2] }
      have hσS : S1.image σ = S2 := by
        ext y; simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; simp [σ, hx, (eIn ⟨x, hx⟩).2]
        · intro hy; exact ⟨(eIn.symm ⟨y, hy⟩).1, (eIn.symm ⟨y, hy⟩).2, by simp [σ, (eIn.symm ⟨y, hy⟩).2]⟩
      have ht_inv : ∀ T, tCount (T.image (Sym2.map σ)) = tCount T := fun T => by
        dsimp [tCount]
        refine Finset.card_bij (fun S _ => S.image σ.symm) ?_ ?_ ?_
        · intro S hS
          have hS' := Finset.mem_filter.mp hS
          refine Finset.mem_filter.mpr ⟨mem_triangles.mpr (by
            rw [Finset.card_image_of_injective _ σ.symm.injective]; exact mem_triangles.mp hS'.1), ?_⟩
          intro e he
          have he' : Sym2.map σ e ∈ triangleEdgeSet S := by
            have hS_eq : (S.image σ.symm).image σ = S := by ext x; simp [Finset.mem_image]
            have hm := triangleEdgeSet_map σ (S.image σ.symm)
            rw [hS_eq] at hm
            rw [← hm]
            exact Finset.mem_image_of_mem _ he
          obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp (hS'.2 he')
          have h4 : e0 = e := Sym2.map.injective σ.injective heq
          rwa [← h4]
        · intro A _ B _ heq
          ext x; have := congrArg (fun Z => σ.symm x ∈ Z) heq; simpa [Finset.mem_image] using this
        · intro S hS
          have hS' := Finset.mem_filter.mp hS
          refine ⟨S.image σ, Finset.mem_filter.mpr ⟨mem_triangles.mpr (by
            rw [Finset.card_image_of_injective _ σ.injective]; exact mem_triangles.mp hS'.1), ?_⟩,
            by ext x; simp [Finset.mem_image]⟩
          rw [← triangleEdgeSet_map σ S]
          exact Finset.image_subset_image hS'.2
      dsimp [wt]
      let mapT : Finset (Sym2 (Fin 5)) ≃ Finset (Sym2 (Fin 5)) :=
        { toFun := fun T => T.image (Sym2.map σ)
          invFun := fun T => T.image (Sym2.map σ.symm)
          left_inv := fun T => by ext e; simp [Finset.mem_image, Sym2.map_map]
          right_inv := fun T => by ext e; simp [Finset.mem_image, Sym2.map_map] }
      refine Finset.sum_bij (fun T _ => mapT T) (fun T hT => (hF_sym σ T).mp hT)
        (fun _ _ _ _ h => mapT.injective h)
        (fun T hT => ⟨mapT.symm T, (hF_sym σ (mapT.symm T)).mpr (by rw [show (mapT.symm T).image (Sym2.map σ) = T from mapT.apply_symm_apply T]; exact hT),
          mapT.apply_symm_apply T⟩) ?_
      intro T _
      have hsub_iff : triangleEdgeSet S1 ⊆ T ↔ triangleEdgeSet S2 ⊆ T.image (Sym2.map σ) := by
        rw [← hσS, ← triangleEdgeSet_map σ S1]
        constructor
        · exact Finset.image_subset_image
        · intro h e he
          obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ he))
          have h4 : e0 = e := Sym2.map.injective σ.injective heq
          rwa [← h4]
      change (if triangleEdgeSet S1 ⊆ T then (tCount T : ℝ)⁻¹ else 0)
        = (if triangleEdgeSet S2 ⊆ T.image (Sym2.map σ) then (tCount (T.image (Sym2.map σ)) : ℝ)⁻¹ else 0)
      rw [ht_inv T]
      by_cases h : triangleEdgeSet S1 ⊆ T
      · rw [ite_eq_left h, ite_eq_left (hsub_iff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hsub_iff.mpr h)]
    have hsum_wt : ∑ S ∈ triangles 5, wt S = (F.card : ℝ) := by
      dsimp [wt]; rw [Finset.sum_comm]
      calc ∑ T ∈ F, ∑ S ∈ triangles 5, (if triangleEdgeSet S ⊆ T then (tCount T : ℝ)⁻¹ else 0)
          = ∑ T ∈ F, (tCount T : ℝ) * (tCount T : ℝ)⁻¹ := by
              apply Finset.sum_congr rfl; intro T _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ _T ∈ F, (1 : ℝ) := by
              apply Finset.sum_congr rfl; intro T hT
              exact mul_inv_cancel₀ (by exact_mod_cast (ht_pos T (hF_sub hT)).ne')
        _ = (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have htri_card : (triangles 5).card = 10 := by
      have : triangles 5 = (Finset.univ : Finset (Fin 5)).powersetCard 3 := by ext S; simp [triangles, mem_triangles]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; norm_num [Nat.choose]
    have hwt_val : ∀ S ∈ triangles 5, wt S = (F.card : ℝ) / 10 := fun S hS => by
      have h10 : 10 * wt S = ∑ S' ∈ triangles 5, wt S' := by
        calc 10 * wt S = ((triangles 5).card : ℝ) * wt S := by rw [htri_card]; norm_num
          _ = ∑ _S' ∈ triangles 5, wt S := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ S' ∈ triangles 5, wt S' := Finset.sum_congr rfl fun S' hS' => hwt_const S hS S' hS'
      linarith [h10, hsum_wt]
    calc ∑ T ∈ F, pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5))))
        = ∑ T ∈ F, ∑ S ∈ triangles 5,
            (if triangleEdgeSet S ⊆ T then (tCount T : ℝ)⁻¹ * pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) else 0) := by
            apply Finset.sum_congr rfl; intro T hT
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ (by exact_mod_cast (ht_pos T (hF_sub hT)).ne'), one_mul]
      _ = ∑ S ∈ triangles 5, ∑ T ∈ F,
            (if triangleEdgeSet S ⊆ T then (tCount T : ℝ)⁻¹ * pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ S ∈ triangles 5, ∑ T ∈ F,
            (if triangleEdgeSet S ⊆ T then (tCount T : ℝ)⁻¹ * (M ^ (r + 1 - 3) * pGraph μ R (cliqueOn S)) else 0) := by
          apply Finset.sum_le_sum; intro S hS
          apply Finset.sum_le_sum; intro T hT
          by_cases hsub' : triangleEdgeSet S ⊆ T
          · rw [ite_eq_left hsub', ite_eq_left hsub']
            have hgeo : ∀ i j, i ∈ S → j ∈ S → i ≠ j →
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 5)))).Adj i j := fun i j hi hj hij => by
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨hsub' (Finset.mem_image.mpr ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩, rfl⟩), hij⟩
            have hbd := pGraph_triangle_core_extension hμ (mem_triangles.mp hS) hgeo hM0 hM
            rw [hF_rk T hT, mem_triangles.mp hS] at hbd
            exact mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Nat.cast_nonneg _))
          · rw [ite_eq_right hsub', ite_eq_right hsub']
      _ = ∑ S ∈ triangles 5, wt S * (M ^ (r + 1 - 3) * pGraph μ R (cliqueOn S)) := by
          apply Finset.sum_congr rfl; intro S _; dsimp [wt]; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro T _; by_cases h : triangleEdgeSet S ⊆ T <;> simp [h]
      _ = ((F.card : ℝ) / 10) * M ^ (r + 1 - 3) * tau μ R := by
          rw [Finset.sum_congr rfl fun S hS => by rw [hwt_val S hS]]
          unfold tau; simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro S _; ring
  have hsym_NB : ∀ (σ : Equiv.Perm (Fin 5)) (T : Finset (Sym2 (Fin 5))), T ∈ NB ↔ T.image (Sym2.map σ) ∈ NB := by
    have hdir : ∀ (σ : Equiv.Perm (Fin 5)) (T : Finset (Sym2 (Fin 5))), T ∈ NB → T.image (Sym2.map σ) ∈ NB := by
      intro σ T hT
      have hT' := Finset.mem_filter.mp hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro e he; obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
        have hnd := mem_allEdges.mp (Finset.mem_powerset.mp hT'.1 he0)
        induction e0 using Sym2.ind with | _ a b =>
        simp only [Sym2.mk_isDiag_iff] at hnd
        exact mem_allEdges.mpr (mt Sym2.mk_isDiag_iff.mp (σ.injective.ne hnd))
      · rw [isBipartite_iso (fromEdgeSet_map_iso (σ := σ) (T := T))]; exact hT'.2.1
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective σ.injective)]; exact hT'.2.2
    intro σ T; refine ⟨hdir σ T, fun h => ?_⟩
    have h1 := hdir σ.symm (T.image (Sym2.map σ)) h
    have heq : (T.image (Sym2.map σ)).image (Sym2.map σ.symm) = T := by
      ext e; induction e using Sym2.ind with | _ x y =>
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e0, he0, rfl⟩, h2⟩
        have h3 : Sym2.map σ.symm (Sym2.map σ e0) = e0 := by
          induction e0 using Sym2.ind with | _ a b => simp
        rw [h3] at h2; rwa [← h2]
      · intro he; exact ⟨s(σ x, σ y), ⟨s(x, y), he, rfl⟩, by simp⟩
    rwa [heq] at h1
  have h3 := hsym_bound NB3 3 (Finset.filter_subset _ _) (fun T hT => (Finset.mem_filter.mp hT).2)
    (fun σ T => by
      simp only [NB3, Finset.mem_filter, hsym_NB σ T,
        graphRank_iso (fromEdgeSet_map_iso (σ := σ) (T := T))])
  have h4 := hsym_bound NB4 4 (Finset.filter_subset _ _) (fun T hT => (Finset.mem_filter.mp hT).2)
    (fun σ T => by
      simp only [NB4, Finset.mem_filter, hsym_NB σ T,
        graphRank_iso (fromEdgeSet_map_iso (σ := σ) (T := T))])
  have hc3 : NB3.card ≤ 75 :=
    (Finset.card_le_card fun T hT => by
      have h1 := Finset.mem_filter.mp hT; have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨h2.1, h2.2.1, h2.2.2, h1.2⟩).trans K5Helpers.card_rank3_even_nonbip_5_le
  have hc4 : NB4.card ≤ 241 :=
    (Finset.card_le_card fun T hT => by
      have h1 := Finset.mem_filter.mp hT; have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨h2.1, h2.2.1, h2.2.2, h1.2⟩).trans card_NB4_5_le
  rw [hEq_sum, hpart, Finset.sum_union hdisj]
  have h3' : ((NB3.card : ℝ) / 10) * M ^ (3 + 1 - 3) * tau μ R ≤ (15 / 2 : ℝ) * M * tau μ R := by
    have : (NB3.card : ℝ) ≤ 75 := by exact_mod_cast hc3
    have := mul_le_mul_of_nonneg_right (by linarith : (NB3.card : ℝ) / 10 ≤ 15 / 2)
      (mul_nonneg hM0 htau0)
    simpa [mul_assoc] using this
  have h4' : ((NB4.card : ℝ) / 10) * M ^ (4 + 1 - 3) * tau μ R ≤ (241 / 10 : ℝ) * M ^ 2 * tau μ R := by
    have : (NB4.card : ℝ) ≤ 241 := by exact_mod_cast hc4
    have := mul_le_mul_of_nonneg_right (by linarith : (NB4.card : ℝ) / 10 ≤ 241 / 10)
      (mul_nonneg (sq_nonneg M) htau0)
    simpa [mul_assoc] using this
  linarith

/-- **Lemma `lem:k5-closure`** (Appendix A.2, exact sharp five-coordinate closure bound):
`d ≤ L - (1 - (15/2) M - (241/10) M^2) τ - (1 - 4 M) ω`. -/
theorem lem_k5_closure {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations 5 γ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    eventProb μ (GoodWord R)
      ≤ forestFunctional μ R
        - (1 - (15 / 2 : ℝ) * M - (241 / 10 : ℝ) * M ^ 2) * tau μ R
        - (1 - 4 * M) * omega μ R := by
  have hdec := closure_decomposition μ R
  have hnb := (nonBipSum_le_evenPart_sub_tau hμ R).trans
    (sub_le_sub_right (nonBipEvenSum_k5_sharp hμ hM0 hM) _)
  have hbd_eq := bipDefectSum_eq_even_sub_odd μ R
  have hfour := omega_le_bipDefectEvenSum hμ R
  have hodd := K5Helpers.bipDefectOddSum_k5_le hμ hM0 hM
  linarith only [hdec, hnb, hbd_eq, hfour, hodd]

/-- **Theorem 1.4 (`k = 5` even case)**: `P*_DP(K_5, q) = P_5(q)` for every even `q ≥ 10`. -/
theorem dualDPColorFunction_even_k5 {q : ℕ} (hEven : Even q) (hq : 10 ≤ q) :
    (dualDPColorFunction 5 q : ℝ) = Pj 5 (q : ℝ) := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  obtain ⟨cov0, hcov0⟩ := dpColoringCount_constDPCover_even (k := 5) (by omega) hEven (by omega)
  have hEq : dualDPColorFunction 5 q = dpColoringCount cov0 := by
    apply dualDPColorFunction_eq_of_isGreatest _ ⟨cov0, rfl⟩
    intro cov
    let μ : Fin q → ℝ := fun _ => (q : ℝ)⁻¹
    have hμ : IsProbability μ := ⟨fun _ => by positivity, by
      simp [μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hqR.ne']⟩
    have hM0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    haveI : Nonempty (Fin q) := ⟨⟨0, hqpos⟩⟩
    have hM : ∀ (i j v : Fin 5), i < j → (v = i ∨ v = j) → ∀ a : Fin q,
        μ a ≠ 0 → fcond μ (coverRel cov) i j v a ≤ (q : ℝ)⁻¹ :=
      fun i j v hij hv a _ => (fcond_coverRel_uniform hqpos cov hij hv a).le
    have hdec := closure_decomposition μ (coverRel cov)
    have hnb := (nonBipSum_le_evenPart_sub_tau hμ (coverRel cov)).trans
      (sub_le_sub_right (nonBipEvenSum_k5_sharp hμ hM0 hM) _)
    have hbd_eq := bipDefectSum_eq_even_sub_odd μ (coverRel cov)
    have hfour := omega_le_bipDefectEvenSum hμ (coverRel cov)
    have hodd := K5Helpers.bipDefectOddSum_k5_le hμ hM0 hM
    have htau0 : 0 ≤ tau μ (coverRel cov) := tau_nonneg hμ.1 _
    have homega0 : 0 ≤ omega μ (coverRel cov) := omega_nonneg hμ.1 _
    have hinv10 : (q : ℝ)⁻¹ ≤ 1 / 10 := by
      have : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      rw [show (1 : ℝ) / 10 = (10 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) this
    have hinv_sq : ((q : ℝ)⁻¹) ^ 2 ≤ 1 / 100 := by
      have : ((q : ℝ)⁻¹) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hM0 hinv10 2
      linarith
    have hc1 : (15 / 2 : ℝ) * (q : ℝ)⁻¹ + (241 / 10 : ℝ) * ((q : ℝ)⁻¹) ^ 2 ≤ 1 := by linarith
    have hc2 : 4 * (q : ℝ)⁻¹ ≤ 1 := by linarith
    have hcl : eventProb μ (GoodWord (coverRel cov)) ≤ forestFunctional μ (coverRel cov) := by
      have := mul_le_mul_of_nonneg_right hc1 htau0
      have := mul_le_mul_of_nonneg_right hc2 homega0
      linarith
    have hff := forestFunctional_eq_bk_of_fcond_eq (by omega : 4 ≤ 5) hμ
      (inv_pos.mpr hqR) (by linarith : (q : ℝ)⁻¹ ≤ 1)
      (fun i j v hij hv a _ => fcond_coverRel_uniform hqpos cov hij hv a)
    have hd : (dpColoringCount cov : ℝ) / (q : ℝ) ^ 5 ≤ Bk 5 q := by
      rw [← eventProb_uniform_coverRel hqpos cov]
      exact hcl.trans_eq hff
    have hBk_eq : Bk 5 q = Pj 5 (q : ℝ) / (q : ℝ) ^ 5 := by
      unfold Bk bk; rw [inv_inv, div_eq_mul_inv, inv_pow, mul_comm]
    rw [hBk_eq] at hd
    have hleR : (dpColoringCount cov : ℝ) ≤ (dpColoringCount cov0 : ℝ) := by
      rw [hcov0]; exact (div_le_div_iff_of_pos_right (pow_pos hqR 5)).mp hd
    exact_mod_cast hleR
  rw [hEq, hcov0]

/-- **Theorem 1.4 (`thm:DP`)**: Complete statement combining the general even bound,
the sharp `k = 5` even bound (`q ≥ 10`), and the eventual odd formula. -/
theorem thm_DP (k : ℕ) (hk : 4 ≤ k) :
    (∀ q : ℕ, Even q → 8 * 2 ^ (Nat.choose k 2) ≤ q →
      (dualDPColorFunction k q : ℝ) = Pj k (q : ℝ)) ∧
    (k = 5 → ∀ q : ℕ, Even q → 10 ≤ q →
      (dualDPColorFunction 5 q : ℝ) = Pj 5 (q : ℝ)) ∧
    (∃ q0 : ℕ, 2 * k + 3 ≤ q0 ∧ ∀ q : ℕ, Odd q → q0 ≤ q →
      (dualDPColorFunction k q : ℝ) = Wk k q 1) :=
  ⟨fun _ hEven hq => dualDPColorFunction_even hk hEven hq,
   fun _ _ hEven hq => dualDPColorFunction_even_k5 hEven hq,
   dualDPColorFunction_odd_eventually k hk⟩

end UniformTuran

