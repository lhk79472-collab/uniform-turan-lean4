import MathPaper.UniformTuran.SmallK4
import MathPaper.UniformTuran.UniformMarginals
import MathPaper.UniformTuran.WindowGluing
import MathPaper.UniformTuran.Section7Universal
import MathPaper.UniformTuran.AlgebraicDegree

/-!
# Appendix A.1: Sharp forest domination, `rem:fourperm`, and `prop:coupling`

This file completes the remaining Appendix A.1 results:
1. `lem_forest_k4_sharp`: Lemma `lem:forest` with the exact threshold `M ≤ 1 / 3`
   (sharpening `lem_forest_k4` which assumed `M ≤ 1 / 12`).
2. `closure_k4_uniform`: exact closure inequality `Φ_q(μ) ≤ B_4(q) - (1 - 3/q) τ - ω`
   for uniform one-dimensional marginals on `[q]^3`.
3. `omega_add_three_tau_k4_ge`: universal odd inequality `ω + 3 h τ ≥ 3 h^4`
   for odd `q ≥ 5`.
4. `rem_fourperm`: exact density formula `B_4(q) - (q - fix(p^2)) / q^4` for any
   derangement `p` on `Fin q`.
5. `prop_coupling`: Proposition `prop:coupling` (sharp upper bounds and attainability
   for even `q ≥ 4` and odd `q ≥ 7`).
6. `prop_coupling_Z`: the equivalent expectation bound for the failed-test count `Z`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Sharp `M ≤ 1 / 3` form of `lem:forest` -/

section SharpForestK4

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

private lemma symBad_iff_edgeBad_4' (R : PairRelations 4 γ) (c : Fin 4 → γ)
    {e : Sym2 (Fin 4)} (he : e ∈ allEdges 4) :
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

private lemma symBad_eq_of_eq_on_4 (R : PairRelations 4 γ) {c1 c2 : Fin 4 → γ}
    {e : Sym2 (Fin 4)} (he : ∀ w : Fin 4, w ∈ e → c1 w = c2 w) :
    symBad R c1 e ↔ symBad R c2 e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hmin : c1 (min u v) = c2 (min u v) := by
      rcases min_choice u v with h | h <;> rw [h]
      · exact he u (by simp)
      · exact he v (by simp)
    have hmax : c1 (max u v) = c2 (max u v) := by
      rcases max_choice u v with h | h <;> rw [h]
      · exact he u (by simp)
      · exact he v (by simp)
    rw [symBad_mk, symBad_mk, hmin, hmax]

private lemma badAll_eq_of_eq_on_4 (R : PairRelations 4 γ) {U : Finset (Sym2 (Fin 4))}
    {c1 c2 : Fin 4 → γ} (h : ∀ e ∈ U, ∀ w : Fin 4, w ∈ e → c1 w = c2 w) :
    BadAll R U c1 ↔ BadAll R U c2 :=
  forall_congr' fun e => forall_congr' fun he => symBad_eq_of_eq_on_4 R (h e he)

private lemma sum_wordWeight_bad_pendant_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations 4 γ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {u v : Fin 4} (huv : u ≠ v) (x : γ) :
    (∑ a : γ, μ a * if symBad R (Function.update (fun _ => x) v a) s(u, v) then (1 : ℝ) else 0)
      ≤ if μ x = 0 then (1 : ℝ) else M := by
  split_ifs with hx0
  · calc (∑ a : γ, μ a * if symBad R (Function.update (fun _ => x) v a) s(u, v) then (1 : ℝ) else 0)
        ≤ ∑ a : γ, μ a := by
          apply Finset.sum_le_sum; intro a _
          split_ifs <;> linarith [hμ.1 a]
      _ = 1 := hμ.2
  · have hsum_eq : (∑ a : γ, μ a * if symBad R (Function.update (fun _ => x) v a) s(u, v) then (1 : ℝ) else 0)
        = symFcond μ R u v u x := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · rw [symFcond_eq_fcond_of_lt μ R hlt]
        unfold fcond condProb
        rw [ite_eq_right hx0, condWeight_bad_left μ hμ.2 R (ne_of_lt hlt) x]
        apply Finset.sum_congr rfl; intro a _
        rw [symBad_mk, min_eq_left hlt.le, max_eq_right hlt.le]
        simp only [Function.update_of_ne huv, Function.update_self, ne_of_lt hlt,
          true_and, ne_eq, not_false_eq_true]
        by_cases hmem : (x, a) ∈ R u v <;> simp [hmem]
      · have hsym : symFcond μ R u v u x = fcond μ R v u u x := by
          simp [symFcond, not_lt_of_gt hgt, hgt]
        rw [hsym]
        unfold fcond condProb
        rw [ite_eq_right hx0, condWeight_bad_right μ hμ.2 R (ne_of_lt hgt) x]
        apply Finset.sum_congr rfl; intro a _
        rw [symBad_mk, min_eq_right hgt.le, max_eq_left hgt.le]
        simp only [Function.update_of_ne huv, Function.update_self, ne_of_lt hgt,
          true_and, ne_eq, not_false_eq_true, huv, not_false_eq_true]
        by_cases hmem : (a, x) ∈ R v u <;> simp [hmem]
    rw [hsum_eq]
    exact symFcond_le_M_4 R hM huv hx0

/-- Adding a pendant edge `s(u, v)` at a fresh vertex `v ∉ ⋃ U` multiplies `pSet4`
by at most `M`. -/
lemma pSet4_insert_pendant_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations 4 γ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {u v : Fin 4} (huv : u ≠ v) {U : Finset (Sym2 (Fin 4))}
    (hfresh : ∀ e ∈ U, v ∉ e) :
    pSet4 μ R (insert s(u, v) U) ≤ M * pSet4 μ R U := by
  let rest := {w : Fin 4 // w ≠ v}
  let e : (Fin 4 → γ) ≃ (rest → γ) × γ :=
    { toFun := fun c => (fun w => c w.val, c v)
      invFun := fun p w => if h : w = v then p.2 else p.1 ⟨w, h⟩
      left_inv := fun c => funext fun w => by by_cases h : w = v <;> simp [h]
      right_inv := fun ⟨c', a⟩ => by
        refine Prod.ext (funext fun ⟨w, hw⟩ => by simp [hw]) (by simp) }
  have hwt : ∀ (c' : rest → γ) (a : γ),
      wordWeight μ (e.symm (c', a)) = (∏ w : rest, μ (c' w)) * μ a := by
    intro c' a
    unfold wordWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun w : Fin 4 => μ (e.symm (c', a) w)) (Finset.mem_univ v)]
    rw [show e.symm (c', a) v = a by simp [e], mul_comm]
    congr 1
    refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w1 _ w2 _ h; exact congrArg Subtype.val h
    · intro ⟨w, hw⟩ _; exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩, rfl⟩
    · intro w hw; simp [e, (Finset.mem_erase.mp hw).1]
  have hbad_U : ∀ (c' : rest → γ) (a b : γ),
      BadAll R U (e.symm (c', a)) ↔ BadAll R U (e.symm (c', b)) := fun c' a b =>
    badAll_eq_of_eq_on_4 R fun f hf w hw => by
      have hne : w ≠ v := fun hEq => hfresh f hf (hEq ▸ hw)
      simp [e, hne]
  have hbad_uv : ∀ (c' : rest → γ) (a : γ),
      symBad R (e.symm (c', a)) s(u, v)
        ↔ symBad R (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v) := fun c' a =>
    symBad_eq_of_eq_on_4 R fun w hw => by
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · simp [e, huv]
      · simp [e]
  have hprod_nn : ∀ c' : rest → γ, 0 ≤ ∏ w : rest, μ (c' w) :=
    fun c' => Finset.prod_nonneg fun w _ => hμ.1 (c' w)
  have hlhs : pSet4 μ R (insert s(u, v) U)
      = ∑ c' : rest → γ,
          (∏ w : rest, μ (c' w))
            * (if BadAll R U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0)
            * (∑ a : γ, μ a *
                if symBad R (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v)
                then (1 : ℝ) else 0) := by
    unfold pSet4 eventProb
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [hwt c' a]
    have hiff : BadAll R (insert s(u, v) U) (e.symm (c', a))
        ↔ BadAll R U (e.symm (c', c' ⟨u, huv⟩))
          ∧ symBad R (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v) := by
      unfold BadAll
      rw [Finset.forall_mem_insert, and_comm]
      exact and_congr (hbad_U c' a (c' ⟨u, huv⟩)) (hbad_uv c' a)
    by_cases h1 : BadAll R U (e.symm (c', c' ⟨u, huv⟩)) <;>
    by_cases h2 : symBad R (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v) <;>
      simp [hiff, h1, h2, mul_assoc]
  have hrhs : pSet4 μ R U
      = ∑ c' : rest → γ,
          (∏ w : rest, μ (c' w))
            * (if BadAll R U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0) := by
    unfold pSet4 eventProb
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c' _
    trans (∏ w : rest, μ (c' w))
        * (if BadAll R U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0)
        * (∑ a : γ, μ a)
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [hwt c' a]
      by_cases h1 : BadAll R U (e.symm (c', c' ⟨u, huv⟩))
      · have h2 : BadAll R U (e.symm (c', a)) := (hbad_U c' a (c' ⟨u, huv⟩)).mpr h1
        simp only [h1, h2, ite_true, mul_one]
      · have h2 : ¬ BadAll R U (e.symm (c', a)) := mt (hbad_U c' a (c' ⟨u, huv⟩)).mp h1
        simp only [h1, h2, ite_false, mul_zero, zero_mul]
    · rw [hμ.2, mul_one]
  rw [hlhs, hrhs, Finset.mul_sum]
  apply Finset.sum_le_sum; intro c' _
  by_cases hμu : μ (c' ⟨u, huv⟩) = 0
  · have hp0 : (∏ w : rest, μ (c' w)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨u, huv⟩) hμu
    simp [hp0]
  · have hbound := sum_wordWeight_bad_pendant_le hμ R hM0 hM huv (c' ⟨u, huv⟩)
    rw [ite_eq_right hμu] at hbound
    have hc_nn : 0 ≤ (∏ w : rest, μ (c' w))
        * (if BadAll R U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0) := by
      split_ifs <;> linarith [hprod_nn c']
    calc (∏ w : rest, μ (c' w))
            * (if BadAll R U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0)
            * (∑ a : γ, μ a *
                if symBad R (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v)
                then (1 : ℝ) else 0)
        ≤ (∏ w : rest, μ (c' w))
            * (if BadAll R U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0) * M :=
          mul_le_mul_of_nonneg_left hbound hc_nn
      _ = M * ((∏ w : rest, μ (c' w))
            * (if BadAll R U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0)) := by ring

/-- Exact sharp bound on the 12 triangle-plus-pendant subsets:
`∑_{T ∈ triExtSet4} p(T) ≤ 3 M τ`. -/
theorem sum_triExtSet4_le_three_M_tau {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations 4 γ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    (∑ T ∈ triExtSet4, pSet4 μ R T) ≤ 3 * M * tau μ R := by
  let t0 : Finset (Sym2 (Fin 4)) := {s(1, 2), s(1, 3), s(2, 3)}
  let t1 : Finset (Sym2 (Fin 4)) := {s(0, 2), s(0, 3), s(2, 3)}
  let t2 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 3), s(1, 3)}
  let t3 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(1, 2)}
  have htri_eq : triSet4 = {t3, t2, t1, t0} := triSet4_eq
  have htau : tau μ R = pSet4 μ R t0 + pSet4 μ R t1 + pSet4 μ R t2 + pSet4 μ R t3 := by
    rw [← sum_triSet4_eq_tau μ R, htri_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hExt : triExtSet4 =
      {insert s(1, 0) t0, insert s(2, 0) t0, insert s(3, 0) t0,
       insert s(0, 1) t1, insert s(2, 1) t1, insert s(3, 1) t1,
       insert s(0, 2) t2, insert s(1, 2) t2, insert s(3, 2) t2,
       insert s(0, 3) t3, insert s(1, 3) t3, insert s(2, 3) t3} := by
    unfold triExtSet4; rw [allEdges4_eq]; decide
  have hsum : (∑ T ∈ triExtSet4, pSet4 μ R T)
      = (pSet4 μ R (insert s(1, 0) t0) + pSet4 μ R (insert s(2, 0) t0) + pSet4 μ R (insert s(3, 0) t0))
      + (pSet4 μ R (insert s(0, 1) t1) + pSet4 μ R (insert s(2, 1) t1) + pSet4 μ R (insert s(3, 1) t1))
      + (pSet4 μ R (insert s(0, 2) t2) + pSet4 μ R (insert s(1, 2) t2) + pSet4 μ R (insert s(3, 2) t2))
      + (pSet4 μ R (insert s(0, 3) t3) + pSet4 μ R (insert s(1, 3) t3) + pSet4 μ R (insert s(2, 3) t3)) := by
    rw [hExt]
    repeat (first | rw [Finset.sum_insert (by decide)] | rw [Finset.sum_singleton])
    ring
  have b01 := pSet4_insert_pendant_le hμ R hM0 hM (u := 1) (v := 0) (U := t0) (by decide) (by decide)
  have b02 := pSet4_insert_pendant_le hμ R hM0 hM (u := 2) (v := 0) (U := t0) (by decide) (by decide)
  have b03 := pSet4_insert_pendant_le hμ R hM0 hM (u := 3) (v := 0) (U := t0) (by decide) (by decide)
  have b10 := pSet4_insert_pendant_le hμ R hM0 hM (u := 0) (v := 1) (U := t1) (by decide) (by decide)
  have b12 := pSet4_insert_pendant_le hμ R hM0 hM (u := 2) (v := 1) (U := t1) (by decide) (by decide)
  have b13 := pSet4_insert_pendant_le hμ R hM0 hM (u := 3) (v := 1) (U := t1) (by decide) (by decide)
  have b20 := pSet4_insert_pendant_le hμ R hM0 hM (u := 0) (v := 2) (U := t2) (by decide) (by decide)
  have b21 := pSet4_insert_pendant_le hμ R hM0 hM (u := 1) (v := 2) (U := t2) (by decide) (by decide)
  have b23 := pSet4_insert_pendant_le hμ R hM0 hM (u := 3) (v := 2) (U := t2) (by decide) (by decide)
  have b30 := pSet4_insert_pendant_le hμ R hM0 hM (u := 0) (v := 3) (U := t3) (by decide) (by decide)
  have b31 := pSet4_insert_pendant_le hμ R hM0 hM (u := 1) (v := 3) (U := t3) (by decide) (by decide)
  have b32 := pSet4_insert_pendant_le hμ R hM0 hM (u := 2) (v := 3) (U := t3) (by decide) (by decide)
  rw [hsum, htau, mul_add, mul_add, mul_add]
  linarith only [b01, b02, b03, b10, b12, b13, b20, b21, b23, b30, b31, b32]

/-- **Lemma `lem:forest` (exact threshold `M ≤ 1 / 3`)**:
`d ≤ 1 - S + I_2 - K - (3/4) P - (1 - 3M) τ ≤ 1 - S + I_2 - K - (3/4) P`. -/
theorem lem_forest_k4_sharp {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations 4 γ) {M : ℝ} (hM0 : 0 ≤ M) (hM3 : M ≤ 1 / 3)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    eventProb μ (GoodWord R)
        ≤ 1 - S_k4 μ R + I2_k4 μ R - K_k4 μ R - (3 / 4) * P_k4 μ R - (1 - 3 * M) * tau μ R
      ∧ eventProb μ (GoodWord R)
        ≤ 1 - S_k4 μ R + I2_k4 μ R - K_k4 μ R - (3 / 4) * P_k4 μ R := by
  have h1 : eventProb μ (GoodWord R)
      ≤ 1 - S_k4 μ R + I2_k4 μ R - K_k4 μ R - (3 / 4) * P_k4 μ R - (1 - 3 * M) * tau μ R := by
    rw [inclusion_exclusion]
    let I : ℕ → ℝ := fun j => ∑ T ∈ (allEdges 4).powersetCard j, pSet4 μ R T
    have hsplit : (∑ T ∈ (allEdges 4).powerset, (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T))
        = I 0 - I 1 + I 2 - I 3 + I 4 - I 5 + I 6 := by
      have hmaps : ∀ T ∈ (allEdges 4).powerset, T.card ∈ Finset.range 7 := by
        intro T hT; rw [Finset.mem_range]
        have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [allEdges4_eq] at hle
        have : ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 6 := by decide
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ j ∈ Finset.range 7,
          (∑ T ∈ (allEdges 4).powerset.filter (fun T => T.card = j),
            (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T)) = (-1 : ℝ) ^ j * I j := by
        intro j _
        have hfilt : (allEdges 4).powerset.filter (fun T => T.card = j)
            = (allEdges 4).powersetCard j := by ext T; simp [Finset.mem_powersetCard]
        rw [hfilt, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro T hT
        rw [(Finset.mem_powersetCard.mp hT).2]; rfl
      rw [Finset.sum_congr rfl hfib]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
    rw [hsplit]
    have hI0 : I 0 = 1 := by
      dsimp [I]; simp only [Finset.powersetCard_zero, Finset.sum_singleton]
      unfold pSet4 eventProb BadAll
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
      exact sum_wordWeight_eq_one hμ.2
    have hI1 : I 1 = S_k4 μ R := by dsimp [I]; unfold S_k4; rw [sum_powersetCard_one]
    have hI2 : I 2 = I2_k4 μ R := rfl
    have hI3 : I 3 = tau μ R + K_k4 μ R + P_k4 μ R := by
      dsimp [I]
      rw [powersetCard3_eq_union, Finset.sum_union disj_tristar_path4,
          Finset.sum_union disj_tri_star4, sum_triSet4_eq_tau, sum_starSet4_eq_K]
      rfl
    have hI4 : I 4 ≤ 3 * M * tau μ R + C_k4 μ R := by
      dsimp [I]
      have hsub : cycleSet4 ⊆ (allEdges 4).powersetCard 4 := by rw [allEdges4_eq]; decide
      have hpart : (allEdges 4).powersetCard 4 = triExtSet4 ∪ cycleSet4 := by
        unfold triExtSet4; exact (Finset.sdiff_union_of_subset hsub).symm
      have hdisj_ec : Disjoint triExtSet4 cycleSet4 := by
        unfold triExtSet4; exact Finset.sdiff_disjoint
      rw [hpart, Finset.sum_union hdisj_ec]
      have ht := sum_triExtSet4_le_three_M_tau hμ R hM0 hM
      unfold C_k4; linarith only [ht]
    have hI6_le_I5 : I 6 ≤ I 5 := by
      dsimp [I]
      have h6 : (allEdges 4).powersetCard 6 = {allEdges 4} := by rw [allEdges4_eq]; decide
      rw [h6, Finset.sum_singleton]
      let T5 : Finset (Sym2 (Fin 4)) := (allEdges 4).erase s(0, 1)
      have hT5 : T5 ∈ (allEdges 4).powersetCard 5 := by dsimp [T5]; rw [allEdges4_eq]; decide
      exact (pSet4_mono hμ R (Finset.erase_subset _ _)).trans
        (Finset.single_le_sum (fun T _ => pSet4_nonneg hμ R T) hT5)
    have hC := C_k4_le_quarter_P_k4 hμ R
    linarith only [hI0, hI1, hI2, hI3, hI4, hI6_le_I5, hC]
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have hdrop : 0 ≤ (1 - 3 * M) * tau μ R := mul_nonneg (by linarith) htau0
  exact ⟨h1, by linarith⟩

/-- **Proposition `prop:penalty`** (Appendix A.1, exact `M ≤ 1 / 3` threshold):
equations `(eq:pre-penalty)` and `(eq:k4-penalty)`. -/
theorem prop_penalty [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations 4 γ) {q : ℕ} (hq : 0 < q) {M : ℝ}
    (hhM : (q : ℝ)⁻¹ ≤ M) (hM3 : M ≤ 1 / 3)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (hloop : AuxLoopless (by omega : 0 < 4) R)
    (hTfree : AuxTFree (by omega : 0 < 4) R (q + 1)) :
    let h : ℝ := (q : ℝ)⁻¹
    let t : ℝ := totalDelta μ R h
    let V : ℝ := totalVe μ R h
    (eventProb μ (GoodWord R)
        ≤ Bk 4 q - (1 - 5 * h + (13 / 2 : ℝ) * h ^ 2) * t
          + ((5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M) * V) ∧
    (M ≤ 24 * h →
      eventProb μ (GoodWord R)
        ≤ Bk 4 q - (1 - 1205 * h - (54707 / 2 : ℝ) * h ^ 2) * t) := by
  intro h t V
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hM0 : 0 ≤ M := le_trans hh0.le hhM
  have hfor := (lem_forest_k4_sharp hμ R hM0 hM3 hM).2
  have hS_eq : S_k4 μ R = 6 * h + t := by
    unfold S_k4; dsimp only [t]; unfold totalDelta
    have hpt : ∀ e ∈ allEdges 4, pSet4 μ R {e} = h + edgeDelta μ R h e := by
      intro e he
      have h1 : pSet4 μ R {e} = eventProb μ (fun c => edgeBad R c e) := by
        unfold pSet4 eventProb
        apply Finset.sum_congr rfl; intro w _
        have hiff : BadAll R {e} w ↔ edgeBad R w e := by
          unfold BadAll
          simp only [Finset.mem_singleton, forall_eq]
          exact symBad_iff_edgeBad_4' R w he
        exact if_congr hiff rfl rfl
      rw [h1, eventProb_edgeBad_eq_h_add_edgeDelta R h he]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      card_allEdges]
    norm_num [Nat.choose]
  have hI2 : I2_k4 μ R ≤ 15 * h ^ 2 + 5 * h * t + (5 / 4 : ℝ) * V := by
    have h2 := I2_le_sharp (k := 4) (by omega) hμ R h
    have heq : I2_k4 μ R = ∑ T ∈ (allEdges 4).powersetCard 2,
        pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) := by
      unfold I2_k4
      apply Finset.sum_congr rfl; intro T hT
      exact pSet4_eq_pGraph μ R (Finset.mem_powersetCard.mp hT).1
    rw [heq]
    have hc1 : (Nat.choose (Acoef 4) 2 : ℝ) = 15 := by norm_num [Acoef, Nat.choose]
    have hc2 : (Acoef 4 : ℝ) - 1 = 5 := by norm_num [Acoef]
    have hc3 : (((4 : ℕ) : ℝ) - 2) / 2 + (Nat.choose (4 - 2) 2 : ℝ) / 4 = 5 / 4 := by
      norm_num [Nat.choose]
    rw [hc1, hc2, hc3] at h2
    exact h2
  have hK := K_ge_k4 hμ R hh0.le hhM hM
  have hP := P_ge_k4 hμ R hh0.le hM
  have hBk4 : Bk 4 q = 1 - 6 * h + 15 * h ^ 2 - 13 * h ^ 3 := by
    unfold Bk; exact bk_four_eq h (ne_of_gt hh0)
  have hpre : eventProb μ (GoodWord R)
      ≤ Bk 4 q - (1 - 5 * h + (13 / 2 : ℝ) * h ^ 2) * t
        + ((5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M) * V := by
    dsimp only [t, V] at hfor hS_eq hI2 ⊢
    linarith only [hfor, hS_eq, hI2, hK, hP, hBk4]
  refine ⟨hpre, fun hM24 => ?_⟩
  have hA0 := layerA0_nonneg (by omega : 0 < 4) (by omega : 2 ≤ 4) hq hμ R hloop hTfree hM0 hM rfl
  have hA0_le := layerA0_le_two_mul_layerT (by omega : 0 < 4) (by omega : 2 ≤ 4) hq hμ R hloop hTfree rfl
  have hlayerT := layerT_eq_totalDelta (by omega : 0 < 4) μ R h
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hv := variance_bound_totalVe (k := 4) (by omega : 3 ≤ 4) hq hμ R hloop hTfree hM0 hM
  have hck4 : ck 4 = 40 := by unfold ck; norm_num
  rw [hck4] at hv
  have hV960 : V ≤ 960 * h * t :=
    hv.trans (mul_le_mul_of_nonneg_right (by linarith : 40 * M ≤ 960 * h) ht)
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg (fun e _ => edgeVe_nonneg hμ R h e)
  have hcoefV : (5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M ≤ 5 / 4 + (57 / 2 : ℝ) * h := by
    linarith
  have hpos : 0 ≤ 5 / 4 + (57 / 2 : ℝ) * h := by linarith
  have hV_term : ((5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M) * V
      ≤ (1200 * h + 27360 * h ^ 2) * t := by
    calc ((5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M) * V
        ≤ (5 / 4 + (57 / 2 : ℝ) * h) * V := mul_le_mul_of_nonneg_right hcoefV hV_nonneg
      _ ≤ (5 / 4 + (57 / 2 : ℝ) * h) * (960 * h * t) := mul_le_mul_of_nonneg_left hV960 hpos
      _ = (1200 * h + 27360 * h ^ 2) * t := by ring
  linarith only [hpre, hV_term]

/-! ### Section 2: Exact closure bound for uniform marginals on `[q]^3` -/

private lemma not_isBipartite_of_containsTriangle {H : SimpleGraph (Fin 4)}
    (htri : ContainsTriangle H) : ¬ H.IsBipartite := by
  rintro ⟨⟨col, hcol⟩⟩
  obtain ⟨S, hScard, hsub⟩ := htri
  obtain ⟨a, b, c, hab, hac, hbc, hSeq⟩ := Finset.card_eq_three.mp hScard
  have hadj : ∀ x y : Fin 4, x ∈ S → y ∈ S → x ≠ y → H.Adj x y := fun x y hx hy hne => by
    apply hsub
    rw [← fromEdgeSet_triangleEdgeSet S, SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, hne⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
  have ha : a ∈ S := by rw [hSeq]; simp
  have hb : b ∈ S := by rw [hSeq]; simp
  have hc : c ∈ S := by rw [hSeq]; simp
  have c1 := hcol (hadj a b ha hb hab)
  have c2 := hcol (hadj a c ha hc hac)
  have c3 := hcol (hadj b c hb hc hbc)
  have hfa : col a = 0 ∨ col a = 1 := by generalize col a = x; fin_cases x <;> simp
  have hfb : col b = 0 ∨ col b = 1 := by generalize col b = x; fin_cases x <;> simp
  have hfc : col c = 0 ∨ col c = 1 := by generalize col c = x; fin_cases x <;> simp
  rcases hfa with ha0 | ha1 <;> rcases hfb with hb0 | hb1 <;> rcases hfc with hc0 | hc1 <;>
    simp_all

private lemma isAcyclic_of_mem_starOrPath {T : Finset (Sym2 (Fin 4))}
    (hT : T ∈ starSet4 ∪ pathSet4) :
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsAcyclic := by
  have hsub : T ⊆ allEdges 4 := by
    have : starSet4 ∪ pathSet4 ⊆ (allEdges 4).powersetCard 3 := by
      rw [powersetCard3_eq_union]; intro x hx; simp [hx]
    exact (Finset.mem_powersetCard.mp (this hT)).1
  have hnc : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).edgeSet.ncard = 3 := by
    rw [edgeSet_fromEdgeSet_of_subset_allEdges hsub, Set.ncard_coe_finset]
    exact (Finset.mem_powersetCard.mp (by
      rw [powersetCard3_eq_union]; simp [hT])).2
  intro v c hc
  have hlen3 := hc.three_le_length
  have hne : T ∉ triSet4 := by
    intro ht
    rcases Finset.mem_union.mp hT with hs | hp
    · exact Finset.disjoint_left.mp disj_tri_star4 ht hs
    · exact Finset.disjoint_left.mp disj_tristar_path4 (Finset.mem_union_left _ ht) hp
  have hno_tri : ∀ a b c' : Fin 4, a ≠ b → a ≠ c' → b ≠ c' →
      ¬ (s(a, b) ∈ T ∧ s(a, c') ∈ T ∧ s(b, c') ∈ T) := by
    intro a b c' hab hac hbc ⟨h1, h2, h3⟩
    apply hne
    rw [triSet4_eq]
    have hcard : T.card = 3 := (Finset.mem_powersetCard.mp (by
      rw [powersetCard3_eq_union]; simp [hT])).2
    have hEq : ({s(a, b), s(a, c'), s(b, c')} : Finset (Sym2 (Fin 4))) = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      · rw [hcard]
        fin_cases a <;> fin_cases b <;> fin_cases c' <;> first | contradiction | decide
    rw [← hEq]
    fin_cases a <;> fin_cases b <;> fin_cases c' <;> first | contradiction | decide
  have hlen_le : c.length ≤ 3 := by
    have hsub_e : c.edges.toFinset ⊆ T := by
      intro e he
      have := List.mem_toFinset.mp he
      have := c.edges_subset_edgeSet this
      rw [edgeSet_fromEdgeSet_of_subset_allEdges hsub] at this
      exact this
    have hc_card := Finset.card_le_card hsub_e
    have hnodup : c.edges.Nodup := hc.edges_nodup
    rw [List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_edges] at hc_card
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp (by
      rw [powersetCard3_eq_union]; simp [hT])).2
    omega
  have hlen : c.length = 3 := by omega
  have h01 := c.adj_getVert_succ (i := 0) (by omega)
  have h12 := c.adj_getVert_succ (i := 1) (by omega)
  have h20 : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).Adj (c.getVert 2) (c.getVert 0) := by
    have := c.adj_getVert_succ (i := 2) (by omega)
    have hlast : c.getVert (2 + 1) = c.getVert 0 := by
      rw [show (2 : ℕ) + 1 = c.length by omega, c.getVert_length, c.getVert_zero]
    rw [hlast] at this
    exact this
  have hne01 : c.getVert 0 ≠ c.getVert 1 := h01.ne
  have hne12 : c.getVert 1 ≠ c.getVert 2 := h12.ne
  have hne02 : c.getVert 0 ≠ c.getVert 2 := h20.ne.symm
  rw [SimpleGraph.fromEdgeSet_adj] at h01 h12 h20
  exact hno_tri (c.getVert 0) (c.getVert 1) (c.getVert 2) hne01 hne02 hne12
    ⟨h01.1, by simpa [Sym2.eq_swap] using h20.1, h12.1⟩

private lemma containsTriangle_of_card_ge_five {T : Finset (Sym2 (Fin 4))}
    (hT : T ⊆ allEdges 4) (hcard : 5 ≤ T.card) :
    ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) := by
  have hsub : ∃ U ∈ triSet4, U ⊆ T := by
    have hEcard : (allEdges 4).card = 6 := by rw [allEdges4_eq]; decide
    have hcomp : (allEdges 4 \ T).card ≤ 1 := by
      have := Finset.card_sdiff_add_card_eq_card hT; omega
    by_cases h0 : (allEdges 4 \ T).card = 0
    · have hEq : T = allEdges 4 := by
        apply Finset.Subset.antisymm hT
        intro e he; by_contra hn
        have := Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he, hn⟩⟩; omega
      rw [hEq, allEdges4_eq, triSet4_eq]
      exact ⟨{s(0, 1), s(0, 2), s(1, 2)}, by decide, by decide⟩
    · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp (by omega : (allEdges 4 \ T).card = 1)
      have he : e ∈ allEdges 4 := (Finset.mem_sdiff.mp (by rw [he_eq]; simp)).1
      have hTeq : T = allEdges 4 \ {e} := by
        ext x; constructor
        · intro hx; refine Finset.mem_sdiff.mpr ⟨hT hx, fun hm => ?_⟩
          have : x ∈ allEdges 4 \ T := by rw [he_eq]; exact hm
          exact (Finset.mem_sdiff.mp this).2 hx
        · intro hx; by_contra hn
          have : x ∈ allEdges 4 \ T := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hn⟩
          rw [he_eq] at this; exact (Finset.mem_sdiff.mp hx).2 this
      rw [hTeq, allEdges4_eq, triSet4_eq]
      rw [allEdges4_eq] at he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{s(1, 2), s(1, 3), s(2, 3)}, by decide, by decide⟩
      · exact ⟨{s(1, 2), s(1, 3), s(2, 3)}, by decide, by decide⟩
      · exact ⟨{s(1, 2), s(1, 3), s(2, 3)}, by decide, by decide⟩
      · exact ⟨{s(0, 2), s(0, 3), s(2, 3)}, by decide, by decide⟩
      · exact ⟨{s(0, 2), s(0, 3), s(2, 3)}, by decide, by decide⟩
      · exact ⟨{s(0, 1), s(0, 3), s(1, 3)}, by decide, by decide⟩
  obtain ⟨U, hU, hUT⟩ := hsub
  rw [triSet4, Finset.mem_image] at hU
  obtain ⟨S, hS, rfl⟩ := hU
  refine ⟨S, (Finset.mem_powersetCard.mp hS).2, ?_⟩
  rw [← fromEdgeSet_triangleEdgeSet S]
  intro a b hab; rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
  exact ⟨hUT hab.1, hab.2⟩

private lemma containsTriangle_of_mem_triSet4 {T : Finset (Sym2 (Fin 4))} (hT : T ∈ triSet4) :
    ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) := by
  rw [triSet4, Finset.mem_image] at hT
  obtain ⟨S, hS, rfl⟩ := hT
  refine ⟨S, (Finset.mem_powersetCard.mp hS).2, ?_⟩
  rw [← fromEdgeSet_triangleEdgeSet S]
  exact le_rfl

lemma bipDefectOddSum_k4_eq_zero (μ : γ → ℝ) (R : PairRelations 4 γ) :
    bipDefectOddSum μ R = 0 := by
  unfold bipDefectOddSum
  apply Finset.sum_eq_zero; intro T hT
  have hTsub : T ⊆ allEdges 4 := Finset.mem_powerset.mp hT
  by_cases hcond : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite ∧ Odd T.card
  · rw [ite_eq_left hcond]
    obtain ⟨hB, hOdd⟩ := hcond
    have hle6 : T.card ≤ 6 := by
      have := Finset.card_le_card hTsub; rw [allEdges4_eq] at this
      have h6 : ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 6 := by decide
      omega
    have hcases : T.card = 1 ∨ T.card = 3 ∨ T.card = 5 := by
      rcases hOdd with ⟨m, hm⟩; omega
    rcases hcases with h1 | h3 | h5
    · have hA : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsAcyclic :=
        isAcyclic_of_edgeSet_ncard_le_two (by
          rw [edgeSet_fromEdgeSet_of_subset_allEdges hTsub, Set.ncard_coe_finset, h1]; omega)
      exact pbar_sub_pGraph_eq_zero_of_acyclic R hA
    · have hmem3 : T ∈ (allEdges 4).powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hTsub, h3⟩
      rw [powersetCard3_eq_union, Finset.mem_union] at hmem3
      rcases hmem3 with hts | hp
      · rcases Finset.mem_union.mp hts with htri | hs
        · exact absurd hB (not_isBipartite_of_containsTriangle (containsTriangle_of_mem_triSet4 htri))
        · exact pbar_sub_pGraph_eq_zero_of_acyclic R (isAcyclic_of_mem_starOrPath (Finset.mem_union_left _ hs))
      · exact pbar_sub_pGraph_eq_zero_of_acyclic R (isAcyclic_of_mem_starOrPath (Finset.mem_union_right _ hp))
    · exact absurd hB (not_isBipartite_of_containsTriangle (containsTriangle_of_card_ge_five hTsub (by omega)))
  · rw [ite_eq_right hcond]

lemma nonBipSum_k4_le {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    nonBipSum μ R ≤ -(1 - 3 * M) * tau μ R := by
  unfold nonBipSum
  have hmaps : ∀ T ∈ (allEdges 4).powerset, T.card ∈ Finset.range 7 := by
    intro T hT; rw [Finset.mem_range]
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
    rw [allEdges4_eq] at hle
    have h6 : ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 6 := by decide
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  let F : ℕ → ℝ := fun j =>
    ∑ T ∈ (allEdges 4).powersetCard j,
      if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite
      then pSet4 μ R T else 0
  have hfib : ∀ j ∈ Finset.range 7,
      (∑ T ∈ (allEdges 4).powerset.filter (fun T => T.card = j),
        if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite
        then (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T) else 0)
      = (-1 : ℝ) ^ j * F j := by
    intro j _
    have hfilt : (allEdges 4).powerset.filter (fun T => T.card = j)
        = (allEdges 4).powersetCard j := by ext T; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2]; split_ifs <;> simp [pSet4]
  rw [Finset.sum_congr rfl hfib]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have hbip_of_le2 : ∀ {T : Finset (Sym2 (Fin 4))}, T.card ≤ 2 →
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite := fun {T} hle => by
    by_cases h0 : T.card = 0
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨⟨fun _ => 0, by intro a b h; simp at h⟩⟩
    · by_cases h1 : T.card = 1
      · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
        induction e using Sym2.ind with
        | mk u v =>
          refine ⟨⟨fun x => if x = u then 0 else 1, ?_⟩⟩
          intro a b h; rw [SimpleGraph.fromEdgeSet_adj] at h
          have hsym : s(a, b) = s(u, v) := by simpa using h.1
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h.2, h.2.symm]
      · have h2 : T.card = 2 := by omega
        obtain ⟨e1, e2, _, rfl⟩ := Finset.card_eq_two.mp h2
        induction e1 using Sym2.ind with
        | mk u1 v1 =>
          induction e2 using Sym2.ind with
          | mk u2 v2 =>
            by_cases h1eq : u1 = v1
            · refine ⟨⟨fun x => if x = u2 then 0 else 1, ?_⟩⟩
              intro a b h; rw [SimpleGraph.fromEdgeSet_adj] at h
              have hmem : s(a, b) = s(u1, v1) ∨ s(a, b) = s(u2, v2) := by
                simpa [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] using h.1
              have hne := h.2
              rcases hmem with h1 | h2 <;> rw [Sym2.eq_iff] at * <;>
                rcases (by assumption) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [Fin.ext_iff] <;> omega
            · by_cases h2eq : u2 = v2
              · refine ⟨⟨fun x => if x = u1 then 0 else 1, ?_⟩⟩
                intro a b h; rw [SimpleGraph.fromEdgeSet_adj] at h
                have hmem : s(a, b) = s(u1, v1) ∨ s(a, b) = s(u2, v2) := by
                  simpa [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                    Set.mem_singleton_iff] using h.1
                have hne := h.2
                rcases hmem with h1 | h2 <;> rw [Sym2.eq_iff] at * <;>
                  rcases (by assumption) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [Fin.ext_iff] <;> omega
              · by_cases hu : u2 = u1 ∨ v2 = u1
                · refine ⟨⟨fun x => if x = u1 then 0 else 1, ?_⟩⟩
                  intro a b h; rw [SimpleGraph.fromEdgeSet_adj] at h
                  have hmem : s(a, b) = s(u1, v1) ∨ s(a, b) = s(u2, v2) := by
                    simpa [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                      Set.mem_singleton_iff] using h.1
                  have hne := h.2
                  rcases hmem with h1 | h2 <;> rw [Sym2.eq_iff] at * <;>
                    rcases (by assumption) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases hu with rfl | rfl <;> simp_all [Fin.ext_iff] <;> omega
                · by_cases hv : u2 = v1 ∨ v2 = v1
                  · refine ⟨⟨fun x => if x = v1 then 0 else 1, ?_⟩⟩
                    intro a b h; rw [SimpleGraph.fromEdgeSet_adj] at h
                    have hmem : s(a, b) = s(u1, v1) ∨ s(a, b) = s(u2, v2) := by
                      simpa [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                        Set.mem_singleton_iff] using h.1
                    have hne := h.2
                    rcases hmem with h1 | h2 <;> rw [Sym2.eq_iff] at * <;>
                      rcases (by assumption) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      rcases hv with rfl | rfl <;> simp_all [Fin.ext_iff] <;> omega
                  · push Not at hu hv
                    refine ⟨⟨fun x => if x = u1 ∨ x = u2 then 0 else 1, ?_⟩⟩
                    intro a b h; rw [SimpleGraph.fromEdgeSet_adj] at h
                    have hmem : s(a, b) = s(u1, v1) ∨ s(a, b) = s(u2, v2) := by
                      simpa [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                        Set.mem_singleton_iff] using h.1
                    have hne := h.2
                    rcases hmem with h1 | h2 <;> rw [Sym2.eq_iff] at * <;>
                      rcases (by assumption) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [Fin.ext_iff] <;> omega
  have isBip_of_col : ∀ {T : Finset (Sym2 (Fin 4))} (f : Fin 4 → Fin 2),
      (∀ a b : Fin 4, s(a, b) ∈ T → a ≠ b → f a ≠ f b) →
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite := fun {T} f hf =>
    ⟨⟨f, fun h => by rw [SimpleGraph.fromEdgeSet_adj] at h; exact hf _ _ h.1 h.2⟩⟩
  have hbip_starOrPath : ∀ {T : Finset (Sym2 (Fin 4))}, T ∈ starSet4 ∪ pathSet4 →
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite := fun {T} hT => by
    rw [starSet4_eq, pathSet4_eq] at hT
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, path1_4, path2_4, path3_4] at hT
    rcases hT with (rfl | rfl | rfl | rfl) | (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl))
    · exact isBip_of_col ![0, 1, 1, 1] (by decide)
    · exact isBip_of_col ![1, 0, 1, 1] (by decide)
    · exact isBip_of_col ![1, 1, 0, 1] (by decide)
    · exact isBip_of_col ![1, 1, 1, 0] (by decide)
    · exact isBip_of_col ![0, 1, 0, 1] (by decide)
    · exact isBip_of_col ![0, 1, 0, 1] (by decide)
    · exact isBip_of_col ![0, 1, 0, 1] (by decide)
    · exact isBip_of_col ![0, 1, 0, 1] (by decide)
    · exact isBip_of_col ![0, 1, 1, 0] (by decide)
    · exact isBip_of_col ![0, 1, 1, 0] (by decide)
    · exact isBip_of_col ![0, 1, 1, 0] (by decide)
    · exact isBip_of_col ![0, 1, 1, 0] (by decide)
    · exact isBip_of_col ![0, 0, 1, 1] (by decide)
    · exact isBip_of_col ![0, 0, 1, 1] (by decide)
    · exact isBip_of_col ![0, 0, 1, 1] (by decide)
    · exact isBip_of_col ![0, 0, 1, 1] (by decide)
  have hF_le2 : ∀ j ≤ 2, F j = 0 := fun j hj => by
    dsimp [F]; apply Finset.sum_eq_zero; intro T hT
    rw [ite_eq_right (not_not.mpr (hbip_of_le2 (by rw [(Finset.mem_powersetCard.mp hT).2]; exact hj)))]
  have hF3 : F 3 = tau μ R := by
    dsimp [F]
    rw [powersetCard3_eq_union, Finset.sum_union disj_tristar_path4, Finset.sum_union disj_tri_star4]
    have h1 : (∑ T ∈ triSet4, if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite
        then pSet4 μ R T else 0) = tau μ R := by
      rw [← sum_triSet4_eq_tau μ R]; apply Finset.sum_congr rfl; intro T hT
      rw [ite_eq_left (not_isBipartite_of_containsTriangle (containsTriangle_of_mem_triSet4 hT))]
    have h2 : (∑ T ∈ starSet4, if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite
        then pSet4 μ R T else 0) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      rw [ite_eq_right (not_not.mpr (hbip_starOrPath (Finset.mem_union_left _ hT)))]
    have h3 : (∑ T ∈ pathSet4, if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite
        then pSet4 μ R T else 0) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      rw [ite_eq_right (not_not.mpr (hbip_starOrPath (Finset.mem_union_right _ hT)))]
    rw [h1, h2, h3]; ring
  have hF4 : F 4 ≤ 3 * M * tau μ R := by
    dsimp [F]
    have hsub : cycleSet4 ⊆ (allEdges 4).powersetCard 4 := by rw [allEdges4_eq]; decide
    have hpart : (allEdges 4).powersetCard 4 = triExtSet4 ∪ cycleSet4 := by
      unfold triExtSet4; exact (Finset.sdiff_union_of_subset hsub).symm
    have hdisj_ec : Disjoint triExtSet4 cycleSet4 := by
      unfold triExtSet4; exact Finset.sdiff_disjoint
    rw [hpart, Finset.sum_union hdisj_ec]
    have h1 : (∑ T ∈ triExtSet4, if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite
        then pSet4 μ R T else 0) = ∑ T ∈ triExtSet4, pSet4 μ R T := by
      apply Finset.sum_congr rfl; intro T hT
      rw [ite_eq_left (not_isBipartite_of_containsTriangle (triExtSet4_contains_triangle_and_rank3 hT).1)]
    have h2 : (∑ T ∈ cycleSet4, if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite
        then pSet4 μ R T else 0) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      have hbip : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).IsBipartite := by
        simp only [cycleSet4, Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl
        · exact isBip_of_col ![0, 1, 0, 1] (by decide)
        · exact isBip_of_col ![0, 1, 1, 0] (by decide)
        · exact isBip_of_col ![0, 0, 1, 1] (by decide)
      rw [ite_eq_right (not_not.mpr hbip)]
    rw [h1, h2, add_zero]
    exact sum_triExtSet4_le_three_M_tau hμ R hM0 hM
  have hF6_le_F5 : F 6 ≤ F 5 := by
    have h5 : F 5 = ∑ T ∈ (allEdges 4).powersetCard 5, pSet4 μ R T := by
      dsimp [F]; apply Finset.sum_congr rfl; intro T hT
      have htri := containsTriangle_of_card_ge_five (Finset.mem_powersetCard.mp hT).1
        (by rw [(Finset.mem_powersetCard.mp hT).2])
      rw [ite_eq_left (not_isBipartite_of_containsTriangle htri)]
    have h6 : F 6 = pSet4 μ R (allEdges 4) := by
      dsimp [F]
      have h6s : (allEdges 4).powersetCard 6 = {allEdges 4} := by rw [allEdges4_eq]; decide
      rw [h6s, Finset.sum_singleton]
      have hEcard : (allEdges 4).card = 6 := by rw [allEdges4_eq]; decide
      rw [ite_eq_left (not_isBipartite_of_containsTriangle (containsTriangle_of_card_ge_five le_rfl (by omega)))]
    rw [h5, h6]
    let T5 : Finset (Sym2 (Fin 4)) := (allEdges 4).erase s(0, 1)
    have hT5 : T5 ∈ (allEdges 4).powersetCard 5 := by dsimp [T5]; rw [allEdges4_eq]; decide
    exact (pSet4_mono hμ R (Finset.erase_subset _ _)).trans
      (Finset.single_le_sum (fun T _ => pSet4_nonneg hμ R T) hT5)
  rw [hF_le2 0 (by omega), hF_le2 1 (by omega), hF_le2 2 (by omega), hF3]
  norm_num; linarith only [hF4, hF6_le_F5]

/-- Sharp closure inequality for uniform one-dimensional marginals on `[q]^3`:
`Φ_q(μ) ≤ B_4(q) - (1 - 3/q) τ - ω`. -/
theorem closure_k4_uniform {q : ℕ} (hq : 1 ≤ q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) :
    eventProb μ (GoodWord (R_id 3 q))
      ≤ Bk 4 q - (1 - 3 * (q : ℝ)⁻¹) * tau μ (R_id 3 q) - omega μ (R_id 3 q) := by
  have : Nonempty (Fin 3 → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdec := closure_decomposition μ (R_id 3 q)
  have hff : forestFunctional μ (R_id 3 q) = Bk 4 q := by
    rw [show Bk 4 q = bk 4 (q : ℝ)⁻¹ from rfl]
    exact forestFunctional_eq_bk_of_fcond_eq (by omega : 4 ≤ 4) hμ.1 (inv_pos.mpr hqR)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hq))
      (fun i j v hij hv a ha => fcond_R_id_of_uniform (by omega) hμ hij hv ha)
  have hnb := nonBipSum_k4_le hμ.1 (R_id 3 q) (inv_nonneg.mpr hqR.le)
    (fun i j v hij hv a ha => (fcond_R_id_of_uniform (by omega) hμ hij hv ha).le)
  have hbd_eq := bipDefectSum_eq_even_sub_odd μ (R_id 3 q)
  have hodd0 := bipDefectOddSum_k4_eq_zero μ (R_id 3 q)
  have hfour := omega_le_bipDefectEvenSum hμ.1 (R_id 3 q)
  linarith only [hdec, hff, hnb, hbd_eq, hodd0, hfour]

/-! ### Section 3: Universal odd lower bound `ω + 3 h τ ≥ 3 h^4` -/

/-- For odd `q ≥ 5` and uniform one-dimensional marginals on `[q]^3`,
`3 q^{-4} ≤ ω + 3 q^{-1} τ`. -/
theorem omega_add_three_tau_k4_ge {q : ℕ} (hodd : Odd q) (hq5 : 5 ≤ q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) :
    3 * (q : ℝ)⁻¹ ^ 4 ≤ omega μ (R_id 3 q) + 3 * (q : ℝ)⁻¹ * tau μ (R_id 3 q) := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hP4 : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {Finset.univ} := by
    ext I; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Finset.eq_univ_of_card I (by simpa using h), fun h => by simp [h]⟩
  have hL := sum_windowL_eq_omega (m := 3) hqpos hμ
  have hT := sum_windowT_eq_tau (m := 3) (by omega) hμ.1
  rw [hP4, Finset.sum_singleton] at hL hT
  have hcardU : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  rw [dite_eq_left hcardU] at hL hT
  have hF3 := universal_windowFunctional_ge_three hodd hq5
    (windowCouplings μ Finset.univ hcardU) (windowCouplings_isCoupling hqpos hμ Finset.univ hcardU)
  unfold windowFunctional at hF3
  have hsum_ge : 3 ≤ (q : ℝ) ^ 4 * omega μ (R_id 3 q) + 3 * (q : ℝ) ^ 3 * tau μ (R_id 3 q) := by
    have hT' : windowT (windowCouplings μ Finset.univ hcardU)
        = (q : ℝ) ^ 3 * tau μ (R_id 3 q) := by simpa using hT
    linarith only [hF3, hL, hT']
  have hdiv := div_le_div_of_nonneg_right hsum_ge (pow_nonneg hqR.le 4)
  have hlhs : 3 / (q : ℝ) ^ 4 = 3 * (q : ℝ)⁻¹ ^ 4 := by rw [div_eq_mul_inv, inv_pow]
  have hrhs : ((q : ℝ) ^ 4 * omega μ (R_id 3 q) + 3 * (q : ℝ) ^ 3 * tau μ (R_id 3 q)) / (q : ℝ) ^ 4
      = omega μ (R_id 3 q) + 3 * (q : ℝ)⁻¹ * tau μ (R_id 3 q) := by
    field_simp [hqR.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv

end SharpForestK4

/-! ### Section 4: `Remark rem:fourperm` and explicit extremal laws -/

section FourPerm

/-- The rows `(a, p(a), a)` of `Remark rem:fourperm`. -/
def fourPermRow {q : ℕ} (p : Equiv.Perm (Fin q)) (a : Fin q) : Fin 3 → Fin q :=
  ![a, p a, a]

lemma fourPermRow_injective {q : ℕ} (p : Equiv.Perm (Fin q)) :
    Function.Injective (fourPermRow p) := by
  intro a b h; have := congrFun h 0; simpa [fourPermRow] using this

/-- Uniform probability measure on the `q` rows `(a, p(a), a)`. -/
noncomputable def fourPermLaw {q : ℕ} (p : Equiv.Perm (Fin q)) : (Fin 3 → Fin q) → ℝ :=
  fun r => if r ∈ Finset.univ.image (fourPermRow p) then (q : ℝ)⁻¹ else 0

lemma fourPermLaw_isUniformLabelLaw {q : ℕ} (hq : 0 < q) (p : Equiv.Perm (Fin q)) :
    IsUniformLabelLaw q (fourPermLaw p) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨⟨fun r => by unfold fourPermLaw; split_ifs <;> positivity, ?_⟩, ?_⟩
  · unfold fourPermLaw
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, Finset.card_image_of_injective _ (fourPermRow_injective p),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hqR]
  · intro s b
    unfold labelMarginal fourPermLaw
    have hsum : (∑ r : Fin 3 → Fin q,
        if r s = b then if r ∈ Finset.univ.image (fourPermRow p) then (q : ℝ)⁻¹ else 0 else 0)
        = ∑ a : Fin q, if fourPermRow p a s = b then (q : ℝ)⁻¹ else 0 := by
      have h1 : (∑ r : Fin 3 → Fin q,
          if r s = b then if r ∈ Finset.univ.image (fourPermRow p) then (q : ℝ)⁻¹ else 0 else 0)
          = ∑ r ∈ Finset.univ.image (fourPermRow p), if r s = b then (q : ℝ)⁻¹ else 0 := by
        rw [← Finset.sum_filter]
        symm
        calc (∑ r ∈ Finset.univ.image (fourPermRow p), if r s = b then (q : ℝ)⁻¹ else 0)
            = ∑ r ∈ (Finset.univ.filter (fun r : Fin 3 → Fin q => r s = b)).filter
                (fun r => r ∈ Finset.univ.image (fourPermRow p)), (q : ℝ)⁻¹ := by
              rw [← Finset.sum_filter]; apply Finset.sum_congr ?_ (fun _ _ => rfl)
              ext r; simp [and_comm]
          _ = ∑ r ∈ Finset.univ.filter (fun r : Fin 3 → Fin q => r s = b),
                if r ∈ Finset.univ.image (fourPermRow p) then (q : ℝ)⁻¹ else 0 := by
              rw [Finset.sum_filter]
      rw [h1, Finset.sum_image (fun a _ b _ h => fourPermRow_injective p h)]
    rw [hsum, one_div]
    fin_cases s
    · trans ∑ a : Fin q, if a = b then (q : ℝ)⁻¹ else 0
      · apply Finset.sum_congr rfl; intro a _
        by_cases h : a = b <;> simp [fourPermRow, h]
      · simp
    · trans ∑ a : Fin q, if a = p.symm b then (q : ℝ)⁻¹ else 0
      · apply Finset.sum_congr rfl; intro a _
        by_cases h : p a = b
        · simp [fourPermRow, h, p.symm_apply_eq.mpr h.symm]
        · have hne : a ≠ p.symm b := fun hEq => h (by rw [hEq, p.apply_symm_apply])
          simp [fourPermRow, h, hne]
      · simp
    · trans ∑ a : Fin q, if a = b then (q : ℝ)⁻¹ else 0
      · apply Finset.sum_congr rfl; intro a _
        by_cases h : a = b <;> simp [fourPermRow, h]
      · simp

private lemma badEdge_fourPermRow_iff {q : ℕ} (p : Equiv.Perm (Fin q))
    (w : Fin 4 → Fin q) {i j : Fin 4} (hij : i < j) :
    symBad (R_id 3 q) (fun k => fourPermRow p (w k)) s(i, j)
      ↔ (if i = 0 ∧ j = 1 then w 1 = w 0
        else if i = 0 ∧ j = 2 then w 2 = p (w 0)
        else if i = 0 ∧ j = 3 then w 3 = w 0
        else if i = 1 ∧ j = 2 then w 2 = w 1
        else if i = 1 ∧ j = 3 then p (w 3) = w 1
        else w 3 = w 2) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (rw [symBad_mk, min_eq_left hij.le, max_eq_right hij.le, R_id,
           mem_rowGaugePairRelations_iff _ _ _ hij]
       simp [fourPermRow, p.injective.eq_iff])

private lemma wordWeight_fourPermLaw_prod {q : ℕ} (p : Equiv.Perm (Fin q))
    (c : Fin 4 → Fin 3 → Fin q) :
    wordWeight (fourPermLaw p) c
      = if ∀ i : Fin 4, c i ∈ Finset.univ.image (fourPermRow p)
        then ((q : ℝ)⁻¹) ^ 4 else 0 := by
  unfold wordWeight fourPermLaw
  by_cases h : ∀ i : Fin 4, c i ∈ Finset.univ.image (fourPermRow p)
  · rw [ite_eq_left h]
    simp [h, Finset.prod_const]
  · rw [ite_eq_right h]
    push Not at h; obtain ⟨i0, hi0⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)

private lemma pSet4_fourPermLaw_eq_card {q : ℕ} (p : Equiv.Perm (Fin q))
    (T : Finset (Sym2 (Fin 4))) :
    pSet4 (fourPermLaw p) (R_id 3 q) T
      = ((Finset.univ.filter (fun w : Fin 4 → Fin q =>
          BadAll (R_id 3 q) T (fun i => fourPermRow p (w i)))).card : ℝ) / (q : ℝ) ^ 4 := by
  unfold pSet4 eventProb
  let S : Finset (Fin 4 → Fin 3 → Fin q) :=
    Finset.univ.filter (fun c => ∀ i : Fin 4, c i ∈ Finset.univ.image (fourPermRow p))
  have hrew : (∑ c : Fin 4 → Fin 3 → Fin q,
      if BadAll (R_id 3 q) T c then wordWeight (fourPermLaw p) c else 0)
      = ∑ c ∈ S, if BadAll (R_id 3 q) T c then ((q : ℝ)⁻¹) ^ 4 else 0 := by
    rw [Finset.sum_congr rfl (fun c _ => by
      rw [wordWeight_fourPermLaw_prod])]
    rw [← Finset.sum_filter]
    symm
    calc ∑ c ∈ S, (if BadAll (R_id 3 q) T c then ((q : ℝ)⁻¹) ^ 4 else 0)
        = ∑ c ∈ S.filter (BadAll (R_id 3 q) T), ((q : ℝ)⁻¹) ^ 4 := by rw [← Finset.sum_filter]
      _ = ∑ c ∈ (Finset.univ.filter (BadAll (R_id 3 q) T)).filter
            (fun c => ∀ i, c i ∈ Finset.univ.image (fourPermRow p)), ((q : ℝ)⁻¹) ^ 4 := by
          congr 1; ext c; simp [S, and_comm]
      _ = ∑ c ∈ Finset.univ.filter (BadAll (R_id 3 q) T),
            if ∀ i, c i ∈ Finset.univ.image (fourPermRow p) then ((q : ℝ)⁻¹) ^ 4 else 0 := by
          rw [Finset.sum_filter]
  rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
  have hcard_eq : (Finset.univ.filter (fun w : Fin 4 → Fin q =>
        BadAll (R_id 3 q) T (fun i => fourPermRow p (w i)))).card = (S.filter (BadAll (R_id 3 q) T)).card := by
    refine Finset.card_bij (fun w _ i => fourPermRow p (w i)) ?_ ?_ ?_
    · intro w hw
      have hb := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i => Finset.mem_image.mpr ⟨w i, Finset.mem_univ _, rfl⟩⟩, hb⟩
    · intro w1 _ w2 _ h; funext i; exact fourPermRow_injective p (congrFun h i)
    · intro c hc
      have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
      have hb := (Finset.mem_filter.mp hc).2
      have hex : ∀ i : Fin 4, ∃ a : Fin q, fourPermRow p a = c i := fun i => by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hmem i); exact ⟨a, ha⟩
      choose w hw using hex
      have hceq : (fun i => fourPermRow p (w i)) = c := funext hw
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hceq.symm ▸ hb⟩, hceq⟩
  rw [hcard_eq]

private lemma card_fin4_eq_pow (P : (Fin 4 → Fin q) → Prop) (f : Fin q → Fin 4 → Fin q)
    (hinj : Function.Injective f) (hiff : ∀ w, P w ↔ ∃ a, f a = w) :
    (Finset.univ.filter P).card = q := by
  have : (Finset.univ.filter P) = Finset.univ.image f := by
    ext w; simp [hiff]
  rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma badAll_fourPerm_iff {q : ℕ} (p : Equiv.Perm (Fin q))
    {T : Finset (Sym2 (Fin 4))} (hT : T ⊆ allEdges 4) (w : Fin 4 → Fin q) :
    BadAll (R_id 3 q) T (fun i => fourPermRow p (w i))
      ↔ (s(0, 1) ∈ T → w 1 = w 0)
        ∧ (s(0, 2) ∈ T → w 2 = p (w 0))
        ∧ (s(0, 3) ∈ T → w 3 = w 0)
        ∧ (s(1, 2) ∈ T → w 2 = w 1)
        ∧ (s(1, 3) ∈ T → p (w 3) = w 1)
        ∧ (s(2, 3) ∈ T → w 3 = w 2) := by
  unfold BadAll
  constructor
  · intro h
    refine ⟨fun h01 => by simpa using (badEdge_fourPermRow_iff p w (by decide : (0 : Fin 4) < 1)).mp (h _ h01),
            fun h02 => by simpa using (badEdge_fourPermRow_iff p w (by decide : (0 : Fin 4) < 2)).mp (h _ h02),
            fun h03 => by simpa using (badEdge_fourPermRow_iff p w (by decide : (0 : Fin 4) < 3)).mp (h _ h03),
            fun h12 => by simpa using (badEdge_fourPermRow_iff p w (by decide : (1 : Fin 4) < 2)).mp (h _ h12),
            fun h13 => by simpa using (badEdge_fourPermRow_iff p w (by decide : (1 : Fin 4) < 3)).mp (h _ h13),
            fun h23 => by simpa using (badEdge_fourPermRow_iff p w (by decide : (2 : Fin 4) < 3)).mp (h _ h23)⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩ e he
    have hall := hT he
    rw [allEdges4_eq] at hall
    simp only [Finset.mem_insert, Finset.mem_singleton] at hall
    rcases hall with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (badEdge_fourPermRow_iff p w (by decide : (0 : Fin 4) < 1)).mpr (by simpa using h01 he)
    · exact (badEdge_fourPermRow_iff p w (by decide : (0 : Fin 4) < 2)).mpr (by simpa using h02 he)
    · exact (badEdge_fourPermRow_iff p w (by decide : (0 : Fin 4) < 3)).mpr (by simpa using h03 he)
    · exact (badEdge_fourPermRow_iff p w (by decide : (1 : Fin 4) < 2)).mpr (by simpa using h12 he)
    · exact (badEdge_fourPermRow_iff p w (by decide : (1 : Fin 4) < 3)).mpr (by simpa using h13 he)
    · exact (badEdge_fourPermRow_iff p w (by decide : (2 : Fin 4) < 3)).mpr (by simpa using h23 he)

/-- Equality version of `pSet4_insert_pendant_le` for uniform one-dimensional marginals
on `[q]^3`. -/
lemma pSet4_insert_pendant_eq_uniform {q : ℕ} (hq : 0 < q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ)
    {u v : Fin 4} (huv : u ≠ v) {U : Finset (Sym2 (Fin 4))}
    (hfresh : ∀ e ∈ U, v ∉ e) :
    pSet4 μ (R_id 3 q) (insert s(u, v) U) = (q : ℝ)⁻¹ * pSet4 μ (R_id 3 q) U := by
  let rest := {w : Fin 4 // w ≠ v}
  let e : (Fin 4 → Fin 3 → Fin q) ≃ (rest → Fin 3 → Fin q) × (Fin 3 → Fin q) :=
    { toFun := fun c => (fun w => c w.val, c v)
      invFun := fun p w => if h : w = v then p.2 else p.1 ⟨w, h⟩
      left_inv := fun c => funext fun w => by by_cases h : w = v <;> simp [h]
      right_inv := fun ⟨c', a⟩ => by
        refine Prod.ext (funext fun ⟨w, hw⟩ => by simp [hw]) (by simp) }
  have hwt : ∀ (c' : rest → Fin 3 → Fin q) (a : Fin 3 → Fin q),
      wordWeight μ (e.symm (c', a)) = (∏ w : rest, μ (c' w)) * μ a := by
    intro c' a
    unfold wordWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun w : Fin 4 => μ (e.symm (c', a) w)) (Finset.mem_univ v)]
    rw [show e.symm (c', a) v = a by simp [e], mul_comm]
    congr 1
    refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w1 _ w2 _ h; exact congrArg Subtype.val h
    · intro ⟨w, hw⟩ _; exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩, rfl⟩
    · intro w hw; simp [e, (Finset.mem_erase.mp hw).1]
  have hbad_U : ∀ (c' : rest → Fin 3 → Fin q) (a b : Fin 3 → Fin q),
      BadAll (R_id 3 q) U (e.symm (c', a)) ↔ BadAll (R_id 3 q) U (e.symm (c', b)) := fun c' a b =>
    badAll_eq_of_eq_on_4 (R_id 3 q) fun f hf w hw => by
      have hne : w ≠ v := fun hEq => hfresh f hf (hEq ▸ hw)
      simp [e, hne]
  have hbad_uv : ∀ (c' : rest → Fin 3 → Fin q) (a : Fin 3 → Fin q),
      symBad (R_id 3 q) (e.symm (c', a)) s(u, v)
        ↔ symBad (R_id 3 q) (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v) := fun c' a =>
    symBad_eq_of_eq_on_4 (R_id 3 q) fun w hw => by
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · simp [e, huv]
      · simp [e]
  have hsum_eq : ∀ x : Fin 3 → Fin q, μ x ≠ 0 →
      (∑ a : Fin 3 → Fin q, μ a *
          if symBad (R_id 3 q) (Function.update (fun _ => x) v a) s(u, v) then (1 : ℝ) else 0)
        = (q : ℝ)⁻¹ := by
    intro x hx0
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [← fcond_R_id_of_uniform hq hμ hlt (Or.inl rfl) hx0]
      unfold fcond condProb
      rw [ite_eq_right hx0, condWeight_bad_left μ hμ.1.2 (R_id 3 q) (ne_of_lt hlt) x]
      apply Finset.sum_congr rfl; intro a _
      rw [symBad_mk, min_eq_left hlt.le, max_eq_right hlt.le]
      simp only [Function.update_of_ne huv, Function.update_self, ne_of_lt hlt, true_and, ne_eq]
      by_cases hmem : (x, a) ∈ R_id 3 q u v <;> simp [hmem]
    · rw [← fcond_R_id_of_uniform hq hμ hgt (Or.inr rfl) hx0]
      unfold fcond condProb
      rw [ite_eq_right hx0, condWeight_bad_right μ hμ.1.2 (R_id 3 q) (ne_of_lt hgt) x]
      apply Finset.sum_congr rfl; intro a _
      rw [symBad_mk, min_eq_right hgt.le, max_eq_left hgt.le]
      simp only [Function.update_of_ne huv, Function.update_self, ne_of_lt hgt,
        true_and, ne_eq, huv]
      by_cases hmem : (a, x) ∈ R_id 3 q v u <;> simp [hmem]
  have hlhs : pSet4 μ (R_id 3 q) (insert s(u, v) U)
      = ∑ c' : rest → Fin 3 → Fin q,
          (∏ w : rest, μ (c' w))
            * (if BadAll (R_id 3 q) U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0)
            * (∑ a : Fin 3 → Fin q, μ a *
                if symBad (R_id 3 q) (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v)
                then (1 : ℝ) else 0) := by
    unfold pSet4 eventProb
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [hwt c' a]
    have hiff : BadAll (R_id 3 q) (insert s(u, v) U) (e.symm (c', a))
        ↔ BadAll (R_id 3 q) U (e.symm (c', c' ⟨u, huv⟩))
          ∧ symBad (R_id 3 q) (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v) := by
      unfold BadAll; rw [Finset.forall_mem_insert, and_comm]
      exact and_congr (hbad_U c' a (c' ⟨u, huv⟩)) (hbad_uv c' a)
    by_cases h1 : BadAll (R_id 3 q) U (e.symm (c', c' ⟨u, huv⟩)) <;>
    by_cases h2 : symBad (R_id 3 q) (Function.update (fun _ => c' ⟨u, huv⟩) v a) s(u, v) <;>
      simp [hiff, h1, h2, mul_assoc]
  have hrhs : pSet4 μ (R_id 3 q) U
      = ∑ c' : rest → Fin 3 → Fin q,
          (∏ w : rest, μ (c' w))
            * (if BadAll (R_id 3 q) U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0) := by
    unfold pSet4 eventProb
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c' _
    trans (∏ w : rest, μ (c' w))
        * (if BadAll (R_id 3 q) U (e.symm (c', c' ⟨u, huv⟩)) then (1 : ℝ) else 0)
        * (∑ a : Fin 3 → Fin q, μ a)
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [hwt c' a]
      by_cases h1 : BadAll (R_id 3 q) U (e.symm (c', c' ⟨u, huv⟩))
      · have h2 : BadAll (R_id 3 q) U (e.symm (c', a)) := (hbad_U c' a (c' ⟨u, huv⟩)).mpr h1
        simp only [h1, h2, ite_true, mul_one]
      · have h2 : ¬ BadAll (R_id 3 q) U (e.symm (c', a)) := mt (hbad_U c' a (c' ⟨u, huv⟩)).mp h1
        simp only [h1, h2, ite_false, mul_zero, zero_mul]
    · rw [hμ.1.2, mul_one]
  rw [hlhs, hrhs, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c' _
  by_cases hμu : μ (c' ⟨u, huv⟩) = 0
  · have hp0 : (∏ w : rest, μ (c' w)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨u, huv⟩) hμu
    simp [hp0]
  · rw [hsum_eq (c' ⟨u, huv⟩) hμu]; ring

lemma pSet4_empty_eq_one {q : ℕ} {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsProbability μ) :
    pSet4 μ (R_id 3 q) ∅ = 1 := by
  unfold pSet4 eventProb BadAll
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
  exact sum_wordWeight_eq_one hμ.2

lemma pSet4_singleton_uniform {q : ℕ} (hq : 0 < q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ)
    {u v : Fin 4} (huv : u ≠ v) :
    pSet4 μ (R_id 3 q) {s(u, v)} = (q : ℝ)⁻¹ := by
  rw [show ({s(u, v)} : Finset (Sym2 (Fin 4))) = insert s(u, v) ∅ by simp,
      pSet4_insert_pendant_eq_uniform hq hμ huv (by simp), pSet4_empty_eq_one hμ.1, mul_one]

lemma pSet4_pair_uniform {q : ℕ} (hq : 0 < q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ)
    {T : Finset (Sym2 (Fin 4))} (hT : T ∈ (allEdges 4).powersetCard 2) :
    pSet4 μ (R_id 3 q) T = (q : ℝ)⁻¹ ^ 2 := by
  have h15 : (allEdges 4).powersetCard 2 =
      {{s(0, 1), s(0, 2)}, {s(0, 1), s(0, 3)}, {s(0, 1), s(1, 2)}, {s(0, 1), s(1, 3)}, {s(0, 1), s(2, 3)},
       {s(0, 2), s(0, 3)}, {s(0, 2), s(1, 2)}, {s(0, 2), s(1, 3)}, {s(0, 2), s(2, 3)},
       {s(0, 3), s(1, 2)}, {s(0, 3), s(1, 3)}, {s(0, 3), s(2, 3)},
       {s(1, 2), s(1, 3)}, {s(1, 2), s(2, 3)},
       {s(1, 3), s(2, 3)}} := by rw [allEdges4_eq]; decide
  rw [h15] at hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  have hpair : ∀ (a b c d : Fin 4), a ≠ b → c ≠ d → d ≠ a → d ≠ b →
      pSet4 μ (R_id 3 q) {s(a, b), s(c, d)} = (q : ℝ)⁻¹ ^ 2 := fun a b c d hab hcd hda hdb => by
    rw [Finset.pair_comm,
        pSet4_insert_pendant_eq_uniform hq hμ hcd (by
          intro e he; simp only [Finset.mem_singleton] at he; subst he
          simp [Sym2.mem_iff, hda, hdb]),
        pSet4_singleton_uniform hq hμ hab, sq]
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpair 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 0 1 0 3 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 0 1 1 3 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 0 2 0 3 (by decide) (by decide) (by decide) (by decide)
  · rw [Finset.pair_comm, show s((0 : Fin 4), 2) = s(2, 0) from Sym2.eq_swap]; exact hpair 1 2 2 0 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
  · rw [Finset.pair_comm, show s((0 : Fin 4), 3) = s(3, 0) from Sym2.eq_swap]; exact hpair 1 3 3 0 (by decide) (by decide) (by decide) (by decide)
  · rw [show s((2 : Fin 4), 3) = s(3, 2) from Sym2.eq_swap]; exact hpair 0 3 3 2 (by decide) (by decide) (by decide) (by decide)
  · rw [show s((1 : Fin 4), 2) = s(2, 1) from Sym2.eq_swap]; exact hpair 2 1 1 3 (by decide) (by decide) (by decide) (by decide)
  · exact hpair 1 2 2 3 (by decide) (by decide) (by decide) (by decide)
  · rw [Finset.pair_comm, show s((1 : Fin 4), 3) = s(3, 1) from Sym2.eq_swap]; exact hpair 2 3 3 1 (by decide) (by decide) (by decide) (by decide)

lemma pSet4_star_uniform {q : ℕ} (hq : 0 < q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) (v : Fin 4) :
    pSet4 μ (R_id 3 q) (star4 v) = (q : ℝ)⁻¹ ^ 3 := by
  have hst : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      pSet4 μ (R_id 3 q) {s(a, b), s(a, c), s(a, d)} = (q : ℝ)⁻¹ ^ 3 :=
    fun a b c d hab hac had hbc hbd hcd => by
      have h1 : pSet4 μ (R_id 3 q) {s(a, b), s(a, c), s(a, d)}
          = (q : ℝ)⁻¹ * pSet4 μ (R_id 3 q) {s(a, b), s(a, c)} := by
        rw [show ({s(a, b), s(a, c), s(a, d)} : Finset (Sym2 (Fin 4)))
            = insert s(a, d) {s(a, b), s(a, c)} by ext x; simp; tauto]
        exact pSet4_insert_pendant_eq_uniform hq hμ had (by
          intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp [Sym2.mem_iff, had.symm, hbd.symm, hcd.symm])
      have h2 : pSet4 μ (R_id 3 q) {s(a, b), s(a, c)} = (q : ℝ)⁻¹ ^ 2 := by
        rw [Finset.pair_comm,
            pSet4_insert_pendant_eq_uniform hq hμ hac (by
              intro e he; simp only [Finset.mem_singleton] at he; subst he
              simp [Sym2.mem_iff, hac.symm, hbc.symm]),
            pSet4_singleton_uniform hq hμ hab, sq]
      rw [h1, h2]; ring
  match v with
  | 0 =>
    rw [show star4 0 = {s(0, 1), s(0, 2), s(0, 3)} by decide]
    exact hst 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 1 =>
    rw [show star4 1 = {s(1, 0), s(1, 2), s(1, 3)} by decide]
    exact hst 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 2 =>
    rw [show star4 2 = {s(2, 0), s(2, 1), s(2, 3)} by decide]
    exact hst 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 3 =>
    rw [show star4 3 = {s(3, 0), s(3, 1), s(3, 2)} by decide]
    exact hst 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma pSet4_path_uniform {q : ℕ} (hq : 0 < q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ)
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    pSet4 μ (R_id 3 q) (path4 a b c d) = (q : ℝ)⁻¹ ^ 3 := by
  have h1 : pSet4 μ (R_id 3 q) {s(a, b), s(b, c), s(c, d)}
      = (q : ℝ)⁻¹ * pSet4 μ (R_id 3 q) {s(a, b), s(b, c)} := by
    rw [show ({s(a, b), s(b, c), s(c, d)} : Finset (Sym2 (Fin 4)))
        = insert s(c, d) {s(a, b), s(b, c)} by ext x; simp; tauto]
    exact pSet4_insert_pendant_eq_uniform hq hμ hcd (by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [Sym2.mem_iff, had.symm, hbd.symm, hcd.symm])
  have h2 : pSet4 μ (R_id 3 q) {s(a, b), s(b, c)} = (q : ℝ)⁻¹ ^ 2 := by
    rw [Finset.pair_comm,
        pSet4_insert_pendant_eq_uniform hq hμ hbc (by
          intro e he; simp only [Finset.mem_singleton] at he; subst he
          simp [Sym2.mem_iff, hac.symm, hbc.symm]),
        pSet4_singleton_uniform hq hμ hab, sq]
  unfold path4; rw [h1, h2]; ring

lemma S_k4_uniform {q : ℕ} (hq : 0 < q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) :
    S_k4 μ (R_id 3 q) = 6 * (q : ℝ)⁻¹ := by
  unfold S_k4
  have hpt : ∀ e ∈ allEdges 4, pSet4 μ (R_id 3 q) {e} = (q : ℝ)⁻¹ := fun e he => by
    induction e using Sym2.ind with
    | mk u v =>
      have huv : u ≠ v := by
        intro hEq; subst hEq; rw [mem_allEdges] at he; exact he (by simp)
      exact pSet4_singleton_uniform hq hμ huv
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have h6 : (allEdges 4).card = 6 := by rw [allEdges4_eq]; decide
  rw [h6]; norm_num

lemma I2_k4_uniform {q : ℕ} (hq : 0 < q)
    {μ : (Fin 3 → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) :
    I2_k4 μ (R_id 3 q) = 15 * (q : ℝ)⁻¹ ^ 2 := by
  unfold I2_k4
  rw [Finset.sum_congr rfl (fun T hT => pSet4_pair_uniform hq hμ hT), Finset.sum_const, nsmul_eq_mul]
  have h15 : ((allEdges 4).powersetCard 2).card = 15 := by
    rw [Finset.card_powersetCard, allEdges4_eq]; decide
  rw [h15]; norm_num

/-- **Remark `rem:fourperm`**: for any derangement `p` on `Fin q`, the uniform law on
`{(a, p(a), a) : a ∈ Fin q}` achieves density `B_4(q) - (q - fix(p^2)) / q^4`. -/
theorem rem_fourperm {q : ℕ} (hq : 0 < q) (p : Equiv.Perm (Fin q))
    (hp : ∀ a : Fin q, p a ≠ a) :
    eventProb (fourPermLaw p) (GoodWord (R_id 3 q))
      = Bk 4 q - ((q : ℝ) - ((Finset.univ.filter (fun a : Fin q => p (p a) = a)).card : ℝ)) / (q : ℝ) ^ 4 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hμ := fourPermLaw_isUniformLabelLaw hq p
  rw [inclusion_exclusion]
  let I : ℕ → ℝ := fun j => ∑ T ∈ (allEdges 4).powersetCard j, pSet4 (fourPermLaw p) (R_id 3 q) T
  have hsplit : (∑ T ∈ (allEdges 4).powerset, (-1 : ℝ) ^ T.card * eventProb (fourPermLaw p) (BadAll (R_id 3 q) T))
      = I 0 - I 1 + I 2 - I 3 + I 4 - I 5 + I 6 := by
    have hmaps : ∀ T ∈ (allEdges 4).powerset, T.card ∈ Finset.range 7 := by
      intro T hT; rw [Finset.mem_range]
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
      rw [allEdges4_eq] at hle
      have h6 : ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 6 := by decide
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ j ∈ Finset.range 7,
        (∑ T ∈ (allEdges 4).powerset.filter (fun T => T.card = j),
          (-1 : ℝ) ^ T.card * eventProb (fourPermLaw p) (BadAll (R_id 3 q) T)) = (-1 : ℝ) ^ j * I j := by
      intro j _
      have hfilt : (allEdges 4).powerset.filter (fun T => T.card = j)
          = (allEdges 4).powersetCard j := by ext T; simp [Finset.mem_powersetCard]
      rw [hfilt, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2]; rfl
    rw [Finset.sum_congr rfl hfib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [hsplit]
  have hI0 : I 0 = 1 := by
    dsimp [I]; simp only [Finset.powersetCard_zero, Finset.sum_singleton]
    exact pSet4_empty_eq_one hμ.1
  have hI1 : I 1 = 6 / (q : ℝ) := by
    dsimp [I]; rw [sum_powersetCard_one]
    change S_k4 (fourPermLaw p) (R_id 3 q) = _
    rw [S_k4_uniform hq hμ]; ring
  have hI2 : I 2 = 15 / (q : ℝ) ^ 2 := by
    change I2_k4 (fourPermLaw p) (R_id 3 q) = _
    rw [I2_k4_uniform hq hμ]; field_simp [hqR.ne']
  have htri_zero : ∀ T ∈ triSet4, pSet4 (fourPermLaw p) (R_id 3 q) T = 0 := by
    intro T hT; rw [pSet4_fourPermLaw_eq_card]
    have hsub : T ⊆ allEdges 4 := by
      have : triSet4 ⊆ (allEdges 4).powersetCard 3 := by
        rw [powersetCard3_eq_union]; intro x hx; simp [hx]
      exact (Finset.mem_powersetCard.mp (this hT)).1
    have h0 : (Finset.univ.filter (fun w : Fin 4 → Fin q =>
        BadAll (R_id 3 q) T (fun i => fourPermRow p (w i)))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw
      rw [badAll_fourPerm_iff p hsub] at hw
      rw [triSet4_eq] at hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact hp (w 0) (by have h1 := hw.1 (by decide); have h2 := hw.2.1 (by decide); have h3 := hw.2.2.2.1 (by decide); rw [h1] at h3; rw [h3] at h2; exact h2.symm)
      · exact hp (w 0) (by have h1 := hw.1 (by decide); have h2 := hw.2.2.1 (by decide); have h3 := hw.2.2.2.2.1 (by decide); rw [h1, h2] at h3; exact h3)
      · exact hp (w 0) (by have h1 := hw.2.1 (by decide); have h2 := hw.2.2.1 (by decide); have h3 := hw.2.2.2.2.2 (by decide); rw [h1, h2] at h3; exact h3.symm)
      · exact hp (w 1) (by have h1 := hw.2.2.2.1 (by decide); have h2 := hw.2.2.2.2.1 (by decide); have h3 := hw.2.2.2.2.2 (by decide); rw [h1] at h3; rw [h3] at h2; exact h2)
    rw [h0]; simp
  have hstar_sum : (∑ T ∈ starSet4, pSet4 (fourPermLaw p) (R_id 3 q) T) = 4 * (q : ℝ)⁻¹ ^ 3 := by
    rw [sum_starSet4_eq_K]
    change ∑ v : Fin 4, pSet4 (fourPermLaw p) (R_id 3 q) (star4 v) = _
    rw [Finset.sum_congr rfl (fun v _ => pSet4_star_uniform hq hμ v), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hpath_sum : (∑ T ∈ pathSet4, pSet4 (fourPermLaw p) (R_id 3 q) T) = 12 * (q : ℝ)⁻¹ ^ 3 := by
    have hpt : ∀ T ∈ pathSet4, pSet4 (fourPermLaw p) (R_id 3 q) T = (q : ℝ)⁻¹ ^ 3 := fun T hT => by
      rw [pathSet4, Finset.mem_image] at hT
      obtain ⟨σ, _, rfl⟩ := hT
      exact pSet4_path_uniform hq hμ
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have h12 : pathSet4.card = 12 := by rw [pathSet4_eq]; decide
    rw [h12]; norm_num
  have hI3 : I 3 = 16 / (q : ℝ) ^ 3 := by
    dsimp [I]; rw [powersetCard3_eq_union, Finset.sum_union disj_tristar_path4,
      Finset.sum_union disj_tri_star4, Finset.sum_eq_zero htri_zero, zero_add, hstar_sum, hpath_sum]
    field_simp [hqR.ne']; ring
  have hI4 : I 4 = (2 * (q : ℝ) + ((Finset.univ.filter (fun a : Fin q => p (p a) = a)).card : ℝ)) / (q : ℝ) ^ 4 := by
    dsimp [I]
    have hsub : cycleSet4 ⊆ (allEdges 4).powersetCard 4 := by rw [allEdges4_eq]; decide
    have hpart : (allEdges 4).powersetCard 4 = triExtSet4 ∪ cycleSet4 := by
      unfold triExtSet4; exact (Finset.sdiff_union_of_subset hsub).symm
    have hdisj_ec : Disjoint triExtSet4 cycleSet4 := by
      unfold triExtSet4; exact Finset.sdiff_disjoint
    rw [hpart, Finset.sum_union hdisj_ec]
    have hte0 : (∑ T ∈ triExtSet4, pSet4 (fourPermLaw p) (R_id 3 q) T) = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      have htri := (triExtSet4_contains_triangle_and_rank3 hT).1
      obtain ⟨S, hSc, hle⟩ := htri
      let U := S.offDiag.image Sym2.mk.uncurry
      have hU : U ∈ triSet4 := Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, rfl⟩
      have hUT : U ⊆ T := by
        intro e he; obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
        have hadj : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).Adj x y := hle (by
          rw [← fromEdgeSet_triangleEdgeSet S, SimpleGraph.fromEdgeSet_adj]
          exact ⟨he, (Finset.mem_offDiag.mp hxy).2.2⟩)
        rw [SimpleGraph.fromEdgeSet_adj] at hadj
        exact hadj.1
      exact le_antisymm ((pSet4_mono hμ.1 (R_id 3 q) hUT).trans_eq (htri_zero U hU)) (pSet4_nonneg hμ.1 _ T)
    rw [hte0, zero_add]
    unfold cycleSet4
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc1 : pSet4 (fourPermLaw p) (R_id 3 q) {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} = (q : ℝ) / (q : ℝ) ^ 4 := by
      rw [pSet4_fourPermLaw_eq_card]; congr 1
      have := card_fin4_eq_pow
        (fun w : Fin 4 → Fin q => BadAll (R_id 3 q) {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} (fun i => fourPermRow p (w i)))
        (fun a => ![a, a, a, a])
        (fun a b h => by simpa using congrFun h 0)
        (fun w => by
          rw [badAll_fourPerm_iff p (by rw [allEdges4_eq]; decide)]
          constructor
          · intro ⟨h01, _, h03, h12, _, h23⟩
            refine ⟨w 0, funext fun i => by fin_cases i <;> simp [h01 (by decide), h12 (by decide), h23 (by decide)]⟩
          · rintro ⟨a, rfl⟩; simp)
      convert congrArg (Nat.cast (R := ℝ)) this
    have hc2 : pSet4 (fourPermLaw p) (R_id 3 q) {s(0, 1), s(1, 3), s(3, 2), s(2, 0)}
        = ((Finset.univ.filter (fun a : Fin q => p (p a) = a)).card : ℝ) / (q : ℝ) ^ 4 := by
      rw [pSet4_fourPermLaw_eq_card]; congr 1
      have hcard : (Finset.univ.filter (fun w : Fin 4 → Fin q =>
          BadAll (R_id 3 q) {s(0, 1), s(1, 3), s(3, 2), s(2, 0)} (fun i => fourPermRow p (w i)))).card
          = (Finset.univ.filter (fun a : Fin q => p (p a) = a)).card := by
        symm
        refine Finset.card_bij (fun a _ => ![a, a, p a, p a]) ?_ ?_ ?_
        · intro a ha
          have hpp := (Finset.mem_filter.mp ha).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [badAll_fourPerm_iff p (by rw [allEdges4_eq]; decide)]
          simp [hpp]
        · intro a _ b _ h; simpa using congrFun h 0
        · intro w hw
          have hb := (Finset.mem_filter.mp hw).2
          rw [badAll_fourPerm_iff p (by rw [allEdges4_eq]; decide)] at hb
          have h1 := hb.1 (by decide)
          have h2 := hb.2.1 (by decide)
          have h13 := hb.2.2.2.2.1 (by decide)
          have h23 := hb.2.2.2.2.2 (by decide)
          have hpp : p (p (w 0)) = w 0 := by rw [← h2, ← h23, h13, h1]
          refine ⟨w 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpp⟩,
            funext fun i => by fin_cases i <;> simp [h1, h2, h23]⟩
      exact_mod_cast hcard
    have hc3 : pSet4 (fourPermLaw p) (R_id 3 q) {s(0, 2), s(2, 1), s(1, 3), s(3, 0)} = (q : ℝ) / (q : ℝ) ^ 4 := by
      rw [pSet4_fourPermLaw_eq_card]; congr 1
      have := card_fin4_eq_pow
        (fun w : Fin 4 → Fin q => BadAll (R_id 3 q) {s(0, 2), s(2, 1), s(1, 3), s(3, 0)} (fun i => fourPermRow p (w i)))
        (fun a => ![a, p a, p a, a])
        (fun a b h => by simpa using congrFun h 0)
        (fun w => by
          rw [badAll_fourPerm_iff p (by rw [allEdges4_eq]; decide)]
          constructor
          · intro ⟨_, h02, h03, h12, _, _⟩
            refine ⟨w 0, funext fun i => by fin_cases i <;> simp [h02 (by decide), h03 (by decide), ← h12 (by decide)]⟩
          · rintro ⟨a, rfl⟩; simp)
      convert congrArg (Nat.cast (R := ℝ)) this
    rw [hc1, hc2, hc3]; ring
  have hI5 : I 5 = 0 := by
    dsimp [I]; apply Finset.sum_eq_zero; intro T hT
    have htri := containsTriangle_of_card_ge_five (Finset.mem_powersetCard.mp hT).1
      (by rw [(Finset.mem_powersetCard.mp hT).2])
    obtain ⟨S, hSc, hle⟩ := htri
    let U := S.offDiag.image Sym2.mk.uncurry
    have hU : U ∈ triSet4 := Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, rfl⟩
    have hUT : U ⊆ T := by
      intro e he; obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
      have hadj := hle (by rw [← fromEdgeSet_triangleEdgeSet S, SimpleGraph.fromEdgeSet_adj]; exact ⟨he, (Finset.mem_offDiag.mp hxy).2.2⟩)
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      exact hadj.1
    exact le_antisymm ((pSet4_mono hμ.1 _ hUT).trans_eq (htri_zero U hU)) (pSet4_nonneg hμ.1 _ T)
  have hI6 : I 6 = 0 := by
    dsimp [I]; have h6 : (allEdges 4).powersetCard 6 = {allEdges 4} := by rw [allEdges4_eq]; decide
    rw [h6, Finset.sum_singleton]
    have hsub : ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 4))) ⊆ allEdges 4 := by rw [allEdges4_eq]; decide
    have hmem : ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 4))) ∈ triSet4 := by rw [triSet4_eq]; decide
    exact le_antisymm ((pSet4_mono hμ.1 _ hsub).trans_eq (htri_zero _ hmem)) (pSet4_nonneg hμ.1 _ _)
  rw [hI0, hI1, hI2, hI3, hI4, hI5, hI6]
  have hBk4 : Bk 4 q = 1 - 6 / (q : ℝ) + 15 / (q : ℝ) ^ 2 - 13 / (q : ℝ) ^ 3 := by
    unfold Bk bk; rw [Pj_eq_4]; field_simp [hqR.ne']
  rw [hBk4]; field_simp [hqR.ne']; ring

private def evenInvFun {q : ℕ} (hE : Even q) (a : Fin q) : Fin q :=
  if h : a.val % 2 = 0 then
    ⟨a.val + 1, by rcases hE with ⟨m, hm⟩; have ha := a.isLt; omega⟩
  else ⟨a.val - 1, by have ha := a.isLt; omega⟩

private lemma evenInvFun_invol {q : ℕ} (hE : Even q) : Function.Involutive (evenInvFun hE) := by
  intro a; ext; dsimp [evenInvFun]
  have ha := a.isLt
  by_cases h1 : a.val % 2 = 0
  · simp only [h1, ↓reduceDIte]
    have h2 : (a.val + 1) % 2 ≠ 0 := by omega
    simp [h2]
  · simp only [h1, ↓reduceDIte]
    have h2 : (a.val - 1) % 2 = 0 := by omega
    simp [h2]; omega

private def evenInvolution {q : ℕ} (hE : Even q) : Equiv.Perm (Fin q) :=
  (evenInvFun_invol hE).toPerm

private lemma evenInvolution_fp_free {q : ℕ} (hE : Even q) (a : Fin q) :
    evenInvolution hE a ≠ a := by
  intro h; have := congrArg Fin.val h
  change (evenInvFun hE a).val = a.val at this
  unfold evenInvFun at this
  by_cases h1 : a.val % 2 = 0
  · simp [h1] at this
  · simp [h1] at this; omega

private def oddDerFun {q : ℕ} (hO : Odd q) (hq3 : 3 ≤ q) (a : Fin q) : Fin q :=
  if h0 : a.val = 0 then ⟨1, by omega⟩
  else if h1 : a.val = 1 then ⟨2, by omega⟩
  else if h2 : a.val = 2 then ⟨0, by omega⟩
  else if h3 : (a.val - 3) % 2 = 0 then ⟨a.val + 1, by rcases hO with ⟨m, hm⟩; have := a.isLt; omega⟩
  else ⟨a.val - 1, by have := a.isLt; omega⟩

private lemma oddDerFun_cube_eq {q : ℕ} (hO : Odd q) (hq3 : 3 ≤ q) (a : Fin q) :
    oddDerFun hO hq3 (oddDerFun hO hq3 a) =
      if a.val = 0 then ⟨2, by omega⟩
      else if a.val = 1 then ⟨0, by omega⟩
      else if a.val = 2 then ⟨1, by omega⟩
      else a := by
  ext; dsimp [oddDerFun]
  by_cases h0 : a.val = 0
  · simp [h0]
  · by_cases h1 : a.val = 1
    · simp [h1]
    · by_cases h2 : a.val = 2
      · simp [h2]
      · have hge3 : 3 ≤ a.val := by omega
        by_cases hp : (a.val - 3) % 2 = 0
        · simp only [h0, h1, h2, hp, ↓reduceDIte, ↓reduceIte]
          have h0' : a.val + 1 ≠ 0 := by omega
          have h1' : a.val + 1 ≠ 1 := by omega
          have h2' : a.val + 1 ≠ 2 := by omega
          have hp' : (a.val + 1 - 3) % 2 ≠ 0 := by omega
          simp only [h0', h1', h2', hp', ↓reduceDIte]
          change a.val + 1 - 1 = a.val; omega
        · simp only [h0, h1, h2, hp, ↓reduceDIte, ↓reduceIte]
          have h0' : a.val - 1 ≠ 0 := by omega
          have h1' : a.val - 1 ≠ 1 := by omega
          have h2' : a.val - 1 ≠ 2 := by omega
          have hp' : (a.val - 1 - 3) % 2 = 0 := by omega
          simp only [h0', h1', h2', hp', ↓reduceDIte]
          change a.val - 1 + 1 = a.val; omega

private def oddDerInv {q : ℕ} (hO : Odd q) (hq3 : 3 ≤ q) (a : Fin q) : Fin q :=
  if h0 : a.val = 0 then ⟨2, by omega⟩
  else if h1 : a.val = 1 then ⟨0, by omega⟩
  else if h2 : a.val = 2 then ⟨1, by omega⟩
  else oddDerFun hO hq3 a

private def oddDerangement {q : ℕ} (hO : Odd q) (hq3 : 3 ≤ q) : Equiv.Perm (Fin q) where
  toFun := oddDerFun hO hq3
  invFun := oddDerInv hO hq3
  left_inv := fun a => by
    ext; dsimp [oddDerInv, oddDerFun]
    by_cases h0 : a.val = 0
    · simp [h0]
    · by_cases h1 : a.val = 1
      · simp [h1]
      · by_cases h2 : a.val = 2
        · simp [h2]
        · have hge3 : 3 ≤ a.val := by omega
          by_cases hp : (a.val - 3) % 2 = 0
          · simp only [h0, h1, h2, hp, ↓reduceDIte, ↓reduceIte]
            have h0' : a.val + 1 ≠ 0 := by omega
            have h1' : a.val + 1 ≠ 1 := by omega
            have h2' : a.val + 1 ≠ 2 := by omega
            have hp' : (a.val + 1 - 3) % 2 ≠ 0 := by omega
            simp only [h0', h1', h2', hp', ↓reduceDIte]
            change a.val + 1 - 1 = a.val; omega
          · simp only [h0, h1, h2, hp, ↓reduceDIte, ↓reduceIte]
            have h0' : a.val - 1 ≠ 0 := by omega
            have h1' : a.val - 1 ≠ 1 := by omega
            have h2' : a.val - 1 ≠ 2 := by omega
            have hp' : (a.val - 1 - 3) % 2 = 0 := by omega
            simp only [h0', h1', h2', hp', ↓reduceDIte]
            change a.val - 1 + 1 = a.val; omega
  right_inv := fun a => by
    ext; dsimp [oddDerInv, oddDerFun]
    by_cases h0 : a.val = 0
    · simp [h0]
    · by_cases h1 : a.val = 1
      · simp [h1]
      · by_cases h2 : a.val = 2
        · simp [h2]
        · have hge3 : 3 ≤ a.val := by omega
          by_cases hp : (a.val - 3) % 2 = 0
          · simp only [h0, h1, h2, hp, ↓reduceDIte, ↓reduceIte]
            have h0' : a.val + 1 ≠ 0 := by omega
            have h1' : a.val + 1 ≠ 1 := by omega
            have h2' : a.val + 1 ≠ 2 := by omega
            have hp' : (a.val + 1 - 3) % 2 ≠ 0 := by omega
            simp only [h0', h1', h2', hp', ↓reduceDIte]
            change a.val + 1 - 1 = a.val; omega
          · simp only [h0, h1, h2, hp, ↓reduceDIte, ↓reduceIte]
            have h0' : a.val - 1 ≠ 0 := by omega
            have h1' : a.val - 1 ≠ 1 := by omega
            have h2' : a.val - 1 ≠ 2 := by omega
            have hp' : (a.val - 1 - 3) % 2 = 0 := by omega
            simp only [h0', h1', h2', hp', ↓reduceDIte]
            change a.val - 1 + 1 = a.val; omega

private lemma oddDerangement_fp_free {q : ℕ} (hO : Odd q) (hq3 : 3 ≤ q) (a : Fin q) :
    oddDerangement hO hq3 a ≠ a := by
  intro h; have := congrArg Fin.val h; dsimp [oddDerangement, oddDerFun] at this
  by_cases h0 : a.val = 0
  · simp [h0] at this
  · by_cases h1 : a.val = 1
    · simp [h1] at this
    · by_cases h2 : a.val = 2
      · simp [h2] at this
      · by_cases hp : (a.val - 3) % 2 = 0
        · simp [h0, h1, h2, hp] at this
        · simp [h0, h1, h2, hp] at this; omega

private lemma card_fix_sq_oddDerangement {q : ℕ} (hO : Odd q) (hq3 : 3 ≤ q) :
    (Finset.univ.filter (fun a : Fin q => oddDerangement hO hq3 (oddDerangement hO hq3 a) = a)).card
      = q - 3 := by
  have hEq : (Finset.univ.filter (fun a : Fin q =>
        oddDerangement hO hq3 (oddDerangement hO hq3 a) = a))
      = Finset.univ \ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    change oddDerFun hO hq3 (oddDerFun hO hq3 a) = a ↔ _
    rw [oddDerFun_cube_eq hO hq3 a]
    constructor
    · intro h ha
      rcases ha with rfl | rfl | rfl <;> simp at h
    · intro h
      push Not at h
      have h0 : a.val ≠ 0 := fun hv => h.1 (Fin.ext hv)
      have h1 : a.val ≠ 1 := fun hv => h.2.1 (Fin.ext hv)
      have h2 : a.val ≠ 2 := fun hv => h.2.2 (Fin.ext hv)
      simp [h0, h1, h2]
  rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have h3 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin q)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [h3]

/-! ### Section 5: `Proposition prop:coupling` and the equivalent `Z` form -/

/-- **Proposition `prop:coupling`** (Appendix A.1 of the paper). -/
theorem prop_coupling :
    (∀ q : ℕ, 3 ≤ q → ∀ μ : (Fin 3 → Fin q) → ℝ, IsUniformLabelLaw q μ →
      eventProb μ (GoodWord (R_id 3 q)) ≤ Bk 4 q) ∧
    (∀ q : ℕ, 4 ≤ q → Even q → ∃ μ : (Fin 3 → Fin q) → ℝ,
      IsUniformLabelLaw q μ ∧ eventProb μ (GoodWord (R_id 3 q)) = Bk 4 q) ∧
    (∀ q : ℕ, 7 ≤ q → Odd q →
      (∀ μ : (Fin 3 → Fin q) → ℝ, IsUniformLabelLaw q μ →
        eventProb μ (GoodWord (R_id 3 q)) ≤ Bk 4 q - 3 * (q : ℝ)⁻¹ ^ 4) ∧
      (∃ μ : (Fin 3 → Fin q) → ℝ, IsUniformLabelLaw q μ ∧
        eventProb μ (GoodWord (R_id 3 q)) = Bk 4 q - 3 * (q : ℝ)⁻¹ ^ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq μ hμ
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hcl := closure_k4_uniform (by omega : 1 ≤ q) hμ
    have h3 : 3 * (q : ℝ)⁻¹ ≤ 1 := by
      rw [show 3 * (q : ℝ)⁻¹ = 3 / (q : ℝ) by ring, div_le_one hqR]; exact_mod_cast hq
    have htau0 : 0 ≤ tau μ (R_id 3 q) := tau_nonneg hμ.1.1 _
    have homega0 : 0 ≤ omega μ (R_id 3 q) := omega_nonneg hμ.1.1 _
    have hdrop : 0 ≤ (1 - 3 * (q : ℝ)⁻¹) * tau μ (R_id 3 q) := mul_nonneg (by linarith only [h3]) htau0
    linarith only [hcl, hdrop, homega0]
  · intro q hq hE
    let p := evenInvolution hE
    refine ⟨fourPermLaw p, fourPermLaw_isUniformLabelLaw (by omega) p, ?_⟩
    rw [rem_fourperm (by omega) p (evenInvolution_fp_free hE)]
    have hfix : (Finset.univ.filter (fun a : Fin q => p (p a) = a)).card = q := by
      have : (Finset.univ.filter (fun a : Fin q => p (p a) = a)) = Finset.univ := by
        ext a; simp [p, evenInvolution, evenInvFun_invol hE a]
      rw [this, Finset.card_univ, Fintype.card_fin]
    rw [hfix]; ring
  · intro q hq hO
    constructor
    · intro μ hμ
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hcl := closure_k4_uniform (by omega : 1 ≤ q) hμ
      have huniv := omega_add_three_tau_k4_ge hO (by omega) hμ
      have h6 : 6 * (q : ℝ)⁻¹ ≤ 1 := by
        rw [show 6 * (q : ℝ)⁻¹ = 6 / (q : ℝ) by ring, div_le_one hqR]
        have h7 : (7 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith only [h7]
      have htau0 : 0 ≤ tau μ (R_id 3 q) := tau_nonneg hμ.1.1 _
      have hdrop : 0 ≤ (1 - 6 * (q : ℝ)⁻¹) * tau μ (R_id 3 q) := mul_nonneg (by linarith only [h6]) htau0
      linarith only [hcl, huniv, hdrop]
    · let p := oddDerangement hO (by omega)
      refine ⟨fourPermLaw p, fourPermLaw_isUniformLabelLaw (by omega) p, ?_⟩
      rw [rem_fourperm (by omega) p (oddDerangement_fp_free hO (by omega)),
          card_fix_sq_oddDerangement hO (by omega)]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      rw [Nat.cast_sub (by omega : 3 ≤ q)]; push_cast
      rw [inv_pow]; field_simp [hqR.ne']; ring

/-- Number of failed tests among the six pairs of `K_4`. -/
noncomputable def failedTestCount (q : ℕ) (c : Fin 4 → Fin 3 → Fin q) : ℕ :=
  ((allEdges 4).filter (fun e => symBad (R_id 3 q) c e)).card

private lemma indicator_good_eq_choose (z : ℕ) :
    (if z = 0 then (1 : ℝ) else 0)
      = 1 - (z : ℝ) + (Nat.choose z 2 : ℝ)
        - (if 3 ≤ z then (Nat.choose (z - 1) 2 : ℝ) else 0) := by
  by_cases hz : z ≤ 6
  · interval_cases z <;> norm_num [Nat.choose]
  · -- True for all `z : ℕ`, proved by checking `z ≥ 3`:
    have hz3 : 3 ≤ z := by omega
    rw [ite_eq_right (by omega : z ≠ 0), ite_eq_left hz3]
    have h1 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_two_right z)
    have h2 := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_two_right (z - 1))
    have he1 : ((z * (z - 1) / 2 : ℕ) : ℝ) = ((z * (z - 1) : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_div (Nat.even_mul_pred_self z).two_dvd (by norm_num)]; norm_num
    have he2 : (((z - 1) * (z - 1 - 1) / 2 : ℕ) : ℝ) = (((z - 1) * (z - 1 - 1) : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_div (Nat.even_mul_pred_self (z - 1)).two_dvd (by norm_num)]; norm_num
    rw [he1] at h1; rw [he2] at h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_sub (by omega : 2 ≤ z)] at h1 h2
    rw [show z - 1 - 1 = z - 2 by omega] at h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_sub (by omega : 2 ≤ z)] at h2
    linarith only [h1, h2]

/-- Equivalent expectation identity and bounds for the failed-test count `Z`
following `Proposition prop:coupling`. -/
theorem prop_coupling_Z :
    (∀ q : ℕ, 0 < q → ∀ μ : (Fin 3 → Fin q) → ℝ, IsUniformLabelLaw q μ →
      eventProb μ (GoodWord (R_id 3 q))
        = 1 - 6 * (q : ℝ)⁻¹ + 15 * (q : ℝ)⁻¹ ^ 2
          - ∑ c : Fin 4 → Fin 3 → Fin q,
              wordWeight μ c *
                (if 3 ≤ failedTestCount q c then (Nat.choose (failedTestCount q c - 1) 2 : ℝ) else 0)) ∧
    (∀ q : ℕ, 3 ≤ q → ∀ μ : (Fin 3 → Fin q) → ℝ, IsUniformLabelLaw q μ →
      13 * (q : ℝ)⁻¹ ^ 3 ≤
        ∑ c : Fin 4 → Fin 3 → Fin q,
          wordWeight μ c *
            (if 3 ≤ failedTestCount q c then (Nat.choose (failedTestCount q c - 1) 2 : ℝ) else 0)) ∧
    (∀ q : ℕ, 7 ≤ q → Odd q → ∀ μ : (Fin 3 → Fin q) → ℝ, IsUniformLabelLaw q μ →
      13 * (q : ℝ)⁻¹ ^ 3 + 3 * (q : ℝ)⁻¹ ^ 4 ≤
        ∑ c : Fin 4 → Fin 3 → Fin q,
          wordWeight μ c *
            (if 3 ≤ failedTestCount q c then (Nat.choose (failedTestCount q c - 1) 2 : ℝ) else 0)) := by
  have hid : ∀ q : ℕ, 0 < q → ∀ μ : (Fin 3 → Fin q) → ℝ, IsUniformLabelLaw q μ →
      eventProb μ (GoodWord (R_id 3 q))
        = 1 - 6 * (q : ℝ)⁻¹ + 15 * (q : ℝ)⁻¹ ^ 2
          - ∑ c : Fin 4 → Fin 3 → Fin q,
              wordWeight μ c *
                (if 3 ≤ failedTestCount q c then (Nat.choose (failedTestCount q c - 1) 2 : ℝ) else 0) := by
    intro q hq μ hμ
    have hZ_sum : ∀ c : Fin 4 → Fin 3 → Fin q,
        (failedTestCount q c : ℝ)
          = ∑ e ∈ allEdges 4, if symBad (R_id 3 q) c e then (1 : ℝ) else 0 := fun c => by
      unfold failedTestCount
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hC2_sum : ∀ c : Fin 4 → Fin 3 → Fin q,
        (Nat.choose (failedTestCount q c) 2 : ℝ)
          = ∑ T ∈ (allEdges 4).powersetCard 2, if BadAll (R_id 3 q) T c then (1 : ℝ) else 0 := fun c => by
      let B := (allEdges 4).filter (fun e => symBad (R_id 3 q) c e)
      have hfilt : ((allEdges 4).powersetCard 2).filter (fun T => BadAll (R_id 3 q) T c)
          = B.powersetCard 2 := by
        ext T
        rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
        constructor
        · intro ⟨⟨hsub, hcard⟩, hbad⟩
          exact ⟨fun e he => Finset.mem_filter.mpr ⟨hsub he, hbad e he⟩, hcard⟩
        · intro ⟨hsub, hcard⟩
          exact ⟨⟨fun e he => (Finset.mem_filter.mp (hsub he)).1, hcard⟩,
                 fun e he => (Finset.mem_filter.mp (hsub he)).2⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_powersetCard]; rfl
    have hEZ : (∑ c : Fin 4 → Fin 3 → Fin q, wordWeight μ c * (failedTestCount q c : ℝ))
        = S_k4 μ (R_id 3 q) := by
      simp_rw [hZ_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      unfold S_k4; apply Finset.sum_congr rfl; intro e _
      unfold pSet4 eventProb BadAll; apply Finset.sum_congr rfl; intro c _
      by_cases h : symBad (R_id 3 q) c e <;> simp [h]
    have hEC2 : (∑ c : Fin 4 → Fin 3 → Fin q, wordWeight μ c * (Nat.choose (failedTestCount q c) 2 : ℝ))
        = I2_k4 μ (R_id 3 q) := by
      simp_rw [hC2_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      unfold I2_k4; apply Finset.sum_congr rfl; intro T _
      unfold pSet4 eventProb; apply Finset.sum_congr rfl; intro c _
      by_cases h : BadAll (R_id 3 q) T c <;> simp [h]
    have hgood : ∀ c : Fin 4 → Fin 3 → Fin q,
        GoodWord (R_id 3 q) c ↔ failedTestCount q c = 0 := fun c => by
      unfold failedTestCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro hG e he
        rw [symBad_iff_edgeBad_4' _ _ he]
        induction e using Sym2.ind with
        | mk u v =>
          have huv : u ≠ v := by intro hEq; subst hEq; rw [mem_allEdges] at he; exact he (by simp)
          rw [edgeBad_mk_iff_sym _ _ huv]
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · simp [huv, hlt, BadEdge, hG u v hlt]
          · simp [huv, not_lt_of_gt hgt, BadEdge, hG v u hgt]
      · intro hN i j hij
        have hmem : s(i, j) ∈ allEdges 4 := by rw [mem_allEdges]; simp [ne_of_lt hij]
        have hnb := hN hmem
        rw [symBad_mk, min_eq_left hij.le, max_eq_right hij.le] at hnb
        push Not at hnb
        exact hnb (ne_of_lt hij)
    have hEgood : eventProb μ (GoodWord (R_id 3 q))
        = ∑ c : Fin 4 → Fin 3 → Fin q,
            wordWeight μ c * (if failedTestCount q c = 0 then (1 : ℝ) else 0) := by
      unfold eventProb; apply Finset.sum_congr rfl; intro c _
      by_cases h : GoodWord (R_id 3 q) c
      · rw [ite_eq_left h, ite_eq_left ((hgood c).mp h), mul_one]
      · rw [ite_eq_right h, ite_eq_right (mt (hgood c).mpr h), mul_zero]
    rw [hEgood]
    have hsum_eq : (∑ c : Fin 4 → Fin 3 → Fin q,
          wordWeight μ c * (if failedTestCount q c = 0 then (1 : ℝ) else 0))
        = ∑ c : Fin 4 → Fin 3 → Fin q,
            (wordWeight μ c - wordWeight μ c * (failedTestCount q c : ℝ)
              + wordWeight μ c * (Nat.choose (failedTestCount q c) 2 : ℝ)
              - wordWeight μ c * (if 3 ≤ failedTestCount q c then (Nat.choose (failedTestCount q c - 1) 2 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl; intro c _
      rw [indicator_good_eq_choose (failedTestCount q c)]; ring
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_wordWeight_eq_one hμ.1.2, hEZ, hEC2, S_k4_uniform hq hμ, I2_k4_uniform hq hμ]
  have hBk4 : ∀ q : ℕ, 0 < q → Bk 4 q = 1 - 6 * (q : ℝ)⁻¹ + 15 * (q : ℝ)⁻¹ ^ 2 - 13 * (q : ℝ)⁻¹ ^ 3 :=
    fun q hq => by
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      unfold Bk bk; rw [Pj_eq_4]; field_simp [hqR.ne']
  refine ⟨hid, ?_, ?_⟩
  · intro q hq μ hμ
    have h1 := hid q (by omega) μ hμ
    have h2 := prop_coupling.1 q hq μ hμ
    rw [hBk4 q (by omega)] at h2
    linarith only [h1, h2]
  · intro q hq hO μ hμ
    have h1 := hid q (by omega) μ hμ
    have h2 := (prop_coupling.2.2 q hq hO).1 μ hμ
    rw [hBk4 q (by omega)] at h2
    linarith only [h1, h2]

end FourPerm

end UniformTuran

