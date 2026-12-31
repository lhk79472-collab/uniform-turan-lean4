import MathPaper.UniformTuran.ForestPolynomialExtend
import MathPaper.UniformTuran.StatementDefs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 9: One-variable optimization of `G_k(q, x)`

For every `k ≥ 4` and sufficiently large `q`, this file proves:
1. A two-term expansion of `B_m(n)` with error `O_m(n⁻²)`.
2. The Bernstein parameterization `G_k(q, x) = oddPsi k (q - 3) (3x / (q - 3 + 3x))`.
3. Uniform first- and second-derivative estimates on `[0, 1]`.
4. Existence and uniqueness of the maximizer `xstar ∈ (1/2, 3/2)` on `[0, ∞)`,
   satisfying `stationaryEquation k q xstar` and being the unique stationary
   point in `[1/2, 3/2]`.
5. The endpoint bound `3k / 3^k ≤ G_k(q, 1)` (handling `a = 0`).
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Elementary helpers and two-term expansion for `B_m(n)` -/

lemma Acoef_eq_choose_two (m : ℕ) : Acoef m = Nat.choose m 2 := by
  unfold Acoef
  exact (Nat.choose_two_right m).symm

lemma card_allEdges_eq_Acoef (m : ℕ) : (allEdges m).card = Acoef m := by
  rw [card_allEdges, Acoef_eq_choose_two]

private lemma cast_choose_two_eq (k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
  have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_div heven (by norm_num)]; norm_num
  rw [hcast, Nat.cast_mul, Nat.cast_sub hk]; simp

lemma Bk_zero_eq_one (n : ℕ) (hn : 1 ≤ n) : Bk 0 n = 1 := by
  unfold Bk bk Pj
  simp [Nat.stirlingSecond]

lemma Bk_one_eq_one (n : ℕ) (hn : 1 ≤ n) : Bk 1 n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold Bk bk Pj
  simp [Finset.sum_range_succ, Nat.stirlingSecond, hn0]

private lemma graphRank_eq_zero_of_empty {m : ℕ} :
    graphRank (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))) = 0 := by
  have hA : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))).IsAcyclic := by
    intro v c hc
    have hlen := hc.three_le_length
    have hadj := c.adj_getVert_succ (i := 0) (by omega)
    simp at hadj
  rw [graphRank_eq_ncard_edgeSet_of_acyclic hA]
  simp

private lemma isBipartite_fromEdgeSet_singleton {m : ℕ} {e : Sym2 (Fin m)} (he : e ∈ allEdges m) :
    (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin m)))).IsBipartite := by
  induction e using Sym2.ind with
  | mk u v =>
    have hne : u ≠ v := by simpa [allEdges] using he
    refine ⟨⟨fun x => if x = u then 0 else 1, ?_⟩⟩
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    have hsym : s(a, b) = s(u, v) := by simpa using hab.1
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne.symm]

private lemma graphRank_fromEdgeSet_singleton {m : ℕ} {e : Sym2 (Fin m)} (he : e ∈ allEdges m) :
    graphRank (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))) = 1 := by
  have hsub : ({e} : Finset (Sym2 (Fin m))) ⊆ allEdges m := Finset.singleton_subset_iff.mpr he
  have hnc : (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))).edgeSet.ncard = 1 := by
    rw [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hsub, Finset.card_singleton]
  have hA : (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))).IsAcyclic :=
    isAcyclic_of_edgeSet_ncard_le_two (by rw [hnc]; omega)
  rw [graphRank_eq_ncard_edgeSet_of_acyclic hA, hnc]

private lemma two_le_graphRank_of_card_ge_two {m : ℕ} {T : Finset (Sym2 (Fin m))}
    (hTsub : T ⊆ allEdges m) (hcard : 2 ≤ T.card) :
    2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))) := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))
  have hcard_eq : G.edgeSet.ncard = T.card := edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub
  by_cases hA : G.IsAcyclic
  · rw [graphRank_eq_ncard_edgeSet_of_acyclic hA, hcard_eq]; exact hcard
  · obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hA
    have hlen3 := hc.three_le_length
    have := length_sub_one_le_graphRank_of_isCycle hc
    omega

/-- Two-term expansion of `B_m(n)` valid for all `m : ℕ` and `n ≥ 1`. -/
lemma abs_Bk_sub_one_sub_Acoef_le (m n : ℕ) (hn : 1 ≤ n) :
    |Bk m n - (1 - (Acoef m : ℝ) * (n : ℝ)⁻¹)| ≤ (2 : ℝ) ^ Acoef m * ((n : ℝ)⁻¹) ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hnR
  have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  rw [show Bk m n = bipPolynomial m (n : ℝ)⁻¹ from bk_eq_bipPolynomial_of_pos hinv_pos]
  unfold bipPolynomial
  let f : Finset (Sym2 (Fin m)) → ℝ := fun T =>
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))).IsBipartite then
      (-1 : ℝ) ^ T.card * ((n : ℝ)⁻¹) ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m))))
    else 0
  let S0 := (allEdges m).powerset.filter (fun T => T.card = 0)
  let S1 := (allEdges m).powerset.filter (fun T => T.card = 1)
  let S2 := (allEdges m).powerset.filter (fun T => 2 ≤ T.card)
  have hpart : (allEdges m).powerset = S0 ∪ S1 ∪ S2 := by
    ext T; simp only [Finset.mem_union, Finset.mem_filter, S0, S1, S2]
    constructor
    · intro hT; by_cases h0 : T.card = 0
      · exact Or.inl (Or.inl ⟨hT, h0⟩)
      · by_cases h1 : T.card = 1
        · exact Or.inl (Or.inr ⟨hT, h1⟩)
        · exact Or.inr ⟨hT, by omega⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun T h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun T h01 h2 => by
    have hge := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hsum0 : ∑ T ∈ S0, f T = 1 := by
    have hS0 : S0 = {∅} := by
      ext T; simp only [S0, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
        Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
    rw [hS0, Finset.sum_singleton]
    have hbip : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))).IsBipartite :=
      ⟨⟨fun _ => 0, by intro a b h; simp [SimpleGraph.fromEdgeSet_adj] at h⟩⟩
    dsimp [f]; rw [if_pos hbip, graphRank_eq_zero_of_empty]; simp
  have hsum1 : ∑ T ∈ S1, f T = -((Acoef m : ℝ) * (n : ℝ)⁻¹) := by
    have hS1 : ∑ T ∈ S1, f T = ∑ e ∈ allEdges m, f {e} := by
      symm
      refine Finset.sum_bij (fun e _ => ({e} : Finset (Sym2 (Fin m)))) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he),
          Finset.card_singleton e⟩
      · intro e1 _ e2 _ h; exact Finset.singleton_injective h
      · intro T hT
        obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
        exact ⟨e, (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Finset.mem_singleton_self e), rfl⟩
      · intro _ _; rfl
    rw [hS1]
    have hpt : ∀ e ∈ allEdges m, f {e} = -(n : ℝ)⁻¹ := by
      intro e he; dsimp [f]
      have hbip : (SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m)))).IsBipartite := by
        simpa using isBipartite_fromEdgeSet_singleton he
      rw [if_pos hbip, graphRank_fromEdgeSet_singleton he, Finset.card_singleton]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, card_allEdges_eq_Acoef]; ring
  have hsplit : ∑ T ∈ (allEdges m).powerset, f T = 1 - (Acoef m : ℝ) * (n : ℝ)⁻¹ + ∑ T ∈ S2, f T := by
    rw [hpart, Finset.sum_union hd012, Finset.sum_union hd01, hsum0, hsum1]; ring
  change |∑ T ∈ (allEdges m).powerset, f T - (1 - (Acoef m : ℝ) * (n : ℝ)⁻¹)| ≤ _
  rw [hsplit]
  have hsub : 1 - (Acoef m : ℝ) * (n : ℝ)⁻¹ + ∑ T ∈ S2, f T - (1 - (Acoef m : ℝ) * (n : ℝ)⁻¹)
      = ∑ T ∈ S2, f T := by ring
  rw [hsub]
  calc |∑ T ∈ S2, f T|
      ≤ ∑ T ∈ S2, |f T| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ S2, ((n : ℝ)⁻¹) ^ 2 := by
        apply Finset.sum_le_sum; intro T hT
        have hP := Finset.mem_filter.mp hT
        dsimp [f]; split_ifs with hbip
        · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (pow_nonneg hinv_pos.le _)]
          exact pow_le_pow_of_le_one hinv_pos.le hinv_le1
            (two_le_graphRank_of_card_ge_two (Finset.mem_powerset.mp hP.1) hP.2)
        · simp
    _ = (S2.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ Acoef m * ((n : ℝ)⁻¹) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hc : S2.card ≤ (allEdges m).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_powerset, card_allEdges_eq_Acoef] at hc
        exact_mod_cast hc

lemma Bk_le_one_of_large (m n : ℕ) (hn : max 1 (2 ^ Acoef m) ≤ n) : Bk m n ≤ 1 := by
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hpow : (2 : ℝ) ^ Acoef m ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hm : m ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · rw [Bk_zero_eq_one n hn1]
    · rw [Bk_one_eq_one n hn1]
  · have hA1 : (1 : ℝ) ≤ (Acoef m : ℝ) := by
      have : 1 ≤ Acoef m := by rw [Acoef_eq_choose_two]; exact Nat.choose_pos (by omega : 2 ≤ m)
      exact_mod_cast this
    have hupper := (abs_le.mp (abs_Bk_sub_one_sub_Acoef_le m n hn1)).2
    have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
    have hterm : (2 : ℝ) ^ Acoef m * ((n : ℝ)⁻¹) ^ 2 ≤ (n : ℝ)⁻¹ := by
      have h1 : (2 : ℝ) ^ Acoef m * (n : ℝ)⁻¹ ≤ 1 := by
        calc (2 : ℝ) ^ Acoef m * (n : ℝ)⁻¹ ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hpow hinv_nn
          _ = 1 := mul_inv_cancel₀ hnR.ne'
      calc (2 : ℝ) ^ Acoef m * ((n : ℝ)⁻¹) ^ 2
          = ((2 : ℝ) ^ Acoef m * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ := by ring
        _ ≤ 1 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 hinv_nn
        _ = (n : ℝ)⁻¹ := one_mul _
    nlinarith only [hupper, hterm, hA1, hinv_nn]

/-! ### Section 2: Bernstein parameterization `oddPsi` and derivatives -/

noncomputable def oddPsiCoeff (k n j : ℕ) : ℝ :=
  (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * Bk (k - j) n

noncomputable def oddPsi (k n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), oddPsiCoeff k n j * (t ^ j * (1 - t) ^ (k - j))

noncomputable def bernD1 (k j : ℕ) (t : ℝ) : ℝ :=
  (if j = 0 then 0 else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j))
  - (if j = k then 0 else ((k - j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 1))

noncomputable def bernD2 (k j : ℕ) (t : ℝ) : ℝ :=
  (if j = 0 then 0 else
    (j : ℝ) * ((if j - 1 = 0 then 0 else ((j - 1 : ℕ) : ℝ) * t ^ (j - 2) * (1 - t) ^ (k - j))
      - (if j = k then 0 else ((k - j : ℕ) : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))))
  - (if j = k then 0 else
    ((k - j : ℕ) : ℝ) * ((if j = 0 then 0 else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))
      - (if k - j - 1 = 0 then 0 else ((k - j - 1 : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 2))))

noncomputable def oddPsiDeriv (k n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), oddPsiCoeff k n j * bernD1 k j t

noncomputable def oddPsiDeriv2 (k n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), oddPsiCoeff k n j * bernD2 k j t

private lemma hasDerivAt_one_sub_pow (b : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s) ^ b)
      (if b = 0 then 0 else -((b : ℝ) * (1 - t) ^ (b - 1))) t := by
  cases b with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ b' =>
    have hin : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact ((hasDerivAt_pow (b' + 1) (1 - t)).comp t hin).congr_deriv (by simp)

private lemma hasDerivAt_bern_gen (a b : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ a * (1 - s) ^ b)
      ((if a = 0 then 0 else (a : ℝ) * t ^ (a - 1) * (1 - t) ^ b)
        - (if b = 0 then 0 else (b : ℝ) * t ^ a * (1 - t) ^ (b - 1))) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ a) (if a = 0 then 0 else (a : ℝ) * t ^ (a - 1)) t := by
    cases a with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ a' => simpa using hasDerivAt_pow (a' + 1) t
  have hm := h1.fun_mul (hasDerivAt_one_sub_pow b t)
  refine hm.congr_deriv ?_
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] <;> ring

lemma hasDerivAt_oddPsi (k n : ℕ) (t : ℝ) :
    HasDerivAt (oddPsi k n) (oddPsiDeriv k n t) t := by
  unfold oddPsi oddPsiDeriv
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hiff : (k - j = 0) ↔ (j = k) := by omega
  have hb : HasDerivAt (fun s : ℝ => s ^ j * (1 - s) ^ (k - j)) (bernD1 k j t) t :=
    (hasDerivAt_bern_gen j (k - j) t).congr_deriv (by
      unfold bernD1
      by_cases hj0 : j = 0 <;> by_cases hjk' : j = k <;> simp [hj0, hjk', hiff, eq_comm])
  exact hb.const_mul (oddPsiCoeff k n j)

lemma hasDerivAt_oddPsiDeriv (k n : ℕ) (t : ℝ) :
    HasDerivAt (oddPsiDeriv k n) (oddPsiDeriv2 k n t) t := by
  unfold oddPsiDeriv oddPsiDeriv2
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : HasDerivAt (fun s : ℝ =>
      if j = 0 then (0 : ℝ) else (j : ℝ) * s ^ (j - 1) * (1 - s) ^ (k - j))
      (if j = 0 then (0 : ℝ) else
        (j : ℝ) * ((if j - 1 = 0 then 0 else ((j - 1 : ℕ) : ℝ) * t ^ (j - 2) * (1 - t) ^ (k - j))
          - (if j = k then 0 else ((k - j : ℕ) : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1)))) t := by
    by_cases hj0 : j = 0
    · simp only [hj0, ite_true]; exact hasDerivAt_const t (0 : ℝ)
    · simp only [hj0, ite_false]
      have hiff : (k - j = 0) ↔ (j = k) := by omega
      have hsub : j - 1 - 1 = j - 2 := by omega
      have hb : HasDerivAt (fun s : ℝ => (j : ℝ) * (s ^ (j - 1) * (1 - s) ^ (k - j)))
          ((j : ℝ) * ((if j - 1 = 0 then 0 else ((j - 1 : ℕ) : ℝ) * t ^ (j - 2) * (1 - t) ^ (k - j))
            - (if j = k then 0 else ((k - j : ℕ) : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1)))) t :=
        ((hasDerivAt_bern_gen (j - 1) (k - j) t).const_mul (j : ℝ)).congr_deriv (by
          simp only [hiff, hsub])
      exact hb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [hj0, mul_assoc])
  have h2 : HasDerivAt (fun s : ℝ =>
      if j = k then (0 : ℝ) else ((k - j : ℕ) : ℝ) * s ^ j * (1 - s) ^ (k - j - 1))
      (if j = k then (0 : ℝ) else
        ((k - j : ℕ) : ℝ) * ((if j = 0 then 0 else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))
          - (if k - j - 1 = 0 then 0 else ((k - j - 1 : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 2)))) t := by
    by_cases hjk' : j = k
    · simp only [hjk', ite_true]; exact hasDerivAt_const t (0 : ℝ)
    · simp only [hjk', ite_false]
      have hsub : k - j - 1 - 1 = k - j - 2 := by omega
      have hb : HasDerivAt (fun s : ℝ => ((k - j : ℕ) : ℝ) * (s ^ j * (1 - s) ^ (k - j - 1)))
          (((k - j : ℕ) : ℝ) * ((if j = 0 then 0 else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))
            - (if k - j - 1 = 0 then 0 else ((k - j - 1 : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 2)))) t :=
        ((hasDerivAt_bern_gen j (k - j - 1) t).const_mul ((k - j : ℕ) : ℝ)).congr_deriv (by
          simp only [hsub])
      exact hb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp [hjk', mul_assoc])
  exact (h1.fun_sub h2).const_mul (oddPsiCoeff k n j)

private lemma Gk_eq_oddPsi_of_den_pos {k q : ℕ} (hq : 3 < q) {y : ℝ}
    (hden : 0 < ((q - 3 : ℕ) : ℝ) + 3 * y) :
    Gk k q y = oddPsi k (q - 3) (3 * y / (((q - 3 : ℕ) : ℝ) + 3 * y)) := by
  set n : ℕ := q - 3
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_ne : (n : ℝ) + 3 * y ≠ 0 := hden.ne'
  have hcast : (q : ℝ) - 3 = (n : ℝ) := by
    have : q = n + 3 := by omega
    rw [this]; push_cast; ring
  have h1mt : 1 - 3 * y / ((n : ℝ) + 3 * y) = (n : ℝ) / ((n : ℝ) + 3 * y) := by
    field_simp [hden_ne]; ring
  unfold Gk Wk oddPsi oddPsiCoeff
  rw [hcast, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [h1mt, show Bk (k - j) n = ((n : ℝ)⁻¹) ^ (k - j) * Pj (k - j) (n : ℝ) by unfold Bk bk; simp]
  have hpow_d : ((n : ℝ) + 3 * y) ^ k = ((n : ℝ) + 3 * y) ^ j * ((n : ℝ) + 3 * y) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  have h3_ne : (3 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hn_ne : (n : ℝ) ^ (k - j) ≠ 0 := pow_ne_zero (k - j) hnR_pos.ne'
  rw [div_pow, div_pow, mul_pow, inv_pow, hpow_d]
  field_simp [hden_ne, h3_ne, hn_ne]

lemma Gk_eq_oddPsi {k q : ℕ} (hq : 3 < q) {x : ℝ} (hx : 0 ≤ x) :
    Gk k q x = oddPsi k (q - 3) (3 * x / (((q - 3 : ℕ) : ℝ) + 3 * x)) := by
  have hnR_pos : (0 : ℝ) < ((q - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 3)
  exact Gk_eq_oddPsi_of_den_pos hq (by linarith)

private lemma hasDerivAt_t_map (n : ℕ) (x : ℝ) (hD : 0 < (n : ℝ) + 3 * x) :
    HasDerivAt (fun y : ℝ => 3 * y / ((n : ℝ) + 3 * y))
      (3 * (n : ℝ) / ((n : ℝ) + 3 * x) ^ 2) x := by
  have hnum : HasDerivAt (fun y : ℝ => 3 * y) 3 x :=
    ((hasDerivAt_id x).const_mul (3 : ℝ)).congr_deriv (mul_one _)
  have hden : HasDerivAt (fun y : ℝ => (n : ℝ) + 3 * y) 3 x := hnum.const_add (n : ℝ)
  exact (hnum.div hden hD.ne').congr_deriv (by field_simp [hD.ne']; ring)

private lemma den_pos_ball (n : ℕ) (x : ℝ) (hD : 0 < (n : ℝ) + 3 * x) :
    ∀ y ∈ Metric.ball x (((n : ℝ) + 3 * x) / 6), 0 < (n : ℝ) + 3 * y := by
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  linarith

private lemma hasDerivAt_comp_t_map (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (hD : 0 < (n : ℝ) + 3 * x)
    (g : ℝ → ℝ) (g' : ℝ) (hg : HasDerivAt g g' (3 * x / ((n : ℝ) + 3 * x)))
    (hfeq : ∀ y : ℝ, 0 < (n : ℝ) + 3 * y → f y = g (3 * y / ((n : ℝ) + 3 * y))) :
    HasDerivAt f (g' * (3 * (n : ℝ) / ((n : ℝ) + 3 * x) ^ 2)) x := by
  have hEv : f =ᶠ[nhds x] fun y => g (3 * y / ((n : ℝ) + 3 * y)) := by
    filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < ((n : ℝ) + 3 * x) / 6)] with y hy
    exact hfeq y (den_pos_ball n x hD y hy)
  exact (hg.comp x (hasDerivAt_t_map n x hD)).congr_of_eventuallyEq hEv

private lemma hasDerivAt_t_deriv_map (n : ℕ) (x : ℝ) (hD : 0 < (n : ℝ) + 3 * x) :
    HasDerivAt (fun y : ℝ => 3 * (n : ℝ) / ((n : ℝ) + 3 * y) ^ 2)
      (-18 * (n : ℝ) / ((n : ℝ) + 3 * x) ^ 3) x := by
  have hden : HasDerivAt (fun y : ℝ => (n : ℝ) + 3 * y) 3 x :=
    (((hasDerivAt_id x).const_mul (3 : ℝ)).congr_deriv (mul_one _)).const_add (n : ℝ)
  have hden2 : HasDerivAt (fun y : ℝ => ((n : ℝ) + 3 * y) ^ 2) (6 * ((n : ℝ) + 3 * x)) x :=
    (hden.pow 2).congr_deriv (by ring)
  exact ((hasDerivAt_const x (3 * (n : ℝ))).div hden2 (pow_ne_zero 2 hD.ne')).congr_deriv
    (by field_simp [hD.ne']; ring)

private lemma hasDerivAt_of_eventuallyEq_real {f h : ℝ → ℝ} {d x : ℝ}
    (h1 : f =ᶠ[nhds x] h) (h2 : HasDerivAt h d x) : HasDerivAt f d x :=
  h2.congr_of_eventuallyEq h1

private lemma deriv_comp_t_map_eventuallyEq (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hD : 0 < (n : ℝ) + 3 * x) (g g1 : ℝ → ℝ)
    (hg : ∀ t : ℝ, HasDerivAt g (g1 t) t)
    (hfeq : ∀ y : ℝ, 0 < (n : ℝ) + 3 * y → f y = g (3 * y / ((n : ℝ) + 3 * y))) :
    deriv f =ᶠ[nhds x] fun y =>
      g1 (3 * y / ((n : ℝ) + 3 * y)) * (3 * (n : ℝ) / ((n : ℝ) + 3 * y) ^ 2) := by
  filter_upwards [Metric.ball_mem_nhds x (by linarith : 0 < ((n : ℝ) + 3 * x) / 6)] with y hy
  have hDy : 0 < (n : ℝ) + 3 * y := den_pos_ball n x hD y hy
  exact (hasDerivAt_comp_t_map f n y hDy g (g1 _) (hg _) hfeq).deriv

private lemma hasDerivAt_comp_real {g f : ℝ → ℝ} {g' f' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' (f x)) :
    HasDerivAt (fun y => g (f y)) (g' * f') x :=
  hg.comp x hf

private lemma hasDerivAt_mul_real {f g : ℝ → ℝ} {f' g' d x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hd : f' * g x + f x * g' = d) :
    HasDerivAt (fun y : ℝ => f y * g y) d x :=
  (hf.fun_mul hg).congr_deriv hd

private lemma hasDerivAt_g1_mul_t' (n : ℕ) (x : ℝ) (hD : 0 < (n : ℝ) + 3 * x)
    (g1 g2 : ℝ → ℝ) (hg1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t) :
    HasDerivAt (fun y : ℝ => g1 (3 * y / ((n : ℝ) + 3 * y)) * (3 * (n : ℝ) / ((n : ℝ) + 3 * y) ^ 2))
      (g2 (3 * x / ((n : ℝ) + 3 * x)) * (3 * (n : ℝ) / ((n : ℝ) + 3 * x) ^ 2) ^ 2
        + g1 (3 * x / ((n : ℝ) + 3 * x)) * (-18 * (n : ℝ) / ((n : ℝ) + 3 * x) ^ 3)) x :=
  hasDerivAt_mul_real
    (hasDerivAt_comp_real (hasDerivAt_t_map n x hD) (hg1 _))
    (hasDerivAt_t_deriv_map n x hD)
    (by ring)

private lemma hasDerivAt_deriv_comp_t_map (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (hD : 0 < (n : ℝ) + 3 * x)
    (g g1 g2 : ℝ → ℝ)
    (hg : ∀ t : ℝ, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t)
    (hfeq : ∀ y : ℝ, 0 < (n : ℝ) + 3 * y → f y = g (3 * y / ((n : ℝ) + 3 * y))) :
    HasDerivAt (deriv f)
      (g2 (3 * x / ((n : ℝ) + 3 * x)) * (3 * (n : ℝ) / ((n : ℝ) + 3 * x) ^ 2) ^ 2
        + g1 (3 * x / ((n : ℝ) + 3 * x)) * (-18 * (n : ℝ) / ((n : ℝ) + 3 * x) ^ 3)) x :=
  hasDerivAt_of_eventuallyEq_real
    (deriv_comp_t_map_eventuallyEq f n x hD g g1 hg hfeq)
    (hasDerivAt_g1_mul_t' n x hD g1 g2 hg1)

lemma hasDerivAt_Gk_via_oddPsi {k q : ℕ} (hq : 3 < q) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (Gk k q)
      (oddPsiDeriv k (q - 3) (3 * x / (((q - 3 : ℕ) : ℝ) + 3 * x))
        * (3 * ((q - 3 : ℕ) : ℝ) / (((q - 3 : ℕ) : ℝ) + 3 * x) ^ 2)) x := by
  have hnR_pos : (0 : ℝ) < ((q - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 3)
  exact hasDerivAt_comp_t_map (Gk k q) (q - 3) x (by linarith) (oddPsi k (q - 3)) _
    (hasDerivAt_oddPsi k (q - 3) _) (fun _ hy => Gk_eq_oddPsi_of_den_pos hq hy)

lemma hasDerivAt_deriv_Gk_via_oddPsi {k q : ℕ} (hq : 3 < q) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (deriv (Gk k q))
      (oddPsiDeriv2 k (q - 3) (3 * x / (((q - 3 : ℕ) : ℝ) + 3 * x))
          * (3 * ((q - 3 : ℕ) : ℝ) / (((q - 3 : ℕ) : ℝ) + 3 * x) ^ 2) ^ 2
        + oddPsiDeriv k (q - 3) (3 * x / (((q - 3 : ℕ) : ℝ) + 3 * x))
          * (-18 * ((q - 3 : ℕ) : ℝ) / (((q - 3 : ℕ) : ℝ) + 3 * x) ^ 3)) x := by
  have hnR_pos : (0 : ℝ) < ((q - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 3)
  exact hasDerivAt_deriv_comp_t_map (Gk k q) (q - 3) x (by linarith)
    (oddPsi k (q - 3)) (oddPsiDeriv k (q - 3)) (oddPsiDeriv2 k (q - 3))
    (hasDerivAt_oddPsi k (q - 3)) (hasDerivAt_oddPsiDeriv k (q - 3))
    (fun _ hy => Gk_eq_oddPsi_of_den_pos hq hy)

lemma deriv_Gk_eq_zero_iff_stationaryEquation {k q : ℕ} (hk : 1 ≤ k) (hq : 3 < q)
    {x : ℝ} (hx : 0 ≤ x) :
    deriv (Gk k q) x = 0 ↔ stationaryEquation k q x := by
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hqR : (3 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hD_pos : 0 < (q : ℝ) - 3 + 3 * x := by linarith
  have hD_ne : (q : ℝ) - 3 + 3 * x ≠ 0 := hD_pos.ne'
  have hWdiff : DifferentiableAt ℝ (Wk (k' + 1) q) x := by
    change DifferentiableAt ℝ (fun y : ℝ => ∑ j ∈ Finset.range (k' + 1 + 1),
      (Nat.choose (k' + 1) j : ℝ) * exWeight j * y ^ j * Pj (k' + 1 - j) ((q : ℝ) - 3)) x
    exact DifferentiableAt.fun_sum fun j _ => ((differentiableAt_pow j).const_mul _).mul_const _
  have hlin : HasDerivAt (fun y : ℝ => (q : ℝ) - 3 + 3 * y) 3 x :=
    (((hasDerivAt_id x).const_mul (3 : ℝ)).congr_deriv (mul_one _)).const_add ((q : ℝ) - 3)
  have hpow : HasDerivAt (fun y : ℝ => ((q : ℝ) - 3 + 3 * y) ^ (k' + 1))
      (3 * ((k' + 1 : ℕ) : ℝ) * ((q : ℝ) - 3 + 3 * x) ^ k') x :=
    (hlin.fun_pow (k' + 1)).congr_deriv (by simp only [Nat.add_sub_cancel]; ring)
  have hGk_deriv : deriv (Gk (k' + 1) q) x =
      (deriv (Wk (k' + 1) q) x * ((q : ℝ) - 3 + 3 * x) ^ (k' + 1)
        - Wk (k' + 1) q x * (3 * ((k' + 1 : ℕ) : ℝ) * ((q : ℝ) - 3 + 3 * x) ^ k'))
      / (((q : ℝ) - 3 + 3 * x) ^ (k' + 1)) ^ 2 :=
    (hWdiff.hasDerivAt.fun_div hpow (pow_ne_zero (k' + 1) hD_ne)).deriv
  rw [hGk_deriv, div_eq_zero_iff]
  unfold stationaryEquation
  have hnum_eq : deriv (Wk (k' + 1) q) x * ((q : ℝ) - 3 + 3 * x) ^ (k' + 1)
        - Wk (k' + 1) q x * (3 * ((k' + 1 : ℕ) : ℝ) * ((q : ℝ) - 3 + 3 * x) ^ k')
      = ((q : ℝ) - 3 + 3 * x) ^ k'
          * (((q : ℝ) - 3 + 3 * x) * deriv (Wk (k' + 1) q) x
            - 3 * ((k' + 1 : ℕ) : ℝ) * Wk (k' + 1) q x) := by rw [pow_succ]; ring
  constructor
  · rintro (h | h)
    · rw [hnum_eq] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero k' hD_ne)
    · exact absurd h (pow_ne_zero 2 (pow_ne_zero (k' + 1) hD_ne))
  · intro h; left; rw [hnum_eq, h, mul_zero]

/-! ### Section 3: Uniform derivative bounds on `[0, 1]` -/

private lemma exWeight_nonneg (j : ℕ) : 0 ≤ exWeight j := by
  unfold exWeight; split_ifs <;> positivity

private lemma exWeight_div_three_pow_le_two_thirds {j : ℕ} (hj : 2 ≤ j) :
    exWeight j / (3 : ℝ) ^ j ≤ 2 / 3 := by
  have hj0 : j ≠ 0 := by omega
  simp only [exWeight, if_neg hj0]
  have h : 3 * (j : ℝ) ≤ 2 * (3 : ℝ) ^ (j - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hpow : (3 : ℝ) ^ (m + 2 - 1) = 3 * (3 : ℝ) ^ (m + 1 - 1) := by
        have : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
        rw [this, pow_succ']
      rw [show m + 1 + 2 = m + 3 by omega, show m + 3 - 1 = m + 2 by omega,
        show (3 : ℝ) ^ (m + 2) = 3 * (3 : ℝ) ^ (m + 1) by rw [← pow_succ']]
      have ih' : 3 * ((m + 2 : ℕ) : ℝ) ≤ 2 * (3 : ℝ) ^ (m + 1) := by
        simpa [show m + 2 - 1 = m + 1 by omega] using ih
      push_cast at ih' ⊢
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [ih', hm_nn]
  have hpow : (3 : ℝ) ^ j = 3 * (3 : ℝ) ^ (j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
  rw [hpow, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma abs_Bk_sub_one_le (k n j : ℕ) (hjk : j ≤ k) (hn : 1 ≤ n) :
    |Bk (k - j) n - 1| ≤ ((Acoef k : ℝ) + (2 : ℝ) ^ Acoef k) * (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
  have hh1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have h1 := abs_Bk_sub_one_sub_Acoef_le (k - j) n hn
  have hM_le : (2 : ℝ) ^ Acoef (k - j) ≤ (2 : ℝ) ^ Acoef k := by
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [Acoef_eq_choose_two, Acoef_eq_choose_two]
    exact Nat.choose_le_choose 2 (Nat.sub_le k j)
  have hA_le : (Acoef (k - j) : ℝ) ≤ (Acoef k : ℝ) := by
    rw [Acoef_eq_choose_two, Acoef_eq_choose_two]
    exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le k j)
  have hsq : ((n : ℝ)⁻¹) ^ 2 ≤ (n : ℝ)⁻¹ := by nlinarith only [hh0, hh1]
  have heq : Bk (k - j) n - 1
      = (Bk (k - j) n - (1 - (Acoef (k - j) : ℝ) * (n : ℝ)⁻¹))
        - (Acoef (k - j) : ℝ) * (n : ℝ)⁻¹ := by ring
  rw [heq]
  have ht := abs_sub (Bk (k - j) n - (1 - (Acoef (k - j) : ℝ) * (n : ℝ)⁻¹))
    ((Acoef (k - j) : ℝ) * (n : ℝ)⁻¹)
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh0)] at ht
  have h2 : (2 : ℝ) ^ Acoef (k - j) * ((n : ℝ)⁻¹) ^ 2 ≤ (2 : ℝ) ^ Acoef k * (n : ℝ)⁻¹ :=
    mul_le_mul hM_le hsq (sq_nonneg _) (by positivity)
  have h3 : (Acoef (k - j) : ℝ) * (n : ℝ)⁻¹ ≤ (Acoef k : ℝ) * (n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right hA_le hh0
  linarith only [ht, h1, h2, h3]

private lemma abs_Bk_le_const (k n j : ℕ) (hjk : j ≤ k) (hn : 1 ≤ n) :
    |Bk (k - j) n| ≤ 1 + (Acoef k : ℝ) + (2 : ℝ) ^ Acoef k := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
  have hh1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have h1 := abs_Bk_sub_one_le k n j hjk hn
  have htr := abs_sub_abs_le_abs_sub (Bk (k - j) n) 1
  simp only [abs_one] at htr
  have hpos : 0 ≤ (Acoef k : ℝ) + (2 : ℝ) ^ Acoef k := by positivity
  have h2 : ((Acoef k : ℝ) + (2 : ℝ) ^ Acoef k) * (n : ℝ)⁻¹ ≤ (Acoef k : ℝ) + (2 : ℝ) ^ Acoef k := by
    calc _ ≤ ((Acoef k : ℝ) + (2 : ℝ) ^ Acoef k) * 1 := mul_le_mul_of_nonneg_left hh1 hpos
      _ = _ := mul_one _
  linarith only [htr, h1, h2]

private lemma split_range_012 (k : ℕ) (hk : 2 ≤ k) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), F j
      = F 0 + F 1 + F 2 + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j), F j := by
  let S := (Finset.range (k + 1)).filter (fun j => 3 ≤ j)
  have hsub : ({0, 1, 2} : Finset ℕ) ∪ S = Finset.range (k + 1) := by
    ext j; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ((rfl | rfl | rfl) | ⟨hj, _⟩) <;> omega
    · intro hj; by_cases h3 : 3 ≤ j
      · exact Or.inr ⟨hj, h3⟩
      · exact Or.inl (by omega)
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) S := by
    rw [Finset.disjoint_left]; intro j hj hS
    have h3 : 3 ≤ j := (Finset.mem_filter.mp hS).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
  have h012 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  change ∑ j ∈ Finset.range (k + 1), F j = F 0 + F 1 + F 2 + ∑ j ∈ S, F j
  rw [← hsub, Finset.sum_union hdisj,
    Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton]
  ring

noncomputable def optM (k : ℕ) : ℝ := (2 : ℝ) ^ Acoef k
noncomputable def optR (k : ℕ) : ℝ := 1 + (Acoef k : ℝ) + optM k

noncomputable def optTail1 (k : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j),
    (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k * (2 * (k : ℝ))

noncomputable def optU1 (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) * (1 + 2 * (Acoef k : ℝ) + 2 * optM k)
    + (k : ℝ) * (2 * optM k)
    + (k : ℝ) ^ 3 * optR k
    + optTail1 k

lemma optU1_nonneg {k : ℕ} (hk : 4 ≤ k) : 0 ≤ optU1 k := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM : 0 ≤ optM k := by unfold optM; positivity
  have hR : 0 ≤ optR k := by unfold optR; positivity
  have hT : 0 ≤ optTail1 k := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (exWeight_nonneg j) (by positivity))) hR) (by positivity)
  unfold optU1
  have h1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * (1 + 2 * (Acoef k : ℝ) + 2 * optM k) :=
    mul_nonneg (by nlinarith only [hkR]) (by linarith only [hM, (Nat.cast_nonneg (Acoef k) : (0 : ℝ) ≤ Acoef k)])
  have h2 : 0 ≤ (k : ℝ) * (2 * optM k) := by positivity
  have h3 : 0 ≤ (k : ℝ) ^ 3 * optR k := mul_nonneg (by positivity) hR
  linarith only [h1, h2, h3, hT]

lemma oddPsiDeriv_expansion (k n : ℕ) (hk : 4 ≤ k) (hn : 1 ≤ n)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |oddPsiDeriv k n t - (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3)|
      ≤ optU1 k * (t ^ 2 + t * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2) := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
  have h1t0 : 0 ≤ 1 - t := by linarith
  have h1t1 : 1 - t ≤ 1 := by linarith
  set Q : ℝ := t ^ 2 + t * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have h_t2 : t ^ 2 ≤ Q := by dsimp [Q]; nlinarith only [ht0, hh0]
  have h_th : t * (n : ℝ)⁻¹ ≤ Q := by dsimp [Q]; nlinarith only [ht0, hh0]
  have h_h2 : ((n : ℝ)⁻¹) ^ 2 ≤ Q := by dsimp [Q]; nlinarith only [ht0, hh0]
  have h_th2 : t * ((n : ℝ)⁻¹) ^ 2 ≤ Q := by
    have : t * ((n : ℝ)⁻¹) ^ 2 ≤ 1 * ((n : ℝ)⁻¹) ^ 2 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg _)
    linarith only [this, h_h2]
  have hM0 : 0 ≤ optM k := by unfold optM; positivity
  have hA0 : 0 ≤ (Acoef k : ℝ) := Nat.cast_nonneg _
  have hR0 : 0 ≤ optR k := by unfold optR; linarith
  have hK0 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hkR]
  have hA_mono : ∀ j ≤ k, (Acoef (k - j) : ℝ) ≤ (Acoef k : ℝ) := fun j _ => by
    rw [Acoef_eq_choose_two, Acoef_eq_choose_two]; exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le k j)
  have hBk_err : ∀ j ≤ k, |Bk (k - j) n - (1 - (Acoef (k - j) : ℝ) * (n : ℝ)⁻¹)|
      ≤ optM k * ((n : ℝ)⁻¹) ^ 2 := fun j _ => by
    refine (abs_Bk_sub_one_sub_Acoef_le (k - j) n hn).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold optM; apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [Acoef_eq_choose_two, Acoef_eq_choose_two]; exact Nat.choose_le_choose 2 (Nat.sub_le k j)
  have hBk_abs : ∀ j ≤ k, |Bk (k - j) n| ≤ optR k := fun j hj => abs_Bk_le_const k n j hj hn
  have hA_diff : (Acoef k : ℝ) = (Acoef (k - 1) : ℝ) + ((k : ℝ) - 1) := by
    have h1 : Acoef k = Acoef (k - 1) + (k - 1) := by
      rw [Acoef_eq_choose_two, Acoef_eq_choose_two]
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.choose_succ_succ]; simp [Nat.choose_one_right, Nat.add_comm]
    have h2 : (Acoef k : ℝ) = (Acoef (k - 1) : ℝ) + ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega)] at h2; simp at h2; exact h2
  -- Split sum
  unfold oddPsiDeriv
  rw [split_range_012 k (by omega)]
  have hc0 : oddPsiCoeff k n 0 = Bk k n := by simp [oddPsiCoeff, exWeight]
  have hc1 : oddPsiCoeff k n 1 = (k : ℝ) * Bk (k - 1) n := by simp [oddPsiCoeff, exWeight]
  have hc2 : oddPsiCoeff k n 2 = ((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n := by
    unfold oddPsiCoeff
    rw [cast_choose_two_eq k (by omega), show exWeight 2 = 6 by norm_num [exWeight]]
    ring
  have hd0 : bernD1 k 0 t = -(k : ℝ) * (1 - t) ^ (k - 1) := by
    unfold bernD1; simp [show (0 : ℕ) ≠ k by omega]
  have hd1 : bernD1 k 1 t = (1 - t) ^ (k - 1) - ((k : ℝ) - 1) * t * (1 - t) ^ (k - 2) := by
    unfold bernD1
    simp [show (1 : ℕ) ≠ k by omega, show k - 1 - 1 = k - 2 by omega, Nat.cast_sub (by omega : 1 ≤ k)]
  have hd2 : bernD1 k 2 t = 2 * t * (1 - t) ^ (k - 2) - ((k : ℝ) - 2) * t ^ 2 * (1 - t) ^ (k - 3) := by
    unfold bernD1
    simp [show (2 : ℕ) ≠ k by omega, show k - 2 - 1 = k - 3 by omega, Nat.cast_sub (by omega : 2 ≤ k)]
  have h1t_pow : (1 - t) ^ (k - 1) = (1 - t) ^ (k - 2) * (1 - t) := by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  set e0 := Bk k n - (1 - (Acoef k : ℝ) * (n : ℝ)⁻¹)
  set e1 := Bk (k - 1) n - (1 - (Acoef (k - 1) : ℝ) * (n : ℝ)⁻¹)
  set e2 := Bk (k - 2) n - (1 - (Acoef (k - 2) : ℝ) * (n : ℝ)⁻¹)
  have he0 : |e0| ≤ optM k * ((n : ℝ)⁻¹) ^ 2 := by simpa using hBk_err 0 (by omega)
  have he1 : |e1| ≤ optM k * ((n : ℝ)⁻¹) ^ 2 := hBk_err 1 (by omega)
  have he2 : |e2| ≤ optM k * ((n : ℝ)⁻¹) ^ 2 := hBk_err 2 (by omega)
  -- Bound main part (j = 0, 1, 2)
  have hmain_eq : oddPsiCoeff k n 0 * bernD1 k 0 t + oddPsiCoeff k n 1 * bernD1 k 1 t
        + oddPsiCoeff k n 2 * bernD1 k 2 t
        - (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3)
      = (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * (n : ℝ)⁻¹)
          * (-1 + (Acoef (k - 1) : ℝ) - (2 / 3 : ℝ) * (Acoef (k - 2) : ℝ))
        + (k : ℝ) * (1 - t) ^ (k - 1) * (e1 - e0)
        + (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * ((2 / 3 : ℝ) * e2 - e1))
        - ((k : ℝ) * ((k : ℝ) - 1) / 3) * ((k : ℝ) - 2) * Bk (k - 2) n * t ^ 2 * (1 - t) ^ (k - 3) := by
    rw [hc0, hc1, hc2, hd0, hd1, hd2, h1t_pow]
    have hB0 : Bk k n = 1 - (Acoef k : ℝ) * (n : ℝ)⁻¹ + e0 := by dsimp [e0]; ring
    have hB1 : Bk (k - 1) n = 1 - (Acoef (k - 1) : ℝ) * (n : ℝ)⁻¹ + e1 := by dsimp [e1]; ring
    have hB2 : Bk (k - 2) n = 1 - (Acoef (k - 2) : ℝ) * (n : ℝ)⁻¹ + e2 := by dsimp [e2]; ring
    have hrew2 : ((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n
          * (2 * t * (1 - t) ^ (k - 2) - ((k : ℝ) - 2) * t ^ 2 * (1 - t) ^ (k - 3))
        = ((k : ℝ) * ((k : ℝ) - 1) / 3) * (1 - (Acoef (k - 2) : ℝ) * (n : ℝ)⁻¹ + e2)
            * (2 * t * (1 - t) ^ (k - 2))
          - ((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n
            * (((k : ℝ) - 2) * t ^ 2 * (1 - t) ^ (k - 3)) := by rw [← hB2]; ring
    rw [hrew2, hB0, hB1, hA_diff]; ring
  have hmain_bd : |oddPsiCoeff k n 0 * bernD1 k 0 t + oddPsiCoeff k n 1 * bernD1 k 1 t
        + oddPsiCoeff k n 2 * bernD1 k 2 t
        - (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3)|
      ≤ (optU1 k - optTail1 k) * Q := by
    rw [hmain_eq]
    have h1p1 : (1 - t) ^ (k - 1) ≤ 1 := pow_le_one₀ h1t0 h1t1
    have h1p2 : (1 - t) ^ (k - 2) ≤ 1 := pow_le_one₀ h1t0 h1t1
    have h1p3 : (1 - t) ^ (k - 3) ≤ 1 := pow_le_one₀ h1t0 h1t1
    have s1 : |(k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * (n : ℝ)⁻¹)
          * (-1 + (Acoef (k - 1) : ℝ) - (2 / 3 : ℝ) * (Acoef (k - 2) : ℝ))|
        ≤ (k : ℝ) * ((k : ℝ) - 1) * (1 + 2 * (Acoef k : ℝ)) * Q := by
      have ha : |-1 + (Acoef (k - 1) : ℝ) - (2 / 3 : ℝ) * (Acoef (k - 2) : ℝ)|
          ≤ 1 + 2 * (Acoef k : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hA_mono 1 (by omega), hA_mono 2 (by omega),
          (Nat.cast_nonneg (Acoef (k - 1)) : (0 : ℝ) ≤ Acoef (k - 1)),
          (Nat.cast_nonneg (Acoef (k - 2)) : (0 : ℝ) ≤ Acoef (k - 2))]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hK0, abs_of_nonneg (pow_nonneg h1t0 _),
        abs_of_nonneg (mul_nonneg ht0 hh0)]
      calc _ ≤ (k : ℝ) * ((k : ℝ) - 1) * 1 * Q * (1 + 2 * (Acoef k : ℝ)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1p2 hK0) h_th
              (mul_nonneg ht0 hh0) (mul_nonneg hK0 zero_le_one)) ha (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have s2 : |(k : ℝ) * (1 - t) ^ (k - 1) * (e1 - e0)| ≤ (k : ℝ) * (2 * optM k) * Q := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (pow_nonneg h1t0 _)]
      have he : |e1 - e0| ≤ 2 * optM k * ((n : ℝ)⁻¹) ^ 2 := by
        have := abs_sub e1 e0; linarith only [this, he0, he1]
      calc _ ≤ (k : ℝ) * 1 * (2 * optM k * Q) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1p1 (Nat.cast_nonneg k))
              (he.trans (mul_le_mul_of_nonneg_left h_h2 (by linarith only [hM0])))
              (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have s3 : |(k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * ((2 / 3 : ℝ) * e2 - e1))|
        ≤ (k : ℝ) * ((k : ℝ) - 1) * (2 * optM k) * Q := by
      have hpos3 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) :=
        mul_nonneg hK0 (pow_nonneg h1t0 _)
      rw [show (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * ((2 / 3 : ℝ) * e2 - e1))
          = ((k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2)) * (t * ((2 / 3 : ℝ) * e2 - e1)) by ring,
        abs_mul, abs_of_nonneg hpos3, abs_mul, abs_of_nonneg ht0]
      have he : |(2 / 3 : ℝ) * e2 - e1| ≤ 2 * optM k * ((n : ℝ)⁻¹) ^ 2 := by
        have t1 := abs_sub ((2 / 3 : ℝ) * e2) e1
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)] at t1
        have hpos : 0 ≤ optM k * ((n : ℝ)⁻¹) ^ 2 := mul_nonneg hM0 (sq_nonneg _)
        linarith only [t1, he1, he2, hpos]
      calc _ ≤ (k : ℝ) * ((k : ℝ) - 1) * 1 * (2 * optM k * Q) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h1p2 hK0) _ (by positivity) (by positivity)
            calc t * |(2 / 3 : ℝ) * e2 - e1| ≤ t * (2 * optM k * ((n : ℝ)⁻¹) ^ 2) :=
                  mul_le_mul_of_nonneg_left he ht0
              _ = 2 * optM k * (t * ((n : ℝ)⁻¹) ^ 2) := by ring
              _ ≤ 2 * optM k * Q := mul_le_mul_of_nonneg_left h_th2 (by linarith only [hM0])
        _ = _ := by ring
    have s4 : |((k : ℝ) * ((k : ℝ) - 1) / 3) * ((k : ℝ) - 2) * Bk (k - 2) n * t ^ 2 * (1 - t) ^ (k - 3)|
        ≤ (k : ℝ) ^ 3 * optR k * Q := by
      have hpos4 : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 3) * ((k : ℝ) - 2) :=
        mul_nonneg (by linarith only [hK0]) (by linarith only [hkR])
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpos4,
        abs_of_nonneg (sq_nonneg t), abs_of_nonneg (pow_nonneg h1t0 _)]
      have hcoef : ((k : ℝ) * ((k : ℝ) - 1) / 3) * ((k : ℝ) - 2) ≤ (k : ℝ) ^ 3 := by
        have h1 : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
        have h2 : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) ≤ (k : ℝ) ^ 3 := by
          calc _ ≤ (k : ℝ) ^ 2 * (k : ℝ) := mul_le_mul h1 (by linarith only [hkR]) (by linarith only [hkR]) (sq_nonneg _)
            _ = (k : ℝ) ^ 3 := by ring
        linarith only [h2, hpos4]
      calc _ ≤ (k : ℝ) ^ 3 * optR k * Q * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul hcoef (hBk_abs 2 (by omega)) (abs_nonneg _) (by positivity))
              h_t2 (sq_nonneg _) (by positivity)) h1p3 (pow_nonneg h1t0 _) (by positivity)
        _ = _ := mul_one _
    have htri1 := abs_sub
      ((k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * (n : ℝ)⁻¹)
          * (-1 + (Acoef (k - 1) : ℝ) - (2 / 3 : ℝ) * (Acoef (k - 2) : ℝ))
        + (k : ℝ) * (1 - t) ^ (k - 1) * (e1 - e0)
        + (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * ((2 / 3 : ℝ) * e2 - e1)))
      (((k : ℝ) * ((k : ℝ) - 1) / 3) * ((k : ℝ) - 2) * Bk (k - 2) n * t ^ 2 * (1 - t) ^ (k - 3))
    have htri2 := abs_add_le
      ((k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * (n : ℝ)⁻¹)
          * (-1 + (Acoef (k - 1) : ℝ) - (2 / 3 : ℝ) * (Acoef (k - 2) : ℝ))
        + (k : ℝ) * (1 - t) ^ (k - 1) * (e1 - e0))
      ((k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * ((2 / 3 : ℝ) * e2 - e1)))
    have htri3 := abs_add_le
      ((k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * (t * (n : ℝ)⁻¹)
          * (-1 + (Acoef (k - 1) : ℝ) - (2 / 3 : ℝ) * (Acoef (k - 2) : ℝ)))
      ((k : ℝ) * (1 - t) ^ (k - 1) * (e1 - e0))
    have hsum_eq : (optU1 k - optTail1 k) * Q
        = (k : ℝ) * ((k : ℝ) - 1) * (1 + 2 * (Acoef k : ℝ)) * Q
          + (k : ℝ) * (2 * optM k) * Q
          + (k : ℝ) * ((k : ℝ) - 1) * (2 * optM k) * Q
          + (k : ℝ) ^ 3 * optR k * Q := by unfold optU1; ring
    linarith only [htri1, htri2, htri3, s1, s2, s3, s4, hsum_eq]
  -- Bound tail (j ≥ 3)
  have htail_bd : |∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j),
      oddPsiCoeff k n j * bernD1 k j t| ≤ optTail1 k * Q := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc _ ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j),
              (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k * (2 * (k : ℝ)) * t ^ 2 := by
          apply Finset.sum_le_sum; intro j hj
          have hP := Finset.mem_filter.mp hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hP.1)
          have hj3 : 3 ≤ j := hP.2
          have hcw_nn : 0 ≤ (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) :=
            mul_nonneg (Nat.cast_nonneg _) (div_nonneg (exWeight_nonneg j) (by positivity))
          have hc_bd : |oddPsiCoeff k n j| ≤ (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k := by
            unfold oddPsiCoeff; rw [abs_mul, abs_of_nonneg hcw_nn]
            exact mul_le_mul_of_nonneg_left (hBk_abs j hjk) hcw_nn
          have hd_bd : |bernD1 k j t| ≤ (2 * (k : ℝ)) * t ^ 2 := by
            unfold bernD1
            have hb1 : |if j = 0 then (0 : ℝ) else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j)|
                ≤ (k : ℝ) * t ^ 2 := by
              rw [if_neg (by omega : j ≠ 0), abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg ht0 _)) (pow_nonneg h1t0 _))]
              exact (mul_le_mul (mul_le_mul (by exact_mod_cast hjk)
                (pow_le_pow_of_le_one ht0 ht1 (by omega : 2 ≤ j - 1)) (pow_nonneg ht0 _) (Nat.cast_nonneg k))
                (pow_le_one₀ h1t0 h1t1) (pow_nonneg h1t0 _) (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t))).trans_eq (mul_one _)
            have hb2 : |if j = k then (0 : ℝ) else ((k - j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 1)|
                ≤ (k : ℝ) * t ^ 2 := by
              split_ifs
              · simp; exact mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)
              · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)) (pow_nonneg h1t0 _))]
                exact (mul_le_mul (mul_le_mul (by exact_mod_cast Nat.sub_le k j)
                  (pow_le_pow_of_le_one ht0 ht1 (by omega : 2 ≤ j)) (pow_nonneg ht0 _) (Nat.cast_nonneg k))
                  (pow_le_one₀ h1t0 h1t1) (pow_nonneg h1t0 _) (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t))).trans_eq (mul_one _)
            have hs := abs_sub
              (if j = 0 then (0 : ℝ) else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j))
              (if j = k then (0 : ℝ) else ((k - j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 1))
            linarith only [hs, hb1, hb2]
          rw [abs_mul]
          calc |oddPsiCoeff k n j| * |bernD1 k j t|
              ≤ ((Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k) * ((2 * (k : ℝ)) * t ^ 2) :=
                mul_le_mul hc_bd hd_bd (abs_nonneg _) (mul_nonneg hcw_nn hR0)
            _ = (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k * (2 * (k : ℝ)) * t ^ 2 := by ring
      _ = optTail1 k * t ^ 2 := by unfold optTail1; rw [Finset.sum_mul]
      _ ≤ optTail1 k * Q := mul_le_mul_of_nonneg_left h_t2 (Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg (exWeight_nonneg j) (by positivity))) hR0) (by positivity))
  have hrew : (oddPsiCoeff k n 0 * bernD1 k 0 t + oddPsiCoeff k n 1 * bernD1 k 1 t
        + oddPsiCoeff k n 2 * bernD1 k 2 t
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j), oddPsiCoeff k n j * bernD1 k j t)
        - (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3)
      = (oddPsiCoeff k n 0 * bernD1 k 0 t + oddPsiCoeff k n 1 * bernD1 k 1 t
          + oddPsiCoeff k n 2 * bernD1 k 2 t
          - (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3))
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j), oddPsiCoeff k n j * bernD1 k j t := by ring
  rw [hrew]
  have ht := abs_add_le
    (oddPsiCoeff k n 0 * bernD1 k 0 t + oddPsiCoeff k n 1 * bernD1 k 1 t
      + oddPsiCoeff k n 2 * bernD1 k 2 t
      - (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3))
    (∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j), oddPsiCoeff k n j * bernD1 k j t)
  linarith only [ht, hmain_bd, htail_bd]

noncomputable def optTail2 (k : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j),
    (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k * (4 * (k : ℝ) ^ 2)

noncomputable def optU2 (k : ℕ) : ℝ :=
  4 * (k : ℝ) ^ 4 * optR k + optTail2 k

lemma optU2_nonneg (k : ℕ) : 0 ≤ optU2 k := by
  have hR : 0 ≤ optR k := by unfold optR optM; positivity
  have hT : 0 ≤ optTail2 k := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (exWeight_nonneg j) (by positivity))) hR) (by positivity)
  unfold optU2
  exact add_nonneg (mul_nonneg (by positivity) hR) hT

lemma oddPsiDeriv2_expansion (k n : ℕ) (hk : 4 ≤ k) (hn : 1 ≤ n)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |oddPsiDeriv2 k n t - (-((k : ℝ) * ((k : ℝ) - 1) / 3) * (1 - t) ^ (k - 2))|
      ≤ optU2 k * (t + (n : ℝ)⁻¹) := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
  have h1t0 : 0 ≤ 1 - t := by linarith
  have h1t1 : 1 - t ≤ 1 := by linarith
  set S : ℝ := t + (n : ℝ)⁻¹
  have hR0 : 0 ≤ optR k := by unfold optR optM; positivity
  have hAM0 : 0 ≤ (Acoef k : ℝ) + optM k := by unfold optM; positivity
  have hAM_le : (Acoef k : ℝ) + optM k ≤ optR k := by unfold optR; linarith
  have hK0 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hkR]
  have hBk_err : ∀ j ≤ k, |Bk (k - j) n - 1| ≤ ((Acoef k : ℝ) + optM k) * (n : ℝ)⁻¹ :=
    fun j hj => abs_Bk_sub_one_le k n j hj hn
  have hBk_abs : ∀ j ≤ k, |Bk (k - j) n| ≤ optR k := fun j hj => abs_Bk_le_const k n j hj hn
  unfold oddPsiDeriv2
  rw [split_range_012 k (by omega)]
  have hc0 : oddPsiCoeff k n 0 = Bk k n := by simp [oddPsiCoeff, exWeight]
  have hc1 : oddPsiCoeff k n 1 = (k : ℝ) * Bk (k - 1) n := by simp [oddPsiCoeff, exWeight]
  have hc2 : oddPsiCoeff k n 2 = ((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n := by
    unfold oddPsiCoeff
    rw [cast_choose_two_eq k (by omega), show exWeight 2 = 6 by norm_num [exWeight]]
    ring
  have hd0 : bernD2 k 0 t = (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2) := by
    unfold bernD2
    simp [show (0 : ℕ) ≠ k by omega, show k - 1 ≠ 0 by omega,
      Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hd1 : bernD2 k 1 t = -2 * ((k : ℝ) - 1) * (1 - t) ^ (k - 2)
      + ((k : ℝ) - 1) * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3) := by
    unfold bernD2
    simp [show (1 : ℕ) ≠ k by omega, show k - 1 - 1 = k - 2 by omega,
      show k - 2 ≠ 0 by omega, show k - 1 - 2 = k - 3 by omega,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
    ring
  have hd2 : bernD2 k 2 t = 2 * (1 - t) ^ (k - 2)
      - 4 * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3)
      + (if k - 3 = 0 then 0 else ((k : ℝ) - 2) * ((k : ℝ) - 3) * t ^ 2 * (1 - t) ^ (k - 4)) := by
    unfold bernD2
    simp [show (2 : ℕ) ≠ k by omega, show k - 2 - 1 = k - 3 by omega,
      show k - 2 - 2 = k - 4 by omega,
      Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 3 ≤ k)]
    split_ifs <;> ring
  have hmain_eq : oddPsiCoeff k n 0 * bernD2 k 0 t + oddPsiCoeff k n 1 * bernD2 k 1 t
        + oddPsiCoeff k n 2 * bernD2 k 2 t
        - (-((k : ℝ) * ((k : ℝ) - 1) / 3) * (1 - t) ^ (k - 2))
      = (k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2)
          * ((Bk k n - 1) - 2 * (Bk (k - 1) n - 1) + (2 / 3 : ℝ) * (Bk (k - 2) n - 1))
        + (k : ℝ) * Bk (k - 1) n * (((k : ℝ) - 1) * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3))
        - ((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n * (4 * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3))
        + ((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n
            * (if k - 3 = 0 then 0 else ((k : ℝ) - 2) * ((k : ℝ) - 3) * t ^ 2 * (1 - t) ^ (k - 4)) := by
    rw [hc0, hc1, hc2, hd0, hd1, hd2]; ring
  have hmain_bd : |oddPsiCoeff k n 0 * bernD2 k 0 t + oddPsiCoeff k n 1 * bernD2 k 1 t
        + oddPsiCoeff k n 2 * bernD2 k 2 t
        - (-((k : ℝ) * ((k : ℝ) - 1) / 3) * (1 - t) ^ (k - 2))|
      ≤ 4 * (k : ℝ) ^ 4 * optR k * S := by
    rw [hmain_eq]
    have h1p2 : (1 - t) ^ (k - 2) ≤ 1 := pow_le_one₀ h1t0 h1t1
    have h1p3 : (1 - t) ^ (k - 3) ≤ 1 := pow_le_one₀ h1t0 h1t1
    have hK_le : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
    have s1 : |(k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2)
          * ((Bk k n - 1) - 2 * (Bk (k - 1) n - 1) + (2 / 3 : ℝ) * (Bk (k - 2) n - 1))|
        ≤ 4 * (k : ℝ) ^ 2 * optR k * (n : ℝ)⁻¹ := by
      have hB0 : |Bk k n - 1| ≤ ((Acoef k : ℝ) + optM k) * (n : ℝ)⁻¹ := by simpa using hBk_err 0 (by omega)
      have hB1 := hBk_err 1 (by omega)
      have hB2 := hBk_err 2 (by omega)
      have hc : |(Bk k n - 1) - 2 * (Bk (k - 1) n - 1) + (2 / 3 : ℝ) * (Bk (k - 2) n - 1)|
          ≤ 4 * optR k * (n : ℝ)⁻¹ := by
        have t1 := abs_add_le ((Bk k n - 1) - 2 * (Bk (k - 1) n - 1)) ((2 / 3 : ℝ) * (Bk (k - 2) n - 1))
        have t2 := abs_sub (Bk k n - 1) (2 * (Bk (k - 1) n - 1))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)] at t1
        have h1 := mul_le_mul_of_nonneg_right hAM_le hh0
        linarith only [t1, t2, hB0, hB1, hB2, h1, mul_nonneg hR0 hh0]
      rw [abs_mul, abs_mul, abs_of_nonneg hK0, abs_of_nonneg (pow_nonneg h1t0 _)]
      calc _ ≤ (k : ℝ) ^ 2 * 1 * (4 * optR k * (n : ℝ)⁻¹) :=
            mul_le_mul (mul_le_mul hK_le h1p2 (pow_nonneg h1t0 _) (sq_nonneg _))
              hc (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have s2 : |(k : ℝ) * Bk (k - 1) n * (((k : ℝ) - 1) * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3))|
        ≤ (k : ℝ) ^ 3 * optR k * t := by
      have hpos2 : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3) :=
        mul_nonneg (mul_nonneg (by nlinarith only [hkR]) ht0) (pow_nonneg h1t0 _)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg hpos2]
      have hkk : ((k : ℝ) - 1) * ((k : ℝ) - 2) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
      calc _ ≤ (k : ℝ) * optR k * ((k : ℝ) ^ 2 * t * 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hBk_abs 1 (by omega)) (Nat.cast_nonneg k))
              (mul_le_mul (mul_le_mul_of_nonneg_right hkk ht0) h1p3 (pow_nonneg h1t0 _) (by positivity))
              hpos2 (by positivity)
        _ = _ := by ring
    have s3 : |((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n * (4 * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3))|
        ≤ 2 * (k : ℝ) ^ 3 * optR k * t := by
      have hpos3 : 0 ≤ 4 * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3) :=
        mul_nonneg (mul_nonneg (by linarith only [hkR]) ht0) (pow_nonneg h1t0 _)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 3), abs_of_nonneg hpos3]
      calc _ ≤ ((k : ℝ) ^ 2 / 3) * optR k * (4 * (k : ℝ) * t * 1) :=
            mul_le_mul (mul_le_mul (by linarith only [hK_le]) (hBk_abs 2 (by omega)) (abs_nonneg _) (by positivity))
              (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hkR]) ht0) h1p3 (pow_nonneg h1t0 _) (by positivity))
              hpos3 (by positivity)
        _ = (4 / 3 : ℝ) * ((k : ℝ) ^ 3 * optR k * t) := by ring
        _ ≤ 2 * (k : ℝ) ^ 3 * optR k * t := by
            have : 0 ≤ (k : ℝ) ^ 3 * optR k * t := by positivity
            linarith only [this]
    have s4 : |((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n
          * (if k - 3 = 0 then 0 else ((k : ℝ) - 2) * ((k : ℝ) - 3) * t ^ 2 * (1 - t) ^ (k - 4))|
        ≤ (k : ℝ) ^ 4 * optR k * t := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 3)]
      have hif : |if k - 3 = 0 then (0 : ℝ) else
            ((k : ℝ) - 2) * ((k : ℝ) - 3) * t ^ 2 * (1 - t) ^ (k - 4)| ≤ (k : ℝ) ^ 2 * t := by
        split_ifs
        · simp; positivity
        · have hpos4 : 0 ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) * t ^ 2 * (1 - t) ^ (k - 4) :=
            mul_nonneg (mul_nonneg (by nlinarith only [hkR]) (sq_nonneg t)) (pow_nonneg h1t0 _)
          rw [abs_of_nonneg hpos4]
          have h1 : t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
          have hkk : ((k : ℝ) - 2) * ((k : ℝ) - 3) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
          exact (mul_le_mul (mul_le_mul hkk h1 (sq_nonneg t) (sq_nonneg _))
            (pow_le_one₀ h1t0 h1t1) (pow_nonneg h1t0 _) (by positivity)).trans_eq (mul_one _)
      calc _ ≤ (k : ℝ) ^ 2 * optR k * ((k : ℝ) ^ 2 * t) :=
            mul_le_mul (mul_le_mul (by linarith only [hK_le, hK0]) (hBk_abs 2 (by omega)) (abs_nonneg _) (by positivity))
              hif (abs_nonneg _) (by positivity)
        _ = (k : ℝ) ^ 4 * optR k * t := by ring
    have t1 := abs_add_le
      ((k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2)
          * ((Bk k n - 1) - 2 * (Bk (k - 1) n - 1) + (2 / 3 : ℝ) * (Bk (k - 2) n - 1))
        + (k : ℝ) * Bk (k - 1) n * (((k : ℝ) - 1) * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3))
        - ((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n * (4 * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3)))
      (((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n
          * (if k - 3 = 0 then 0 else ((k : ℝ) - 2) * ((k : ℝ) - 3) * t ^ 2 * (1 - t) ^ (k - 4)))
    have t2 := abs_sub
      ((k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2)
          * ((Bk k n - 1) - 2 * (Bk (k - 1) n - 1) + (2 / 3 : ℝ) * (Bk (k - 2) n - 1))
        + (k : ℝ) * Bk (k - 1) n * (((k : ℝ) - 1) * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3)))
      (((k : ℝ) * ((k : ℝ) - 1) / 3) * Bk (k - 2) n * (4 * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3)))
    have t3 := abs_add_le
      ((k : ℝ) * ((k : ℝ) - 1) * (1 - t) ^ (k - 2)
          * ((Bk k n - 1) - 2 * (Bk (k - 1) n - 1) + (2 / 3 : ℝ) * (Bk (k - 2) n - 1)))
      ((k : ℝ) * Bk (k - 1) n * (((k : ℝ) - 1) * ((k : ℝ) - 2) * t * (1 - t) ^ (k - 3)))
    have h24 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
      have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hkR]
      calc (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = (k : ℝ) ^ 4 := by ring
    have h34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
      have : (k : ℝ) ^ 4 = (k : ℝ) * (k : ℝ) ^ 3 := by ring
      nlinarith only [hkR, this, pow_nonneg (by linarith only [hkR] : (0 : ℝ) ≤ k) 3]
    have hp1 : 4 * (k : ℝ) ^ 2 * optR k * (n : ℝ)⁻¹ ≤ 4 * (k : ℝ) ^ 4 * optR k * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h24]) hR0) hh0
    have hp2 : (k : ℝ) ^ 3 * optR k * t ≤ (k : ℝ) ^ 4 * optR k * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h34 hR0) ht0
    have hS_eq : 4 * (k : ℝ) ^ 4 * optR k * S
        = 4 * (k : ℝ) ^ 4 * optR k * t + 4 * (k : ℝ) ^ 4 * optR k * (n : ℝ)⁻¹ := by dsimp [S]; ring
    linarith only [t1, t2, t3, s1, s2, s3, s4, hp1, hp2, hS_eq]
  have htail_bd : |∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j),
      oddPsiCoeff k n j * bernD2 k j t| ≤ optTail2 k * S := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc _ ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j),
              (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k * (4 * (k : ℝ) ^ 2) * t := by
          apply Finset.sum_le_sum; intro j hj
          have hP := Finset.mem_filter.mp hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hP.1)
          have hj3 : 3 ≤ j := hP.2
          have hcw_nn : 0 ≤ (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) :=
            mul_nonneg (Nat.cast_nonneg _) (div_nonneg (exWeight_nonneg j) (by positivity))
          have hc_bd : |oddPsiCoeff k n j| ≤ (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k := by
            unfold oddPsiCoeff; rw [abs_mul, abs_of_nonneg hcw_nn]
            exact mul_le_mul_of_nonneg_left (hBk_abs j hjk) hcw_nn
          have hd_bd : |bernD2 k j t| ≤ 4 * (k : ℝ) ^ 2 * t := by
            unfold bernD2
            have ha1 : |if j - 1 = 0 then (0 : ℝ) else
                  ((j - 1 : ℕ) : ℝ) * t ^ (j - 2) * (1 - t) ^ (k - j)| ≤ (k : ℝ) * t := by
              rw [if_neg (by omega : j - 1 ≠ 0), abs_of_nonneg (by positivity)]
              exact (mul_le_mul (mul_le_mul (by exact_mod_cast (by omega : j - 1 ≤ k))
                (by simpa using pow_le_pow_of_le_one ht0 ht1 (by omega : 1 ≤ j - 2)) (by positivity) (Nat.cast_nonneg k))
                (pow_le_one₀ h1t0 h1t1) (by positivity) (by positivity)).trans_eq (mul_one _)
            have ha2 : |if j = k then (0 : ℝ) else
                  ((k - j : ℕ) : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1)| ≤ (k : ℝ) * t := by
              split_ifs
              · simp; positivity
              · rw [abs_of_nonneg (by positivity)]
                exact (mul_le_mul (mul_le_mul (by exact_mod_cast Nat.sub_le k j)
                  (by simpa using pow_le_pow_of_le_one ht0 ht1 (by omega : 1 ≤ j - 1)) (by positivity) (Nat.cast_nonneg k))
                  (pow_le_one₀ h1t0 h1t1) (by positivity) (by positivity)).trans_eq (mul_one _)
            have ha3 : |if j = 0 then (0 : ℝ) else
                  (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1)| ≤ (k : ℝ) * t := by
              rw [if_neg (by omega : j ≠ 0), abs_of_nonneg (by positivity)]
              exact (mul_le_mul (mul_le_mul (by exact_mod_cast hjk)
                (by simpa using pow_le_pow_of_le_one ht0 ht1 (by omega : 1 ≤ j - 1)) (by positivity) (Nat.cast_nonneg k))
                (pow_le_one₀ h1t0 h1t1) (by positivity) (by positivity)).trans_eq (mul_one _)
            have ha4 : |if k - j - 1 = 0 then (0 : ℝ) else
                  ((k - j - 1 : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 2)| ≤ (k : ℝ) * t := by
              split_ifs
              · simp; positivity
              · rw [abs_of_nonneg (by positivity)]
                exact (mul_le_mul (mul_le_mul (by exact_mod_cast (by omega : k - j - 1 ≤ k))
                  (by simpa using pow_le_pow_of_le_one ht0 ht1 (by omega : 1 ≤ j)) (by positivity) (Nat.cast_nonneg k))
                  (pow_le_one₀ h1t0 h1t1) (by positivity) (by positivity)).trans_eq (mul_one _)
            have hleft : |if j = 0 then (0 : ℝ) else (j : ℝ) *
                  ((if j - 1 = 0 then 0 else ((j - 1 : ℕ) : ℝ) * t ^ (j - 2) * (1 - t) ^ (k - j))
                    - (if j = k then 0 else ((k - j : ℕ) : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1)))|
                ≤ 2 * (k : ℝ) ^ 2 * t := by
              rw [if_neg (by omega : j ≠ 0), abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
              have hs := abs_sub
                (if j - 1 = 0 then (0 : ℝ) else ((j - 1 : ℕ) : ℝ) * t ^ (j - 2) * (1 - t) ^ (k - j))
                (if j = k then (0 : ℝ) else ((k - j : ℕ) : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))
              have hsum : |(if j - 1 = 0 then (0 : ℝ) else ((j - 1 : ℕ) : ℝ) * t ^ (j - 2) * (1 - t) ^ (k - j))
                    - (if j = k then (0 : ℝ) else ((k - j : ℕ) : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))|
                  ≤ 2 * ((k : ℝ) * t) := by linarith only [hs, ha1, ha2]
              calc _ ≤ (k : ℝ) * (2 * ((k : ℝ) * t)) :=
                    mul_le_mul (by exact_mod_cast hjk) hsum (abs_nonneg _) (Nat.cast_nonneg k)
                _ = 2 * (k : ℝ) ^ 2 * t := by ring
            have hright : |if j = k then (0 : ℝ) else ((k - j : ℕ) : ℝ) *
                  ((if j = 0 then 0 else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))
                    - (if k - j - 1 = 0 then 0 else ((k - j - 1 : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 2)))|
                ≤ 2 * (k : ℝ) ^ 2 * t := by
              by_cases hjk' : j = k
              · simp [hjk']; positivity
              · rw [if_neg hjk', abs_mul, abs_of_nonneg (Nat.cast_nonneg (k - j))]
                have hs := abs_sub
                  (if j = 0 then (0 : ℝ) else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))
                  (if k - j - 1 = 0 then (0 : ℝ) else ((k - j - 1 : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 2))
                have hsum : |(if j = 0 then (0 : ℝ) else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))
                      - (if k - j - 1 = 0 then (0 : ℝ) else ((k - j - 1 : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 2))|
                    ≤ 2 * ((k : ℝ) * t) := by linarith only [hs, ha3, ha4]
                calc _ ≤ (k : ℝ) * (2 * ((k : ℝ) * t)) :=
                      mul_le_mul (by exact_mod_cast Nat.sub_le k j) hsum (abs_nonneg _) (Nat.cast_nonneg k)
                  _ = 2 * (k : ℝ) ^ 2 * t := by ring
            have htot := abs_sub
              (if j = 0 then (0 : ℝ) else (j : ℝ) *
                ((if j - 1 = 0 then 0 else ((j - 1 : ℕ) : ℝ) * t ^ (j - 2) * (1 - t) ^ (k - j))
                  - (if j = k then 0 else ((k - j : ℕ) : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))))
              (if j = k then (0 : ℝ) else ((k - j : ℕ) : ℝ) *
                ((if j = 0 then 0 else (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (k - j - 1))
                  - (if k - j - 1 = 0 then 0 else ((k - j - 1 : ℕ) : ℝ) * t ^ j * (1 - t) ^ (k - j - 2))))
            linarith only [htot, hleft, hright]
          rw [abs_mul]
          calc |oddPsiCoeff k n j| * |bernD2 k j t|
              ≤ ((Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k) * (4 * (k : ℝ) ^ 2 * t) :=
                mul_le_mul hc_bd hd_bd (abs_nonneg _) (mul_nonneg hcw_nn hR0)
            _ = (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * optR k * (4 * (k : ℝ) ^ 2) * t := by ring
      _ = optTail2 k * t := by unfold optTail2; rw [Finset.sum_mul]
      _ ≤ optTail2 k * S := mul_le_mul_of_nonneg_left (by dsimp [S]; linarith only [hh0])
          (Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (div_nonneg (exWeight_nonneg j) (by positivity))) hR0) (by positivity))
  have hrew : (oddPsiCoeff k n 0 * bernD2 k 0 t + oddPsiCoeff k n 1 * bernD2 k 1 t
        + oddPsiCoeff k n 2 * bernD2 k 2 t
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j), oddPsiCoeff k n j * bernD2 k j t)
        - (-((k : ℝ) * ((k : ℝ) - 1) / 3) * (1 - t) ^ (k - 2))
      = (oddPsiCoeff k n 0 * bernD2 k 0 t + oddPsiCoeff k n 1 * bernD2 k 1 t
          + oddPsiCoeff k n 2 * bernD2 k 2 t
          - (-((k : ℝ) * ((k : ℝ) - 1) / 3) * (1 - t) ^ (k - 2)))
        + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j), oddPsiCoeff k n j * bernD2 k j t := by ring
  rw [hrew]
  have ht := abs_add_le
    (oddPsiCoeff k n 0 * bernD2 k 0 t + oddPsiCoeff k n 1 * bernD2 k 1 t
      + oddPsiCoeff k n 2 * bernD2 k 2 t
      - (-((k : ℝ) * ((k : ℝ) - 1) / 3) * (1 - t) ^ (k - 2)))
    (∑ j ∈ (Finset.range (k + 1)).filter (fun j => 3 ≤ j), oddPsiCoeff k n j * bernD2 k j t)
  have hU_eq : optU2 k * S = 4 * (k : ℝ) ^ 4 * optR k * S + optTail2 k * S := by unfold optU2; ring
  linarith only [ht, hmain_bd, htail_bd, hU_eq]

/-! ### Section 4: Tail function and main optimization theorem -/

private noncomputable def tailG (k : ℕ) (t : ℝ) : ℝ :=
  1 - (1 - t) ^ k - (k : ℝ) * t * (1 - t) ^ (k - 1)

private lemma hasDerivAt_tailG (k : ℕ) (hk : 4 ≤ k) (t : ℝ) :
    HasDerivAt (tailG k) ((k : ℝ) * ((k : ℝ) - 1) * t * (1 - t) ^ (k - 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ k) (-(k : ℝ) * (1 - t) ^ (k - 1)) t :=
    (hasDerivAt_one_sub_pow k t).congr_deriv (by simp [show k ≠ 0 by omega])
  have h2 : HasDerivAt (fun s : ℝ => s * (1 - s) ^ (k - 1))
      ((1 - t) ^ (k - 1) - ((k : ℝ) - 1) * t * (1 - t) ^ (k - 2)) t :=
    (hasDerivAt_bern_gen 1 (k - 1) t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)
      |>.congr_deriv (by simp [show k - 1 ≠ 0 by omega, show k - 1 - 1 = k - 2 by omega,
        Nat.cast_sub (by omega : 1 ≤ k)])
  have htot := ((hasDerivAt_const t (1 : ℝ)).fun_sub h1).fun_sub (h2.const_mul (k : ℝ))
  have hpow : (1 - t) ^ (k - 1) = (1 - t) ^ (k - 2) * (1 - t) := by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by unfold tailG; ring)).congr_deriv
    (by rw [hpow]; ring)

private lemma tailG_strictMonoOn (k : ℕ) (hk : 4 ≤ k) : StrictMonoOn (tailG k) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t _ => (hasDerivAt_tailG k hk t).continuousAt.continuousWithinAt) ?_
  intro t ht; rw [interior_Icc] at ht; rw [(hasDerivAt_tailG k hk t).deriv]
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact mul_pos (mul_pos (by nlinarith only [hkR]) ht.1) (pow_pos (by linarith [ht.2]) _)

private lemma tailG_le_K_sq (k : ℕ) (hk : 4 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tailG k t ≤ (k : ℝ) * ((k : ℝ) - 1) * t ^ 2 := by
  set K : ℝ := (k : ℝ) * ((k : ℝ) - 1)
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : 0 ≤ K := by dsimp [K]; nlinarith only [hkR]
  let h : ℝ → ℝ := fun s => K * s ^ 2 - tailG k s
  have hd : ∀ s : ℝ, HasDerivAt h (2 * K * s - K * s * (1 - s) ^ (k - 2)) s := fun s =>
    (((hasDerivAt_pow 2 s).const_mul K).congr_deriv (by ring)).fun_sub (hasDerivAt_tailG k hk s)
  have hmono : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) ?_
    intro s hs; rw [interior_Icc] at hs; rw [(hd s).deriv]
    have h1 : (1 - s) ^ (k - 2) ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
    have h2 : K * s * (1 - s) ^ (k - 2) ≤ K * s * 1 :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hK0 hs.1.le)
    linarith only [h2, mul_nonneg hK0 hs.1.le]
  have := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [h] at this
  have htG0 : tailG k 0 = 0 := by simp [tailG]
  rw [htG0] at this; linarith only [this]

private lemma binom_sum_eq_one (k : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j)) = 1 := by
  have h := add_pow t (1 - t) k
  simp only [add_sub_cancel, one_pow] at h
  calc ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j))
      = ∑ j ∈ Finset.range (k + 1), t ^ j * (1 - t) ^ (k - j) * (Nat.choose k j : ℝ) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ = 1 := h.symm

private noncomputable def optMall (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * ((Acoef k : ℝ) + optM k)

private lemma optMall_ge_K (k : ℕ) (hk : 4 ≤ k) :
    (k : ℝ) * ((k : ℝ) - 1) ≤ optMall k := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmem : (2 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hterm := Finset.single_le_sum
    (f := fun j => (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * ((Acoef k : ℝ) + optM k))
    (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (exWeight_nonneg j) (by positivity))) (by unfold optM; positivity)) hmem
  have h2eq : (Nat.choose k 2 : ℝ) * (exWeight 2 / (3 : ℝ) ^ 2) = (k : ℝ) * ((k : ℝ) - 1) / 3 := by
    unfold exWeight; rw [cast_choose_two_eq k (by omega)]; norm_num; ring
  have hA3 : (3 : ℝ) ≤ (Acoef k : ℝ) + optM k := by
    have hA6 : (6 : ℝ) ≤ (Acoef k : ℝ) := by
      rw [Acoef_eq_choose_two, cast_choose_two_eq k (by omega)]; nlinarith only [hkR]
    have hM0 : 0 ≤ optM k := by unfold optM; positivity
    linarith only [hA6, hM0]
  rw [h2eq] at hterm
  change (k : ℝ) * ((k : ℝ) - 1) / 3 * ((Acoef k : ℝ) + optM k) ≤ optMall k at hterm
  have hK0 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 3 := by nlinarith only [hkR]
  have hmul : (k : ℝ) * ((k : ℝ) - 1) / 3 * 3 ≤ (k : ℝ) * ((k : ℝ) - 1) / 3 * ((Acoef k : ℝ) + optM k) :=
    mul_le_mul_of_nonneg_left hA3 hK0
  linarith only [hterm, hmul]

private lemma Gk_one_gt_sub {k q : ℕ} (hk : 4 ≤ k) (hq3 : 3 < q) {δ : ℝ} (hδ : 0 < δ)
    (hn100 : (100 : ℝ) ≤ ((q - 3 : ℕ) : ℝ))
    (hn_mall : 6 * optMall k / δ ≤ ((q - 3 : ℕ) : ℝ)) :
    1 - δ < Gk k q 1 := by
  set n : ℕ := q - 3
  have hnR : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  have hh0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hnR.le
  set t1 : ℝ := 3 / ((n : ℝ) + 3)
  have ht1_pos : 0 < t1 := div_pos (by norm_num) (by linarith)
  have ht1_le1 : t1 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have ht1_le_3h : t1 ≤ 3 * (n : ℝ)⁻¹ := by
    rw [show t1 = 3 / ((n : ℝ) + 3) from rfl, div_le_iff₀ (by linarith)]
    have h1 : 3 * (n : ℝ)⁻¹ * (n : ℝ) = 3 := by field_simp [hnR.ne']
    nlinarith only [h1, hh0]
  have hG1 : Gk k q 1 = oddPsi k n t1 := by
    simpa [t1, n] using Gk_eq_oddPsi (k := k) (q := q) hq3 (x := 1) zero_le_one
  rw [hG1]
  have hdiff : |oddPsi k n t1 - ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * (t1 ^ j * (1 - t1) ^ (k - j))|
      ≤ optMall k * (n : ℝ)⁻¹ := by
    unfold oddPsi oddPsiCoeff optMall
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcw_nn : 0 ≤ (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (exWeight_nonneg j) (by positivity))
    have hb_nn : 0 ≤ t1 ^ j * (1 - t1) ^ (k - j) :=
      mul_nonneg (pow_nonneg ht1_pos.le _) (pow_nonneg (by linarith) _)
    have hb_le1 : t1 ^ j * (1 - t1) ^ (k - j) ≤ 1 :=
      (mul_le_mul (pow_le_one₀ ht1_pos.le ht1_le1)
        (pow_le_one₀ (by linarith) (by linarith)) (pow_nonneg (by linarith) _) zero_le_one).trans_eq (mul_one _)
    have hfac : (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * Bk (k - j) n * (t1 ^ j * (1 - t1) ^ (k - j))
          - (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * (t1 ^ j * (1 - t1) ^ (k - j))
        = (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * (Bk (k - j) n - 1)
          * (t1 ^ j * (1 - t1) ^ (k - j)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg hcw_nn, abs_of_nonneg hb_nn]
    have hBk := abs_Bk_sub_one_le k n j hjk hn1
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hBk hcw_nn)
      hb_le1 hb_nn (mul_nonneg hcw_nn (mul_nonneg (by positivity) hh0))
    calc (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * |Bk (k - j) n - 1|
            * (t1 ^ j * (1 - t1) ^ (k - j))
        ≤ (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j)
            * (((Acoef k : ℝ) + (2 : ℝ) ^ Acoef k) * (n : ℝ)⁻¹) * 1 := hmul
      _ = (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j)
            * ((Acoef k : ℝ) + optM k) * (n : ℝ)⁻¹ := by unfold optM; ring
  have hmain_ge : 1 - tailG k t1 ≤ ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * (t1 ^ j * (1 - t1) ^ (k - j)) := by
    have hsub01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      exact Finset.mem_range.mpr (by omega)
    calc 1 - tailG k t1
        = ∑ j ∈ ({0, 1} : Finset ℕ),
            (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * (t1 ^ j * (1 - t1) ^ (k - j)) := by
          rw [Finset.sum_insert (by decide), Finset.sum_singleton]
          simp [tailG, exWeight]; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub01 fun j _ _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (exWeight_nonneg j) (by positivity)))
            (mul_nonneg (pow_nonneg ht1_pos.le _) (pow_nonneg (by linarith) _))
  have hmall_n : optMall k * (n : ℝ)⁻¹ ≤ δ / 6 := by
    have h1 : 6 * optMall k ≤ (n : ℝ) * δ := by
      have := (div_le_iff₀ hδ).mp hn_mall; linarith only [this]
    calc optMall k * (n : ℝ)⁻¹ ≤ ((n : ℝ) * δ / 6) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) hh0
      _ = δ / 6 := by field_simp [hnR.ne']
  have hgt1 : tailG k t1 ≤ δ / 6 := by
    have h1 := tailG_le_K_sq k hk ht1_pos.le ht1_le1
    have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hK0 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hkR]
    have ht2 : t1 ^ 2 ≤ 9 * ((n : ℝ)⁻¹) ^ 2 := by nlinarith only [ht1_pos, ht1_le_3h]
    have h9 : 9 * ((n : ℝ)⁻¹) ^ 2 ≤ (n : ℝ)⁻¹ := by
      have : 9 * (n : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hnR]; linarith only [hn100]
      nlinarith only [this, hh0]
    have hK_n : (k : ℝ) * ((k : ℝ) - 1) * (n : ℝ)⁻¹ ≤ optMall k * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (optMall_ge_K k hk) hh0
    have hsq_le : (k : ℝ) * ((k : ℝ) - 1) * t1 ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (ht2.trans h9) hK0
    linarith only [h1, hsq_le, hK_n, hmall_n]
  linarith only [(abs_le.mp hdiff).1, hmain_ge, hmall_n, hgt1, hδ]

private lemma six_mul_le_three_pow (k : ℕ) (hk : 4 ≤ k) : 6 * k ≤ 3 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ]
    omega

/-- **Section 9 main optimization theorem**: for every `k ≥ 4` there exists
`q0` such that for all `q ≥ q0`, `G_k(q, x)` has a unique global maximizer
`xstar ∈ (1/2, 3/2)` on `[0, ∞)`, which is also the unique root of
`stationaryEquation k q` in `[1/2, 3/2]`, and satisfies `3k / 3^k ≤ G_k(q, 1)`. -/
theorem odd_weight_opt_exists (k : ℕ) (hk : 4 ≤ k) :
    ∃ q0 : ℕ, 2 * k + 3 ≤ q0 ∧ ∀ q : ℕ, q0 ≤ q →
      (3 * (k : ℝ) / (3 : ℝ) ^ k ≤ Gk k q 1) ∧
      ∃ xstar : ℝ,
        IsOddMaximizer k q xstar ∧
        xstar ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
        stationaryEquation k q xstar ∧
        (∀ x : ℝ, x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) →
          stationaryEquation k q x → x = xstar) ∧
        (∀ x : ℝ, 0 ≤ x → Gk k q x = Gk k q xstar → x = xstar) := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set K : ℝ := (k : ℝ) * ((k : ℝ) - 1)
  have hKpos : 0 < K := by dsimp [K]; nlinarith only [hkR]
  set U1 : ℝ := optU1 k
  set U2 : ℝ := optU2 k
  have hU1_nn : 0 ≤ U1 := optU1_nonneg hk
  have hU2_nn : 0 ≤ U2 := optU2_nonneg k
  set K12 : ℝ := K * (1 / 2 : ℝ) ^ (k - 2)
  have hK12_pos : 0 < K12 := mul_pos hKpos (pow_pos (by norm_num) _)
  let ck : ℝ := min (1 / 2 : ℝ) (K12 / (48 * max 1 U1))
  have hck_pos : 0 < ck := lt_min (by norm_num) (div_pos hK12_pos (by positivity))
  have hck_half : ck ≤ 1 / 2 := min_le_left _ _
  have hck_bd : U1 * ck ≤ K12 / 48 := by
    have h1 : ck ≤ K12 / (48 * max 1 U1) := min_le_right _ _
    have hm : 0 < max 1 U1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc U1 * ck ≤ max 1 U1 * (K12 / (48 * max 1 U1)) :=
          mul_le_mul (le_max_right _ _) h1 hck_pos.le hm.le
      _ = K12 / 48 := by field_simp [hm.ne']
  have hg_ck_pos : 0 < tailG k ck := by
    have h0 : tailG k 0 = 0 := by simp [tailG]
    have := tailG_strictMonoOn k hk ⟨le_rfl, zero_le_one⟩ ⟨hck_pos.le, by linarith⟩ hck_pos
    linarith only [h0, this]
  let δ : ℝ := min (1 / 2 : ℝ) (tailG k ck / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith only [hg_ck_pos])
  let N_real : ℝ := max (max 100 (optM k))
    (max (max (8 / ck) (48 * U1 / K12))
      (max (48 * U2 / K12) (max (1024 * (K + U1) / K12) (6 * optMall k / δ))))
  let q0 : ℕ := max (2 * k + 3) (Nat.ceil N_real + 3)
  refine ⟨q0, le_max_left _ _, fun q hq => ?_⟩
  set n : ℕ := q - 3
  have hq3 : 3 < q := by have := le_trans (le_max_left _ _) hq; omega
  have hn_ge : N_real ≤ (n : ℝ) := by
    have h1 : Nat.ceil N_real ≤ n := by have := le_trans (le_max_right _ _) hq; omega
    exact le_trans (Nat.le_ceil N_real) (by exact_mod_cast h1)
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_M : optM k ≤ (n : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_ck : 8 / ck ≤ (n : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge))
  have hn_U1 : 48 * U1 / K12 ≤ (n : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge))
  have hn_U2 : 48 * U2 / K12 ≤ (n : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge))
  have hn_1024 : 1024 * (K + U1) / K12 ≤ (n : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))
  have hn_mall : 6 * optMall k / δ ≤ (n : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith only [hn100] : (1 : ℝ) ≤ (n : ℝ))
  have hnR : (0 : ℝ) < (n : ℝ) := by linarith only [hn100]
  have hh_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnR
  have hU1_inv : U1 * (n : ℝ)⁻¹ ≤ K12 / 48 := by
    have h1 := (div_le_iff₀ hK12_pos).mp hn_U1
    calc U1 * (n : ℝ)⁻¹ ≤ ((n : ℝ) * K12 / 48) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) hh_pos.le
      _ = K12 / 48 := by field_simp [hnR.ne']
  have hU2_inv : U2 * (n : ℝ)⁻¹ ≤ K12 / 48 := by
    have h1 := (div_le_iff₀ hK12_pos).mp hn_U2
    calc U2 * (n : ℝ)⁻¹ ≤ ((n : ℝ) * K12 / 48) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) hh_pos.le
      _ = K12 / 48 := by field_simp [hnR.ne']
  have hU1_1024 : (K + U1) * (n : ℝ)⁻¹ ≤ K12 / 1024 := by
    have h1 := (div_le_iff₀ hK12_pos).mp hn_1024
    calc (K + U1) * (n : ℝ)⁻¹ ≤ ((n : ℝ) * K12 / 1024) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) hh_pos.le
      _ = K12 / 1024 := by field_simp [hnR.ne']
  have hGk1_gt : 1 - δ < Gk k q 1 := Gk_one_gt_sub hk hq3 hδ_pos hn100 hn_mall
  have h3k_le : 3 * (k : ℝ) / (3 : ℝ) ^ k ≤ Gk k q 1 := by
    have hGk_half : (1 / 2 : ℝ) < Gk k q 1 := by linarith only [hGk1_gt, min_le_left (1 / 2 : ℝ) (tailG k ck / 3)]
    have hnat : 6 * k ≤ 3 ^ k := six_mul_le_three_pow k hk
    have hR : 6 * (k : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast hnat
    have h3k_half : 3 * (k : ℝ) / (3 : ℝ) ^ k ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hR]
    linarith only [hGk_half, h3k_half]
  have hD_pos : ∀ x : ℝ, 0 ≤ x → 0 < (n : ℝ) + 3 * x := fun x hx => by linarith only [hnR, hx]
  have hpos_0_half : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 0 < deriv (Gk k q) x := by
    intro x hx0 hx1
    set D := (n : ℝ) + 3 * x
    set t := 3 * x / D
    have hDp : 0 < D := hD_pos x hx0
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hx0]) hDp.le
    have ht1 : t ≤ 1 := (div_le_one hDp).mpr (by linarith only [hnR, hx0])
    have ht_2h : t ≤ 2 * (n : ℝ)⁻¹ := by
      rw [show t = 3 * x / D from rfl, div_le_iff₀ hDp]
      have h1 : 2 * (n : ℝ)⁻¹ * (n : ℝ) = 2 := by field_simp [hnR.ne']
      nlinarith only [h1, hx0, hx1, hh_pos]
    have ht_half : t ≤ 1 / 2 := by
      have : 2 * (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hnR]; linarith only [hn100]
      linarith only [ht_2h, this]
    have h1t : (1 / 2 : ℝ) ^ (k - 2) ≤ (1 - t) ^ (k - 2) :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [ht_half]) _
    have hmain : K12 / 3 * (n : ℝ)⁻¹ ≤ K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3) := by
      calc K12 / 3 * (n : ℝ)⁻¹ = K * (1 / 2 : ℝ) ^ (k - 2) * ((n : ℝ)⁻¹ / 3) := by dsimp [K12]; ring
        _ ≤ K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1t hKpos.le) (by linarith only [ht_2h])
              (by positivity) (mul_nonneg hKpos.le (pow_nonneg (by linarith) _))
    have herr := (abs_le.mp (oddPsiDeriv_expansion k n hk hn1 t ht0 ht1)).1
    have hq_le : t ^ 2 + t * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2 ≤ 7 * ((n : ℝ)⁻¹) ^ 2 := by
      have h1 : t ^ 2 ≤ 4 * ((n : ℝ)⁻¹) ^ 2 := by nlinarith only [ht0, ht_2h]
      have h2 : t * (n : ℝ)⁻¹ ≤ 2 * ((n : ℝ)⁻¹) ^ 2 := by nlinarith only [ht_2h, hh_pos]
      linarith only [h1, h2]
    have h7 : 7 * U1 * ((n : ℝ)⁻¹) ^ 2 < K12 / 3 * (n : ℝ)⁻¹ := by
      have h1 : 7 * U1 * (n : ℝ)⁻¹ < K12 / 3 := by linarith only [hU1_inv, hK12_pos]
      simpa [mul_assoc, sq] using mul_lt_mul_of_pos_right h1 hh_pos
    have hpsi : 0 < oddPsiDeriv k n t := by
      have := mul_le_mul_of_nonneg_left hq_le hU1_nn
      linarith only [herr, hmain, this, h7]
    rw [(hasDerivAt_Gk_via_oddPsi (k := k) (q := q) hq3 hx0).deriv]
    exact mul_pos hpsi (div_pos (by linarith only [hnR]) (pow_pos hDp 2))
  have hneg_32_ck : ∀ x : ℝ, 3 / 2 ≤ x → 3 * x / ((n : ℝ) + 3 * x) ≤ ck → deriv (Gk k q) x < 0 := by
    intro x hx0 hxck
    have hxnn : 0 ≤ x := by linarith only [hx0]
    set D := (n : ℝ) + 3 * x
    set t := 3 * x / D
    have hDp : 0 < D := hD_pos x hxnn
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hxnn]) hDp.le
    have ht1 : t ≤ 1 := (div_le_one hDp).mpr (by linarith only [hnR, hxnn])
    have ht_4h : 4 * (n : ℝ)⁻¹ ≤ t := by
      rw [show t = 3 * x / D from rfl, le_div_iff₀ hDp]
      have h1 : 4 * (n : ℝ)⁻¹ * (n : ℝ) = 4 := by field_simp [hnR.ne']
      have h2 : 12 * (n : ℝ)⁻¹ ≤ 1 / 3 := by rw [mul_inv_le_iff₀ hnR]; linarith only [hn100]
      nlinarith only [h1, h2, hx0]
    have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos (by norm_num) hh_pos) ht_4h
    have h1t : (1 / 2 : ℝ) ^ (k - 2) ≤ (1 - t) ^ (k - 2) :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hxck, hck_half]) _
    have hmain : K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3) ≤ -(K12 / 12) * t := by
      calc K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3)
          ≤ K * (1 - t) ^ (k - 2) * (-t / 12) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht_4h]) (mul_nonneg hKpos.le (pow_nonneg (by linarith) _))
        _ = -(K * (1 - t) ^ (k - 2)) * (t / 12) := by ring
        _ ≤ -K12 * (t / 12) := mul_le_mul_of_nonneg_right
            (neg_le_neg (mul_le_mul_of_nonneg_left h1t hKpos.le)) (by linarith only [ht0])
        _ = -(K12 / 12) * t := by ring
    have herr := (abs_le.mp (oddPsiDeriv_expansion k n hk hn1 t ht0 ht1)).2
    have hquad : U1 * (t ^ 2 + t * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2) < K12 / 12 * t := by
      have h1 : U1 * t ^ 2 ≤ K12 / 48 * t := by
        have := (mul_le_mul_of_nonneg_left hxck hU1_nn).trans hck_bd
        simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right this ht0
      have h2 : U1 * (t * (n : ℝ)⁻¹) ≤ K12 / 48 * t := by
        calc U1 * (t * (n : ℝ)⁻¹) = (U1 * (n : ℝ)⁻¹) * t := by ring
          _ ≤ K12 / 48 * t := mul_le_mul_of_nonneg_right hU1_inv ht0
      have h3 : U1 * ((n : ℝ)⁻¹) ^ 2 ≤ K12 / 48 * t := by
        calc U1 * ((n : ℝ)⁻¹) ^ 2 = (U1 * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ := by ring
          _ ≤ (K12 / 48) * t := mul_le_mul hU1_inv (by linarith only [ht_4h, hh_pos]) hh_pos.le (by positivity)
      linarith only [h1, h2, h3, mul_pos hK12_pos ht_pos]
    have hpsi : oddPsiDeriv k n t < 0 := by linarith only [herr, hmain, hquad]
    rw [(hasDerivAt_Gk_via_oddPsi (k := k) (q := q) hq3 hxnn).deriv]
    exact mul_neg_of_neg_of_pos hpsi (div_pos (by linarith only [hnR]) (pow_pos hDp 2))
  have hdd_neg : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 3 / 2 → deriv (deriv (Gk k q)) x < 0 := by
    intro x hx0 hx1
    have hxnn : 0 ≤ x := by linarith only [hx0]
    set D := (n : ℝ) + 3 * x
    set t := 3 * x / D
    have hDp : 0 < D := hD_pos x hxnn
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hxnn]) hDp.le
    have ht1 : t ≤ 1 := (div_le_one hDp).mpr (by linarith only [hnR, hxnn])
    have ht_5h : t ≤ 5 * (n : ℝ)⁻¹ := by
      rw [show t = 3 * x / D from rfl, div_le_iff₀ hDp]
      have h1 : 5 * (n : ℝ)⁻¹ * (n : ℝ) = 5 := by field_simp [hnR.ne']
      nlinarith only [h1, hx0, hx1, hh_pos]
    have ht_half : t ≤ 1 / 2 := by
      have : 5 * (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hnR]; linarith only [hn100]
      linarith only [ht_5h, this]
    have h1t : (1 / 2 : ℝ) ^ (k - 2) ≤ (1 - t) ^ (k - 2) :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [ht_half]) _
    have hpsi2 : oddPsiDeriv2 k n t ≤ -K12 / 3 + 6 * U2 * (n : ℝ)⁻¹ := by
      have h2 := (abs_le.mp (oddPsiDeriv2_expansion k n hk hn1 t ht0 ht1)).2
      have hm : -(K / 3) * (1 - t) ^ (k - 2) ≤ -K12 / 3 := by
        have := mul_le_mul_of_nonneg_left h1t hKpos.le
        dsimp [K12]; linarith only [this]
      have he : U2 * (t + (n : ℝ)⁻¹) ≤ 6 * U2 * (n : ℝ)⁻¹ := by
        have h1 : U2 * (t + (n : ℝ)⁻¹) ≤ U2 * (6 * (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith only [ht_5h]) hU2_nn
        linarith only [h1]
      linarith only [h2, hm, he]
    have hpsi1 : |oddPsiDeriv k n t| ≤ (6 * K + 31 * U1) * (n : ℝ)⁻¹ := by
      have h1 := oddPsiDeriv_expansion k n hk hn1 t ht0 ht1
      have hh1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
      have hmid : |K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3)| ≤ 6 * K * (n : ℝ)⁻¹ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hKpos.le, abs_of_nonneg (pow_nonneg (by linarith) _)]
        have ha : |(n : ℝ)⁻¹ - t / 3| ≤ 6 * (n : ℝ)⁻¹ := by rw [abs_le]; constructor <;> linarith only [ht0, ht_5h, hh_pos]
        have hm1 : K * (1 - t) ^ (k - 2) ≤ K :=
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) hKpos.le).trans_eq (mul_one _)
        exact (mul_le_mul hm1 ha (abs_nonneg _) hKpos.le).trans_eq (by ring)
      have hq : U1 * (t ^ 2 + t * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2) ≤ 31 * U1 * (n : ℝ)⁻¹ := by
        have ht2 : t ^ 2 ≤ 25 * (n : ℝ)⁻¹ := by nlinarith only [ht0, ht_5h, hh_pos, hh1]
        have hth : t * (n : ℝ)⁻¹ ≤ 5 * (n : ℝ)⁻¹ := by nlinarith only [ht_5h, hh_pos, hh1]
        have hh2 : ((n : ℝ)⁻¹) ^ 2 ≤ (n : ℝ)⁻¹ := by nlinarith only [hh_pos, hh1]
        have := mul_le_mul_of_nonneg_left (by linarith only [ht2, hth, hh2] : t ^ 2 + t * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2 ≤ 31 * (n : ℝ)⁻¹) hU1_nn
        linarith only [this]
      have htr := abs_sub_abs_le_abs_sub (oddPsiDeriv k n t) (K * (1 - t) ^ (k - 2) * ((n : ℝ)⁻¹ - t / 3))
      linarith only [htr, h1, hmid, hq]
    have ht'_pos : 0 < 3 * (n : ℝ) / D ^ 2 := div_pos (by linarith only [hnR]) (pow_pos hDp 2)
    have hdiv_eq : -18 * (n : ℝ) / D ^ 3
        = -(2 * (D / (n : ℝ))) * (3 * (n : ℝ) / D ^ 2) ^ 2 := by
      field_simp [hDp.ne', hnR.ne']; ring
    have hDn : D / (n : ℝ) ≤ 2 := (div_le_iff₀ hnR).mpr (by dsimp [D]; linarith only [hn100, hx1])
    have hterm2 : oddPsiDeriv k n t * (-18 * (n : ℝ) / D ^ 3)
        ≤ (4 * (6 * K + 31 * U1) * (n : ℝ)⁻¹) * (3 * (n : ℝ) / D ^ 2) ^ 2 := by
      have hab : |oddPsiDeriv k n t * (-18 * (n : ℝ) / D ^ 3)|
          ≤ (4 * (6 * K + 31 * U1) * (n : ℝ)⁻¹) * (3 * (n : ℝ) / D ^ 2) ^ 2 := by
        rw [abs_mul, hdiv_eq, abs_mul, abs_neg,
          abs_of_pos (mul_pos (by norm_num) (div_pos hDp hnR)),
          abs_of_pos (pow_pos ht'_pos 2)]
        have h2 : 2 * (D / (n : ℝ)) * (3 * (n : ℝ) / D ^ 2) ^ 2
            ≤ 4 * (3 * (n : ℝ) / D ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hDn]) (sq_nonneg _)
        calc |oddPsiDeriv k n t| * (2 * (D / (n : ℝ)) * (3 * (n : ℝ) / D ^ 2) ^ 2)
            ≤ ((6 * K + 31 * U1) * (n : ℝ)⁻¹) * (4 * (3 * (n : ℝ) / D ^ 2) ^ 2) :=
              mul_le_mul hpsi1 h2 (mul_nonneg (by positivity) (sq_nonneg _))
                (mul_nonneg (by linarith only [hKpos, hU1_nn]) hh_pos.le)
          _ = (4 * (6 * K + 31 * U1) * (n : ℝ)⁻¹) * (3 * (n : ℝ) / D ^ 2) ^ 2 := by ring
      exact (abs_le.mp hab).2
    have herr2 : 6 * U2 * (n : ℝ)⁻¹ ≤ K12 / 8 := by linarith only [hU2_inv]
    have herr1 : 4 * (6 * K + 31 * U1) * (n : ℝ)⁻¹ ≤ K12 / 8 := by
      have h1 : 4 * (6 * K + 31 * U1) ≤ 124 * (K + U1) := by linarith only [hKpos, hU1_nn]
      have h2 : 4 * (6 * K + 31 * U1) * (n : ℝ)⁻¹ ≤ 124 * ((K + U1) * (n : ℝ)⁻¹) := by
        have := mul_le_mul_of_nonneg_right h1 hh_pos.le
        linarith only [this]
      linarith only [h2, hU1_1024, hK12_pos]
    rw [(hasDerivAt_deriv_Gk_via_oddPsi (k := k) (q := q) hq3 hxnn).deriv]
    have hneg_sum : oddPsiDeriv2 k n t + 4 * (6 * K + 31 * U1) * (n : ℝ)⁻¹ < 0 := by
      linarith only [hpsi2, herr2, herr1, hK12_pos]
    linarith only [hterm2, mul_lt_mul_of_pos_right hneg_sum (pow_pos ht'_pos 2)]
  -- Build `xstar` on `[1/2, 3/2]`
  have hderiv_cont : ContinuousOn (deriv (Gk k q)) (Set.Icc (1 / 2) (3 / 2)) := fun x hx =>
    (hasDerivAt_deriv_Gk_via_oddPsi (k := k) (q := q) hq3 (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hderiv_anti : StrictAntiOn (deriv (Gk k q)) (Set.Icc (1 / 2) (3 / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hderiv_cont fun x hx => by
      rw [interior_Icc] at hx; exact hdd_neg x hx.1.le hx.2.le
  have hd_half : 0 < deriv (Gk k q) (1 / 2) := hpos_0_half (1 / 2) (by norm_num) le_rfl
  have h32_ck : 3 * (3 / 2 : ℝ) / ((n : ℝ) + 3 * (3 / 2 : ℝ)) ≤ ck := by
    rw [div_le_iff₀ (by linarith only [hnR])]
    have : 8 ≤ (n : ℝ) * ck := (div_le_iff₀ hck_pos).mp hn_ck
    nlinarith only [this, hck_pos]
  have hd_32 : deriv (Gk k q) (3 / 2) < 0 := hneg_32_ck (3 / 2) le_rfl h32_ck
  obtain ⟨xstar, hxstar_Icc, hxstar_d0⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) hderiv_cont ⟨hd_32.le, hd_half.le⟩
  have hxstar_gt : 1 / 2 < xstar := lt_of_le_of_ne hxstar_Icc.1 fun h => by rw [← h] at hxstar_d0; linarith
  have hxstar_lt : xstar < 3 / 2 := lt_of_le_of_ne hxstar_Icc.2 fun h => by rw [h] at hxstar_d0; linarith
  have hxstar_nn : 0 ≤ xstar := by linarith only [hxstar_gt]
  have hstat : stationaryEquation k q xstar :=
    (deriv_Gk_eq_zero_iff_stationaryEquation (by omega) hq3 hxstar_nn).mp hxstar_d0
  have huniq_stat : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), stationaryEquation k q x → x = xstar := by
    intro x hx hs
    have hd0 := (deriv_Gk_eq_zero_iff_stationaryEquation (by omega) hq3 (by linarith [hx.1])).mpr hs
    rcases lt_trichotomy x xstar with h | h | h
    · linarith only [hderiv_anti hx hxstar_Icc h, hd0, hxstar_d0]
    · exact h
    · linarith only [hderiv_anti hxstar_Icc hx h, hd0, hxstar_d0]
  -- Monotonicity on `[0, xstar]` and `[xstar, xhi]`
  let xhi : ℝ := (n : ℝ) * ck / (3 * (1 - ck))
  have hxhi_gt : 3 / 2 < xhi := by
    dsimp [xhi]; rw [lt_div_iff₀ (by linarith only [hck_half])]
    have : 8 ≤ (n : ℝ) * ck := (div_le_iff₀ hck_pos).mp hn_ck
    nlinarith only [this, hck_pos]
  have hGk_inc : StrictMonoOn (Gk k q) (Set.Icc 0 xstar) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 xstar)
      (fun x hx => (hasDerivAt_Gk_via_oddPsi (k := k) (q := q) hq3 hx.1).continuousAt.continuousWithinAt)
      fun x hx => by
        rw [interior_Icc] at hx
        by_cases h12 : x ≤ 1 / 2
        · exact hpos_0_half x hx.1.le h12
        · linarith only [hderiv_anti ⟨by linarith, by linarith [hx.2, hxstar_lt]⟩ hxstar_Icc hx.2, hxstar_d0]
  have hGk_dec : StrictAntiOn (Gk k q) (Set.Icc xstar xhi) :=
    strictAntiOn_of_deriv_neg (convex_Icc xstar xhi)
      (fun x hx => (hasDerivAt_Gk_via_oddPsi (k := k) (q := q) hq3 (by linarith [hx.1])).continuousAt.continuousWithinAt)
      fun x hx => by
        rw [interior_Icc] at hx
        by_cases h32 : x ≤ 3 / 2
        · linarith only [hderiv_anti hxstar_Icc ⟨by linarith [hx.1, hxstar_gt], h32⟩ hx.1, hxstar_d0]
        · refine hneg_32_ck x (by linarith) ?_
          rw [div_le_iff₀ (hD_pos x (by linarith [hx.1]))]
          have := (le_div_iff₀ (by linarith only [hck_half] : 0 < 3 * (1 - ck))).mp hx.2.le
          nlinarith only [this]
  have hGk1_le : Gk k q 1 ≤ Gk k q xstar := by
    by_cases h1 : (1 : ℝ) ≤ xstar
    · exact hGk_inc.monotoneOn ⟨zero_le_one, h1⟩ ⟨hxstar_nn, le_rfl⟩ h1
    · exact hGk_dec.antitoneOn ⟨le_rfl, by linarith only [hxstar_lt, hxhi_gt]⟩
        ⟨by linarith, by linarith only [hxhi_gt]⟩ (by linarith)
  have hBk_le1 : ∀ m ≤ k, Bk m n ≤ 1 := fun m hm =>
    Bk_le_one_of_large m n (max_le hn1 (by
      have : (2 : ℝ) ^ Acoef m ≤ optM k := by
        unfold optM; apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        rw [Acoef_eq_choose_two, Acoef_eq_choose_two]; exact Nat.choose_le_choose 2 hm
      exact_mod_cast (this.trans hn_M)))
  have htail_lt : ∀ x : ℝ, xhi ≤ x → Gk k q x < Gk k q xstar := by
    intro x hxh
    have hxnn : 0 ≤ x := by linarith only [hxhi_gt, hxh]
    set t := 3 * x / ((n : ℝ) + 3 * x)
    have hDp : 0 < (n : ℝ) + 3 * x := hD_pos x hxnn
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hxnn]) hDp.le
    have ht1 : t ≤ 1 := (div_le_one hDp).mpr (by linarith only [hnR, hxnn])
    have ht_ck : ck ≤ t := by
      rw [show t = 3 * x / ((n : ℝ) + 3 * x) from rfl, le_div_iff₀ hDp]
      have := (div_le_iff₀ (by linarith only [hck_half] : 0 < 3 * (1 - ck))).mp hxh
      nlinarith only [this]
    rw [Gk_eq_oddPsi hq3 hxnn]
    have hpsi_le : oddPsi k n t ≤ 1 - (1 / 3 : ℝ) * tailG k t := by
      have hbinom := binom_sum_eq_one k t
      have hsum_tail : ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j),
          (Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j)) = tailG k t := by
        have hpart : ({0, 1} : Finset ℕ) ∪ (Finset.range (k + 1)).filter (fun j => 2 ≤ j)
            = Finset.range (k + 1) := by
          ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ((rfl | rfl) | ⟨hj, _⟩) <;> omega
          · intro hj; by_cases h2 : 2 ≤ j
            · exact Or.inr ⟨hj, h2⟩
            · exact Or.inl (by omega)
        have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (k + 1)).filter (fun j => 2 ≤ j)) := by
          rw [Finset.disjoint_left]; intro j hj hS
          have h2 : 2 ≤ j := (Finset.mem_filter.mp hS).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
        rw [← hpart, Finset.sum_union hdisj, Finset.sum_insert (by decide), Finset.sum_singleton] at hbinom
        simp at hbinom; unfold tailG; linarith only [hbinom]
      unfold oddPsi oddPsiCoeff
      calc _ ≤ ∑ j ∈ Finset.range (k + 1),
                (Nat.choose k j : ℝ) * (1 - if 2 ≤ j then (1 / 3 : ℝ) else 0) * (t ^ j * (1 - t) ^ (k - j)) := by
              apply Finset.sum_le_sum; intro j hj
              have hcw_nn : 0 ≤ (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) :=
                mul_nonneg (Nat.cast_nonneg _) (div_nonneg (exWeight_nonneg j) (by positivity))
              have hb_nn : 0 ≤ t ^ j * (1 - t) ^ (k - j) := mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (by linarith) _)
              have hB1 : (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) * Bk (k - j) n
                  ≤ (Nat.choose k j : ℝ) * (exWeight j / (3 : ℝ) ^ j) :=
                (mul_le_mul_of_nonneg_left (hBk_le1 (k - j) (Nat.sub_le k j)) hcw_nn).trans_eq (mul_one _)
              have hw : exWeight j / (3 : ℝ) ^ j ≤ 1 - if 2 ≤ j then (1 / 3 : ℝ) else 0 := by
                by_cases hj2 : 2 ≤ j
                · simp only [ite_eq_left hj2]; linarith [exWeight_div_three_pow_le_two_thirds hj2]
                · simp only [ite_eq_right hj2]
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : j ≤ 1) with rfl | rfl <;>
                    simp [exWeight]
              exact mul_le_mul_of_nonneg_right
                (hB1.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))) hb_nn
        _ = 1 - (1 / 3 : ℝ) * tailG k t := by
              have hrew : ∀ j : ℕ, (Nat.choose k j : ℝ) * (1 - if 2 ≤ j then (1 / 3 : ℝ) else 0)
                    * (t ^ j * (1 - t) ^ (k - j))
                  = (Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j))
                    - (1 / 3 : ℝ) * (if 2 ≤ j then (Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j)) else 0) := by
                intro j; split_ifs <;> ring
              calc ∑ j ∈ Finset.range (k + 1),
                      (Nat.choose k j : ℝ) * (1 - if 2 ≤ j then (1 / 3 : ℝ) else 0)
                        * (t ^ j * (1 - t) ^ (k - j))
                  = ∑ j ∈ Finset.range (k + 1),
                      ((Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j))
                        - (1 / 3 : ℝ) * (if 2 ≤ j then (Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j)) else 0)) :=
                    Finset.sum_congr rfl fun j _ => hrew j
                _ = (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j)))
                      - (1 / 3 : ℝ) * ∑ j ∈ Finset.range (k + 1),
                          (if 2 ≤ j then (Nat.choose k j : ℝ) * (t ^ j * (1 - t) ^ (k - j)) else 0) := by
                    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
                _ = 1 - (1 / 3 : ℝ) * tailG k t := by
                    rw [hbinom, ← Finset.sum_filter, hsum_tail]
    have hg_ge := (tailG_strictMonoOn k hk).monotoneOn ⟨hck_pos.le, by linarith⟩ ⟨ht0, ht1⟩ ht_ck
    linarith only [hpsi_le, hg_ge, min_le_right (1 / 2 : ℝ) (tailG k ck / 3), hGk1_gt, hGk1_le]
  have hlt : ∀ x : ℝ, 0 ≤ x → x ≠ xstar → Gk k q x < Gk k q xstar := by
    intro x hx hne
    rcases lt_trichotomy x xstar with h | h | h
    · exact hGk_inc ⟨hx, h.le⟩ ⟨hxstar_nn, le_rfl⟩ h
    · exact absurd h hne
    · by_cases hxh : x ≤ xhi
      · exact hGk_dec ⟨le_rfl, by linarith only [hxstar_lt, hxhi_gt]⟩ ⟨h.le, hxh⟩ h
      · exact htail_lt x (by linarith)
  refine ⟨h3k_le, xstar, ⟨hxstar_nn, fun y hy => ?_⟩, hxstar_Icc, hstat, huniq_stat, ?_⟩
  · by_cases hye : y = xstar
    · rw [hye]
    · exact (hlt y hy hye).le
  · intro x hx heq; by_contra hne; linarith only [hlt x hx hne, heq]

end UniformTuran
