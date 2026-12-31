import MathPaper.UniformTuran.ForestConstantBounds
import MathPaper.UniformTuran.ForestConstants
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Cast
import MathPaper.UniformTuran.ConstantPos

/-!
# Derivative of the bipartite polynomial, conditional on the polynomial identity

If `bk k = ∑_{H bipartite} (-1)^{|H|} x^{r(H)}`, then differentiating termwise
expresses `bkPrime k h` as the weighted rank sum.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

noncomputable def bipPolynomial (k : ℕ) (x : ℝ) : ℝ :=
  ∑ T ∈ (allEdges k).powerset,
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
      (-1 : ℝ) ^ T.card *
        x ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
    else 0

lemma deriv_bk_eq_rankSum (hk : 1 ≤ k) (h : ℝ) (hh : 0 < h)
    (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x) :
    bkPrime k h
      = ∑ T ∈ (allEdges k).powerset,
          if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
            (-1 : ℝ) ^ T.card *
              ((graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) : ℝ) *
                h ^ (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) - 1))
          else 0 := by
  classical
  have hEv : bk k =ᶠ[nhds h] bipPolynomial k := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    exact hpoly x hx
  unfold bkPrime
  rw [hEv.deriv_eq]
  unfold bipPolynomial
  let A : Finset (Sym2 (Fin k)) → ℝ → ℝ := fun T x =>
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
      (-1 : ℝ) ^ T.card *
        x ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
    else 0
  have hdiff : ∀ T ∈ (allEdges k).powerset, DifferentiableAt ℝ (A T) h := by
    intro T _
    by_cases hp : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
    · have hA : A T = fun x : ℝ => (-1 : ℝ) ^ T.card *
          x ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
        funext x
        simp [A, hp]
      rw [hA]
      exact (differentiableAt_pow _).const_mul _
    · have hA : A T = fun _ : ℝ => (0 : ℝ) := by
        funext x
        simp [A, hp]
      rw [hA]
      exact differentiableAt_const 0
  have hsumderiv : deriv (fun x : ℝ => ∑ T ∈ (allEdges k).powerset, A T x) h
      = ∑ T ∈ (allEdges k).powerset, deriv (A T) h := by
    have hsumfun : (fun x : ℝ => ∑ T ∈ (allEdges k).powerset, A T x)
        = (∑ T ∈ (allEdges k).powerset, A T) := by
      funext x
      simp
    rw [hsumfun]
    exact deriv_sum hdiff
  rw [hsumderiv]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hp : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
  · have hA : A T = fun x : ℝ => (-1 : ℝ) ^ T.card *
        x ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
      funext x
      simp [A, hp]
    rw [hA, deriv_const_mul _ (differentiableAt_pow _)]
    rw [show deriv (fun x : ℝ =>
        x ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))) h
        = (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) : ℝ) *
          h ^ (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) - 1) by
      exact deriv_pow_field _]
    simp [hp]
  · have hA : A T = fun _ : ℝ => (0 : ℝ) := by
      funext x
      simp [A, hp]
    rw [hA]
    simp [hp]

set_option maxHeartbeats 4000000 in
lemma bkPrime_bound_of_polynomial {k : ℕ} (hk : 4 ≤ k) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h ≤ 1) (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x) :
    bkPrime k h / (Acoef k : ℝ)
      ≤ -1 + ((Acoef k : ℝ) - 1) * h + Ek k * h ^ 2 := by
  classical
  let S := (allEdges k).powerset
  let G : Finset (Sym2 (Fin k)) → SimpleGraph (Fin k) := fun T =>
    SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  let F : Finset (Sym2 (Fin k)) → ℝ := fun T =>
    if (G T).IsBipartite then
      (-1 : ℝ) ^ T.card * (graphRank (G T) : ℝ) * h ^ (graphRank (G T) - 1)
    else 0
  have hsum : bkPrime k h = ∑ T ∈ S, F T := by
    have hd := deriv_bk_eq_rankSum (by omega : 1 ≤ k) h hh0 hpoly
    simpa [S, G, F, mul_assoc] using hd
  let S1 := S.filter (fun T => (G T).IsBipartite ∧ graphRank (G T) = 1)
  let S2 := S.filter (fun T => (G T).IsBipartite ∧ graphRank (G T) = 2)
  let Srest := S.filter (fun T =>
    (G T).IsBipartite ∧ graphRank (G T) ≠ 1 ∧ graphRank (G T) ≠ 2)
  have hs1card : S1.card = Acoef k := by
    dsimp [S1, S, G]
    rw [card_bip_rank_subsets k 1, card_bipartiteGraphs_one]
  have hs2card : S2.card = nkr k 2 := by
    dsimp [S2, S, G]
    rw [card_bip_rank_subsets k 2]
  have hA0 : (0 : ℝ) < (Acoef k : ℝ) := by
    exact_mod_cast Acoef_pos (by omega : 2 ≤ k)
  have hF1 : (∑ T ∈ S1, F T) = -(Acoef k : ℝ) := by
    have hpt : ∀ T ∈ S1, F T = -1 := by
      intro T hT
      have hTpow : T ∈ (allEdges k).powerset := (Finset.mem_filter.mp hT).1
      have hP : (G T).IsBipartite := (Finset.mem_filter.mp hT).2.1
      have hr : graphRank (G T) = 1 := (Finset.mem_filter.mp hT).2.2
      have hacyc := isAcyclic_of_isBipartite_of_graphRank_le_two hP (by omega)
      have hEqEdge : (G T).edgeSet = T :=
        edgeSet_fromEdgeSet_of_subset_allEdges (Finset.mem_powerset.mp hTpow)
      have hcardE : (G T).edgeSet.ncard = 1 := by
        have h := graphRank_eq_ncard_edgeSet_of_acyclic hacyc
        exact h.symm.trans hr
      have hcard : T.card = 1 := by
        have hset : (T : Set (Sym2 (Fin k))).ncard = 1 := by
          rw [← hEqEdge]
          exact hcardE
        simpa [Set.ncard_coe_finset] using hset
      dsimp [F]
      rw [if_pos hP, hcard, hr]
      norm_num
    calc
      (∑ T ∈ S1, F T) = ∑ T ∈ S1, (-1 : ℝ) := Finset.sum_congr rfl hpt
      _ = -(S1.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = -(Acoef k : ℝ) := by rw [hs1card]
  have hF2 : (∑ T ∈ S2, F T) = (Acoef k : ℝ) * ((Acoef k : ℝ) - 1) * h := by
    have hpt : ∀ T ∈ S2, F T = 2 * h := by
      intro T hT
      have hTpow : T ∈ (allEdges k).powerset := (Finset.mem_filter.mp hT).1
      have hP : (G T).IsBipartite := (Finset.mem_filter.mp hT).2.1
      have hr : graphRank (G T) = 2 := (Finset.mem_filter.mp hT).2.2
      have hacyc := isAcyclic_of_isBipartite_of_graphRank_le_two hP (by omega)
      have hEqEdge : (G T).edgeSet = T :=
        edgeSet_fromEdgeSet_of_subset_allEdges (Finset.mem_powerset.mp hTpow)
      have hcardE : (G T).edgeSet.ncard = 2 := by
        have h := graphRank_eq_ncard_edgeSet_of_acyclic hacyc
        exact h.symm.trans hr
      have hcard : T.card = 2 := by
        have hset : (T : Set (Sym2 (Fin k))).ncard = 2 := by
          rw [← hEqEdge]
          exact hcardE
        simpa [Set.ncard_coe_finset] using hset
      dsimp [F]
      rw [if_pos hP, hcard, hr]
      norm_num
    calc
      (∑ T ∈ S2, F T) = ∑ T ∈ S2, (2 * h) := Finset.sum_congr rfl hpt
      _ = (S2.card : ℝ) * (2 * h) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Acoef k : ℝ) * ((Acoef k : ℝ) - 1) * h := by
          have hcardR : (S2.card : ℝ) = (Acoef k : ℝ) * ((Acoef k : ℝ) - 1) / 2 := by
            rw [hs2card, card_bipartiteGraphs_two, Nat.cast_choose_two]
          rw [hcardR]
          ring
  have hrest : |∑ T ∈ Srest, F T|
      ≤ Nk k * ((k : ℝ) - 1) * h ^ 2 := by
    have hk0 : 0 ≤ (k : ℝ) - 1 := by
      have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hpt : ∀ T ∈ Srest, |F T| ≤ ((k : ℝ) - 1) * h ^ 2 := by
      intro T hT
      have hTpow : T ∈ (allEdges k).powerset := (Finset.mem_filter.mp hT).1
      have hP : (G T).IsBipartite := (Finset.mem_filter.mp hT).2.1
      have hne1 : graphRank (G T) ≠ 1 := (Finset.mem_filter.mp hT).2.2.1
      have hne2 : graphRank (G T) ≠ 2 := (Finset.mem_filter.mp hT).2.2.2
      have hrle : graphRank (G T) ≤ k - 1 :=
        graphRank_le_pred_card (by omega : 0 < k) (G T)
      by_cases hr0 : graphRank (G T) = 0
      · dsimp [F]
        rw [if_pos hP, hr0]
        simp
        positivity
      · have hr3 : 3 ≤ graphRank (G T) := by omega
        dsimp [F]
        rw [if_pos hP]
        have hpowle : h ^ (graphRank (G T) - 1) ≤ h ^ 2 := by
          apply pow_le_pow_of_le_one hh0.le hh1
          omega
        have hsign : |(-1 : ℝ) ^ T.card| = 1 := by
          rw [abs_pow]
          norm_num
        calc
          |(-1 : ℝ) ^ T.card * (graphRank (G T) : ℝ) *
              h ^ (graphRank (G T) - 1)|
              = (graphRank (G T) : ℝ) * h ^ (graphRank (G T) - 1) := by
                rw [abs_mul, abs_mul, hsign]
                have hr0R : 0 ≤ (graphRank (G T) : ℝ) := by positivity
                have hpow0 : 0 ≤ h ^ (graphRank (G T) - 1) := pow_nonneg hh0.le _
                rw [abs_of_nonneg hr0R, abs_of_nonneg hpow0]
                ring
          _ ≤ (graphRank (G T) : ℝ) * h ^ 2 := by
                gcongr
          _ ≤ ((k : ℝ) - 1) * h ^ 2 := by
                have hcast : (graphRank (G T) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
                  exact_mod_cast hrle
                have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ k)]
                  norm_num
                have hrleR : (graphRank (G T) : ℝ) ≤ (k : ℝ) - 1 := by
                  rwa [hsub] at hcast
                exact mul_le_mul_of_nonneg_right hrleR (by positivity)
    have habs : |∑ T ∈ Srest, F T| ≤ ∑ T ∈ Srest, |F T| :=
      Finset.abs_sum_le_sum_abs F Srest
    have hsumle : (∑ T ∈ Srest, |F T|)
        ≤ (Srest.card : ℝ) * (((k : ℝ) - 1) * h ^ 2) := by
      calc
        (∑ T ∈ Srest, |F T|) ≤ ∑ T ∈ Srest, ((k : ℝ) - 1) * h ^ 2 :=
          Finset.sum_le_sum hpt
        _ = (Srest.card : ℝ) * (((k : ℝ) - 1) * h ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hcardrest : Srest.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hScard : (S.card : ℝ) = Nk k := by
      have hchoose : Nat.choose k 2 = Acoef k := by
        unfold Acoef
        exact Nat.choose_two_right k
      have hSc : S.card = 2 ^ Acoef k := by
        dsimp [S]
        rw [Finset.card_powerset, card_allEdges, hchoose]
      rw [hSc]
      unfold Nk
      norm_cast
    have hcardrestR : (Srest.card : ℝ) ≤ Nk k := by
      have hcast : (Srest.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcardrest
      linarith
    have hconst0 : 0 ≤ ((k : ℝ) - 1) * h ^ 2 := by
      apply mul_nonneg hk0
      positivity
    calc
      |∑ T ∈ Srest, F T| ≤ ∑ T ∈ Srest, |F T| := habs
      _ ≤ (Srest.card : ℝ) * (((k : ℝ) - 1) * h ^ 2) := hsumle
      _ ≤ Nk k * (((k : ℝ) - 1) * h ^ 2) :=
        mul_le_mul_of_nonneg_right hcardrestR hconst0
      _ = Nk k * ((k : ℝ) - 1) * h ^ 2 := by ring
  have hdecomp : (∑ T ∈ S, F T) = (∑ T ∈ S1, F T) +
      (∑ T ∈ S2, F T) + ∑ T ∈ Srest, F T := by
    let T0 : Finset (Finset (Sym2 (Fin k))) := S1 ∪ S2 ∪ Srest
    have hsub : T0 ⊆ S := by
      intro T hT
      simp only [T0] at hT
      rcases Finset.mem_union.mp hT with h12 | hr
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      · exact (Finset.mem_filter.mp hr).1
    have hzero : ∀ T ∈ S, T ∉ T0 → F T = 0 := by
      intro T hT hTnot
      have hTbip : ¬ (G T).IsBipartite := by
        intro hp
        apply hTnot
        have hmem : T ∈ T0 := by
          by_cases h1 : graphRank (G T) = 1
          · simp [T0, S1, hT, hp, h1]
          · by_cases h2 : graphRank (G T) = 2
            · simp [T0, S2, hT, hp, h2]
            · simp [T0, Srest, hT, hp, h1, h2]
        exact hmem
      dsimp [F]
      rw [if_neg hTbip]
    have hsumS : (∑ T ∈ S, F T) = ∑ T ∈ T0, F T := by
      exact (Finset.sum_subset hsub (fun T hT hnot => hzero T hT hnot)).symm
    have hdisj12 : Disjoint S1 S2 := by
      apply Finset.disjoint_left.mpr
      intro T h1 h2
      have e1 := (Finset.mem_filter.mp h1).2.2
      have e2 := (Finset.mem_filter.mp h2).2.2
      omega
    have hdisj12r : Disjoint (S1 ∪ S2) Srest := by
      apply Finset.disjoint_left.mpr
      intro T h12 hr
      simp only [Finset.mem_union] at h12
      have e := (Finset.mem_filter.mp hr).2.2
      rcases h12 with h1 | h2
      · have e1 := (Finset.mem_filter.mp h1).2.2
        omega
      · have e2 := (Finset.mem_filter.mp h2).2.2
        omega
    rw [hsumS]
    simp only [T0]
    rw [Finset.sum_union hdisj12r, Finset.sum_union hdisj12]
  have hrest2 : |∑ T ∈ Srest, F T|
      ≤ (Acoef k : ℝ) * (Ek k * h ^ 2) := by
    have hEk : (Acoef k : ℝ) * (Ek k * h ^ 2)
        = Nk k * ((k : ℝ) - 1) * h ^ 2 := by
      unfold Ek
      field_simp [ne_of_gt hA0]
    rw [hEk]
    exact hrest
  have hdiff : bkPrime k h / (Acoef k : ℝ)
      = -1 + ((Acoef k : ℝ) - 1) * h + (∑ T ∈ Srest, F T) / (Acoef k : ℝ) := by
    rw [hsum, hdecomp, hF1, hF2]
    field_simp [ne_of_gt hA0]
  have hrestdiv : |(∑ T ∈ Srest, F T) / (Acoef k : ℝ)| ≤ Ek k * h ^ 2 := by
    rw [abs_div]
    rw [abs_of_pos hA0]
    rw [div_le_iff₀ hA0]
    calc
      |∑ T ∈ Srest, F T| ≤ (Acoef k : ℝ) * (Ek k * h ^ 2) := hrest2
      _ = Ek k * h ^ 2 * (Acoef k : ℝ) := by ring
  rw [hdiff]
  have hleabs := le_abs_self ((∑ T ∈ Srest, F T) / (Acoef k : ℝ))
  have hup := le_trans hleabs hrestdiv
  linarith
end UniformTuran
