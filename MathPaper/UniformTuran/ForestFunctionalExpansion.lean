import MathPaper.UniformTuran.ForestCenteredMoment
import MathPaper.UniformTuran.ClosureFunctional
import MathPaper.UniformTuran.ForestConstants
import MathPaper.UniformTuran.BipCompletion
import MathPaper.UniformTuran.ForestDerivativeBound

/-!
# Starting points for the functional expansion

We record the total residual sums `t` and `V`, and a unified form of the
forest Taylor estimate valid for forests of every size.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- `t = ∑_e Δ_e`, summed over all edges of `K_k`. -/
noncomputable def totalDelta (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) : ℝ :=
  ∑ e ∈ allEdges k, edgeDelta μ R h e

/-- `V = ∑_e V_e`, summed over all edges of `K_k`. -/
noncomputable def totalVe (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) : ℝ :=
  ∑ e ∈ allEdges k, edgeVe μ R h e

/-- The constant and linear part of the forest Taylor expansion. -/
noncomputable def forestTaylorMain (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (T : SimpleGraph (Fin k)) : ℝ :=
  h ^ (graphEdgeFinset T).card +
    h ^ ((graphEdgeFinset T).card - 1) *
      ∑ e ∈ graphEdgeFinset T, edgeDelta μ R h e

lemma forest_taylor_general [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {T : SimpleGraph (Fin k)} (hT : T.IsAcyclic) :
    |pGraph μ R T - forestTaylorMain μ R h T|
      ≤ if 2 ≤ (graphEdgeFinset T).card then
          cr (graphEdgeFinset T).card *
            M ^ ((graphEdgeFinset T).card - 2) *
            ∑ e ∈ graphEdgeFinset T, edgeVe μ R h e
        else 0 := by
  classical
  by_cases hr : 2 ≤ (graphEdgeFinset T).card
  · rw [if_pos hr]
    have hft := forest_taylor (μ := μ) hμ R hM0 hh0 hh1 hhM hM hT hr
    have hEq : pGraph μ R T - forestTaylorMain μ R h T
        = pGraph μ R T - h ^ (graphEdgeFinset T).card -
            h ^ ((graphEdgeFinset T).card - 1) *
              ∑ e ∈ graphEdgeFinset T, edgeDelta μ R h e := by
      unfold forestTaylorMain
      ring
    rw [hEq]
    exact hft
  · rw [if_neg hr]
    have hrlt : (graphEdgeFinset T).card < 2 := by omega
    have hdec := pGraph_taylor_decomposition (μ := μ) hμ R h T
    dsimp only at hdec
    have hrem : (∑ u ∈ (graphEdgeFinset T).powerset,
        if 2 ≤ u.card then h ^ ((graphEdgeFinset T).card - u.card) *
          centeredForestMoment μ R h u else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hsub : u ⊆ graphEdgeFinset T := Finset.mem_powerset.mp hu
      have hle : u.card ≤ (graphEdgeFinset T).card := Finset.card_le_card hsub
      have hn2 : ¬ 2 ≤ u.card := by omega
      simp [hn2]
    rw [hdec, hrem]
    have hsub : forestTaylorMain μ R h T =
        h ^ (graphEdgeFinset T).card +
          h ^ ((graphEdgeFinset T).card - 1) *
            ∑ e ∈ graphEdgeFinset T, edgeDelta μ R h e := rfl
    rw [hsub]
    ring_nf
    simp

set_option maxHeartbeats 1000000 in
lemma pbar_forest_taylor_average [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    (H : SimpleGraph (Fin k)) :
    |pbar μ R H -
        (1 / ((spanningForests H).card : ℝ)) *
          ∑ T ∈ spanningForests H, forestTaylorMain μ R h T|
      ≤ (1 / ((spanningForests H).card : ℝ)) *
          ∑ T ∈ spanningForests H,
            if 2 ≤ (graphEdgeFinset T).card then
              cr (graphEdgeFinset T).card *
                M ^ ((graphEdgeFinset T).card - 2) *
                ∑ e ∈ graphEdgeFinset T, edgeVe μ R h e
            else 0 := by
  classical
  let d : ℕ := (spanningForests H).card
  have hdpos : 0 < d := Finset.card_pos.mpr (spanningForests_nonempty H)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
  have hpbar : pbar μ R H =
      (1 / (d : ℝ)) * ∑ T ∈ spanningForests H, pGraph μ R T := by
    unfold pbar
    rw [div_eq_mul_inv]
    dsimp [d]
    rw [one_div, mul_comm]
  rw [hpbar]
  have hdiff : (1 / (d : ℝ)) * ∑ T ∈ spanningForests H, pGraph μ R T
        - (1 / (d : ℝ)) *
            ∑ T ∈ spanningForests H, forestTaylorMain μ R h T
      = (1 / (d : ℝ)) *
          ∑ T ∈ spanningForests H,
            (pGraph μ R T - forestTaylorMain μ R h T) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    ring
  rw [hdiff]
  rw [abs_mul]
  have hpos : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  rw [abs_of_nonneg hpos]
  calc
    (1 / (d : ℝ)) *
        |∑ T ∈ spanningForests H,
          (pGraph μ R T - forestTaylorMain μ R h T)|
        ≤ (1 / (d : ℝ)) *
          ∑ T ∈ spanningForests H,
            |pGraph μ R T - forestTaylorMain μ R h T| := by
          apply mul_le_mul_of_nonneg_left
          · exact Finset.abs_sum_le_sum_abs _ _
          · exact hpos
    _ ≤ (1 / (d : ℝ)) *
          ∑ T ∈ spanningForests H,
            if 2 ≤ (graphEdgeFinset T).card then
              cr (graphEdgeFinset T).card *
                M ^ ((graphEdgeFinset T).card - 2) *
                ∑ e ∈ graphEdgeFinset T, edgeVe μ R h e
            else 0 := by
          apply mul_le_mul_of_nonneg_left _ hpos
          apply Finset.sum_le_sum
          intro T hT
          have hTacyc : T.IsAcyclic := (mem_spanningForests.mp hT).2.1
          exact forest_taylor_general hμ R hM0 hh0 hh1 hhM hM hTacyc
noncomputable def spanningAverageMain (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (H : SimpleGraph (Fin k)) : ℝ :=
  (1 / ((spanningForests H).card : ℝ)) *
    ∑ T ∈ spanningForests H, forestTaylorMain μ R h T

noncomputable def spanningAverageError (μ : γ → ℝ) (R : PairRelations k γ)
    {M h : ℝ} (H : SimpleGraph (Fin k)) : ℝ :=
  (1 / ((spanningForests H).card : ℝ)) *
    ∑ T ∈ spanningForests H,
      if 2 ≤ (graphEdgeFinset T).card then
        cr (graphEdgeFinset T).card *
          M ^ ((graphEdgeFinset T).card - 2) *
          ∑ e ∈ graphEdgeFinset T, edgeVe μ R h e
      else 0

set_option maxHeartbeats 1000000 in
lemma forestFunctional_averaged_bound [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M) :
    |forestFunctional μ R -
        ∑ T ∈ (allEdges k).powerset,
          if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
            (-1 : ℝ) ^ T.card *
              spanningAverageMain μ R h
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0|
      ≤ ∑ T ∈ (allEdges k).powerset,
          if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
            spanningAverageError μ R (M := M) (h := h)
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0 := by
  classical
  let P : Finset (Sym2 (Fin k)) → Prop := fun T =>
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
  let Ht : Finset (Sym2 (Fin k)) → SimpleGraph (Fin k) := fun T =>
    SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  let F : Finset (Sym2 (Fin k)) → ℝ := fun T =>
    if P T then (-1 : ℝ) ^ T.card * pbar μ R (Ht T) else 0
  let G : Finset (Sym2 (Fin k)) → ℝ := fun T =>
    if P T then (-1 : ℝ) ^ T.card * spanningAverageMain μ R h (Ht T) else 0
  let E : Finset (Sym2 (Fin k)) → ℝ := fun T =>
    if P T then spanningAverageError μ R (M := M) (h := h) (Ht T) else 0
  have hterm : ∀ T : Finset (Sym2 (Fin k)), |F T - G T| ≤ E T := by
    intro T
    by_cases hp : P T
    · have ha := pbar_forest_taylor_average hμ R hM0 hh0 hh1 hhM hM (Ht T)
      dsimp [F, G, E, Ht]
      simp only [if_pos hp]
      rw [← mul_sub]
      rw [abs_mul, abs_pow]
      rw [show |(-1 : ℝ)| = 1 by norm_num]
      rw [one_pow, one_mul]
      exact ha
    · simp [F, G, E, hp]
  have hL : forestFunctional μ R = ∑ T ∈ (allEdges k).powerset, F T := by
    unfold forestFunctional
    apply Finset.sum_congr rfl
    intro T _
    simp only [F, P, Ht]
  have hsumdiff : (∑ T ∈ (allEdges k).powerset, F T)
        - (∑ T ∈ (allEdges k).powerset, G T)
      = ∑ T ∈ (allEdges k).powerset, (F T - G T) := by
    rw [Finset.sum_sub_distrib]
  rw [hL, hsumdiff]
  calc
    |∑ T ∈ (allEdges k).powerset, (F T - G T)|
        ≤ ∑ T ∈ (allEdges k).powerset, |F T - G T| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ (allEdges k).powerset, E T := Finset.sum_le_sum (fun T _ => hterm T)
    _ = ∑ T ∈ (allEdges k).powerset,
          if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
            spanningAverageError μ R (M := M) (h := h)
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0 := by
          apply Finset.sum_congr rfl
          intro T _
          rfl
lemma totalVe_nonneg {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (h : ℝ) : 0 ≤ totalVe μ R h := by
  classical
  unfold totalVe
  apply Finset.sum_nonneg
  intro e _
  exact edgeVe_nonneg hμ R h e
lemma edgeDelta_sq_le_half_edgeVe {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) {i j : Fin k} (hij : i ≠ j) :
    (edgeDelta μ R h s(i, j)) ^ 2 ≤ edgeVe μ R h s(i, j) / 2 := by
  classical
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [edgeDelta_mk_of_lt hlt, edgeVe_mk_of_lt hlt]
    exact Delta_sq_le_half_Ve hμ R hlt h
  · rw [show s(i, j) = s(j, i) from Sym2.eq_swap,
      edgeDelta_mk_of_lt hgt, edgeVe_mk_of_lt hgt]
    exact Delta_sq_le_half_Ve hμ R hgt h

lemma totalDelta_sq_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) :
    (totalDelta μ R h) ^ 2
      ≤ (Acoef k : ℝ) * totalVe μ R h / 2 := by
  classical
  unfold totalDelta totalVe
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (allEdges k) (fun _ : Sym2 (Fin k) => (1 : ℝ)) (fun e => edgeDelta μ R h e)
  have hstep : (∑ e ∈ allEdges k, edgeDelta μ R h e) ^ 2
      ≤ (∑ e ∈ allEdges k, (1 : ℝ) ^ 2) *
        ∑ e ∈ allEdges k, (edgeDelta μ R h e) ^ 2 := by
    simpa [mul_comm, sq] using hcs
  calc
    (∑ e ∈ allEdges k, edgeDelta μ R h e) ^ 2
        ≤ (∑ e ∈ allEdges k, (1 : ℝ) ^ 2) *
            ∑ e ∈ allEdges k, (edgeDelta μ R h e) ^ 2 := hstep
    _ = (Acoef k : ℝ) *
             ∑ e ∈ allEdges k, (edgeDelta μ R h e) ^ 2 := by
          have hcardA : (allEdges k).card = Acoef k := by
            rw [card_allEdges]
            unfold Acoef
            rw [Nat.choose_two_right]
          have hsum1 : (∑ e ∈ allEdges k, (1 : ℝ) ^ 2) = (Acoef k : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp [hcardA]
          rw [hsum1]
    _ ≤ (Acoef k : ℝ) *
          ∑ e ∈ allEdges k, edgeVe μ R h e / 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Finset.sum_le_sum
          intro e he
          have he' : ¬ e.IsDiag := mem_allEdges.mp he
          induction e using Sym2.ind with
          | _ i j =>
            have hne : i ≠ j := by
              intro hij
              subst hij
              exact he' (by simp [Sym2.IsDiag])
            exact edgeDelta_sq_le_half_edgeVe hμ R h hne
    _ = (Acoef k : ℝ) * totalVe μ R h / 2 := by
          unfold totalVe
          have hsumdiv : (∑ e ∈ allEdges k, edgeVe μ R h e / 2)
              = (∑ e ∈ allEdges k, edgeVe μ R h e) / 2 := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro e _
            rw [div_eq_mul_inv]
          rw [hsumdiv]
          ring
set_option maxHeartbeats 1000000 in
theorem functional_expansion_of_sum_identities [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {M h : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    (hmain : (∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
          (-1 : ℝ) ^ T.card *
            spanningAverageMain μ R h
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      = bk k h + bkPrime k h / (Acoef k : ℝ) * totalDelta μ R h)
    (herror : (∑ T ∈ (allEdges k).powerset,
        if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
          spanningAverageError μ R (M := M) (h := h)
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        else 0)
      ≤ Jk k M * totalVe μ R h) :
    |forestFunctional μ R - bk k h -
        bkPrime k h / (Acoef k : ℝ) * totalDelta μ R h|
      ≤ Jk k M * totalVe μ R h := by
  classical
  have havg := forestFunctional_averaged_bound hμ R hM0 hh0 hh1 hhM hM
  have hEq : forestFunctional μ R - bk k h -
        bkPrime k h / (Acoef k : ℝ) * totalDelta μ R h
      = forestFunctional μ R -
        (∑ T ∈ (allEdges k).powerset,
          if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
            (-1 : ℝ) ^ T.card *
              spanningAverageMain μ R h
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0) := by
    rw [hmain]
    ring
  rw [hEq]
  exact havg.trans herror
lemma IsSpanningForest.edgeSet_ncard_eq_graphRank {T H : SimpleGraph (Fin k)}
    (hT : IsSpanningForest T H) : T.edgeSet.ncard = graphRank H := by
  have hreach : T.Reachable = H.Reachable := hT.reachable_eq
  have hrank : graphRank T = graphRank H := graphRank_eq_of_reachable_eq hreach
  rw [← hrank, graphRank_eq_ncard_edgeSet_of_acyclic hT.2.1]

lemma spanningAverageMain_eq {μ : γ → ℝ} (R : PairRelations k γ) (h : ℝ)
    (H : SimpleGraph (Fin k)) :
    spanningAverageMain μ R h H
      = h ^ graphRank H +
        h ^ (graphRank H - 1) *
          ((1 / ((spanningForests H).card : ℝ)) *
            ∑ T ∈ spanningForests H,
              ∑ e ∈ graphEdgeFinset T, edgeDelta μ R h e) := by
  classical
  unfold spanningAverageMain
  let d : ℝ := ((spanningForests H).card : ℝ)
  have hinside : (∑ T ∈ spanningForests H, forestTaylorMain μ R h T)
      = (∑ T ∈ spanningForests H, h ^ graphRank H) +
        ∑ T ∈ spanningForests H,
          h ^ (graphRank H - 1) *
            ∑ e ∈ graphEdgeFinset T, edgeDelta μ R h e := by
    calc
      (∑ T ∈ spanningForests H, forestTaylorMain μ R h T)
          = ∑ T ∈ spanningForests H,
              (h ^ graphRank H +
                h ^ (graphRank H - 1) *
                  ∑ e ∈ graphEdgeFinset T, edgeDelta μ R h e) := by
            apply Finset.sum_congr rfl
            intro T hT
            unfold forestTaylorMain
            have hTsf : IsSpanningForest T H := mem_spanningForests.mp hT
            have hcard : (graphEdgeFinset T).card = graphRank H := by
              rw [graphEdgeFinset_card]
              exact IsSpanningForest.edgeSet_ncard_eq_graphRank hTsf
            rw [hcard]
      _ = (∑ T ∈ spanningForests H, h ^ graphRank H) +
            ∑ T ∈ spanningForests H,
              h ^ (graphRank H - 1) *
                ∑ e ∈ graphEdgeFinset T, edgeDelta μ R h e := by
            rw [Finset.sum_add_distrib]
  rw [hinside]
  rw [mul_add, Finset.sum_const, nsmul_eq_mul]
  have hdpos : d ≠ 0 := by
    have : 0 < (spanningForests H).card := Finset.card_pos.mpr (spanningForests_nonempty H)
    dsimp [d]
    exact_mod_cast (ne_of_gt this)
  have hdpos' : ((spanningForests H).card : ℝ) ≠ 0 := by simpa [d] using hdpos
  field_simp [hdpos']
  rw [Finset.mul_sum]
noncomputable def spanningAverageLinear (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (H : SimpleGraph (Fin k)) : ℝ :=
  h ^ (graphRank H - 1) *
    ((1 / ((spanningForests H).card : ℝ)) *
      ∑ T ∈ spanningForests H,
        ∑ e ∈ graphEdgeFinset T, edgeDelta μ R h e)

lemma spanningAverageMain_eq_const_add_linear {μ : γ → ℝ}
    (R : PairRelations k γ) (h : ℝ) (H : SimpleGraph (Fin k)) :
    spanningAverageMain μ R h H
      = h ^ graphRank H + spanningAverageLinear μ R h H := by
  rw [spanningAverageMain_eq]
  rfl

lemma sum_main_eq_bk_add_linear {μ : γ → ℝ} (R : PairRelations k γ) (h : ℝ)
    (hh : 0 < h) (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x) :
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        (-1 : ℝ) ^ T.card *
          spanningAverageMain μ R h
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
      = bk k h +
        ∑ T ∈ (allEdges k).powerset,
          if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
            (-1 : ℝ) ^ T.card *
              spanningAverageLinear μ R h
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
          else 0 := by
  classical
  have hpoly_h := hpoly h hh
  calc
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        (-1 : ℝ) ^ T.card *
          spanningAverageMain μ R h
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
        = ∑ T ∈ (allEdges k).powerset,
            ((if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
                (-1 : ℝ) ^ T.card *
                  h ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
              else 0) +
              (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
                (-1 : ℝ) ^ T.card *
                  spanningAverageLinear μ R h
                    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
              else 0)) := by
            apply Finset.sum_congr rfl
            intro T _
            by_cases hp : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
            · simp only [hp, if_true]
              rw [spanningAverageMain_eq_const_add_linear]
              ring
            · simp [hp]
    _ = (∑ T ∈ (allEdges k).powerset,
            if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
              (-1 : ℝ) ^ T.card *
                h ^ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
            else 0) +
          ∑ T ∈ (allEdges k).powerset,
            if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
              (-1 : ℝ) ^ T.card *
                spanningAverageLinear μ R h
                  (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
            else 0 := by
            rw [Finset.sum_add_distrib]
    _ = bk k h +
          ∑ T ∈ (allEdges k).powerset,
            if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
              (-1 : ℝ) ^ T.card *
                spanningAverageLinear μ R h
                  (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
            else 0 := by
            rw [hpoly_h]
            unfold bipPolynomial
            rfl
noncomputable def spanningLinearWeight {k : ℕ} (h : ℝ) (H : SimpleGraph (Fin k))
    (e : Sym2 (Fin k)) : ℝ :=
  h ^ (graphRank H - 1) * (1 / ((spanningForests H).card : ℝ)) *
    (∑ T ∈ spanningForests H, if e ∈ graphEdgeFinset T then (1 : ℝ) else 0)

noncomputable def linearCoeff {k : ℕ} (h : ℝ) (e : Sym2 (Fin k)) : ℝ :=
  ∑ T ∈ (allEdges k).powerset,
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
      (-1 : ℝ) ^ T.card *
        spanningLinearWeight h
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e
    else 0

set_option maxHeartbeats 1000000 in
lemma linearSum_eq_sum_linearCoeff {μ : γ → ℝ} (R : PairRelations k γ) (h : ℝ) :
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        (-1 : ℝ) ^ T.card *
          spanningAverageLinear μ R h
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
      = ∑ e ∈ allEdges k, linearCoeff h e * edgeDelta μ R h e := by
  classical
  let S := (allEdges k).powerset
  let Ht : Finset (Sym2 (Fin k)) → SimpleGraph (Fin k) := fun T =>
    SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  let W : Finset (Sym2 (Fin k)) → ℝ := fun T =>
    if (Ht T).IsBipartite then (-1 : ℝ) ^ T.card else 0
  have hinside : ∀ T ∈ S,
      (if (Ht T).IsBipartite then
        (-1 : ℝ) ^ T.card * spanningAverageLinear μ R h (Ht T) else 0)
      = ∑ e ∈ allEdges k,
          (if (Ht T).IsBipartite then
            (-1 : ℝ) ^ T.card * spanningLinearWeight h (Ht T) e else 0) *
          edgeDelta μ R h e := by
    intro T hT
    have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp hT
    have hedgeSub : graphEdgeFinset (Ht T) ⊆ allEdges k := by
      intro e he
      have heS : e ∈ (Ht T).edgeSet := mem_graphEdgeFinset.mp he
      rw [mem_allEdges]
      exact (Ht T).not_isDiag_of_mem_edgeSet heS
    by_cases hp : (Ht T).IsBipartite
    · simp only [hp, if_true]
      unfold spanningAverageLinear
      have hsumEF : ∀ F ∈ spanningForests (Ht T),
          (∑ x ∈ graphEdgeFinset F, edgeDelta μ R h x)
            = ∑ e ∈ allEdges k,
                (if e ∈ graphEdgeFinset F then edgeDelta μ R h e else 0) := by
        intro F _
        have hFsub : graphEdgeFinset F ⊆ allEdges k := by
          intro e he
          have heS : e ∈ F.edgeSet := mem_graphEdgeFinset.mp he
          rw [mem_allEdges]
          exact F.not_isDiag_of_mem_edgeSet heS
        symm
        rw [← Finset.sum_filter]
        congr 1
        ext e
        simp only [Finset.mem_filter]
        constructor
        · intro he
          exact he.2
        · intro he
          exact ⟨hFsub he, he⟩
      rw [Finset.sum_congr rfl (fun F hF => hsumEF F hF)]
      rw [Finset.sum_comm]
      unfold spanningLinearWeight
      have hinner : ∀ e : Sym2 (Fin k),
          (∑ F ∈ spanningForests (Ht T),
              (if e ∈ graphEdgeFinset F then edgeDelta μ R h e else 0))
            = (∑ F ∈ spanningForests (Ht T),
                (if e ∈ graphEdgeFinset F then (1 : ℝ) else 0)) *
                edgeDelta μ R h e := by
        intro e
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro F _
        by_cases he : e ∈ graphEdgeFinset F <;> simp [he]
      simp_rw [hinner]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro F _
      ring
    · simp [hp]
  calc
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        (-1 : ℝ) ^ T.card *
          spanningAverageLinear μ R h
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
        = ∑ T ∈ S, ∑ e ∈ allEdges k,
            (if (Ht T).IsBipartite then
              (-1 : ℝ) ^ T.card * spanningLinearWeight h (Ht T) e else 0) *
            edgeDelta μ R h e := by
            apply Finset.sum_congr rfl
            intro T hT
            exact hinside T hT
    _ = ∑ e ∈ allEdges k, ∑ T ∈ S,
            (if (Ht T).IsBipartite then
              (-1 : ℝ) ^ T.card * spanningLinearWeight h (Ht T) e else 0) *
            edgeDelta μ R h e := by
            rw [Finset.sum_comm]
    _ = ∑ e ∈ allEdges k, linearCoeff h e * edgeDelta μ R h e := by
            apply Finset.sum_congr rfl
            intro e _
            unfold linearCoeff
            rw [Finset.sum_mul]
set_option maxHeartbeats 2000000 in
lemma sum_linearCoeff_eq_bkPrime {k : ℕ} (hk : 1 ≤ k) {h : ℝ}
    (hh : 0 < h) (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x) :
    (∑ e ∈ allEdges k, linearCoeff h e) = bkPrime k h := by
  classical
  rw [deriv_bk_eq_rankSum hk h hh hpoly]
  unfold linearCoeff
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  by_cases hb : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
  · have hp : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite := hb
    simp only [hp, if_true]
    let H : SimpleGraph (Fin k) := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
    have hW : (∑ e ∈ allEdges k, spanningLinearWeight h H e)
        = h ^ (graphRank H - 1) * (graphRank H : ℝ) := by
      unfold spanningLinearWeight
      have hdpos : ((spanningForests H).card : ℝ) ≠ 0 := by
        have : 0 < (spanningForests H).card :=
          Finset.card_pos.mpr (spanningForests_nonempty H)
        exact_mod_cast (ne_of_gt this)
      have hcardeach : ∀ F ∈ spanningForests H,
          (graphEdgeFinset F).card = graphRank H := by
        intro F hF
        rw [graphEdgeFinset_card]
        exact IsSpanningForest.edgeSet_ncard_eq_graphRank (mem_spanningForests.mp hF)
      calc
        (∑ e ∈ allEdges k,
            h ^ (graphRank H - 1) * (1 / ((spanningForests H).card : ℝ)) *
              (∑ F ∈ spanningForests H,
                if e ∈ graphEdgeFinset F then (1 : ℝ) else 0))
            = (∑ e ∈ allEdges k,
                ∑ F ∈ spanningForests H,
                  h ^ (graphRank H - 1) *
                    (1 / ((spanningForests H).card : ℝ)) *
                    (if e ∈ graphEdgeFinset F then (1 : ℝ) else 0)) := by
              apply Finset.sum_congr rfl
              intro e _
              rw [Finset.mul_sum]
        _ = ∑ F ∈ spanningForests H,
              ∑ e ∈ allEdges k,
                h ^ (graphRank H - 1) *
                  (1 / ((spanningForests H).card : ℝ)) *
                  (if e ∈ graphEdgeFinset F then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ F ∈ spanningForests H,
              h ^ (graphRank H - 1) *
                (1 / ((spanningForests H).card : ℝ)) *
                (graphRank H : ℝ) := by
              apply Finset.sum_congr rfl
              intro F hF
              have hE : (∑ e ∈ allEdges k,
                  if e ∈ graphEdgeFinset F then (1 : ℝ) else 0)
                  = ((graphEdgeFinset F).card : ℝ) := by
                have hFsub : graphEdgeFinset F ⊆ allEdges k := by
                  intro x hx
                  have hxS : x ∈ F.edgeSet := mem_graphEdgeFinset.mp hx
                  rw [mem_allEdges]
                  exact F.not_isDiag_of_mem_edgeSet hxS
                have hfilter : (allEdges k).filter
                    (fun e => e ∈ graphEdgeFinset F) = graphEdgeFinset F := by
                  ext e
                  simp only [Finset.mem_filter]
                  constructor
                  · intro he
                    exact he.2
                  · intro he
                    exact ⟨hFsub he, he⟩
                symm
                rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
                simp
              rw [← Finset.mul_sum, hE, hcardeach F hF]
        _ = h ^ (graphRank H - 1) * (graphRank H : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              field_simp [hdpos]
    calc
      (∑ e ∈ allEdges k,
          (-1 : ℝ) ^ T.card * spanningLinearWeight h H e)
          = (-1 : ℝ) ^ T.card *
              (∑ e ∈ allEdges k, spanningLinearWeight h H e) := by
            rw [Finset.mul_sum]
      _ = (-1 : ℝ) ^ T.card * (h ^ (graphRank H - 1) * (graphRank H : ℝ)) := by rw [hW]
      _ = (-1 : ℝ) ^ T.card * ((graphRank H : ℝ) * h ^ (graphRank H - 1)) := by ring
  · have hp : ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite := hb
    simp [hp]
lemma hmain_of_linearCoeff_const {μ : γ → ℝ} (R : PairRelations k γ) {h c : ℝ}
    (hh : 0 < h) (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x)
    (hconst : ∀ e ∈ allEdges k, linearCoeff h e = c) :
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        (-1 : ℝ) ^ T.card *
          spanningAverageMain μ R h
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
      = bk k h + c * totalDelta μ R h := by
  classical
  rw [sum_main_eq_bk_add_linear R h hh hpoly, linearSum_eq_sum_linearCoeff R h]
  congr 1
  calc
    (∑ e ∈ allEdges k, linearCoeff h e * edgeDelta μ R h e)
        = ∑ e ∈ allEdges k, c * edgeDelta μ R h e := by
          apply Finset.sum_congr rfl
          intro e he
          rw [hconst e he]
    _ = c * totalDelta μ R h := by
          rw [← Finset.mul_sum]
          rfl
lemma hmain_of_linearCoeff_eq {μ : γ → ℝ} (R : PairRelations k γ) {h : ℝ}
    (hh : 0 < h) (hpoly : ∀ x : ℝ, 0 < x → bk k x = bipPolynomial k x)
    (hconst : ∀ e ∈ allEdges k,
      linearCoeff h e = bkPrime k h / (Acoef k : ℝ)) :
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        (-1 : ℝ) ^ T.card *
          spanningAverageMain μ R h
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
      = bk k h + bkPrime k h / (Acoef k : ℝ) * totalDelta μ R h := by
  simpa using hmain_of_linearCoeff_const R hh hpoly hconst
end UniformTuran
