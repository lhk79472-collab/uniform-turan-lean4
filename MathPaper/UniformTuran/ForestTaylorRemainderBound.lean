import MathPaper.UniformTuran.ForestTaylorRemainder

/-!
# The forest Taylor remainder bound

Assuming the centered forest moment estimate for all subsets of the edge set,
the remainder in `pGraph_taylor_decomposition` is bounded by
`forestTaylorCoeff r * M^(r-2) * ∑ edgeVe`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma edgeVe_nonneg {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (h : ℝ) (e : Sym2 (Fin k)) : 0 ≤ edgeVe μ R h e := by
  classical
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i < j
    · rw [edgeVe_mk_of_lt hij]
      unfold Ve
      apply add_nonneg
      · unfold expectColor
        exact Finset.sum_nonneg
          (fun a _ => mul_nonneg (hμ.1 a) (sq_nonneg _))
      · unfold expectColor
        exact Finset.sum_nonneg
          (fun a _ => mul_nonneg (hμ.1 a) (sq_nonneg _))
    · have hji : ¬ j < i ∨ j < i := by omega
      by_cases hlt : j < i
      · rw [show s(i, j) = s(j, i) from Sym2.eq_swap, edgeVe_mk_of_lt hlt]
        unfold Ve
        apply add_nonneg
        · unfold expectColor
          exact Finset.sum_nonneg
            (fun a _ => mul_nonneg (hμ.1 a) (sq_nonneg _))
        · unfold expectColor
          exact Finset.sum_nonneg
            (fun a _ => mul_nonneg (hμ.1 a) (sq_nonneg _))
      · have heq : i = j := by omega
        subst heq
        rw [show edgeVe μ R h s(i, i) = Ve μ R h i i by simp [edgeVe]]
        unfold Ve
        apply add_nonneg
        · unfold expectColor
          exact Finset.sum_nonneg
            (fun a _ => mul_nonneg (hμ.1 a) (sq_nonneg _))
        · unfold expectColor
          exact Finset.sum_nonneg
            (fun a _ => mul_nonneg (hμ.1 a) (sq_nonneg _))

set_option maxHeartbeats 1000000 in
theorem forest_taylor_remainder_bound {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) (S : Finset (Sym2 (Fin k))) {M : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hhM : h ≤ M)
    (hcenter : ∀ u, u ⊆ S → 2 ≤ u.card →
      |centeredForestMoment μ R h u|
        ≤ (1 / 2) * (2 * M) ^ (u.card - 2) *
            ∑ e ∈ u, edgeVe μ R h e) :
    |∑ u ∈ S.powerset, if 2 ≤ u.card then
        h ^ (S.card - u.card) * centeredForestMoment μ R h u else 0|
      ≤ forestTaylorCoeff S.card * M ^ (S.card - 2) *
          ∑ e ∈ S, edgeVe μ R h e := by
  classical
  let T := S.powerset.filter (fun u => 2 ≤ u.card)
  let V : Sym2 (Fin k) → ℝ := fun e => edgeVe μ R h e
  have hVe0 : ∀ e, 0 ≤ V e := fun e => edgeVe_nonneg hμ R h e
  have hrewrite : (∑ u ∈ S.powerset, if 2 ≤ u.card then
        h ^ (S.card - u.card) * centeredForestMoment μ R h u else 0)
      = ∑ u ∈ T, h ^ (S.card - u.card) * centeredForestMoment μ R h u := by
    dsimp [T]
    rw [Finset.sum_filter]
  rw [hrewrite]
  have hterm : ∀ u ∈ T,
      |h ^ (S.card - u.card) * centeredForestMoment μ R h u|
        ≤ (1 / 2) * M ^ (S.card - 2) * (2 : ℝ) ^ (u.card - 2) *
            ∑ e ∈ u, V e := by
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have huS : u ⊆ S := Finset.mem_powerset.mp hu'.1
    have hu2 : 2 ≤ u.card := hu'.2
    have hucardle : u.card ≤ S.card := Finset.card_le_card huS
    have hpowle : h ^ (S.card - u.card) ≤ M ^ (S.card - u.card) :=
      pow_le_pow_left₀ hh0 hhM _
    have hc := hcenter u huS hu2
    have hsum0 : 0 ≤ ∑ e ∈ u, V e := Finset.sum_nonneg (fun e _ => hVe0 e)
    have hRa : 0 ≤ (1 / 2) * (2 * M) ^ (u.card - 2) *
        ∑ e ∈ u, V e := by positivity
    have h1 : |h ^ (S.card - u.card) * centeredForestMoment μ R h u|
        = h ^ (S.card - u.card) * |centeredForestMoment μ R h u| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh0 _)]
    rw [h1]
    calc
      h ^ (S.card - u.card) * |centeredForestMoment μ R h u|
          ≤ h ^ (S.card - u.card) *
              ((1 / 2) * (2 * M) ^ (u.card - 2) * ∑ e ∈ u, V e) :=
            mul_le_mul_of_nonneg_left hc (pow_nonneg hh0 _)
      _ = h ^ (S.card - u.card) * ((1 / 2) * (2 * M) ^ (u.card - 2)) *
              ∑ e ∈ u, V e := by ring
      _ ≤ M ^ (S.card - u.card) * ((1 / 2) * (2 * M) ^ (u.card - 2)) *
              ∑ e ∈ u, V e := by
            apply mul_le_mul_of_nonneg_right _ hsum0
            exact mul_le_mul_of_nonneg_right hpowle (by positivity)
      _ = (1 / 2) * (M ^ (S.card - u.card) * (2 * M) ^ (u.card - 2)) *
              ∑ e ∈ u, V e := by ring
      _ = (1 / 2) * (M ^ (S.card - 2) * (2 : ℝ) ^ (u.card - 2)) *
              ∑ e ∈ u, V e := by
            have hadd : S.card - u.card + (u.card - 2) = S.card - 2 := by omega
            congr 2
            calc
              M ^ (S.card - u.card) * (2 * M) ^ (u.card - 2)
                  = M ^ (S.card - u.card) *
                      ((2 : ℝ) ^ (u.card - 2) * M ^ (u.card - 2)) := by
                        rw [mul_pow]
              _ = (2 : ℝ) ^ (u.card - 2) *
                    (M ^ (S.card - u.card) * M ^ (u.card - 2)) := by ring
              _ = (2 : ℝ) ^ (u.card - 2) * M ^ (S.card - 2) := by
                    rw [← pow_add, hadd]
              _ = M ^ (S.card - 2) * (2 : ℝ) ^ (u.card - 2) := by ring
      _ = (1 / 2) * M ^ (S.card - 2) * (2 : ℝ) ^ (u.card - 2) *
            ∑ e ∈ u, V e := by ring
  calc
    |∑ u ∈ T, h ^ (S.card - u.card) * centeredForestMoment μ R h u|
        ≤ ∑ u ∈ T, |h ^ (S.card - u.card) * centeredForestMoment μ R h u| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ T,
          (1 / 2) * M ^ (S.card - 2) * (2 : ℝ) ^ (u.card - 2) *
            ∑ e ∈ u, V e := Finset.sum_le_sum hterm
    _ = (1 / 2) * M ^ (S.card - 2) *
          (∑ u ∈ T, (2 : ℝ) ^ (u.card - 2) * ∑ e ∈ u, V e) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          ring
    _ = (1 / 2) * M ^ (S.card - 2) *
          (∑ e ∈ S, V e *
            (∑ s ∈ Finset.range (S.card + 1),
              if 2 ≤ s then (2 : ℝ) ^ (s - 2) *
                ((Nat.choose (S.card - 1) (s - 1)) : ℝ) else 0)) := by
          rw [sum_powerset_two_pow_mul_sum_edges S V]
    _ = forestTaylorCoeff S.card * M ^ (S.card - 2) *
          ∑ e ∈ S, V e := by
          rw [← Finset.sum_mul]
          unfold forestTaylorCoeff
          ring

set_option maxHeartbeats 1000000 in
theorem forest_taylor_of_centered {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) (H : SimpleGraph (Fin k)) {M : ℝ}
    (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hhM : h ≤ M)
    (hcenter : ∀ u, u ⊆ graphEdgeFinset H → 2 ≤ u.card →
      |centeredForestMoment μ R h u|
        ≤ (1 / 2) * (2 * M) ^ (u.card - 2) *
            ∑ e ∈ u, edgeVe μ R h e) :
    |pGraph μ R H - h ^ (graphEdgeFinset H).card -
        h ^ ((graphEdgeFinset H).card - 1) *
          (∑ e ∈ graphEdgeFinset H, edgeDelta μ R h e)|
      ≤ forestTaylorCoeff (graphEdgeFinset H).card *
          M ^ ((graphEdgeFinset H).card - 2) *
          ∑ e ∈ graphEdgeFinset H, edgeVe μ R h e := by
  classical
  have hdec := pGraph_taylor_decomposition hμ R h H
  dsimp only at hdec
  rw [hdec]
  have hrem := forest_taylor_remainder_bound hμ R h (graphEdgeFinset H)
    hM0 hh0 hhM hcenter
  have hsub : (h ^ (graphEdgeFinset H).card +
        h ^ ((graphEdgeFinset H).card - 1) *
            (∑ e ∈ graphEdgeFinset H, edgeDelta μ R h e) +
        ∑ u ∈ (graphEdgeFinset H).powerset,
          (if 2 ≤ u.card then
            h ^ ((graphEdgeFinset H).card - u.card) *
              centeredForestMoment μ R h u else 0)) -
      h ^ (graphEdgeFinset H).card -
      h ^ ((graphEdgeFinset H).card - 1) *
          (∑ e ∈ graphEdgeFinset H, edgeDelta μ R h e)
      = ∑ u ∈ (graphEdgeFinset H).powerset,
          if 2 ≤ u.card then
            h ^ ((graphEdgeFinset H).card - u.card) *
              centeredForestMoment μ R h u else 0 := by ring
  rw [hsub]
  exact hrem
end UniformTuran
