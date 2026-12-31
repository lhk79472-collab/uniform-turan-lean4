import MathPaper.UniformTuran.ForestKernel

/-!
# Taylor expansion over edge subsets

Expanding `pGraph` via `∏ (h + Z_e)` into subset moments
`centeredForestMoment`.  This is the algebraic part of the forest Taylor
estimate.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma expectWord_sum {ι : Type*} [DecidableEq ι] (μ : γ → ℝ)
    (s : Finset ι) (f : ι → (Fin k → γ) → ℝ) :
    expectWord μ (fun c => ∑ i ∈ s, f i c) =
      ∑ i ∈ s, expectWord μ (f i) := by
  classical
  unfold expectWord
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma expectWord_const_mul (μ : γ → ℝ) (a : ℝ) (f : (Fin k → γ) → ℝ) :
    expectWord μ (fun c => a * f c) = a * expectWord μ f := by
  classical
  unfold expectWord
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The centered moment of a finite edge family. -/
noncomputable def centeredForestMoment (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (T : Finset (Sym2 (Fin k))) : ℝ :=
  expectWord μ (fun c => ∏ e ∈ T, edgeZ R h e c)

lemma pGraph_eq_sum_centeredForestMoment (μ : γ → ℝ) (R : PairRelations k γ)
    (h : ℝ) (H : SimpleGraph (Fin k)) :
    pGraph μ R H =
      ∑ t ∈ (graphEdgeFinset H).powerset,
        h ^ t.card * centeredForestMoment μ R h (graphEdgeFinset H \ t) := by
  classical
  let S := graphEdgeFinset H
  rw [pGraph_eq_expectWord_prod]
  have hprod : (fun c : Fin k → γ => ∏ e ∈ S, (h + edgeZ R h e c)) =
      (fun c : Fin k → γ => ∑ t ∈ S.powerset, h ^ t.card *
          ∏ e ∈ S \ t, edgeZ R h e c) := by
    funext c
    rw [Finset.prod_add (fun _ : Sym2 (Fin k) => h) (fun e => edgeZ R h e c)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_const]
  rw [hprod, expectWord_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [expectWord_const_mul]
  rfl

end UniformTuran
