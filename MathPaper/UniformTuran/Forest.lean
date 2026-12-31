import MathPaper.UniformTuran.Weights

/-!
# Graph-indexed intersections of bad events

Section 4 of "Uniform Turán densities of graph suspensions" works with the
probabilities

  `p(H) = Pr(⋂_{e ∈ H} B_e)`

for graphs `H` on the `k` positions.  This file sets up that framework and
relates it to the pair-closure probability `d` of Section 3.
-/

namespace UniformTuran

open Finset

section GraphEvent

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The event that every edge of `H` is bad: `c ∈ E_H = ⋂_{e∈H} B_e`. -/
def GraphEvent (R : PairRelations k γ) (H : SimpleGraph (Fin k)) (c : Fin k → γ) : Prop :=
  ∀ i j : Fin k, i < j → H.Adj i j → (c i, c j) ∉ R i j

/-- `p(H) = Pr(⋂_{e ∈ H} B_e)`: the probability that all edges of `H` are bad. -/
noncomputable def pGraph (μ : γ → ℝ) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : ℝ := by
  classical
  exact eventProb μ (GraphEvent R H)

/-- The event is monotone in the graph: more edges give a smaller event. -/
lemma graphEvent_mono {R : PairRelations k γ} {H H' : SimpleGraph (Fin k)}
    (hHH' : H ≤ H') {c : Fin k → γ} (hc : GraphEvent R H' c) :
    GraphEvent R H c := by
  intro i j hij hadj
  exact hc i j hij (hHH' hadj)

/-- `p` is antitone in the graph. -/
lemma pGraph_anti {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) {R : PairRelations k γ}
    {H H' : SimpleGraph (Fin k)} (hHH' : H ≤ H') :
    pGraph μ R H' ≤ pGraph μ R H := by
  classical
  unfold pGraph
  apply eventProb_mono hμ
  intro c hc
  exact graphEvent_mono hHH' hc

/-- The empty graph imposes no constraint. -/
lemma graphEvent_bot (R : PairRelations k γ) (c : Fin k → γ) :
    GraphEvent R (⊥ : SimpleGraph (Fin k)) c := by
  intro i j _ hadj
  exact absurd hadj (by simp)

/-- `p` of the empty graph is one. -/
lemma pGraph_bot {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) :
    pGraph μ R (⊥ : SimpleGraph (Fin k)) = 1 := by
  classical
  unfold pGraph
  have h : (fun c : Fin k → γ => GraphEvent R (⊥ : SimpleGraph (Fin k)) c)
      = fun _ => True := by
    funext c
    exact propext ⟨fun _ => trivial, fun _ => graphEvent_bot R c⟩
  rw [show (GraphEvent R (⊥ : SimpleGraph (Fin k))) = fun _ => True from h]
  simpa [eventProb] using sum_wordWeight_eq_one (k := k) hμ.2

lemma pGraph_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : 0 ≤ pGraph μ R H := by
  classical
  unfold pGraph
  exact eventProb_nonneg hμ _

lemma pGraph_le_one {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : pGraph μ R H ≤ 1 := by
  classical
  unfold pGraph
  exact eventProb_le_one hμ _

end GraphEvent

end UniformTuran
