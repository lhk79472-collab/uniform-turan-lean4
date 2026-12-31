import MathPaper.UniformTuran.BipCompletionGraph

/-!
# Elementary event-probability difference identity

If `Q` implies `P`, then `Pr(P) - Pr(Q)` is the probability of `P` together
with the failure of `Q`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma eventProb_eq_add_of_imp {μ : γ → ℝ}
    {P Q : (Fin k → γ) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ c, Q c → P c) :
    eventProb μ P = eventProb μ Q + eventProb μ (fun c => P c ∧ ¬ Q c) := by
  classical
  unfold eventProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hq : Q c
  · have hp : P c := h c hq
    simp [hq, hp]
  · by_cases hp : P c <;> simp [hq, hp]

lemma eventProb_sub_eq_eventProb_and_not {μ : γ → ℝ}
    {P Q : (Fin k → γ) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ c, Q c → P c) :
    eventProb μ P - eventProb μ Q
      = eventProb μ (fun c => P c ∧ ¬ Q c) := by
  have := eventProb_eq_add_of_imp (μ := μ) h
  linarith

/-- Adding a missing edge to a graph splits the graph-event probability into
the old probability and the event that the new edge fails, while the old
graph is satisfied. -/
lemma eventProb_eq_add_graphEvent_sup_edge {μ : γ → ℝ}
    {R : PairRelations k γ} {G : SimpleGraph (Fin k)} {a b : Fin k}
    (hne : a ≠ b) :
    pGraph μ R G
      = pGraph μ R (G ⊔ SimpleGraph.edge a b)
        + eventProb μ (fun c => GraphEvent R G c ∧
            ¬ (if a < b then BadEdge R a b c else BadEdge R b a c)) := by
  classical
  have hiff := graphEvent_edge_sup (R := R) hne G
  have hsub : ∀ c, GraphEvent R (G ⊔ SimpleGraph.edge a b) c →
      GraphEvent R G c := by
    intro c hc
    rw [sup_comm] at hc
    rw [hiff] at hc
    exact hc.2
  unfold pGraph
  rw [eventProb_eq_add_of_imp (μ := μ) hsub]
  congr 1
  apply eventProb_congr
  intro c
  constructor
  · rintro ⟨hG, hnot⟩
    refine ⟨hG, ?_⟩
    intro hb
    apply hnot
    rw [sup_comm, hiff]
    exact ⟨hb, hG⟩
  · rintro ⟨hG, hnb⟩
    refine ⟨hG, ?_⟩
    intro hG'
    rw [sup_comm] at hG'
    rw [hiff] at hG'
    exact hnb hG'.1

end UniformTuran
