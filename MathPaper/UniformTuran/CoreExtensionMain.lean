import MathPaper.UniformTuran.TreeCore

/-!
# The general core-extension estimate (`lem:core-extension`)

This file combines the graph-theoretic spanning-tree construction with the
rooted leaf-integration estimate.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

section CoreExtension

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- **Core extension**: if `G` contains a connected graph `J` on the vertex
set `U`, and `E` depends only on `U`, then extending an event from `J` to `G`
costs at most `M ^ (r(G) - |U| + 1)`, where `r(G)` is the graph rank. -/
theorem core_extension [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {G J : SimpleGraph (Fin k)} {U : Finset (Fin k)}
    (hJ : ∀ i j, J.Adj i j → i ∈ U ∧ j ∈ U)
    (hconnJ : ∀ i ∈ U, ∀ j ∈ U, J.Reachable i j) (hU : U.Nonempty) (hJG : J ≤ G)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {E : (Fin k → γ) → Prop} [DecidablePred E] (hE : IndepOfSet U E) :
    eventProb μ (fun c => GraphEvent R G c ∧ E c)
      ≤ M ^ (graphRank G + 1 - U.card) *
          eventProb μ (fun c => GraphEvent R J c ∧ E c) := by
  classical
  obtain ⟨T, hTJ, hTacyc, hTreach⟩ := J.exists_isAcyclic_reachable_eq_le
  have hTU : ∀ i j, T.Adj i j → i ∈ U ∧ j ∈ U :=
    fun i j h => hJ i j (hTJ h)
  have hconnT : ∀ i ∈ U, ∀ j ∈ U, T.Reachable i j := by
    intro i hi j hj
    rw [hTreach]
    exact hconnJ i hi j hj
  obtain ⟨F, hTF, hFG, hFacyc, hFreach⟩ :=
    G.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic (le_trans hTJ hJG) hTacyc
  obtain ⟨l, hval, hFattach⟩ :=
    exists_attach_list_of_forest hFacyc hTF hTU hconnT
  have hle : attachGraph J l ≤ G := by
    rw [attachGraph_eq_sup_of_le hTJ, hFattach]
    exact sup_le hJG hFG
  have hbound := core_extension_of_le (k := k) (γ := γ) (R := R)
    (J := J) (G := G) (U := U) hμ hJ hM0 hM hE hval hle
  have hlen : l.length = graphRank G + 1 - U.card := by
    have hEq := ncard_edgeSet_attachGraph hTU hval
    rw [hFattach] at hEq
    have hrankF : graphRank F = F.edgeSet.ncard :=
      graphRank_eq_edgeSet_ncard_of_acyclic hFacyc
    have hrankEq : graphRank F = graphRank G :=
      graphRank_eq_of_reachable_eq hFreach
    have hTcard : T.edgeSet.ncard = U.card - 1 :=
      ncard_edgeSet_of_tree_core hTacyc hTJ hJ hconnT hU
    have hUpos : 0 < U.card := Finset.card_pos.mpr hU
    have hFedge : graphRank G = F.edgeSet.ncard := by
      rw [← hrankEq, hrankF]
    rw [hTcard] at hEq
    have hrank : graphRank G = (U.card - 1) + l.length := by
      rw [hFedge, hEq]
    omega
  simpa [hlen] using hbound

end CoreExtension

end UniformTuran
