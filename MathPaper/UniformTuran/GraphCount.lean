import MathPaper.UniformTuran.ForestRank
import MathPaper.UniformTuran.Polynomials
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Counting all simple graphs

There are exactly `2^{binom k 2}` simple graphs on `Fin k`.  This gives the
upper bound `N_k = 2^{A}` on the number of subgraphs of `K_k` used in
Proposition `prop:closure`.
-/

namespace UniformTuran

open Finset

section GraphCount

/-- A simple graph is determined by its edge set, a subset of the non-diagonal
unordered pairs. -/
noncomputable def graphEquivEdgeSubsets (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃
      {s : Set (Sym2 V) // ∀ e ∈ s, e ∈ (Sym2.diagSet)ᶜ} where
  toFun G := ⟨G.edgeSet, fun e he => G.not_isDiag_of_mem_edgeSet he⟩
  invFun s := SimpleGraph.fromEdgeSet s.1
  left_inv G := SimpleGraph.fromEdgeSet_edgeSet G
  right_inv s := by
    apply Subtype.ext
    ext e
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    constructor
    · intro h
      exact h.1
    · intro he
      exact ⟨he, s.2 e he⟩

lemma card_simpleGraph (k : ℕ) :
    Fintype.card (SimpleGraph (Fin k)) = 2 ^ Acoef k := by
  classical
  calc
    Fintype.card (SimpleGraph (Fin k))
        = Fintype.card {s : Set (Sym2 (Fin k)) //
            ∀ e ∈ s, e ∈ (Sym2.diagSet)ᶜ} :=
          Fintype.card_congr (graphEquivEdgeSubsets (Fin k))
    _ = Fintype.card (Set {e : Sym2 (Fin k) // e ∈ (Sym2.diagSet)ᶜ}) :=
          Fintype.card_congr (Equiv.setSubtypeComm _).symm
    _ = 2 ^ Fintype.card {e : Sym2 (Fin k) // e ∈ (Sym2.diagSet)ᶜ} :=
          Fintype.card_set
    _ = 2 ^ Fintype.card {e : Sym2 (Fin k) // ¬ e.IsDiag} := by
          exact congrArg (fun n : ℕ => (2 : ℕ) ^ n)
            (Fintype.card_congr (Equiv.subtypeEquivRight (by intro e; simp)))
    _ = 2 ^ Nat.choose k 2 := by
          rw [Sym2.card_subtype_not_diag]
          simp
    _ = 2 ^ Acoef k := by
          rw [Acoef, ← Nat.choose_two_right k]

lemma card_simpleGraph_le_Nk (k : ℕ) :
    (Fintype.card (SimpleGraph (Fin k)) : ℝ) ≤ Nk k := by
  rw [card_simpleGraph]
  unfold Nk
  norm_cast

end GraphCount

end UniformTuran
