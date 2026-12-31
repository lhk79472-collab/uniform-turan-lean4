import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Order

/-!
# Uniform Turán densities: basic definitions

This file starts the Lean translation of
"Uniform Turán densities of graph suspensions".
The definitions are stated for finite hypergraphs represented by a `Finset` of `Finset`s.
-/

namespace UniformTuran

open Finset

/-- A finite hypergraph on a finite vertex type `α`, represented by its edge set. -/
abbrev Hypergraph (α : Type*) [DecidableEq α] := Finset (Finset α)

/-- A hypergraph is `k`-uniform if every edge has `k` vertices. -/
def IsKUniform {α : Type*} [DecidableEq α] (H : Hypergraph α) (k : ℕ) : Prop :=
  ∀ e ∈ H, e.card = k

/-- All `k`-subsets of `α`. -/
noncomputable def completeK (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    Finset (Finset α) := by
  classical
  exact Finset.univ.filter (fun e => e.card = k)

/-- For a `(k-2)`-graph `J`, this is the family `K_k(J)` of all `k`-sets
all of whose `(k-2)`-subsets are edges of `J`. -/
noncomputable def kCoreEdges {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (J : Hypergraph α) : Finset (Finset α) := by
  classical
  exact (completeK α k).filter (fun e => ∀ s ∈ e.powersetCard (k - 2), s ∈ J)

/-- `(d,η,k-2)`-density of a `k`-uniform hypergraph `H` on `α`. -/
noncomputable def IsDense {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hypergraph α) (k : ℕ) (d η : ℝ) : Prop :=
  ∀ J : Hypergraph α,
    ((H ∩ kCoreEdges k J).card : ℝ) ≥
      d * ((kCoreEdges k J).card : ℝ) - η * (Fintype.card α : ℝ) ^ k

/-- `G` occurs as a (not necessarily induced) subhypergraph of `H`. -/
def ContainsCopy {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Hypergraph β) (H : Hypergraph α) : Prop :=
  ∃ f : β → α, Function.Injective f ∧ G.image (fun e => e.image f) ⊆ H

/-- There are arbitrarily large `k`-uniform hypergraphs that are `G`-free and
`(d,η,k-2)`-dense. -/
noncomputable def HasArbitrarilyLargeDense {β : Type*} [DecidableEq β]
    (G : Hypergraph β) (k : ℕ) (d η : ℝ) : Prop :=
  ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧ ∃ H : Hypergraph (Fin n),
    IsKUniform H k ∧ IsDense H k d η ∧ ¬ ContainsCopy G H

/-- The `(k-2)`-uniform Turán density of `G`, as a supremum over `d ∈ [0,1]`. -/
noncomputable def uniformTuránDensity {β : Type*} [DecidableEq β]
    (k : ℕ) (G : Hypergraph β) : ℝ :=
  sSup { d : ℝ | d ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ η : ℝ, 0 < η → HasArbitrarilyLargeDense G k d η }

/-- The `(k-2)`-element core of the `k`-uniform suspension. -/
noncomputable def coreSet (β : Type*) [DecidableEq β] (k : ℕ) :
    Finset (β ⊕ Fin (k - 2)) :=
  Finset.univ.image (Sum.inr : Fin (k - 2) → β ⊕ Fin (k - 2))

/-- The edge of the `k`-uniform suspension of a graph edge `{u,v}`:
the edge `{u,v}` together with the whole `(k-2)`-element core. -/
noncomputable def suspensionEdge {β : Type*} [DecidableEq β] (k : ℕ) (u v : β) :
    Finset (β ⊕ Fin (k - 2)) :=
  coreSet β k ∪ ({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2)))

/-- The `k`-uniform suspension `S_F^(k)` of the finite simple graph `F`. -/
noncomputable def suspension {β : Type*} [Fintype β] [DecidableEq β]
    (F : SimpleGraph β) (k : ℕ) : Hypergraph (β ⊕ Fin (k - 2)) := by
  classical
  exact Finset.univ.filter (fun e => ∃ u v : β, u ≠ v ∧ F.Adj u v ∧ e = suspensionEdge k u v)

/-- Every suspension edge has exactly `k` vertices (for `k ≥ 2`). -/
theorem suspension_isKUniform {β : Type*} [Fintype β] [DecidableEq β]
    (F : SimpleGraph β) (k : ℕ) (hk : 2 ≤ k) : IsKUniform (suspension F k) k := by
  classical
  intro e he
  simp only [suspension, Finset.mem_filter] at he
  obtain ⟨-, u, v, huv, -, rfl⟩ := he
  rw [suspensionEdge, coreSet]
  have hinr : (Finset.univ.image (Sum.inr : Fin (k - 2) → β ⊕ Fin (k - 2))).card = k - 2 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective]
    simp
  have hinl : ({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2))).card = 2 := by
    rw [Finset.card_pair]
    exact fun h => huv (Sum.inl.inj h)
  have hdisj : Disjoint (Finset.univ.image (Sum.inr : Fin (k - 2) → β ⊕ Fin (k - 2)))
      ({Sum.inl u, Sum.inl v} : Finset (β ⊕ Fin (k - 2))) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨i, rfl⟩
    simp at hb
  rw [Finset.card_union_of_disjoint hdisj, hinr, hinl]
  omega

end UniformTuran