import MathPaper.UniformTuran.PathExtension
import MathPaper.UniformTuran.EtaCounting

/-!
# Closing a three-edge path

The four-cycle obtained by adding the edge between the endpoints of a copy
of `P_4`, and its pairing with the cycle-edge pair sum.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Add the closing edge of the path. -/
noncomputable def closePath (e : Fin 4 ↪ Fin k) : SimpleGraph (Fin k) :=
  pathOn e ⊔ SimpleGraph.edge (e 0) (e 3)

lemma cycle4Adj_of_path4Adj {i j : Fin 4} (h : path4Adj i j) : cycle4Adj i j := by
  fin_cases i <;> fin_cases j <;> simp_all [path4Adj, cycle4Adj]

lemma closePath_adj_image_iff (e : Fin 4 ↪ Fin k) (i j : Fin 4) :
    (closePath e).Adj (e i) (e j) ↔ cycle4Adj i j := by
  classical
  fin_cases i <;> fin_cases j <;>
    simp [closePath, pathOn, path4Graph, SimpleGraph.edge_adj, path4Adj, cycle4Adj,
      e.injective.eq_iff]

lemma closePath_eq_cycle4_map (e : Fin 4 ↪ Fin k) :
    closePath e = cycle4Graph.map e := by
  classical
  apply SimpleGraph.ext
  funext a b
  apply propext
  constructor
  · intro hab
    rw [closePath, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
    rcases hab with hpath | ⟨hcase, hne⟩
    · rw [pathOn, SimpleGraph.map_adj] at hpath
      obtain ⟨i, j, hij, rfl, rfl⟩ := hpath
      rw [SimpleGraph.map_adj]
      exact ⟨i, j, cycle4Adj_of_path4Adj hij, rfl, rfl⟩
    · rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst ha; subst hb
        rw [SimpleGraph.map_adj]
        exact ⟨0, 3, by simp [cycle4Graph, cycle4Adj], rfl, rfl⟩
      · subst ha; subst hb
        rw [SimpleGraph.map_adj]
        exact ⟨3, 0, by simp [cycle4Graph, cycle4Adj], rfl, rfl⟩
  · intro hmap
    rw [SimpleGraph.map_adj] at hmap
    obtain ⟨i, j, hij, rfl, rfl⟩ := hmap
    rw [closePath_adj_image_iff]
    exact hij

lemma closePath_isFourCycle (e : Fin 4 ↪ Fin k) :
    IsFourCycleGraph (closePath e) := by
  classical
  refine ⟨e, e.injective, ?_, ?_⟩
  · intro i j
    rw [closePath_eq_cycle4_map, SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have h1 : a = i := e.injective ha
      have h2 : b = j := e.injective hb
      subst a
      subst b
      exact hab
    · intro hij
      exact ⟨i, j, hij, rfl, rfl⟩
  · intro a b hab
    rw [closePath_eq_cycle4_map, SimpleGraph.map_adj] at hab
    obtain ⟨i, j, _, rfl, rfl⟩ := hab
    exact ⟨i, j, rfl, rfl⟩

lemma closePath_closing_mem (e : Fin 4 ↪ Fin k) :
    s(e 0, e 3) ∈ (closePath e).edgeSet := by
  classical
  rw [closePath_eq_cycle4_map, SimpleGraph.edgeSet_map]
  refine ⟨s(0, 3), ?_, ?_⟩
  · simp [cycle4Graph, cycle4Adj]
  · simp

lemma closePath_delete_eq_pathOn (e : Fin 4 ↪ Fin k) :
    (closePath e).deleteEdges ({s(e 0, e 3)} : Set (Sym2 (Fin k))) = pathOn e := by
  classical
  have hnot : s(e 0, e 3) ∉ (pathOn e).edgeSet := by
    intro hm
    have hadj : (pathOn e).Adj (e 0) (e 3) := by simpa using hm
    rw [pathOn_adj] at hadj
    simp [path4Graph, path4Adj] at hadj
  have hne : e 0 ≠ e 3 := by
    intro h
    have := e.injective h
    simp at this
  rw [closePath, SimpleGraph.deleteEdges_sup]
  have hp : (pathOn e).deleteEdges ({s(e 0, e 3)} : Set (Sym2 (Fin k))) = pathOn e := by
    rw [SimpleGraph.deleteEdges_eq_self]
    rw [Set.disjoint_singleton_right]
    exact hnot
  have he : (SimpleGraph.edge (e 0) (e 3)).deleteEdges
      ({s(e 0, e 3)} : Set (Sym2 (Fin k))) = ⊥ := by
    rw [SimpleGraph.deleteEdges_eq_bot]
    intro x hx
    have hx' : x = s(e 0, e 3) := by
      simpa [SimpleGraph.edgeSet_edge_of_ne hne] using hx
    rw [hx']
    simp
  rw [hp, he, sup_bot_eq]

lemma closePath_pair_mem (e : Fin 4 ↪ Fin k) :
    (⟨closePath e, s(e 0, e 3)⟩ : Σ C : SimpleGraph (Fin k), Sym2 (Fin k))
      ∈ cycleEdgePairs k := by
  classical
  rw [mem_cycleEdgePairs]
  refine ⟨?_, ?_⟩
  · unfold fourCycles
    simp [closePath_isFourCycle e]
  · exact closePath_closing_mem e

end UniformTuran
