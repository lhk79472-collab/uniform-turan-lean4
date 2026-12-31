import MathPaper.UniformTuran.TriangleExtension

/-!
# Three-edge path cores

The standard path on four vertices and its core-extension consequence: if
`G` contains a copy of the path `P_4`, then
`Pr(E_G ∩ E) ≤ M^(r(G)+1-|U|) Pr(E_{P} ∩ E)` for any event `E` depending
on the four vertices `U`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Adjacency in the standard path `0 - 1 - 2 - 3` on `Fin 4`. -/
def path4Adj (i j : Fin 4) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The standard three-edge path on `Fin 4`. -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj := path4Adj
  symm := by
    constructor
    intro a b h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  loopless := by
    constructor
    intro a h
    fin_cases a <;> simp [path4Adj] at h

lemma path4Graph_edgeSet_ncard : path4Graph.edgeSet.ncard = 3 := by
  let A : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}
  have hset : path4Graph.edgeSet = (A : Set (Sym2 (Fin 4))) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
        fin_cases a <;> fin_cases b <;> simp [path4Graph, path4Adj, A]
  rw [hset]
  simp [A]

lemma path4Graph_reachable (i j : Fin 4) : path4Graph.Reachable i j := by
  have h01 : path4Graph.Adj 0 1 := by simp [path4Graph, path4Adj]
  have h12 : path4Graph.Adj 1 2 := by simp [path4Graph, path4Adj]
  have h23 : path4Graph.Adj 2 3 := by simp [path4Graph, path4Adj]
  have h01r : path4Graph.Reachable 0 1 := h01.reachable
  have h12r : path4Graph.Reachable 1 2 := h12.reachable
  have h23r : path4Graph.Reachable 2 3 := h23.reachable
  have h02r : path4Graph.Reachable 0 2 := h01r.trans h12r
  have h03r : path4Graph.Reachable 0 3 := h02r.trans h23r
  have h13r : path4Graph.Reachable 1 3 := h12r.trans h23r
  have h10r : path4Graph.Reachable 1 0 := h01r.symm
  have h20r : path4Graph.Reachable 2 0 := h02r.symm
  have h21r : path4Graph.Reachable 2 1 := h12r.symm
  have h30r : path4Graph.Reachable 3 0 := h03r.symm
  have h31r : path4Graph.Reachable 3 1 := h13r.symm
  have h32r : path4Graph.Reachable 3 2 := h23r.symm
  fin_cases i <;> fin_cases j
  all_goals first
    | exact ⟨SimpleGraph.Walk.nil⟩
    | assumption

/-- Map the standard path along an embedding `e` of `Fin 4` into `Fin k`. -/
noncomputable def pathOn (e : Fin 4 ↪ Fin k) : SimpleGraph (Fin k) :=
  path4Graph.map e

lemma pathOn_adj {e : Fin 4 ↪ Fin k} {i j : Fin 4} :
    (pathOn e).Adj (e i) (e j) ↔ path4Graph.Adj i j := by
  simp [pathOn]

lemma pathOn_edges_mem {e : Fin 4 ↪ Fin k} :
    ∀ i j, (pathOn e).Adj i j → i ∈ Finset.univ.image (e : Fin 4 → Fin k) ∧
      j ∈ Finset.univ.image (e : Fin 4 → Fin k) := by
  intro i j hij
  simp only [pathOn, SimpleGraph.map_adj] at hij
  obtain ⟨a, b, hab, rfl, rfl⟩ := hij
  exact ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩,
    Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩

lemma pathOn_connected (e : Fin 4 ↪ Fin k) :
    ∀ i ∈ Finset.univ.image (e : Fin 4 → Fin k), ∀ j ∈
      Finset.univ.image (e : Fin 4 → Fin k), (pathOn e).Reachable i j := by
  intro i hi j hj
  rw [Finset.mem_image] at hi hj
  obtain ⟨a, _, rfl⟩ := hi
  obtain ⟨b, _, rfl⟩ := hj
  obtain ⟨w⟩ := path4Graph_reachable a b
  let f : path4Graph →g pathOn e :=
    { toFun := e
      map_rel' := by
        intro x y hxy
        exact (pathOn_adj).2 hxy }
  exact ⟨w.map f⟩

lemma pathOn_image_card (e : Fin 4 ↪ Fin k) :
    (Finset.univ.image (e : Fin 4 → Fin k)).card = 4 := by
  rw [Finset.card_image_of_injective _ e.injective]
  simp

/-- Core extension for an embedded three-edge path. -/
theorem path4_core_extension [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {G : SimpleGraph (Fin k)} (e : Fin 4 ↪ Fin k) (hle : pathOn e ≤ G)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {E : (Fin k → γ) → Prop} [DecidablePred E]
    (hE : IndepOfSet (Finset.univ.image (e : Fin 4 → Fin k)) E) :
    eventProb μ (fun c => GraphEvent R G c ∧ E c)
      ≤ M ^ (graphRank G + 1 -
          (Finset.univ.image (e : Fin 4 → Fin k)).card) *
        eventProb μ (fun c => GraphEvent R (pathOn e) c ∧ E c) := by
  classical
  have hJ := pathOn_edges_mem (e := e)
  have hconn := pathOn_connected e
  have hU : (Finset.univ.image (e : Fin 4 → Fin k)).Nonempty := by
    have hcard := pathOn_image_card e
    exact Finset.card_pos.mp (by omega)
  exact core_extension hμ hJ hconn hU hle hM0 hM hE

end UniformTuran
