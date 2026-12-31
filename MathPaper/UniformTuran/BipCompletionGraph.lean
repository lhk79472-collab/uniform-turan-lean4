import MathPaper.UniformTuran.PathClosure
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The graph-theoretic step of bipartite completion

If a bipartite graph is not complete inside its components with respect to
a 2-colouring `c`, then there are four consecutive vertices on a shortest
path whose closing chord is missing.  This is the step used by the greedy
bipartite completion.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

/-- A graph is complete on the components for a 2-colouring `c` if every two
reachable vertices of opposite colours are adjacent. -/
def IsColorComplete (G : SimpleGraph (Fin k)) (c : G.Coloring Bool) : Prop :=
  ∀ u v, G.Reachable u v → c u ≠ c v → G.Adj u v

set_option maxHeartbeats 1000000 in
/-- If `u,v` are reachable but not adjacent and have different colours, then
a shortest path yields an embedded four-vertex path whose closing chord is
missing. -/
theorem exists_closePath_of_not_complete {G : SimpleGraph (Fin k)} (c : G.Coloring Bool)
    {u v : Fin k} (hR : G.Reachable u v) (hcol : c u ≠ c v) (hnonadj : ¬ G.Adj u v) :
    ∃ e : Fin 4 ↪ Fin k, pathOn e ≤ G ∧ ¬ G.Adj (e 0) (e 3) ∧ c (e 0) ≠ c (e 3) := by
  classical
  obtain ⟨p, hpPath, hpLen⟩ := hR.exists_path_of_dist
  have hne : u ≠ v := by
    intro h
    apply hcol
    rw [h]
  have hlen0 : p.length ≠ 0 := by
    intro h
    cases p with
    | nil => exact hne rfl
    | cons h rest => simp at h
  have hlen1 : p.length ≠ 1 := by
    intro h
    have hdist : G.dist u v = 1 := by rw [← hpLen, h]
    exact hnonadj ((SimpleGraph.dist_eq_one_iff_adj).mp hdist)
  have hnotEven : ¬ Even p.length := by
    rw [SimpleGraph.Coloring.even_length_iff_congr c p]
    intro hiff
    apply hcol
    cases hcu : c u <;> cases hcv : c v <;> simp_all
  have hodd : Odd p.length := Nat.not_even_iff_odd.mp hnotEven
  have hlen3 : 3 ≤ p.length := by
    rcases hodd with ⟨m, hm⟩
    omega
  let f : Fin 4 → Fin k := fun i => p.getVert i.val
  have hnodup : p.support.Nodup := hpPath.support_nodup
  have hfsupp : ∀ i : Fin 4, i.val < p.support.length := by
    intro i
    rw [SimpleGraph.Walk.length_support]
    have := i.isLt
    omega
  have hfget : ∀ i : Fin 4,
      f i = p.support[i.val]'(hfsupp i) := by
    intro i
    exact p.getVert_eq_support_getElem (by omega)
  have hinj : Function.Injective f := by
    intro i j hij
    have hget : p.support[i.val]'(hfsupp i) = p.support[j.val]'(hfsupp j) := by
      rw [← hfget i, ← hfget j]
      exact hij
    have := (List.Nodup.getElem_inj_iff hnodup).mp hget
    exact Fin.ext this
  let e : Fin 4 ↪ Fin k := ⟨f, hinj⟩
  have hpathle : pathOn e ≤ G := by
    intro a b hab
    rw [pathOn, SimpleGraph.map_adj] at hab
    obtain ⟨i, j, hij, hi, hj⟩ := hab
    rw [← hi, ← hj]
    change G.Adj (p.getVert i.val) (p.getVert j.val)
    simp only [path4Graph, path4Adj] at hij
    rcases hij with h | h
    · have hi' : i.val < p.length := by have := i.isLt; omega
      rw [← h]
      exact p.adj_getVert_succ hi'
    · have hj' : j.val < p.length := by have := i.isLt; omega
      rw [← h]
      exact (p.adj_getVert_succ hj').symm
  have hchord : ¬ G.Adj (e 0) (e 3) := by
    intro hadj
    have hadj' : G.Adj u (p.getVert 3) := by simpa [e, f] using hadj
    have hdistle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj' (p.drop 3))
    simp at hdistle
    rw [hpLen] at hdistle
    omega
  have hcol3 : c (e 0) ≠ c (e 3) := by
    change c (p.getVert 0) ≠ c (p.getVert 3)
    intro heq
    have h0 := c.valid (p.adj_getVert_succ (i := 0) (by omega))
    have h1 := c.valid (p.adj_getVert_succ (i := 1) (by omega))
    have h2 := c.valid (p.adj_getVert_succ (i := 2) (by omega))
    cases hc0 : c (p.getVert 0) <;> cases hc1 : c (p.getVert 1) <;>
      cases hc2 : c (p.getVert 2) <;> cases hc3 : c (p.getVert 3) <;> simp_all
  exact ⟨e, hpathle, hchord, hcol3⟩

/-- Replacing a new edge between already reachable vertices by an old walk
does not change reachability. -/
lemma reachable_of_walk_sup_edge {G : SimpleGraph (Fin k)} {a b : Fin k}
    (h : G.Reachable a b) {u v : Fin k}
    (w : (G ⊔ SimpleGraph.edge a b).Walk u v) : G.Reachable u v := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | cons hadj rest ih =>
      apply SimpleGraph.Reachable.trans ?_ ih
      simp only [SimpleGraph.sup_adj] at hadj
      rcases hadj with h1 | h1
      · exact h1.reachable
      · rw [SimpleGraph.edge_adj] at h1
        rcases h1.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact h.symm

lemma reachable_sup_edge_eq_of_reachable {G : SimpleGraph (Fin k)} {a b : Fin k}
    (h : G.Reachable a b) :
    (G ⊔ SimpleGraph.edge a b).Reachable = G.Reachable := by
  funext u v
  apply propext
  constructor
  · intro hr
    obtain ⟨w⟩ := hr
    exact reachable_of_walk_sup_edge h w
  · intro hr
    obtain ⟨w⟩ := hr
    exact ⟨w.mapLe le_sup_left⟩

lemma coloring_sup_edge_valid {G : SimpleGraph (Fin k)} {col : Fin k → Bool}
    (hc : ∀ u v, G.Adj u v → col u ≠ col v) {a b : Fin k} (hab : col a ≠ col b) :
    ∀ u v, (G ⊔ SimpleGraph.edge a b).Adj u v → col u ≠ col v := by
  intro u v huv
  have hsup : G.Adj u v ∨ (SimpleGraph.edge a b).Adj u v := by
    simpa using huv
  rcases hsup with h | h
  · exact hc u v h
  · rw [SimpleGraph.edge_adj] at h
    rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm

/-- Ordered pairs of distinct, reachable, differently coloured but
non-adjacent vertices: the defects that bipartite completion removes. -/
noncomputable def missingPairs (G : SimpleGraph (Fin k)) (col : Fin k → Bool) :
    Finset (Fin k × Fin k) := by
  classical
  exact Finset.univ.filter (fun p =>
    p.1 ≠ p.2 ∧ G.Reachable p.1 p.2 ∧ col p.1 ≠ col p.2 ∧ ¬ G.Adj p.1 p.2)

lemma missingPairs_sup_edge_subset {G : SimpleGraph (Fin k)} {col : Fin k → Bool}
    {a b : Fin k} (hR : G.Reachable a b) :
    missingPairs (G ⊔ SimpleGraph.edge a b) col ⊆ missingPairs G col := by
  classical
  intro p hp
  simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨hne, hRp, hc, hna⟩ := hp
  refine ⟨hne, ?_, hc, ?_⟩
  · rwa [reachable_sup_edge_eq_of_reachable hR] at hRp
  · intro hG
    exact hna (by simp [SimpleGraph.sup_adj, hG])

lemma missingPairs_sup_edge_card_lt {G : SimpleGraph (Fin k)} {col : Fin k → Bool}
    {a b : Fin k} (hne : a ≠ b) (hR : G.Reachable a b) (hc : col a ≠ col b)
    (hnonadj : ¬ G.Adj a b) :
    (missingPairs (G ⊔ SimpleGraph.edge a b) col).card < (missingPairs G col).card := by
  classical
  have hsub := missingPairs_sup_edge_subset (col := col) hR
  have hmem : (a, b) ∈ missingPairs G col := by
    simp [missingPairs, hne, hR, hc, hnonadj]
  have hne_sub : missingPairs (G ⊔ SimpleGraph.edge a b) col ≠ missingPairs G col := by
    intro heq
    have : (a, b) ∈ missingPairs (G ⊔ SimpleGraph.edge a b) col := by
      rw [heq]
      exact hmem
    simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at this
    have hadj : (G ⊔ SimpleGraph.edge a b).Adj a b := by
      simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hne]
    exact this.2.2.2 hadj
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_sub⟩)
end UniformTuran
