import MathPaper.UniformTuran.BipCompletion

/-!
# Odd closed walks for the odd-reduction step

Non-bipartite graphs have an odd closed walk (from the Mathlib
`isBipartite_iff_forall_walk_even_length` characterization), and a shortest
one exists by well-ordering.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

lemma exists_odd_closed_walk_of_not_bipartite {G : SimpleGraph (Fin k)}
    (h : ¬ G.IsBipartite) :
    ∃ v : Fin k, ∃ w : G.Walk v v, Odd w.length := by
  classical
  by_contra hnot
  push Not at hnot
  apply h
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
  intro v w
  exact hnot v w

/-- A shortest odd closed walk exists. -/
lemma exists_shortest_odd_closed_walk {G : SimpleGraph (Fin k)}
    (h : ¬ G.IsBipartite) :
    ∃ v : Fin k, ∃ w : G.Walk v v,
      Odd w.length ∧ ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ v : Fin k, ∃ w : G.Walk v v, Odd w.length ∧ w.length = n
  have hP : ∃ n, P n := by
    obtain ⟨v, w, hw⟩ := exists_odd_closed_walk_of_not_bipartite h
    exact ⟨w.length, v, w, hw, rfl⟩
  let L := Nat.find hP
  obtain ⟨v, w, hodd, hlen⟩ := Nat.find_spec hP
  refine ⟨v, w, hodd, ?_⟩
  intro u q hq
  rw [hlen]
  exact Nat.find_min' hP ⟨u, q, hq, rfl⟩

/-- A shortest odd closed walk has no repeated vertices at two distinct
internal positions. -/
lemma shortest_odd_closed_walk_no_repeat {G : SimpleGraph (Fin k)} {v : Fin k}
    {w : G.Walk v v} (hodd : Odd w.length)
    (hmin : ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length)
    {i j : ℕ} (hij : i < j) (hj : j < w.length) (heq : w.getVert i = w.getVert j) :
    False := by
  classical
  have hparts : Odd (j - i) ∨ Odd (i + (w.length - j)) := by
    have hwmod : w.length % 2 = 1 := Nat.odd_iff.mp hodd
    have hpar : (j - i) % 2 = 1 ∨ (i + (w.length - j)) % 2 = 1 := by omega
    rcases hpar with h | h
    · exact Or.inl (Nat.odd_iff.mpr h)
    · exact Or.inr (Nat.odd_iff.mpr h)
  rcases hparts with ha | hb
  · -- the middle subwalk from i to j is a shorter odd closed walk
    let q : G.Walk (w.getVert i) (w.getVert i) :=
      ((w.drop i).take (j - i)).copy rfl (by
        rw [SimpleGraph.Walk.drop_getVert]
        have : i + (j - i) = j := by omega
        rw [this]
        exact heq.symm)
    have hqlen : q.length = j - i := by
      simp only [q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length]
      rw [Nat.min_eq_left (by omega)]
    have hqodd : Odd q.length := by rwa [hqlen]
    have hle := hmin (w.getVert i) q hqodd
    have hlt : q.length < w.length := by rw [hqlen]; omega
    omega
  · -- the complementary subwalk v → v is a shorter odd closed walk
    let s : G.Walk (w.getVert i) v :=
      ((w.drop i).drop (j - i)).copy (by
        rw [SimpleGraph.Walk.drop_getVert]
        have : i + (j - i) = j := by omega
        rw [this]
        exact heq.symm) rfl
    let q : G.Walk v v := (w.take i).append s
    have hqlen : q.length = i + (w.length - j) := by
      simp only [q, s, SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length, SimpleGraph.Walk.length_copy]
      rw [Nat.min_eq_left (by omega)]
      omega
    have hqodd : Odd q.length := by rwa [hqlen]
    have hle := hmin v q hqodd
    have hlt : q.length < w.length := by rw [hqlen]; omega
    omega
/-- The first four vertices of a shortest odd closed walk form an embedding
`Fin 4 ↪ Fin k`. -/
noncomputable def firstFourWalkEmbedding {G : SimpleGraph (Fin k)} {v : Fin k}
    {w : G.Walk v v} (hodd : Odd w.length)
    (hmin : ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length)
    (h4 : 4 ≤ w.length) : Fin 4 ↪ Fin k :=
  ⟨fun i => w.getVert i.val, by
    intro i j hij
    by_contra hne
    have hneval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneval with hlt | hlt
    · exact shortest_odd_closed_walk_no_repeat hodd hmin hlt (by omega) hij
    · exact shortest_odd_closed_walk_no_repeat hodd hmin (i := j.val) (j := i.val)
        hlt (by omega) hij.symm⟩

/-- The first three edges of a shortest odd closed walk form a copy of `P_4`
inside the graph. -/
lemma firstFourWalkEmbedding_path_le {G : SimpleGraph (Fin k)} {v : Fin k}
    {w : G.Walk v v} (hodd : Odd w.length)
    (hmin : ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length)
    (h4 : 4 ≤ w.length) :
    pathOn (firstFourWalkEmbedding hodd hmin h4) ≤ G := by
  classical
  intro a b hab
  rw [pathOn, SimpleGraph.map_adj] at hab
  obtain ⟨i, j, hij, rfl, rfl⟩ := hab
  change G.Adj (w.getVert i.val) (w.getVert j.val)
  simp only [path4Graph, path4Adj] at hij
  rcases hij with h | h
  · have hi : i.val < w.length := by have := i.isLt; omega
    rw [← h]
    exact w.adj_getVert_succ hi
  · have hj : j.val < w.length := by have := i.isLt; omega
    rw [← h]
    exact (w.adj_getVert_succ hj).symm

/-- The closing chord of the first three edges of a shortest odd closed walk
is absent. -/
lemma shortest_odd_closed_walk_chord_not_adj {G : SimpleGraph (Fin k)} {v : Fin k}
    {w : G.Walk v v} (hodd : Odd w.length)
    (hmin : ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length)
    (h4 : 4 ≤ w.length) :
    ¬ G.Adj (w.getVert 0) (w.getVert 3) := by
  classical
  intro hadj
  have hadj' : G.Adj v (w.getVert 3) := by simpa using hadj
  let q : G.Walk v v := SimpleGraph.Walk.cons hadj' (w.drop 3)
  have hqlen : q.length = w.length - 2 := by
    simp [q, SimpleGraph.Walk.drop_length]
    omega
  have hqodd : Odd q.length := by
    have hmod : w.length % 2 = 1 := Nat.odd_iff.mp hodd
    rw [hqlen]
    exact Nat.odd_iff.mpr (by omega)
  have hle := hmin v q hqodd
  omega

/-- A graph contains a triangle if it contains a clique on a 3-element set. -/
def ContainsTriangle (G : SimpleGraph (Fin k)) : Prop :=
  ∃ S : Finset (Fin k), S.card = 3 ∧ cliqueOn S ≤ G

lemma containsTriangle_of_odd_closed_walk_length_three {G : SimpleGraph (Fin k)} {v : Fin k}
    {w : G.Walk v v} (hwlen : w.length = 3) : ContainsTriangle G := by
  classical
  let a : Fin k := w.getVert 0
  let b : Fin k := w.getVert 1
  let c : Fin k := w.getVert 2
  have hab : G.Adj a b := by
    simpa [a, b] using w.adj_getVert_succ (i := 0) (by omega)
  have hbc : G.Adj b c := by
    simpa [b, c] using w.adj_getVert_succ (i := 1) (by omega)
  have hca : G.Adj c a := by
    have h := w.adj_getVert_succ (i := 2) (by omega)
    have h3 : w.getVert 3 = v := by
      rw [← hwlen]
      exact w.getVert_length
    have h0 : w.getVert 0 = v := w.getVert_zero
    simpa [a, c, h3, h0] using h
  have habne : a ≠ b := hab.ne
  have hbcne : b ≠ c := hbc.ne
  have hcane : c ≠ a := hca.ne
  refine ⟨{a, b, c}, ?_, ?_⟩
  · simp [Finset.card_insert_of_notMem, habne, hbcne, hcane.symm]
  · intro i j hij
    simp only [cliqueOn_adj] at hij
    obtain ⟨hijne, hiS, hjS⟩ := hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiS hjS
    rcases hiS with rfl | rfl | rfl <;> rcases hjS with rfl | rfl | rfl
    all_goals try exact absurd rfl hijne
    · exact hab
    · exact hca.symm
    · exact hab.symm
    · exact hbc
    · exact hca
    · exact hbc.symm

private lemma oddLengthExists {G : SimpleGraph (Fin k)} (h : ¬ G.IsBipartite) :
    ∃ n, ∃ v : Fin k, ∃ w : G.Walk v v, Odd w.length ∧ w.length = n := by
  classical
  obtain ⟨v, w, hw⟩ := exists_odd_closed_walk_of_not_bipartite h
  exact ⟨w.length, v, w, hw, rfl⟩

noncomputable def oddGirth (G : SimpleGraph (Fin k)) (h : ¬ G.IsBipartite) : ℕ :=
  Nat.find (oddLengthExists h)

lemma oddGirth_spec {G : SimpleGraph (Fin k)} (h : ¬ G.IsBipartite) :
    ∃ v : Fin k, ∃ w : G.Walk v v, Odd w.length ∧ w.length = oddGirth G h := by
  simpa [oddGirth] using Nat.find_spec (oddLengthExists h)

lemma oddGirth_le {G : SimpleGraph (Fin k)} (h : ¬ G.IsBipartite) {v : Fin k}
    {q : G.Walk v v} (hq : Odd q.length) : oddGirth G h ≤ q.length := by
  simpa [oddGirth] using Nat.find_min' (oddLengthExists h) ⟨v, q, hq, rfl⟩

lemma four_le_length_of_shortest_odd_closed_walk {G : SimpleGraph (Fin k)} {v : Fin k}
    {w : G.Walk v v} (hodd : Odd w.length)
    (hmin : ∀ u : Fin k, ∀ q : G.Walk u u, Odd q.length → w.length ≤ q.length)
    (hnotri : ¬ ContainsTriangle G) : 4 ≤ w.length := by
  classical
  have h1 : w.length ≠ 1 := by
    intro h
    have hadj := w.adj_getVert_succ (i := 0) (by omega)
    have hvert : w.getVert 1 = v := by
      rw [← h]
      exact w.getVert_length
    have h0 : w.getVert 0 = v := w.getVert_zero
    rw [h0, hvert] at hadj
    exact hadj.ne rfl
  have h3 : w.length ≠ 3 := by
    intro h
    exact hnotri (containsTriangle_of_odd_closed_walk_length_three h)
  rcases hodd with ⟨m, hm⟩
  omega

end UniformTuran
