import MathPaper.UniformTuran.Residuals

/-!
# Base cases of the forest Taylor estimate

For a forest with zero edges `p = 1`, and for a forest with one edge
`p = δ_e = h + Δ_e`.  These are the exact `r = 0, 1` cases of
Lemma `lem:all-forests`.
-/

namespace UniformTuran

open Finset

section SingleEdge

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma graphEvent_edge_iff {R : PairRelations k γ} {i j : Fin k} (hij : i < j)
    (c : Fin k → γ) :
    GraphEvent R (SimpleGraph.edge i j) c ↔ BadEdge R i j c := by
  classical
  constructor
  · intro h
    exact h i j hij (by simp [SimpleGraph.edge_adj, ne_of_lt hij])
  · intro h p q hpq hadj
    rw [SimpleGraph.edge_adj] at hadj
    have hpq_eq : s(p, q) = s(i, j) := by
      rcases hadj.1 with h1 | h2
      · rw [h1.1, h1.2]
      · rw [h2.1, h2.2, Sym2.eq_swap]
    rw [Sym2.eq_iff] at hpq_eq
    rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd hpq (by omega)

lemma pGraph_edge_eq_delta {μ : γ → ℝ} (R : PairRelations k γ) {i j : Fin k}
    (hij : i < j) :
    pGraph μ R (SimpleGraph.edge i j) = delta μ R i j := by
  classical
  unfold pGraph delta
  apply eventProb_congr
  intro c
  exact graphEvent_edge_iff hij c

lemma pGraph_eq_delta_of_edgeSet_eq {μ : γ → ℝ} (R : PairRelations k γ)
    {H : SimpleGraph (Fin k)} {i j : Fin k} (hij : i < j)
    (hH : H.edgeSet = {s(i, j)}) :
    pGraph μ R H = delta μ R i j := by
  classical
  have hgraph : H = SimpleGraph.edge i j := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    have hmem : H.Adj a b ↔ s(a, b) = s(i, j) := by
      rw [← SimpleGraph.mem_edgeSet, hH]
      simp
    rw [hmem, SimpleGraph.edge_adj]
    constructor
    · intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, rfl⟩, ne_of_lt hij⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩
    · rintro ⟨h | h, hne⟩
      · rw [Sym2.eq_iff]
        exact Or.inl ⟨h.1, h.2⟩
      · rw [Sym2.eq_iff]
        exact Or.inr ⟨h.1, h.2⟩
  rw [hgraph]
  exact pGraph_edge_eq_delta R hij

end SingleEdge

section ForestBase

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma pGraph_forest_zero_edge {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {H : SimpleGraph (Fin k)}
    (hcard : H.edgeSet.ncard = 0) : pGraph μ R H = 1 := by
  have hempty : H = ⊥ := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    constructor
    · intro hab
      have hmem : s(a, b) ∈ H.edgeSet := by simpa using hab
      have hne : H.edgeSet.Nonempty := ⟨s(a, b), hmem⟩
      rw [Set.ncard_eq_zero] at hcard
      exact absurd hmem (by simpa [hcard] using hne)
    · intro hab
      simp at hab
  subst hempty
  exact pGraph_bot hμ R

lemma pGraph_forest_one_edge {μ : γ → ℝ} (R : PairRelations k γ)
    {H : SimpleGraph (Fin k)} (hcard : H.edgeSet.ncard = 1) (h : ℝ) :
    ∃ i j : Fin k, i < j ∧ H.edgeSet = {s(i, j)} ∧
      pGraph μ R H = h + Delta μ R h i j := by
  classical
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hcard
  induction e using Sym2.ind with
  | _ a b =>
      have hne : a ≠ b := by
        intro hab
        subst b
        have hdiag : s(a, a) ∈ H.edgeSet := by rw [he]; simp
        exact (H.not_isDiag_of_mem_edgeSet hdiag) (by simp [Sym2.IsDiag])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨a, b, hlt, he, ?_⟩
        rw [pGraph_eq_delta_of_edgeSet_eq R hlt he]
        unfold Delta
        ring
      · have he' : H.edgeSet = {s(b, a)} := by
          rw [he, Sym2.eq_swap]
        refine ⟨b, a, hgt, he', ?_⟩
        rw [pGraph_eq_delta_of_edgeSet_eq R hgt he']
        unfold Delta
        ring

end ForestBase

end UniformTuran
