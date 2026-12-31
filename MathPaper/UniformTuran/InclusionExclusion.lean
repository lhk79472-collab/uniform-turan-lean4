import MathPaper.UniformTuran.ForestRank

/-!
# Inclusion--exclusion for the pair-closure probability

We express the bad event of an unordered edge, prove the finite
inclusion--exclusion identity `d = ∑_{H⊆E(K_k)} (-1)^{|H|} p(H)` and set up
the sums over all edge sets used in Section 4.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

section SymBad

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The badness of an unordered edge (using the increasing order of its two
endpoints). -/
noncomputable def symBad (R : PairRelations k γ) (c : Fin k → γ)
    (e : Sym2 (Fin k)) : Prop :=
  Sym2.lift ⟨fun i j : Fin k =>
      i ≠ j ∧ (c (min i j), c (max i j)) ∉ R (min i j) (max i j),
    by
      intro i j
      simp [min_comm, max_comm, ne_comm]⟩ e

lemma symBad_mk (R : PairRelations k γ) (c : Fin k → γ) (i j : Fin k) :
    symBad R c s(i, j) ↔
      i ≠ j ∧ (c (min i j), c (max i j)) ∉ R (min i j) (max i j) := by
  unfold symBad
  rfl

lemma graphEvent_iff_symBad {R : PairRelations k γ}
    (H : SimpleGraph (Fin k)) (c : Fin k → γ) :
    GraphEvent R H c ↔ ∀ e ∈ H.edgeSet, symBad R c e := by
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ i j =>
        rw [SimpleGraph.mem_edgeSet] at he
        have hij : i ≠ j := he.ne
        have hgood : ∀ (p q : Fin k), p < q → H.Adj p q → (c p, c q) ∉ R p q := h
        rw [symBad_mk]
        refine ⟨hij, ?_⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hmin : min i j = i := min_eq_left (le_of_lt hlt)
          have hmax : max i j = j := max_eq_right (le_of_lt hlt)
          simpa [hmin, hmax] using hgood i j hlt he
        · have hmin : min i j = j := min_eq_right (le_of_lt hgt)
          have hmax : max i j = i := max_eq_left (le_of_lt hgt)
          have : H.Adj j i := he.symm
          simpa [hmin, hmax] using hgood j i hgt this
  · intro h i j hij hadj
    have he : s(i, j) ∈ H.edgeSet := by simpa using hadj
    have := h s(i, j) he
    rw [symBad_mk] at this
    have hmin : min i j = i := min_eq_left (le_of_lt hij)
    have hmax : max i j = j := max_eq_right (le_of_lt hij)
    simpa [hmin, hmax] using this.2

end SymBad

section Expansion

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α]
    (s : Finset α) (b : α → ℝ) :
    (∏ e ∈ s, (1 - b e))
      = ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ e ∈ T, b e := by
  classical
  have h := Finset.prod_add (fun e => -b e) (fun _ : α => (1 : ℝ)) s
  have hleft : (∏ e ∈ s, (1 - b e)) = ∏ e ∈ s, ((-b e) + 1) := by
    apply Finset.prod_congr rfl
    intro e _
    ring
  rw [hleft, h]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_const_one, mul_one]
  have hneg : (∏ e ∈ T, (-b e))
      = (-1 : ℝ) ^ T.card * ∏ e ∈ T, b e := by
    have hmul : (fun e => -b e) = fun e => (-1 : ℝ) * b e := by
      funext e
      ring
    rw [hmul, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hneg]

/-- The set of all non-diagonal unordered pairs on `Fin k`, i.e. the edge set
of `K_k`. -/
noncomputable def allEdges (k : ℕ) : Finset (Sym2 (Fin k)) := by
  classical
  exact Finset.univ.filter (fun e : Sym2 (Fin k) => ¬ e.IsDiag)

lemma mem_allEdges {k : ℕ} {e : Sym2 (Fin k)} :
    e ∈ allEdges k ↔ ¬ e.IsDiag := by
  classical
  unfold allEdges
  simp

lemma goodWord_iff_no_symBad (R : PairRelations k γ) (c : Fin k → γ) :
    GoodWord R c ↔ ∀ e ∈ allEdges k, ¬ symBad R c e := by
  classical
  constructor
  · intro h e he
    rw [mem_allEdges] at he
    induction e using Sym2.ind with
    | _ i j =>
        have hij : i ≠ j := by
          rw [Sym2.mk_isDiag_iff] at he
          exact he
        rw [symBad_mk]
        push Not
        intro _
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hmin : min i j = i := min_eq_left (le_of_lt hlt)
          have hmax : max i j = j := max_eq_right (le_of_lt hlt)
          simpa [hmin, hmax] using h i j hlt
        · have hmin : min i j = j := min_eq_right (le_of_lt hgt)
          have hmax : max i j = i := max_eq_left (le_of_lt hgt)
          have := h j i hgt
          simpa [hmin, hmax] using this
  · intro h i j hij
    have he : s(i, j) ∈ allEdges k := by
      rw [mem_allEdges]
      rw [Sym2.mk_isDiag_iff]
      exact ne_of_lt hij
    have := h s(i, j) he
    rw [symBad_mk] at this
    have hmin : min i j = i := min_eq_left (le_of_lt hij)
    have hmax : max i j = j := max_eq_right (le_of_lt hij)
    by_contra hbad
    apply this
    exact ⟨ne_of_lt hij, by simpa [hmin, hmax] using hbad⟩

end Expansion

section InclusionExclusion

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The event that all edges in a finite edge set `T` are bad. -/
def BadAll (R : PairRelations k γ) (T : Finset (Sym2 (Fin k))) (c : Fin k → γ) : Prop :=
  ∀ e ∈ T, symBad R c e

noncomputable instance badAllDecidable (R : PairRelations k γ) (T : Finset (Sym2 (Fin k))) :
    DecidablePred (BadAll R T) :=
  fun c => by
    unfold BadAll
    infer_instance

/-- **Full inclusion--exclusion**: the pair-closure probability `d` equals
the signed sum, over all edge subsets of `K_k`, of the probabilities that all
their edges are bad. -/
theorem inclusion_exclusion (μ : γ → ℝ) (R : PairRelations k γ) :
    eventProb μ (GoodWord R)
      = ∑ T ∈ (allEdges k).powerset,
          (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T) := by
  classical
  let E : Finset (Sym2 (Fin k)) := allEdges k
  let b : (Fin k → γ) → Sym2 (Fin k) → ℝ :=
    fun c e => if symBad R c e then (1 : ℝ) else 0
  have hind : ∀ c : Fin k → γ,
      (if GoodWord R c then (1 : ℝ) else 0)
        = ∏ e ∈ E, (1 - b c e) := by
    intro c
    by_cases hg : GoodWord R c
    · rw [if_pos hg]
      symm
      apply Finset.prod_eq_one
      intro e he
      have hnot := (goodWord_iff_no_symBad R c).mp hg e he
      simp [b, hnot]
    · rw [if_neg hg]
      have hnotall : ¬ ∀ e ∈ E, ¬ symBad R c e := by
        intro h
        exact hg ((goodWord_iff_no_symBad R c).mpr h)
      push_neg at hnotall
      obtain ⟨e, he, hbad⟩ := hnotall
      exact (Finset.prod_eq_zero he (by simp [b, hbad])).symm
  have hsum : eventProb μ (GoodWord R)
      = ∑ c : Fin k → γ, wordWeight μ c *
          ∑ T ∈ E.powerset, (-1 : ℝ) ^ T.card * ∏ e ∈ T, b c e := by
    unfold eventProb
    apply Finset.sum_congr rfl
    intro c _
    rw [show (if GoodWord R c then wordWeight μ c else 0)
        = wordWeight μ c * (if GoodWord R c then (1 : ℝ) else 0) from by
          by_cases hg : GoodWord R c <;> simp [hg]]
    rw [hind c]
    rw [prod_one_sub_eq_sum_powerset]
  rw [hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  unfold eventProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hT : BadAll R T c
  · have hT' : ∀ e ∈ T, symBad R c e := hT
    have hprod : (∏ e ∈ T, b c e) = 1 :=
      Finset.prod_eq_one (fun e he => by
        have hs : symBad R c e := hT' e he
        simp [b, hs])
    rw [hprod, if_pos hT]
    ring
  · have hneg : ∃ e ∈ T, ¬ symBad R c e := by
      by_contra h
      apply hT
      intro e he
      by_contra hs
      exact h ⟨e, he, hs⟩
    obtain ⟨e, he, hbad⟩ := hneg
    have hb0 : b c e = 0 := by
      dsimp [b]
      rw [if_neg hbad]
    have hprod : (∏ e ∈ T, b c e) = 0 :=
      Finset.prod_eq_zero he hb0
    rw [hprod, if_neg hT]
    simp

end InclusionExclusion

end UniformTuran
