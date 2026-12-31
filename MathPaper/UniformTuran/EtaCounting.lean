import MathPaper.UniformTuran.FourCycles

/-!
# Counting the closure defects `eta_P`

The edges of a four-cycle and the four-cycle itself are paired.  Summing
`p(C - e) - p(C)` over these pairs gives `4 * omega`; consequently the
sum over any subset of distinct path-closing pairs is bounded by `4 * omega`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Pairs `(C,e)` where `C` is a labelled four-cycle and `e` an edge of `C`. -/
noncomputable def cycleEdgePairs (k : ℕ) :
    Finset (Σ C : SimpleGraph (Fin k), Sym2 (Fin k)) := by
  classical
  exact Finset.sigma (fourCycles k)
    (fun C => Finset.univ.filter (fun e => e ∈ C.edgeSet))

lemma mem_cycleEdgePairs {p : Σ C : SimpleGraph (Fin k), Sym2 (Fin k)} :
    p ∈ cycleEdgePairs k ↔
      p.1 ∈ fourCycles k ∧ p.2 ∈ p.1.edgeSet := by
  classical
  unfold cycleEdgePairs
  simp [Finset.mem_sigma, Finset.mem_filter]

/-- Summing the four-cycle path defects over all `(C,e)` equals `4*omega`. -/
lemma four_mul_omega_eq_sum_cycleEdgePairs (μ : γ → ℝ) (R : PairRelations k γ) :
    4 * omega μ R
      = ∑ p ∈ cycleEdgePairs k,
          (pGraph μ R (p.1.deleteEdges ({p.2} : Set (Sym2 (Fin k))))
            - pGraph μ R p.1) := by
  classical
  unfold omega
  rw [Finset.mul_sum]
  rw [cycleEdgePairs, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro C hC
  have hC4 : IsFourCycleGraph C := mem_fourCycles.mp hC
  have hcard4 : C.edgeSet.ncard = 4 := hC4.ncard_edgeSet_eq_four
  let ES : Finset (Sym2 (Fin k)) :=
    Finset.univ.filter (fun e : Sym2 (Fin k) => e ∈ C.edgeSet)
  have hEScard : ES.card = 4 := by
    have h1 : ES.card = C.edgeSet.ncard := by
      simpa [ES] using (Set.ncard_eq_toFinset_card' C.edgeSet).symm
    rw [h1, hcard4]
  unfold omegaComponent
  change 4 * ((1 / 4 : ℝ) * (∑ e ∈ ES,
      pGraph μ R (C.deleteEdges ({e} : Set (Sym2 (Fin k)))))
    - pGraph μ R C)
    = ∑ e ∈ ES, (pGraph μ R (C.deleteEdges ({e} : Set (Sym2 (Fin k))))
      - pGraph μ R C)
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, hEScard, nsmul_eq_mul]
  ring

lemma cycleEdgePairs_term_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (R : PairRelations k γ) {p : Σ C : SimpleGraph (Fin k), Sym2 (Fin k)}
    (hp : p ∈ cycleEdgePairs k) :
    0 ≤ pGraph μ R (p.1.deleteEdges ({p.2} : Set (Sym2 (Fin k))))
        - pGraph μ R p.1 := by
  exact sub_nonneg.mpr (pGraph_anti hμ (SimpleGraph.deleteEdges_le _))

/-- Subset sums of path-closing defects are bounded by `4 * omega`. -/
lemma sum_subset_cycleEdgePairs_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ)
    {s : Finset (Σ C : SimpleGraph (Fin k), Sym2 (Fin k))}
    (hs : s ⊆ cycleEdgePairs k) :
    ∑ p ∈ s, (pGraph μ R (p.1.deleteEdges ({p.2} : Set (Sym2 (Fin k))))
      - pGraph μ R p.1) ≤ 4 * omega μ R := by
  rw [four_mul_omega_eq_sum_cycleEdgePairs]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun p hp _ => cycleEdgePairs_term_nonneg hμ.1 R hp)

end UniformTuran
