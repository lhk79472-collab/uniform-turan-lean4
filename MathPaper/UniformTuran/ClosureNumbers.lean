import MathPaper.UniformTuran.LeafIntegral

/-!
# Clique graphs and the triangle count `\tau`

This file begins the bookkeeping of closure defects in Section 4:
`cliqueOn S` is the complete graph on a finite set `S` of positions, and
`tau μ R` is the sum of `p(T)` over all triangles `T` in `K_k`.
-/

namespace UniformTuran

open Finset

section Cliques

variable {k : ℕ}

/-- The complete graph on the vertex set `S` (all other vertices are isolated). -/
def cliqueOn (S : Finset (Fin k)) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ i ∈ S ∧ j ∈ S

@[simp] lemma cliqueOn_adj {S : Finset (Fin k)} {i j : Fin k} :
    (cliqueOn S).Adj i j ↔ i ≠ j ∧ i ∈ S ∧ j ∈ S :=
  Iff.rfl

lemma cliqueOn_le_of_subset {S T : Finset (Fin k)} (h : S ⊆ T) :
    cliqueOn S ≤ cliqueOn T := by
  intro i j hij
  simp only [cliqueOn_adj] at hij ⊢
  exact ⟨hij.1, h hij.2.1, h hij.2.2⟩

end Cliques

section Tau

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The three-element subsets of the positions: triangles of `K_k`. -/
noncomputable def triangles (k : ℕ) : Finset (Finset (Fin k)) := by
  classical
  exact Finset.univ.filter (fun S : Finset (Fin k) => S.card = 3)

lemma mem_triangles {k : ℕ} {S : Finset (Fin k)} :
    S ∈ triangles k ↔ S.card = 3 := by
  classical
  unfold triangles
  simp

lemma triangles_card (k : ℕ) : (triangles k).card = Nat.choose k 3 := by
  classical
  unfold triangles
  have h : (Finset.univ : Finset (Fin k)).powersetCard 3 = Finset.univ.filter
      (fun S : Finset (Fin k) => S.card = 3) := by
    ext S
    simp
  rw [← h]
  rw [Finset.card_powersetCard]
  simp

/-- `τ = ∑_{T ≅ K_3} p(T)`, the sum of the bad-edge probabilities of all
triangles of `K_k`. -/
noncomputable def tau (μ : γ → ℝ) (R : PairRelations k γ) : ℝ :=
  ∑ S ∈ triangles k, pGraph μ R (cliqueOn S)

lemma tau_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) (R : PairRelations k γ) :
    0 ≤ tau μ R := by
  classical
  unfold tau
  exact Finset.sum_nonneg (fun S _ => pGraph_nonneg hμ R _)

lemma tau_le_card {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) :
    tau μ R ≤ ((triangles k).card : ℝ) := by
  classical
  unfold tau
  calc
    (∑ S ∈ triangles k, pGraph μ R (cliqueOn S))
        ≤ ∑ S ∈ triangles k, (1 : ℝ) :=
          Finset.sum_le_sum (fun S _ => pGraph_le_one hμ R _)
    _ = ((triangles k).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma tau_le_choose {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) :
    tau μ R ≤ (Nat.choose k 3 : ℝ) := by
  simpa [triangles_card] using tau_le_card hμ R

end Tau

end UniformTuran
