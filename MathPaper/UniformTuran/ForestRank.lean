import MathPaper.UniformTuran.Forest
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Spanning forests and the averaged functional `\overline p`

This file starts the forest part of Section 4.  A spanning forest of `H` is
defined as a maximal acyclic subgraph of `H`.  We prove that for an acyclic
graph the only spanning forest is the graph itself, hence `\overline p(H)=p(H)`
for forests.
-/

namespace UniformTuran

open Finset

section GraphRank

variable {k : ℕ}

/-- Graphic-matroid rank: `|V| - (# connected components)`. -/
noncomputable def graphRank (H : SimpleGraph (Fin k)) : ℕ :=
  Nat.card (Fin k) - Nat.card H.ConnectedComponent

lemma graphRank_eq_ncard_edgeSet_of_acyclic {H : SimpleGraph (Fin k)}
    (hH : H.IsAcyclic) : graphRank H = H.edgeSet.ncard := by
  have h := hH.ncard_edgeSet_add_card_connectedComponent
  unfold graphRank
  have hk : Nat.card (Fin k) = k := by simp
  omega

end GraphRank

section SpanningForests

variable {k : ℕ}

/-- A spanning forest of `H`: a maximal acyclic subgraph of `H`. -/
def IsSpanningForest (T H : SimpleGraph (Fin k)) : Prop :=
  T ≤ H ∧ T.IsAcyclic ∧
    ∀ U : SimpleGraph (Fin k), T ≤ U → U ≤ H → U.IsAcyclic → U ≤ T

/-- The finite family of spanning forests of `H`. -/
noncomputable def spanningForests (H : SimpleGraph (Fin k)) : Finset (SimpleGraph (Fin k)) := by
  classical
  exact Finset.univ.filter (fun T => IsSpanningForest T H)

lemma mem_spanningForests {H T : SimpleGraph (Fin k)} :
    T ∈ spanningForests H ↔ IsSpanningForest T H := by
  classical
  unfold spanningForests
  simp

lemma isSpanningForest_self_of_acyclic {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic) :
    IsSpanningForest H H := by
  refine ⟨le_rfl, hH, ?_⟩
  intro U _ hUH _
  exact hUH

lemma eq_of_isSpanningForest_of_acyclic {H T : SimpleGraph (Fin k)}
    (hH : H.IsAcyclic) (hT : IsSpanningForest T H) : T = H := by
  obtain ⟨hTH, -, hmax⟩ := hT
  have hHT : H ≤ T := hmax H hTH le_rfl hH
  exact le_antisymm hTH hHT

lemma spanningForests_of_acyclic {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic) :
    spanningForests H = {H} := by
  classical
  ext T
  constructor
  · intro hT
    rw [mem_spanningForests] at hT
    rw [Finset.mem_singleton]
    exact eq_of_isSpanningForest_of_acyclic hH hT
  · intro hT
    rw [Finset.mem_singleton] at hT
    subst T
    rw [mem_spanningForests]
    exact isSpanningForest_self_of_acyclic hH

/-- For a forest `H`, the spanning-forest family is nonempty. -/
lemma spanningForests_nonempty_of_acyclic {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic) :
    (spanningForests H).Nonempty :=
  ⟨H, by rw [mem_spanningForests]; exact isSpanningForest_self_of_acyclic hH⟩

/-- Every graph has a spanning forest (a maximal acyclic subgraph). -/
lemma spanningForests_nonempty (H : SimpleGraph (Fin k)) :
    (spanningForests H).Nonempty := by
  classical
  let s : Finset (SimpleGraph (Fin k)) :=
    Finset.univ.filter (fun T => T ≤ H ∧ T.IsAcyclic)
  have hbot : (⊥ : SimpleGraph (Fin k)) ∈ s := by
    simp [s]
  obtain ⟨T, hTmax⟩ := s.exists_maximal ⟨⊥, hbot⟩
  have hTmem : T ∈ s := hTmax.1
  rw [Finset.mem_filter] at hTmem
  refine ⟨T, ?_⟩
  rw [mem_spanningForests]
  refine ⟨hTmem.2.1, hTmem.2.2, ?_⟩
  intro U hTU hUH hUacyc
  exact hTmax.2 (by
    change U ∈ s
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hUH, hUacyc⟩) hTU

end SpanningForests

section Pbar

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The averaged spanning-forest functional
`\overline p(H) = |\mathcal T(H)|^{-1} \sum_{T \in \mathcal T(H)} p(T)`. -/
noncomputable def pbar (μ : γ → ℝ) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : ℝ :=
  (∑ T ∈ spanningForests H, pGraph μ R T) / ((spanningForests H).card : ℝ)

/-- For a forest, the average is just `p(H)`. -/
lemma pbar_of_acyclic {μ : γ → ℝ} (R : PairRelations k γ)
    {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic) :
    pbar μ R H = pGraph μ R H := by
  classical
  unfold pbar
  rw [spanningForests_of_acyclic hH]
  simp

lemma pbar_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : 0 ≤ pbar μ R H := by
  classical
  unfold pbar
  apply div_nonneg
  · exact Finset.sum_nonneg (fun T _ => pGraph_nonneg hμ R T)
  · exact Nat.cast_nonneg _

lemma pbar_le_one {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : pbar μ R H ≤ 1 := by
  classical
  unfold pbar
  have hsum : (∑ T ∈ spanningForests H, pGraph μ R T)
      ≤ (spanningForests H).card * (1 : ℝ) := by
    calc
      (∑ T ∈ spanningForests H, pGraph μ R T)
          ≤ ∑ T ∈ spanningForests H, (1 : ℝ) :=
            Finset.sum_le_sum (fun T _ => pGraph_le_one hμ R T)
      _ = (spanningForests H).card * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (spanningForests H).card with h0 | hpos
  · simp [h0]
  · have hposR : (0 : ℝ) < ((spanningForests H).card : ℝ) := by exact_mod_cast hpos
    rw [div_le_iff₀ hposR]
    simpa using hsum

lemma pGraph_le_pbar {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : pGraph μ R H ≤ pbar μ R H := by
  classical
  obtain ⟨T0, hT0⟩ := spanningForests_nonempty H
  have hcard_pos : 0 < (spanningForests H).card := Finset.card_pos.mpr ⟨T0, hT0⟩
  have hsum : (spanningForests H).card * pGraph μ R H
      ≤ ∑ T ∈ spanningForests H, pGraph μ R T := by
    calc
      (spanningForests H).card * pGraph μ R H
          = ∑ T ∈ spanningForests H, pGraph μ R H := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ spanningForests H, pGraph μ R T := by
            apply Finset.sum_le_sum
            intro T hT
            rw [mem_spanningForests] at hT
            exact pGraph_anti hμ hT.1
  unfold pbar
  rw [le_div_iff₀ (by exact_mod_cast hcard_pos)]
  simpa [mul_comm] using hsum

lemma pbar_sub_pGraph_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (R : PairRelations k γ) (H : SimpleGraph (Fin k)) :
    0 ≤ pbar μ R H - pGraph μ R H :=
  sub_nonneg.mpr (pGraph_le_pbar hμ R H)

lemma pbar_sub_pGraph_eq_zero_of_acyclic {μ : γ → ℝ} (R : PairRelations k γ)
    {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic) :
    pbar μ R H - pGraph μ R H = 0 := by
  rw [pbar_of_acyclic R hH, sub_self]

lemma pbar_bot {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) :
    pbar μ R (⊥ : SimpleGraph (Fin k)) = 1 := by
  rw [pbar_of_acyclic R (SimpleGraph.isAcyclic_bot), pGraph_bot hμ R]

end Pbar

end UniformTuran
