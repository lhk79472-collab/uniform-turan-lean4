import MathPaper.UniformTuran.LeafIntegral
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Four-cycles and the closure defect `\omega`

This file defines the family of labelled four-cycles in `K_k` and the
defect `ω_C = (1/4)∑_{P} p(P) - p(C)` of a four-cycle, as well as the total
`ω = ∑_C ω_C`.  The four spanning paths of `C` are the four graphs obtained by
deleting one edge of `C`.
-/

namespace UniformTuran

open Finset

section FourCycles

variable {k : ℕ}

/-- Adjacency in the standard four-cycle on `Fin 4`. -/
def cycle4Adj (i j : Fin 4) : Prop :=
  (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val

/-- The standard four-cycle graph on `Fin 4`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj := cycle4Adj
  symm := by
    constructor
    intro a b h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  loopless := by
    constructor
    intro a h
    fin_cases a <;> simp [cycle4Adj] at h

/-- A labelled four-cycle graph on the position set `Fin k`. -/
def IsFourCycleGraph (H : SimpleGraph (Fin k)) : Prop :=
  ∃ e : Fin 4 → Fin k, Function.Injective e ∧
    (∀ i j : Fin 4, H.Adj (e i) (e j) ↔ cycle4Adj i j) ∧
    ∀ a b : Fin k, H.Adj a b → ∃ i j : Fin 4, a = e i ∧ b = e j

lemma cycle4Graph_edgeSet_ncard : cycle4Graph.edgeSet.ncard = 4 := by
  let A : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  have hset : cycle4Graph.edgeSet = (A : Set (Sym2 (Fin 4))) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
        rw [SimpleGraph.mem_edgeSet]
        fin_cases a <;> fin_cases b <;> simp [cycle4Graph, cycle4Adj, A]
  rw [hset, Set.ncard_coe_finset]
  decide

lemma IsFourCycleGraph.ncard_edgeSet_eq_four {k : ℕ} {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) : H.edgeSet.ncard = 4 := by
  classical
  obtain ⟨e, he, hiff, hsurj⟩ := hH
  let f : Fin 4 ↪ Fin k := ⟨e, he⟩
  have hmap : H = cycle4Graph.map f := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    constructor
    · intro hab
      obtain ⟨i, j, hi, hj⟩ := hsurj a b hab
      subst a
      subst b
      rw [SimpleGraph.map_adj]
      exact ⟨i, j, (hiff i j).mp hab, rfl, rfl⟩
    · intro hab
      rw [SimpleGraph.map_adj] at hab
      obtain ⟨i, j, hij, hi, hj⟩ := hab
      rw [← hi, ← hj]
      exact (hiff i j).mpr hij
  rw [hmap, SimpleGraph.edgeSet_map f cycle4Graph]
  have hinj : Function.Injective (⇑f.sym2Map) := by
    intro a b h
    exact Sym2.map.injective he h
  rw [Set.ncard_image_of_injective _ hinj]
  exact cycle4Graph_edgeSet_ncard

lemma IsFourCycleGraph.ncard_edgeSet_ge_four {k : ℕ} {H : SimpleGraph (Fin k)}
    (hH : IsFourCycleGraph H) : 4 ≤ H.edgeSet.ncard := by
  classical
  obtain ⟨e, he, hiff, -⟩ := hH
  let f : Fin 4 ↪ Fin k := ⟨e, he⟩
  have hle : cycle4Graph.map (f : Fin 4 → Fin k) ≤ H := by
    intro a b hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨i, j, hij, hi, hj⟩ := hab
    subst a
    subst b
    exact (hiff i j).mpr hij
  have hsub : (cycle4Graph.map (f : Fin 4 → Fin k)).edgeSet ⊆ H.edgeSet :=
    SimpleGraph.edgeSet_mono hle
  have hmono := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [SimpleGraph.edgeSet_map f cycle4Graph] at hmono
  have hsymp : Function.Injective (⇑f.sym2Map) := by
    intro a b h
    exact Sym2.map.injective he h
  rw [Set.ncard_image_of_injective _ hsymp] at hmono
  rw [cycle4Graph_edgeSet_ncard] at hmono
  exact hmono

/-- The finite set of labelled four-cycles in `K_k`. -/
noncomputable def fourCycles (k : ℕ) : Finset (SimpleGraph (Fin k)) := by
  classical
  exact Finset.univ.filter (fun H : SimpleGraph (Fin k) => IsFourCycleGraph H)

end FourCycles

section Omega

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The four-cycle defect `ω_C` (equation `(eq:omega)` of the paper). -/
noncomputable def omegaComponent (μ : γ → ℝ) (R : PairRelations k γ)
    (H : SimpleGraph (Fin k)) : ℝ := by
  classical
  exact (1 / 4 : ℝ) * (∑ e ∈ (Finset.univ.filter
        (fun e : Sym2 (Fin k) => e ∈ H.edgeSet)),
      pGraph μ R (H.deleteEdges ({e} : Set (Sym2 (Fin k)))))
    - pGraph μ R H

/-- Total four-cycle defect `ω = ∑_{C ≅ C_4} ω_C`. -/
noncomputable def omega (μ : γ → ℝ) (R : PairRelations k γ) : ℝ := by
  classical
  exact ∑ H ∈ fourCycles k, omegaComponent μ R H

lemma mem_fourCycles {k : ℕ} {H : SimpleGraph (Fin k)} :
    H ∈ fourCycles k ↔ IsFourCycleGraph H := by
  classical
  unfold fourCycles
  simp

lemma omegaComponent_nonneg_of_four_le {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (R : PairRelations k γ) {H : SimpleGraph (Fin k)} (hcard : 4 ≤ H.edgeSet.ncard) :
    0 ≤ omegaComponent μ R H := by
  classical
  unfold omegaComponent
  let ES : Finset (Sym2 (Fin k)) :=
    Finset.univ.filter (fun e : Sym2 (Fin k) => e ∈ H.edgeSet)
  have hcardeq : ES.card = H.edgeSet.ncard := by
    simpa [ES] using (Set.ncard_eq_toFinset_card' H.edgeSet).symm
  have hpnonneg : 0 ≤ pGraph μ R H := pGraph_nonneg hμ R H
  have hterm : ∀ e ∈ ES,
      pGraph μ R H ≤ pGraph μ R (H.deleteEdges ({e} : Set (Sym2 (Fin k)))) := by
    intro e _
    exact pGraph_anti hμ (SimpleGraph.deleteEdges_le _)
  have hsum : (ES.card : ℝ) * pGraph μ R H
      ≤ ∑ e ∈ ES,
          pGraph μ R (H.deleteEdges ({e} : Set (Sym2 (Fin k)))) := by
    calc
      (ES.card : ℝ) * pGraph μ R H
          = ∑ e ∈ ES, pGraph μ R H := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ ES,
          pGraph μ R (H.deleteEdges ({e} : Set (Sym2 (Fin k)))) :=
            Finset.sum_le_sum hterm
  rw [hcardeq] at hsum
  have h4 : (4 : ℝ) * pGraph μ R H ≤ (H.edgeSet.ncard : ℝ) * pGraph μ R H := by
    gcongr
    exact_mod_cast hcard
  have : (4 : ℝ) * pGraph μ R H ≤
      ∑ e ∈ ES,
        pGraph μ R (H.deleteEdges ({e} : Set (Sym2 (Fin k)))) := le_trans h4 hsum
  nlinarith

lemma omega_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) (R : PairRelations k γ) :
    0 ≤ omega μ R := by
  classical
  unfold omega
  apply Finset.sum_nonneg
  intro H hH
  rw [mem_fourCycles] at hH
  exact omegaComponent_nonneg_of_four_le hμ R hH.ncard_edgeSet_ge_four

end Omega

end UniformTuran
