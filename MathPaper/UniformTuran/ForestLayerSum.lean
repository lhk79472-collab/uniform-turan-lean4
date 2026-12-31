import MathPaper.UniformTuran.ForestFunctionalExpansion
import MathPaper.UniformTuran.VarianceBound

/-!
# Reindexing unordered edges by increasing ordered pairs

`∑_{e∈allEdges k} g e = ∑_i ∑_j [i<j] g s(i,j)`.
This is the basic reindexing used to compare `totalDelta`/`totalVe`
with the layer decomposition.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

lemma sum_allEdges_eq_sum_lt (g : Sym2 (Fin k) → ℝ) :
    (∑ e ∈ allEdges k, g e)
      = ∑ i : Fin k, ∑ j : Fin k, if i < j then g s(i, j) else 0 := by
  classical
  let P : Finset (Fin k × Fin k) :=
    ((Finset.univ : Finset (Fin k)).product (Finset.univ : Finset (Fin k))).filter
      (fun p => p.1 < p.2)
  have hR : (∑ i : Fin k, ∑ j : Fin k, if i < j then g s(i, j) else 0)
      = ∑ p ∈ P, g s(p.1, p.2) := by
    have h1 : (∑ i : Fin k, ∑ j : Fin k, if i < j then g s(i, j) else 0)
        = ∑ p ∈ ((Finset.univ : Finset (Fin k)).product
            (Finset.univ : Finset (Fin k))),
            if p.1 < p.2 then g s(p.1, p.2) else 0 := by
      simpa using (Finset.sum_product (Finset.univ : Finset (Fin k))
        (Finset.univ : Finset (Fin k))
        (fun p : Fin k × Fin k => if p.1 < p.2 then g s(p.1, p.2) else 0)).symm
    have h2 : (∑ p ∈ ((Finset.univ : Finset (Fin k)).product
            (Finset.univ : Finset (Fin k))),
            if p.1 < p.2 then g s(p.1, p.2) else 0)
        = ∑ p ∈ P, g s(p.1, p.2) := by
      dsimp [P]
      rw [Finset.sum_filter]
    exact h1.trans h2
  have hB : (∑ p ∈ P, g s(p.1, p.2)) = ∑ e ∈ allEdges k, g e := by
    apply Finset.sum_bij (fun p _ => s(p.1, p.2))
    · intro p hp
      rw [mem_allEdges]
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [Sym2.mk_isDiag_iff, ne_of_lt hlt]
    · intro p hp q hq hpq
      have hltp : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hltq : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      rw [Sym2.eq_iff] at hpq
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hp1 : p.1.val < p.2.val := hltp
        have hq1 : q.1.val < q.2.val := hltq
        have hv1 : p.1.val = q.2.val := congrArg Fin.val h1
        have hv2 : p.2.val = q.1.val := congrArg Fin.val h2
        omega
    · intro e he
      rw [mem_allEdges] at he
      induction e using Sym2.ind with
      | _ i j =>
        by_cases hij : i < j
        · refine ⟨(i, j), ?_, rfl⟩
          simp [P, hij]
        · have hne : i ≠ j := by
            intro h
            subst h
            exact he (by simp [Sym2.IsDiag])
          have hji : j < i := by omega
          refine ⟨(j, i), ?_, ?_⟩
          · simp [P, hji]
          · exact Sym2.eq_swap
    · intro p _
      rfl
  exact hB.symm.trans hR.symm

lemma totalDelta_eq_sum_lt {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) :
    totalDelta μ R h
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then delta μ R i j - h else 0 := by
  classical
  rw [totalDelta, sum_allEdges_eq_sum_lt (fun e => edgeDelta μ R h e)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [if_pos hij, edgeDelta_mk_of_lt hij]
    unfold Delta
    rw [if_pos hij]
  · rw [if_neg hij, if_neg hij]

lemma totalVe_eq_sum_lt {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) :
    totalVe μ R h
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then Ve μ R h i j else 0 := by
  classical
  rw [totalVe, sum_allEdges_eq_sum_lt (fun e => edgeVe μ R h e)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [if_pos hij, edgeVe_mk_of_lt hij, if_pos hij]
  · rw [if_neg hij, if_neg hij]
lemma layerS_eq_sum_le (hk : 0 < k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations k γ) :
    layerS hk μ R
      = ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
          if s ≤ t then delta μ R (layerPos hk s) (layerSuccPos hk t) else 0 := by
  classical
  unfold layerS layerD0 layerD1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let f : Fin (k - 1) → Fin (k - 1) → ℝ := fun s t =>
    delta μ R (layerPos hk s) (layerSuccPos hk t)
  have hpoint : ∀ t : Fin (k - 1),
      (if s ≤ t then f s t else 0)
        = (if s = t then f s t else 0) + (if s < t then f s t else 0) := by
    intro t
    by_cases hle : s ≤ t
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hne : s ≠ t := ne_of_lt hlt
        simp [hle, hlt, hne]
      · subst t
        simp
    · have hlt : ¬ s < t := fun h => hle (le_of_lt h)
      have hne : s ≠ t := fun h => hle (le_of_eq h)
      simp [hle, hlt, hne]
  rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib]
  have hdiag : (∑ t : Fin (k - 1), if s = t then f s t else 0) = f s s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs
      simp [hbs.symm]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  rw [hdiag]
lemma sum_layer_le_eq_sum_lt (hk : 0 < k) (g : Fin k → Fin k → ℝ) :
    (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s ≤ t then g (layerPos hk s) (layerSuccPos hk t) else 0)
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then g i j else 0 := by
  classical
  let Q : Finset (Fin (k - 1) × Fin (k - 1)) :=
    ((Finset.univ : Finset (Fin (k - 1))).product
      (Finset.univ : Finset (Fin (k - 1)))).filter (fun p => p.1 ≤ p.2)
  let P : Finset (Fin k × Fin k) :=
    ((Finset.univ : Finset (Fin k)).product (Finset.univ : Finset (Fin k))).filter
      (fun p => p.1 < p.2)
  have hL : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s ≤ t then g (layerPos hk s) (layerSuccPos hk t) else 0)
      = ∑ p ∈ Q, g (layerPos hk p.1) (layerSuccPos hk p.2) := by
    have h1 : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
          if s ≤ t then g (layerPos hk s) (layerSuccPos hk t) else 0)
        = ∑ p ∈ ((Finset.univ : Finset (Fin (k - 1))).product
            (Finset.univ : Finset (Fin (k - 1)))),
            if p.1 ≤ p.2 then g (layerPos hk p.1) (layerSuccPos hk p.2) else 0 := by
      simpa using (Finset.sum_product (Finset.univ : Finset (Fin (k - 1)))
        (Finset.univ : Finset (Fin (k - 1)))
        (fun p : Fin (k - 1) × Fin (k - 1) =>
          if p.1 ≤ p.2 then g (layerPos hk p.1) (layerSuccPos hk p.2) else 0)).symm
    have h2 : (∑ p ∈ ((Finset.univ : Finset (Fin (k - 1))).product
            (Finset.univ : Finset (Fin (k - 1)))),
            if p.1 ≤ p.2 then g (layerPos hk p.1) (layerSuccPos hk p.2) else 0)
        = ∑ p ∈ Q, g (layerPos hk p.1) (layerSuccPos hk p.2) := by
      dsimp [Q]
      rw [Finset.sum_filter]
    exact h1.trans h2
  have hR : (∑ i : Fin k, ∑ j : Fin k, if i < j then g i j else 0)
      = ∑ p ∈ P, g p.1 p.2 := by
    have h1 : (∑ i : Fin k, ∑ j : Fin k, if i < j then g i j else 0)
        = ∑ p ∈ ((Finset.univ : Finset (Fin k)).product
            (Finset.univ : Finset (Fin k))),
            if p.1 < p.2 then g p.1 p.2 else 0 := by
      simpa using (Finset.sum_product (Finset.univ : Finset (Fin k))
        (Finset.univ : Finset (Fin k))
        (fun p : Fin k × Fin k => if p.1 < p.2 then g p.1 p.2 else 0)).symm
    have h2 : (∑ p ∈ ((Finset.univ : Finset (Fin k)).product
            (Finset.univ : Finset (Fin k))),
            if p.1 < p.2 then g p.1 p.2 else 0)
        = ∑ p ∈ P, g p.1 p.2 := by
      dsimp [P]
      rw [Finset.sum_filter]
    exact h1.trans h2
  have hB : (∑ p ∈ Q, g (layerPos hk p.1) (layerSuccPos hk p.2))
      = ∑ p ∈ P, g p.1 p.2 := by
    apply Finset.sum_bij
      (fun p _ => (layerPos hk p.1, layerSuccPos hk p.2))
    · intro p hp
      have hle : p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · dsimp [layerPos, layerSuccPos]
        change (p.1 : ℕ) < p.2.val + 1
        omega
    · intro p hp q hq hpq
      have h1 : layerPos hk p.1 = layerPos hk q.1 :=
        congrArg (fun r : Fin k × Fin k => r.1) hpq
      have h2 : layerSuccPos hk p.2 = layerSuccPos hk q.2 :=
        congrArg (fun r : Fin k × Fin k => r.2) hpq
      apply Prod.ext
      · apply Fin.ext
        have hv := congrArg Fin.val h1
        dsimp [layerPos] at hv
        exact hv
      · apply Fin.ext
        have hv := congrArg Fin.val h2
        dsimp [layerSuccPos] at hv
        omega
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hp1 : p.1.val < k - 1 := by
        have := p.2.isLt
        have hv : p.1.val < p.2.val := hlt
        omega
      have hp2 : 1 ≤ p.2.val := by
        have hv : p.1.val < p.2.val := hlt
        omega
      have hp2lt : p.2.val - 1 < k - 1 := by
        have := p.2.isLt
        omega
      let s : Fin (k - 1) := ⟨p.1.val, hp1⟩
      let t : Fin (k - 1) := ⟨p.2.val - 1, hp2lt⟩
      refine ⟨(s, t), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        · change s.val ≤ t.val
          dsimp [s, t]
          have hv : p.1.val < p.2.val := hlt
          omega
      · apply Prod.ext
        · apply Fin.ext
          simp [s, layerPos]
        · apply Fin.ext
          simp [t, layerSuccPos]
          omega
    · intro p _
      rfl
  rw [hL, hB]
  exact hR.symm
lemma layerT_eq_totalDelta (hk : 0 < k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ) :
    layerT hk μ R h = totalDelta μ R h := by
  classical
  have hchoose : Nat.choose k 2 = Acoef k := by
    unfold Acoef
    exact Nat.choose_two_right k
  have hcardP : (∑ i : Fin k, ∑ j : Fin k,
        if i < j then (1 : ℝ) else 0) = (Acoef k : ℝ) := by
    have h := sum_allEdges_eq_sum_lt (fun _ : Sym2 (Fin k) => (1 : ℝ))
    have hsum : (∑ e ∈ allEdges k, (1 : ℝ)) = (Acoef k : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, card_allEdges, hchoose]
      simp
    rw [← h]
    exact hsum
  have hsplit : (∑ i : Fin k, ∑ j : Fin k,
        if i < j then delta μ R i j - h else 0)
      = (∑ i : Fin k, ∑ j : Fin k,
          if i < j then delta μ R i j else 0)
        - h * (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (1 : ℝ) else 0) := by
    calc
      (∑ i : Fin k, ∑ j : Fin k, if i < j then delta μ R i j - h else 0)
          = ∑ i : Fin k, ∑ j : Fin k,
              ((if i < j then delta μ R i j else 0)
                - h * (if i < j then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            by_cases hij : i < j <;> simp [hij] <;> ring
      _ = ∑ i : Fin k,
            ((∑ j : Fin k, if i < j then delta μ R i j else 0)
              - h * (∑ j : Fin k, if i < j then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (∑ i : Fin k, ∑ j : Fin k,
              if i < j then delta μ R i j else 0)
            - h * (∑ i : Fin k, ∑ j : Fin k,
              if i < j then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [layerT, totalDelta_eq_sum_lt, hsplit, hcardP]
  rw [← sum_layer_le_eq_sum_lt hk (fun i j => delta μ R i j)]
  rw [← layerS_eq_sum_le hk μ R]
  unfold layerS
  ring
end UniformTuran
