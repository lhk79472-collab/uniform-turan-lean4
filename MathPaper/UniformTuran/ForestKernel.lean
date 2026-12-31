import MathPaper.UniformTuran.OperatorBound

/-!
# Edge-indexed centered kernels and edge residuals

An unordered edge `e` is oriented by its smaller endpoint.  This turns the
centered bad-edge kernels `Z_e` and the edge residual `V_e` of the paper into
functions on `Sym2 (Fin k)`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The edge set of a graph as a finset. -/
noncomputable def graphEdgeFinset (H : SimpleGraph (Fin k)) : Finset (Sym2 (Fin k)) :=
  Finset.univ.filter (fun e : Sym2 (Fin k) => e ∈ H.edgeSet)

lemma mem_graphEdgeFinset {H : SimpleGraph (Fin k)} {e : Sym2 (Fin k)} :
    e ∈ graphEdgeFinset H ↔ e ∈ H.edgeSet := by
  simp [graphEdgeFinset]

/-- Centered bad-edge kernel indexed by unordered edges, oriented by `<`. -/
noncomputable def edgeZ (R : PairRelations k γ) (h : ℝ) (e : Sym2 (Fin k))
    (c : Fin k → γ) : ℝ :=
  Sym2.lift ⟨fun i j =>
      if i < j then centeredBad R i j h c else centeredBad R j i h c, by
    intro i j
    by_cases hij : i < j
    · have hji : ¬ j < i := by omega
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji]
      · have heq : i = j := by omega
        subst heq
        simp⟩ e

/-- Edge residual `V_e` indexed by unordered edges, oriented by `<`. -/
noncomputable def edgeVe (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (e : Sym2 (Fin k)) : ℝ :=
  Sym2.lift ⟨fun i j => if i < j then Ve μ R h i j else Ve μ R h j i, by
    intro i j
    by_cases hij : i < j
    · have hji : ¬ j < i := by omega
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji]
      · have heq : i = j := by omega
        subst heq
        simp⟩ e

lemma edgeZ_mk_of_lt {R : PairRelations k γ} {h : ℝ} {i j : Fin k} (hij : i < j)
    (c : Fin k → γ) : edgeZ R h s(i, j) c = centeredBad R i j h c := by
  simp [edgeZ, hij]

lemma edgeVe_mk_of_lt {μ : γ → ℝ} {R : PairRelations k γ} {h : ℝ}
    {i j : Fin k} (hij : i < j) : edgeVe μ R h s(i, j) = Ve μ R h i j := by
  simp [edgeVe, hij]

lemma h_add_edgeZ_mk_of_lt {R : PairRelations k γ} {h : ℝ} {i j : Fin k}
    (hij : i < j) (c : Fin k → γ) :
    h + edgeZ R h s(i, j) c = (if BadEdge R i j c then (1 : ℝ) else 0) := by
  rw [edgeZ_mk_of_lt hij]
  unfold centeredBad
  ring

lemma edgeZ_mk_of_gt {R : PairRelations k γ} {h : ℝ} {i j : Fin k} (hij : j < i)
    (c : Fin k → γ) : edgeZ R h s(i, j) c = centeredBad R j i h c := by
  have hji : ¬ i < j := by omega
  simp [edgeZ, hji]

noncomputable def edgeBad (R : PairRelations k γ) (c : Fin k → γ)
    (e : Sym2 (Fin k)) : Prop :=
  Sym2.lift ⟨fun i j => if i < j then BadEdge R i j c else BadEdge R j i c, by
    intro i j
    by_cases hij : i < j
    · have hji : ¬ j < i := by omega
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji]
      · have heq : i = j := by omega
        subst heq
        simp⟩ e

lemma edgeBad_mk_iff_of_lt {R : PairRelations k γ} {i j : Fin k} (hij : i < j)
    (c : Fin k → γ) : edgeBad R c s(i, j) ↔ BadEdge R i j c := by
  simp [edgeBad, hij]

lemma edgeBad_mk_iff_of_gt {R : PairRelations k γ} {i j : Fin k} (hij : j < i)
    (c : Fin k → γ) : edgeBad R c s(i, j) ↔ BadEdge R j i c := by
  have hji : ¬ i < j := by omega
  simp [edgeBad, hji]

lemma prod_ite_one_eq_ite {α : Type*} [DecidableEq α] (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∏ e ∈ s, (if P e then (1 : ℝ) else 0)) =
      if (∀ e ∈ s, P e) then 1 else 0 := by
  by_cases h : ∀ e ∈ s, P e
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro e he
    simp [h e he]
  · rw [if_neg h]
    have hex : ∃ e ∈ s, ¬ P e := by
      by_contra hnex
      apply h
      intro e he
      by_contra hPe
      exact hnex ⟨e, he, hPe⟩
    obtain ⟨e, he, hPe⟩ := hex
    exact Finset.prod_eq_zero he (by simp [hPe])

lemma prod_h_add_edgeZ_eq_graphEvent_indicator {R : PairRelations k γ} {h : ℝ}
    (H : SimpleGraph (Fin k)) (c : Fin k → γ) :
    (∏ e ∈ graphEdgeFinset H, (h + edgeZ R h e c)) =
      if GraphEvent R H c then (1 : ℝ) else 0 := by
  classical
  have hfactor : ∀ e ∈ graphEdgeFinset H,
      h + edgeZ R h e c = if edgeBad R c e then (1 : ℝ) else 0 := by
    intro e _
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hij : i < j
      · rw [h_add_edgeZ_mk_of_lt hij]
        simp [edgeBad_mk_iff_of_lt hij]
      · have hji : j < i := by
          have hne : i ≠ j := by
            intro heq
            subst heq
            have hmem : s(i, i) ∈ graphEdgeFinset H := by assumption
            rw [mem_graphEdgeFinset] at hmem
            exact (H.not_isDiag_of_mem_edgeSet hmem) (by simp [Sym2.IsDiag])
          omega
        rw [edgeZ_mk_of_gt hji]
        have hh : h + centeredBad R j i h c =
            (if BadEdge R j i c then (1 : ℝ) else 0) := by
          unfold centeredBad; ring
        rw [hh]
        simp [edgeBad_mk_iff_of_gt hji]
  rw [Finset.prod_congr rfl hfactor, prod_ite_one_eq_ite]
  congr 1
  apply propext
  constructor
  · intro hall i j hij hadj
    have he : s(i, j) ∈ graphEdgeFinset H := by
      rw [mem_graphEdgeFinset]
      exact (SimpleGraph.mem_edgeSet H).mpr hadj
    have hb := hall (s(i, j)) he
    rwa [edgeBad_mk_iff_of_lt hij] at hb
  · intro hGE e he
    rw [mem_graphEdgeFinset] at he
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hij : i < j
      · rw [edgeBad_mk_iff_of_lt hij]
        exact hGE i j hij ((SimpleGraph.mem_edgeSet H).mp he)
      · have hji : j < i := by
          have hne : i ≠ j := by
            intro heq
            subst heq
            exact (H.not_isDiag_of_mem_edgeSet he) (by simp [Sym2.IsDiag])
          omega
        rw [edgeBad_mk_iff_of_gt hji]
        exact hGE j i hji ((SimpleGraph.mem_edgeSet H).mp (by simpa [Sym2.eq_swap] using he))
lemma pGraph_eq_expectWord_prod (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (H : SimpleGraph (Fin k)) :
    pGraph μ R H =
      expectWord μ (fun c => ∏ e ∈ graphEdgeFinset H, (h + edgeZ R h e c)) := by
  classical
  unfold pGraph
  rw [← expectWord_indicator (μ := μ) (P := GraphEvent R H)]
  unfold expectWord
  apply Finset.sum_congr rfl
  intro c _
  change wordWeight μ c * (if GraphEvent R H c then (1 : ℝ) else 0) =
    wordWeight μ c * ∏ e ∈ graphEdgeFinset H, (h + edgeZ R h e c)
  rw [prod_h_add_edgeZ_eq_graphEvent_indicator H c]

end UniformTuran
