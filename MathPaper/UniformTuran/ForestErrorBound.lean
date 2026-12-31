import MathPaper.UniformTuran.ForestSymmetry

/-!
# The error sum `herror`

Express the averaged forest Taylor error of a bipartite graph `H` as a weighted
sum over the unconditional edge residuals `edgeVe`, with coefficient depending
on the graph only through its rank and its spanning-forest incidences.
-/

namespace UniformTuran

open Finset

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

attribute [local instance] Classical.propDecidable

noncomputable def spanningErrorWeight (M : ℝ) (h : ℝ) (H : SimpleGraph (Fin k))
    (e : Sym2 (Fin k)) : ℝ :=
  if 2 ≤ graphRank H then
    cr (graphRank H) * M ^ (graphRank H - 2) *
      (1 / ((spanningForests H).card : ℝ)) *
      (∑ F ∈ spanningForests H, if e ∈ graphEdgeFinset F then (1 : ℝ) else 0)
  else 0

set_option maxHeartbeats 2000000 in
lemma spanningAverageError_eq_sum_spanningErrorWeight {μ : γ → ℝ}
    (R : PairRelations k γ) (M h : ℝ) (H : SimpleGraph (Fin k)) :
    spanningAverageError μ R (M := M) (h := h) H
      = ∑ e ∈ allEdges k, spanningErrorWeight M h H e * edgeVe μ R h e := by
  classical
  unfold spanningAverageError spanningErrorWeight
  let r : ℕ := graphRank H
  let d : ℝ := ((spanningForests H).card : ℝ)
  have hcardeach : ∀ F ∈ spanningForests H,
      (graphEdgeFinset F).card = r := by
    intro F hF
    rw [graphEdgeFinset_card]
    exact IsSpanningForest.edgeSet_ncard_eq_graphRank (mem_spanningForests.mp hF)
  have hstep : (∑ F ∈ spanningForests H,
      if 2 ≤ (graphEdgeFinset F).card then
        cr (graphEdgeFinset F).card * M ^ ((graphEdgeFinset F).card - 2) *
          ∑ e ∈ graphEdgeFinset F, edgeVe μ R h e
      else 0)
      = ∑ F ∈ spanningForests H,
          if 2 ≤ r then
            cr r * M ^ (r - 2) * ∑ e ∈ graphEdgeFinset F, edgeVe μ R h e
          else 0 := by
    apply Finset.sum_congr rfl
    intro F hF
    rw [hcardeach F hF]
  rw [hstep]
  by_cases hr : 2 ≤ r
  · have hrR : 2 ≤ graphRank H := by simpa [r] using hr
    simp only [hr, hrR, if_true]
    have hswap : (∑ F ∈ spanningForests H,
          cr r * M ^ (r - 2) * ∑ e ∈ graphEdgeFinset F, edgeVe μ R h e)
        = ∑ e ∈ allEdges k,
            (∑ F ∈ spanningForests H,
              if e ∈ graphEdgeFinset F then cr r * M ^ (r - 2) else 0) *
              edgeVe μ R h e := by
      have h1 : ∀ F ∈ spanningForests H,
          (∑ e ∈ graphEdgeFinset F, edgeVe μ R h e)
            = ∑ e ∈ allEdges k,
                if e ∈ graphEdgeFinset F then edgeVe μ R h e else 0 := by
        intro F hF
        have hFsub : graphEdgeFinset F ⊆ allEdges k := by
          intro e he
          have heS : e ∈ F.edgeSet := mem_graphEdgeFinset.mp he
          rw [mem_allEdges]
          exact F.not_isDiag_of_mem_edgeSet heS
        symm
        rw [← Finset.sum_filter]
        congr 1
        ext e
        simp only [Finset.mem_filter]
        constructor
        · intro he
          exact he.2
        · intro he
          exact ⟨hFsub he, he⟩
      calc
        (∑ F ∈ spanningForests H,
            cr r * M ^ (r - 2) * ∑ e ∈ graphEdgeFinset F, edgeVe μ R h e)
            = ∑ F ∈ spanningForests H, ∑ e ∈ allEdges k,
                cr r * M ^ (r - 2) *
                  (if e ∈ graphEdgeFinset F then edgeVe μ R h e else 0) := by
              apply Finset.sum_congr rfl
              intro F hF
              rw [h1 F hF, Finset.mul_sum]
        _ = ∑ e ∈ allEdges k, ∑ F ∈ spanningForests H,
                cr r * M ^ (r - 2) *
                  (if e ∈ graphEdgeFinset F then edgeVe μ R h e else 0) := by
              rw [Finset.sum_comm]
        _ = ∑ e ∈ allEdges k,
              (∑ F ∈ spanningForests H,
                if e ∈ graphEdgeFinset F then cr r * M ^ (r - 2) else 0) *
                edgeVe μ R h e := by
              apply Finset.sum_congr rfl
              intro e _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro F _
              by_cases he : e ∈ graphEdgeFinset F <;> simp [he]
    dsimp [r] at hswap
    rw [hswap]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hcs : (∑ F ∈ spanningForests H,
          if e ∈ graphEdgeFinset F then
            cr (graphRank H) * M ^ (graphRank H - 2) else 0)
        = (cr (graphRank H) * M ^ (graphRank H - 2)) *
            (∑ F ∈ spanningForests H,
              if e ∈ graphEdgeFinset F then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      by_cases he : e ∈ graphEdgeFinset F <;> simp [he]
    rw [hcs]
    ring
  · have hrR : ¬ 2 ≤ graphRank H := by simpa [r] using hr
    simp [hr, hrR]
noncomputable def errorCoeff (M h : ℝ) (e : Sym2 (Fin k)) : ℝ :=
  ∑ T ∈ (allEdges k).powerset,
    if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
      spanningErrorWeight M h
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e
    else 0

set_option maxHeartbeats 1000000 in
lemma herror_eq_sum_errorCoeff {μ : γ → ℝ} (R : PairRelations k γ) (M h : ℝ) :
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        spanningAverageError μ R (M := M) (h := h)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
      = ∑ e ∈ allEdges k, errorCoeff (k := k) M h e * edgeVe μ R h e := by
  classical
  have hT : ∀ T ∈ (allEdges k).powerset,
      (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        spanningAverageError μ R (M := M) (h := h)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
      = ∑ e ∈ allEdges k,
          (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
            spanningErrorWeight M h
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e
          else 0) * edgeVe μ R h e := by
    intro T _
    by_cases hp : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
    · simp only [hp, if_true]
      rw [spanningAverageError_eq_sum_spanningErrorWeight]
    · simp [hp]
  calc
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        spanningAverageError μ R (M := M) (h := h)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
        = ∑ T ∈ (allEdges k).powerset, ∑ e ∈ allEdges k,
            (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
              spanningErrorWeight M h
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e
            else 0) * edgeVe μ R h e :=
          Finset.sum_congr rfl hT
    _ = ∑ e ∈ allEdges k, ∑ T ∈ (allEdges k).powerset,
            (if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
              spanningErrorWeight M h
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) e
            else 0) * edgeVe μ R h e := by
          rw [Finset.sum_comm]
    _ = ∑ e ∈ allEdges k, errorCoeff (k := k) M h e * edgeVe μ R h e := by
          apply Finset.sum_congr rfl
          intro e _
          congr 1
          unfold errorCoeff
          rw [Finset.sum_mul]
set_option maxHeartbeats 4000000 in
lemma errorCoeff_perm {k : ℕ} (M h : ℝ) (σ : Equiv.Perm (Fin k))
    (e : Sym2 (Fin k)) :
    errorCoeff M h (Sym2.map σ e) = errorCoeff M h e := by
  classical
  let fσ : Sym2 (Fin k) → Sym2 (Fin k) := Sym2.map σ.symm
  have hcomp : Sym2.map σ ∘ Sym2.map σ.symm = id := by
    funext x
    have h := congrArg (fun F : Sym2 (Fin k) → Sym2 (Fin k) => F x)
      (Sym2.map_comp (f := (σ.symm : Fin k → Fin k)) (g := (σ : Fin k → Fin k)))
    simpa [Function.comp_def] using h.symm
  have hcomp' : Sym2.map σ.symm ∘ Sym2.map σ = id := by
    funext x
    have h := congrArg (fun F : Sym2 (Fin k) → Sym2 (Fin k) => F x)
      (Sym2.map_comp (f := (σ : Fin k → Fin k)) (g := (σ.symm : Fin k → Fin k)))
    simpa [Function.comp_def] using h.symm
  have hsub : ∀ T ∈ (allEdges k).powerset, T.image fσ ∈ (allEdges k).powerset := by
    intro T hT
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact (mem_allEdges_sym2_map_iff a σ.symm).mpr (Finset.mem_powerset.mp hT ha)
  have hinj : ∀ T1 ∈ (allEdges k).powerset, ∀ T2 ∈ (allEdges k).powerset,
      T1.image fσ = T2.image fσ → T1 = T2 := by
    intro T1 _ T2 _ h
    exact Finset.image_injective (sym2_map_perm_injective σ.symm) h
  have hsurj : ∀ U ∈ (allEdges k).powerset,
      ∃ T, ∃ (_ : T ∈ (allEdges k).powerset), T.image fσ = U := by
    intro U hU
    refine ⟨U.image (Sym2.map σ), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact (mem_allEdges_sym2_map_iff a σ).mpr (Finset.mem_powerset.mp hU ha)
    · dsimp [fσ]
      rw [Finset.image_image]
      simp [hcomp', Function.comp_def]
  unfold errorCoeff
  apply Finset.sum_bij (fun T _ => T.image fσ)
  · exact hsub
  · exact hinj
  · intro U hU
    obtain ⟨T, hT, hEq⟩ := hsurj U hU
    exact ⟨T, hT, hEq⟩
  · intro T hT
    let U : Finset (Sym2 (Fin k)) := T.image fσ
    have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp hT
    have hUsub : U ⊆ allEdges k := Finset.mem_powerset.mp (hsub T hT)
    have hUT : U.image (Sym2.map σ) = T := by
      dsimp [U, fσ]
      rw [Finset.image_image]
      simp [hcomp, Function.comp_def]
    have hG : SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
        = (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).map σ := by
      have h := fromEdgeSet_image_perm U hUsub σ
      rw [hUT] at h
      exact h
    have hcard : U.card = T.card := by
      dsimp [U]
      exact Finset.card_image_of_injective T (sym2_map_perm_injective σ.symm)
    have hbip : (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).IsBipartite
        ↔ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite := by
      rw [hG]
      exact (isBipartite_map_perm_iff
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ).symm
    have hrank : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
        = graphRank (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) := by
      rw [hG]
      exact graphRank_map_perm
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ
    have hdcard : (spanningForests (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))).card
        = (spanningForests (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k))))).card := by
      rw [hG]
      exact spanningForests_card_map_perm
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ
    have hsum : (∑ F ∈ spanningForests
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))),
        if Sym2.map σ e ∈ graphEdgeFinset F then (1 : ℝ) else 0)
        = ∑ F ∈ spanningForests
          (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))),
          if e ∈ graphEdgeFinset F then (1 : ℝ) else 0 := by
      rw [hG]
      exact sum_spanningForests_indicator_map_perm
        (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))) σ e
    dsimp [U] at *
    by_cases hp : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
    · have hpU : (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).IsBipartite :=
        hbip.mpr hp
      have hpU' : (SimpleGraph.fromEdgeSet (T.image fσ : Set (Sym2 (Fin k)))).IsBipartite := by
        simpa [U] using hpU
      simp only [hp, hpU', if_true]
      unfold spanningErrorWeight
      rw [hrank, hdcard, hsum]
    · have hpU : ¬ (SimpleGraph.fromEdgeSet (U : Set (Sym2 (Fin k)))).IsBipartite := by
        intro hU
        exact hp (hbip.mp hU)
      have hpU' : ¬ (SimpleGraph.fromEdgeSet (T.image fσ : Set (Sym2 (Fin k)))).IsBipartite := by
        simpa [U] using hpU
      simp only [hp, hpU', if_false]

set_option maxHeartbeats 1000000 in
lemma sum_spanningErrorWeight_eq (M h : ℝ) (H : SimpleGraph (Fin k)) :
    (∑ e ∈ allEdges k, spanningErrorWeight M h H e)
      = if 2 ≤ graphRank H then
          cr (graphRank H) * M ^ (graphRank H - 2) * (graphRank H : ℝ)
        else 0 := by
  classical
  let r : ℕ := graphRank H
  let d : ℝ := ((spanningForests H).card : ℝ)
  have hdpos : d ≠ 0 := by
    have : 0 < (spanningForests H).card :=
      Finset.card_pos.mpr (spanningForests_nonempty H)
    dsimp [d]
    exact_mod_cast (ne_of_gt this)
  have hcardeach : ∀ F ∈ spanningForests H,
      (graphEdgeFinset F).card = r := by
    intro F hF
    rw [graphEdgeFinset_card]
    exact IsSpanningForest.edgeSet_ncard_eq_graphRank (mem_spanningForests.mp hF)
  unfold spanningErrorWeight
  by_cases hr : 2 ≤ r
  · have hrR : 2 ≤ graphRank H := by simpa [r] using hr
    simp only [hr, hrR, if_true]
    have hinner : ∀ F ∈ spanningForests H,
        (∑ e ∈ allEdges k, if e ∈ graphEdgeFinset F then (1 : ℝ) else 0)
          = (r : ℝ) := by
      intro F hF
      have hFsub : graphEdgeFinset F ⊆ allEdges k := by
        intro e he
        have heS : e ∈ F.edgeSet := mem_graphEdgeFinset.mp he
        rw [mem_allEdges]
        exact F.not_isDiag_of_mem_edgeSet heS
      have hfilter : (allEdges k).filter (fun e => e ∈ graphEdgeFinset F)
          = graphEdgeFinset F := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · intro he
          exact he.2
        · intro he
          exact ⟨hFsub he, he⟩
      symm
      rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul,
        hcardeach F hF]
      simp
    calc
      (∑ e ∈ allEdges k,
          cr r * M ^ (r - 2) * (1 / d) *
            (∑ F ∈ spanningForests H, if e ∈ graphEdgeFinset F then (1 : ℝ) else 0))
          = ∑ e ∈ allEdges k, ∑ F ∈ spanningForests H,
              cr r * M ^ (r - 2) * (1 / d) *
                (if e ∈ graphEdgeFinset F then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro e _
              rw [Finset.mul_sum]
          _ = ∑ F ∈ spanningForests H, ∑ e ∈ allEdges k,
              cr r * M ^ (r - 2) * (1 / d) *
                (if e ∈ graphEdgeFinset F then (1 : ℝ) else 0) := by
              rw [Finset.sum_comm]
          _ = ∑ F ∈ spanningForests H,
              cr r * M ^ (r - 2) * (1 / d) *
                (∑ e ∈ allEdges k, if e ∈ graphEdgeFinset F then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro F _
              rw [Finset.mul_sum]
          _ = ∑ F ∈ spanningForests H,
              cr r * M ^ (r - 2) * (1 / d) * (r : ℝ) := by
              apply Finset.sum_congr rfl
              intro F hF
              rw [hinner F hF]
          _ = cr r * M ^ (r - 2) * (1 / d) * (r : ℝ) *
                (spanningForests H).card := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
          _ = cr (graphRank H) * M ^ (graphRank H - 2) * (graphRank H : ℝ) := by
              have hdpos' : ((spanningForests H).card : ℝ) ≠ 0 := by simpa [d] using hdpos
              dsimp [r, d]
              field_simp [hdpos']
  · have hrR : ¬ 2 ≤ graphRank H := by simpa [r] using hr
    simp [hr, hrR]
lemma errorCoeff_eq_of_mem (M h : ℝ) {e e' : Sym2 (Fin k)}
    (he : e ∈ allEdges k) (he' : e' ∈ allEdges k) :
    errorCoeff (k := k) M h e = errorCoeff (k := k) M h e' := by
  obtain ⟨σ, hσ⟩ := exists_perm_sym2_map_of_mem he he'
  simpa [hσ] using (errorCoeff_perm M h σ e).symm
set_option maxHeartbeats 4000000 in
lemma sum_errorCoeff_eq {k : ℕ} (hk : 4 ≤ k) (M h : ℝ) :
    (∑ e ∈ allEdges k, errorCoeff (k := k) M h e)
      = (Acoef k : ℝ) * Jk k M := by
  classical
  let S : Finset (Finset (Sym2 (Fin k))) := (allEdges k).powerset
  let G : Finset (Sym2 (Fin k)) → SimpleGraph (Fin k) := fun T =>
    SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))
  let F : Finset (Sym2 (Fin k)) → ℝ := fun T =>
    if (G T).IsBipartite then
      if 2 ≤ graphRank (G T) then
        cr (graphRank (G T)) * M ^ (graphRank (G T) - 2) *
          (graphRank (G T) : ℝ)
      else 0
    else 0
  have hsum1 : (∑ e ∈ allEdges k, errorCoeff (k := k) M h e)
      = ∑ T ∈ S, F T := by
    unfold errorCoeff
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hp : (G T).IsBipartite
    · dsimp [G] at hp ⊢
      simp only [hp, if_true]
      rw [sum_spanningErrorWeight_eq]
      dsimp [F, G]
      simp [hp]
    · dsimp [G] at hp ⊢
      dsimp [F, G]
      simp [hp]
  have hmaps : ∀ T ∈ S, graphRank (G T) ∈ Finset.range k := by
    intro T _
    rw [Finset.mem_range]
    have hr := graphRank_le_pred_card (by omega : 0 < k) (G T)
    omega
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range k)
    hmaps F
  have hterm : ∀ r ∈ Finset.range k,
      (∑ T ∈ S.filter (fun T => graphRank (G T) = r), F T)
        = (nkr k r : ℝ) *
            (if 2 ≤ r then cr r * M ^ (r - 2) * (r : ℝ) else 0) := by
    intro r hr
    let c : ℝ := if 2 ≤ r then cr r * M ^ (r - 2) * (r : ℝ) else 0
    have hconst : ∀ T ∈ S.filter (fun T => graphRank (G T) = r),
        F T = if (G T).IsBipartite then c else 0 := by
      intro T hT
      have hrank : graphRank (G T) = r := (Finset.mem_filter.mp hT).2
      dsimp [F, c]
      rw [hrank]
    rw [Finset.sum_congr rfl hconst]
    have hfilter : (S.filter (fun T => graphRank (G T) = r)).filter
        (fun T => (G T).IsBipartite)
        = (allEdges k).powerset.filter (fun T : Finset (Sym2 (Fin k)) =>
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
              graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) = r) := by
      ext T
      simp only [Finset.mem_filter, S, G]
      constructor
      · rintro ⟨⟨hT, hrT⟩, hbT⟩
        exact ⟨hT, hbT, hrT⟩
      · rintro ⟨hT, hbT, hrT⟩
        exact ⟨⟨hT, hrT⟩, hbT⟩
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul,
      card_bip_rank_subsets]
  have hrankSum : (∑ T ∈ S, F T)
      = ∑ r ∈ Finset.range k, (nkr k r : ℝ) *
          (if 2 ≤ r then cr r * M ^ (r - 2) * (r : ℝ) else 0) := by
    calc
      (∑ T ∈ S, F T) = ∑ r ∈ Finset.range k,
          ∑ T ∈ S.filter (fun T => graphRank (G T) = r), F T := hfiber.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        exact hterm
  have htoJk : (∑ r ∈ Finset.range k, (nkr k r : ℝ) *
        (if 2 ≤ r then cr r * M ^ (r - 2) * (r : ℝ) else 0))
      = (Acoef k : ℝ) * Jk k M := by
    have hA : (Acoef k : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Acoef_pos (by omega : 2 ≤ k))
    have htermEq : (∑ r ∈ Finset.range k, (nkr k r : ℝ) *
          (if 2 ≤ r then cr r * M ^ (r - 2) * (r : ℝ) else 0))
        = ∑ r ∈ Finset.range k,
            if 2 ≤ r then (nkr k r : ℝ) * (r : ℝ) * cr r * M ^ (r - 2) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : 2 ≤ r
      · simp only [hr, if_true]
        ring
      · simp [hr]
    rw [htermEq]
    unfold Jk
    field_simp [hA]
  calc
    (∑ e ∈ allEdges k, errorCoeff (k := k) M h e)
        = ∑ T ∈ S, F T := hsum1
    _ = ∑ r ∈ Finset.range k, (nkr k r : ℝ) *
          (if 2 ≤ r then cr r * M ^ (r - 2) * (r : ℝ) else 0) := hrankSum
    _ = (Acoef k : ℝ) * Jk k M := htoJk
set_option maxHeartbeats 2000000 in
lemma errorCoeff_eq_Jk {k : ℕ} (hk : 4 ≤ k) (M h : ℝ)
    {e : Sym2 (Fin k)} (he : e ∈ allEdges k) :
    errorCoeff (k := k) M h e = Jk k M := by
  classical
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let e0 : Sym2 (Fin k) := s(i0, i1)
  have he0 : e0 ∈ allEdges k := by
    rw [mem_allEdges]
    simp [e0, Sym2.mk_isDiag_iff, i0, i1]
  have hsum := sum_errorCoeff_eq hk M h
  have hsum2 : (∑ x ∈ allEdges k, errorCoeff (k := k) M h x)
      = (Acoef k : ℝ) * errorCoeff (k := k) M h e0 := by
    calc
      (∑ x ∈ allEdges k, errorCoeff (k := k) M h x)
          = ∑ _x ∈ allEdges k, errorCoeff (k := k) M h e0 := by
            apply Finset.sum_congr rfl
            intro x hx
            exact errorCoeff_eq_of_mem M h hx he0
      _ = (Acoef k : ℝ) * errorCoeff (k := k) M h e0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hchoose : Nat.choose k 2 = Acoef k := by
              unfold Acoef
              exact Nat.choose_two_right k
            rw [card_allEdges, hchoose]
  have hprod : (Acoef k : ℝ) * errorCoeff (k := k) M h e0
      = (Acoef k : ℝ) * Jk k M := by
    exact hsum2.symm.trans hsum
  have hA : (Acoef k : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Acoef_pos (by omega : 2 ≤ k))
  have hc0 : errorCoeff (k := k) M h e0 = Jk k M :=
    mul_left_cancel₀ hA hprod
  rw [errorCoeff_eq_of_mem M h he he0, hc0]
set_option maxHeartbeats 1000000 in
lemma herror_bound {k : ℕ} (hk : 4 ≤ k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} (R : PairRelations k γ) (M h : ℝ) :
    (∑ T ∈ (allEdges k).powerset,
      if (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite then
        spanningAverageError μ R (M := M) (h := h)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))))
      else 0)
      ≤ Jk k M * totalVe μ R h := by
  rw [herror_eq_sum_errorCoeff R M h]
  apply le_of_eq
  calc
    (∑ e ∈ allEdges k, errorCoeff (k := k) M h e * edgeVe μ R h e)
        = ∑ e ∈ allEdges k, Jk k M * edgeVe μ R h e := by
          apply Finset.sum_congr rfl
          intro e he
          rw [errorCoeff_eq_Jk hk M h he]
    _ = Jk k M * totalVe μ R h := by
          rw [totalVe, Finset.mul_sum]
end UniformTuran
