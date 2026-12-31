import MathPaper.UniformTuran.ClosureBounds

/-!
# Triangle edge sets and the negative `-tau` contribution

For each 3-element vertex set `S`, its three edges form a non-bipartite
3-edge graph `cliqueOn S`.  These are exactly the triangle terms in the
inclusion--exclusion sum.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The three edges on a vertex set `S`. -/
noncomputable def triangleEdgeSet (S : Finset (Fin k)) : Finset (Sym2 (Fin k)) :=
  S.offDiag.image Sym2.mk.uncurry

lemma triangleEdgeSet_subset_allEdges (S : Finset (Fin k)) :
    triangleEdgeSet S ⊆ allEdges k := by
  classical
  intro e he
  rw [triangleEdgeSet, Finset.mem_image] at he
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
  rw [Finset.mem_offDiag] at hxy
  rw [mem_allEdges]
  simpa [Sym2.IsDiag] using hxy.2.2

lemma fromEdgeSet_triangleEdgeSet (S : Finset (Fin k)) :
    SimpleGraph.fromEdgeSet (triangleEdgeSet S : Set (Sym2 (Fin k))) = cliqueOn S := by
  classical
  apply SimpleGraph.ext
  funext a b
  apply propext
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, hne⟩
    rw [triangleEdgeSet, Finset.mem_coe, Finset.mem_image] at h
    obtain ⟨⟨x, y⟩, hxy, hxy'⟩ := h
    rw [Finset.mem_offDiag] at hxy
    simp only [Function.uncurry] at hxy'
    rw [Sym2.eq_iff] at hxy'
    rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (by simp [cliqueOn_adj, hne, hxy.1, hxy.2.1, hxy.2.2])
    · exact (by simp [cliqueOn_adj, hne, hxy.1, hxy.2.1, hxy.2.2])
  · intro h
    rw [cliqueOn_adj] at h
    refine ⟨?_, h.1⟩
    rw [triangleEdgeSet, Finset.mem_coe, Finset.mem_image]
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨h.2.1, h.2.2, h.1⟩, rfl⟩

lemma triangleEdgeSet_card {S : Finset (Fin k)} (hS : S.card = 3) :
    (triangleEdgeSet S).card = 3 := by
  classical
  rw [triangleEdgeSet, Sym2.card_image_offDiag, hS]
  norm_num

lemma odd_card_triangleEdgeSet {S : Finset (Fin k)} (hS : S.card = 3) :
    Odd (triangleEdgeSet S).card := by
  rw [triangleEdgeSet_card hS]
  decide

lemma triangleEdgeSet_mem_powerset {S : Finset (Fin k)} :
    triangleEdgeSet S ∈ (allEdges k).powerset := by
  exact Finset.mem_powerset.mpr (triangleEdgeSet_subset_allEdges S)

lemma cliqueOn_not_bipartite {S : Finset (Fin k)} (hS : S.card = 3) :
    ¬ (cliqueOn S).IsBipartite := by
  classical
  intro hbip
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  obtain ⟨col⟩ := hbip
  have h1 : col a ≠ col b := col.valid (by simp [cliqueOn_adj, hab])
  have h2 : col a ≠ col c := col.valid (by simp [cliqueOn_adj, hac])
  have h3 : col b ≠ col c := col.valid (by simp [cliqueOn_adj, hbc])
  have key : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact key (col a) (col b) (col c) h1 h2 h3
lemma triangleEdgeSet_injective {S T : Finset (Fin k)}
    (hS : S.card = 3) (hT : T.card = 3)
    (h : triangleEdgeSet S = triangleEdgeSet T) : S = T := by
  classical
  apply Finset.ext
  intro v
  constructor
  · intro hv
    obtain ⟨w, hwS, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
    have hmemS : s(v, w) ∈ triangleEdgeSet S := by
      rw [triangleEdgeSet, Finset.mem_image]
      exact ⟨(v, w), Finset.mem_offDiag.mpr ⟨hv, hwS, hwv.symm⟩, rfl⟩
    have hmemT : s(v, w) ∈ triangleEdgeSet T := by
      rw [← h]
      exact hmemS
    have hadj : (cliqueOn T).Adj v w := by
      rw [← fromEdgeSet_triangleEdgeSet T]
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hmemT, hwv.symm⟩
    rw [cliqueOn_adj] at hadj
    exact hadj.2.1
  · intro hv
    obtain ⟨w, hwT, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) v
    have hmemT : s(v, w) ∈ triangleEdgeSet T := by
      rw [triangleEdgeSet, Finset.mem_image]
      exact ⟨(v, w), Finset.mem_offDiag.mpr ⟨hv, hwT, hwv.symm⟩, rfl⟩
    have hmemS : s(v, w) ∈ triangleEdgeSet S := by
      rw [h]
      exact hmemT
    have hadj : (cliqueOn S).Adj v w := by
      rw [← fromEdgeSet_triangleEdgeSet S]
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨hmemS, hwv.symm⟩
    rw [cliqueOn_adj] at hadj
    exact hadj.2.1

noncomputable def nonBipOddSum (μ : γ → ℝ) (R : PairRelations k γ) : ℝ := by
  classical
  exact ∑ T ∈ (allEdges k).powerset,
    if ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧
        Odd T.card
      then eventProb μ (BadAll R T)
      else 0

lemma tau_le_nonBipOddSum (hμ : IsProbability μ) (R : PairRelations k γ) :
    tau μ R ≤ nonBipOddSum μ R := by
  classical
  let Q : Finset (Sym2 (Fin k)) → Prop := fun T =>
    ¬ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite ∧ Odd T.card
  let triT : Finset (Finset (Sym2 (Fin k))) :=
    (triangles k).image triangleEdgeSet
  have hsum_image : ∑ T ∈ triT, eventProb μ (BadAll R T)
      = ∑ S ∈ triangles k, eventProb μ (BadAll R (triangleEdgeSet S)) := by
    rw [Finset.sum_image]
    intro S hS S' hS' heq
    exact triangleEdgeSet_injective (mem_triangles.mp hS) (mem_triangles.mp hS') heq
  have htau : tau μ R
      = ∑ S ∈ triangles k, eventProb μ (BadAll R (triangleEdgeSet S)) := by
    unfold tau
    apply Finset.sum_congr rfl
    intro S hS
    symm
    rw [eventProb_BadAll_eq_pGraph (triangleEdgeSet_subset_allEdges S),
      fromEdgeSet_triangleEdgeSet]
  have hsub : triT ⊆ (allEdges k).powerset.filter Q := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    have hScard : S.card = 3 := mem_triangles.mp hS
    refine Finset.mem_filter.mpr ⟨triangleEdgeSet_mem_powerset, ?_⟩
    refine ⟨?_, odd_card_triangleEdgeSet hScard⟩
    simpa [fromEdgeSet_triangleEdgeSet S] using cliqueOn_not_bipartite hScard
  have hle : ∑ T ∈ triT, eventProb μ (BadAll R T)
      ≤ ∑ T ∈ (allEdges k).powerset.filter Q, eventProb μ (BadAll R T) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (by intro T hT _; exact eventProb_nonneg hμ.1 _)
  calc
    tau μ R = ∑ T ∈ triT, eventProb μ (BadAll R T) := by rw [htau, hsum_image]
    _ ≤ ∑ T ∈ (allEdges k).powerset.filter Q, eventProb μ (BadAll R T) := hle
    _ = nonBipOddSum μ R := by
      unfold nonBipOddSum
      rw [Finset.sum_filter]

lemma nonBipSum_eq_even_sub_odd (μ : γ → ℝ) (R : PairRelations k γ) :
    nonBipSum μ R = nonBipEvenSum μ R - nonBipOddSum μ R := by
  classical
  unfold nonBipSum nonBipEvenSum nonBipOddSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hTsub : T ⊆ allEdges k := Finset.mem_powerset.mp hT
  have hpe := eventProb_BadAll_eq_pGraph (μ := μ) (R := R) hTsub
  by_cases hB : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).IsBipartite
  · simp [hB]
  · by_cases hE : Even T.card
    · have hNotOdd : ¬ Odd T.card := by
        intro ho
        exact (Nat.not_odd_iff_even.mpr hE) ho
      have hsign : (-1 : ℝ) ^ T.card = 1 := hE.neg_one_pow
      simp [hB, hE, hNotOdd, hsign, hpe]
    · have hOdd : Odd T.card := Nat.not_even_iff_odd.mp hE
      have hsign : (-1 : ℝ) ^ T.card = -1 := hOdd.neg_one_pow
      simp [hB, hE, hOdd, hsign, hpe]


lemma nonBipSum_le_evenPart_sub_tau (hμ : IsProbability μ) (R : PairRelations k γ) :
    nonBipSum μ R ≤ nonBipEvenSum μ R - tau μ R := by
  have hsplit := nonBipSum_eq_even_sub_odd (μ := μ) (R := R)
  have htau := tau_le_nonBipOddSum (k := k) (γ := γ) hμ R
  linarith

lemma edgeSet_cliqueOn_eq_triangleEdgeSet (S : Finset (Fin k)) :
    (cliqueOn S).edgeSet = (triangleEdgeSet S : Set (Sym2 (Fin k))) := by
  classical
  rw [← fromEdgeSet_triangleEdgeSet S, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Set.mem_setOf_eq, Finset.mem_coe]
  constructor
  · intro h; exact h.1
  · intro he
    refine ⟨he, ?_⟩
    have h := triangleEdgeSet_subset_allEdges S he
    rw [mem_allEdges] at h
    simpa using h
lemma edgeSet_fromEdgeSet_ncard_of_subset_allEdges {T : Finset (Sym2 (Fin k))}
    (hT : T ⊆ allEdges k) :
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))).edgeSet.ncard = T.card := by
  classical
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  have hnod : ∀ e ∈ T, e ∉ (Sym2.diagSet : Set (Sym2 (Fin k))) := by
    intro e he hd
    have h1 := hT he
    rw [mem_allEdges] at h1
    apply h1
    simpa using hd
  have hEq : ((T : Set (Sym2 (Fin k))) \ Sym2.diagSet) = (T : Set (Sym2 (Fin k))) := by
    ext e
    constructor
    · intro he; exact he.1
    · intro he; exact ⟨he, hnod e he⟩
  rw [hEq, Set.ncard_coe_finset]
end UniformTuran
