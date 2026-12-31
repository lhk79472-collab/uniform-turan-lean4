import MathPaper.UniformTuran.Section7LocalFourCycles
import MathPaper.UniformTuran.InclusionExclusion

/-!
# Step 6 of Lemma 8.1 (`lem:local`): Inclusion–exclusion assembly and target theorem

This file completes the formalization of Lemma 8.1 (`lem:local`) under the
`StandardTemplateChain` hypotheses:
1. Inclusion–exclusion bridge `rowGaugeDensity_eq_sum_powerset_rowGaugeBadProb`.
2. Combination of Steps 1–5 across `sum_powerset_split_local` into the explicit
   finite-`q` master inequality `rowGaugeDensity_sub_nu0_le_master`.
3. Definition of `StandardTemplateLocalComparisonTarget` and unconditional proof
   `standardTemplateLocalComparisonTarget_holds` (standard Lean foundations only).
-/

namespace UniformTuran

open Finset
open scoped Classical

/-! ## Section 1: Inclusion–exclusion bridge -/

lemma rowGaugeGood_iff_goodWord {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (C : Fin (m + 1) → (Fin m → Fin q)) :
    rowGaugeGood P C ↔ GoodWord (rowGaugePairRelations P) C := by
  unfold rowGaugeGood GoodWord
  constructor
  · intro h i j hij
    rw [mem_rowGaugePairRelations_iff P i j hij (C i) (C j)]
    exact h i j hij
  · intro h i j hij
    have := h i j hij
    rwa [mem_rowGaugePairRelations_iff P i j hij (C i) (C j)] at this

lemma rowGaugeDensity_eq_eventProb_goodWord {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) :
    rowGaugeDensity P μ = eventProb μ (GoodWord (rowGaugePairRelations P)) := by
  unfold rowGaugeDensity
  exact eventProb_congr (rowGaugeGood_iff_goodWord P)

lemma rowGaugeBadProb_fromEdgeSet_eq_eventProb_badAll {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ)
    {T : Finset (Sym2 (Fin (m + 1)))} (hT : T ⊆ allEdges (m + 1)) :
    rowGaugeBadProb P μ (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
      = eventProb μ (BadAll (rowGaugePairRelations P) T) := by
  rw [rowGaugeBadProb_eq_pGraph]
  unfold pGraph
  apply eventProb_congr
  intro C
  rw [graphEvent_iff_symBad, edgeSet_fromEdgeSet_of_subset_allEdges hT]
  unfold BadAll
  simp

theorem rowGaugeDensity_eq_sum_powerset_rowGaugeBadProb {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) :
    rowGaugeDensity P μ
      = ∑ T ∈ (allEdges (m + 1)).powerset,
          (-1 : ℝ) ^ T.card *
            rowGaugeBadProb P μ
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) := by
  rw [rowGaugeDensity_eq_eventProb_goodWord, inclusion_exclusion]
  apply Finset.sum_congr rfl
  intro T hT
  rw [rowGaugeBadProb_fromEdgeSet_eq_eventProb_badAll P μ (Finset.mem_powerset.mp hT)]

/-! ## Section 2: Piece bridges for `sum_powerset_split_local` -/

lemma rowGaugeBadProb_fromEdgeSet_empty {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    rowGaugeBadProb P μ
      (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin (m + 1)))) : Set (Sym2 (Fin (m + 1)))))
      = 1 := by
  rw [rowGaugeBadProb_fromEdgeSet_eq_eventProb_badAll P μ (Finset.empty_subset _)]
  have htrue : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      BadAll (rowGaugePairRelations P) ∅ C ↔ True := fun _ => by simp [BadAll]
  rw [eventProb_congr htrue]
  unfold eventProb wordWeight
  simp only [ite_true]
  have hprod := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
    (g := fun (_ : Fin (m + 1)) (z : Fin m → Fin q) => μ z)
  rw [Fintype.piFinset_univ] at hprod
  rw [hprod, Finset.prod_const, hμ.2, one_pow]

lemma sum_powerset_card_zero_eq_zero {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ ν : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hν : IsLabelLaw ν) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 0),
      (-1 : ℝ) ^ T.card * (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν (H T)))
      = 0 := by
  intro H
  apply Finset.sum_eq_zero
  intro T hT
  have h0 : T = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hT).2
  subst h0
  dsimp [H]
  rw [rowGaugeBadProb_fromEdgeSet_empty P hμ, rowGaugeBadProb_fromEdgeSet_empty P hν,
    sub_self, mul_zero]

lemma sum_powerset_card_one_eq_neg_allEdges {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ ν : (Fin m → Fin q) → ℝ) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 1),
      (-1 : ℝ) ^ T.card * (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν (H T)))
      = - ∑ e ∈ allEdges (m + 1),
          (rowGaugeBadProb P μ (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
            - rowGaugeBadProb P ν (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))) := by
  intro H
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun e _ => ({e} : Finset (Sym2 (Fin (m + 1))))) ?_ ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he), Finset.card_singleton e⟩
  · intro e1 _ e2 _ h
    exact Finset.singleton_injective h
  · intro T hT
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    exact ⟨e, hsub (Finset.mem_singleton_self e), rfl⟩
  · intro e _
    dsimp [H]
    simp

lemma standardTemplateChain_preserves_exceptional {m q : ℕ} (hm : 0 < m)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P) :
    ∀ s : Fin m, ∀ z : Fin q,
      z ∈ standardExceptional p ↔ P s z ∈ standardExceptional p := by
  obtain ⟨n, hn, _⟩ := hchain.exists_zpow hm
  intro s z
  rw [hn s]
  exact (zpow_apply_mem_exceptional_iff hgood (n s) z).symm

lemma sum_fourCycleEdgeFinsets_signed_eq {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ ν : (Fin m → Fin q) → ℝ) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    (∑ T ∈ fourCycleEdgeFinsets m,
      (-1 : ℝ) ^ T.card * (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν (H T)))
      = ∑ C ∈ fourCycles (m + 1),
          (rowGaugeBadProb P μ C - rowGaugeBadProb P ν C) := by
  intro H
  have h1 : (∑ T ∈ fourCycleEdgeFinsets m,
        (-1 : ℝ) ^ T.card * (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν (H T)))
      = ∑ T ∈ fourCycleEdgeFinsets m,
          (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν (H T)) := by
    apply Finset.sum_congr rfl
    intro T hT
    have hTsub : T ⊆ allEdges (m + 1) := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have h4c : IsFourCycleGraph (H T) := (Finset.mem_filter.mp hT).2
    have hcard : T.card = 4 := by
      have := h4c.ncard_edgeSet_eq_four
      rwa [edgeSet_fromEdgeSet_ncard_of_subset_allEdges hTsub] at this
    rw [hcard]
    norm_num
  rw [h1]
  exact sum_fourCycleEdgeFinsets_eq_sum_fourCycles m
    (fun C => rowGaugeBadProb P μ C - rowGaugeBadProb P ν C)

/-! ## Section 3: Explicit finite-`q` master inequality -/

/-- Master finite-`q` inequality of Lemma 8.1 (`lem:local`) under `StandardTemplateChain`,
with explicit `q`-independent nonnegative constants `CX, CR, N4` depending only on `m, C`. -/
theorem rowGaugeDensity_sub_nu0_le_master {m q : ℕ} (hm3 : 3 ≤ m) (hq5 : 5 ≤ q)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p p⁻¹)
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (hsmall : (2 : ℝ) ^ (allEdges (m + 1)).card * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ≤ 1) :
    let E := standardExceptional p
    let v := groupAverageVector (averageLabelMarginal μ) E
    let R := nonconstantRowMass μ
    let KD0 : ℝ := ((allEdges (m + 1)).card : ℝ) * (((m + 1 : ℕ) : ℝ) / 2) * (1 + Real.sqrt C)
      + ((allEdges (m + 1)).card : ℝ) ^ 2 * (96 * C + 2 * (m : ℝ) * C)
    let N3 : ℝ := ((m + 1 : ℕ) : ℝ) ^ 3
    let KX2 : ℝ := KD0 + N3 * (3 * (1 + Real.sqrt C))
    let KR2 : ℝ := N3 * (2 * C + 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C))
    let K1F : ℝ := (2 : ℝ) ^ (allEdges (m + 1)).card
      * ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2)) / (m : ℝ))
    let K2F : ℝ := (2 : ℝ) ^ (allEdges (m + 1)).card
      * (2 * ((m + 1 : ℕ) : ℝ) * (1 + Real.sqrt C) ^ (m + 1)
          * (1 + ((m + 1 : ℕ) : ℝ) * Real.sqrt C))
    let N4 : ℝ := ((fourCycles (m + 1)).card : ℝ)
    let KX4 : ℝ := N4 * (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C + 1) ^ (m + 1 - 2) / (m : ℝ))
    let K4 : ℝ := ((fourSets m).card : ℝ) * 4 * (18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C)
    let CX : ℝ := KX2 + K1F + KX4
    let CR : ℝ := KR2 + K2F + K4
    rowGaugeDensity P μ - rowGaugeDensity P (constantRowLaw (m := m) v)
      ≤ -(1 / 2 - CX * (q : ℝ)⁻¹) * paperX0 μ E
        - (1 - CR * (q : ℝ)⁻¹
            - N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((q : ℝ) * R)
              + 128 * (1 + Real.sqrt C) * ((q : ℝ) * R) ^ 2
              + 256 * ((q : ℝ) * R) ^ 3))
          * ((q : ℝ) ^ 3)⁻¹ * R := by
  intro E v R KD0 N3 KX2 KR2 K1F K2F N4 KX4 K4 CX CR
  have hm : 0 < m := by omega
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqinv_le1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq1)
  have hqinv_nn : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hqpos)
  have hEcard : E.card = 3 := exceptionalSet_card_of_goodMatchingLaw hgood
  have hE : E.Nonempty := Finset.card_pos.mp (by omega)
  have hEc : (Finset.univ \ E).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hEcard]
    omega
  have hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E :=
    standardTemplateChain_preserves_exceptional hm hgood hchain
  have hPfam : StandardTemplateFamily p P :=
    standardTemplateFamily_of_standardTemplateChain hm hgood hchain
  have hw0 : ∀ a : Fin q, 0 ≤ averageLabelMarginal μ a := hμ.averageLabelMarginal_nonneg
  have hw1 : (∑ a : Fin q, averageLabelMarginal μ a) = 1 := hμ.averageLabelMarginal_sum hm
  have hv0 : ∀ a : Fin q, 0 ≤ v a :=
    groupAverageVector_nonneg hw0 E
  have hv1 : (∑ a : Fin q, v a) = 1 :=
    sum_groupAverageVector_eq_one hw1 hE hEc
  have hν0 : IsLabelLaw (constantRowLaw (m := m) v) :=
    isLabelLaw_constantRowLaw hv0 hv1
  let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
    fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
  let ν0 : (Fin m → Fin q) → ℝ := constantRowLaw (m := m) v
  let f : Finset (Sym2 (Fin (m + 1))) → ℝ :=
    fun T => (-1 : ℝ) ^ T.card * (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν0 (H T))
  have hdiff_eq : rowGaugeDensity P μ - rowGaugeDensity P ν0
      = ∑ T ∈ (allEdges (m + 1)).powerset, f T := by
    rw [rowGaugeDensity_eq_sum_powerset_rowGaugeBadProb P μ,
      rowGaugeDensity_eq_sum_powerset_rowGaugeBadProb P ν0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    dsimp [f, H]
    ring
  rw [hdiff_eq, sum_powerset_split_local m f]
  -- Piece 0: T = ∅
  have hp0 : (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 0), f T) = 0 :=
    sum_powerset_card_zero_eq_zero P hμ hν0
  -- Piece 1: |T| = 1
  have hp1 : (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 1), f T)
      ≤ -(1 / 2 : ℝ) * paperX0 μ E := by
    have hrew := sum_powerset_card_one_eq_neg_allEdges P μ ν0
    have hhalf := half_paperX0_le_sum_allEdges_singleEdge_mu_sub_nu0 hμ hm E hE hEc P hP
    dsimp only at hrew hhalf
    change (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 1),
      (-1 : ℝ) ^ T.card * (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν0 (H T))) ≤ _
    rw [hrew]
    linarith
  -- Piece 2: |T| = 2
  have hp2 : (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 2), f T)
      ≤ KX2 * (q : ℝ)⁻¹ * paperX0 μ E + KR2 * ((q : ℝ)⁻¹) ^ 4 * R := by
    have hrew : (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 2), f T)
        = ∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 2),
            (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν0 (H T)) := by
      apply Finset.sum_congr rfl
      intro T hT
      dsimp [f]
      rw [(Finset.mem_filter.mp hT).2]
      norm_num
    rw [hrew]
    have h2 := abs_sum_twoEdge_sub_nu0_le hμ hm hq1 hC0 E hE hEc hdev P hP
    dsimp only at h2
    have h3 : (E.card : ℝ) = 3 := by exact_mod_cast hEcard
    have hle := le_trans (le_abs_self _) h2
    refine le_trans hle ?_
    dsimp only [KX2, KD0, KR2, N3]
    rw [h3]
    have heq : 32 * (3 : ℝ) * C = 96 * C := by ring
    rw [heq]
  -- Piece R: rank ≥ 4 or 3-edge forests
  have hpR : (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T =>
        4 ≤ graphRank (H T) ∨ (T.card = 3 ∧ (H T).IsAcyclic)), f T)
      ≤ K1F * (q : ℝ)⁻¹ * paperX0 μ E + K2F * ((q : ℝ)⁻¹) ^ 4 * R := by
    have hle_abs : (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T =>
          4 ≤ graphRank (H T) ∨ (T.card = 3 ∧ (H T).IsAcyclic)), f T)
        ≤ ∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T =>
          4 ≤ graphRank (H T) ∨ (T.card = 3 ∧ (H T).IsAcyclic)),
            |rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν0 (H T)| := by
      apply Finset.sum_le_sum
      intro T _
      dsimp [f]
      calc (-1 : ℝ) ^ T.card * (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν0 (H T))
          ≤ |(-1 : ℝ) ^ T.card * (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν0 (H T))| :=
            le_abs_self _
        _ = |rowGaugeBadProb P μ (H T) - rowGaugeBadProb P ν0 (H T)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb := sum_abs_rank_ge_four_and_forest3_sub_nu0_le hμ hm hq1 hC0 E hE hEc hdev
      hgood rfl P hPfam
    dsimp only at hb
    exact le_trans hle_abs hb
  -- Piece T: Tri3
  have hpT : (∑ T ∈ Tri3 m, f T) ≤ 0 := by
    have ht := sum_triangle_containing_rank_le_three_le_zero hm hq1 hgood hchain hμ hv0 hv1 hC0 hdev hsmall
    dsimp only at ht
    exact ht
  -- Piece C: four-cycles
  have hpC : (∑ T ∈ fourCycleEdgeFinsets m, f T)
      ≤ -((q : ℝ)⁻¹) ^ 3 * R
        + K4 * ((q : ℝ)⁻¹) ^ 4 * R
        + N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((q : ℝ) * R)
            + 128 * (1 + Real.sqrt C) * ((q : ℝ) * R) ^ 2
            + 256 * ((q : ℝ) * R) ^ 3) * ((q : ℝ) ^ 3)⁻¹ * R
        + KX4 * (q : ℝ)⁻¹ * paperX0 μ E := by
    rw [show (∑ T ∈ fourCycleEdgeFinsets m, f T)
        = ∑ C ∈ fourCycles (m + 1), (rowGaugeBadProb P μ C - rowGaugeBadProb P ν0 C) from
      sum_fourCycleEdgeFinsets_signed_eq P μ ν0]
    have h4 := sum_fourCycles_sub_nu0_le hm3 hq5 hgood hchain hμ hC0 hdev
    dsimp only at h4
    refine le_trans h4 ?_
    have hX0 : 0 ≤ paperX0 μ E := paperX0_nonneg μ E
    have hKX4_0 : 0 ≤ KX4 := by dsimp [KX4, N4]; positivity
    have hq2_le_q1 : ((q : ℝ)⁻¹) ^ 2 ≤ (q : ℝ)⁻¹ := by nlinarith
    have hXterm : KX4 * ((q : ℝ)⁻¹) ^ 2 * paperX0 μ E ≤ KX4 * (q : ℝ)⁻¹ * paperX0 μ E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2_le_q1 hKX4_0) hX0
    have hM_alg :
        (64 * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ^ 2 * R
          + 128 * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) * R ^ 2
          + 256 * R ^ 3) * R
        = (64 * (1 + Real.sqrt C) ^ 2 * ((q : ℝ) * R)
            + 128 * (1 + Real.sqrt C) * ((q : ℝ) * R) ^ 2
            + 256 * ((q : ℝ) * R) ^ 3) * ((q : ℝ) ^ 3)⁻¹ * R := by
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
      field_simp [hqne]
    have hM_mul : N4 * ((64 * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ^ 2 * R
          + 128 * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) * R ^ 2
          + 256 * R ^ 3) * R)
        = N4 * ((64 * (1 + Real.sqrt C) ^ 2 * ((q : ℝ) * R)
            + 128 * (1 + Real.sqrt C) * ((q : ℝ) * R) ^ 2
            + 256 * ((q : ℝ) * R) ^ 3) * ((q : ℝ) ^ 3)⁻¹ * R) :=
      congrArg (N4 * ·) hM_alg
    linarith [hXterm, hM_mul]
  -- Combine all six pieces
  have hpow3 : ((q : ℝ)⁻¹) ^ 3 = ((q : ℝ) ^ 3)⁻¹ := by rw [inv_pow]
  have hpow4 : ((q : ℝ)⁻¹) ^ 4 = (q : ℝ)⁻¹ * ((q : ℝ) ^ 3)⁻¹ := by
    rw [← inv_pow]
    ring
  dsimp only [CX, CR]
  calc
    (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 0), f T)
        + (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 1), f T)
        + (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T => T.card = 2), f T)
        + (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T =>
            4 ≤ graphRank (H T) ∨ (T.card = 3 ∧ (H T).IsAcyclic)), f T)
        + (∑ T ∈ Tri3 m, f T)
        + (∑ T ∈ fourCycleEdgeFinsets m, f T)
        ≤ 0 + (-(1 / 2 : ℝ) * paperX0 μ E)
          + (KX2 * (q : ℝ)⁻¹ * paperX0 μ E + KR2 * ((q : ℝ)⁻¹) ^ 4 * R)
          + (K1F * (q : ℝ)⁻¹ * paperX0 μ E + K2F * ((q : ℝ)⁻¹) ^ 4 * R)
          + 0
          + (-((q : ℝ)⁻¹) ^ 3 * R
              + K4 * ((q : ℝ)⁻¹) ^ 4 * R
              + N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((q : ℝ) * R)
                  + 128 * (1 + Real.sqrt C) * ((q : ℝ) * R) ^ 2
                  + 256 * ((q : ℝ) * R) ^ 3) * ((q : ℝ) ^ 3)⁻¹ * R
              + KX4 * (q : ℝ)⁻¹ * paperX0 μ E) := by
          linarith [hp0, hp1, hp2, hpR, hpT, hpC]
    _ = -(1 / 2 - (KX2 + K1F + KX4) * (q : ℝ)⁻¹) * paperX0 μ E
          - (1 - (KR2 + K2F + K4) * (q : ℝ)⁻¹
              - N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((q : ℝ) * R)
                + 128 * (1 + Real.sqrt C) * ((q : ℝ) * R) ^ 2
                + 256 * ((q : ℝ) * R) ^ 3))
            * ((q : ℝ) ^ 3)⁻¹ * R := by
          rw [hpow3, hpow4]
          ring

/-! ## Section 4: Asymptotic target statement and unconditional proof of Lemma 8.1 -/

/-- The asymptotic local comparison statement (Lemma 8.1 / `lem:local`) for a
`StandardTemplateChain` sequence with `3 ≤ m`, odd unbounded `q`, `O(q⁻⁴)` coordinate
marginal variance, and `o(q⁻¹)` nonconstant-row mass. -/
def StandardTemplateLocalComparisonTarget : Prop :=
  ∀ (m : ℕ) (hm3 : 3 ≤ m)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqUnbounded : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (pseq : ∀ n, Equiv.Perm (Fin (qseq n)))
    (Pseq : ∀ n, Fin m → Equiv.Perm (Fin (qseq n)))
    (μseq : ∀ n, (Fin m → Fin (qseq n)) → ℝ)
    (Eseq : ∀ n, Finset (Fin (qseq n))),
    (∀ n, GoodMatchingLaw (pseq n) (pseq n)⁻¹) →
    (∀ n, StandardTemplateChain (pseq n) (Pseq n)) →
    (∀ n, IsLabelLaw (μseq n)) →
    (∀ n, Eseq n = standardExceptional (pseq n)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n s,
      coordinateMarginalDeviationSq (μseq n) s
        ≤ C * ((qseq n : ℝ) ^ 4)⁻¹) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      nonconstantRowMass (μseq n) ≤ ε * (qseq n : ℝ)⁻¹) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      rowGaugeDensity (Pseq n) (μseq n)
        ≤ rowGaugeDensity (Pseq n)
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal (μseq n)) (Eseq n)))
          - (1 / 2 - ε) * paperX0 (μseq n) (Eseq n)
          - (1 - ε) * ((qseq n : ℝ) ^ 3)⁻¹
              * nonconstantRowMass (μseq n)

/-- **Lemma 8.1 (`lem:local`)**: unconditional proof of
`StandardTemplateLocalComparisonTarget`. -/
theorem standardTemplateLocalComparisonTarget_holds :
    StandardTemplateLocalComparisonTarget := by
  intro m hm3 qseq _hqodd hqUnbounded pseq Pseq μseq Eseq hgood hchain hμ hEdef hdevC hRsmall ε hε
  obtain ⟨C, hC0, hdev⟩ := hdevC
  let KD0 : ℝ := ((allEdges (m + 1)).card : ℝ) * (((m + 1 : ℕ) : ℝ) / 2) * (1 + Real.sqrt C)
    + ((allEdges (m + 1)).card : ℝ) ^ 2 * (96 * C + 2 * (m : ℝ) * C)
  let N3 : ℝ := ((m + 1 : ℕ) : ℝ) ^ 3
  let KX2 : ℝ := KD0 + N3 * (3 * (1 + Real.sqrt C))
  let KR2 : ℝ := N3 * (2 * C + 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C))
  let K1F : ℝ := (2 : ℝ) ^ (allEdges (m + 1)).card
    * ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m + 1 - 2)) / (m : ℝ))
  let K2F : ℝ := (2 : ℝ) ^ (allEdges (m + 1)).card
    * (2 * ((m + 1 : ℕ) : ℝ) * (1 + Real.sqrt C) ^ (m + 1)
        * (1 + ((m + 1 : ℕ) : ℝ) * Real.sqrt C))
  let N4 : ℝ := ((fourCycles (m + 1)).card : ℝ)
  let KX4 : ℝ := N4 * (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
    * (Real.sqrt C + 1) ^ (m + 1 - 2) / (m : ℝ))
  let K4 : ℝ := ((fourSets m).card : ℝ) * 4 * (18 * (1 + Real.sqrt C) ^ 2 * Real.sqrt C)
  let CX : ℝ := KX2 + K1F + KX4
  let CR : ℝ := KR2 + K2F + K4
  let Mcoef : ℝ := N4 * (64 * (1 + Real.sqrt C) ^ 2 + 128 * (1 + Real.sqrt C) + 256)
  have hCX0 : 0 ≤ CX := by dsimp [CX, KX2, KD0, N3, K1F, KX4, N4]; positivity
  have hCR0 : 0 ≤ CR := by dsimp [CR, KR2, N3, K2F, K4]; positivity
  have hMcoef0 : 0 ≤ Mcoef := by dsimp [Mcoef, N4]; positivity
  let δ : ℝ := min 1 (ε / (3 * max 1 Mcoef))
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδle1 : δ ≤ 1 := min_le_left _ _
  have hδM : Mcoef * δ ≤ ε / 3 := by
    have h1 : δ ≤ ε / (3 * max 1 Mcoef) := min_le_right _ _
    have h2 : Mcoef ≤ max 1 Mcoef := le_max_right _ _
    have hmaxpos : 0 < max 1 Mcoef := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc Mcoef * δ ≤ max 1 Mcoef * (ε / (3 * max 1 Mcoef)) :=
          mul_le_mul h2 h1 (le_of_lt hδpos) (le_of_lt hmaxpos)
      _ = ε / 3 := by field_simp [ne_of_gt hmaxpos]
  let B0 : ℝ := max 5
    (max ((2 : ℝ) ^ (allEdges (m + 1)).card * (1 + Real.sqrt C))
      (max (CX / ε) (3 * CR / ε)))
  let B : ℕ := Nat.ceil B0
  obtain ⟨N1, hN1⟩ := hqUnbounded B
  obtain ⟨N2, hN2⟩ := hRsmall δ hδpos
  refine ⟨max N1 N2, ?_⟩
  intro n hn
  have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
  have hqB : B0 ≤ (qseq n : ℝ) := le_trans (Nat.le_ceil B0) (by exact_mod_cast hN1 n hn1)
  have hq5r : (5 : ℝ) ≤ (qseq n : ℝ) := le_trans (le_max_left _ _) hqB
  have hq5 : 5 ≤ qseq n := by exact_mod_cast hq5r
  have hqpos : (0 : ℝ) < (qseq n : ℝ) := by linarith
  have hsmall : (2 : ℝ) ^ (allEdges (m + 1)).card
      * ((1 + Real.sqrt C) * (qseq n : ℝ)⁻¹) ≤ 1 := by
    have h1 : (2 : ℝ) ^ (allEdges (m + 1)).card * (1 + Real.sqrt C) ≤ (qseq n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hqB)
    calc (2 : ℝ) ^ (allEdges (m + 1)).card * ((1 + Real.sqrt C) * (qseq n : ℝ)⁻¹)
        = ((2 : ℝ) ^ (allEdges (m + 1)).card * (1 + Real.sqrt C)) * (qseq n : ℝ)⁻¹ := by ring
      _ ≤ (qseq n : ℝ) * (qseq n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hqpos))
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hqpos)
  have hCXq : CX * (qseq n : ℝ)⁻¹ ≤ ε := by
    have h1 : CX / ε ≤ (qseq n : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hqB))
    have h2 : CX ≤ ε * (qseq n : ℝ) := by linarith [(div_le_iff₀ hε).mp h1]
    calc CX * (qseq n : ℝ)⁻¹ ≤ (ε * (qseq n : ℝ)) * (qseq n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (le_of_lt hqpos))
      _ = ε := by field_simp [ne_of_gt hqpos]
  have hCRq : CR * (qseq n : ℝ)⁻¹ ≤ ε / 3 := by
    have h1 : 3 * CR / ε ≤ (qseq n : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hqB))
    have h2 : 3 * CR ≤ ε * (qseq n : ℝ) := by linarith [(div_le_iff₀ hε).mp h1]
    calc CR * (qseq n : ℝ)⁻¹ ≤ ((ε / 3) * (qseq n : ℝ)) * (qseq n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (le_of_lt hqpos))
      _ = ε / 3 := by field_simp [ne_of_gt hqpos]
  have hqR_nn : 0 ≤ (qseq n : ℝ) * nonconstantRowMass (μseq n) :=
    mul_nonneg (le_of_lt hqpos) (hμ n).nonconstantRowMass_nonneg
  have hqR_le : (qseq n : ℝ) * nonconstantRowMass (μseq n) ≤ δ := by
    have h := hN2 n hn2
    calc (qseq n : ℝ) * nonconstantRowMass (μseq n)
        ≤ (qseq n : ℝ) * (δ * (qseq n : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h (le_of_lt hqpos)
      _ = δ := by field_simp [ne_of_gt hqpos]
  have hqR_le1 : (qseq n : ℝ) * nonconstantRowMass (μseq n) ≤ 1 := le_trans hqR_le hδle1
  have hqR_sq : ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 2
      ≤ (qseq n : ℝ) * nonconstantRowMass (μseq n) := by nlinarith
  have hqR_cb : ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 3
      ≤ (qseq n : ℝ) * nonconstantRowMass (μseq n) := by
    have h1 : ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 3
        = ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 2
          * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) := by ring
    nlinarith
  have hN4_term :
      N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((qseq n : ℝ) * nonconstantRowMass (μseq n))
        + 128 * (1 + Real.sqrt C) * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 2
        + 256 * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 3) ≤ ε / 3 := by
    have h1 : 64 * (1 + Real.sqrt C) ^ 2 * ((qseq n : ℝ) * nonconstantRowMass (μseq n))
          + 128 * (1 + Real.sqrt C) * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 2
          + 256 * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 3
        ≤ (64 * (1 + Real.sqrt C) ^ 2 + 128 * (1 + Real.sqrt C) + 256)
          * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) := by
      have hc1 : 0 ≤ 128 * (1 + Real.sqrt C) := by positivity
      nlinarith
    have hN40 : 0 ≤ N4 := by dsimp [N4]; positivity
    calc N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((qseq n : ℝ) * nonconstantRowMass (μseq n))
            + 128 * (1 + Real.sqrt C) * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 2
            + 256 * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 3)
        ≤ N4 * ((64 * (1 + Real.sqrt C) ^ 2 + 128 * (1 + Real.sqrt C) + 256)
            * ((qseq n : ℝ) * nonconstantRowMass (μseq n))) :=
          mul_le_mul_of_nonneg_left h1 hN40
      _ = Mcoef * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) := by dsimp [Mcoef]; ring
      _ ≤ Mcoef * δ := mul_le_mul_of_nonneg_left hqR_le hMcoef0
      _ ≤ ε / 3 := hδM
  have hmaster := rowGaugeDensity_sub_nu0_le_master hm3 hq5 (hgood n) (hchain n) (hμ n) hC0 (hdev n) hsmall
  dsimp only at hmaster
  rw [hEdef n]
  have hX0 : 0 ≤ paperX0 (μseq n) (standardExceptional (pseq n)) := paperX0_nonneg _ _
  have hR0 : 0 ≤ nonconstantRowMass (μseq n) := (hμ n).nonconstantRowMass_nonneg
  have hq3inv0 : 0 ≤ ((qseq n : ℝ) ^ 3)⁻¹ := by positivity
  have hX_cmp : -(1 / 2 - CX * (qseq n : ℝ)⁻¹) * paperX0 (μseq n) (standardExceptional (pseq n))
      ≤ -(1 / 2 - ε) * paperX0 (μseq n) (standardExceptional (pseq n)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hCXq]) hX0
  have hcoeff : -(1 - CR * (qseq n : ℝ)⁻¹
        - N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((qseq n : ℝ) * nonconstantRowMass (μseq n))
          + 128 * (1 + Real.sqrt C) * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 2
          + 256 * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 3))
      ≤ -(1 - ε) := by linarith only [hCRq, hN4_term, hε]
  have hR_cmp : -(1 - CR * (qseq n : ℝ)⁻¹
        - N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((qseq n : ℝ) * nonconstantRowMass (μseq n))
          + 128 * (1 + Real.sqrt C) * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 2
          + 256 * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 3))
        * ((qseq n : ℝ) ^ 3)⁻¹ * nonconstantRowMass (μseq n)
      ≤ -(1 - ε) * ((qseq n : ℝ) ^ 3)⁻¹ * nonconstantRowMass (μseq n) := by
    rw [mul_assoc _ ((qseq n : ℝ) ^ 3)⁻¹, mul_assoc _ ((qseq n : ℝ) ^ 3)⁻¹]
    exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hq3inv0 hR0)
  have hX_cmp' : -(1 / 2 - CX * (qseq n : ℝ)⁻¹) * paperX0 (μseq n) (standardExceptional (pseq n))
      ≤ -(1 / 2 - ε) * paperX0 (μseq n) (standardExceptional (pseq n)) := hX_cmp
  have hsum_cmp :
      -(1 / 2 - CX * (qseq n : ℝ)⁻¹) * paperX0 (μseq n) (standardExceptional (pseq n))
        - (1 - CR * (qseq n : ℝ)⁻¹
            - N4 * (64 * (1 + Real.sqrt C) ^ 2 * ((qseq n : ℝ) * nonconstantRowMass (μseq n))
              + 128 * (1 + Real.sqrt C) * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 2
              + 256 * ((qseq n : ℝ) * nonconstantRowMass (μseq n)) ^ 3))
          * ((qseq n : ℝ) ^ 3)⁻¹ * nonconstantRowMass (μseq n)
      ≤ -(1 / 2 - ε) * paperX0 (μseq n) (standardExceptional (pseq n))
        - (1 - ε) * ((qseq n : ℝ) ^ 3)⁻¹ * nonconstantRowMass (μseq n) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add hX_cmp' (by simpa only [neg_mul] using hR_cmp)
  have hcomb :
      rowGaugeDensity (Pseq n) (μseq n)
        - rowGaugeDensity (Pseq n)
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal (μseq n)) (standardExceptional (pseq n))))
      ≤ -(1 / 2 - ε) * paperX0 (μseq n) (standardExceptional (pseq n))
        - (1 - ε) * ((qseq n : ℝ) ^ 3)⁻¹ * nonconstantRowMass (μseq n) :=
    le_trans hmaster hsum_cmp
  linarith only [hcomb]

end UniformTuran
