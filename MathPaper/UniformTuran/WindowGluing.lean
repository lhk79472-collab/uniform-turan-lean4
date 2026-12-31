import MathPaper.UniformTuran.Section7LocalExact
import MathPaper.UniformTuran.Section7Universal
import MathPaper.UniformTuran.Section7Window
import MathPaper.UniformTuran.MarginalCorrection

/-!
# Bridge 3: Window gluing and gauge reduction to `StandardTemplateChain`

For any sequence of label laws `μ_n : (Fin m → Fin q_n) → ℝ` (`m ≥ 3`, odd `q_n → ∞`)
whose marginal-corrected uniformizations `μ̂_n = marginalCorrect μ_n` satisfy
- `q_n^3 * tau μ̂_n (R_id m q_n) → 0`,
- `q_n^4 * omega μ̂_n (R_id m q_n) ≤ 3 * (m+1 choose 4) + o(1)`,
- `coordinateMarginalDeviationSq μ_n s ≤ C * q_n⁻⁴`,

this file proves:
1. Trace identities linking `windowT`, `windowL` summed over all 4-subsets `I`
   to `tau μ̂ (R_id m q)` and `omega μ̂ (R_id m q)`.
2. Every consecutive 4-window `I_a = {a, a+1, a+2, a+3}` has `windowCouplings μ̂ I_a = fourTuple C_a C_a C_a C_a`.
3. Applying `universal_windowFunctional_ge_three` and `windowRigidity_apply_labelMarginal3_unconditional`
   and gluing overlapping consecutive windows (`r_a = p_{a+1}`) yields permutations
   `p_n` and chains `P_n : Fin m → Equiv.Perm (Fin q_n)` with `GoodMatchingLaw p_n p_n⁻¹`
   and `StandardTemplateChain p_n P_n`.
4. Pulling back `μ_n` via `gaugeLaw P_n μ_n x := μ_n (fun s => P_n s (x s))` preserves
   the density (`rowGaugeDensity P_n (gaugeLaw P_n μ_n) = eventProb μ_n (GoodWord (R_id m q_n))`)
   and `coordinateMarginalDeviationSq`, and yields `nonconstantRowMass (gaugeLaw P_n μ_n) = o(q_n⁻¹)`.
-/

namespace UniformTuran

open Finset
open scoped Classical

/-! ### Section 1: Window couplings and uniform leaf integration -/

/-- The layer index read by vertex `i` on the edge `{i, j}` in `R_id m q`. -/
def edgeLayer {m : ℕ} (i j : Fin (m + 1)) (hij : i ≠ j) : Fin m :=
  if h : i.val < j.val then ⟨j.val - 1, by have := j.isLt; omega⟩
  else ⟨j.val, by
    have := i.isLt; have := j.isLt
    have hgt : j.val < i.val := (lt_or_gt_of_ne (fun heq => hij (Fin.ext heq))).resolve_left h
    omega⟩

lemma edgeLayer_of_lt {m : ℕ} {i j : Fin (m + 1)} (h : i.val < j.val) :
    edgeLayer i j (Fin.ne_of_lt h) = ⟨j.val - 1, by have := j.isLt; omega⟩ := by
  simp [edgeLayer, h]

lemma edgeLayer_of_gt {m : ℕ} {i j : Fin (m + 1)} (h : j.val < i.val) :
    edgeLayer i j (Fin.ne_of_gt h) = ⟨j.val, by have := i.isLt; omega⟩ := by
  have hn : ¬ i.val < j.val := not_lt.mpr h.le
  simp [edgeLayer, hn]

/-- The 4-tuple of scaled 3-coordinate marginals attached to a 4-subset `I ⊆ Fin (m+1)`. -/
noncomputable def windowCouplings {m q : ℕ} (μ : (Fin m → Fin q) → ℝ)
    (I : Finset (Fin (m + 1))) (hI : I.card = 4) :
    Fin 4 → Fin q → Fin q → Fin q → ℝ :=
  let eI := I.orderEmbOfFin hI
  fun v x y z =>
    let iv := eI v
    let n0 := eI (neighborAt v 0)
    let n1 := eI (neighborAt v 1)
    let n2 := eI (neighborAt v 2)
    have h0 : iv ≠ n0 := eI.injective.ne (by fin_cases v <;> decide)
    have h1 : iv ≠ n1 := eI.injective.ne (by fin_cases v <;> decide)
    have h2 : iv ≠ n2 := eI.injective.ne (by fin_cases v <;> decide)
    (q : ℝ) * labelMarginal3 μ (edgeLayer iv n0 h0) (edgeLayer iv n1 h1) (edgeLayer iv n2 h2) x y z

lemma windowCouplings_isCoupling {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ)
    (I : Finset (Fin (m + 1))) (hI : I.card = 4) (v : Fin 4) :
    IsCoupling (windowCouplings μ I hI v) := by
  dsimp [windowCouplings]
  exact hμ.countingTriple_isCoupling hq _ _ _

lemma localMarg_labelMarginal3 {m q : ℕ} {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s0 s1 s2 : Fin m) (i j : Fin 3) (hij : i ≠ j) (a b : Fin q) :
    localMarg (fun x y z => (q : ℝ) * labelMarginal3 μ s0 s1 s2 x y z) i j a b
      = (q : ℝ) * labelMarginal2 μ
          (match i with | 0 => s0 | 1 => s1 | 2 => s2)
          (match j with | 0 => s0 | 1 => s1 | 2 => s2) a b := by
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  · dsimp [localMarg, margXY]; rw [← Finset.mul_sum]; congr 1
    exact hμ.marginal3_sum_right s0 s1 s2 a b
  · dsimp [localMarg, margXZ]; rw [← Finset.mul_sum]; congr 1
    have h := hμ.marginal3_sum_right s0 s2 s1 a b
    calc (∑ z, labelMarginal3 μ s0 s1 s2 a z b)
        = ∑ z, labelMarginal3 μ s0 s2 s1 a b z :=
          Finset.sum_congr rfl fun z _ => labelMarginal3_swap23 μ s0 s1 s2 a z b
      _ = labelMarginal2 μ s0 s2 a b := h
  · dsimp [localMarg, margXY]; rw [← Finset.mul_sum]; congr 1
    have h := hμ.marginal3_sum_right s1 s0 s2 a b
    calc (∑ z, labelMarginal3 μ s0 s1 s2 b a z)
        = ∑ z, labelMarginal3 μ s1 s0 s2 a b z :=
          Finset.sum_congr rfl fun z _ => labelMarginal3_swap12 μ s0 s1 s2 b a z
      _ = labelMarginal2 μ s1 s0 a b := h
  · dsimp [localMarg, margYZ]; rw [← Finset.mul_sum]; congr 1
    have h := hμ.marginal3_sum_right s1 s2 s0 a b
    calc (∑ x, labelMarginal3 μ s0 s1 s2 x a b)
        = ∑ x, labelMarginal3 μ s1 s2 s0 a b x :=
          Finset.sum_congr rfl fun x _ =>
            (labelMarginal3_swap12 μ s0 s1 s2 x a b).trans (labelMarginal3_swap23 μ s1 s0 s2 a x b)
      _ = labelMarginal2 μ s1 s2 a b := h
  · dsimp [localMarg, margXZ]; rw [← Finset.mul_sum]; congr 1
    have h := hμ.marginal3_sum_right s2 s0 s1 a b
    calc (∑ y, labelMarginal3 μ s0 s1 s2 b y a)
        = ∑ y, labelMarginal3 μ s2 s0 s1 a b y :=
          Finset.sum_congr rfl fun y _ =>
            (labelMarginal3_swap13 μ s0 s1 s2 b y a).trans (labelMarginal3_swap23 μ s2 s1 s0 a y b)
      _ = labelMarginal2 μ s2 s0 a b := h
  · dsimp [localMarg, margYZ]; rw [← Finset.mul_sum]; congr 1
    have h := hμ.marginal3_sum_right s2 s1 s0 a b
    calc (∑ x, labelMarginal3 μ s0 s1 s2 x b a)
        = ∑ x, labelMarginal3 μ s2 s1 s0 a b x :=
          Finset.sum_congr rfl fun x _ => labelMarginal3_swap13 μ s0 s1 s2 x b a
      _ = labelMarginal2 μ s2 s1 a b := h

lemma marginAt_windowCouplings {m q : ℕ} {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (I : Finset (Fin (m + 1))) (hI : I.card = 4)
    {v p s : Fin 4} (hpv : p ≠ v) (hsv : s ≠ v) (hps : p ≠ s) (a b : Fin q) :
    marginAt (windowCouplings μ I hI) v p s a b
      = (q : ℝ) * labelMarginal2 μ
          (edgeLayer (I.orderEmbOfFin hI v) (I.orderEmbOfFin hI p)
            ((I.orderEmbOfFin hI).injective.ne hpv.symm))
          (edgeLayer (I.orderEmbOfFin hI v) (I.orderEmbOfFin hI s)
            ((I.orderEmbOfFin hI).injective.ne hsv.symm)) a b := by
  have hne : coordIndex v p hpv ≠ coordIndex v s hsv := fun heq => hps <| by
    have := congrArg (neighborAt v) heq
    rwa [neighborAt_coordIndex, neighborAt_coordIndex] at this
  unfold marginAt
  rw [dif_pos hpv, dif_pos hsv]
  dsimp only [windowCouplings]
  rw [localMarg_labelMarginal3 hμ _ _ _ _ _ hne a b]
  have hp_nb := neighborAt_coordIndex v p hpv
  have hs_nb := neighborAt_coordIndex v s hsv
  generalize hcp : coordIndex v p hpv = cp at hp_nb hne ⊢
  generalize hcs : coordIndex v s hsv = cs at hs_nb hne ⊢
  fin_cases cp <;> fin_cases cs <;> simp_all

/-! ### Section 2: Trace identities for triangles and 4-cycles -/

/-- Exact formula for `pGraph μ (R_id m q)` on a triangle `{i, j, k}` (with `i, j, k` distinct). -/
lemma pGraph_triangle_R_id {m q : ℕ} {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {i j k : Fin (m + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    pGraph μ (R_id m q) (cliqueOn ({i, j, k} : Finset (Fin (m + 1))))
      = trace3
          (labelMarginal2 μ (edgeLayer i k hik) (edgeLayer i j hij))
          (labelMarginal2 μ (edgeLayer j i hij.symm) (edgeLayer j k hjk))
          (labelMarginal2 μ (edgeLayer k j hjk.symm) (edgeLayer k i hik.symm)) := by
  let S : Finset (Fin (m + 1)) := {i, j, k}
  let e := Equiv.piEquivPiSubtypeProd (fun t : Fin (m + 1) => t ∈ S) (fun _ => Fin m → Fin q)
  have htail : (∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q), ∏ t, μ (r t)) = 1 := by
    have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
      (g := fun (_ : {t : Fin (m + 1) // t ∉ S}) (x : Fin m → Fin q) => μ x)
    rw [Fintype.piFinset_univ] at this
    rw [this, Finset.prod_const, hμ.2, one_pow]
  have hsplit : ∀ p r, ∏ t : Fin (m + 1), μ (e.symm (p, r) t)
      = (∏ t : {t : Fin (m + 1) // t ∈ S}, μ (p t))
        * (∏ t : {t : Fin (m + 1) // t ∉ S}, μ (r t)) := fun p r => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin (m + 1) => t ∈ S)]
    congr 1
    · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro t _; dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_pos t.2]
    · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro t _; dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_neg t.2]
  have hpair_bad : ∀ (u v : Fin (m + 1)) (huv : u ≠ v) (x y : Fin m → Fin q),
      (u.val < v.val → ((x, y) ∉ R_id m q u v ↔ x (edgeLayer u v huv) = y (edgeLayer v u huv.symm))) ∧
      (v.val < u.val → ((y, x) ∉ R_id m q v u ↔ x (edgeLayer u v huv) = y (edgeLayer v u huv.symm))) := by
    intro u v huv x y; constructor
    · intro hlt; rw [R_id, mem_rowGaugePairRelations_iff _ u v hlt x y]
      simp [edgeLayer_of_lt hlt, edgeLayer_of_gt hlt, eq_comm]
    · intro hgt; rw [R_id, mem_rowGaugePairRelations_iff _ v u hgt y x]
      simp [edgeLayer_of_gt hgt, edgeLayer_of_lt hgt]
  have hcond : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      GraphEvent (R_id m q) (cliqueOn S) C ↔
        C i (edgeLayer i j hij) = C j (edgeLayer j i hij.symm) ∧
        C j (edgeLayer j k hjk) = C k (edgeLayer k j hjk.symm) ∧
        C k (edgeLayer k i hik.symm) = C i (edgeLayer i k hik) := by
    intro C; unfold GraphEvent
    have hmem_i : i ∈ S := by simp [S]
    have hmem_j : j ∈ S := by simp [S]
    have hmem_k : k ∈ S := by simp [S]
    have hpair_iff : ∀ (u v : Fin (m + 1)) (huv : u ≠ v),
        (∀ x y : Fin (m + 1), x.val < y.val → (x = u ∧ y = v ∨ x = v ∧ y = u) →
          (C x, C y) ∉ R_id m q x y)
        ↔ C u (edgeLayer u v huv) = C v (edgeLayer v u huv.symm) := by
      intro u v huv; constructor
      · intro h
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact (hpair_bad u v huv (C u) (C v)).1 hlt |>.mp (h u v hlt (Or.inl ⟨rfl, rfl⟩))
        · exact (hpair_bad u v huv (C u) (C v)).2 hgt |>.mp (h v u hgt (Or.inr ⟨rfl, rfl⟩))
      · intro heq x y hxy hcase
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hpair_bad x y huv (C x) (C y)).1 hxy |>.mpr heq
        · exact (hpair_bad y x huv (C y) (C x)).2 hxy |>.mpr heq
    constructor
    · intro h
      refine ⟨(hpair_iff i j hij).mp ?_, (hpair_iff j k hjk).mp ?_, (hpair_iff k i hik.symm).mp ?_⟩
      all_goals
        intro x y hxy hc
        apply h x y hxy
        simp only [cliqueOn_adj]
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Fin.ne_of_lt hxy, by simp [S], by simp [S]⟩
        · exact ⟨Fin.ne_of_lt hxy, by simp [S], by simp [S]⟩
    · rintro ⟨h1, h2, h3⟩ x y hxy hadj
      simp only [cliqueOn_adj] at hadj
      rcases hadj with ⟨hne, hx, hy⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact (hpair_iff _ _ hij).mpr h1 _ _ hxy (Or.inl ⟨rfl, rfl⟩)
      · exact (hpair_iff _ _ hik.symm).mpr h3 _ _ hxy (Or.inr ⟨rfl, rfl⟩)
      · exact (hpair_iff _ _ hij).mpr h1 _ _ hxy (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hne
      · exact (hpair_iff _ _ hjk).mpr h2 _ _ hxy (Or.inl ⟨rfl, rfl⟩)
      · exact (hpair_iff _ _ hik.symm).mpr h3 _ _ hxy (Or.inl ⟨rfl, rfl⟩)
      · exact (hpair_iff _ _ hjk).mpr h2 _ _ hxy (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hne
  let triEquiv : ({t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q))
      ≃ (Fin m → Fin q) × (Fin m → Fin q) × (Fin m → Fin q) :=
    { toFun := fun p => (p ⟨i, by simp [S]⟩, p ⟨j, by simp [S]⟩, p ⟨k, by simp [S]⟩)
      invFun := fun ⟨x, y, z⟩ t => if t.1 = i then x else if t.1 = j then y else z
      left_inv := fun p => funext fun ⟨t, ht⟩ => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> simp [hij.symm, hik.symm, hjk.symm]
      right_inv := fun ⟨x, y, z⟩ => by simp [hij.symm, hik.symm, hjk.symm] }
  have hprod3 : ∀ x y z : Fin m → Fin q,
      ∏ t : {t : Fin (m + 1) // t ∈ S}, μ (triEquiv.symm (x, y, z) t) = μ x * μ y * μ z := by
    intro x y z
    let S3 : Finset {t : Fin (m + 1) // t ∈ S} :=
      {⟨i, by simp [S]⟩, ⟨j, by simp [S]⟩, ⟨k, by simp [S]⟩}
    have hS3 : S3 = Finset.univ := by
      ext ⟨t, ht⟩; simp only [S3, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp
    have h1 : (⟨i, by simp [S]⟩ : {t // t ∈ S}) ∉ ({⟨j, by simp [S]⟩, ⟨k, by simp [S]⟩} : Finset _) := by
      simp [hij, hik]
    have h2 : (⟨j, by simp [S]⟩ : {t // t ∈ S}) ∉ ({⟨k, by simp [S]⟩} : Finset _) := by
      simp [hjk]
    rw [← hS3, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]
    dsimp [triEquiv]
    simp only [↓reduceIte, hij.symm, hik.symm, hjk.symm]
    ring
  unfold pGraph eventProb wordWeight
  have hrew_sum :
      (∑ C : Fin (m + 1) → (Fin m → Fin q),
        if GraphEvent (R_id m q) (cliqueOn S) C then ∏ t : Fin (m + 1), μ (C t) else 0)
      = ∑ C : Fin (m + 1) → (Fin m → Fin q),
          if C i (edgeLayer i j hij) = C j (edgeLayer j i hij.symm) ∧
             C j (edgeLayer j k hjk) = C k (edgeLayer k j hjk.symm) ∧
             C k (edgeLayer k i hik.symm) = C i (edgeLayer i k hik)
          then ∏ t : Fin (m + 1), μ (C t) else 0 :=
    Finset.sum_congr rfl fun C _ => by
      by_cases h : GraphEvent (R_id m q) (cliqueOn S) C
      · rw [if_pos h, if_pos ((hcond C).mp h)]
      · rw [if_neg h, if_neg (mt (hcond C).mpr h)]
  rw [hrew_sum]
  rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  have hfactor :
      (∑ p : {t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q),
        ∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q),
          if e.symm (p, r) i (edgeLayer i j hij) = e.symm (p, r) j (edgeLayer j i hij.symm) ∧
             e.symm (p, r) j (edgeLayer j k hjk) = e.symm (p, r) k (edgeLayer k j hjk.symm) ∧
             e.symm (p, r) k (edgeLayer k i hik.symm) = e.symm (p, r) i (edgeLayer i k hik)
          then ∏ t : Fin (m + 1), μ (e.symm (p, r) t) else 0)
      = (∑ p : {t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q),
          if p ⟨i, by simp [S]⟩ (edgeLayer i j hij) = p ⟨j, by simp [S]⟩ (edgeLayer j i hij.symm) ∧
             p ⟨j, by simp [S]⟩ (edgeLayer j k hjk) = p ⟨k, by simp [S]⟩ (edgeLayer k j hjk.symm) ∧
             p ⟨k, by simp [S]⟩ (edgeLayer k i hik.symm) = p ⟨i, by simp [S]⟩ (edgeLayer i k hik)
          then ∏ t : {t : Fin (m + 1) // t ∈ S}, μ (p t) else 0)
        * (∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q), ∏ t, μ (r t)) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    have hi_eq : e.symm (p, r) i = p ⟨i, by simp [S]⟩ := by
      dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_pos (by simp [S])]
    have hj_eq : e.symm (p, r) j = p ⟨j, by simp [S]⟩ := by
      dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_pos (by simp [S])]
    have hk_eq : e.symm (p, r) k = p ⟨k, by simp [S]⟩ := by
      dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_pos (by simp [S])]
    rw [hi_eq, hj_eq, hk_eq, hsplit]; split_ifs <;> ring
  rw [hfactor, htail, mul_one, ← Fintype.sum_equiv triEquiv.symm _ _ fun _ => rfl]
  rw [Fintype.sum_prod_type]
  calc (∑ x, ∑ yz : (Fin m → Fin q) × (Fin m → Fin q),
          if triEquiv.symm (x, yz) ⟨i, _⟩ (edgeLayer i j hij) = triEquiv.symm (x, yz) ⟨j, _⟩ (edgeLayer j i hij.symm) ∧
             triEquiv.symm (x, yz) ⟨j, _⟩ (edgeLayer j k hjk) = triEquiv.symm (x, yz) ⟨k, _⟩ (edgeLayer k j hjk.symm) ∧
             triEquiv.symm (x, yz) ⟨k, _⟩ (edgeLayer k i hik.symm) = triEquiv.symm (x, yz) ⟨i, _⟩ (edgeLayer i k hik)
          then ∏ t, μ (triEquiv.symm (x, yz) t) else 0)
      = ∑ x, ∑ y, ∑ z,
          if x (edgeLayer i j hij) = y (edgeLayer j i hij.symm) ∧
             y (edgeLayer j k hjk) = z (edgeLayer k j hjk.symm) ∧
             z (edgeLayer k i hik.symm) = x (edgeLayer i k hik)
          then μ x * μ y * μ z else 0 := by
        apply Finset.sum_congr rfl; intro x _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro z _
        rw [hprod3]
        simp [triEquiv, hij.symm, hik.symm, hjk.symm]
    _ = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
          (∑ x, if x (edgeLayer i k hik) = a ∧ x (edgeLayer i j hij) = b then μ x else 0) *
          (∑ y, if y (edgeLayer j i hij.symm) = b ∧ y (edgeLayer j k hjk) = c then μ y else 0) *
          (∑ z, if z (edgeLayer k j hjk.symm) = c ∧ z (edgeLayer k i hik.symm) = a then μ z else 0) := by
        have hstep : ∀ x y z : Fin m → Fin q,
            (if x (edgeLayer i j hij) = y (edgeLayer j i hij.symm) ∧
                y (edgeLayer j k hjk) = z (edgeLayer k j hjk.symm) ∧
                z (edgeLayer k i hik.symm) = x (edgeLayer i k hik)
             then μ x * μ y * μ z else 0)
            = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
                (if x (edgeLayer i k hik) = a ∧ x (edgeLayer i j hij) = b then μ x else 0) *
                (if y (edgeLayer j i hij.symm) = b ∧ y (edgeLayer j k hjk) = c then μ y else 0) *
                (if z (edgeLayer k j hjk.symm) = c ∧ z (edgeLayer k i hik.symm) = a then μ z else 0) := by
          intro x y z
          rw [Finset.sum_eq_single (x (edgeLayer i k hik))]
          · rw [Finset.sum_eq_single (x (edgeLayer i j hij))]
            · rw [Finset.sum_eq_single (y (edgeLayer j k hjk))]
              · by_cases h : x (edgeLayer i j hij) = y (edgeLayer j i hij.symm) ∧
                    y (edgeLayer j k hjk) = z (edgeLayer k j hjk.symm) ∧
                    z (edgeLayer k i hik.symm) = x (edgeLayer i k hik)
                · simp only [if_pos h, h.1, h.2.1, h.2.2, ↓reduceIte, and_self]
                · simp only [ite_eq_right h]
                  split_ifs with h1 h2 h3
                  · exact absurd ⟨h2.1.symm, h3.1.symm, h3.2⟩ h
                  all_goals ring
              · intro c _ hc; split_ifs with h1 h2 h3
                · exact absurd h2.2.symm hc
                all_goals ring
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b _ hb; apply Finset.sum_eq_zero; intro c _
              split_ifs with h1 h2 h3
              · exact absurd h1.2.symm hb
              all_goals ring
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha; apply Finset.sum_eq_zero; intro b _
            apply Finset.sum_eq_zero; intro c _
            split_ifs with h1 h2 h3
            · exact absurd h1.1.symm ha
            all_goals ring
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep]
        -- Swap sums cleanly.
        calc (∑ x, ∑ y, ∑ z, ∑ a, ∑ b, ∑ c,
                (if x (edgeLayer i k hik) = a ∧ x (edgeLayer i j hij) = b then μ x else 0) *
                (if y (edgeLayer j i hij.symm) = b ∧ y (edgeLayer j k hjk) = c then μ y else 0) *
                (if z (edgeLayer k j hjk.symm) = c ∧ z (edgeLayer k i hik.symm) = a then μ z else 0))
            = ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z,
                (if x (edgeLayer i k hik) = a ∧ x (edgeLayer i j hij) = b then μ x else 0) *
                (if y (edgeLayer j i hij.symm) = b ∧ y (edgeLayer j k hjk) = c then μ y else 0) *
                (if z (edgeLayer k j hjk.symm) = c ∧ z (edgeLayer k i hik.symm) = a then μ z else 0) := by
              conv_lhs => arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              conv_lhs => arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              conv_lhs => arg 2; ext x; arg 2; ext y; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = _ := by
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              apply Finset.sum_congr rfl; intro c _
              simp_rw [← Finset.mul_sum]
              simp_rw [← Finset.sum_mul]
              simp_rw [← Finset.mul_sum]
              simp_rw [← Finset.sum_mul]
    _ = _ := rfl

lemma triOriented_windowCouplings {m q : ℕ} {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (I : Finset (Fin (m + 1))) (hI : I.card = 4)
    {a b c : Fin 4} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    triOriented (windowCouplings μ I hI) a b c
      = (q : ℝ) ^ 3 * pGraph μ (R_id m q)
          (cliqueOn ({I.orderEmbOfFin hI a, I.orderEmbOfFin hI b, I.orderEmbOfFin hI c} : Finset _)) := by
  let eI := I.orderEmbOfFin hI
  have hiab : eI a ≠ eI b := eI.injective.ne hab
  have hibc : eI b ≠ eI c := eI.injective.ne hbc
  have hiac : eI a ≠ eI c := eI.injective.ne hac
  rw [pGraph_triangle_R_id hμ hiab hibc hiac]
  unfold triOriented
  have h1 := marginAt_windowCouplings hμ I hI hac.symm hab.symm hbc.symm
  have h2 := marginAt_windowCouplings hμ I hI hab hbc.symm hac
  have h3 := marginAt_windowCouplings hμ I hI hbc hac hab.symm
  unfold trace3
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
  rw [h1 x y, h2 y z, h3 z x]; ring

/-- Sum of `windowT` over all 4-subsets equals `(m - 2) * q^3 * tau μ (R_id m q)`. -/
theorem sum_windowT_eq_tau {m q : ℕ} (hm : 3 ≤ m) {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    (∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard 4,
        if hI : I.card = 4 then windowT (windowCouplings μ I hI) else 0)
      = ((m - 2 : ℕ) : ℝ) * (q : ℝ) ^ 3 * tau μ (R_id m q) := by
  let P4 := (Finset.univ : Finset (Fin (m + 1))).powersetCard 4
  have hrew : ∀ I ∈ P4,
      (if hI : I.card = 4 then windowT (windowCouplings μ I hI) else 0)
        = (q : ℝ) ^ 3 * ∑ S ∈ triangles (m + 1), if S ⊆ I then pGraph μ (R_id m q) (cliqueOn S) else 0 := by
    intro I hI
    have hcard : I.card = 4 := (Finset.mem_powersetCard.mp hI).2
    rw [dif_pos hcard]
    let eI := I.orderEmbOfFin hcard
    let sub3 : Finset (Fin 4) → Finset (Fin (m + 1)) := fun T => T.image eI
    have htris : (triangles (m + 1)).filter (fun S => S ⊆ I)
        = ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset _).image sub3 := by
      ext S; constructor
      · intro hS
        obtain ⟨hSt, hSI⟩ := Finset.mem_filter.mp hS
        have hScard : S.card = 3 := (Finset.mem_filter.mp hSt).2
        let T : Finset (Fin 4) := Finset.univ.filter (fun v => eI v ∈ S)
        have hTimg : sub3 T = S := by
          ext x; constructor
          · intro hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hv).2
          · intro hx
            have hxI : x ∈ I := hSI hx
            let v := (I.orderIsoOfFin hcard).symm ⟨x, hxI⟩
            have hvx : eI v = x := congrArg Subtype.val ((I.orderIsoOfFin hcard).apply_symm_apply ⟨x, hxI⟩)
            exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hvx]⟩, hvx⟩
        have hTcard : T.card = 3 := by
          rw [← hScard, ← hTimg, Finset.card_image_of_injective _ eI.injective]
        have hT4 : T ∈ ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset _) := by
          have hcomp : Tᶜ.card = 1 := by
            have := Finset.card_compl T; simp [hTcard] at this; exact this
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcomp
          have hTeq : T = ({w} : Finset (Fin 4))ᶜ := by rw [← hw, compl_compl]
          fin_cases w <;> (rw [hTeq]; decide)
        exact Finset.mem_image.mpr ⟨T, hT4, hTimg⟩
      · intro hS
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ eI.injective]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hT
          rcases hT with rfl | rfl | rfl | rfl <;> decide
        · intro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.orderEmbOfFin_mem I hcard v
    have hdisj : Set.InjOn sub3 (↑({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
      intro T1 _ T2 _ heq; ext v
      constructor <;> intro hv
      · have : eI v ∈ sub3 T2 := heq ▸ Finset.mem_image_of_mem eI hv
        obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp this
        rwa [← eI.injective hwe]
      · have : eI v ∈ sub3 T1 := heq.symm ▸ Finset.mem_image_of_mem eI hv
        obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp this
        rwa [← eI.injective hwe]
    rw [← Finset.sum_filter, htris, Finset.sum_image hdisj]
    have h1 : ({0, 1, 2} : Finset (Fin 4)) ∉ ({({0, 1, 3} : Finset (Fin 4)), {0, 2, 3}, {1, 2, 3}} : Finset _) := by decide
    have h2 : ({0, 1, 3} : Finset (Fin 4)) ∉ ({({0, 2, 3} : Finset (Fin 4)), {1, 2, 3}} : Finset _) := by decide
    have h3 : ({0, 2, 3} : Finset (Fin 4)) ∉ ({({1, 2, 3} : Finset (Fin 4))} : Finset _) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    unfold windowT
    rw [triOriented_windowCouplings hμ I hcard (by decide) (by decide) (by decide),
        triOriented_windowCouplings hμ I hcard (by decide) (by decide) (by decide),
        triOriented_windowCouplings hμ I hcard (by decide) (by decide) (by decide),
        triOriented_windowCouplings hμ I hcard (by decide) (by decide) (by decide)]
    simp only [sub3, Finset.image_insert, Finset.image_singleton]
    ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_comm]
  unfold tau
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S hS
  have hScard : S.card = 3 := (Finset.mem_filter.mp hS).2
  have hcnt : (P4.filter (fun I => S ⊆ I)).card = m - 2 := by
    have hbij : (P4.filter (fun I => S ⊆ I)).card = Sᶜ.card := by
      symm
      refine Finset.card_bij (fun x _ => insert x S) ?_ ?_ ?_
      · intro x hx
        have hxS : x ∉ S := Finset.mem_compl.mp hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_insert x S⟩
        rw [Finset.card_insert_of_notMem hxS, hScard]
      · intro x1 hx1 x2 hx2 heq
        have h1 : x1 ∉ S := Finset.mem_compl.mp hx1
        have h2 : x2 ∉ S := Finset.mem_compl.mp hx2
        have : x1 ∈ insert x2 S := heq ▸ Finset.mem_insert_self x1 S
        exact (Finset.mem_insert.mp this).resolve_right h1
      · intro I hI
        obtain ⟨hI4, hSI⟩ := Finset.mem_filter.mp hI
        have hcardI : I.card = 4 := (Finset.mem_powersetCard.mp hI4).2
        have hdiff : (I \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset hSI, hcardI, hScard]
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
        have hxIS : x ∈ I \ S := by rw [hx]; exact Finset.mem_singleton_self x
        refine ⟨x, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hxIS).2, ?_⟩
        ext y; simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hy)
          · exact (Finset.mem_sdiff.mp hxIS).1
          · exact hSI hy
        · intro hy
          by_cases hyS : y ∈ S
          · exact Or.inr hyS
          · left
            have : y ∈ I \ S := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
            rw [hx, Finset.mem_singleton] at this; exact this
    rw [hbij, Finset.card_compl, Fintype.card_fin, hScard]; omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
  ring

/-- Uniform leaf integration: for any 4-cycle `H` and any edge `e ∈ H.edgeSet`,
`pGraph μ (R_id m q) (H.deleteEdges {e}) = q⁻¹ ^ 3` when `μ` has uniform marginals. -/
lemma pGraph_deleteEdge_fourCycle_uniform {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ)
    {H : SimpleGraph (Fin (m + 1))} (hH : H ∈ fourCycles (m + 1))
    {e : Sym2 (Fin (m + 1))} (he : e ∈ H.edgeSet) :
    pGraph μ (R_id m q) (H.deleteEdges {e}) = ((q : ℝ)⁻¹) ^ 3 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨emb, hemb_inj, hemb_iff, hemb_surj⟩ := mem_fourCycles.mp hH
  -- Find a 4-vertex path order `(v0, v1, v2, v3)` for `H.deleteEdges {e}`.
  have hpath : ∃ v0 v1 v2 v3 : Fin (m + 1),
      [v0, v1, v2, v3].Nodup ∧
      ∀ x y : Fin (m + 1), (H.deleteEdges {e}).Adj x y ↔
        (x = v0 ∧ y = v1) ∨ (x = v1 ∧ y = v0) ∨
        (x = v1 ∧ y = v2) ∨ (x = v2 ∧ y = v1) ∨
        (x = v2 ∧ y = v3) ∨ (x = v3 ∧ y = v2) := by
    have hHeq : ∀ u v : Fin (m + 1), H.Adj u v ↔
        (u = emb 0 ∧ v = emb 1) ∨ (u = emb 1 ∧ v = emb 0) ∨
        (u = emb 1 ∧ v = emb 2) ∨ (u = emb 2 ∧ v = emb 1) ∨
        (u = emb 2 ∧ v = emb 3) ∨ (u = emb 3 ∧ v = emb 2) ∨
        (u = emb 3 ∧ v = emb 0) ∨ (u = emb 0 ∧ v = emb 3) := by
      intro u v; constructor
      · intro huv; obtain ⟨i, j, rfl, rfl⟩ := hemb_surj u v huv
        have := (hemb_iff i j).mp huv
        fin_cases i <;> fin_cases j <;> simp_all [cycle4Adj]
      · intro h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hemb_iff 0 1).mpr (Or.inl rfl)
        · exact (hemb_iff 1 0).mpr (Or.inr rfl)
        · exact (hemb_iff 1 2).mpr (Or.inl rfl)
        · exact (hemb_iff 2 1).mpr (Or.inr rfl)
        · exact (hemb_iff 2 3).mpr (Or.inl rfl)
        · exact (hemb_iff 3 2).mpr (Or.inr rfl)
        · exact (hemb_iff 3 0).mpr (Or.inl rfl)
        · exact (hemb_iff 0 3).mpr (Or.inr rfl)
    have hne : ∀ i j : Fin 4, i ≠ j → emb i ≠ emb j := fun i j hij h => hij (hemb_inj h)
    have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h03 := hne 0 3 (by decide)
    have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide); have h23 := hne 2 3 (by decide)
    induction e using Sym2.ind with
    | mk u v =>
      rw [SimpleGraph.mem_edgeSet, hHeq u v] at he
      have hpair : ∀ (a b c d : Fin (m + 1)),
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (∀ x y, H.Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = b) ∨
            (x = c ∧ y = d) ∨ (x = d ∧ y = c) ∨ (x = d ∧ y = a) ∨ (x = a ∧ y = d)) →
          s(u, v) = s(d, a) →
          ∀ x y, (H.deleteEdges {s(u, v)}).Adj x y ↔
            (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = b) ∨
            (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
        intro a b c d hab hac had hbc hbd hcd hadj heq x y
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, heq, hadj x y]
        constructor
        · rintro ⟨h, hn⟩
          rcases h with h | h | h | h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact absurd rfl hn
          · exact absurd Sym2.eq_swap hn
        · intro h; refine ⟨?_, ?_⟩
          · rcases h with h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · intro hda; rcases Sym2.eq_iff.mp hda with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            all_goals rw [h1] at hx; rw [h2] at hy
            all_goals first
              | exact absurd hx hda_ne | exact absurd hx hda_ne.symm
              | exact absurd hx hab | exact absurd hx hab.symm
              | exact absurd hx hbc | exact absurd hx hbc.symm
              | exact absurd hx hcd | exact absurd hx hcd.symm
              | exact absurd hx hac | exact absurd hx hac.symm
              | exact absurd hx hbd | exact absurd hx hbd.symm
              | exact absurd hy hda_ne | exact absurd hy hda_ne.symm
              | exact absurd hy hab | exact absurd hy hab.symm
              | exact absurd hy hbc | exact absurd hy hbc.symm
              | exact absurd hy hcd | exact absurd hy hcd.symm
              | exact absurd hy hac | exact absurd hy hac.symm
              | exact absurd hy hbd | exact absurd hy hbd.symm
      have hrot1 : ∀ x y, H.Adj x y ↔
          (x = emb 1 ∧ y = emb 2) ∨ (x = emb 2 ∧ y = emb 1) ∨
          (x = emb 2 ∧ y = emb 3) ∨ (x = emb 3 ∧ y = emb 2) ∨
          (x = emb 3 ∧ y = emb 0) ∨ (x = emb 0 ∧ y = emb 3) ∨
          (x = emb 0 ∧ y = emb 1) ∨ (x = emb 1 ∧ y = emb 0) := fun x y => by
        rw [hHeq]; constructor
        · rintro (h | h | h | h | h | h | h | h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · rintro (h | h | h | h | h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      have hrot2 : ∀ x y, H.Adj x y ↔
          (x = emb 2 ∧ y = emb 3) ∨ (x = emb 3 ∧ y = emb 2) ∨
          (x = emb 3 ∧ y = emb 0) ∨ (x = emb 0 ∧ y = emb 3) ∨
          (x = emb 0 ∧ y = emb 1) ∨ (x = emb 1 ∧ y = emb 0) ∨
          (x = emb 1 ∧ y = emb 2) ∨ (x = emb 2 ∧ y = emb 1) := fun x y => by
        rw [hrot1]; constructor
        · rintro (h | h | h | h | h | h | h | h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · rintro (h | h | h | h | h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      have hrot3 : ∀ x y, H.Adj x y ↔
          (x = emb 3 ∧ y = emb 0) ∨ (x = emb 0 ∧ y = emb 3) ∨
          (x = emb 0 ∧ y = emb 1) ∨ (x = emb 1 ∧ y = emb 0) ∨
          (x = emb 1 ∧ y = emb 2) ∨ (x = emb 2 ∧ y = emb 1) ∨
          (x = emb 2 ∧ y = emb 3) ∨ (x = emb 3 ∧ y = emb 2) := fun x y => by
        rw [hrot2]; constructor
        · rintro (h | h | h | h | h | h | h | h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · rintro (h | h | h | h | h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨emb 1, emb 2, emb 3, emb 0, by simp [List.nodup_cons, List.nodup_singleton, h01.symm, h02.symm, h03.symm, h12, h13, h23],
          hpair _ _ _ _ h12 h13 h01.symm h23 h02.symm h03.symm hrot1 rfl⟩
      · exact ⟨emb 1, emb 2, emb 3, emb 0, by simp [List.nodup_cons, List.nodup_singleton, h01.symm, h02.symm, h03.symm, h12, h13, h23],
          hpair _ _ _ _ h12 h13 h01.symm h23 h02.symm h03.symm hrot1 Sym2.eq_swap⟩
      · exact ⟨emb 2, emb 3, emb 0, emb 1, by simp [List.nodup_cons, List.nodup_singleton, h01, h02.symm, h03.symm, h12.symm, h13.symm, h23],
          hpair _ _ _ _ h23 h02.symm h12.symm h03.symm h13.symm h01 hrot2 rfl⟩
      · exact ⟨emb 2, emb 3, emb 0, emb 1, by simp [List.nodup_cons, List.nodup_singleton, h01, h02.symm, h03.symm, h12.symm, h13.symm, h23],
          hpair _ _ _ _ h23 h02.symm h12.symm h03.symm h13.symm h01 hrot2 Sym2.eq_swap⟩
      · exact ⟨emb 3, emb 0, emb 1, emb 2, by simp [List.nodup_cons, List.nodup_singleton, h01, h02, h03.symm, h12, h13.symm, h23.symm],
          hpair _ _ _ _ h03.symm h13.symm h23.symm h01 h02 h12 hrot3 rfl⟩
      · exact ⟨emb 3, emb 0, emb 1, emb 2, by simp [List.nodup_cons, List.nodup_singleton, h01, h02, h03.symm, h12, h13.symm, h23.symm],
          hpair _ _ _ _ h03.symm h13.symm h23.symm h01 h02 h12 hrot3 Sym2.eq_swap⟩
      · exact ⟨emb 0, emb 1, emb 2, emb 3, by simp [h01, h02, h03, h12, h13, h23],
          hpair _ _ _ _ h01 h02 h03 h12 h13 h23 hHeq rfl⟩
      · exact ⟨emb 0, emb 1, emb 2, emb 3, by simp [h01, h02, h03, h12, h13, h23],
          hpair _ _ _ _ h01 h02 h03 h12 h13 h23 hHeq Sym2.eq_swap⟩
  obtain ⟨v0, v1, v2, v3, hnd, hadj⟩ := hpath
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd
  obtain ⟨⟨(h01 : v0 ≠ v1), (h02 : v0 ≠ v2), (h03 : v0 ≠ v3)⟩,
    ⟨(h12 : v1 ≠ v2), (h13 : v1 ≠ v3)⟩, (h23 : v2 ≠ v3)⟩ := hnd
  let S : Finset (Fin (m + 1)) := {v0, v1, v2, v3}
  let fEquiv := Equiv.piEquivPiSubtypeProd (fun t : Fin (m + 1) => t ∈ S) (fun _ => Fin m → Fin q)
  have htail : (∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q), ∏ t, μ (r t)) = 1 := by
    have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
      (g := fun (_ : {t : Fin (m + 1) // t ∉ S}) (x : Fin m → Fin q) => μ x)
    rw [Fintype.piFinset_univ] at this
    rw [this, Finset.prod_const, hμ.1.2, one_pow]
  have hsplit : ∀ p r, ∏ t : Fin (m + 1), μ (fEquiv.symm (p, r) t)
      = (∏ t : {t : Fin (m + 1) // t ∈ S}, μ (p t))
        * (∏ t : {t : Fin (m + 1) // t ∉ S}, μ (r t)) := fun p r => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin (m + 1) => t ∈ S)]
    congr 1
    · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro t _; dsimp [fEquiv, Equiv.piEquivPiSubtypeProd]; rw [dif_pos t.2]
    · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro t _; dsimp [fEquiv, Equiv.piEquivPiSubtypeProd]; rw [dif_neg t.2]
  have hpair_bad : ∀ (u v : Fin (m + 1)) (huv : u ≠ v) (x y : Fin m → Fin q),
      (u.val < v.val → ((x, y) ∉ R_id m q u v ↔ x (edgeLayer u v huv) = y (edgeLayer v u huv.symm))) ∧
      (v.val < u.val → ((y, x) ∉ R_id m q v u ↔ x (edgeLayer u v huv) = y (edgeLayer v u huv.symm))) := by
    intro u v huv x y; constructor
    · intro hlt; rw [R_id, mem_rowGaugePairRelations_iff _ u v hlt x y]
      simp [edgeLayer_of_lt hlt, edgeLayer_of_gt hlt, eq_comm]
    · intro hgt; rw [R_id, mem_rowGaugePairRelations_iff _ v u hgt y x]
      simp [edgeLayer_of_gt hgt, edgeLayer_of_lt hgt]
  have hcond : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      GraphEvent (R_id m q) (H.deleteEdges {e}) C ↔
        C v0 (edgeLayer v0 v1 h01) = C v1 (edgeLayer v1 v0 h01.symm) ∧
        C v1 (edgeLayer v1 v2 h12) = C v2 (edgeLayer v2 v1 h12.symm) ∧
        C v2 (edgeLayer v2 v3 h23) = C v3 (edgeLayer v3 v2 h23.symm) := by
    intro C; unfold GraphEvent
    have hp_iff : ∀ (u v : Fin (m + 1)) (huv : u ≠ v),
        (∀ x y : Fin (m + 1), x.val < y.val → (x = u ∧ y = v ∨ x = v ∧ y = u) →
          (C x, C y) ∉ R_id m q x y)
        ↔ C u (edgeLayer u v huv) = C v (edgeLayer v u huv.symm) := fun u v huv => by
      constructor
      · intro h
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact (hpair_bad u v huv (C u) (C v)).1 hlt |>.mp (h u v hlt (Or.inl ⟨rfl, rfl⟩))
        · exact (hpair_bad u v huv (C u) (C v)).2 hgt |>.mp (h v u hgt (Or.inr ⟨rfl, rfl⟩))
      · intro heq x y hxy hcase
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hpair_bad x y huv (C x) (C y)).1 hxy |>.mpr heq
        · exact (hpair_bad y x huv (C y) (C x)).2 hxy |>.mpr heq
    constructor
    · intro h
      refine ⟨(hp_iff v0 v1 h01).mp fun x y hxy hc => h x y hxy ((hadj x y).mpr (hc.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))),
              (hp_iff v1 v2 h12).mp fun x y hxy hc => h x y hxy ((hadj x y).mpr (hc.elim (fun h1 => Or.inr (Or.inr (Or.inl h1))) (fun h2 => Or.inr (Or.inr (Or.inr (Or.inl h2)))))),
              (hp_iff v2 v3 h23).mp fun x y hxy hc => h x y hxy ((hadj x y).mpr (hc.elim (fun h1 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))) (fun h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))))⟩
    · rintro ⟨h1, h2, h3⟩ x y hxy he'
      rw [hadj] at he'
      rcases he' with hc | hc | hc | hc | hc | hc
      · exact (hp_iff _ _ h01).mpr h1 _ _ hxy (Or.inl hc)
      · exact (hp_iff _ _ h01).mpr h1 _ _ hxy (Or.inr hc)
      · exact (hp_iff _ _ h12).mpr h2 _ _ hxy (Or.inl hc)
      · exact (hp_iff _ _ h12).mpr h2 _ _ hxy (Or.inr hc)
      · exact (hp_iff _ _ h23).mpr h3 _ _ hxy (Or.inl hc)
      · exact (hp_iff _ _ h23).mpr h3 _ _ hxy (Or.inr hc)
  let qEquiv : ({t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q))
      ≃ (Fin m → Fin q) × (Fin m → Fin q) × (Fin m → Fin q) × (Fin m → Fin q) :=
    { toFun := fun p => (p ⟨v0, by simp [S]⟩, p ⟨v1, by simp [S]⟩, p ⟨v2, by simp [S]⟩, p ⟨v3, by simp [S]⟩)
      invFun := fun ⟨x0, x1, x2, x3⟩ t =>
        if t.1 = v0 then x0 else if t.1 = v1 then x1 else if t.1 = v2 then x2 else x3
      left_inv := fun p => funext fun ⟨t, ht⟩ => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      right_inv := fun ⟨x0, x1, x2, x3⟩ => by simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] }
  have hprod4 : ∀ x0 x1 x2 x3 : Fin m → Fin q,
      ∏ t : {t : Fin (m + 1) // t ∈ S}, μ (qEquiv.symm (x0, x1, x2, x3) t)
        = μ x0 * μ x1 * μ x2 * μ x3 := fun x0 x1 x2 x3 => by
    let S4 : Finset {t : Fin (m + 1) // t ∈ S} :=
      {⟨v0, by simp [S]⟩, ⟨v1, by simp [S]⟩, ⟨v2, by simp [S]⟩, ⟨v3, by simp [S]⟩}
    have hS4 : S4 = Finset.univ := by
      ext ⟨t, ht⟩; simp only [S4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp
    have h1 : (⟨v0, by simp [S]⟩ : {t // t ∈ S}) ∉ ({⟨v1, by simp [S]⟩, ⟨v2, by simp [S]⟩, ⟨v3, by simp [S]⟩} : Finset _) := by
      simp [h01, h02, h03]
    have h2 : (⟨v1, by simp [S]⟩ : {t // t ∈ S}) ∉ ({⟨v2, by simp [S]⟩, ⟨v3, by simp [S]⟩} : Finset _) := by
      simp [h12, h13]
    have h3 : (⟨v2, by simp [S]⟩ : {t // t ∈ S}) ∉ ({⟨v3, by simp [S]⟩} : Finset _) := by
      simp [h23]
    rw [← hS4, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3, Finset.prod_singleton]
    simp [qEquiv, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]; ring
  -- Sum sequentially over leaves x3, x2, x1, x0!
  unfold pGraph eventProb wordWeight
  have hrew_sum :
      (∑ C : Fin (m + 1) → (Fin m → Fin q),
        if GraphEvent (R_id m q) (H.deleteEdges {e}) C then ∏ t : Fin (m + 1), μ (C t) else 0)
      = ∑ C : Fin (m + 1) → (Fin m → Fin q),
          if C v0 (edgeLayer v0 v1 h01) = C v1 (edgeLayer v1 v0 h01.symm) ∧
             C v1 (edgeLayer v1 v2 h12) = C v2 (edgeLayer v2 v1 h12.symm) ∧
             C v2 (edgeLayer v2 v3 h23) = C v3 (edgeLayer v3 v2 h23.symm)
          then ∏ t : Fin (m + 1), μ (C t) else 0 :=
    Finset.sum_congr rfl fun C _ => by
      by_cases h : GraphEvent (R_id m q) (H.deleteEdges {e}) C
      · rw [if_pos h, if_pos ((hcond C).mp h)]
      · rw [if_neg h, if_neg (mt (hcond C).mpr h)]
  rw [hrew_sum]
  rw [← Fintype.sum_equiv fEquiv.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  have hfactor :
      (∑ p : {t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q),
        ∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q),
          if fEquiv.symm (p, r) v0 (edgeLayer v0 v1 h01) = fEquiv.symm (p, r) v1 (edgeLayer v1 v0 h01.symm) ∧
             fEquiv.symm (p, r) v1 (edgeLayer v1 v2 h12) = fEquiv.symm (p, r) v2 (edgeLayer v2 v1 h12.symm) ∧
             fEquiv.symm (p, r) v2 (edgeLayer v2 v3 h23) = fEquiv.symm (p, r) v3 (edgeLayer v3 v2 h23.symm)
          then ∏ t : Fin (m + 1), μ (fEquiv.symm (p, r) t) else 0)
      = (∑ p : {t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q),
          if p ⟨v0, by simp [S]⟩ (edgeLayer v0 v1 h01) = p ⟨v1, by simp [S]⟩ (edgeLayer v1 v0 h01.symm) ∧
             p ⟨v1, by simp [S]⟩ (edgeLayer v1 v2 h12) = p ⟨v2, by simp [S]⟩ (edgeLayer v2 v1 h12.symm) ∧
             p ⟨v2, by simp [S]⟩ (edgeLayer v2 v3 h23) = p ⟨v3, by simp [S]⟩ (edgeLayer v3 v2 h23.symm)
          then ∏ t : {t : Fin (m + 1) // t ∈ S}, μ (p t) else 0)
        * (∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q), ∏ t, μ (r t)) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    have h_eq : ∀ u (hu : u ∈ S), fEquiv.symm (p, r) u = p ⟨u, hu⟩ := fun u hu => by
      dsimp [fEquiv, Equiv.piEquivPiSubtypeProd]; rw [dif_pos hu]
    rw [h_eq v0 (by simp [S]), h_eq v1 (by simp [S]), h_eq v2 (by simp [S]), h_eq v3 (by simp [S]), hsplit]
    split_ifs <;> ring
  rw [hfactor, htail, mul_one, ← Fintype.sum_equiv qEquiv.symm _ _ fun _ => rfl]
  simp_rw [Fintype.sum_prod_type]
  have hleaf : ∀ (s : Fin m) (a : Fin q), (∑ x : Fin m → Fin q, if x s = a then μ x else 0) = (q : ℝ)⁻¹ := by
    intro s a; simpa [labelMarginal] using hμ.2 s a
  calc (∑ x0, ∑ x1, ∑ x2, ∑ x3,
          if qEquiv.symm (x0, x1, x2, x3) ⟨v0, _⟩ (edgeLayer v0 v1 h01) = qEquiv.symm (x0, x1, x2, x3) ⟨v1, _⟩ (edgeLayer v1 v0 h01.symm) ∧
             qEquiv.symm (x0, x1, x2, x3) ⟨v1, _⟩ (edgeLayer v1 v2 h12) = qEquiv.symm (x0, x1, x2, x3) ⟨v2, _⟩ (edgeLayer v2 v1 h12.symm) ∧
             qEquiv.symm (x0, x1, x2, x3) ⟨v2, _⟩ (edgeLayer v2 v3 h23) = qEquiv.symm (x0, x1, x2, x3) ⟨v3, _⟩ (edgeLayer v3 v2 h23.symm)
          then ∏ t, μ (qEquiv.symm (x0, x1, x2, x3) t) else 0)
      = ∑ x0, ∑ x1, ∑ x2, ∑ x3,
          if x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
             x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm) ∧
             x2 (edgeLayer v2 v3 h23) = x3 (edgeLayer v3 v2 h23.symm)
          then μ x0 * μ x1 * μ x2 * μ x3 else 0 := by
        apply Finset.sum_congr rfl; intro x0 _
        apply Finset.sum_congr rfl; intro x1 _
        apply Finset.sum_congr rfl; intro x2 _
        apply Finset.sum_congr rfl; intro x3 _
        rw [hprod4]; simp [qEquiv, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
    _ = ∑ x0, ∑ x1, ∑ x2,
          (if x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
              x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm)
           then μ x0 * μ x1 * μ x2 else 0) * (q : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl; intro x0 _
        apply Finset.sum_congr rfl; intro x1 _
        apply Finset.sum_congr rfl; intro x2 _
        by_cases h : x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
            x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm)
        · rw [if_pos h, ← hleaf (edgeLayer v3 v2 h23.symm) (x2 (edgeLayer v2 v3 h23)), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x3 _
          by_cases h3 : x2 (edgeLayer v2 v3 h23) = x3 (edgeLayer v3 v2 h23.symm)
          · have hh : x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
                x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm) ∧
                x2 (edgeLayer v2 v3 h23) = x3 (edgeLayer v3 v2 h23.symm) := ⟨h.1, h.2, h3⟩
            rw [if_pos hh, if_pos h3.symm]
          · have hn : ¬ (x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
                x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm) ∧
                x2 (edgeLayer v2 v3 h23) = x3 (edgeLayer v3 v2 h23.symm)) := fun hh => h3 hh.2.2
            have h3' : x3 (edgeLayer v3 v2 h23.symm) ≠ x2 (edgeLayer v2 v3 h23) := Ne.symm h3
            simp only [if_neg h3', if_neg hn, mul_zero]
        · rw [if_neg h, zero_mul]; apply Finset.sum_eq_zero; intro x3 _
          have hn : ¬ (x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
              x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm) ∧
              x2 (edgeLayer v2 v3 h23) = x3 (edgeLayer v3 v2 h23.symm)) :=
            fun hh => h ⟨hh.1, hh.2.1⟩
          rw [if_neg hn]
    _ = ∑ x0, ∑ x1,
          (if x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm)
           then μ x0 * μ x1 else 0) * ((q : ℝ)⁻¹) ^ 2 := by
        apply Finset.sum_congr rfl; intro x0 _
        apply Finset.sum_congr rfl; intro x1 _
        rw [← Finset.sum_mul, show ((q : ℝ)⁻¹) ^ 2 = (q : ℝ)⁻¹ * (q : ℝ)⁻¹ by ring, ← mul_assoc]
        congr 1
        by_cases h : x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm)
        · rw [if_pos h, ← hleaf (edgeLayer v2 v1 h12.symm) (x1 (edgeLayer v1 v2 h12)), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x2 _
          by_cases h2 : x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm)
          · have hh : x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
                x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm) := ⟨h, h2⟩
            rw [if_pos hh, if_pos h2.symm]
          · have hn : ¬ (x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
                x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm)) := fun hh => h2 hh.2
            have h2' : x2 (edgeLayer v2 v1 h12.symm) ≠ x1 (edgeLayer v1 v2 h12) := Ne.symm h2
            simp only [if_neg h2', if_neg hn, mul_zero]
        · rw [if_neg h, zero_mul]; apply Finset.sum_eq_zero; intro x2 _
          have hn : ¬ (x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
              x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm)) := fun hh => h hh.1
          rw [if_neg hn]
    _ = ∑ x0, μ x0 * ((q : ℝ)⁻¹) ^ 3 := by
        apply Finset.sum_congr rfl; intro x0 _
        rw [← Finset.sum_mul, show ((q : ℝ)⁻¹) ^ 3 = (q : ℝ)⁻¹ * ((q : ℝ)⁻¹) ^ 2 by ring, ← mul_assoc]
        congr 1
        rw [← hleaf (edgeLayer v1 v0 h01.symm) (x0 (edgeLayer v0 v1 h01)), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x1 _
        by_cases h1 : x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm)
        · rw [if_pos h1, if_pos h1.symm]
        · rw [if_neg h1, if_neg (Ne.symm h1), mul_zero]
    _ = ((q : ℝ)⁻¹) ^ 3 := by rw [← Finset.sum_mul, hμ.1.2, one_mul]

/-- Exact formula for `pGraph μ (R_id m q)` on a 4-cycle `(v0, v1, v2, v3)`. -/
lemma pGraph_fourCycle_R_id {m q : ℕ} {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {v0 v1 v2 v3 : Fin (m + 1)} (hnd : [v0, v1, v2, v3].Nodup)
    {H : SimpleGraph (Fin (m + 1))}
    (hadj : ∀ x y : Fin (m + 1), H.Adj x y ↔
      (x = v0 ∧ y = v1) ∨ (x = v1 ∧ y = v0) ∨
      (x = v1 ∧ y = v2) ∨ (x = v2 ∧ y = v1) ∨
      (x = v2 ∧ y = v3) ∨ (x = v3 ∧ y = v2) ∨
      (x = v3 ∧ y = v0) ∨ (x = v0 ∧ y = v3)) :
    pGraph μ (R_id m q) H
      = trace4
          (labelMarginal2 μ (edgeLayer v0 v3 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd; exact hnd.1.2.2))
                            (edgeLayer v0 v1 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd; exact hnd.1.1)))
          (labelMarginal2 μ (edgeLayer v1 v0 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd; exact Ne.symm hnd.1.1))
                            (edgeLayer v1 v2 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd; exact hnd.2.1.1)))
          (labelMarginal2 μ (edgeLayer v2 v1 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd; exact Ne.symm hnd.2.1.1))
                            (edgeLayer v2 v3 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd; exact hnd.2.2)))
          (labelMarginal2 μ (edgeLayer v3 v2 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd; exact Ne.symm hnd.2.2))
                            (edgeLayer v3 v0 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd; exact Ne.symm hnd.1.2.2))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or] at hnd
  obtain ⟨⟨(h01 : v0 ≠ v1), (h02 : v0 ≠ v2), (h03 : v0 ≠ v3)⟩,
    ⟨(h12 : v1 ≠ v2), (h13 : v1 ≠ v3)⟩, (h23 : v2 ≠ v3)⟩ := hnd
  let S : Finset (Fin (m + 1)) := {v0, v1, v2, v3}
  let fEquiv := Equiv.piEquivPiSubtypeProd (fun t : Fin (m + 1) => t ∈ S) (fun _ => Fin m → Fin q)
  have htail : (∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q), ∏ t, μ (r t)) = 1 := by
    have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
      (g := fun (_ : {t : Fin (m + 1) // t ∉ S}) (x : Fin m → Fin q) => μ x)
    rw [Fintype.piFinset_univ] at this
    rw [this, Finset.prod_const, hμ.2, one_pow]
  have hsplit : ∀ p r, ∏ t : Fin (m + 1), μ (fEquiv.symm (p, r) t)
      = (∏ t : {t : Fin (m + 1) // t ∈ S}, μ (p t))
        * (∏ t : {t : Fin (m + 1) // t ∉ S}, μ (r t)) := fun p r => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin (m + 1) => t ∈ S)]
    congr 1
    · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro t _; dsimp [fEquiv, Equiv.piEquivPiSubtypeProd]; rw [dif_pos t.2]
    · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
      · intro t _; dsimp [fEquiv, Equiv.piEquivPiSubtypeProd]; rw [dif_neg t.2]
  have hpair_bad : ∀ (u v : Fin (m + 1)) (huv : u ≠ v) (x y : Fin m → Fin q),
      (u.val < v.val → ((x, y) ∉ R_id m q u v ↔ x (edgeLayer u v huv) = y (edgeLayer v u huv.symm))) ∧
      (v.val < u.val → ((y, x) ∉ R_id m q v u ↔ x (edgeLayer u v huv) = y (edgeLayer v u huv.symm))) := by
    intro u v huv x y; constructor
    · intro hlt; rw [R_id, mem_rowGaugePairRelations_iff _ u v hlt x y]
      simp [edgeLayer_of_lt hlt, edgeLayer_of_gt hlt, eq_comm]
    · intro hgt; rw [R_id, mem_rowGaugePairRelations_iff _ v u hgt y x]
      simp [edgeLayer_of_gt hgt, edgeLayer_of_lt hgt]
  have hcond : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      GraphEvent (R_id m q) H C ↔
        C v0 (edgeLayer v0 v1 h01) = C v1 (edgeLayer v1 v0 h01.symm) ∧
        C v1 (edgeLayer v1 v2 h12) = C v2 (edgeLayer v2 v1 h12.symm) ∧
        C v2 (edgeLayer v2 v3 h23) = C v3 (edgeLayer v3 v2 h23.symm) ∧
        C v3 (edgeLayer v3 v0 h03.symm) = C v0 (edgeLayer v0 v3 h03) := by
    intro C; unfold GraphEvent
    have hp_iff : ∀ (u v : Fin (m + 1)) (huv : u ≠ v),
        (∀ x y : Fin (m + 1), x.val < y.val → (x = u ∧ y = v ∨ x = v ∧ y = u) →
          (C x, C y) ∉ R_id m q x y)
        ↔ C u (edgeLayer u v huv) = C v (edgeLayer v u huv.symm) := fun u v huv => by
      constructor
      · intro h
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact (hpair_bad u v huv (C u) (C v)).1 hlt |>.mp (h u v hlt (Or.inl ⟨rfl, rfl⟩))
        · exact (hpair_bad u v huv (C u) (C v)).2 hgt |>.mp (h v u hgt (Or.inr ⟨rfl, rfl⟩))
      · intro heq x y hxy hcase
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hpair_bad x y huv (C x) (C y)).1 hxy |>.mpr heq
        · exact (hpair_bad y x huv (C y) (C x)).2 hxy |>.mpr heq
    constructor
    · intro h
      refine ⟨(hp_iff _ _ h01).mp fun x y hxy hc => h x y hxy ((hadj x y).mpr (hc.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))),
              (hp_iff _ _ h12).mp fun x y hxy hc => h x y hxy ((hadj x y).mpr (hc.elim (fun h1 => Or.inr (Or.inr (Or.inl h1))) (fun h2 => Or.inr (Or.inr (Or.inr (Or.inl h2)))))),
              (hp_iff _ _ h23).mp fun x y hxy hc => h x y hxy ((hadj x y).mpr (hc.elim (fun h1 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))) (fun h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))))),
              (hp_iff _ _ h03.symm).mp fun x y hxy hc => h x y hxy ((hadj x y).mpr (hc.elim (fun h1 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))) (fun h2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))))))⟩
    · rintro ⟨h1, h2, h3, h4⟩ x y hxy he'
      rw [hadj] at he'
      rcases he' with hc | hc | hc | hc | hc | hc | hc | hc
      · exact (hp_iff _ _ h01).mpr h1 _ _ hxy (Or.inl hc)
      · exact (hp_iff _ _ h01).mpr h1 _ _ hxy (Or.inr hc)
      · exact (hp_iff _ _ h12).mpr h2 _ _ hxy (Or.inl hc)
      · exact (hp_iff _ _ h12).mpr h2 _ _ hxy (Or.inr hc)
      · exact (hp_iff _ _ h23).mpr h3 _ _ hxy (Or.inl hc)
      · exact (hp_iff _ _ h23).mpr h3 _ _ hxy (Or.inr hc)
      · exact (hp_iff _ _ h03.symm).mpr h4 _ _ hxy (Or.inl hc)
      · exact (hp_iff _ _ h03.symm).mpr h4 _ _ hxy (Or.inr hc)
  let qEquiv : ({t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q))
      ≃ (Fin m → Fin q) × (Fin m → Fin q) × (Fin m → Fin q) × (Fin m → Fin q) :=
    { toFun := fun p => (p ⟨v0, by simp [S]⟩, p ⟨v1, by simp [S]⟩, p ⟨v2, by simp [S]⟩, p ⟨v3, by simp [S]⟩)
      invFun := fun ⟨x0, x1, x2, x3⟩ t =>
        if t.1 = v0 then x0 else if t.1 = v1 then x1 else if t.1 = v2 then x2 else x3
      left_inv := fun p => funext fun ⟨t, ht⟩ => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      right_inv := fun ⟨x0, x1, x2, x3⟩ => by simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] }
  have hprod4 : ∀ x0 x1 x2 x3 : Fin m → Fin q,
      ∏ t : {t : Fin (m + 1) // t ∈ S}, μ (qEquiv.symm (x0, x1, x2, x3) t)
        = μ x0 * μ x1 * μ x2 * μ x3 := fun x0 x1 x2 x3 => by
    let S4 : Finset {t : Fin (m + 1) // t ∈ S} :=
      {⟨v0, by simp [S]⟩, ⟨v1, by simp [S]⟩, ⟨v2, by simp [S]⟩, ⟨v3, by simp [S]⟩}
    have hS4 : S4 = Finset.univ := by
      ext ⟨t, ht⟩; simp only [S4, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp
    have h1 : (⟨v0, by simp [S]⟩ : {t // t ∈ S}) ∉ ({⟨v1, by simp [S]⟩, ⟨v2, by simp [S]⟩, ⟨v3, by simp [S]⟩} : Finset _) := by
      simp [h01, h02, h03]
    have h2 : (⟨v1, by simp [S]⟩ : {t // t ∈ S}) ∉ ({⟨v2, by simp [S]⟩, ⟨v3, by simp [S]⟩} : Finset _) := by
      simp [h12, h13]
    have h3 : (⟨v2, by simp [S]⟩ : {t // t ∈ S}) ∉ ({⟨v3, by simp [S]⟩} : Finset _) := by
      simp [h23]
    rw [← hS4, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3, Finset.prod_singleton]
    simp [qEquiv, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]; ring
  unfold pGraph eventProb wordWeight
  have hrew_sum :
      (∑ C : Fin (m + 1) → (Fin m → Fin q),
        if GraphEvent (R_id m q) H C then ∏ t : Fin (m + 1), μ (C t) else 0)
      = ∑ C : Fin (m + 1) → (Fin m → Fin q),
          if C v0 (edgeLayer v0 v1 h01) = C v1 (edgeLayer v1 v0 h01.symm) ∧
             C v1 (edgeLayer v1 v2 h12) = C v2 (edgeLayer v2 v1 h12.symm) ∧
             C v2 (edgeLayer v2 v3 h23) = C v3 (edgeLayer v3 v2 h23.symm) ∧
             C v3 (edgeLayer v3 v0 h03.symm) = C v0 (edgeLayer v0 v3 h03)
          then ∏ t : Fin (m + 1), μ (C t) else 0 :=
    Finset.sum_congr rfl fun C _ => by
      by_cases h : GraphEvent (R_id m q) H C
      · rw [if_pos h, if_pos ((hcond C).mp h)]
      · rw [if_neg h, if_neg (mt (hcond C).mpr h)]
  rw [hrew_sum]
  rw [← Fintype.sum_equiv fEquiv.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  have hfactor :
      (∑ p : {t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q),
        ∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q),
          if fEquiv.symm (p, r) v0 (edgeLayer v0 v1 h01) = fEquiv.symm (p, r) v1 (edgeLayer v1 v0 h01.symm) ∧
             fEquiv.symm (p, r) v1 (edgeLayer v1 v2 h12) = fEquiv.symm (p, r) v2 (edgeLayer v2 v1 h12.symm) ∧
             fEquiv.symm (p, r) v2 (edgeLayer v2 v3 h23) = fEquiv.symm (p, r) v3 (edgeLayer v3 v2 h23.symm) ∧
             fEquiv.symm (p, r) v3 (edgeLayer v3 v0 h03.symm) = fEquiv.symm (p, r) v0 (edgeLayer v0 v3 h03)
          then ∏ t : Fin (m + 1), μ (fEquiv.symm (p, r) t) else 0)
      = (∑ p : {t : Fin (m + 1) // t ∈ S} → (Fin m → Fin q),
          if p ⟨v0, by simp [S]⟩ (edgeLayer v0 v1 h01) = p ⟨v1, by simp [S]⟩ (edgeLayer v1 v0 h01.symm) ∧
             p ⟨v1, by simp [S]⟩ (edgeLayer v1 v2 h12) = p ⟨v2, by simp [S]⟩ (edgeLayer v2 v1 h12.symm) ∧
             p ⟨v2, by simp [S]⟩ (edgeLayer v2 v3 h23) = p ⟨v3, by simp [S]⟩ (edgeLayer v3 v2 h23.symm) ∧
             p ⟨v3, by simp [S]⟩ (edgeLayer v3 v0 h03.symm) = p ⟨v0, by simp [S]⟩ (edgeLayer v0 v3 h03)
          then ∏ t : {t : Fin (m + 1) // t ∈ S}, μ (p t) else 0)
        * (∑ r : {t : Fin (m + 1) // t ∉ S} → (Fin m → Fin q), ∏ t, μ (r t)) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    have h_eq : ∀ u (hu : u ∈ S), fEquiv.symm (p, r) u = p ⟨u, hu⟩ := fun u hu => by
      dsimp [fEquiv, Equiv.piEquivPiSubtypeProd]; rw [dif_pos hu]
    rw [h_eq v0 (by simp [S]), h_eq v1 (by simp [S]), h_eq v2 (by simp [S]), h_eq v3 (by simp [S]), hsplit]
    split_ifs <;> ring
  rw [hfactor, htail, mul_one, ← Fintype.sum_equiv qEquiv.symm _ _ fun _ => rfl]
  simp_rw [Fintype.sum_prod_type]
  have hstep : ∀ x0 x1 x2 x3 : Fin m → Fin q,
      (if x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
          x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm) ∧
          x2 (edgeLayer v2 v3 h23) = x3 (edgeLayer v3 v2 h23.symm) ∧
          x3 (edgeLayer v3 v0 h03.symm) = x0 (edgeLayer v0 v3 h03)
       then μ x0 * μ x1 * μ x2 * μ x3 else 0)
      = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
          (if x0 (edgeLayer v0 v3 h03) = a ∧ x0 (edgeLayer v0 v1 h01) = b then μ x0 else 0) *
          (if x1 (edgeLayer v1 v0 h01.symm) = b ∧ x1 (edgeLayer v1 v2 h12) = c then μ x1 else 0) *
          (if x2 (edgeLayer v2 v1 h12.symm) = c ∧ x2 (edgeLayer v2 v3 h23) = d then μ x2 else 0) *
          (if x3 (edgeLayer v3 v2 h23.symm) = d ∧ x3 (edgeLayer v3 v0 h03.symm) = a then μ x3 else 0) := by
    intro x0 x1 x2 x3
    rw [Finset.sum_eq_single (x0 (edgeLayer v0 v3 h03))]
    · rw [Finset.sum_eq_single (x0 (edgeLayer v0 v1 h01))]
      · rw [Finset.sum_eq_single (x1 (edgeLayer v1 v2 h12))]
        · rw [Finset.sum_eq_single (x2 (edgeLayer v2 v3 h23))]
          · by_cases h : x0 (edgeLayer v0 v1 h01) = x1 (edgeLayer v1 v0 h01.symm) ∧
                x1 (edgeLayer v1 v2 h12) = x2 (edgeLayer v2 v1 h12.symm) ∧
                x2 (edgeLayer v2 v3 h23) = x3 (edgeLayer v3 v2 h23.symm) ∧
                x3 (edgeLayer v3 v0 h03.symm) = x0 (edgeLayer v0 v3 h03)
            · simp only [if_pos h, h.1, h.2.1, h.2.2.1, h.2.2.2, ↓reduceIte, and_self]
            · simp only [ite_eq_right h]
              split_ifs with h1 h2 h3 h4
              · exact absurd ⟨h2.1.symm, h3.1.symm, h4.1.symm, h4.2⟩ h
              all_goals ring
          · intro d _ hd; split_ifs with h1 h2 h3 h4
            · exact absurd h3.2.symm hd
            all_goals ring
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c _ hc; apply Finset.sum_eq_zero; intro d _
          split_ifs with h1 h2 h3 h4
          · exact absurd h2.2.symm hc
          all_goals ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _
        apply Finset.sum_eq_zero; intro d _
        split_ifs with h1 h2 h3 h4
        · exact absurd h1.2.symm hb
        all_goals ring
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro d _
      split_ifs with h1 h2 h3 h4
      · exact absurd h1.1.symm ha
      all_goals ring
    · intro h; exact absurd (Finset.mem_univ _) h
  calc (∑ x0, ∑ x1, ∑ x2, ∑ x3,
          if qEquiv.symm (x0, x1, x2, x3) ⟨v0, _⟩ (edgeLayer v0 v1 h01) = qEquiv.symm (x0, x1, x2, x3) ⟨v1, _⟩ (edgeLayer v1 v0 h01.symm) ∧
             qEquiv.symm (x0, x1, x2, x3) ⟨v1, _⟩ (edgeLayer v1 v2 h12) = qEquiv.symm (x0, x1, x2, x3) ⟨v2, _⟩ (edgeLayer v2 v1 h12.symm) ∧
             qEquiv.symm (x0, x1, x2, x3) ⟨v2, _⟩ (edgeLayer v2 v3 h23) = qEquiv.symm (x0, x1, x2, x3) ⟨v3, _⟩ (edgeLayer v3 v2 h23.symm) ∧
             qEquiv.symm (x0, x1, x2, x3) ⟨v3, _⟩ (edgeLayer v3 v0 h03.symm) = qEquiv.symm (x0, x1, x2, x3) ⟨v0, _⟩ (edgeLayer v0 v3 h03)
          then ∏ t, μ (qEquiv.symm (x0, x1, x2, x3) t) else 0)
      = ∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
          (if x0 (edgeLayer v0 v3 h03) = a ∧ x0 (edgeLayer v0 v1 h01) = b then μ x0 else 0) *
          (if x1 (edgeLayer v1 v0 h01.symm) = b ∧ x1 (edgeLayer v1 v2 h12) = c then μ x1 else 0) *
          (if x2 (edgeLayer v2 v1 h12.symm) = c ∧ x2 (edgeLayer v2 v3 h23) = d then μ x2 else 0) *
          (if x3 (edgeLayer v3 v2 h23.symm) = d ∧ x3 (edgeLayer v3 v0 h03.symm) = a then μ x3 else 0) := by
        apply Finset.sum_congr rfl; intro x0 _
        apply Finset.sum_congr rfl; intro x1 _
        apply Finset.sum_congr rfl; intro x2 _
        apply Finset.sum_congr rfl; intro x3 _
        rw [hprod4]
        simp only [qEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, h01.symm, h02.symm, h03.symm,
          h12.symm, h13.symm, h23.symm]
        exact hstep x0 x1 x2 x3
    _ = trace4 _ _ _ _ := by
        unfold trace4 labelMarginal2
        have hswap_last : ∀ (f : (Fin m → Fin q) → (Fin m → Fin q) → (Fin m → Fin q) → (Fin m → Fin q) → Fin q → Fin q → Fin q → Fin q → ℝ),
            (∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ a, ∑ b, ∑ c, ∑ d, f x0 x1 x2 x3 a b c d)
            = ∑ a, ∑ b, ∑ c, ∑ d, ∑ x0, ∑ x1, ∑ x2, ∑ x3, f x0 x1 x2 x3 a b c d := by
          intro f
          calc _ = ∑ a, ∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ b, ∑ c, ∑ d, f x0 x1 x2 x3 a b c d := by
                conv_lhs => arg 2; ext x0; arg 2; ext x1; arg 2; ext x2; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x0; arg 2; ext x1; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
            _ = ∑ a, ∑ b, ∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ c, ∑ d, f x0 x1 x2 x3 a b c d := by
                apply Finset.sum_congr rfl; intro a _
                conv_lhs => arg 2; ext x0; arg 2; ext x1; arg 2; ext x2; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x0; arg 2; ext x1; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
            _ = ∑ a, ∑ b, ∑ c, ∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ d, f x0 x1 x2 x3 a b c d := by
                apply Finset.sum_congr rfl; intro a _
                apply Finset.sum_congr rfl; intro b _
                conv_lhs => arg 2; ext x0; arg 2; ext x1; arg 2; ext x2; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x0; arg 2; ext x1; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
            _ = _ := by
                apply Finset.sum_congr rfl; intro a _
                apply Finset.sum_congr rfl; intro b _
                apply Finset.sum_congr rfl; intro c _
                conv_lhs => arg 2; ext x0; arg 2; ext x1; arg 2; ext x2; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x0; arg 2; ext x1; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext x0; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
        rw [hswap_last]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c _
        apply Finset.sum_congr rfl; intro d _
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]

private lemma four_cycle_set_cases {α : Type*} (eI : Fin 4 → α)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({s(eI a, eI b), s(eI b, eI c), s(eI c, eI d), s(eI d, eI a)} : Set (Sym2 α))
      = {s(eI 0, eI 1), s(eI 1, eI 2), s(eI 2, eI 3), s(eI 3, eI 0)}
    ∨ ({s(eI a, eI b), s(eI b, eI c), s(eI c, eI d), s(eI d, eI a)} : Set (Sym2 α))
      = {s(eI 0, eI 1), s(eI 1, eI 3), s(eI 3, eI 2), s(eI 2, eI 0)}
    ∨ ({s(eI a, eI b), s(eI b, eI c), s(eI c, eI d), s(eI d, eI a)} : Set (Sym2 α))
      = {s(eI 0, eI 2), s(eI 2, eI 1), s(eI 1, eI 3), s(eI 3, eI 0)} := by
  have hrot0 : ∀ (x y z : Fin 4),
      x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      ({s(eI 0, eI x), s(eI x, eI y), s(eI y, eI z), s(eI z, eI 0)} : Set (Sym2 α))
        = {s(eI 0, eI 1), s(eI 1, eI 2), s(eI 2, eI 3), s(eI 3, eI 0)}
      ∨ ({s(eI 0, eI x), s(eI x, eI y), s(eI y, eI z), s(eI z, eI 0)} : Set (Sym2 α))
        = {s(eI 0, eI 1), s(eI 1, eI 3), s(eI 3, eI 2), s(eI 2, eI 0)}
      ∨ ({s(eI 0, eI x), s(eI x, eI y), s(eI y, eI z), s(eI z, eI 0)} : Set (Sym2 α))
        = {s(eI 0, eI 2), s(eI 2, eI 1), s(eI 1, eI 3), s(eI 3, eI 0)} := by
    intro x y z hx hy hz hxy hxz hyz
    have h123 : ∀ u : Fin 4, u ≠ 0 → u = 1 ∨ u = 2 ∨ u = 3 := by
      intro u hu; fin_cases u
      · exact absurd rfl hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases h123 x hx with rfl | rfl | rfl <;>
    rcases h123 y hy with rfl | rfl | rfl <;>
    rcases h123 z hz with rfl | rfl | rfl
    all_goals try exact absurd rfl hxy
    all_goals try exact absurd rfl hxz
    all_goals try exact absurd rfl hyz
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · right; left; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := eI 2) (b := eI 0), Sym2.eq_swap (a := eI 2) (b := eI 3),
        Sym2.eq_swap (a := eI 3) (b := eI 1), Sym2.eq_swap (a := eI 1) (b := eI 0)]
      constructor <;> (rintro (h | h | h | h) <;> simp [h])
    · right; right; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := eI 3) (b := eI 0), Sym2.eq_swap (a := eI 3) (b := eI 1),
        Sym2.eq_swap (a := eI 1) (b := eI 2), Sym2.eq_swap (a := eI 2) (b := eI 0)]
      constructor <;> (rintro (h | h | h | h) <;> simp [h])
    · left; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_swap (a := eI 3) (b := eI 0), Sym2.eq_swap (a := eI 3) (b := eI 2),
        Sym2.eq_swap (a := eI 2) (b := eI 1), Sym2.eq_swap (a := eI 1) (b := eI 0)]
      constructor <;> (rintro (h | h | h | h) <;> simp [h])
  have hmem0 : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
                    | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
                    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
                    | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
  rcases hmem0 with rfl | rfl | rfl | rfl
  · exact hrot0 b c d hab.symm hac.symm had.symm hbc hbd hcd
  · have heq : ({s(eI a, eI 0), s(eI 0, eI c), s(eI c, eI d), s(eI d, eI a)} : Set _)
        = {s(eI 0, eI c), s(eI c, eI d), s(eI d, eI a), s(eI a, eI 0)} := by
      ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor <;> (rintro (h | h | h | h) <;> simp [h])
    rw [heq]; exact hrot0 c d a hbc.symm hbd.symm hab hcd hac.symm had.symm
  · have heq : ({s(eI a, eI b), s(eI b, eI 0), s(eI 0, eI d), s(eI d, eI a)} : Set _)
        = {s(eI 0, eI d), s(eI d, eI a), s(eI a, eI b), s(eI b, eI 0)} := by
      ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor <;> (rintro (h | h | h | h) <;> simp [h])
    rw [heq]; exact hrot0 d a b hcd.symm hac hbc had.symm hbd.symm hab
  · have heq : ({s(eI a, eI b), s(eI b, eI c), s(eI c, eI 0), s(eI 0, eI a)} : Set _)
        = {s(eI 0, eI a), s(eI a, eI b), s(eI b, eI c), s(eI c, eI 0)} := by
      ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor <;> (rintro (h | h | h | h) <;> simp [h])
    rw [heq]; exact hrot0 a b c had hbd hcd hab hac hbc

set_option maxHeartbeats 800000 in
/-- Sum of `windowL` over all 4-subsets equals `q^4 * omega μ (R_id m q)`. -/
theorem sum_windowL_eq_omega {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) :
    (∑ I ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard 4,
        if hI : I.card = 4 then windowL (windowCouplings μ I hI) else 0)
      = (q : ℝ) ^ 4 * omega μ (R_id m q) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let P4 := (Finset.univ : Finset (Fin (m + 1))).powersetCard 4
  let suppV : SimpleGraph (Fin (m + 1)) → Finset (Fin (m + 1)) := fun H =>
    Finset.univ.filter (fun v => ∃ w, H.Adj v w)
  have hsupp_mem : ∀ H ∈ fourCycles (m + 1), suppV H ∈ P4 := by
    intro H hH
    obtain ⟨emb, hemb_inj, hemb_iff, hemb_surj⟩ := mem_fourCycles.mp hH
    have heq : suppV H = Finset.univ.image emb := by
      ext v; simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨w, hvw⟩; obtain ⟨i, _, rfl, _⟩ := hemb_surj v w hvw; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨emb 1, (hemb_iff 0 1).mpr (Or.inl rfl)⟩
        · exact ⟨emb 2, (hemb_iff 1 2).mpr (Or.inl rfl)⟩
        · exact ⟨emb 3, (hemb_iff 2 3).mpr (Or.inl rfl)⟩
        · exact ⟨emb 0, (hemb_iff 3 0).mpr (Or.inl rfl)⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [heq, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
  have homega_eq : ∀ H ∈ fourCycles (m + 1),
      (q : ℝ) ^ 4 * omegaComponent μ (R_id m q) H = (q : ℝ) - (q : ℝ) ^ 4 * pGraph μ (R_id m q) H := by
    intro H hH
    unfold omegaComponent
    let ES := Finset.univ.filter (fun e : Sym2 (Fin (m + 1)) => e ∈ H.edgeSet)
    have hES_card : ES.card = 4 := by
      obtain ⟨emb, hemb_inj, hemb_iff, hemb_surj⟩ := mem_fourCycles.mp hH
      have hne : ∀ i j : Fin 4, i ≠ j → emb i ≠ emb j := fun i j hij h => hij (hemb_inj h)
      have hES_eq : ES = {s(emb 0, emb 1), s(emb 1, emb 2), s(emb 2, emb 3), s(emb 3, emb 0)} := by
        ext x; induction x using Sym2.ind with
        | mk u v =>
          simp only [ES, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
            Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · intro huv; obtain ⟨i, j, rfl, rfl⟩ := hemb_surj u v huv
            have := (hemb_iff i j).mp huv
            fin_cases i <;> fin_cases j <;> simp_all [cycle4Adj]
          · intro h; rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
              (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact (hemb_iff 0 1).mpr (Or.inl rfl)
            · exact (hemb_iff 1 0).mpr (Or.inr rfl)
            · exact (hemb_iff 1 2).mpr (Or.inl rfl)
            · exact (hemb_iff 2 1).mpr (Or.inr rfl)
            · exact (hemb_iff 2 3).mpr (Or.inl rfl)
            · exact (hemb_iff 3 2).mpr (Or.inr rfl)
            · exact (hemb_iff 3 0).mpr (Or.inl rfl)
            · exact (hemb_iff 0 3).mpr (Or.inr rfl)
      rw [hES_eq]
      have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h03 := hne 0 3 (by decide)
      have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide); have h23 := hne 2 3 (by decide)
      have hn1 : s(emb 0, emb 1) ∉ ({s(emb 1, emb 2), s(emb 2, emb 3), s(emb 3, emb 0)} : Finset _) := by
        simp [Sym2.eq_iff, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      have hn2 : s(emb 1, emb 2) ∉ ({s(emb 2, emb 3), s(emb 3, emb 0)} : Finset _) := by
        simp [Sym2.eq_iff, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      have hn3 : s(emb 2, emb 3) ∉ ({s(emb 3, emb 0)} : Finset _) := by
        simp [Sym2.eq_iff, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
      rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
        Finset.card_insert_of_notMem hn3, Finset.card_singleton]
    have hsum_del : ∑ e ∈ ES, pGraph μ (R_id m q) (H.deleteEdges {e}) = 4 * ((q : ℝ)⁻¹) ^ 3 := by
      rw [Finset.sum_congr rfl fun e he => pGraph_deleteEdge_fourCycle_uniform hq hμ hH (Finset.mem_filter.mp he).2]
      rw [Finset.sum_const, nsmul_eq_mul, hES_card]; norm_num
    rw [hsum_del]; field_simp [hqR]
  -- Helper: build the 4-cycle graph from an ordered 4-tuple of distinct vertices.
  let mkC4 : Finset (Fin (m + 1)) → (Fin 4 → Fin 4) → SimpleGraph (Fin (m + 1)) := fun I σ =>
    if hI : I.card = 4 then
      let eI := I.orderEmbOfFin hI
      SimpleGraph.fromEdgeSet
        ({s(eI (σ 0), eI (σ 1)), s(eI (σ 1), eI (σ 2)),
          s(eI (σ 2), eI (σ 3)), s(eI (σ 3), eI (σ 0))} : Set (Sym2 (Fin (m + 1))))
    else ⊥
  have hmkC4_quad : ∀ I (hI : I.card = 4) (σ : Fin 4 → Fin 4),
      σ 0 ≠ σ 1 → σ 0 ≠ σ 2 → σ 0 ≠ σ 3 → σ 1 ≠ σ 2 → σ 1 ≠ σ 3 → σ 2 ≠ σ 3 →
      quadOriented (windowCouplings μ I hI) (σ 0) (σ 1) (σ 2) (σ 3)
        = (q : ℝ) ^ 4 * pGraph μ (R_id m q) (mkC4 I σ) := by
    intro I hI σ h01 h02 h03 h12 h13 h23
    let eI := I.orderEmbOfFin hI
    have hnd : [eI (σ 0), eI (σ 1), eI (σ 2), eI (σ 3)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_singleton, List.nodup_nil, not_false_eq_true, and_true, not_or,
        eI.injective.eq_iff]
      exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
    have hadj : ∀ x y, (mkC4 I σ).Adj x y ↔
        (x = eI (σ 0) ∧ y = eI (σ 1)) ∨ (x = eI (σ 1) ∧ y = eI (σ 0)) ∨
        (x = eI (σ 1) ∧ y = eI (σ 2)) ∨ (x = eI (σ 2) ∧ y = eI (σ 1)) ∨
        (x = eI (σ 2) ∧ y = eI (σ 3)) ∨ (x = eI (σ 3) ∧ y = eI (σ 2)) ∨
        (x = eI (σ 3) ∧ y = eI (σ 0)) ∨ (x = eI (σ 0) ∧ y = eI (σ 3)) := by
      intro x y
      simp only [mkC4, dif_pos hI, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨(h | h) | (h | h) | (h | h) | (h | h), _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · intro h; refine ⟨?_, ?_⟩
        · rcases h with h | h | h | h | h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact eI.injective.ne (by first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm | exact h03 | exact h03.symm)
    rw [pGraph_fourCycle_R_id hμ.1 hnd hadj]
    unfold quadOriented trace4
    have h1 := marginAt_windowCouplings hμ.1 I hI h03.symm h01.symm h13.symm
    have h2 := marginAt_windowCouplings hμ.1 I hI h01 h12.symm h02
    have h3 := marginAt_windowCouplings hμ.1 I hI h12 h23.symm h13
    have h4 := marginAt_windowCouplings hμ.1 I hI h23 h03 h02.symm
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _
    rw [h1 a b, h2 b c, h3 c d, h4 d a]; ring
  -- Partition `fourCycles (m + 1)` by `suppV H ∈ P4`.
  unfold omega
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := suppV) (t := P4) hsupp_mem]
  apply Finset.sum_congr rfl; intro I hI
  have hcard : I.card = 4 := (Finset.mem_powersetCard.mp hI).2
  rw [dif_pos hcard]
  let σ1 : Fin 4 → Fin 4 := ![0, 1, 2, 3]
  let σ2 : Fin 4 → Fin 4 := ![0, 1, 3, 2]
  let σ3 : Fin 4 → Fin 4 := ![0, 2, 1, 3]
  let eI := I.orderEmbOfFin hcard
  have hfib : (fourCycles (m + 1)).filter (fun H => suppV H = I)
      = {mkC4 I σ1, mkC4 I σ2, mkC4 I σ3} := by
    have hmem_mk : ∀ σ : Fin 4 → Fin 4, Function.Injective σ →
        mkC4 I σ ∈ (fourCycles (m + 1)).filter (fun H => suppV H = I) := by
      intro σ hσ
      have h01 := hσ.ne (by decide : (0 : Fin 4) ≠ 1)
      have h02 := hσ.ne (by decide : (0 : Fin 4) ≠ 2)
      have h03 := hσ.ne (by decide : (0 : Fin 4) ≠ 3)
      have h12 := hσ.ne (by decide : (1 : Fin 4) ≠ 2)
      have h13 := hσ.ne (by decide : (1 : Fin 4) ≠ 3)
      have h23 := hσ.ne (by decide : (2 : Fin 4) ≠ 3)
      have hadj : ∀ x y, (mkC4 I σ).Adj x y ↔
          (x = eI (σ 0) ∧ y = eI (σ 1)) ∨ (x = eI (σ 1) ∧ y = eI (σ 0)) ∨
          (x = eI (σ 1) ∧ y = eI (σ 2)) ∨ (x = eI (σ 2) ∧ y = eI (σ 1)) ∨
          (x = eI (σ 2) ∧ y = eI (σ 3)) ∨ (x = eI (σ 3) ∧ y = eI (σ 2)) ∨
          (x = eI (σ 3) ∧ y = eI (σ 0)) ∨ (x = eI (σ 0) ∧ y = eI (σ 3)) := by
        intro x y; simp only [mkC4, dif_pos hcard, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨(h | h) | (h | h) | (h | h) | (h | h), _⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · intro h; refine ⟨?_, ?_⟩
          · rcases h with h | h | h | h | h | h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl (Or.inl h))
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact eI.injective.ne (by first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm | exact h03 | exact h03.symm)
      refine Finset.mem_filter.mpr ⟨mem_fourCycles.mpr ⟨fun i => eI (σ i), eI.injective.comp hσ,
        fun i j => by rw [hadj]; fin_cases i <;> fin_cases j <;> simp [cycle4Adj, eI.injective.eq_iff, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm],
        fun x y hxy => by rw [hadj] at hxy; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact ⟨0, 1, rfl, rfl⟩
                          · exact ⟨1, 0, rfl, rfl⟩
                          · exact ⟨1, 2, rfl, rfl⟩
                          · exact ⟨2, 1, rfl, rfl⟩
                          · exact ⟨2, 3, rfl, rfl⟩
                          · exact ⟨3, 2, rfl, rfl⟩
                          · exact ⟨3, 0, rfl, rfl⟩
                          · exact ⟨0, 3, rfl, rfl⟩⟩, ?_⟩
      ext v; simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hvw⟩; rw [hadj] at hvw
        rcases hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact Finset.orderEmbOfFin_mem I hcard _
      · intro hv
        let t := (I.orderIsoOfFin hcard).symm ⟨v, hv⟩
        have ht : eI t = v := congrArg Subtype.val ((I.orderIsoOfFin hcard).apply_symm_apply ⟨v, hv⟩)
        obtain ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card σ |>.mpr ⟨hσ, rfl⟩).2 t
        have hvi : v = eI (σ i) := by rw [← ht, hi]
        rw [hvi]
        fin_cases i
        · exact ⟨eI (σ 1), (hadj _ _).mpr (by tauto)⟩
        · exact ⟨eI (σ 2), (hadj _ _).mpr (by tauto)⟩
        · exact ⟨eI (σ 3), (hadj _ _).mpr (by tauto)⟩
        · exact ⟨eI (σ 0), (hadj _ _).mpr (by tauto)⟩
    ext H; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hH
      obtain ⟨hHc, hHs⟩ := Finset.mem_filter.mp hH
      obtain ⟨emb, hemb_inj, hemb_iff, hemb_surj⟩ := mem_fourCycles.mp hHc
      have hmemI : ∀ i : Fin 4, emb i ∈ I := fun i => by
        rw [← hHs]; simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and]
        fin_cases i
        · exact ⟨emb 1, (hemb_iff 0 1).mpr (Or.inl rfl)⟩
        · exact ⟨emb 2, (hemb_iff 1 2).mpr (Or.inl rfl)⟩
        · exact ⟨emb 3, (hemb_iff 2 3).mpr (Or.inl rfl)⟩
        · exact ⟨emb 0, (hemb_iff 3 0).mpr (Or.inl rfl)⟩
      let τ : Fin 4 → Fin 4 := fun i => (I.orderIsoOfFin hcard).symm ⟨emb i, hmemI i⟩
      have hτ_val : ∀ i, eI (τ i) = emb i := fun i =>
        congrArg Subtype.val ((I.orderIsoOfFin hcard).apply_symm_apply ⟨emb i, hmemI i⟩)
      have hτ_inj : Function.Injective τ := fun i j h => hemb_inj (by rw [← hτ_val i, ← hτ_val j, h])
      have hHeq_τ : H = SimpleGraph.fromEdgeSet
          ({s(eI (τ 0), eI (τ 1)), s(eI (τ 1), eI (τ 2)),
            s(eI (τ 2), eI (τ 3)), s(eI (τ 3), eI (τ 0))} : Set (Sym2 (Fin (m + 1)))) := by
        ext x y; simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_iff, hτ_val]
        constructor
        · intro hxy; refine ⟨?_, H.ne_of_adj hxy⟩
          obtain ⟨i, j, rfl, rfl⟩ := hemb_surj x y hxy
          have hc := (hemb_iff i j).mp hxy
          have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
              (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
            have hall : ∀ a b : Fin 4, cycle4Adj a b →
                (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
                (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
              unfold cycle4Adj; decide
            exact hall i j hc
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · rintro ⟨h, _⟩
          rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact (hemb_iff 0 1).mpr (Or.inl rfl)
          · exact (hemb_iff 1 0).mpr (Or.inr rfl)
          · exact (hemb_iff 1 2).mpr (Or.inl rfl)
          · exact (hemb_iff 2 1).mpr (Or.inr rfl)
          · exact (hemb_iff 2 3).mpr (Or.inl rfl)
          · exact (hemb_iff 3 2).mpr (Or.inr rfl)
          · exact (hemb_iff 3 0).mpr (Or.inl rfl)
          · exact (hemb_iff 0 3).mpr (Or.inr rfl)
      have h01 := hτ_inj.ne (by decide : (0 : Fin 4) ≠ 1)
      have h02 := hτ_inj.ne (by decide : (0 : Fin 4) ≠ 2)
      have h03 := hτ_inj.ne (by decide : (0 : Fin 4) ≠ 3)
      have h12 := hτ_inj.ne (by decide : (1 : Fin 4) ≠ 2)
      have h13 := hτ_inj.ne (by decide : (1 : Fin 4) ≠ 3)
      have h23 := hτ_inj.ne (by decide : (2 : Fin 4) ≠ 3)
      rw [hHeq_τ]
      have hmk1 : mkC4 I σ1 = SimpleGraph.fromEdgeSet
          ({s(eI 0, eI 1), s(eI 1, eI 2), s(eI 2, eI 3), s(eI 3, eI 0)} : Set (Sym2 (Fin (m + 1)))) := by
        dsimp only [mkC4]; rw [dif_pos hcard]
        have s0 : σ1 0 = 0 := rfl; have s1 : σ1 1 = 1 := rfl
        have s2 : σ1 2 = 2 := rfl; have s3 : σ1 3 = 3 := rfl
        rw [s0, s1, s2, s3]
      have hmk2 : mkC4 I σ2 = SimpleGraph.fromEdgeSet
          ({s(eI 0, eI 1), s(eI 1, eI 3), s(eI 3, eI 2), s(eI 2, eI 0)} : Set (Sym2 (Fin (m + 1)))) := by
        dsimp only [mkC4]; rw [dif_pos hcard]
        have s0 : σ2 0 = 0 := rfl; have s1 : σ2 1 = 1 := rfl
        have s2 : σ2 2 = 3 := rfl; have s3 : σ2 3 = 2 := rfl
        rw [s0, s1, s2, s3]
      have hmk3 : mkC4 I σ3 = SimpleGraph.fromEdgeSet
          ({s(eI 0, eI 2), s(eI 2, eI 1), s(eI 1, eI 3), s(eI 3, eI 0)} : Set (Sym2 (Fin (m + 1)))) := by
        dsimp only [mkC4]; rw [dif_pos hcard]
        have s0 : σ3 0 = 0 := rfl; have s1 : σ3 1 = 2 := rfl
        have s2 : σ3 2 = 1 := rfl; have s3 : σ3 3 = 3 := rfl
        rw [s0, s1, s2, s3]
      rcases four_cycle_set_cases eI (τ 0) (τ 1) (τ 2) (τ 3) h01 h02 h03 h12 h13 h23 with h | h | h
      · left; rw [hmk1, h]
      · right; left; rw [hmk2, h]
      · right; right; rw [hmk3, h]
    · rintro (rfl | rfl | rfl)
      · exact hmem_mk σ1 (by
          have hσ : Function.Injective (![0, 1, 2, 3] : Fin 4 → Fin 4) := by decide
          exact hσ)
      · exact hmem_mk σ2 (by
          have hσ : Function.Injective (![0, 1, 3, 2] : Fin 4 → Fin 4) := by decide
          exact hσ)
      · exact hmem_mk σ3 (by
          have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
          exact hσ)
  have hadjC : ∀ σ : Fin 4 → Fin 4, ∀ x y, (mkC4 I σ).Adj x y ↔
      (s(x, y) = s(eI (σ 0), eI (σ 1)) ∨ s(x, y) = s(eI (σ 1), eI (σ 2)) ∨
        s(x, y) = s(eI (σ 2), eI (σ 3)) ∨ s(x, y) = s(eI (σ 3), eI (σ 0))) ∧ x ≠ y := by
    intro σ x y
    simp only [mkC4, dif_pos hcard, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact Iff.rfl
  have h12_ne : mkC4 I σ1 ≠ mkC4 I σ2 := fun h => by
    have h0 : (mkC4 I σ1).Adj (eI 1) (eI 2) :=
      (hadjC σ1 _ _).mpr ⟨Or.inr (Or.inl rfl), eI.injective.ne (by decide)⟩
    rw [h] at h0
    have h1 : s(eI 1, eI 2) = s(eI 0, eI 1) ∨ s(eI 1, eI 2) = s(eI 1, eI 3) ∨
        s(eI 1, eI 2) = s(eI 3, eI 2) ∨ s(eI 1, eI 2) = s(eI 2, eI 0) :=
      ((hadjC σ2 _ _).mp h0).1
    exact absurd h1 (by simp [Sym2.eq_iff, eI.injective.eq_iff])
  have h13_ne : mkC4 I σ1 ≠ mkC4 I σ3 := fun h => by
    have h0 : (mkC4 I σ1).Adj (eI 0) (eI 1) :=
      (hadjC σ1 _ _).mpr ⟨Or.inl rfl, eI.injective.ne (by decide)⟩
    rw [h] at h0
    have h1 : s(eI 0, eI 1) = s(eI 0, eI 2) ∨ s(eI 0, eI 1) = s(eI 2, eI 1) ∨
        s(eI 0, eI 1) = s(eI 1, eI 3) ∨ s(eI 0, eI 1) = s(eI 3, eI 0) :=
      ((hadjC σ3 _ _).mp h0).1
    exact absurd h1 (by simp [Sym2.eq_iff, eI.injective.eq_iff])
  have h23_ne : mkC4 I σ2 ≠ mkC4 I σ3 := fun h => by
    have h0 : (mkC4 I σ2).Adj (eI 0) (eI 1) :=
      (hadjC σ2 _ _).mpr ⟨Or.inl rfl, eI.injective.ne (by decide)⟩
    rw [h] at h0
    have h1 : s(eI 0, eI 1) = s(eI 0, eI 2) ∨ s(eI 0, eI 1) = s(eI 2, eI 1) ∨
        s(eI 0, eI 1) = s(eI 1, eI 3) ∨ s(eI 0, eI 1) = s(eI 3, eI 0) :=
      ((hadjC σ3 _ _).mp h0).1
    exact absurd h1 (by simp [Sym2.eq_iff, eI.injective.eq_iff])
  rw [hfib, Finset.sum_insert (by simp [h12_ne, h13_ne]),
      Finset.sum_insert (by simp [h23_ne]), Finset.sum_singleton]
  have hm1 : mkC4 I σ1 ∈ fourCycles (m + 1) := by
    have h : mkC4 I σ1 ∈ (fourCycles (m + 1)).filter (fun H => suppV H = I) := by
      rw [hfib]; simp
    exact (Finset.mem_filter.mp h).1
  have hm2 : mkC4 I σ2 ∈ fourCycles (m + 1) := by
    have h : mkC4 I σ2 ∈ (fourCycles (m + 1)).filter (fun H => suppV H = I) := by
      rw [hfib]; simp
    exact (Finset.mem_filter.mp h).1
  have hm3 : mkC4 I σ3 ∈ fourCycles (m + 1) := by
    have h : mkC4 I σ3 ∈ (fourCycles (m + 1)).filter (fun H => suppV H = I) := by
      rw [hfib]; simp
    exact (Finset.mem_filter.mp h).1
  rw [homega_eq _ hm1, homega_eq _ hm2, homega_eq _ hm3]
  unfold windowL
  have q1 : quadOriented (windowCouplings μ I hcard) 0 1 2 3
      = (q : ℝ) ^ 4 * pGraph μ (R_id m q) (mkC4 I σ1) :=
    hmkC4_quad I hcard σ1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 : quadOriented (windowCouplings μ I hcard) 0 1 3 2
      = (q : ℝ) ^ 4 * pGraph μ (R_id m q) (mkC4 I σ2) :=
    hmkC4_quad I hcard σ2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q3 : quadOriented (windowCouplings μ I hcard) 0 2 1 3
      = (q : ℝ) ^ 4 * pGraph μ (R_id m q) (mkC4 I σ3) :=
    hmkC4_quad I hcard σ3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [q1, q2, q3]
  ring

/-! ### Section 3: Consecutive windows, gluing, and gauge law -/

/-- The consecutive 4-subset `{a, a+1, a+2, a+3} ⊆ Fin (m + 1)`. -/
def consecWindow {m : ℕ} (a : Fin (m - 2)) : Finset (Fin (m + 1)) :=
  {⟨a.val, by omega⟩, ⟨a.val + 1, by omega⟩, ⟨a.val + 2, by omega⟩, ⟨a.val + 3, by omega⟩}

lemma consecWindow_card {m : ℕ} (a : Fin (m - 2)) : (consecWindow a).card = 4 := by
  unfold consecWindow
  have h1 : (⟨a.val, by omega⟩ : Fin (m + 1)) ∉ ({⟨a.val + 1, by omega⟩, ⟨a.val + 2, by omega⟩, ⟨a.val + 3, by omega⟩} : Finset _) := by
    simp [Fin.ext_iff]
  have h2 : (⟨a.val + 1, by omega⟩ : Fin (m + 1)) ∉ ({⟨a.val + 2, by omega⟩, ⟨a.val + 3, by omega⟩} : Finset _) := by
    simp [Fin.ext_iff]
  have h3 : (⟨a.val + 2, by omega⟩ : Fin (m + 1)) ∉ ({⟨a.val + 3, by omega⟩} : Finset _) := by
    simp [Fin.ext_iff]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

lemma consecWindow_orderEmb {m : ℕ} (a : Fin (m - 2)) (v : Fin 4) :
    (consecWindow a).orderEmbOfFin (consecWindow_card a) v = ⟨a.val + v.val, by omega⟩ := by
  have hstrict : StrictMono (fun v : Fin 4 => (⟨a.val + v.val, by omega⟩ : Fin (m + 1))) := by
    intro u v huv; change a.val + u.val < a.val + v.val; change u.val < v.val at huv; omega
  have h := Finset.orderEmbOfFin_unique (consecWindow_card a)
    (fun v => by fin_cases v <;> simp [consecWindow]) hstrict
  exact (congrFun h v).symm

lemma windowCouplings_consecWindow {m q : ℕ} (μ : (Fin m → Fin q) → ℝ) (a : Fin (m - 2)) :
    windowCouplings μ (consecWindow a) (consecWindow_card a)
      = fourTuple
          (fun x y z => (q : ℝ) * labelMarginal3 μ ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
          (fun x y z => (q : ℝ) * labelMarginal3 μ ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
          (fun x y z => (q : ℝ) * labelMarginal3 μ ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
          (fun x y z => (q : ℝ) * labelMarginal3 μ ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z) := by
  funext v x y z
  dsimp [windowCouplings, fourTuple]
  have hlayer : ∀ (v : Fin 4) (k : Fin 3),
      edgeLayer ((consecWindow a).orderEmbOfFin (consecWindow_card a) v)
                ((consecWindow a).orderEmbOfFin (consecWindow_card a) (neighborAt v k))
                ((consecWindow a).orderEmbOfFin (consecWindow_card a) |>.injective.ne
                  (by fin_cases v <;> fin_cases k <;> decide))
        = ⟨a.val + k.val, by omega⟩ := by
    intro v k
    have hv := consecWindow_orderEmb a v
    have hk := consecWindow_orderEmb a (neighborAt v k)
    simp only [edgeLayer, hv, hk]
    fin_cases v <;> fin_cases k <;>
      simp [neighborAt, Fin.ext_iff] <;> omega
  simp_rw [hlayer]
  fin_cases v <;> simp

/-- Permutation matrix `M_π x y = 1_{y = π x}`. -/
noncomputable def permMat {q : ℕ} (π : Equiv.Perm (Fin q)) (x y : Fin q) : ℝ :=
  if y = π x then 1 else 0

lemma margXY_paperMatchingArray {q : ℕ} (p r : Equiv.Perm (Fin q)) :
    margXY (paperMatchingArray p r) = permMat p := by
  funext x y; unfold margXY permMat
  simp_rw [paperMatchingArray_apply]
  by_cases h : y = p x
  · rw [if_pos h, Finset.sum_eq_single (r (p x))]
    · simp [h]
    · intro z _ hz; simp [h, hz]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · rw [if_neg h]; apply Finset.sum_eq_zero; intro z _; simp [h]

lemma margYZ_paperMatchingArray {q : ℕ} (p r : Equiv.Perm (Fin q)) :
    margYZ (paperMatchingArray p r) = permMat r := by
  funext y z; unfold margYZ permMat
  simp_rw [paperMatchingArray_apply]
  rw [Finset.sum_eq_single (p⁻¹ y)]
  · simp [show p (p⁻¹ y) = y from p.apply_symm_apply y]
  · intro x _ hx
    have hne : y ≠ p x := fun heq => hx (by rw [heq]; simp)
    simp [hne]
  · intro hc; exact absurd (Finset.mem_univ _) hc

lemma matrixL1_permMat_ge_two {q : ℕ} {π1 π2 : Equiv.Perm (Fin q)} (hne : π1 ≠ π2) :
    2 ≤ matrixL1 (permMat π1) (permMat π2) := by
  have hex : ∃ x : Fin q, π1 x ≠ π2 x := by
    by_contra h; push Not at h; exact hne (Equiv.ext h)
  obtain ⟨x, hx⟩ := hex
  unfold matrixL1
  have hx_ge : 2 ≤ ∑ y : Fin q, |permMat π1 x y - permMat π2 x y| := by
    have h12 : π1 x ≠ π2 x := hx
    calc (2 : ℝ) = |permMat π1 x (π1 x) - permMat π2 x (π1 x)|
            + |permMat π1 x (π2 x) - permMat π2 x (π2 x)| := by
          simp [permMat, h12, h12.symm]; norm_num
      _ = ∑ y ∈ ({π1 x, π2 x} : Finset (Fin q)), |permMat π1 x y - permMat π2 x y| := by
          rw [Finset.sum_pair h12]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
  exact hx_ge.trans (Finset.single_le_sum (f := fun x' => ∑ y : Fin q, |permMat π1 x' y - permMat π2 x' y|)
    (fun x' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))

lemma l1Dist_paperMatchingArray_ge_two {q : ℕ} {p1 r1 p2 r2 : Equiv.Perm (Fin q)}
    (hne : p1 ≠ p2 ∨ r1 ≠ r2) :
    2 ≤ l1Dist (paperMatchingArray p1 r1) (paperMatchingArray p2 r2) := by
  rcases hne with hp | hr
  · calc (2 : ℝ) ≤ matrixL1 (permMat p1) (permMat p2) := matrixL1_permMat_ge_two hp
      _ = matrixL1 (margXY (paperMatchingArray p1 r1)) (margXY (paperMatchingArray p2 r2)) := by
          rw [margXY_paperMatchingArray, margXY_paperMatchingArray]
      _ ≤ _ := matrixL1_margXY_le_l1Dist _ _
  · calc (2 : ℝ) ≤ matrixL1 (permMat r1) (permMat r2) := matrixL1_permMat_ge_two hr
      _ = matrixL1 (margYZ (paperMatchingArray p1 r1)) (margYZ (paperMatchingArray p2 r2)) := by
          rw [margYZ_paperMatchingArray, margYZ_paperMatchingArray]
      _ ≤ _ := matrixL1_margYZ_le_l1Dist _ _

/-- Gauge-transformed label law `ν(x) = μ(s ↦ P s (x s))`. -/
noncomputable def gaugeLaw {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) : (Fin m → Fin q) → ℝ :=
  fun x => μ (fun s => P s (x s))

lemma gaugeLaw_isLabelLaw {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) : IsLabelLaw (gaugeLaw P μ) := by
  refine ⟨fun x => hμ.1 _, ?_⟩
  let e : (Fin m → Fin q) ≃ (Fin m → Fin q) :=
    { toFun := fun x s => P s (x s)
      invFun := fun y s => (P s)⁻¹ (y s)
      left_inv := fun x => funext fun s => by simp
      right_inv := fun y => funext fun s => by simp }
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hμ.2

lemma labelMarginal_gaugeLaw {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) (s : Fin m) (a : Fin q) :
    labelMarginal (gaugeLaw P μ) s a = labelMarginal μ s (P s a) := by
  let e : (Fin m → Fin q) ≃ (Fin m → Fin q) :=
    { toFun := fun x t => P t (x t)
      invFun := fun y t => (P t)⁻¹ (y t)
      left_inv := fun x => funext fun t => by simp
      right_inv := fun y => funext fun t => by simp }
  unfold labelMarginal gaugeLaw
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hiff : x s = a ↔ e x s = P s a := (P s).injective.eq_iff.symm
  by_cases h : x s = a
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

lemma coordinateMarginalDeviationSq_gaugeLaw {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) (s : Fin m) :
    coordinateMarginalDeviationSq (gaugeLaw P μ) s = coordinateMarginalDeviationSq μ s := by
  unfold coordinateMarginalDeviationSq labelVectorL2DistSq uniformLabelVector
  simp_rw [labelMarginal_gaugeLaw]
  exact Fintype.sum_equiv (P s) _ _ fun _ => rfl

lemma labelMarginal3_gaugeLaw {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) (s t u : Fin m) (a b c : Fin q) :
    labelMarginal3 (gaugeLaw P μ) s t u a b c
      = labelMarginal3 μ s t u (P s a) (P t b) (P u c) := by
  let e : (Fin m → Fin q) ≃ (Fin m → Fin q) :=
    { toFun := fun x i => P i (x i)
      invFun := fun y i => (P i)⁻¹ (y i)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun y => funext fun i => by simp }
  unfold labelMarginal3 gaugeLaw
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hiff : (x s = a ∧ x t = b ∧ x u = c)
      ↔ (e x s = P s a ∧ e x t = P t b ∧ e x u = P u c) := by
    simp only [e, Equiv.coe_fn_mk, (P s).injective.eq_iff, (P t).injective.eq_iff,
      (P u).injective.eq_iff]
  by_cases h : x s = a ∧ x t = b ∧ x u = c
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

lemma labelLawL1_gaugeLaw {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (μ ν : (Fin m → Fin q) → ℝ) :
    labelLawL1 (gaugeLaw P μ) (gaugeLaw P ν) = labelLawL1 μ ν := by
  let e : (Fin m → Fin q) ≃ (Fin m → Fin q) :=
    { toFun := fun x i => P i (x i)
      invFun := fun y i => (P i)⁻¹ (y i)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun y => funext fun i => by simp }
  unfold labelLawL1 gaugeLaw
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma rowGaugeDensity_gaugeLaw {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) :
    rowGaugeDensity P (gaugeLaw P μ) = eventProb μ (GoodWord (R_id m q)) := by
  let e : (Fin (m + 1) → (Fin m → Fin q)) ≃ (Fin (m + 1) → (Fin m → Fin q)) :=
    { toFun := fun C j s => P s (C j s)
      invFun := fun C' j s => (P s)⁻¹ (C' j s)
      left_inv := fun C => funext fun j => funext fun s => by simp
      right_inv := fun C' => funext fun j => funext fun s => by simp }
  unfold rowGaugeDensity eventProb wordWeight gaugeLaw
  refine Fintype.sum_equiv e _ _ fun C => ?_
  have hiff : rowGaugeGood P C ↔ GoodWord (R_id m q) (e C) := by
    unfold rowGaugeGood GoodWord
    constructor
    · intro h i j hij
      rw [R_id, mem_rowGaugePairRelations_iff _ i j hij]
      intro heq
      apply h i j hij
      have h1 : P ⟨i.val, by omega⟩ (C j ⟨i.val, by omega⟩)
          = P ⟨j.val - 1, by omega⟩ (C i ⟨j.val - 1, by omega⟩) := heq
      have h2 := congrArg (fun z => (P ⟨i.val, by omega⟩)⁻¹ z) h1
      simpa [Equiv.Perm.mul_apply] using h2
    · intro h i j hij heq
      have hg := h i j hij
      rw [R_id, mem_rowGaugePairRelations_iff _ i j hij] at hg
      apply hg
      have h1 := congrArg (fun z => P ⟨i.val, by omega⟩ z) heq
      simpa [e, Equiv.Perm.mul_apply] using h1
  by_cases h : rowGaugeGood P C
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Construct the chain `P : Fin m → Equiv.Perm (Fin q)` from glued window permutations. -/
noncomputable def buildChain {m q : ℕ} (hm : 3 ≤ m)
    (pseq : Fin (m - 2) → Equiv.Perm (Fin q)) (rseq : Fin (m - 2) → Equiv.Perm (Fin q)) :
    Fin m → Equiv.Perm (Fin q) := fun s =>
  match h : s.val with
  | 0 => 1
  | 1 => pseq ⟨0, by omega⟩
  | n + 2 =>
    if hn : n < m - 2 then
      rseq ⟨n, hn⟩ * buildChain hm pseq rseq ⟨n + 1, by omega⟩
    else 1
termination_by s => s.val

lemma buildChain_zero {m q : ℕ} (hm : 3 ≤ m)
    (pseq rseq : Fin (m - 2) → Equiv.Perm (Fin q)) (s : Fin m) (hs : s.val = 0) :
    buildChain hm pseq rseq s = 1 := by
  rcases s with ⟨val, hval⟩
  dsimp at hs; subst hs
  rw [buildChain]

lemma buildChain_one {m q : ℕ} (hm : 3 ≤ m)
    (pseq rseq : Fin (m - 2) → Equiv.Perm (Fin q)) :
    buildChain hm pseq rseq ⟨1, by omega⟩ = pseq ⟨0, by omega⟩ := by
  unfold buildChain; rfl

lemma buildChain_succ_succ {m q : ℕ} (hm : 3 ≤ m)
    (pseq rseq : Fin (m - 2) → Equiv.Perm (Fin q)) (a : Fin (m - 2)) :
    buildChain hm pseq rseq ⟨a.val + 2, by omega⟩
      = rseq a * buildChain hm pseq rseq ⟨a.val + 1, by omega⟩ := by
  rw [buildChain]; simp [a.isLt]

/-- **Bridge 3 main theorem**: given a sequence of odd `q_n → ∞` and label laws
`μ_n` with `O(q_n⁻⁴)` marginal variance, `q_n^3 * tau μ̂_n → 0`, and
`q_n^4 * omega μ̂_n ≤ 3 * (m+1 choose 4) + o(1)`, there exist `p_n` and `P_n`
satisfying `GoodMatchingLaw p_n p_n⁻¹`, `StandardTemplateChain p_n P_n`, and
`nonconstantRowMass (gaugeLaw P_n μ_n) = o(q_n⁻¹)`. -/
theorem exists_standardTemplateChain_of_seq {m : ℕ} (hm : 3 ≤ m)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqUnbounded : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (μseq : ∀ n, (Fin m → Fin (qseq n)) → ℝ)
    (hμ : ∀ n, IsLabelLaw (μseq n))
    (C : ℝ) (hC0 : 0 ≤ C)
    (hdev : ∀ n s, coordinateMarginalDeviationSq (μseq n) s ≤ C * ((qseq n : ℝ) ^ 4)⁻¹)
    (htau : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (qseq n : ℝ) ^ 3 * tau (marginalCorrect (μseq n)) (R_id m (qseq n)) < ε)
    (homega : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (qseq n : ℝ) ^ 4 * omega (marginalCorrect (μseq n)) (R_id m (qseq n))
        ≤ 3 * (Nat.choose (m + 1) 4 : ℝ) + ε) :
    ∃ (N0 : ℕ)
      (pseq : ∀ n, Equiv.Perm (Fin (qseq n)))
      (Pseq : ∀ n, Fin m → Equiv.Perm (Fin (qseq n))),
      (∀ n ≥ N0, GoodMatchingLaw (pseq n) (pseq n)⁻¹) ∧
      (∀ n ≥ N0, StandardTemplateChain (pseq n) (Pseq n)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        nonconstantRowMass (gaugeLaw (Pseq n) (μseq n)) ≤ ε * (qseq n : ℝ)⁻¹) := by
  let μhat : ∀ n, (Fin m → Fin (qseq n)) → ℝ := fun n => marginalCorrect (μseq n)
  have hqpos : ∀ n, 0 < qseq n := fun n => by rcases hqodd n with ⟨k, hk⟩; omega
  have hμhat : ∀ n, IsUniformLabelLaw (qseq n) (μhat n) := fun n =>
    marginalCorrect_isUniformLabelLaw (hqpos n) (hμ n)
  let P4 := (Finset.univ : Finset (Fin (m + 1))).powersetCard 4
  have hP4_card : P4.card = Nat.choose (m + 1) 4 := by
    simp [P4, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Step 1: For every consecutive window `a : Fin (m - 2)`, `windowT → 0` and `windowFunctional → 3`.
  have hT_to0 : ∀ a : Fin (m - 2), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple
        (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
        (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
        (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
        (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z))| < ε := by
    intro a ε hε
    have hm2 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
    obtain ⟨N, hN⟩ := htau (ε / ((m - 2 : ℕ) : ℝ)) (div_pos hε hm2)
    refine ⟨N, fun n hn => ?_⟩
    have hwc := windowCouplings_consecWindow (μhat n) a
    rw [← hwc]
    have hnn : 0 ≤ windowT (windowCouplings (μhat n) (consecWindow a) (consecWindow_card a)) :=
      windowT_nonneg (windowCouplings_isCoupling (hqpos n) (hμhat n) _ _)
    rw [abs_of_nonneg hnn]
    have hmem : consecWindow a ∈ P4 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, consecWindow_card a⟩
    calc windowT (windowCouplings (μhat n) (consecWindow a) (consecWindow_card a))
        = (if hI : (consecWindow a).card = 4 then windowT (windowCouplings (μhat n) (consecWindow a) hI) else 0) := by
          rw [dif_pos (consecWindow_card a)]
      _ ≤ ∑ I ∈ P4, if hI : I.card = 4 then windowT (windowCouplings (μhat n) I hI) else 0 :=
          Finset.single_le_sum (f := fun I => if hI : I.card = 4 then windowT (windowCouplings (μhat n) I hI) else 0)
            (fun I _ => by
              split_ifs with hI
              · exact windowT_nonneg (windowCouplings_isCoupling (hqpos n) (hμhat n) I hI)
              · exact le_rfl) hmem
      _ = ((m - 2 : ℕ) : ℝ) * (qseq n : ℝ) ^ 3 * tau (μhat n) (R_id m (qseq n)) :=
          sum_windowT_eq_tau hm (hμhat n).1
      _ < ((m - 2 : ℕ) : ℝ) * (ε / ((m - 2 : ℕ) : ℝ)) := by
          rw [mul_assoc]; exact mul_lt_mul_of_pos_left (hN n hn) hm2
      _ = ε := mul_div_cancel₀ ε hm2.ne'
  have hF_to3 : ∀ a : Fin (m - 2), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple
        (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
        (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
        (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
        (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)) - 3| < ε := by
    intro a ε hε
    have hm2 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
    obtain ⟨N1, hN1⟩ := hqUnbounded 5
    obtain ⟨N2, hN2⟩ := htau (ε / (6 * ((m - 2 : ℕ) : ℝ))) (by positivity)
    obtain ⟨N3, hN3⟩ := homega (ε / 2) (by positivity)
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hq5 : 5 ≤ qseq n := hN1 n (le_trans (le_max_left _ _) hn)
    have ht := hN2 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    have ho := hN3 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    have hwc := windowCouplings_consecWindow (μhat n) a
    rw [← hwc]
    have hge_all : ∀ I ∈ P4, 3 ≤ (if hI : I.card = 4 then windowFunctional (windowCouplings (μhat n) I hI) else 0) :=
      fun I hI => by
        rw [dif_pos (Finset.mem_powersetCard.mp hI).2]
        exact universal_windowFunctional_ge_three (hqodd n) hq5 _ (windowCouplings_isCoupling (hqpos n) (hμhat n) I _)
    have hsum_F : ∑ I ∈ P4, (if hI : I.card = 4 then windowFunctional (windowCouplings (μhat n) I hI) else 0)
        < 3 * (P4.card : ℝ) + ε := by
      have hsplit : ∑ I ∈ P4, (if hI : I.card = 4 then windowFunctional (windowCouplings (μhat n) I hI) else 0)
          = (∑ I ∈ P4, if hI : I.card = 4 then windowL (windowCouplings (μhat n) I hI) else 0)
            + 3 * (∑ I ∈ P4, if hI : I.card = 4 then windowT (windowCouplings (μhat n) I hI) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro I _; split_ifs <;> simp [windowFunctional]
      rw [hsplit, sum_windowL_eq_omega (hqpos n) (hμhat n), sum_windowT_eq_tau hm (hμhat n).1, hP4_card]
      have h3t : 3 * (((m - 2 : ℕ) : ℝ) * (qseq n : ℝ) ^ 3 * tau (μhat n) (R_id m (qseq n))) < ε / 2 := by
        have := mul_lt_mul_of_pos_left ht (by positivity : (0 : ℝ) < 3 * ((m - 2 : ℕ) : ℝ))
        have hcancel : 3 * ((m - 2 : ℕ) : ℝ) * (ε / (6 * ((m - 2 : ℕ) : ℝ))) = ε / 2 := by
          field_simp [hm2.ne']; ring
        linarith
      linarith
    have hmem : consecWindow a ∈ P4 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, consecWindow_card a⟩
    have hge_a : 3 ≤ windowFunctional (windowCouplings (μhat n) (consecWindow a) (consecWindow_card a)) := by
      simpa [dif_pos (consecWindow_card a)] using hge_all (consecWindow a) hmem
    have hle_a : windowFunctional (windowCouplings (μhat n) (consecWindow a) (consecWindow_card a)) - 3 < ε := by
      have hsum_sub : ∑ I ∈ P4, ((if hI : I.card = 4 then windowFunctional (windowCouplings (μhat n) I hI) else 0) - 3) < ε := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
      have hsingle := Finset.single_le_sum (f := fun I => (if hI : I.card = 4 then windowFunctional (windowCouplings (μhat n) I hI) else 0) - 3)
        (fun I hI => sub_nonneg.mpr (hge_all I hI)) hmem
      rw [dif_pos (consecWindow_card a)] at hsingle
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hge_a)]; exact hle_a
  -- Step 2: Apply unconditional window rigidity to every consecutive window `a : Fin (m - 2)`.
  have hrig : ∀ a : Fin (m - 2), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧
        l1Dist (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
          (paperMatchingArray p r) < ε :=
    fun a => windowRigidity_apply_labelMarginal3_unconditional qseq hqodd hqUnbounded m μhat hμhat
      ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ (hF_to3 a) (hT_to0 a)
  -- Pick `N0` so that every window has a matching array within `l1Dist < 1/4`.
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ a : Fin (m - 2),
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧
        l1Dist (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
          (paperMatchingArray p r) < ε := by
    intro ε hε
    choose Nf hNf using fun a : Fin (m - 2) => hrig a ε hε
    refine ⟨Finset.univ.sup Nf, fun n hn a => hNf a n (le_trans (Finset.le_sup (Finset.mem_univ a)) hn)⟩
  obtain ⟨N0, hN0⟩ := hunif (1 / 4) (by norm_num)
  -- Define `pw n a`, `rw n a` for `n ≥ N0` (and `1` for `n < N0`).
  let pw : ∀ n, Fin (m - 2) → Equiv.Perm (Fin (qseq n)) := fun n a =>
    if hn : N0 ≤ n then Classical.choose (hN0 n hn a) else 1
  let rw' : ∀ n, Fin (m - 2) → Equiv.Perm (Fin (qseq n)) := fun n a =>
    if hn : N0 ≤ n then Classical.choose (Classical.choose_spec (hN0 n hn a)) else 1
  have hspec : ∀ n ≥ N0, ∀ a : Fin (m - 2),
      GoodMatchingLaw (pw n a) (rw' n a) ∧
      l1Dist (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
        (paperMatchingArray (pw n a) (rw' n a)) < 1 / 4 := fun n hn a => by
    dsimp [pw, rw']; rw [dif_pos hn, dif_pos hn]
    exact Classical.choose_spec (Classical.choose_spec (hN0 n hn a))
  -- Step 3: Glue overlapping windows: `rw' n a = pw n (a + 1)`!
  have hglue : ∀ n ≥ N0, ∀ a : Fin (m - 2), ∀ ha : a.val + 1 < m - 2,
      rw' n a = pw n ⟨a.val + 1, ha⟩ := by
    intro n hn a ha
    let La : Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ :=
      fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z
    let Lb : Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ :=
      fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ ⟨a.val + 3, by omega⟩ x y z
    have hmatch : margYZ La = margXY Lb := by
      funext y z; unfold margYZ margXY; dsimp [La, Lb]
      rw [← Finset.mul_sum, ← Finset.mul_sum]; congr 1
      have h1 := (hμhat n).1.marginal3_sum_right ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ ⟨a.val, by omega⟩ y z
      have h2 := (hμhat n).1.marginal3_sum_right ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ ⟨a.val + 3, by omega⟩ y z
      calc (∑ x, labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
          = ∑ x, labelMarginal3 (μhat n) ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ ⟨a.val, by omega⟩ y z x :=
            Finset.sum_congr rfl fun x _ =>
              (labelMarginal3_swap12 _ _ _ _ _ _ _).trans (labelMarginal3_swap23 _ _ _ _ _ _ _)
        _ = labelMarginal2 (μhat n) ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ y z := h1
        _ = ∑ x, labelMarginal3 (μhat n) ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ ⟨a.val + 3, by omega⟩ y z x := h2.symm
    have htri : matrixL1 (permMat (rw' n a)) (permMat (pw n ⟨a.val + 1, ha⟩)) < 1 / 2 := by
      have hA := (hspec n hn a).2
      have hB := (hspec n hn ⟨a.val + 1, ha⟩).2
      have htri_pt : ∀ y z,
          |permMat (rw' n a) y z - permMat (pw n ⟨a.val + 1, ha⟩) y z|
            ≤ |permMat (rw' n a) y z - margYZ La y z| + |margXY Lb y z - permMat (pw n ⟨a.val + 1, ha⟩) y z| :=
        fun y z => by rw [← hmatch]; exact abs_sub_le _ _ _
      calc matrixL1 (permMat (rw' n a)) (permMat (pw n ⟨a.val + 1, ha⟩))
          ≤ matrixL1 (permMat (rw' n a)) (margYZ La) + matrixL1 (margXY Lb) (permMat (pw n ⟨a.val + 1, ha⟩)) := by
            unfold matrixL1; rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun y _ => by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun z _ => htri_pt y z
        _ = matrixL1 (margYZ La) (margYZ (paperMatchingArray (pw n a) (rw' n a)))
            + matrixL1 (margXY Lb) (margXY (paperMatchingArray (pw n ⟨a.val + 1, ha⟩) (rw' n ⟨a.val + 1, ha⟩))) := by
            rw [margYZ_paperMatchingArray, margXY_paperMatchingArray]
            congr 1; unfold matrixL1; exact Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun z _ => abs_sub_comm _ _
        _ ≤ l1Dist La (paperMatchingArray (pw n a) (rw' n a))
            + l1Dist Lb (paperMatchingArray (pw n ⟨a.val + 1, ha⟩) (rw' n ⟨a.val + 1, ha⟩)) :=
            add_le_add (matrixL1_margYZ_le_l1Dist _ _) (matrixL1_margXY_le_l1Dist _ _)
        _ < 1 / 4 + 1 / 4 := add_lt_add hA hB
        _ = 1 / 2 := by norm_num
    by_contra hne
    linarith [matrixL1_permMat_ge_two hne]
  -- Define `pseq n := pw n 0` and `Pseq n := buildChain hm (pw n) (rw' n)`.
  let pseq : ∀ n, Equiv.Perm (Fin (qseq n)) := fun n => pw n ⟨0, by omega⟩
  let Pseq : ∀ n, Fin m → Equiv.Perm (Fin (qseq n)) := fun n => buildChain hm (pw n) (rw' n)
  have hpr_mem : ∀ n ≥ N0, ∀ a : Fin (m - 2),
      (pw n a = pseq n ∨ pw n a = (pseq n)⁻¹) ∧ (rw' n a = pseq n ∨ rw' n a = (pseq n)⁻¹) := by
    intro n hn ⟨a, ha⟩
    induction a with
    | zero =>
      obtain ⟨_, _, _, hr0⟩ := (hspec n hn ⟨0, ha⟩).1
      exact ⟨Or.inl rfl, hr0⟩
    | succ a ih =>
      have hp_eq : pw n ⟨a + 1, ha⟩ = rw' n ⟨a, by omega⟩ := (hglue n hn ⟨a, by omega⟩ ha).symm
      have hp_or : pw n ⟨a + 1, ha⟩ = pseq n ∨ pw n ⟨a + 1, ha⟩ = (pseq n)⁻¹ := by
        rw [hp_eq]; exact (ih (by omega)).2
      refine ⟨hp_or, ?_⟩
      obtain ⟨_, _, _, hr1⟩ := (hspec n hn ⟨a + 1, ha⟩).1
      rcases hr1 with hr | hr <;> rw [hr]
      · exact hp_or
      · rcases hp_or with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl (inv_inv _)
  refine ⟨N0, pseq, Pseq, ?_, ?_, ?_⟩
  · -- `GoodMatchingLaw (pseq n) (pseq n)⁻¹`
    intro n hn
    obtain ⟨k, hct, hk, _⟩ := (hspec n hn ⟨0, by omega⟩).1
    exact ⟨k, hct, hk, Or.inr rfl⟩
  · -- `StandardTemplateChain (pseq n) (Pseq n)`
    intro n hn
    refine ⟨fun s hs => buildChain_zero hm _ _ s hs, fun s t hst => ?_⟩
    rcases s with ⟨sv, hsv⟩
    cases sv with
    | zero =>
      have h0v : (⟨0, hsv⟩ : Fin m).val = 0 := rfl
      rw [h0v] at hst
      have ht : t = ⟨1, by omega⟩ := Fin.ext (by change t.val = 1; omega)
      have h0 : Pseq n ⟨0, hsv⟩ = 1 := buildChain_zero hm _ _ ⟨0, hsv⟩ rfl
      rw [h0, ht]; dsimp [Pseq]; rw [buildChain_one]; left; simp [pseq]
    | succ a =>
      have hav : (⟨a + 1, hsv⟩ : Fin m).val = a + 1 := rfl
      rw [hav] at hst
      have ha : a < m - 2 := by have := t.isLt; omega
      have ht_eq : t = ⟨a + 2, by omega⟩ := Fin.ext (by change t.val = a + 2; omega)
      rw [ht_eq]; dsimp [Pseq]; rw [buildChain_succ_succ hm _ _ ⟨a, ha⟩]
      rcases (hpr_mem n hn ⟨a, ha⟩).2 with h | h
      · left; rw [h]
      · right; rw [h]
  · -- `nonconstantRowMass (gaugeLaw (Pseq n) (μseq n)) = o(q_n⁻¹)`
    intro ε hε
    have hm2 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
    have hε' : 0 < min (1 / 4) (ε / (2 * ((m - 2 : ℕ) : ℝ))) := by positivity
    obtain ⟨N1, hN1⟩ := hunif _ hε'
    -- Also pick `N2` so `labelLawL1 (μseq n) (μhat n) ≤ (ε / 2) * q_n⁻¹`.
    have hq_big_val : (2 * (m : ℝ) * Real.sqrt C / ε) ^ 2 + 1 > 0 := by positivity
    obtain ⟨N2, hN2⟩ := hqUnbounded (Nat.ceil ((2 * (m : ℝ) * Real.sqrt C / ε) ^ 2 + 1))
    refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hqR : (0 : ℝ) < (qseq n : ℝ) := by exact_mod_cast hqpos n
    -- Bound 1: `labelLawL1 (gaugeLaw Pseq μseq) (gaugeLaw Pseq μhat) ≤ (ε / 2) * q⁻¹`.
    have hL1 : labelLawL1 (gaugeLaw (Pseq n) (μseq n)) (gaugeLaw (Pseq n) (μhat n))
        ≤ (ε / 2) * (qseq n : ℝ)⁻¹ := by
      rw [labelLawL1_gaugeLaw]
      have hraw := labelLawL1_marginalCorrect_le (hqpos n) (hμ n) hC0 (hdev n)
      have hceil : (2 * (m : ℝ) * Real.sqrt C / ε) ^ 2 ≤ (qseq n : ℝ) := by
        have h1 := Nat.le_ceil ((2 * (m : ℝ) * Real.sqrt C / ε) ^ 2 + 1)
        have h2 : (Nat.ceil ((2 * (m : ℝ) * Real.sqrt C / ε) ^ 2 + 1) : ℝ) ≤ (qseq n : ℝ) := by
          exact_mod_cast hN2 n hn2
        linarith
      have hsqrt_le : 2 * (m : ℝ) * Real.sqrt C / ε ≤ Real.sqrt (qseq n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (m : ℝ) * Real.sqrt C / ε)]
        exact Real.sqrt_le_sqrt hceil
      have hmul : (m : ℝ) * Real.sqrt C * Real.sqrt ((qseq n : ℝ)⁻¹) ≤ ε / 2 := by
        rw [Real.sqrt_inv]
        have hsp : 0 < Real.sqrt (qseq n : ℝ) := Real.sqrt_pos.mpr hqR
        rw [show (m : ℝ) * Real.sqrt C * (Real.sqrt (qseq n : ℝ))⁻¹ = (m : ℝ) * Real.sqrt C / Real.sqrt (qseq n : ℝ) by ring]
        rw [div_le_div_iff₀ hsp (by norm_num : (0 : ℝ) < 2)]
        have := (div_le_iff₀ hε).mp hsqrt_le
        linarith
      calc labelLawL1 (μseq n) (μhat n)
          ≤ (m : ℝ) * Real.sqrt C * (qseq n : ℝ)⁻¹ * Real.sqrt ((qseq n : ℝ)⁻¹) := hraw
        _ = ((m : ℝ) * Real.sqrt C * Real.sqrt ((qseq n : ℝ)⁻¹)) * (qseq n : ℝ)⁻¹ := by ring
        _ ≤ (ε / 2) * (qseq n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hqR.le)
    -- Bound 2: `nonconstantRowMass (gaugeLaw Pseq μhat) ≤ (ε / 2) * q⁻¹`.
    have hNC_hat : nonconstantRowMass (gaugeLaw (Pseq n) (μhat n)) ≤ (ε / 2) * (qseq n : ℝ)⁻¹ := by
      have hbad_a : ∀ a : Fin (m - 2),
          (∑ x : Fin m → Fin (qseq n),
            if x ⟨a.val, by omega⟩ = x ⟨a.val + 1, by omega⟩ ∧
               x ⟨a.val + 1, by omega⟩ = x ⟨a.val + 2, by omega⟩
            then 0 else gaugeLaw (Pseq n) (μhat n) x)
          ≤ (ε / (2 * ((m - 2 : ℕ) : ℝ))) * (qseq n : ℝ)⁻¹ := by
        intro a
        obtain ⟨p', r', _, hclose⟩ := hN1 n hn1 a
        have hsame : p' = pw n a ∧ r' = rw' n a := by
          by_contra hne
          have hne' : p' ≠ pw n a ∨ r' ≠ rw' n a := by
            by_contra hn'; push Not at hn'; exact hne hn'
          have hge2 := l1Dist_paperMatchingArray_ge_two hne'
          have hA := (hspec n hn0 a).2
          have hlt : l1Dist (paperMatchingArray p' r') (paperMatchingArray (pw n a) (rw' n a)) < 1 / 2 := by
            unfold l1Dist at hclose hA ⊢
            calc (∑ x, ∑ y, ∑ z, |paperMatchingArray p' r' x y z - paperMatchingArray (pw n a) (rw' n a) x y z|)
                ≤ ∑ x, ∑ y, ∑ z,
                    (|paperMatchingArray p' r' x y z - (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z|
                     + |(qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z - paperMatchingArray (pw n a) (rw' n a) x y z|) :=
                  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => abs_sub_le _ _ _
              _ = l1Dist (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z) (paperMatchingArray p' r')
                  + l1Dist (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z) (paperMatchingArray (pw n a) (rw' n a)) := by
                  simp_rw [Finset.sum_add_distrib]
                  congr 1; unfold l1Dist; exact Finset.sum_congr rfl fun x _ =>
                    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => abs_sub_comm _ _
              _ < 1 / 4 + 1 / 4 := add_lt_add (lt_of_lt_of_le hclose (min_le_left _ _)) hA
              _ = 1 / 2 := by norm_num
          linarith
        rcases hsame with ⟨rfl, rfl⟩
        have hP1 : Pseq n ⟨a.val + 1, by omega⟩ = pw n a * Pseq n ⟨a.val, by omega⟩ := by
          rcases a with ⟨av, hav⟩
          cases av with
          | zero =>
            dsimp [Pseq]
            rw [buildChain_one hm _ _, buildChain_zero hm _ _ ⟨0, by omega⟩ rfl]; simp
          | succ b =>
            have hb : b < m - 2 := by omega
            have hgl : rw' n ⟨b, hb⟩ = pw n ⟨b + 1, hav⟩ :=
              hglue n hn0 ⟨b, hb⟩ (by omega)
            dsimp [Pseq]
            have := buildChain_succ_succ hm (pw n) (rw' n) ⟨b, hb⟩
            rw [hgl] at this
            simpa using this
        have hP2 : Pseq n ⟨a.val + 2, by omega⟩ = rw' n a * Pseq n ⟨a.val + 1, by omega⟩ :=
          buildChain_succ_succ hm (pw n) (rw' n) a
        have hsum_eq :
            (∑ x : Fin m → Fin (qseq n),
              if x ⟨a.val, by omega⟩ = x ⟨a.val + 1, by omega⟩ ∧
                 x ⟨a.val + 1, by omega⟩ = x ⟨a.val + 2, by omega⟩
              then 0 else gaugeLaw (Pseq n) (μhat n) x)
            = ∑ u : Fin (qseq n), ∑ v : Fin (qseq n), ∑ w : Fin (qseq n),
                if v = pw n a u ∧ w = rw' n a (pw n a u) then 0
                else labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ u v w := by
          have hmarg : ∀ u v w : Fin (qseq n),
              (∑ x : Fin m → Fin (qseq n),
                if x ⟨a.val, by omega⟩ = u ∧ x ⟨a.val + 1, by omega⟩ = v ∧ x ⟨a.val + 2, by omega⟩ = w
                then gaugeLaw (Pseq n) (μhat n) x else 0)
              = labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩
                  (Pseq n ⟨a.val, by omega⟩ u) (Pseq n ⟨a.val + 1, by omega⟩ v) (Pseq n ⟨a.val + 2, by omega⟩ w) :=
            fun u v w => labelMarginal3_gaugeLaw (Pseq n) (μhat n) _ _ _ u v w
          calc _ = ∑ u : Fin (qseq n), ∑ v : Fin (qseq n), ∑ w : Fin (qseq n),
                    if u = v ∧ v = w then 0
                    else labelMarginal3 (gaugeLaw (Pseq n) (μhat n))
                      ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ u v w := by
                unfold labelMarginal3
                have hpt : ∀ x : Fin m → Fin (qseq n),
                    (if x ⟨a.val, by omega⟩ = x ⟨a.val + 1, by omega⟩ ∧
                        x ⟨a.val + 1, by omega⟩ = x ⟨a.val + 2, by omega⟩
                     then (0 : ℝ) else gaugeLaw (Pseq n) (μhat n) x)
                    = ∑ u : Fin (qseq n), ∑ v : Fin (qseq n), ∑ w : Fin (qseq n),
                        if u = v ∧ v = w then 0
                        else if x ⟨a.val, by omega⟩ = u ∧ x ⟨a.val + 1, by omega⟩ = v ∧ x ⟨a.val + 2, by omega⟩ = w
                        then gaugeLaw (Pseq n) (μhat n) x else 0 := fun x => by
                  rw [Finset.sum_eq_single (x ⟨a.val, by omega⟩)]
                  · rw [Finset.sum_eq_single (x ⟨a.val + 1, by omega⟩)]
                    · rw [Finset.sum_eq_single (x ⟨a.val + 2, by omega⟩)]
                      · simp
                      · intro w _ hw; split_ifs with h1 h2
                        · rfl
                        · exact absurd h2.2.2.symm hw
                        · rfl
                      · intro hc; exact absurd (Finset.mem_univ _) hc
                    · intro v _ hv; apply Finset.sum_eq_zero; intro w _
                      split_ifs with h1 h2
                      · rfl
                      · exact absurd h2.2.1.symm hv
                      · rfl
                    · intro hc; exact absurd (Finset.mem_univ _) hc
                  · intro u _ hu; apply Finset.sum_eq_zero; intro v _
                    apply Finset.sum_eq_zero; intro w _
                    split_ifs with h1 h2
                    · rfl
                    · exact absurd h2.1.symm hu
                    · rfl
                  · intro hc; exact absurd (Finset.mem_univ _) hc
                simp_rw [hpt]
                conv_lhs => rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro u _
                conv_lhs => rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro v _
                conv_lhs => rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro w _
                by_cases h : u = v ∧ v = w <;> simp [h]
            _ = _ := by
                refine Fintype.sum_equiv (Pseq n ⟨a.val, by omega⟩) _ _ fun u => ?_
                refine Fintype.sum_equiv (Pseq n ⟨a.val + 1, by omega⟩) _ _ fun v => ?_
                refine Fintype.sum_equiv (Pseq n ⟨a.val + 2, by omega⟩) _ _ fun w => ?_
                rw [labelMarginal3_gaugeLaw]
                have hiff : (u = v ∧ v = w) ↔
                    (Pseq n ⟨a.val + 1, by omega⟩ v = pw n a (Pseq n ⟨a.val, by omega⟩ u) ∧
                     Pseq n ⟨a.val + 2, by omega⟩ w = rw' n a (pw n a (Pseq n ⟨a.val, by omega⟩ u))) := by
                  rw [hP2, hP1]; simp only [Equiv.Perm.mul_apply,
                    (pw n a).injective.eq_iff, (rw' n a).injective.eq_iff,
                    (Pseq n ⟨a.val, by omega⟩).injective.eq_iff]
                  constructor
                  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
                  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h1.trans h2.symm⟩
                by_cases h : u = v ∧ v = w
                · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
        rw [hsum_eq]
        have hle_q : (qseq n : ℝ) * (∑ u, ∑ v, ∑ w,
            if v = pw n a u ∧ w = rw' n a (pw n a u) then 0
            else labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ u v w)
            ≤ l1Dist (fun x y z => (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ x y z)
                (paperMatchingArray (pw n a) (rw' n a)) := by
          unfold l1Dist
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro u _
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro v _
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro w _
          rw [paperMatchingArray_apply]
          by_cases h : v = pw n a u ∧ w = rw' n a (pw n a u)
          · simp [h, abs_nonneg]
          · simp only [ite_eq_right h, sub_zero]
            have hnn : 0 ≤ (qseq n : ℝ) * labelMarginal3 (μhat n) ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨a.val + 2, by omega⟩ u v w :=
              mul_nonneg hqR.le ((hμhat n).1.labelMarginal3_nonneg _ _ _ _ _ _)
            rw [abs_of_nonneg hnn]
        have hlt_e := lt_of_lt_of_le hclose (min_le_right _ _)
        have hle' := le_trans hle_q hlt_e.le
        rw [show (∑ u, ∑ v, ∑ w, _) = (qseq n : ℝ)⁻¹ * ((qseq n : ℝ) * ∑ u, ∑ v, ∑ w, _) by field_simp [hqR.ne']]
        rw [mul_comm _ ((qseq n : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr hqR.le)
      -- Union bound over `a : Fin (m - 2)`.
      have hunion : nonconstantRowMass (gaugeLaw (Pseq n) (μhat n))
          ≤ ∑ a : Fin (m - 2), ∑ x : Fin m → Fin (qseq n),
              if x ⟨a.val, by omega⟩ = x ⟨a.val + 1, by omega⟩ ∧
                 x ⟨a.val + 1, by omega⟩ = x ⟨a.val + 2, by omega⟩
              then 0 else gaugeLaw (Pseq n) (μhat n) x := by
        unfold nonconstantRowMass
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro x _
        by_cases hc : LabelRowIsConstant x
        · rw [ite_eq_left hc]
          exact Finset.sum_nonneg fun a _ => by
            split_ifs <;> [exact le_rfl; exact (gaugeLaw_isLabelLaw _ (hμhat n).1).1 x]
        · rw [ite_eq_right hc]
          have hex : ∃ a : Fin (m - 2), ¬ (x ⟨a.val, by omega⟩ = x ⟨a.val + 1, by omega⟩ ∧
              x ⟨a.val + 1, by omega⟩ = x ⟨a.val + 2, by omega⟩) := by
            by_contra hall; push Not at hall; apply hc
            refine ⟨x ⟨0, by omega⟩, fun ⟨s, hs⟩ => ?_⟩
            induction s with
            | zero => rfl
            | succ s ih =>
              by_cases h1 : s = 0
              · subst h1; exact (hall ⟨0, by omega⟩).1.symm
              · by_cases h2 : s + 1 < m - 1
                · have := (hall ⟨s, by omega⟩).1.symm; exact this.trans (ih (by omega))
                · have h_eq_last : s + 1 = m - 1 := by omega
                  have hs_pos : 1 ≤ s := by omega
                  have := (hall ⟨s - 1, by omega⟩).2.symm
                  have hs1 : (⟨s - 1 + 2, by omega⟩ : Fin m) = ⟨s + 1, hs⟩ := Fin.ext (by dsimp; omega)
                  have hs0 : (⟨s - 1 + 1, by omega⟩ : Fin m) = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hs1, hs0] at this; exact this.trans (ih (by omega))
          obtain ⟨a0, ha0⟩ := hex
          calc gaugeLaw (Pseq n) (μhat n) x
              = (if x ⟨a0.val, by omega⟩ = x ⟨a0.val + 1, by omega⟩ ∧
                    x ⟨a0.val + 1, by omega⟩ = x ⟨a0.val + 2, by omega⟩
                 then 0 else gaugeLaw (Pseq n) (μhat n) x) := (ite_eq_right ha0).symm
            _ ≤ _ := by
                refine Finset.single_le_sum (f := fun a : Fin (m - 2) =>
                  if x ⟨a.val, by omega⟩ = x ⟨a.val + 1, by omega⟩ ∧
                    x ⟨a.val + 1, by omega⟩ = x ⟨a.val + 2, by omega⟩
                  then (0 : ℝ) else gaugeLaw (Pseq n) (μhat n) x) ?_ (Finset.mem_univ a0)
                intro a _
                split_ifs
                · exact le_rfl
                · exact (gaugeLaw_isLabelLaw _ (hμhat n).1).1 x
      calc nonconstantRowMass (gaugeLaw (Pseq n) (μhat n))
          ≤ ∑ _a : Fin (m - 2), (ε / (2 * ((m - 2 : ℕ) : ℝ))) * (qseq n : ℝ)⁻¹ :=
            hunion.trans (Finset.sum_le_sum fun a _ => hbad_a a)
        _ = (ε / 2) * (qseq n : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm2.ne']
    -- Combine Bound 1 + Bound 2.
    have hdiff : nonconstantRowMass (gaugeLaw (Pseq n) (μseq n))
        - nonconstantRowMass (gaugeLaw (Pseq n) (μhat n))
        ≤ labelLawL1 (gaugeLaw (Pseq n) (μseq n)) (gaugeLaw (Pseq n) (μhat n)) := by
      unfold nonconstantRowMass labelLawL1
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro x _
      by_cases hc : LabelRowIsConstant x
      · simp [hc, abs_nonneg]
      · simp [hc, le_abs_self]
    linarith

end UniformTuran
