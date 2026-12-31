import MathPaper.UniformTuran.SmallShared

/-!
# Explicit bound for uniformity `k = 4` (`q ≥ 1300`)

Formalizes Section A.1 of the paper (`lem:forest`, `lem:moments`,
`prop:penalty`) and proves `admissible_palette_density_le_Bk_4`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

section K4Helpers

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

private lemma symBad_iff_edgeBad_4 (R : PairRelations 4 γ) (c : Fin 4 → γ)
    {e : Sym2 (Fin 4)} (he : e ∈ allEdges 4) :
    symBad R c e ↔ edgeBad R c e := by
  rw [mem_allEdges] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      intro hEq; subst hEq; exact he (by simp [Sym2.IsDiag])
    rw [symBad_mk, edgeBad_mk_iff_sym R c huv]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp [huv, hlt, min_eq_left hlt.le, max_eq_right hlt.le, BadEdge]
    · simp [huv, not_lt_of_gt hgt, min_eq_right hgt.le, max_eq_left hgt.le, BadEdge]

private lemma expectColor_mono_supp {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    {f g : γ → ℝ} (hfg : ∀ a : γ, μ a ≠ 0 → f a ≤ g a) :
    expectColor μ f ≤ expectColor μ g := by
  unfold expectColor
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : μ a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (hfg a ha) (hμ a)

/-- Bad-edge probability of a finite edge set `T ⊆ allEdges 4`. -/
noncomputable def pSet4 (μ : γ → ℝ) (R : PairRelations 4 γ) (T : Finset (Sym2 (Fin 4))) : ℝ :=
  eventProb μ (BadAll R T)

lemma pSet4_eq_pGraph (μ : γ → ℝ) (R : PairRelations 4 γ)
    {T : Finset (Sym2 (Fin 4))} (hT : T ⊆ allEdges 4) :
    pSet4 μ R T = pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) :=
  eventProb_BadAll_eq_pGraph hT

lemma pSet4_mono {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ)
    {T1 T2 : Finset (Sym2 (Fin 4))} (hsub : T1 ⊆ T2) :
    pSet4 μ R T2 ≤ pSet4 μ R T1 := by
  unfold pSet4 eventProb
  apply Finset.sum_le_sum
  intro c _
  by_cases h2 : BadAll R T2 c
  · have h1 : BadAll R T1 c := fun e he => h2 e (hsub he)
    rw [if_pos h2, if_pos h1]
  · rw [if_neg h2]
    split_ifs
    · exact wordWeight_nonneg hμ.1 c
    · exact le_rfl

lemma pSet4_nonneg {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ)
    (T : Finset (Sym2 (Fin 4))) : 0 ≤ pSet4 μ R T :=
  eventProb_nonneg hμ.1 _

/-- Explicit star edge-set centered at `v : Fin 4`. -/
def star4 (v : Fin 4) : Finset (Sym2 (Fin 4)) :=
  (Finset.univ.erase v).image (fun w => s(v, w))

/-- Explicit path edge-set for 4 vertices `a, b, c, d : Fin 4`. -/
def path4 (a b c d : Fin 4) : Finset (Sym2 (Fin 4)) :=
  {s(a, b), s(b, c), s(c, d)}

/-- The 4 star edge-sets of `K_4`. -/
def starSet4 : Finset (Finset (Sym2 (Fin 4))) :=
  Finset.univ.image star4

/-- The 4 triangle edge-sets of `K_4`. -/
def triSet4 : Finset (Finset (Sym2 (Fin 4))) :=
  (Finset.univ.powersetCard 3).image (fun S : Finset (Fin 4) => S.offDiag.image Sym2.mk.uncurry)

/-- The 3 four-cycle edge-sets of `K_4`. -/
def cycleSet4 : Finset (Finset (Sym2 (Fin 4))) :=
  { {s(0, 1), s(1, 2), s(2, 3), s(3, 0)},
    {s(0, 1), s(1, 3), s(3, 2), s(2, 0)},
    {s(0, 2), s(2, 1), s(1, 3), s(3, 0)} }

/-- The 12 unoriented spanning paths of `K_4`. -/
def pathSet4 : Finset (Finset (Sym2 (Fin 4))) :=
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).image
    (fun σ => path4 (σ 0) (σ 1) (σ 2) (σ 3))

/-- The 12 four-edge subsets of `K_4` containing a triangle. -/
noncomputable def triExtSet4 : Finset (Finset (Sym2 (Fin 4))) :=
  ((allEdges 4).powersetCard 4) \ cycleSet4

lemma allEdges4_eq :
    allEdges 4 = {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
  ext e
  rw [mem_allEdges]
  induction e using Sym2.ind with
  | _ a b =>
    fin_cases a <;> fin_cases b <;> decide

lemma triSet4_eq :
    triSet4 = { {s(0, 1), s(0, 2), s(1, 2)},
                {s(0, 1), s(0, 3), s(1, 3)},
                {s(0, 2), s(0, 3), s(2, 3)},
                {s(1, 2), s(1, 3), s(2, 3)} } := by
  unfold triSet4
  have hS : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3} } := by
    ext S
    rw [Finset.mem_powersetCard]
    constructor
    · intro ⟨_, hcard⟩
      have hcomp : ((Finset.univ : Finset (Fin 4)) \ S).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), hcard]
        simp
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp
      have hSeq : S = (Finset.univ : Finset (Fin 4)).erase x := by
        ext y
        constructor
        · intro hy
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ y⟩
          intro hEq; subst hEq
          have : y ∈ ({y} : Finset (Fin 4)) := by simp
          rw [← hx, Finset.mem_sdiff] at this
          exact this.2 hy
        · intro hy
          have hne : y ≠ x := (Finset.mem_erase.mp hy).1
          by_contra hnot
          have : y ∈ (Finset.univ : Finset (Fin 4)) \ S :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩
          rw [hx, Finset.mem_singleton] at this
          exact hne this
      rw [hSeq]
      fin_cases x <;> decide
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact ⟨Finset.subset_univ _, by decide⟩
  rw [hS]
  decide

lemma starSet4_eq :
    starSet4 = { {s(0, 1), s(0, 2), s(0, 3)},
                 {s(0, 1), s(1, 2), s(1, 3)},
                 {s(0, 2), s(1, 2), s(2, 3)},
                 {s(0, 3), s(1, 3), s(2, 3)} } := by
  unfold starSet4
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp only [Finset.image_insert, Finset.image_singleton]
  have hs0 : star4 0 = {s(0, 1), s(0, 2), s(0, 3)} := by decide
  have hs1 : star4 1 = {s(0, 1), s(1, 2), s(1, 3)} := by decide
  have hs2 : star4 2 = {s(0, 2), s(1, 2), s(2, 3)} := by decide
  have hs3 : star4 3 = {s(0, 3), s(1, 3), s(2, 3)} := by decide
  rw [hs0, hs1, hs2, hs3]

/-- List of all 12 unoriented spanning paths of `K_4`, grouped by their unique 4-cycle. -/
def path1_4 : Finset (Finset (Sym2 (Fin 4))) :=
  {path4 0 1 2 3, path4 1 2 3 0, path4 2 3 0 1, path4 3 0 1 2}

def path2_4 : Finset (Finset (Sym2 (Fin 4))) :=
  {path4 0 1 3 2, path4 1 3 2 0, path4 3 2 0 1, path4 2 0 1 3}

def path3_4 : Finset (Finset (Sym2 (Fin 4))) :=
  {path4 0 2 1 3, path4 2 1 3 0, path4 1 3 0 2, path4 3 0 2 1}

lemma pathSet4_eq : pathSet4 = path1_4 ∪ path2_4 ∪ path3_4 := by
  ext T
  simp only [pathSet4, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    have hcases : (σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 ∨ σ 0 = 3) := by omega
    have hperm : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        path4 a b c d ∈ path1_4 ∪ path2_4 ∪ path3_4 := by
      intro a b c d hab hac had hbc hbd hcd
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        first | contradiction | decide
    exact hperm (σ 0) (σ 1) (σ 2) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  · intro hT
    have hmk : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d := by
      intro a b c d hab hac had hbc hbd hcd
      let f : Fin 4 → Fin 4 := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d
      have hinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
          first | rfl | exact absurd hij hab | exact absurd hij.symm hab
                | exact absurd hij hac | exact absurd hij.symm hac
                | exact absurd hij had | exact absurd hij.symm had
                | exact absurd hij hbc | exact absurd hij.symm hbc
                | exact absurd hij hbd | exact absurd hij.symm hbd
                | exact absurd hij hcd | exact absurd hij.symm hcd
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩
    simp only [path1_4, path2_4, path3_4, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hT
    rcases hT with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 1 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 2 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := hmk 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨σ, by rw [h0, h1, h2, h3]⟩

lemma card_triExtSet4 : triExtSet4.card = 12 := by
  have h4 : ((allEdges 4).powersetCard 4).card = 15 := by
    rw [Finset.card_powersetCard, card_allEdges]; decide
  have hc : cycleSet4.card = 3 := by decide
  have hsub : cycleSet4 ⊆ (allEdges 4).powersetCard 4 := by
    rw [allEdges4_eq]; decide
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  change triExtSet4.card + cycleSet4.card = ((allEdges 4).powersetCard 4).card at hadd
  omega

/-- `K = ∑_{v} p(star4 v)`. -/
noncomputable def K_k4 (μ : γ → ℝ) (R : PairRelations 4 γ) : ℝ :=
  ∑ v : Fin 4, pSet4 μ R (star4 v)

/-- `P = ∑_{T ∈ pathSet4} p(T)`. -/
noncomputable def P_k4 (μ : γ → ℝ) (R : PairRelations 4 γ) : ℝ :=
  ∑ T ∈ pathSet4, pSet4 μ R T

/-- `C = ∑_{T ∈ cycleSet4} p(T)`. -/
noncomputable def C_k4 (μ : γ → ℝ) (R : PairRelations 4 γ) : ℝ :=
  ∑ T ∈ cycleSet4, pSet4 μ R T

/-- `S = ∑_{e ∈ allEdges 4} p({e})`. -/
noncomputable def S_k4 (μ : γ → ℝ) (R : PairRelations 4 γ) : ℝ :=
  ∑ e ∈ allEdges 4, pSet4 μ R {e}

/-- `I_2 = ∑_{|T| = 2} p(T)`. -/
noncomputable def I2_k4 (μ : γ → ℝ) (R : PairRelations 4 γ) : ℝ :=
  ∑ T ∈ (allEdges 4).powersetCard 2, pSet4 μ R T

lemma powersetCard3_eq_union :
    (allEdges 4).powersetCard 3 = triSet4 ∪ starSet4 ∪ pathSet4 := by
  rw [allEdges4_eq, triSet4_eq, starSet4_eq, pathSet4_eq]
  decide

lemma disj_tri_star4 : Disjoint triSet4 starSet4 := by
  rw [triSet4_eq, starSet4_eq]; decide

lemma disj_tristar_path4 : Disjoint (triSet4 ∪ starSet4) pathSet4 := by
  rw [triSet4_eq, starSet4_eq, pathSet4_eq]; decide

lemma star4_injective : Function.Injective star4 := by decide

lemma sum_starSet4_eq_K (μ : γ → ℝ) (R : PairRelations 4 γ) :
    (∑ T ∈ starSet4, pSet4 μ R T) = K_k4 μ R := by
  unfold starSet4 K_k4
  rw [Finset.sum_image (fun a _ b _ h => star4_injective h)]

lemma sum_triSet4_eq_tau (μ : γ → ℝ) (R : PairRelations 4 γ) :
    (∑ T ∈ triSet4, pSet4 μ R T) = tau μ R := by
  have hEq : triSet4 = (triangles 4).image triangleEdgeSet := by
    ext T; simp [triSet4, triangles, triangleEdgeSet]
  rw [hEq, Finset.sum_image]
  · unfold tau
    apply Finset.sum_congr rfl
    intro S _
    rw [pSet4_eq_pGraph μ R (triangleEdgeSet_subset_allEdges S), fromEdgeSet_triangleEdgeSet]
  · intro S hS T hT hEq'
    exact triangleEdgeSet_injective (by simpa [triangles] using hS)
      (by simpa [triangles] using hT) hEq'

lemma C_k4_le_quarter_P_k4 {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ) :
    C_k4 μ R ≤ (1 / 4) * P_k4 μ R := by
  let c1 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  let c2 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 3), s(3, 2), s(2, 0)}
  let c3 : Finset (Sym2 (Fin 4)) := {s(0, 2), s(2, 1), s(1, 3), s(3, 0)}
  have hc_sum : C_k4 μ R = pSet4 μ R c1 + pSet4 μ R c2 + pSet4 μ R c3 := by
    unfold C_k4 cycleSet4
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hd12 : Disjoint path1_4 path2_4 := by decide
  have hd123 : Disjoint (path1_4 ∪ path2_4) path3_4 := by decide
  have h4c1 : 4 * pSet4 μ R c1 ≤ ∑ T ∈ path1_4, pSet4 μ R T := by
    have hcard : path1_4.card = 4 := by decide
    have hle : ∀ T ∈ path1_4, pSet4 μ R c1 ≤ pSet4 μ R T := fun T hT => by
      apply pSet4_mono hμ R
      simp only [path1_4, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl <;>
        (intro e he; simp only [path4, c1, Finset.mem_insert, Finset.mem_singleton] at he ⊢;
          rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
    calc 4 * pSet4 μ R c1 = ∑ _T ∈ path1_4, pSet4 μ R c1 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
      _ ≤ ∑ T ∈ path1_4, pSet4 μ R T := Finset.sum_le_sum hle
  have h4c2 : 4 * pSet4 μ R c2 ≤ ∑ T ∈ path2_4, pSet4 μ R T := by
    have hcard : path2_4.card = 4 := by decide
    have hle : ∀ T ∈ path2_4, pSet4 μ R c2 ≤ pSet4 μ R T := fun T hT => by
      apply pSet4_mono hμ R
      simp only [path2_4, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl <;>
        (intro e he; simp only [path4, c2, Finset.mem_insert, Finset.mem_singleton] at he ⊢;
          rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
    calc 4 * pSet4 μ R c2 = ∑ _T ∈ path2_4, pSet4 μ R c2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
      _ ≤ ∑ T ∈ path2_4, pSet4 μ R T := Finset.sum_le_sum hle
  have h4c3 : 4 * pSet4 μ R c3 ≤ ∑ T ∈ path3_4, pSet4 μ R T := by
    have hcard : path3_4.card = 4 := by decide
    have hle : ∀ T ∈ path3_4, pSet4 μ R c3 ≤ pSet4 μ R T := fun T hT => by
      apply pSet4_mono hμ R
      simp only [path3_4, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl <;>
        (intro e he; simp only [path4, c3, Finset.mem_insert, Finset.mem_singleton] at he ⊢;
          rcases he with rfl | rfl | rfl <;> simp [Sym2.eq_swap])
    calc 4 * pSet4 μ R c3 = ∑ _T ∈ path3_4, pSet4 μ R c3 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
      _ ≤ ∑ T ∈ path3_4, pSet4 μ R T := Finset.sum_le_sum hle
  have hPsum : P_k4 μ R = (∑ T ∈ path1_4, pSet4 μ R T) + (∑ T ∈ path2_4, pSet4 μ R T)
      + (∑ T ∈ path3_4, pSet4 μ R T) := by
    unfold P_k4
    rw [pathSet4_eq, Finset.sum_union hd123, Finset.sum_union hd12]
  linarith

lemma triExtSet4_contains_triangle_and_rank3 {T : Finset (Sym2 (Fin 4))}
    (hT : T ∈ triExtSet4) :
    ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) ∧
      graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) = 3 := by
  have hT_mem : T ∈ (allEdges 4).powersetCard 4 := (Finset.mem_sdiff.mp hT).1
  have hT_notC : T ∉ cycleSet4 := (Finset.mem_sdiff.mp hT).2
  have hT_sub : T ⊆ allEdges 4 := (Finset.mem_powersetCard.mp hT_mem).1
  have hT_card : T.card = 4 := (Finset.mem_powersetCard.mp hT_mem).2
  -- Complement of T in allEdges 4 has size 2; either disjoint (gives a C_4) or adjacent (gives K_3 + pendant edge)
  have hcomp_card : (allEdges 4 \ T).card = 2 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hT_sub
    have hEcard : (allEdges 4).card = 6 := by rw [card_allEdges]; decide
    omega
  obtain ⟨e1, e2, he12, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
  have he1 : e1 ∈ allEdges 4 := (Finset.mem_sdiff.mp (by rw [hcomp_eq]; simp)).1
  have he2 : e2 ∈ allEdges 4 := (Finset.mem_sdiff.mp (by rw [hcomp_eq]; simp)).1
  have hTeq : T = allEdges 4 \ {e1, e2} := by
    ext e
    have h1 : e ∈ T ↔ e ∈ allEdges 4 ∧ e ∉ allEdges 4 \ T := by
      constructor
      · intro h; exact ⟨hT_sub h, fun hs => (Finset.mem_sdiff.mp hs).2 h⟩
      · intro ⟨h1, h2⟩; by_contra hn; exact h2 (Finset.mem_sdiff.mpr ⟨h1, hn⟩)
    rw [h1, hcomp_eq, Finset.mem_sdiff]
  have hex : ∃ U ∈ triSet4, U ⊆ T := by
    rw [hTeq]
    have hall : ∀ e1 ∈ allEdges 4, ∀ e2 ∈ allEdges 4, e1 ≠ e2 →
        (allEdges 4 \ {e1, e2}) ∈ cycleSet4 ∨ ∃ U ∈ triSet4, U ⊆ allEdges 4 \ {e1, e2} := by
      rw [allEdges4_eq, triSet4_eq]
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (exact absurd rfl hab) | (left; decide)
              | (right; refine ⟨{s(0, 1), s(0, 2), s(1, 2)}, by decide, by decide⟩)
              | (right; refine ⟨{s(0, 1), s(0, 3), s(1, 3)}, by decide, by decide⟩)
              | (right; refine ⟨{s(0, 2), s(0, 3), s(2, 3)}, by decide, by decide⟩)
              | (right; refine ⟨{s(1, 2), s(1, 3), s(2, 3)}, by decide, by decide⟩)
    rcases hall e1 he1 e2 he2 he12 with hC | hU
    · exact absurd (hTeq ▸ hC) hT_notC
    · exact hU
  obtain ⟨U, hU, hUT⟩ := hex
  rw [triSet4, Finset.mem_image] at hU
  obtain ⟨S, hS, rfl⟩ := hU
  have hScard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
  have htri : ContainsTriangle (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) := by
    refine ⟨S, hScard, ?_⟩
    rw [← fromEdgeSet_triangleEdgeSet S]
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
    exact ⟨hUT hab.1, hab.2⟩
  refine ⟨htri, ?_⟩
  have hrank_le : graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) ≤ 3 :=
    graphRank_le_pred_card (by omega : 0 < 4) _
  have hE : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).edgeSet.ncard = 4 := by
    rw [edgeSet_fromEdgeSet_of_subset_allEdges hT_sub, Set.ncard_coe_finset, hT_card]
  have hrank_ge : 3 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) :=
    three_le_graphRank_of_containsTriangle_even_card htri (by rw [hE]; decide)
  omega

/-- **Lemma `lem:forest` (sufficient form for `M ≤ 1/12`)**:
`d ≤ 1 - S + I_2 - K - (3/4) P`. -/
theorem lem_forest_k4 [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations 4 γ) {M : ℝ} (hM0 : 0 ≤ M) (hM12 : M ≤ 1 / 12)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    eventProb μ (GoodWord R) ≤ 1 - S_k4 μ R + I2_k4 μ R - K_k4 μ R - (3 / 4) * P_k4 μ R := by
  rw [inclusion_exclusion]
  let I : ℕ → ℝ := fun j => ∑ T ∈ (allEdges 4).powersetCard j, pSet4 μ R T
  have hsplit : (∑ T ∈ (allEdges 4).powerset, (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T))
      = I 0 - I 1 + I 2 - I 3 + I 4 - I 5 + I 6 := by
    have hmaps : ∀ T ∈ (allEdges 4).powerset, T.card ∈ Finset.range 7 := by
      intro T hT
      rw [Finset.mem_range]
      have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
      rw [allEdges4_eq] at hle
      have : ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 6 := by decide
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ j ∈ Finset.range 7,
        (∑ T ∈ (allEdges 4).powerset.filter (fun T => T.card = j),
          (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T))
        = (-1 : ℝ) ^ j * I j := by
      intro j _
      have hfilt : (allEdges 4).powerset.filter (fun T => T.card = j)
          = (allEdges 4).powersetCard j := by
        ext T; simp [Finset.mem_powersetCard]
      rw [hfilt, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2]; rfl
    rw [Finset.sum_congr rfl hfib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [hsplit]
  have hI0 : I 0 = 1 := by
    dsimp [I]
    have h0 : (allEdges 4).powersetCard 0 = {∅} := by simp
    rw [h0, Finset.sum_singleton]
    unfold pSet4 eventProb BadAll
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
    exact sum_wordWeight_eq_one hμ.2
  have hI1 : I 1 = S_k4 μ R := by
    dsimp [I]; unfold S_k4
    rw [sum_powersetCard_one]
  have hI2 : I 2 = I2_k4 μ R := rfl
  have hI3 : I 3 = tau μ R + K_k4 μ R + P_k4 μ R := by
    dsimp [I]
    rw [powersetCard3_eq_union, Finset.sum_union disj_tristar_path4,
      Finset.sum_union disj_tri_star4, sum_triSet4_eq_tau, sum_starSet4_eq_K]
    rfl
  have hI4 : I 4 ≤ 12 * M * tau μ R + C_k4 μ R := by
    dsimp [I]
    have hsub : cycleSet4 ⊆ (allEdges 4).powersetCard 4 := by
      rw [allEdges4_eq]; decide
    have hpart : (allEdges 4).powersetCard 4 = triExtSet4 ∪ cycleSet4 := by
      unfold triExtSet4
      exact (Finset.sdiff_union_of_subset hsub).symm
    have hdisj : Disjoint triExtSet4 cycleSet4 := Finset.sdiff_disjoint
    rw [hpart, Finset.sum_union hdisj]
    have htri_sum : (∑ T ∈ triExtSet4, pSet4 μ R T) ≤ 12 * M * tau μ R := by
      have hpt : ∀ T ∈ triExtSet4, pSet4 μ R T ≤ M * tau μ R := by
        intro T hT
        have hsubT : T ⊆ allEdges 4 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hT).1).1
        rw [pSet4_eq_pGraph μ R hsubT]
        obtain ⟨htri, hr3⟩ := triExtSet4_contains_triangle_and_rank3 hT
        have hb := odd_reduction_of_containsTriangle hμ hM0 hM htri
        rw [hr3] at hb
        simpa using hb
      calc (∑ T ∈ triExtSet4, pSet4 μ R T)
          ≤ ∑ _T ∈ triExtSet4, (M * tau μ R) := Finset.sum_le_sum hpt
        _ = (triExtSet4.card : ℝ) * (M * tau μ R) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 12 * M * tau μ R := by rw [card_triExtSet4]; push_cast; ring
    unfold C_k4
    linarith only [htri_sum]
  have hI6_le_I5 : I 6 ≤ I 5 := by
    dsimp [I]
    have h6 : (allEdges 4).powersetCard 6 = {allEdges 4} := by
      rw [allEdges4_eq]; decide
    rw [h6, Finset.sum_singleton]
    let T5 : Finset (Sym2 (Fin 4)) := (allEdges 4).erase s(0, 1)
    have hT5_mem : T5 ∈ (allEdges 4).powersetCard 5 := by
      dsimp [T5]; rw [allEdges4_eq]; decide
    have hmono : pSet4 μ R (allEdges 4) ≤ pSet4 μ R T5 :=
      pSet4_mono hμ R (Finset.erase_subset _ _)
    have hle5 : pSet4 μ R T5 ≤ ∑ T ∈ (allEdges 4).powersetCard 5, pSet4 μ R T :=
      Finset.single_le_sum (fun T _ => pSet4_nonneg hμ R T) hT5_mem
    linarith
  have hC := C_k4_le_quarter_P_k4 hμ R
  have htau0 : 0 ≤ tau μ R := tau_nonneg hμ.1 R
  have hdrop : 0 ≤ (1 - 12 * M) * tau μ R := mul_nonneg (by linarith) htau0
  linarith

/-! ### Moment estimates `K_ge_k4` and `P_ge_k4` -/

/-- Exact star probability on `Fin 4`. -/
lemma pSet4_star4_eq {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ) (v : Fin 4) :
    pSet4 μ R (star4 v)
      = expectColor μ (fun a => ∏ w ∈ Finset.univ.erase v, symFcond μ R v w v a) := by
  let ind : Fin 4 → γ → γ → ℝ := fun w a x =>
    if v < w then (if (a, x) ∈ R v w then (0 : ℝ) else 1)
    else (if (x, a) ∈ R w v then (0 : ℝ) else 1)
  have hfact : ∀ c : Fin 4 → γ,
      (if BadAll R (star4 v) c then wordWeight μ c else 0)
        = ∏ t : Fin 4, if t = v then μ (c v) else μ (c t) * ind t (c v) (c t) := by
    intro c
    have hprod : (∏ t : Fin 4, if t = v then μ (c v) else μ (c t) * ind t (c v) (c t))
        = wordWeight μ c * ∏ t ∈ Finset.univ.erase v, ind t (c v) (c t) := by
      unfold wordWeight
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
      rw [← Finset.mul_prod_erase Finset.univ (fun t => μ (c t)) (Finset.mem_univ v)]
      simp only [if_true]
      have hrest : (∏ t ∈ Finset.univ.erase v,
            if t = v then μ (c v) else μ (c t) * ind t (c v) (c t))
          = (∏ t ∈ Finset.univ.erase v, μ (c t)) *
              (∏ t ∈ Finset.univ.erase v, ind t (c v) (c t)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro t ht
        have htv : t ≠ v := (Finset.mem_erase.mp ht).1
        simp [htv]
      rw [hrest]; ring
    rw [hprod]
    have hind_iff : ∀ t ∈ Finset.univ.erase v,
        ind t (c v) (c t) = if symBad R c s(v, t) then (1 : ℝ) else 0 := by
      intro t ht
      have htv : t ≠ v := (Finset.mem_erase.mp ht).1
      rw [symBad_mk]
      rcases lt_or_gt_of_ne htv.symm with hlt | hgt
      · simp [ind, htv.symm, hlt, min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [ind, htv.symm, not_lt_of_gt hgt, min_eq_right hgt.le, max_eq_left hgt.le]
    by_cases hbad : BadAll R (star4 v) c
    · rw [if_pos hbad]
      have hone : (∏ t ∈ Finset.univ.erase v, ind t (c v) (c t)) = 1 := by
        apply Finset.prod_eq_one
        intro t ht
        rw [hind_iff t ht, if_pos (hbad s(v, t) (Finset.mem_image.mpr ⟨t, ht, rfl⟩))]
      rw [hone, mul_one]
    · rw [if_neg hbad]
      have hzero : (∏ t ∈ Finset.univ.erase v, ind t (c v) (c t)) = 0 := by
        unfold BadAll at hbad
        push_neg at hbad
        obtain ⟨e, he, hnb⟩ := hbad
        rw [star4, Finset.mem_image] at he
        obtain ⟨t, ht, rfl⟩ := he
        apply Finset.prod_eq_zero ht
        rw [hind_iff t ht, if_neg hnb]
      rw [hzero, mul_zero]
  unfold pSet4 eventProb expectColor
  have hsplit : (∑ c : Fin 4 → γ, if BadAll R (star4 v) c then wordWeight μ c else 0)
      = ∑ a : γ, ∑ c : Fin 4 → γ, if c v = a then
          (∏ t : Fin 4, if t = v then μ (c v) else μ (c t) * ind t (c v) (c t)) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_ite_eq]
    simp [hfact c]
  rw [hsplit]
  apply Finset.sum_congr rfl; intro a _
  let hfun : Fin 4 → γ → ℝ := fun t x =>
    if t = v then (if x = a then μ a else 0) else μ x * ind t a x
  have hpt : ∀ c : Fin 4 → γ,
      (if c v = a then
        (∏ t : Fin 4, if t = v then μ (c v) else μ (c t) * ind t (c v) (c t)) else 0)
      = ∏ t : Fin 4, hfun t (c t) := by
    intro c
    by_cases hcv : c v = a
    · rw [if_pos hcv]
      apply Finset.prod_congr rfl; intro t _
      dsimp [hfun]; rw [hcv]
      by_cases htv : t = v
      · subst t; simp [hcv]
      · simp [htv]
    · rw [if_neg hcv]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      simp [hfun, hcv]
  simp_rw [hpt]
  have hps : (∑ c : Fin 4 → γ, ∏ t : Fin 4, hfun t (c t))
      = ∏ t : Fin 4, ∑ x : γ, hfun t x := by
    simpa using (Fintype.prod_sum hfun).symm
  rw [hps, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  have hvs : (∑ x : γ, hfun v x) = μ a := by simp [hfun]
  rw [hvs]
  by_cases ha : μ a = 0
  · simp [ha]
  · congr 1
    apply Finset.prod_congr rfl; intro w hw
    have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
    simp only [hfun, if_neg hvw.symm]
    exact edgeBad_condWeight_eq μ hμ R hvw ha

lemma real_cube_lower (h M x y z : ℝ) (hh0 : 0 ≤ h)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    h ^ 3 + h ^ 2 * (x + y + z) - (h + M / 3) * (x ^ 2 + y ^ 2 + z ^ 2)
      ≤ (h + x) * (h + y) * (h + z) := by
  have hpair : -(x ^ 2 + y ^ 2 + z ^ 2) ≤ x * y + x * z + y * z := by
    nlinarith [sq_nonneg (x + y), sq_nonneg (x + z), sq_nonneg (y + z)]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg x) hx
  have h1 : |x * y * z| ≤ M * (y ^ 2 + z ^ 2) / 2 := by
    have h1a : |x| * |y * z| ≤ M * |y * z| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have h1b : |y * z| ≤ (y ^ 2 + z ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|y| - |z|), sq_abs y, sq_abs z]
    have h1c : M * |y * z| ≤ M * ((y ^ 2 + z ^ 2) / 2) := mul_le_mul_of_nonneg_left h1b hM0
    rw [abs_mul, abs_mul, mul_assoc, ← abs_mul y z]
    linarith
  have h2 : |x * y * z| ≤ M * (x ^ 2 + z ^ 2) / 2 := by
    have h2a : |y| * |x * z| ≤ M * |x * z| := mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    have h2b : |x * z| ≤ (x ^ 2 + z ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|x| - |z|), sq_abs x, sq_abs z]
    have h2c : M * |x * z| ≤ M * ((x ^ 2 + z ^ 2) / 2) := mul_le_mul_of_nonneg_left h2b hM0
    have heq : |x * y * z| = |y| * |x * z| := by rw [abs_mul, abs_mul, abs_mul]; ring
    linarith
  have h3 : |x * y * z| ≤ M * (x ^ 2 + y ^ 2) / 2 := by
    have h3a : |z| * |x * y| ≤ M * |x * y| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    have h3b : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    have h3c : M * |x * y| ≤ M * ((x ^ 2 + y ^ 2) / 2) := mul_le_mul_of_nonneg_left h3b hM0
    have heq : |x * y * z| = |z| * |x * y| := by rw [abs_mul, abs_mul]; ring
    linarith
  have hxyz : -(M / 3) * (x ^ 2 + y ^ 2 + z ^ 2) ≤ x * y * z := by
    have habs : |x * y * z| ≤ (M / 3) * (x ^ 2 + y ^ 2 + z ^ 2) := by linarith
    have hlo := (abs_le.mp habs).1
    linarith
  have hmul_pair : -h * (x ^ 2 + y ^ 2 + z ^ 2) ≤ h * (x * y + x * z + y * z) := by
    nlinarith [mul_le_mul_of_nonneg_left hpair hh0]
  have hexp : (h + x) * (h + y) * (h + z)
      = h ^ 3 + h ^ 2 * (x + y + z) + h * (x * y + x * z + y * z) + x * y * z := by ring
  linarith

lemma symFcond_nonneg_4 {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ)
    (u v w : Fin 4) (a : γ) : 0 ≤ symFcond μ R u v w a := by
  have hfn : ∀ (i j : Fin 4), 0 ≤ fcond μ R i j w a := fun i j => by
    unfold fcond condProb
    by_cases ha : μ a = 0
    · simp [ha]
    · rw [if_neg ha]
      exact condWeight_nonneg hμ.1 (BadEdge R i j) w a
  unfold symFcond
  by_cases huv : u < v
  · rw [if_pos huv]; exact hfn u v
  · rw [if_neg huv]; exact hfn v u

lemma symFcond_le_M_4 {μ : γ → ℝ} (R : PairRelations 4 γ) {M : ℝ}
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {u v : Fin 4} (huv : u ≠ v) {a : γ} (ha : μ a ≠ 0) :
    symFcond μ R u v u a ≤ M := by
  unfold symFcond
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [if_pos hlt]; exact hM u v u hlt (Or.inl rfl) a ha
  · rw [if_neg (not_lt_of_gt hgt)]; exact hM v u u hgt (Or.inr rfl) a ha

/-- **Star moment lower bound** `(eq:K)` of Lemma `lem:moments`. -/
theorem K_ge_k4 {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ)
    {h M : ℝ} (hh0 : 0 ≤ h) (hhM : h ≤ M)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    4 * h ^ 3 + 2 * h ^ 2 * totalDelta μ R h - (h + M / 3) * totalVe μ R h ≤ K_k4 μ R := by
  have hv_bound : ∀ v : Fin 4,
      h ^ 3 + h ^ 2 * (∑ w ∈ Finset.univ.erase v, edgeDelta μ R h s(v, w))
        - (h + M / 3) * (∑ w ∈ Finset.univ.erase v,
            expectColor μ (fun a => (symFcond μ R v w v a - h) ^ 2))
      ≤ pSet4 μ R (star4 v) := by
    intro v
    rw [pSet4_star4_eq hμ R v]
    have hcard : (Finset.univ.erase v : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    obtain ⟨w1, w2, w3, h12, h13, h23, herase⟩ := Finset.card_eq_three.mp hcard
    have hw1v : v ≠ w1 := (Finset.mem_erase.mp (by rw [herase]; simp)).1.symm
    have hw2v : v ≠ w2 := (Finset.mem_erase.mp (by rw [herase]; simp)).1.symm
    have hw3v : v ≠ w3 := (Finset.mem_erase.mp (by rw [herase]; simp)).1.symm
    have hpt : ∀ a : γ, μ a ≠ 0 →
        h ^ 3 + h ^ 2 * ((symFcond μ R v w1 v a - h) + (symFcond μ R v w2 v a - h)
            + (symFcond μ R v w3 v a - h))
          - (h + M / 3) * ((symFcond μ R v w1 v a - h) ^ 2 + (symFcond μ R v w2 v a - h) ^ 2
            + (symFcond μ R v w3 v a - h) ^ 2)
        ≤ ∏ w ∈ Finset.univ.erase v, symFcond μ R v w v a := by
      intro a ha
      rw [herase, Finset.prod_insert (by simp [h12, h13]),
        Finset.prod_insert (by simp [h23]), Finset.prod_singleton]
      have hb1 : |symFcond μ R v w1 v a - h| ≤ M := abs_le.mpr
        ⟨by linarith [symFcond_nonneg_4 hμ R v w1 v a], by linarith [symFcond_le_M_4 R hM hw1v ha]⟩
      have hb2 : |symFcond μ R v w2 v a - h| ≤ M := abs_le.mpr
        ⟨by linarith [symFcond_nonneg_4 hμ R v w2 v a], by linarith [symFcond_le_M_4 R hM hw2v ha]⟩
      have hb3 : |symFcond μ R v w3 v a - h| ≤ M := abs_le.mpr
        ⟨by linarith [symFcond_nonneg_4 hμ R v w3 v a], by linarith [symFcond_le_M_4 R hM hw3v ha]⟩
      have hcube := real_cube_lower h M (symFcond μ R v w1 v a - h)
        (symFcond μ R v w2 v a - h) (symFcond μ R v w3 v a - h) hh0 hb1 hb2 hb3
      have hrew : (h + (symFcond μ R v w1 v a - h)) * (h + (symFcond μ R v w2 v a - h))
          * (h + (symFcond μ R v w3 v a - h))
          = symFcond μ R v w1 v a * (symFcond μ R v w2 v a * symFcond μ R v w3 v a) := by ring
      linarith
    have hE := expectColor_mono_supp hμ.1 hpt
    have hLHS_eq : expectColor μ (fun a =>
        h ^ 3 + h ^ 2 * ((symFcond μ R v w1 v a - h) + (symFcond μ R v w2 v a - h)
            + (symFcond μ R v w3 v a - h))
          - (h + M / 3) * ((symFcond μ R v w1 v a - h) ^ 2 + (symFcond μ R v w2 v a - h) ^ 2
            + (symFcond μ R v w3 v a - h) ^ 2))
        = h ^ 3 + h ^ 2 * (∑ w ∈ Finset.univ.erase v, edgeDelta μ R h s(v, w))
          - (h + M / 3) * (∑ w ∈ Finset.univ.erase v,
              expectColor μ (fun a => (symFcond μ R v w v a - h) ^ 2)) := by
      rw [expectColor_sub, expectColor_add, expectColor_const (h ^ 3) hμ.2,
        expectColor_smul, expectColor_smul,
        expectColor_add, expectColor_add, expectColor_add, expectColor_add,
        expectColor_symFcond μ R h hw1v hμ v,
        expectColor_symFcond μ R h hw2v hμ v,
        expectColor_symFcond μ R h hw3v hμ v,
        herase,
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton,
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
      ring
    linarith
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin 4))) => hv_bound v)
  have hDelta_sum : (∑ v : Fin 4, ∑ w ∈ Finset.univ.erase v, edgeDelta μ R h s(v, w))
      = 2 * totalDelta μ R h := by
    unfold totalDelta; rw [allEdges4_eq, Fin.sum_univ_four]
    have h0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have h2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have h3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [h0, h1, h2, h3]
    simp [Finset.sum_insert, Finset.sum_singleton, Sym2.eq_iff]
    have s10 : s((1 : Fin 4), (0 : Fin 4)) = s(0, 1) := Sym2.eq_swap
    have s20 : s((2 : Fin 4), (0 : Fin 4)) = s(0, 2) := Sym2.eq_swap
    have s30 : s((3 : Fin 4), (0 : Fin 4)) = s(0, 3) := Sym2.eq_swap
    have s21 : s((2 : Fin 4), (1 : Fin 4)) = s(1, 2) := Sym2.eq_swap
    have s31 : s((3 : Fin 4), (1 : Fin 4)) = s(1, 3) := Sym2.eq_swap
    have s32 : s((3 : Fin 4), (2 : Fin 4)) = s(2, 3) := Sym2.eq_swap
    rw [s10, s20, s30, s21, s31, s32]; ring
  have hVe_sum : (∑ v : Fin 4, ∑ w ∈ Finset.univ.erase v,
        expectColor μ (fun a => (symFcond μ R v w v a - h) ^ 2))
      = totalVe μ R h := by
    unfold totalVe; rw [allEdges4_eq, Fin.sum_univ_four]
    have h0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have h2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have h3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [h0, h1, h2, h3]
    simp [Finset.sum_insert, Finset.sum_singleton, Sym2.eq_iff]
    rw [edgeVe_eq_sum_symFcond R h (by decide : (0 : Fin 4) ≠ 1),
        edgeVe_eq_sum_symFcond R h (by decide : (0 : Fin 4) ≠ 2),
        edgeVe_eq_sum_symFcond R h (by decide : (0 : Fin 4) ≠ 3),
        edgeVe_eq_sum_symFcond R h (by decide : (1 : Fin 4) ≠ 2),
        edgeVe_eq_sum_symFcond R h (by decide : (1 : Fin 4) ≠ 3),
        edgeVe_eq_sum_symFcond R h (by decide : (2 : Fin 4) ≠ 3)]
    have hc : ∀ u v : Fin 4,
        (fun a => (symFcond μ R u v u a - h) ^ 2) = (fun a => (symFcond μ R v u u a - h) ^ 2) := by
      intro u v; funext a; rw [symFcond_comm]
    rw [hc 1 0, hc 2 0, hc 3 0, hc 2 1, hc 3 1, hc 3 2]; ring
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hDelta_sum, hVe_sum] at hsum
  unfold K_k4
  push_cast at hsum
  linarith

/-- Exact probability of a spanning path `σ 0 - σ 1 - σ 2 - σ 3` on `Fin 4`. -/
lemma pSet4_path4_eq {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ)
    (σ : Equiv.Perm (Fin 4)) :
    let a := σ 0; let b := σ 1; let c := σ 2; let d := σ 3
    let indBC : γ → γ → ℝ := fun x y =>
      if b < c then (if (x, y) ∈ R b c then (0 : ℝ) else 1)
      else (if (y, x) ∈ R c b then (0 : ℝ) else 1)
    pSet4 μ R (path4 a b c d)
      = ∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y *
          symFcond μ R b a b x * symFcond μ R c d c y := by
  intro a b c d indBC
  have hab : a ≠ b := σ.injective.ne (by decide)
  have hbc : b ≠ c := σ.injective.ne (by decide)
  have hcd : c ≠ d := σ.injective.ne (by decide)
  let indAB : γ → γ → ℝ := fun x z =>
    if b < a then (if (x, z) ∈ R b a then (0 : ℝ) else 1)
    else (if (z, x) ∈ R a b then (0 : ℝ) else 1)
  let indCD : γ → γ → ℝ := fun y w =>
    if c < d then (if (y, w) ∈ R c d then (0 : ℝ) else 1)
    else (if (w, y) ∈ R d c then (0 : ℝ) else 1)
  have hfact : ∀ f : Fin 4 → γ,
      (if BadAll R (path4 a b c d) f then wordWeight μ f else 0)
        = μ (f a) * μ (f b) * μ (f c) * μ (f d)
          * indAB (f b) (f a) * indBC (f b) (f c) * indCD (f c) (f d) := by
    intro f
    have hW : wordWeight μ f = μ (f a) * μ (f b) * μ (f c) * μ (f d) := by
      unfold wordWeight
      have hperm : (∏ t : Fin 4, μ (f t)) = ∏ i : Fin 4, μ (f (σ i)) :=
        (Equiv.prod_comp σ (fun t => μ (f t))).symm
      rw [hperm, Fin.prod_univ_four]
    have heAB : (if symBad R f s(a, b) then (1 : ℝ) else 0) = indAB (f b) (f a) := by
      rw [symBad_mk]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · simp [indAB, hab, hlt, not_lt_of_gt hlt, min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [indAB, hab, hgt, min_eq_right hgt.le, max_eq_left hgt.le]
    have heBC : (if symBad R f s(b, c) then (1 : ℝ) else 0) = indBC (f b) (f c) := by
      rw [symBad_mk]
      rcases lt_or_gt_of_ne hbc with hlt | hgt
      · simp [indBC, hbc, hlt, min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [indBC, hbc, not_lt_of_gt hgt, min_eq_right hgt.le, max_eq_left hgt.le]
    have heCD : (if symBad R f s(c, d) then (1 : ℝ) else 0) = indCD (f c) (f d) := by
      rw [symBad_mk]
      rcases lt_or_gt_of_ne hcd with hlt | hgt
      · simp [indCD, hcd, hlt, min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [indCD, hcd, not_lt_of_gt hgt, min_eq_right hgt.le, max_eq_left hgt.le]
    rw [← hW, ← heAB, ← heBC, ← heCD]
    have hiff : BadAll R (path4 a b c d) f ↔
        symBad R f s(a, b) ∧ symBad R f s(b, c) ∧ symBad R f s(c, d) := by
      unfold BadAll path4
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    by_cases h1 : symBad R f s(a, b) <;>
    by_cases h2 : symBad R f s(b, c) <;>
    by_cases h3 : symBad R f s(c, d) <;> simp [hiff, h1, h2, h3]
  unfold pSet4 eventProb
  simp_rw [hfact]
  let e4 : (Fin 4 → γ) ≃ γ × γ × γ × γ :=
    { toFun := fun f => (f a, f b, f c, f d)
      invFun := fun p t =>
        match σ.symm t with
        | 0 => p.1
        | 1 => p.2.1
        | 2 => p.2.2.1
        | 3 => p.2.2.2
      left_inv := fun f => by
        funext t
        have h : σ (σ.symm t) = t := σ.apply_symm_apply t
        dsimp only [a, b, c, d]
        generalize hq : σ.symm t = idx
        rw [hq] at h
        fin_cases idx
        · exact congrArg f h
        · exact congrArg f h
        · exact congrArg f h
        · exact congrArg f h
      right_inv := fun ⟨z, x, y, w⟩ => by
        dsimp only [a, b, c, d]
        simp }
  have hsum_eq : (∑ f : Fin 4 → γ, μ (f a) * μ (f b) * μ (f c) * μ (f d)
        * indAB (f b) (f a) * indBC (f b) (f c) * indCD (f c) (f d))
      = ∑ p : γ × γ × γ × γ, μ p.1 * μ p.2.1 * μ p.2.2.1 * μ p.2.2.2
          * indAB p.2.1 p.1 * indBC p.2.1 p.2.2.1 * indCD p.2.2.1 p.2.2.2 :=
    Fintype.sum_equiv e4 _ _ (fun _ => rfl)
  rw [hsum_eq]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  have hfac : (∑ z : γ, ∑ w : γ,
        μ z * μ x * μ y * μ w * indAB x z * indBC x y * indCD y w)
      = μ x * μ y * indBC x y * (∑ z : γ, μ z * indAB x z) * (∑ w : γ, μ w * indCD y w) := by
    calc (∑ z : γ, ∑ w : γ, μ z * μ x * μ y * μ w * indAB x z * indBC x y * indCD y w)
        = ∑ z : γ, (μ x * μ y * indBC x y * (μ z * indAB x z)) *
            (∑ w : γ, μ w * indCD y w) := by
          apply Finset.sum_congr rfl; intro z _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _; ring
      _ = (∑ z : γ, μ x * μ y * indBC x y * (μ z * indAB x z)) *
            (∑ w : γ, μ w * indCD y w) := by rw [← Finset.sum_mul]
      _ = μ x * μ y * indBC x y * (∑ z : γ, μ z * indAB x z) *
            (∑ w : γ, μ w * indCD y w) := by rw [← Finset.mul_sum]
  rw [hfac]
  by_cases hx : μ x = 0
  · simp [hx]
  · by_cases hy : μ y = 0
    · simp [hy]
    · rw [edgeBad_condWeight_eq μ hμ R hab.symm hx,
        edgeBad_condWeight_eq μ hμ R hcd hy]

/-- Lower bound for a single oriented spanning path `σ : Equiv.Perm (Fin 4)`. -/
lemma pSet4_path4_ge {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ)
    {h M : ℝ} (hh0 : 0 ≤ h)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    (σ : Equiv.Perm (Fin 4)) :
    let a := σ 0; let b := σ 1; let c := σ 2; let d := σ 3
    h ^ 3 + h ^ 2 * (edgeDelta μ R h s(a, b) + edgeDelta μ R h s(b, c) + edgeDelta μ R h s(c, d))
      - (h / 2) * (expectColor μ (fun x => (symFcond μ R b a b x - h) ^ 2)
        + expectColor μ (fun x => (symFcond μ R b c b x - h) ^ 2)
        + expectColor μ (fun y => (symFcond μ R c b c y - h) ^ 2)
        + expectColor μ (fun y => (symFcond μ R c d c y - h) ^ 2))
      - (M / 2) * (expectColor μ (fun x => (symFcond μ R b a b x - h) ^ 2)
        + expectColor μ (fun y => (symFcond μ R c d c y - h) ^ 2))
      ≤ pSet4 μ R (path4 a b c d) := by
  intro a b c d
  have hab : a ≠ b := σ.injective.ne (by decide)
  have hbc : b ≠ c := σ.injective.ne (by decide)
  have hcd : c ≠ d := σ.injective.ne (by decide)
  let indBC : γ → γ → ℝ := fun x y =>
    if b < c then (if (x, y) ∈ R b c then (0 : ℝ) else 1)
    else (if (y, x) ∈ R c b then (0 : ℝ) else 1)
  have hindBC_nonneg : ∀ x y : γ, 0 ≤ indBC x y := by
    intro x y; dsimp [indBC]; split_ifs <;> norm_num
  rw [pSet4_path4_eq hμ R σ]
  set r : γ → ℝ := fun x => symFcond μ R b a b x - h
  set s : γ → ℝ := fun y => symFcond μ R c d c y - h
  have hsplit : (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y *
        symFcond μ R b a b x * symFcond μ R c d c y)
      = h ^ 2 * (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y)
        + h * (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * r x)
        + h * (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * s y)
        + (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * (r x * s y)) := by
    have hpt : ∀ x y : γ,
        μ x * μ y * indBC x y * symFcond μ R b a b x * symFcond μ R c d c y
        = h ^ 2 * (μ x * μ y * indBC x y)
          + h * (μ x * μ y * indBC x y * r x)
          + h * (μ x * μ y * indBC x y * s y)
          + (μ x * μ y * indBC x y * (r x * s y)) := by
      intro x y; dsimp [r, s]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hBC_sum_y : ∀ x : γ, μ x ≠ 0 →
      (∑ y : γ, μ y * indBC x y) = symFcond μ R b c b x :=
    fun x hx => edgeBad_condWeight_eq μ hμ R hbc hx
  have hBC_sum_x : ∀ y : γ, μ y ≠ 0 →
      (∑ x : γ, μ x * indBC x y) = symFcond μ R c b c y := by
    intro y hy
    have heq : (∑ x : γ, μ x * indBC x y)
        = ∑ x : γ, μ x * (if c < b then (if (y, x) ∈ R c b then (0 : ℝ) else 1)
                          else (if (x, y) ∈ R b c then (0 : ℝ) else 1)) := by
      apply Finset.sum_congr rfl; intro x _
      dsimp [indBC]
      rcases lt_or_gt_of_ne hbc with hlt | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [hgt, not_lt_of_gt hgt]
    rw [heq]
    exact edgeBad_condWeight_eq μ hμ R hbc.symm hy
  have hT1 : (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y) = h + edgeDelta μ R h s(b, c) := by
    have h1 : (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y)
        = expectColor μ (fun x => symFcond μ R b c b x) := by
      unfold expectColor
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : μ x = 0
      · simp [hx]
      · calc (∑ y : γ, μ x * μ y * indBC x y)
            = μ x * ∑ y : γ, μ y * indBC x y := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
          _ = μ x * symFcond μ R b c b x := by rw [hBC_sum_y x hx]
    rw [h1]
    have h2 := expectColor_symFcond μ R h hbc hμ b
    rw [expectColor_sub, expectColor_const h hμ.2] at h2
    linarith
  have hT2 : h * edgeDelta μ R h s(a, b)
      - (1 / 2) * (expectColor μ (fun x => (r x) ^ 2)
        + expectColor μ (fun x => (symFcond μ R b c b x - h) ^ 2))
      ≤ ∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * r x := by
    have h1 : (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * r x)
        = expectColor μ (fun x => symFcond μ R b c b x * r x) := by
      unfold expectColor
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : μ x = 0
      · simp [hx]
      · calc (∑ y : γ, μ x * μ y * indBC x y * r x)
            = μ x * ((∑ y : γ, μ y * indBC x y) * r x) := by
              rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
          _ = μ x * (symFcond μ R b c b x * r x) := by rw [hBC_sum_y x hx]
    rw [h1]
    have h2 : expectColor μ (fun x => symFcond μ R b c b x * r x)
        = h * edgeDelta μ R h s(a, b)
          + expectColor μ (fun x => (symFcond μ R b c b x - h) * r x) := by
      have hpt : ∀ x : γ, symFcond μ R b c b x * r x
          = h * r x + (symFcond μ R b c b x - h) * r x := fun x => by ring
      simp_rw [hpt]
      rw [expectColor_add, expectColor_smul]
      have hd : expectColor μ r = edgeDelta μ R h s(a, b) := by
        rw [Sym2.eq_swap]; exact expectColor_symFcond μ R h hab.symm hμ b
      rw [hd]
    rw [h2]
    have h3 : -(1 / 2) * (expectColor μ (fun x => (r x) ^ 2)
          + expectColor μ (fun x => (symFcond μ R b c b x - h) ^ 2))
        ≤ expectColor μ (fun x => (symFcond μ R b c b x - h) * r x) := by
      rw [← expectColor_add, ← expectColor_smul]
      apply expectColor_mono hμ.1; intro x
      have hxy : ∀ p q : ℝ, -(1 / 2) * (p ^ 2 + q ^ 2) ≤ q * p := fun p q => by
        nlinarith [sq_nonneg (p + q)]
      exact hxy (r x) (symFcond μ R b c b x - h)
    linarith
  have hT3 : h * edgeDelta μ R h s(c, d)
      - (1 / 2) * (expectColor μ (fun y => (s y) ^ 2)
        + expectColor μ (fun y => (symFcond μ R c b c y - h) ^ 2))
      ≤ ∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * s y := by
    have h1 : (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * s y)
        = expectColor μ (fun y => symFcond μ R c b c y * s y) := by
      rw [Finset.sum_comm]
      unfold expectColor
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : μ y = 0
      · simp [hy]
      · calc (∑ x : γ, μ x * μ y * indBC x y * s y)
            = μ y * ((∑ x : γ, μ x * indBC x y) * s y) := by
              rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
          _ = μ y * (symFcond μ R c b c y * s y) := by rw [hBC_sum_x y hy]
    rw [h1]
    have h2 : expectColor μ (fun y => symFcond μ R c b c y * s y)
        = h * edgeDelta μ R h s(c, d)
          + expectColor μ (fun y => (symFcond μ R c b c y - h) * s y) := by
      have hpt : ∀ y : γ, symFcond μ R c b c y * s y
          = h * s y + (symFcond μ R c b c y - h) * s y := fun y => by ring
      simp_rw [hpt]
      rw [expectColor_add, expectColor_smul]
      have hd : expectColor μ s = edgeDelta μ R h s(c, d) :=
        expectColor_symFcond μ R h hcd hμ c
      rw [hd]
    rw [h2]
    have h3 : -(1 / 2) * (expectColor μ (fun y => (s y) ^ 2)
          + expectColor μ (fun y => (symFcond μ R c b c y - h) ^ 2))
        ≤ expectColor μ (fun y => (symFcond μ R c b c y - h) * s y) := by
      rw [← expectColor_add, ← expectColor_smul]
      apply expectColor_mono hμ.1; intro y
      have hxy : ∀ p q : ℝ, -(1 / 2) * (p ^ 2 + q ^ 2) ≤ q * p := fun p q => by
        nlinarith [sq_nonneg (p + q)]
      exact hxy (s y) (symFcond μ R c b c y - h)
    linarith
  have hT4 : -(M / 2) * (expectColor μ (fun x => (r x) ^ 2) + expectColor μ (fun y => (s y) ^ 2))
      ≤ ∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * (r x * s y) := by
    have hpt : ∀ x y : γ,
        -(1 / 2) * (μ x * μ y * indBC x y * (r x) ^ 2)
          - (1 / 2) * (μ x * μ y * indBC x y * (s y) ^ 2)
        ≤ μ x * μ y * indBC x y * (r x * s y) := by
      intro x y
      have hw : 0 ≤ μ x * μ y * indBC x y :=
        mul_nonneg (mul_nonneg (hμ.1 x) (hμ.1 y)) (hindBC_nonneg x y)
      have hrs : -(1 / 2) * ((r x) ^ 2 + (s y) ^ 2) ≤ r x * s y := by
        have hxy : ∀ p q : ℝ, -(1 / 2) * (p ^ 2 + q ^ 2) ≤ p * q := fun p q => by
          nlinarith [sq_nonneg (p + q)]
        exact hxy (r x) (s y)
      have hm := mul_le_mul_of_nonneg_left hrs hw
      linarith
    have hsum_le := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpt x y))
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
    have hr_le : (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * (r x) ^ 2)
        ≤ M * expectColor μ (fun x => (r x) ^ 2) := by
      unfold expectColor; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro x _
      by_cases hx : μ x = 0
      · simp [hx]
      · have h1 : (∑ y : γ, μ x * μ y * indBC x y * (r x) ^ 2)
            = symFcond μ R b c b x * (μ x * (r x) ^ 2) := by
          calc (∑ y : γ, μ x * μ y * indBC x y * (r x) ^ 2)
              = (∑ y : γ, μ y * indBC x y) * (μ x * (r x) ^ 2) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _; ring
            _ = symFcond μ R b c b x * (μ x * (r x) ^ 2) := by rw [hBC_sum_y x hx]
        rw [h1]
        exact mul_le_mul_of_nonneg_right (symFcond_le_M_4 R hM hbc hx)
          (mul_nonneg (hμ.1 x) (sq_nonneg _))
    have hs_le : (∑ x : γ, ∑ y : γ, μ x * μ y * indBC x y * (s y) ^ 2)
        ≤ M * expectColor μ (fun y => (s y) ^ 2) := by
      rw [Finset.sum_comm]
      unfold expectColor; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro y _
      by_cases hy : μ y = 0
      · simp [hy]
      · have h1 : (∑ x : γ, μ x * μ y * indBC x y * (s y) ^ 2)
            = symFcond μ R c b c y * (μ y * (s y) ^ 2) := by
          calc (∑ x : γ, μ x * μ y * indBC x y * (s y) ^ 2)
              = (∑ x : γ, μ x * indBC x y) * (μ y * (s y) ^ 2) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
            _ = symFcond μ R c b c y * (μ y * (s y) ^ 2) := by rw [hBC_sum_x y hy]
        rw [h1]
        exact mul_le_mul_of_nonneg_right (symFcond_le_M_4 R hM hbc.symm hy)
          (mul_nonneg (hμ.1 y) (sq_nonneg _))
    linarith
  have h2m := mul_le_mul_of_nonneg_left hT2 hh0
  have h3m := mul_le_mul_of_nonneg_left hT3 hh0
  rw [hT1]
  linarith

/-- **Path moment lower bound** `(eq:P)` of Lemma `lem:moments`. -/
theorem P_ge_k4 {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations 4 γ)
    {h M : ℝ} (hh0 : 0 ≤ h)
    (hM : ∀ (i j v : Fin 4), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    12 * h ^ 3 + 6 * h ^ 2 * totalDelta μ R h - (2 * h + M) * totalVe μ R h ≤ P_k4 μ R := by
  have hdouble : 2 * P_k4 μ R
      = ∑ σ : Equiv.Perm (Fin 4), pSet4 μ R (path4 (σ 0) (σ 1) (σ 2) (σ 3)) := by
    unfold P_k4
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
        path4 (σ 0) (σ 1) (σ 2) (σ 3) ∈ pathSet4 :=
      fun σ hσ => Finset.mem_image.mpr ⟨σ, hσ, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
        (fun σ => path4 (σ 0) (σ 1) (σ 2) (σ 3) = T)).card = 2 := by
      have hcard_eq : ∀ T ∈ pathSet4,
          ((Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
            (fun σ => path4 (σ 0) (σ 1) (σ 2) (σ 3) = T)).card = 2 := by
        rw [pathSet4_eq]
        intro T' hT'
        let rev : Equiv.Perm (Fin 4) := Fin.revPerm
        have hpair_T : ∀ σ : Equiv.Perm (Fin 4),
            path4 (σ 0) (σ 1) (σ 2) (σ 3) = T' →
            ∀ τ : Equiv.Perm (Fin 4),
              path4 (τ 0) (τ 1) (τ 2) (τ 3) = T' ↔ τ = σ ∨ τ = σ * rev := by
          intro σ hσ τ
          have hσrev : path4 ((σ * rev) 0) ((σ * rev) 1) ((σ * rev) 2) ((σ * rev) 3) = T' := by
            rw [← hσ]
            ext e
            simp only [path4, rev, Equiv.Perm.mul_apply, Fin.revPerm_apply,
              Finset.mem_insert, Finset.mem_singleton]
            have r0 : Fin.rev (0 : Fin 4) = 3 := by decide
            have r1 : Fin.rev (1 : Fin 4) = 2 := by decide
            have r2 : Fin.rev (2 : Fin 4) = 1 := by decide
            have r3 : Fin.rev (3 : Fin 4) = 0 := by decide
            rw [r0, r1, r2, r3]
            constructor
            · rintro (h | h | h)
              · exact Or.inr (Or.inr (by rw [h, Sym2.eq_swap]))
              · exact Or.inr (Or.inl (by rw [h, Sym2.eq_swap]))
              · exact Or.inl (by rw [h, Sym2.eq_swap])
            · rintro (h | h | h)
              · exact Or.inr (Or.inr (by rw [h, Sym2.eq_swap]))
              · exact Or.inr (Or.inl (by rw [h, Sym2.eq_swap]))
              · exact Or.inl (by rw [h, Sym2.eq_swap])
          constructor
          · intro hτ
            have heq : path4 (τ 0) (τ 1) (τ 2) (τ 3) = path4 (σ 0) (σ 1) (σ 2) (σ 3) :=
              hτ.trans hσ.symm
            have hrel : ∀ (α β : Equiv.Perm (Fin 4)),
                path4 (α 0) (α 1) (α 2) (α 3) = path4 (β 0) (β 1) (β 2) (β 3) →
                α = β ∨ α = β * rev := by
              intro α β hEq
              let γ' := β.symm * α
              have hγeq : path4 (γ' 0) (γ' 1) (γ' 2) (γ' 3) = path4 0 1 2 3 := by
                ext e
                have hmem : Sym2.map β e ∈ path4 (α 0) (α 1) (α 2) (α 3) ↔
                    Sym2.map β e ∈ path4 (β 0) (β 1) (β 2) (β 3) := by rw [hEq]
                have hinj_e : ∀ u v : Fin 4, Sym2.map β e = s(β u, β v) ↔ e = s(u, v) := by
                  intro u v
                  induction e using Sym2.ind with | _ x1 x2 =>
                  simp only [Sym2.map_mk, Sym2.eq_iff]
                  constructor
                  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                    · left; exact ⟨β.injective h1, β.injective h2⟩
                    · right; exact ⟨β.injective h1, β.injective h2⟩
                  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                    · left; exact ⟨rfl, rfl⟩
                    · right; exact ⟨rfl, rfl⟩
                have hαβ : ∀ i : Fin 4, α i = β (γ' i) := fun i => by simp [γ']
                simp only [path4, Finset.mem_insert, Finset.mem_singleton,
                  hαβ 0, hαβ 1, hαβ 2, hαβ 3, hinj_e] at hmem ⊢
                exact hmem
              have hγcases : γ' = 1 ∨ γ' = rev := by
                have h01 : (γ' 0 = 0 ∧ γ' 1 = 1 ∧ γ' 2 = 2 ∧ γ' 3 = 3) ∨
                    (γ' 0 = 3 ∧ γ' 1 = 2 ∧ γ' 2 = 1 ∧ γ' 3 = 0) := by
                  have hab : γ' 0 ≠ γ' 1 := γ'.injective.ne (by decide)
                  have hac : γ' 0 ≠ γ' 2 := γ'.injective.ne (by decide)
                  have had : γ' 0 ≠ γ' 3 := γ'.injective.ne (by decide)
                  have hbc : γ' 1 ≠ γ' 2 := γ'.injective.ne (by decide)
                  have hbd : γ' 1 ≠ γ' 3 := γ'.injective.ne (by decide)
                  have hcd : γ' 2 ≠ γ' 3 := γ'.injective.ne (by decide)
                  have hm01 : s(γ' 0, γ' 1) ∈ path4 0 1 2 3 := by rw [← hγeq]; simp [path4]
                  have hm12 : s(γ' 1, γ' 2) ∈ path4 0 1 2 3 := by rw [← hγeq]; simp [path4]
                  have hm23 : s(γ' 2, γ' 3) ∈ path4 0 1 2 3 := by rw [← hγeq]; simp [path4]
                  generalize γ' 0 = a, γ' 1 = b, γ' 2 = c, γ' 3 = d
                    at hab hac had hbc hbd hcd hm01 hm12 hm23 ⊢
                  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
                    first | (exact absurd rfl hab) | (exact absurd rfl hac)
                          | (exact absurd rfl had) | (exact absurd rfl hbc)
                          | (exact absurd rfl hbd) | (exact absurd rfl hcd)
                          | (left; decide) | (right; decide)
                          | (exfalso; revert hm01 hm12 hm23; decide)
                rcases h01 with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
                · left; ext i; fin_cases i
                  · exact congrArg Fin.val h0
                  · exact congrArg Fin.val h1
                  · exact congrArg Fin.val h2
                  · exact congrArg Fin.val h3
                · right; ext i; fin_cases i
                  · exact congrArg Fin.val h0
                  · exact congrArg Fin.val h1
                  · exact congrArg Fin.val h2
                  · exact congrArg Fin.val h3
              rcases hγcases with h1 | hrev
              · left; apply Equiv.ext; intro i
                have := congrArg (fun p : Equiv.Perm (Fin 4) => β (p i)) h1
                change β (β.symm (α i)) = β i at this
                rwa [β.apply_symm_apply] at this
              · right; apply Equiv.ext; intro i
                have := congrArg (fun p : Equiv.Perm (Fin 4) => β (p i)) hrev
                change β (β.symm (α i)) = β (rev i) at this
                rwa [β.apply_symm_apply] at this
            exact hrel τ σ heq
          · rintro (rfl | rfl)
            · exact hσ
            · exact hσrev
        have hmem_img : T' ∈ pathSet4 := by rw [pathSet4_eq]; exact hT'
        rw [pathSet4, Finset.mem_image] at hmem_img
        obtain ⟨σ0, _, hσ0⟩ := hmem_img
        have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
            (fun τ => path4 (τ 0) (τ 1) (τ 2) (τ 3) = T') = {σ0, σ0 * rev} := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          exact hpair_T σ0 hσ0 τ
        rw [hfilt, Finset.card_pair]
        intro hEq
        have := congrArg (fun p : Equiv.Perm (Fin 4) => σ0.symm (p 0)) hEq
        simp [rev] at this
      exact hcard_eq T hT
    have hconst : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
        (fun σ => path4 (σ 0) (σ 1) (σ 2) (σ 3) = T),
        pSet4 μ R (path4 (σ 0) (σ 1) (σ 2) (σ 3)) = pSet4 μ R T := by
      intro σ hσ; rw [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => pSet4_path4_ge hμ R hh0 hM σ)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcard24 : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]
  have hperm_pair : ∀ (i j : Fin 4) (hij : i ≠ j) (F : Fin 4 → Fin 4 → ℝ),
      (∑ σ : Equiv.Perm (Fin 4), F (σ i) (σ j))
        = 2 * ∑ u : Fin 4, ∑ v ∈ Finset.univ.erase u, F u v := by
    intro i j hij F
    let P := (Finset.univ : Finset (Fin 4)).offDiag
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), (σ i, σ j) ∈ P := by
      intro σ _
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hij⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ p ∈ P,
        (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter (fun σ => (σ i, σ j) = p),
          F (σ i) (σ j)) = 2 * F p.1 p.2 := by
      intro p hp
      have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hcard2 : ((Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
          (fun σ => (σ i, σ j) = p)).card = 2 := by
        let S : Finset (Fin 4) := (Finset.univ.erase i).erase j
        let R' : Finset (Fin 4) := (Finset.univ.erase p.1).erase p.2
        have hScard : S.card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
        have hRcard : R'.card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ p.2⟩),
            Finset.card_erase_of_mem (Finset.mem_univ p.1)]; simp
        obtain ⟨k1, k2, hk12, hSeq⟩ := Finset.card_eq_two.mp hScard
        obtain ⟨r1, r2, hr12, hReq⟩ := Finset.card_eq_two.mp hRcard
        have hk1_mem : k1 ∈ S := by rw [hSeq]; simp
        have hk2_mem : k2 ∈ S := by rw [hSeq]; simp
        have hr1_mem : r1 ∈ R' := by rw [hReq]; simp
        have hr2_mem : r2 ∈ R' := by rw [hReq]; simp
        have hk1i : k1 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk1_mem).2).1
        have hk1j : k1 ≠ j := (Finset.mem_erase.mp hk1_mem).1
        have hk2i : k2 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk2_mem).2).1
        have hk2j : k2 ≠ j := (Finset.mem_erase.mp hk2_mem).1
        have hr1a : r1 ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1_mem).2).1
        have hr1b : r1 ≠ p.2 := (Finset.mem_erase.mp hr1_mem).1
        have hr2a : r2 ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2_mem).2).1
        have hr2b : r2 ≠ p.2 := (Finset.mem_erase.mp hr2_mem).1
        have hbij : (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
            (fun σ => (σ i, σ j) = p) =
            (Finset.univ : Finset (Fin 2)).image (fun b =>
              Equiv.ofBijective (fun t : Fin 4 =>
                if t = i then p.1 else if t = j then p.2
                else if t = k1 then (if b = 0 then r1 else r2)
                else (if b = 0 then r2 else r1)) (by
                  apply Finite.injective_iff_bijective.mp
                  intro x y hxy
                  have hx_cases : x = i ∨ x = j ∨ x = k1 ∨ x = k2 := by
                    by_cases h1 : x = i; · exact Or.inl h1
                    by_cases h2 : x = j; · exact Or.inr (Or.inl h2)
                    have : x ∈ S := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ x⟩⟩
                    rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at this
                    exact Or.inr (Or.inr this)
                  have hy_cases : y = i ∨ y = j ∨ y = k1 ∨ y = k2 := by
                    by_cases h1 : y = i; · exact Or.inl h1
                    by_cases h2 : y = j; · exact Or.inr (Or.inl h2)
                    have : y ∈ S := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ y⟩⟩
                    rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at this
                    exact Or.inr (Or.inr this)
                  rcases hx_cases with rfl | rfl | rfl | rfl <;>
                  rcases hy_cases with rfl | rfl | rfl | rfl <;>
                  fin_cases b <;>
                    simp [hij, hij.symm, hk1i, hk1j, hk2i, hk2j, hk12, hk12.symm,
                      hpne, hpne.symm, hr1a, hr1b, hr2a, hr2b, hr12, hr12.symm,
                      hr1a.symm, hr1b.symm, hr2a.symm, hr2b.symm] at hxy ⊢)) := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · intro hσ
            have hσi : σ i = p.1 := congrArg Prod.fst hσ
            have hσj : σ j = p.2 := congrArg Prod.snd hσ
            have hσk1 : σ k1 ∈ R' := Finset.mem_erase.mpr
              ⟨by rw [← hσj]; exact σ.injective.ne hk1j,
               Finset.mem_erase.mpr ⟨by rw [← hσi]; exact σ.injective.ne hk1i, Finset.mem_univ _⟩⟩
            have hσk2 : σ k2 ∈ R' := Finset.mem_erase.mpr
              ⟨by rw [← hσj]; exact σ.injective.ne hk2j,
               Finset.mem_erase.mpr ⟨by rw [← hσi]; exact σ.injective.ne hk2i, Finset.mem_univ _⟩⟩
            rw [hReq, Finset.mem_insert, Finset.mem_singleton] at hσk1 hσk2
            have hne12 : σ k1 ≠ σ k2 := σ.injective.ne hk12
            rcases hσk1 with h1 | h1 <;> rcases hσk2 with h2 | h2
            · exact absurd (h1.trans h2.symm) hne12
            · refine ⟨0, ?_⟩
              ext t
              by_cases ht1 : t = i; · subst t; simp [hσi]
              by_cases ht2 : t = j; · subst t; simp [ht1, hσj]
              have htS : t ∈ S := Finset.mem_erase.mpr ⟨ht2, Finset.mem_erase.mpr ⟨ht1, Finset.mem_univ t⟩⟩
              rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl <;> simp [ht1, ht2, hk12.symm, h1, h2]
            · refine ⟨1, ?_⟩
              ext t
              by_cases ht1 : t = i; · subst t; simp [hσi]
              by_cases ht2 : t = j; · subst t; simp [ht1, hσj]
              have htS : t ∈ S := Finset.mem_erase.mpr ⟨ht2, Finset.mem_erase.mpr ⟨ht1, Finset.mem_univ t⟩⟩
              rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at htS
              rcases htS with rfl | rfl <;> simp [ht1, ht2, hk12.symm, h1, h2]
            · exact absurd (h1.trans h2.symm) hne12
          · rintro ⟨b, rfl⟩
            simp [hij.symm]
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro b1 b2 hEq
          have := congrArg (fun τ : Equiv.Perm (Fin 4) => τ k1) hEq
          fin_cases b1 <;> fin_cases b2 <;> simp [hk1i, hk1j, hr12, hr12.symm] at this ⊢
      have hconst : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
          (fun σ => (σ i, σ j) = p), F (σ i) (σ j) = F p.1 p.2 := by
        intro σ hσ
        have heq : (σ i, σ j) = p := (Finset.mem_filter.mp hσ).2
        have h1 : σ i = p.1 := congrArg Prod.fst heq
        have h2 : σ j = p.2 := congrArg Prod.snd heq
        rw [h1, h2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard2, nsmul_eq_mul]
      norm_num
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    congr 1
    have h1 : (∑ u : Fin 4, ∑ v ∈ Finset.univ.erase u, F u v)
        = ∑ u : Fin 4, ∑ v : Fin 4, if u ≠ v then F u v else 0 := by
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [Finset.mem_erase, ne_comm, and_comm]
    rw [h1]
    have h2 : (∑ u : Fin 4, ∑ v : Fin 4, if u ≠ v then F u v else 0)
        = ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4)),
            if p.1 ≠ p.2 then F p.1 p.2 else 0 := by
      rw [Finset.sum_product]
    rw [h2]
    dsimp [P]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨u, v⟩; simp [Finset.mem_offDiag]
  have hDelta_all : (∑ u : Fin 4, ∑ v ∈ Finset.univ.erase u, edgeDelta μ R h s(u, v))
      = 2 * totalDelta μ R h := by
    unfold totalDelta; rw [allEdges4_eq, Fin.sum_univ_four]
    have h0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have h2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have h3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [h0, h1, h2, h3]
    simp [Finset.sum_insert, Finset.sum_singleton, Sym2.eq_iff]
    have s10 : s((1 : Fin 4), (0 : Fin 4)) = s(0, 1) := Sym2.eq_swap
    have s20 : s((2 : Fin 4), (0 : Fin 4)) = s(0, 2) := Sym2.eq_swap
    have s30 : s((3 : Fin 4), (0 : Fin 4)) = s(0, 3) := Sym2.eq_swap
    have s21 : s((2 : Fin 4), (1 : Fin 4)) = s(1, 2) := Sym2.eq_swap
    have s31 : s((3 : Fin 4), (1 : Fin 4)) = s(1, 3) := Sym2.eq_swap
    have s32 : s((3 : Fin 4), (2 : Fin 4)) = s(2, 3) := Sym2.eq_swap
    rw [s10, s20, s30, s21, s31, s32]; ring
  have hVe_all : (∑ u : Fin 4, ∑ v ∈ Finset.univ.erase u,
        expectColor μ (fun x => (symFcond μ R u v u x - h) ^ 2))
      = totalVe μ R h := by
    unfold totalVe; rw [allEdges4_eq, Fin.sum_univ_four]
    have h0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have h2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have h3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [h0, h1, h2, h3]
    simp [Finset.sum_insert, Finset.sum_singleton, Sym2.eq_iff]
    rw [edgeVe_eq_sum_symFcond R h (by decide : (0 : Fin 4) ≠ 1),
        edgeVe_eq_sum_symFcond R h (by decide : (0 : Fin 4) ≠ 2),
        edgeVe_eq_sum_symFcond R h (by decide : (0 : Fin 4) ≠ 3),
        edgeVe_eq_sum_symFcond R h (by decide : (1 : Fin 4) ≠ 2),
        edgeVe_eq_sum_symFcond R h (by decide : (1 : Fin 4) ≠ 3),
        edgeVe_eq_sum_symFcond R h (by decide : (2 : Fin 4) ≠ 3)]
    have hc : ∀ u v : Fin 4,
        (fun a => (symFcond μ R u v u a - h) ^ 2) = (fun a => (symFcond μ R v u u a - h) ^ 2) := by
      intro u v; funext a; rw [symFcond_comm]
    rw [hc 1 0, hc 2 0, hc 3 0, hc 2 1, hc 3 1, hc 3 2]; ring
  have hD01 := hperm_pair 0 1 (by decide) (fun u v => edgeDelta μ R h s(u, v))
  have hD12 := hperm_pair 1 2 (by decide) (fun u v => edgeDelta μ R h s(u, v))
  have hD23 := hperm_pair 2 3 (by decide) (fun u v => edgeDelta μ R h s(u, v))
  have hV10 := hperm_pair 1 0 (by decide) (fun u v => expectColor μ (fun x => (symFcond μ R u v u x - h) ^ 2))
  have hV12 := hperm_pair 1 2 (by decide) (fun u v => expectColor μ (fun x => (symFcond μ R u v u x - h) ^ 2))
  have hV21 := hperm_pair 2 1 (by decide) (fun u v => expectColor μ (fun x => (symFcond μ R u v u x - h) ^ 2))
  have hV23 := hperm_pair 2 3 (by decide) (fun u v => expectColor μ (fun x => (symFcond μ R u v u x - h) ^ 2))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard24,
    hD01, hD12, hD23, hV10, hV12, hV21, hV23, hDelta_all, hVe_all] at hsum
  linarith

/-! ### Main `k = 4` upper bound (`q ≥ 1300`) -/

theorem admissible_palette_density_le_Bk_4 {q : ℕ} (hq : 1300 ≤ q)
    {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (F : SimpleGraph β) (hcol : F.Colorable (q + 1))
    {c : ℕ} (hc : 1 ≤ c) (P : Palette 4 (Fin c))
    (hP : Admissible P (suspension F 4)) :
    P.density ≤ Bk 4 q := by
  by_contra hnot
  push_neg at hnot
  have hqpos : 0 < q := by omega
  haveI : Nonempty (Fin c) := ⟨⟨0, by omega⟩⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq1300 : (1300 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hLk4 : Lk 4 = 24 := by unfold Lk Acoef; norm_num
  have hck4 : ck 4 = 40 := by unfold ck; norm_num
  obtain ⟨μ, M, hμ, _hloop, _hTfree, _hMdef, hM0, hMle, _hM1, hhM, hfcond, ht, hv, hBk_lt⟩ :=
    admissible_palette_setup (by omega : 4 ≤ 4) hqpos F hcol hc P hP hnot
      (one_sub_Bk_4_le (by omega)) (by rw [hLk4]; linarith)
  set R : PairRelations 4 (Fin c) := projectionRelations P
  set h : ℝ := (q : ℝ)⁻¹ with hh_def
  have hh0 : 0 < h := inv_pos.mpr hqR
  have hh1300 : h ≤ 1 / 1300 := by
    rw [hh_def, inv_le_comm₀ hqR (by norm_num : (0 : ℝ) < 1 / 1300)]
    norm_num; linarith
  have hM24 : M ≤ 24 * h := by rwa [hLk4] at hMle
  have hM12 : M ≤ 1 / 12 := by linarith
  have hV40 : totalVe μ R h ≤ 40 * M * totalDelta μ R h := by rwa [hck4] at hv
  have hfor := lem_forest_k4 hμ R hM0 hM12 hfcond
  have hS_eq : S_k4 μ R = 6 * h + totalDelta μ R h := by
    unfold S_k4 totalDelta
    have hpt : ∀ e ∈ allEdges 4, pSet4 μ R {e} = h + edgeDelta μ R h e := by
      intro e he
      have h1 : pSet4 μ R {e} = eventProb μ (fun c => edgeBad R c e) := by
        unfold pSet4 eventProb
        apply Finset.sum_congr rfl; intro w _
        have hiff : BadAll R {e} w ↔ edgeBad R w e := by
          unfold BadAll
          simp only [Finset.mem_singleton, forall_eq]
          exact symBad_iff_edgeBad_4 R w he
        exact if_congr hiff rfl rfl
      rw [h1, eventProb_edgeBad_eq_h_add_edgeDelta R h he]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      card_allEdges]
    norm_num [Nat.choose]
  have hI2 : I2_k4 μ R ≤ 15 * h ^ 2 + 5 * h * totalDelta μ R h + (5 / 4 : ℝ) * totalVe μ R h := by
    have h2 := I2_le_sharp (k := 4) (by omega) hμ R h
    have heq : I2_k4 μ R = ∑ T ∈ (allEdges 4).powersetCard 2,
        pGraph μ R (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))) := by
      unfold I2_k4
      apply Finset.sum_congr rfl; intro T hT
      exact pSet4_eq_pGraph μ R (Finset.mem_powersetCard.mp hT).1
    rw [heq]
    have hc1 : (Nat.choose (Acoef 4) 2 : ℝ) = 15 := by norm_num [Acoef, Nat.choose]
    have hc2 : (Acoef 4 : ℝ) - 1 = 5 := by norm_num [Acoef]
    have hc3 : (((4 : ℕ) : ℝ) - 2) / 2 + (Nat.choose (4 - 2) 2 : ℝ) / 4 = 5 / 4 := by
      norm_num [Nat.choose]
    rw [hc1, hc2, hc3] at h2
    exact h2
  have hK := K_ge_k4 hμ R hh0.le hhM hfcond
  have hP := P_ge_k4 hμ R hh0.le hfcond
  have hBk4 : Bk 4 q = 1 - 6 * h + 15 * h ^ 2 - 13 * h ^ 3 := by
    unfold Bk; exact bk_four_eq h (ne_of_gt hh0)
  have hpre : eventProb μ (GoodWord R)
      ≤ Bk 4 q - (1 - 5 * h + (13 / 2 : ℝ) * h ^ 2) * totalDelta μ R h
        + ((5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M) * totalVe μ R h := by
    linarith
  have hcoefV : (5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M ≤ 5 / 4 + (57 / 2 : ℝ) * h := by
    linarith
  have hV_nonneg : 0 ≤ totalVe μ R h := by
    unfold totalVe
    exact Finset.sum_nonneg (fun e _ => edgeVe_nonneg hμ R h e)
  have hV_term : ((5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M) * totalVe μ R h
      ≤ (1200 * h + 27360 * h ^ 2) * totalDelta μ R h := by
    have hV960 : totalVe μ R h ≤ 960 * h * totalDelta μ R h := by
      have h1 : 40 * M ≤ 960 * h := by linarith
      exact le_trans hV40 (mul_le_mul_of_nonneg_right h1 ht)
    have hpos : 0 ≤ 5 / 4 + (57 / 2 : ℝ) * h := by linarith
    calc ((5 / 4 : ℝ) + (5 / 2 : ℝ) * h + (13 / 12 : ℝ) * M) * totalVe μ R h
        ≤ (5 / 4 + (57 / 2 : ℝ) * h) * totalVe μ R h :=
          mul_le_mul_of_nonneg_right hcoefV hV_nonneg
      _ ≤ (5 / 4 + (57 / 2 : ℝ) * h) * (960 * h * totalDelta μ R h) :=
          mul_le_mul_of_nonneg_left hV960 hpos
      _ = (1200 * h + 27360 * h ^ 2) * totalDelta μ R h := by ring
  have hgamma_pos : 0 ≤ 1 - 1205 * h - (54707 / 2 : ℝ) * h ^ 2 := by
    have hsq : h ^ 2 ≤ (1 / 1300 : ℝ) ^ 2 := by nlinarith
    linarith
  have hfinal : eventProb μ (GoodWord R) ≤ Bk 4 q := by
    have hgt : 0 ≤ (1 - 1205 * h - (54707 / 2 : ℝ) * h ^ 2) * totalDelta μ R h :=
      mul_nonneg hgamma_pos ht
    linarith
  linarith

end K4Helpers

end UniformTuran
